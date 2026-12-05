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

public import Papers.arxiv_2504_00301.EdgeAntichain
public import Papers.arxiv_2504_00301.PathWeights

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear System $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ and Rational Speed Formulas

This module formalizes Section 4.2 and the $p_N = 0$ boundary
truncation formulas of `arXiv:2504.00301`, under
standard Lean axioms:

1. **Linear system $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$**: solution predicate
   `IsLinearSystemSol` matching equation `\label{eq:newlinearsystem}`.
2. **Rational solution formulas $z_i^{(G)}$**: raw rational functions `zDenomRaw` and `zRaw` on
   `Fin N → ℝ` together with `zDenom` and `zFormula` on `ParamSpace N`, unified and split formulas,
   strict positivity of $z_1^{(G)}$, location-rescaling homogeneity, continuity on `ParamSpace N`
   and up to the boundary $p_N = 0$, truncation identities at $p_N = 0$, and initial-component
   (`zeroComponent`) invariance.
3. **Unique solvability of $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$**: row-difference
   equivalence `isLinearSystemSol_iff_step`, upper-triangular path-weight
   back-substitution, `isLinearSystemSol_iff_eq_zFormula`, and
   `existsUnique_isLinearSystemSol` (first part of `\label{theorem:formulaSpeed}`).
4. **Reduced vertex set and closed-form speed formulas**: `reduxVertices`, its characterization
via maximal edges and isolated vertices,
   `zFormula_of_notMem_reduxVertices`, and the explicit front-speed formulas for
   `DCGraph.complete` and `DCGraph.line`.

## Main declarations

- `Papers.arxiv_2504_00301.IsLinearSystemSol`
- `Papers.arxiv_2504_00301.zDenomRaw`, `Papers.arxiv_2504_00301.zDenom`,
  `Papers.arxiv_2504_00301.zRaw`, `Papers.arxiv_2504_00301.zFormula`
- `Papers.arxiv_2504_00301.zFormula_zero_pos`, `Papers.arxiv_2504_00301.continuous_zFormula`,
  `Papers.arxiv_2504_00301.continuousOn_zRaw`,
  `Papers.arxiv_2504_00301.zRaw_castSucc_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.zRaw_last_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.zFormula_zero_congr_of_zeroComponent_eq`
- `Papers.arxiv_2504_00301.isLinearSystemSol_iff_step`,
  `Papers.arxiv_2504_00301.isLinearSystemSol_iff_eq_zFormula`,
  `Papers.arxiv_2504_00301.existsUnique_isLinearSystemSol`
- `Papers.arxiv_2504_00301.reduxVertices`,
  `Papers.arxiv_2504_00301.zFormula_of_notMem_reduxVertices`,
  `Papers.arxiv_2504_00301.mem_reduxVertices_iff_maximalEdges_or_isolated`,
  `Papers.arxiv_2504_00301.inv_zFormula_zero_complete`,
  `Papers.arxiv_2504_00301.inv_zFormula_zero_line`

## Source correspondence

- `main.tex`:
  - `\label{def:linearsystem}`, `\label{eq:newlinearsystem}` (lines 907–914):
    `IsLinearSystemSol`, `isLinearSystemSol_def`, `isLinearSystemSol_iff`.
  - `\label{eq:eq:z1formula}`, `\label{theorem:mainspeed}` (lines 221–231,
    923–931): `zDenomRaw`, `zDenom`, `zRaw`, `zFormula`, `zFormula_zero`, `zFormula_of_pos`,
    `zFormula_eq_sub`, `zFormula_zero_pos`, `zFormula_zero_congr_of_zeroComponent_eq`.
  - `\label{theorem:formulaSpeed}`, `\label{eq:systD2}` (lines 934–984):
    `isLinearSystemSol_iff_step`, `isLinearSystemSol_iff_sum_pathWeight`,
    `isLinearSystemSol_iff_eq_zFormula`, `existsUnique_isLinearSystemSol`.
  - `\label{remark:reduxSystem}`, `\label{eq:linespeed}` (lines 992–1016):
    `reduxVertices`, `zFormula_of_notMem_reduxVertices`,
    `mem_reduxVertices_iff_maximalEdges_or_isolated`, `inv_zFormula_zero_complete`,
    `inv_zFormula_zero_line`.
  - `\label{eq:zigpnzero}`, `\label{eq:zngpnzero}` (lines 1531–1535):
    `zRaw_castSucc_of_last_eq_zero`, `zRaw_last_of_last_eq_zero`, `continuousOn_zRaw`,
    `continuousOn_zRaw_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set Topology

/-! ### 1. The linear system $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ -/

section LinearSystemDef

/-- Solution predicate for the linear system $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$
associated with $G \in \mathrm{DC}_N$ and $w = (\underline{a}, \underline{p}) \in P^{2N}$
($0 < N$): for every $i \in \mathrm{Fin}\,N$,
$a_i = \sum_{j \le b_G(i)} p_j ((\sum_{l \le i} \zeta_l) - (\sum_{l \le j} \zeta_l) + \zeta_0)$. -/
def IsLinearSystemSol {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (ζ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, w.loc i =
    ∑ j : Fin N with j ≤ G.rightEnd i,
      w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)

/-- Definitional formula for `IsLinearSystemSol`. -/
theorem isLinearSystemSol_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (ζ : Fin N → ℝ) :
    IsLinearSystemSol G w hN ζ =
      ∀ i : Fin N, w.loc i =
        ∑ j : Fin N with j ≤ G.rightEnd i,
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) +
            ζ ⟨0, hN⟩) := by rfl

@[simp, grind =]
theorem isLinearSystemSol_iff {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    {ζ : Fin N → ℝ} :
    IsLinearSystemSol G w hN ζ ↔
      ∀ i : Fin N, w.loc i =
        ∑ j : Fin N with j ≤ G.rightEnd i,
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) +
            ζ ⟨0, hN⟩) := Iff.rfl

end LinearSystemDef

/-! ### 2. Rational solution formulas $z_i^{(G)}$ -/

noncomputable section RationalFormulas

/-- Raw denominator
$1 + \sum_{j=0}^{N-1} \Gamma^{(G)}_{0,j}(p) (q_{b_G(j)} - q_{b_G(j-1)}) / q_{b_G(j-1)}$ of
$z_1^{(G)}$. -/
def zDenomRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (p : Fin N → ℝ) : ℝ :=
  1 + ∑ j : Fin N, pathWeightRaw G p ⟨0, hN⟩ j *
    ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) / cumRate p (G.prevRightEnd j))

/-- Definitional formula for `zDenomRaw`. -/
theorem zDenomRaw_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) (p : Fin N → ℝ) :
    zDenomRaw G hN p =
      1 + ∑ j : Fin N, pathWeightRaw G p ⟨0, hN⟩ j *
        ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
          cumRate p (G.prevRightEnd j)) := by rfl

/-- Denominator of $z_1^{(G)}$ evaluated on `ParamSpace N`. -/
def zDenom {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) : ℝ :=
  zDenomRaw G hN w.rate

/-- Definitional formula for `zDenom`. -/
theorem zDenom_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    zDenom G w hN = zDenomRaw G hN w.rate := by rfl

@[simp, grind =]
theorem zDenom_scaleLoc {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) : zDenom G (w.scaleLoc c hc) hN = zDenom G w hN := by
  rw [zDenom_def, zDenom_def, ParamSpace.scaleLoc_rate]

/-- Raw rational formula $z_i^{(G)}(a, p)$ defined on arbitrary vectors $a, p : \mathrm{Fin}\,N \to
\mathbb{R}$ via `stepDist a` and `cumRate p`, so that it extends continuously to $p_{N-1} = 0$. -/
def zRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ) (i : Fin N) : ℝ :=
  let z₀ :=
    (∑ j : Fin N,
        pathWeightRaw G p ⟨0, hN⟩ j * (stepDist a j / cumRate p (G.prevRightEnd j))) /
      zDenomRaw G hN p
  if i.val = 0 then z₀
  else
    (∑ j : Fin N with i ≤ j,
        pathWeightRaw G p i j * (stepDist a j / cumRate p (G.prevRightEnd j))) -
      z₀ * ∑ j : Fin N with i ≤ j,
        pathWeightRaw G p i j *
          ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
            cumRate p (G.prevRightEnd j))

/-- Rational solution formula $z_i^{(G)}(\underline{a}, \underline{p})$ on `ParamSpace N`. -/
def zFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  zRaw G hN w.loc w.rate i

/-- Definitional formula for `zFormula`. -/
theorem zFormula_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    zFormula G w hN i = zRaw G hN w.loc w.rate i := by rfl

/-- Explicit rational formula for `zRaw` at index `⟨0, hN⟩`. -/
theorem zRaw_zero {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ) :
    zRaw G hN a p ⟨0, hN⟩ =
      (∑ j : Fin N,
          pathWeightRaw G p ⟨0, hN⟩ j * (stepDist a j / cumRate p (G.prevRightEnd j))) /
        zDenomRaw G hN p := by
  simp [zRaw]

/-- Explicit rational formula for `zRaw` at indices `i` with `0 < i.val`. -/
theorem zRaw_of_pos {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ) {i : Fin N}
    (hi : 0 < i.val) :
    zRaw G hN a p i =
      (∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j * (stepDist a j / cumRate p (G.prevRightEnd j))) -
        zRaw G hN a p ⟨0, hN⟩ * ∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j *
            ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
              cumRate p (G.prevRightEnd j)) := by
  simp [zRaw, hi.ne']

/-- Unified subtraction formula for `zRaw` valid at all `i : Fin N` whenever
`zDenomRaw G hN p ≠ 0`. -/
theorem zRaw_eq_sub {N : ℕ} (G : DCGraph N) (hN : 0 < N) (a p : Fin N → ℝ)
    (hden : zDenomRaw G hN p ≠ 0) (i : Fin N) :
    zRaw G hN a p i =
      (∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j * (stepDist a j / cumRate p (G.prevRightEnd j))) -
        zRaw G hN a p ⟨0, hN⟩ * ∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j *
            ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
              cumRate p (G.prevRightEnd j)) := by
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    subst hi0
    have huniv : (Finset.univ.filter fun j : Fin N ↦ (⟨0, hN⟩ : Fin N) ≤ j) = Finset.univ := by
      ext j; simp [Fin.le_def]
    rw [huniv, zRaw_zero]
    set A := ∑ j : Fin N,
      pathWeightRaw G p ⟨0, hN⟩ j * (stepDist a j / cumRate p (G.prevRightEnd j))
    set B := ∑ j : Fin N,
      pathWeightRaw G p ⟨0, hN⟩ j *
        ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) / cumRate p (G.prevRightEnd j))
    have hD : zDenomRaw G hN p = 1 + B := rfl
    rw [hD] at hden ⊢
    field_simp [hden]
    ring
  · exact zRaw_of_pos G hN a p (Nat.pos_of_ne_zero hi)

/-- Lower bound `1 ≤ zDenomRaw G hN p` whenever $p_0 > 0$ and all rates $p_k \ge 0$. -/
theorem one_le_zDenomRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) {p : Fin N → ℝ}
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) : 1 ≤ zDenomRaw G hN p := by
  rw [zDenomRaw_def, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (pathWeightRaw_nonneg G hN hp0 hp ⟨0, hN⟩ j) ?_
  exact div_nonneg (sub_nonneg.mpr (cumRate_mono hp (G.prevRightEnd_le_rightEnd j)))
    (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd j)).le

/-- Strict positivity of `zDenomRaw G hN p` whenever $p_0 > 0$ and all rates $p_k \ge 0$. -/
theorem zDenomRaw_pos {N : ℕ} (G : DCGraph N) (hN : 0 < N) {p : Fin N → ℝ}
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) : 0 < zDenomRaw G hN p :=
  lt_of_lt_of_le zero_lt_one (one_le_zDenomRaw G hN hp0 hp)

/-- Lower bound `1 ≤ zDenom G w hN` on `ParamSpace N`. -/
theorem one_le_zDenom {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    1 ≤ zDenom G w hN :=
  one_le_zDenomRaw G hN (w.rate_pos ⟨0, hN⟩) fun k ↦ (w.rate_pos k).le

/-- Strict positivity of `zDenom G w hN` on `ParamSpace N`. -/
theorem zDenom_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    0 < zDenom G w hN :=
  lt_of_lt_of_le zero_lt_one (one_le_zDenom G w hN)

/-- Explicit rational formula for `zFormula` at index `⟨0, hN⟩`. -/
theorem zFormula_zero {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    zFormula G w hN ⟨0, hN⟩ =
      (∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j * (w.step j / w.cum (G.prevRightEnd j))) /
        (1 + ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j *
          ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j))) := by
  simp only [zFormula_def, zRaw_zero, zDenomRaw_def, pathWeight_def, w.stepDist_loc, w.cumRate_rate]

/-- Explicit rational formula for `zFormula` at indices `i` with `0 < i.val`. -/
theorem zFormula_of_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) {i : Fin N}
    (hi : 0 < i.val) :
    zFormula G w hN i =
      (∑ j : Fin N with i ≤ j,
          pathWeight G w i j * (w.step j / w.cum (G.prevRightEnd j))) -
        zFormula G w hN ⟨0, hN⟩ * ∑ j : Fin N with i ≤ j,
          pathWeight G w i j *
            ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j)) := by
  simp only [zFormula_def, zRaw_of_pos G hN w.loc w.rate hi, pathWeight_def, w.stepDist_loc,
    w.cumRate_rate]

/-- Unified subtraction formula for `zFormula` valid for every `i : Fin N`. -/
theorem zFormula_eq_sub {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    zFormula G w hN i =
      (∑ j : Fin N with i ≤ j,
          pathWeight G w i j * (w.step j / w.cum (G.prevRightEnd j))) -
        zFormula G w hN ⟨0, hN⟩ * ∑ j : Fin N with i ≤ j,
          pathWeight G w i j *
            ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j)) := by
  have h := zRaw_eq_sub G hN w.loc w.rate (zDenom_pos G w hN).ne' i
  simpa only [zFormula_def, pathWeight_def, w.stepDist_loc, w.cumRate_rate] using h

/-- Strict positivity of `zRaw G hN a p ⟨0, hN⟩` when $d_0 > 0$, $d_j \ge 0$, $p_0 > 0$, and
$p_k \ge 0$. -/
theorem zRaw_zero_pos {N : ℕ} (G : DCGraph N) (hN : 0 < N) {a p : Fin N → ℝ}
    (hd0 : 0 < stepDist a ⟨0, hN⟩) (hd : ∀ j, 0 ≤ stepDist a j)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) :
    0 < zRaw G hN a p ⟨0, hN⟩ := by
  rw [zRaw_zero]
  refine div_pos ?_ (zDenomRaw_pos G hN hp0 hp)
  refine Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (pathWeightRaw_nonneg G hN hp0 hp ⟨0, hN⟩ j)
      (div_nonneg (hd j) (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd j)).le))
    ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
  rw [pathWeightRaw_self, one_mul]
  exact div_pos hd0 (cumRate_pos_of_zero_pos hN hp0 hp _)

/-- Strict positivity of $z_1^{(G)}(\underline{a}, \underline{p})$ on `ParamSpace N`. -/
theorem zFormula_zero_pos {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    0 < zFormula G w hN ⟨0, hN⟩ :=
  zRaw_zero_pos G hN (by rw [w.stepDist_loc]; exact w.step_pos ⟨0, hN⟩)
    (fun j ↦ by rw [w.stepDist_loc]; exact (w.step_pos j).le)
    (w.rate_pos ⟨0, hN⟩) (fun k ↦ (w.rate_pos k).le)

/-- Linear homogeneity of `zRaw` with respect to location rescaling $a \mapsto c \cdot a$. -/
theorem zRaw_smul_loc {N : ℕ} (G : DCGraph N) (hN : 0 < N) (c : ℝ) (a p : Fin N → ℝ)
    (i : Fin N) : zRaw G hN (c • a) p i = c * zRaw G hN a p i := by
  have hzero : zRaw G hN (c • a) p ⟨0, hN⟩ = c * zRaw G hN a p ⟨0, hN⟩ := by
    rw [zRaw_zero, zRaw_zero, stepDist_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin N,
          pathWeightRaw G p ⟨0, hN⟩ j * (c * stepDist a j / cumRate p (G.prevRightEnd j))) =
        c * ∑ j : Fin N,
          pathWeightRaw G p ⟨0, hN⟩ j * (stepDist a j / cumRate p (G.prevRightEnd j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, mul_div_assoc]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    rwa [hi0]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [zRaw_of_pos G hN (c • a) p hipos, zRaw_of_pos G hN a p hipos, hzero, stepDist_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j * (c * stepDist a j / cumRate p (G.prevRightEnd j))) =
        c * ∑ j : Fin N with i ≤ j,
          pathWeightRaw G p i j * (stepDist a j / cumRate p (G.prevRightEnd j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring

@[simp, grind =]
theorem zFormula_scaleLoc {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (hN : 0 < N) (i : Fin N) :
    zFormula G (w.scaleLoc c hc) hN i = c * zFormula G w hN i := by
  rw [zFormula_def, ParamSpace.scaleLoc_loc, ParamSpace.scaleLoc_rate, zRaw_smul_loc, zFormula_def]

@[simp, grind =]
theorem zFormula_ofStepRate {N : ℕ} (G : DCGraph N) (d p : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hp : ∀ k, 0 < p k) (hN : 0 < N) (i : Fin N) :
    zFormula G (ParamSpace.ofStepRate d p hd hp) hN i = zRaw G hN (partialSumDist d) p i := by
  rw [zFormula_def, ParamSpace.ofStepRate_loc, ParamSpace.ofStepRate_rate]

/-- Continuity of `zDenomRaw` on $\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall k, p_k \ge 0\}$.
-/
theorem continuousOn_zDenomRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    ContinuousOn (zDenomRaw G hN) {p | 0 < p ⟨0, hN⟩ ∧ ∀ k, 0 ≤ p k} := by
  refine continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ ?_)
  refine (continuousOn_pathWeightRaw G hN ⟨0, hN⟩ j).mul ?_
  refine ContinuousOn.div ?_ ?_ fun p hp ↦
    (cumRate_pos_of_zero_pos hN hp.1 hp.2 (G.prevRightEnd j)).ne'
  · exact (((continuous_apply _).comp continuous_cumRate).sub
      ((continuous_apply _).comp continuous_cumRate)).continuousOn
  · exact ((continuous_apply _).comp continuous_cumRate).continuousOn

/-- Continuity of `zRaw G hN` on
$\{(a, p) \in \mathbb{R}^N \times \mathbb{R}^N \mid p_0 > 0 \land \forall k, p_k \ge 0\}$. -/
theorem continuousOn_zRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (i : Fin N) :
    ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ zRaw G hN ap.1 ap.2 i)
      {ap | 0 < ap.2 ⟨0, hN⟩ ∧ ∀ k, 0 ≤ ap.2 k} := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {ap | 0 < ap.2 ⟨0, hN⟩ ∧ ∀ k, 0 ≤ ap.2 k}
  have hmaps : MapsTo Prod.snd S {p : Fin N → ℝ | 0 < p ⟨0, hN⟩ ∧ ∀ k, 0 ≤ p k} :=
    fun _ h ↦ h
  have hstep_sum : ∀ k : Fin N, ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∑ j : Fin N with k ≤ j,
        pathWeightRaw G ap.2 k j * (stepDist ap.1 j / cumRate ap.2 (G.prevRightEnd j))) S :=
    fun k ↦ continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pathWeightRaw G hN k j).comp continuous_snd.continuousOn hmaps).mul <|
        ContinuousOn.div
          (((continuous_apply j).comp (continuous_stepDist.comp continuous_fst)).continuousOn)
          (((continuous_apply _).comp (continuous_cumRate.comp continuous_snd)).continuousOn)
          fun ap hap ↦ (cumRate_pos_of_zero_pos hN hap.1 hap.2 _).ne'
  have hrate_sum : ∀ k : Fin N, ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∑ j : Fin N with k ≤ j,
        pathWeightRaw G ap.2 k j *
          ((cumRate ap.2 (G.rightEnd j) - cumRate ap.2 (G.prevRightEnd j)) /
            cumRate ap.2 (G.prevRightEnd j))) S :=
    fun k ↦ continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pathWeightRaw G hN k j).comp continuous_snd.continuousOn hmaps).mul <|
        ContinuousOn.div
          ((((continuous_apply _).comp (continuous_cumRate.comp continuous_snd)).sub
            ((continuous_apply _).comp (continuous_cumRate.comp continuous_snd))).continuousOn)
          (((continuous_apply _).comp (continuous_cumRate.comp continuous_snd)).continuousOn)
          fun ap hap ↦ (cumRate_pos_of_zero_pos hN hap.1 hap.2 _).ne'
  have hz₀ : ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ zRaw G hN ap.1 ap.2 ⟨0, hN⟩) S := by
    have heq : (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ zRaw G hN ap.1 ap.2 ⟨0, hN⟩) =
        fun ap ↦ (∑ j : Fin N with ⟨0, hN⟩ ≤ j,
            pathWeightRaw G ap.2 ⟨0, hN⟩ j *
              (stepDist ap.1 j / cumRate ap.2 (G.prevRightEnd j))) /
          zDenomRaw G hN ap.2 := by
      ext ap
      have huniv : (Finset.univ.filter fun j : Fin N ↦ (⟨0, hN⟩ : Fin N) ≤ j) = Finset.univ := by
        ext j; simp [Fin.le_def]
      rw [zRaw_zero, huniv]
    rw [heq]
    exact ContinuousOn.div (hstep_sum ⟨0, hN⟩)
      ((continuousOn_zDenomRaw G hN).comp continuous_snd.continuousOn hmaps)
      fun ap hap ↦ (zDenomRaw_pos G hN hap.1 hap.2).ne'
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    rwa [hi0]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hfn : (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ zRaw G hN ap.1 ap.2 i) =
        fun ap ↦ (∑ j : Fin N with i ≤ j,
            pathWeightRaw G ap.2 i j * (stepDist ap.1 j / cumRate ap.2 (G.prevRightEnd j))) -
          zRaw G hN ap.1 ap.2 ⟨0, hN⟩ * ∑ j : Fin N with i ≤ j,
            pathWeightRaw G ap.2 i j *
              ((cumRate ap.2 (G.rightEnd j) - cumRate ap.2 (G.prevRightEnd j)) /
                cumRate ap.2 (G.prevRightEnd j)) :=
      funext fun ap ↦ zRaw_of_pos G hN ap.1 ap.2 hipos
    rw [hfn]
    exact (hstep_sum i).sub (hz₀.mul (hrate_sum i))

/-- Continuity of `zRaw G hN` up to the $p_N = 0$ boundary
$\{(a, p) \mid \forall j, p_j > 0 \text{ for } j + 1 < N \text{ and } p_{N-1} \ge 0\}$ ($1 < N$). -/
theorem continuousOn_zRaw_boundary {N : ℕ} (G : DCGraph N) (hN1 : 1 < N) (i : Fin N) :
    ContinuousOn (fun ap : (Fin N → ℝ) × (Fin N → ℝ) ↦ zRaw G (Nat.zero_lt_of_lt hN1) ap.1 ap.2 i)
      {ap | ∀ j : Fin N, if j.val + 1 < N then 0 < ap.2 j else 0 ≤ ap.2 j} := by
  refine (continuousOn_zRaw G (Nat.zero_lt_of_lt hN1) i).mono fun ap hap ↦ ⟨?_, fun k ↦ ?_⟩
  · have h0 := hap ⟨0, Nat.zero_lt_of_lt hN1⟩
    simpa [hN1] using h0
  · have hk := hap k
    split_ifs at hk with hlt
    · exact hk.le
    · exact hk

/-- Continuity of `zFormula` on `ParamSpace N`. -/
theorem continuous_zFormula {N : ℕ} (G : DCGraph N) (hN : 0 < N) (i : Fin N) :
    Continuous (fun w : ParamSpace N ↦ zFormula G w hN i) :=
  (continuousOn_zRaw G hN i).comp_continuous
    (ParamSpace.continuous_loc.prodMk ParamSpace.continuous_rate)
    fun w ↦ ⟨w.rate_pos ⟨0, hN⟩, fun k ↦ (w.rate_pos k).le⟩

private lemma zDenomRaw_castSucc_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) :
    zDenomRaw G (Nat.succ_pos N) p = zDenomRaw G.restrictInit hN (initVec p) := by
  have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
  rw [zDenomRaw_def, zDenomRaw_def, h0_eq, Fin.sum_univ_castSucc,
    pathWeightRaw_castSucc_last_of_last_eq_zero G hp_last ⟨0, hN⟩, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pathWeightRaw_castSucc_of_last_eq_zero G hp_last ⟨0, hN⟩ j,
    cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.rightEnd j.castSucc),
    cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd j.castSucc)]
  have hre : (⟨min (G.rightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
      G.restrictInit.rightEnd j := Fin.ext (restrictInit_rightEnd_val G j).symm
  have hpre : (⟨min (G.prevRightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
      G.restrictInit.prevRightEnd j := Fin.ext (restrictInit_prevRightEnd_val G j).symm
  rw [hre, hpre]

/-- Truncation formula for `zRaw` on the first $N$ vertices when $p_{N+1} = 0$ ($0 < N$). -/
theorem zRaw_castSucc_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    (a : Fin (N + 1) → ℝ) {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i : Fin N) :
    zRaw G (Nat.succ_pos N) a p i.castSucc =
      zRaw G.restrictInit hN (initVec a) (initVec p) i := by
  have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
  have hz0 : zRaw G (Nat.succ_pos N) a p ⟨0, Nat.succ_pos N⟩ =
      zRaw G.restrictInit hN (initVec a) (initVec p) ⟨0, hN⟩ := by
    rw [zRaw_zero, zRaw_zero, zDenomRaw_castSucc_of_last_eq_zero G hN hp_last, h0_eq,
      Fin.sum_univ_castSucc, pathWeightRaw_castSucc_last_of_last_eq_zero G hp_last ⟨0, hN⟩,
      zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pathWeightRaw_castSucc_of_last_eq_zero G hp_last ⟨0, hN⟩ j, ← stepDist_initVec a j,
      cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd j.castSucc)]
    have hpre : (⟨min (G.prevRightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
        G.restrictInit.prevRightEnd j := Fin.ext (restrictInit_prevRightEnd_val G j).symm
    rw [hpre]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    rw [hi0, ← h0_eq, hz0]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hipos' : 0 < i.castSucc.val := by simpa using hipos
    rw [zRaw_of_pos G (Nat.succ_pos N) a p hipos',
      zRaw_of_pos G.restrictInit hN (initVec a) (initVec p) hipos, hz0]
    have hstep : (∑ j : Fin (N + 1) with i.castSucc ≤ j,
          pathWeightRaw G p i.castSucc j * (stepDist a j / cumRate p (G.prevRightEnd j))) =
        ∑ j : Fin N with i ≤ j,
          pathWeightRaw G.restrictInit (initVec p) i j *
            (stepDist (initVec a) j / cumRate (initVec p) (G.restrictInit.prevRightEnd j)) := by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.le_last, ↓reduceIte,
        pathWeightRaw_castSucc_last_of_last_eq_zero G hp_last i, zero_mul, add_zero,
        Fin.castSucc_le_castSucc_iff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [pathWeightRaw_castSucc_of_last_eq_zero G hp_last i j, ← stepDist_initVec a j,
          cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd j.castSucc)]
        have hpre : (⟨min (G.prevRightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
            G.restrictInit.prevRightEnd j := Fin.ext (restrictInit_prevRightEnd_val G j).symm
        rw [hpre]
      · rfl
    have hrate : (∑ j : Fin (N + 1) with i.castSucc ≤ j,
          pathWeightRaw G p i.castSucc j *
            ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
              cumRate p (G.prevRightEnd j))) =
        ∑ j : Fin N with i ≤ j,
          pathWeightRaw G.restrictInit (initVec p) i j *
            ((cumRate (initVec p) (G.restrictInit.rightEnd j) -
                cumRate (initVec p) (G.restrictInit.prevRightEnd j)) /
              cumRate (initVec p) (G.restrictInit.prevRightEnd j)) := by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.le_last, ↓reduceIte,
        pathWeightRaw_castSucc_last_of_last_eq_zero G hp_last i, zero_mul, add_zero,
        Fin.castSucc_le_castSucc_iff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [pathWeightRaw_castSucc_of_last_eq_zero G hp_last i j,
          cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.rightEnd j.castSucc),
          cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd j.castSucc)]
        have hre : (⟨min (G.rightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
            G.restrictInit.rightEnd j := Fin.ext (restrictInit_rightEnd_val G j).symm
        have hpre : (⟨min (G.prevRightEnd j.castSucc).val (N - 1), by omega⟩ : Fin N) =
            G.restrictInit.prevRightEnd j := Fin.ext (restrictInit_prevRightEnd_val G j).symm
        rw [hre, hpre]
      · rfl
    rw [hstep, hrate]

/-- Truncation formula `zRaw G _ a p (Fin.last N) = d_{N+1} / q_N` when $p_{N+1} = 0$ ($0 < N$). -/
theorem zRaw_last_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1)) (hN : 0 < N)
    (a : Fin (N + 1) → ℝ) {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) :
    zRaw G (Nat.succ_pos N) a p (Fin.last N) =
      stepDist a (Fin.last N) / cumRate (initVec p) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  have hpos : 0 < (Fin.last N).val := by simpa using hN
  have hset : (Finset.univ.filter fun j : Fin (N + 1) ↦ Fin.last N ≤ j) = {Fin.last N} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last j) h, fun h ↦ h ▸ le_rfl⟩
  have hpre_ge : N - 1 ≤ (G.prevRightEnd (Fin.last N)).val := by
    rw [DCGraph.prevRightEnd_def]
    simp only [Fin.val_last, hN.ne', ↓reduceDIte]
    have hle := Fin.le_def.mp (G.le_rightEnd ⟨N - 1, by omega⟩)
    simpa using hle
  have hcum_last : cumRate p (Fin.last N) =
      cumRate (initVec p) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    rw [cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (Fin.last N)]
    congr 1; ext; simp
  have hcum_pre : cumRate p (G.prevRightEnd (Fin.last N)) =
      cumRate (initVec p) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    rw [cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd (Fin.last N))]
    congr 1; ext; dsimp; omega
  rw [zRaw_of_pos G (Nat.succ_pos N) a p hpos, hset, Finset.sum_singleton, Finset.sum_singleton,
    pathWeightRaw_self, DCGraph.rightEnd_last, hcum_last, hcum_pre, sub_self, zero_div, mul_zero,
    mul_zero, sub_zero, one_mul]

/-- Initial-component invariance of `zDenomRaw`: if `G₁` and `G₂` share the same connected
component of vertex `0`, then `zDenomRaw G₁ hN p = zDenomRaw G₂ hN p`. -/
theorem zDenomRaw_congr_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (p : Fin N → ℝ) :
    zDenomRaw G₁ hN p = zDenomRaw G₂ hN p := by
  rw [zDenomRaw_def, zDenomRaw_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ j
  · rw [pathWeightRaw_zero_congr_of_zeroComponent_eq hN hcomp p j,
      rightEnd_eq_of_zeroComponent_eq hN hcomp hj,
      prevRightEnd_eq_of_zeroComponent_eq hN hcomp hj]
  · have hj₂ : ¬ G₂.toSimpleGraph.Reachable ⟨0, hN⟩ j := by
      rwa [← G₂.mem_zeroComponent_fst hN, ← hcomp, G₁.mem_zeroComponent_fst hN]
    rw [pathWeightRaw_zero_of_not_reachable G₁ hN p hj,
      pathWeightRaw_zero_of_not_reachable G₂ hN p hj₂, zero_mul, zero_mul]

/-- Initial-component invariance of `zRaw` at index `⟨0, hN⟩`. -/
theorem zRaw_zero_congr_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (a p : Fin N → ℝ) :
    zRaw G₁ hN a p ⟨0, hN⟩ = zRaw G₂ hN a p ⟨0, hN⟩ := by
  rw [zRaw_zero, zRaw_zero, zDenomRaw_congr_of_zeroComponent_eq hN hcomp p]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ j
  · rw [pathWeightRaw_zero_congr_of_zeroComponent_eq hN hcomp p j,
      prevRightEnd_eq_of_zeroComponent_eq hN hcomp hj]
  · have hj₂ : ¬ G₂.toSimpleGraph.Reachable ⟨0, hN⟩ j := by
      rwa [← G₂.mem_zeroComponent_fst hN, ← hcomp, G₁.mem_zeroComponent_fst hN]
    rw [pathWeightRaw_zero_of_not_reachable G₁ hN p hj,
      pathWeightRaw_zero_of_not_reachable G₂ hN p hj₂, zero_mul, zero_mul]

/-- Initial-component invariance of $z_1^{(G)}$ on `ParamSpace N`: if `G₁` and `G₂` have the same
connected component of vertex `0`, then `zFormula G₁ w hN ⟨0, hN⟩ = zFormula G₂ w hN ⟨0, hN⟩`. -/
theorem zFormula_zero_congr_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (w : ParamSpace N) :
    zFormula G₁ w hN ⟨0, hN⟩ = zFormula G₂ w hN ⟨0, hN⟩ :=
  zRaw_zero_congr_of_zeroComponent_eq hN hcomp w.loc w.rate

end RationalFormulas

/-! ### 3. Unique solvability of $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ -/

noncomputable section UniqueSolution

private lemma sum_le_sub_sum_le_of_le {N : ℕ} (ζ : Fin N → ℝ) {i j : Fin N} (hij : i ≤ j) :
    (∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) =
      - ∑ l : Fin N with i < l ∧ l ≤ j, ζ l := by
  have hsub : (Finset.univ.filter fun l : Fin N ↦ l ≤ i) ⊆
      (Finset.univ.filter fun l : Fin N ↦ l ≤ j) := fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans hij
  have hsdiff : (Finset.univ.filter fun l : Fin N ↦ l ≤ j) \
      (Finset.univ.filter fun l : Fin N ↦ l ≤ i) =
      (Finset.univ.filter fun l : Fin N ↦ i < l ∧ l ≤ j) := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hadd := Finset.sum_sdiff hsub (f := ζ)
  rw [hsdiff] at hadd
  linarith

private lemma sum_rate_Icc_eq_cum_sub_pref {N : ℕ} (w : ParamSpace N) (b : Fin N) {k : ℕ}
    (hk : k ≤ b.val + 1) :
    (∑ j : Fin N with k ≤ j.val ∧ j.val ≤ b.val, w.rate j) = w.cum b - w.pref k := by
  rw [← w.cumRate_rate, ← w.prefixRate_rate, ← prefixRate_succ_eq_cumRate w.rate b,
    prefixRate_def, prefixRate_def]
  have hsub : (Finset.univ.filter fun j : Fin N ↦ j.val < k) ⊆
      (Finset.univ.filter fun j : Fin N ↦ j.val < b.val + 1) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have hsdiff : (Finset.univ.filter fun j : Fin N ↦ j.val < b.val + 1) \
      (Finset.univ.filter fun j : Fin N ↦ j.val < k) =
      (Finset.univ.filter fun j : Fin N ↦ k ≤ j.val ∧ j.val ≤ b.val) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hadd := Finset.sum_sdiff hsub (f := w.rate)
  rw [hsdiff] at hadd
  linarith

private lemma stepDist_sysRhs {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (ζ : Fin N → ℝ) (i : Fin N) :
    stepDist (fun k : Fin N ↦ ∑ j : Fin N with j ≤ G.rightEnd k,
        w.rate j * ((∑ l : Fin N with l ≤ k, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)) i =
      (w.cum (G.rightEnd i) - w.cum (G.prevRightEnd i)) * ζ ⟨0, hN⟩ +
        w.cum (G.prevRightEnd i) * ζ i -
        ∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i,
          (w.cum (G.rightEnd i) - w.pref (max j.val ((G.prevRightEnd i).val + 1))) * ζ j := by
  set R : Fin N → ℝ := fun k ↦ ∑ j : Fin N with j ≤ G.rightEnd k,
    w.rate j * ((∑ l : Fin N with l ≤ k, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
    subst hi_eq
    have hpre0 : G.prevRightEnd ⟨0, hN⟩ = ⟨0, hN⟩ := by simp [DCGraph.prevRightEnd_def]
    rw [stepDist_mk_zero, hpre0]
    have hR0 : R ⟨0, hN⟩ =
        w.cum (G.rightEnd ⟨0, hN⟩) * ζ ⟨0, hN⟩ -
          ∑ j : Fin N with j ≤ G.rightEnd ⟨0, hN⟩,
            ∑ l : Fin N with ⟨0, hN⟩ < l ∧ l ≤ j, w.rate j * ζ l := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ G.rightEnd ⟨0, hN⟩),
          w.rate j * ((∑ l : Fin N with l ≤ ⟨0, hN⟩, ζ l) -
              (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩) =
            w.rate j * ζ ⟨0, hN⟩ -
              ∑ l : Fin N with ⟨0, hN⟩ < l ∧ l ≤ j, w.rate j * ζ l := fun j _ ↦ by
        have h0j : (⟨0, hN⟩ : Fin N) ≤ j := Fin.le_def.mpr (Nat.zero_le _)
        rw [sum_le_sub_sum_le_of_le ζ h0j, ← Finset.mul_sum]
        ring
      dsimp only [R]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← w.cumRate_rate,
        cumRate_def]
    have hswap : (∑ j : Fin N with j ≤ G.rightEnd ⟨0, hN⟩,
          ∑ l : Fin N with ⟨0, hN⟩ < l ∧ l ≤ j, w.rate j * ζ l) =
        ∑ l : Fin N with ⟨0, hN⟩ < l ∧ l ≤ G.rightEnd ⟨0, hN⟩,
          (w.cum (G.rightEnd ⟨0, hN⟩) - w.pref (max l.val 1)) * ζ l := by
      simp_rw [Finset.sum_filter]
      have hite : ∀ j l : Fin N,
          (if j ≤ G.rightEnd ⟨0, hN⟩ then
              ∑ x : Fin N, if ⟨0, hN⟩ < x ∧ x ≤ j then w.rate j * ζ x else 0
            else 0) =
            ∑ x : Fin N,
              if (⟨0, hN⟩ < x ∧ x ≤ G.rightEnd ⟨0, hN⟩) ∧
                  (max x.val 1 ≤ j.val ∧ j.val ≤ (G.rightEnd ⟨0, hN⟩).val) then
                w.rate j * ζ x
              else 0 := fun j _ ↦ by
        split_ifs with hj
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hjv := Fin.le_def.mp hj
          by_cases h1 : ⟨0, hN⟩ < x ∧ x ≤ j
          · have h2 : (⟨0, hN⟩ < x ∧ x ≤ G.rightEnd ⟨0, hN⟩) ∧
                (max x.val 1 ≤ j.val ∧ j.val ≤ (G.rightEnd ⟨0, hN⟩).val) := by
              have hx1 := Fin.lt_def.mp h1.1
              have hx2 := Fin.le_def.mp h1.2
              exact ⟨⟨h1.1, h1.2.trans hj⟩, ⟨by omega, hjv⟩⟩
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h2 : ¬ ((⟨0, hN⟩ < x ∧ x ≤ G.rightEnd ⟨0, hN⟩) ∧
                (max x.val 1 ≤ j.val ∧ j.val ≤ (G.rightEnd ⟨0, hN⟩).val)) := by
              rintro ⟨⟨hx1, _⟩, hmax, _⟩
              exact h1 ⟨hx1, Fin.le_def.mpr (by omega)⟩
            rw [ite_eq_right h1, ite_eq_right h2]
        · symm
          refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
          exact absurd (Fin.le_def.mpr h.2.2) hj
      rw [Finset.sum_congr rfl fun j _ ↦ hite j ⟨0, hN⟩, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · have hinner : (∑ j : Fin N,
            if (⟨0, hN⟩ < l ∧ l ≤ G.rightEnd ⟨0, hN⟩) ∧
                (max l.val 1 ≤ j.val ∧ j.val ≤ (G.rightEnd ⟨0, hN⟩).val) then
              w.rate j * ζ l
            else 0) =
          (∑ j : Fin N with max l.val 1 ≤ j.val ∧ j.val ≤ (G.rightEnd ⟨0, hN⟩).val,
            w.rate j) * ζ l := by
          rw [Finset.sum_mul, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hl]
        rw [hinner, sum_rate_Icc_eq_cum_sub_pref w (G.rightEnd ⟨0, hN⟩) (by
          have := Fin.le_def.mp hl.2; omega)]
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [hl]
    rw [hR0, hswap]
    dsimp
    ring
  · rw [stepDist_of_val_ne_zero R hi0]
    let i' : Fin N := ⟨i.val - 1, by omega⟩
    have hpre : G.prevRightEnd i = G.rightEnd i' := by simp [DCGraph.prevRightEnd_def, hi0, i']
    have hle_re : G.rightEnd i' ≤ G.rightEnd i :=
      G.rightEnd_mono (Fin.le_def.mpr (by dsimp [i']; omega))
    have hsub : (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i') ⊆
        (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hle_re
    have hsdiff : (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i) \
        (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i') =
        (Finset.univ.filter fun j : Fin N ↦ G.prevRightEnd i < j ∧ j ≤ G.rightEnd i) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le, hpre]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have hsplit := (Finset.sum_sdiff hsub (f := fun j ↦
      w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩))).symm
    rw [hsdiff] at hsplit
    have hdiff_i : (∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ i', ζ l) = ζ i := by
      have hins : (Finset.univ.filter fun l : Fin N ↦ l ≤ i) =
          insert i (Finset.univ.filter fun l : Fin N ↦ l ≤ i') := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff, i']
        omega
      have hnot : i ∉ Finset.univ.filter (fun l : Fin N ↦ l ≤ i') := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']
        omega
      rw [hins, Finset.sum_insert hnot]
      ring
    have hpart1 : (∑ j : Fin N with j ≤ G.rightEnd i',
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) -
            (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)) - R i' =
        w.cum (G.prevRightEnd i) * ζ i := by
      dsimp only [R]
      rw [← Finset.sum_sub_distrib]
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ G.rightEnd i'),
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) -
              (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩) -
            w.rate j * ((∑ l : Fin N with l ≤ i', ζ l) -
              (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩) =
          w.rate j * ζ i := fun j _ ↦ by
        calc
          _ = w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) - (∑ l : Fin N with l ≤ i', ζ l)) := by
            ring
          _ = w.rate j * ζ i := by rw [hdiff_i]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hpre, ← w.cumRate_rate, cumRate_def]
    have hpart2 : (∑ j : Fin N with G.prevRightEnd i < j ∧ j ≤ G.rightEnd i,
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) -
            (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)) =
        (w.cum (G.rightEnd i) - w.cum (G.prevRightEnd i)) * ζ ⟨0, hN⟩ -
          ∑ l : Fin N with i < l ∧ l ≤ G.rightEnd i,
            (w.cum (G.rightEnd i) - w.pref (max l.val ((G.prevRightEnd i).val + 1))) * ζ l := by
      have hterm : ∀ j ∈ Finset.univ.filter
            (fun j : Fin N ↦ G.prevRightEnd i < j ∧ j ≤ G.rightEnd i),
          w.rate j * ((∑ l : Fin N with l ≤ i, ζ l) -
              (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩) =
            w.rate j * ζ ⟨0, hN⟩ -
              ∑ l : Fin N with i < l ∧ l ≤ j, w.rate j * ζ l := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hij : i ≤ j := by
          have hi'_re := Fin.le_def.mp (G.le_rightEnd i')
          have hlt := Fin.lt_def.mp (hpre ▸ hj.1)
          exact Fin.le_def.mpr (by dsimp [i'] at hi'_re hlt; omega)
        rw [sum_le_sub_sum_le_of_le ζ hij, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hcum_diff : (∑ j : Fin N with G.prevRightEnd i < j ∧ j ≤ G.rightEnd i, w.rate j) =
          w.cum (G.rightEnd i) - w.cum (G.prevRightEnd i) := by
        rw [← w.pref_succ_eq_cum (G.prevRightEnd i), ← sum_rate_Icc_eq_cum_sub_pref w (G.rightEnd i)
          (by have := Fin.le_def.mp (G.prevRightEnd_le_rightEnd i); omega)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
        omega
      rw [hcum_diff]
      congr 1
      simp_rw [Finset.sum_filter]
      have hite : ∀ j : Fin N,
          (if G.prevRightEnd i < j ∧ j ≤ G.rightEnd i then
              ∑ l : Fin N, if i < l ∧ l ≤ j then w.rate j * ζ l else 0
            else 0) =
            ∑ l : Fin N,
              if (i < l ∧ l ≤ G.rightEnd i) ∧
                  (max l.val ((G.prevRightEnd i).val + 1) ≤ j.val ∧
                    j.val ≤ (G.rightEnd i).val) then
                w.rate j * ζ l
              else 0 := fun j ↦ by
        split_ifs with hj
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hj1 := Fin.lt_def.mp hj.1
          have hj2 := Fin.le_def.mp hj.2
          by_cases h1 : i < l ∧ l ≤ j
          · have h2 : (i < l ∧ l ≤ G.rightEnd i) ∧
                (max l.val ((G.prevRightEnd i).val + 1) ≤ j.val ∧
                  j.val ≤ (G.rightEnd i).val) := by
              have hl2 := Fin.le_def.mp h1.2
              exact ⟨⟨h1.1, h1.2.trans hj.2⟩, ⟨by omega, hj2⟩⟩
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h2 : ¬ ((i < l ∧ l ≤ G.rightEnd i) ∧
                (max l.val ((G.prevRightEnd i).val + 1) ≤ j.val ∧
                  j.val ≤ (G.rightEnd i).val)) := by
              rintro ⟨⟨hl1, _⟩, hmax, _⟩
              exact h1 ⟨hl1, Fin.le_def.mpr (by omega)⟩
            rw [ite_eq_right h1, ite_eq_right h2]
        · symm
          refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
          exact absurd ⟨Fin.lt_def.mpr (by omega), Fin.le_def.mpr h.2.2⟩ hj
      rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · have hinner : (∑ j : Fin N,
            if (i < l ∧ l ≤ G.rightEnd i) ∧
                (max l.val ((G.prevRightEnd i).val + 1) ≤ j.val ∧
                  j.val ≤ (G.rightEnd i).val) then
              w.rate j * ζ l
            else 0) =
          (∑ j : Fin N with max l.val ((G.prevRightEnd i).val + 1) ≤ j.val ∧
              j.val ≤ (G.rightEnd i).val, w.rate j) * ζ l := by
          rw [Finset.sum_mul, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hl]
        rw [hinner, sum_rate_Icc_eq_cum_sub_pref w (G.rightEnd i) (by
          have h1 := Fin.le_def.mp hl.2
          have h2 := Fin.le_def.mp (G.prevRightEnd_le_rightEnd i)
          omega)]
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [hl]
    change R i - R i' = _
    rw [show R i = _ from hsplit, add_sub_assoc, hpart1, hpart2]
    ring

/-- Row-difference reformulation of $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ in terms of
step distances $d_i = a_i - a_{i-1}$. -/
theorem isLinearSystemSol_iff_step {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (ζ : Fin N → ℝ) :
    IsLinearSystemSol G w hN ζ ↔
      ∀ i : Fin N, w.step i =
        (w.cum (G.rightEnd i) - w.cum (G.prevRightEnd i)) * ζ ⟨0, hN⟩ +
          w.cum (G.prevRightEnd i) * ζ i -
          ∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i,
            (w.cum (G.rightEnd i) - w.pref (max j.val ((G.prevRightEnd i).val + 1))) * ζ j := by
  set R : Fin N → ℝ := fun k ↦ ∑ j : Fin N with j ≤ G.rightEnd k,
    w.rate j * ((∑ l : Fin N with l ≤ k, ζ l) - (∑ l : Fin N with l ≤ j, ζ l) + ζ ⟨0, hN⟩)
  have heq : IsLinearSystemSol G w hN ζ ↔ w.loc = R := funext_iff.symm
  have hbij : w.loc = R ↔ stepDist w.loc = stepDist R :=
    ⟨congrArg stepDist, fun h ↦ by
      rw [← partialSumDist_stepDist w.loc, ← partialSumDist_stepDist R, h]⟩
  rw [heq, hbij, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [w.stepDist_loc, stepDist_sysRhs G w hN ζ i]

private lemma sum_edgeWeight_mul_sum_pathWeight {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (α : Fin N → ℝ) (i : Fin N) :
    (∑ h : Fin N with i < h ∧ h ≤ G.rightEnd i,
        edgeWeight G w i h * ∑ j : Fin N with h ≤ j, pathWeight G w h j * α j) =
      ∑ j : Fin N with i < j, pathWeight G w i j * α j := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  have hite : ∀ h : Fin N,
      (if i < h ∧ h ≤ G.rightEnd i then
          ∑ j : Fin N, if h ≤ j then edgeWeight G w i h * (pathWeight G w h j * α j) else 0
        else 0) =
        ∑ j : Fin N,
          if i < j ∧ (i < h ∧ h ≤ min j (G.rightEnd i)) then
            (edgeWeight G w i h * pathWeight G w h j) * α j
          else 0 := fun h ↦ by
    split_ifs with hh
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : h ≤ j
      · have h2 : i < j ∧ (i < h ∧ h ≤ min j (G.rightEnd i)) :=
          ⟨hh.1.trans_le h1, hh.1, le_min h1 hh.2⟩
        rw [ite_eq_left h1, ite_eq_left h2, mul_assoc]
      · have h2 : ¬ (i < j ∧ (i < h ∧ h ≤ min j (G.rightEnd i))) := by
          rintro ⟨_, _, hm⟩
          exact h1 (le_min_iff.mp hm).1
        rw [ite_eq_right h1, ite_eq_right h2]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      simp only [le_min_iff] at h
      exact absurd ⟨h.2.1, h.2.2.2⟩ hh
  rw [Finset.sum_congr rfl fun h _ ↦ hite h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hinner : (∑ h : Fin N,
        if i < j ∧ (i < h ∧ h ≤ min j (G.rightEnd i)) then
          (edgeWeight G w i h * pathWeight G w h j) * α j
        else 0) =
      (∑ h : Fin N with i < h ∧ h ≤ min j (G.rightEnd i),
        edgeWeight G w i h * pathWeight G w h j) * α j := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun h _ ↦ by simp [hj]
    rw [hinner, ← pathWeight_eq_sum_min_rightEnd G w hj]
  · exact Finset.sum_eq_zero fun h _ ↦ by simp [hj]

private lemma upperTriangular_pathWeight_iff {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (α ζ : Fin N → ℝ) :
    (∀ i : Fin N, α i = ζ i - ∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i,
        edgeWeight G w i j * ζ j) ↔
      ∀ i : Fin N, ζ i = ∑ j : Fin N with i ≤ j, pathWeight G w i j * α j := by
  constructor
  · intro hsys
    suffices ∀ (d : ℕ) (i : Fin N), N - 1 - i.val ≤ d →
        ζ i = ∑ j : Fin N with i ≤ j, pathWeight G w i j * α j from
      fun i ↦ this (N - 1 - i.val) i le_rfl
    intro d
    induction d with
    | zero =>
      intro i hd
      have hno_gt : (Finset.univ.filter fun j : Fin N ↦ i < j ∧ j ≤ G.rightEnd i) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Fin.lt_def]
        have hj := j.isLt
        omega
      have hle_eq : (Finset.univ.filter fun j : Fin N ↦ i ≤ j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        have hj := j.isLt; have hi := i.isLt
        omega
      have hα := hsys i
      rw [hno_gt, Finset.sum_empty, sub_zero] at hα
      rw [hle_eq, Finset.sum_singleton, pathWeight_self, one_mul, hα]
    | succ d ih =>
      intro i hd
      have hα := hsys i
      have hcongr : ∀ h ∈ Finset.univ.filter (fun h : Fin N ↦ i < h ∧ h ≤ G.rightEnd i),
          edgeWeight G w i h * ζ h =
            edgeWeight G w i h * ∑ j : Fin N with h ≤ j, pathWeight G w h j * α j := by
        intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        have hlt := Fin.lt_def.mp hh.1
        rw [ih h (by omega)]
      have hsum := Finset.sum_congr rfl hcongr
      rw [sum_edgeWeight_mul_sum_pathWeight G w α i] at hsum
      have hins : (Finset.univ.filter fun j : Fin N ↦ i ≤ j) =
          insert i (Finset.univ.filter fun j : Fin N ↦ i < j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ eq_or_lt_of_le h |>.imp Eq.symm id,
          fun h ↦ h.elim (fun heq ↦ heq.symm.le) le_of_lt⟩
      have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ i < j) := by simp
      rw [hins, Finset.sum_insert hnot, pathWeight_self, one_mul]
      linarith
  · intro hζ i
    have hcongr : ∀ h ∈ Finset.univ.filter (fun h : Fin N ↦ i < h ∧ h ≤ G.rightEnd i),
        edgeWeight G w i h * ζ h =
          edgeWeight G w i h * ∑ j : Fin N with h ≤ j, pathWeight G w h j * α j :=
      fun h _ ↦ by rw [hζ h]
    rw [Finset.sum_congr rfl hcongr, sum_edgeWeight_mul_sum_pathWeight G w α i, hζ i]
    have hins : (Finset.univ.filter fun j : Fin N ↦ i ≤ j) =
        insert i (Finset.univ.filter fun j : Fin N ↦ i < j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ eq_or_lt_of_le h |>.imp Eq.symm id,
        fun h ↦ h.elim (fun heq ↦ heq.symm.le) le_of_lt⟩
    have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ i < j) := by simp
    rw [hins, Finset.sum_insert hnot, pathWeight_self, one_mul]
    ring

/-- Upper-triangular path-weight representation of solutions of
$\mathcal{S}^{(G)}(\underline{a}, \underline{p})$. -/
theorem isLinearSystemSol_iff_sum_pathWeight {N : ℕ} (G : DCGraph N) (w : ParamSpace N)
    (hN : 0 < N) (ζ : Fin N → ℝ) :
    IsLinearSystemSol G w hN ζ ↔
      ∀ i : Fin N, ζ i =
        ∑ j : Fin N with i ≤ j, pathWeight G w i j *
          ((w.step j - (w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) * ζ ⟨0, hN⟩) /
            w.cum (G.prevRightEnd j)) := by
  set α : Fin N → ℝ := fun j ↦
    (w.step j - (w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) * ζ ⟨0, hN⟩) /
      w.cum (G.prevRightEnd j)
  rw [isLinearSystemSol_iff_step, ← upperTriangular_pathWeight_iff G w α ζ]
  refine forall_congr' fun i ↦ ?_
  have hq : w.cum (G.prevRightEnd i) ≠ 0 := (w.cum_pos (G.prevRightEnd i)).ne'
  have hew : (∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i,
        (w.cum (G.rightEnd i) - w.pref (max j.val ((G.prevRightEnd i).val + 1))) * ζ j) =
      w.cum (G.prevRightEnd i) *
        ∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i, edgeWeight G w i j * ζ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hadj : G.adj i j := DCGraph.adj_iff_lt_and_le_rightEnd.mpr hj
    rw [edgeWeight_of_adj w hadj]
    field_simp [hq]
  rw [hew]
  dsimp only [α]
  constructor <;> intro h
  · field_simp [hq]; linarith
  · have hmul : ((w.step i - (w.cum (G.rightEnd i) - w.cum (G.prevRightEnd i)) * ζ ⟨0, hN⟩) /
        w.cum (G.prevRightEnd i)) * w.cum (G.prevRightEnd i) =
        (ζ i - ∑ j : Fin N with i < j ∧ j ≤ G.rightEnd i, edgeWeight G w i j * ζ j) *
          w.cum (G.prevRightEnd i) := congrArg (· * w.cum (G.prevRightEnd i)) h
    rw [div_mul_cancel₀ _ hq] at hmul
    linarith

/-- A vector `ζ : Fin N → ℝ` solves $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ if and only
if `ζ = zFormula G w hN`. -/
theorem isLinearSystemSol_iff_eq_zFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N)
    (ζ : Fin N → ℝ) :
    IsLinearSystemSol G w hN ζ ↔ ζ = zFormula G w hN := by
  rw [isLinearSystemSol_iff_sum_pathWeight]
  have hexpand : ∀ (z0 : ℝ) (i : Fin N),
      (∑ j : Fin N with i ≤ j, pathWeight G w i j *
          ((w.step j - (w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) * z0) /
            w.cum (G.prevRightEnd j))) =
        (∑ j : Fin N with i ≤ j, pathWeight G w i j * (w.step j / w.cum (G.prevRightEnd j))) -
          z0 * ∑ j : Fin N with i ≤ j, pathWeight G w i j *
            ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j)) := by
    intro z0 i
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand (ζ ⟨0, hN⟩)]
  constructor
  · intro h
    have h0 := h ⟨0, hN⟩
    have huniv : (Finset.univ.filter fun j : Fin N ↦ (⟨0, hN⟩ : Fin N) ≤ j) = Finset.univ := by
      ext j; simp [Fin.le_def]
    rw [huniv] at h0
    have hden_pos : 0 < zDenom G w hN := zDenom_pos G w hN
    have hden_eq : zDenom G w hN =
        1 + ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j *
          ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j)) := by
      simp only [zDenom_def, zDenomRaw_def, pathWeight_def, w.cumRate_rate]
    have hz0 : ζ ⟨0, hN⟩ = zFormula G w hN ⟨0, hN⟩ := by
      rw [zFormula_zero, ← hden_eq, eq_div_iff hden_pos.ne']
      rw [hden_eq]
      linarith
    ext i
    rw [h i, hz0, zFormula_eq_sub G w hN i]
  · rintro rfl i
    exact zFormula_eq_sub G w hN i

/-- `zFormula G w hN` solves the linear system $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$. -/
theorem isLinearSystemSol_zFormula {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    IsLinearSystemSol G w hN (zFormula G w hN) :=
  (isLinearSystemSol_iff_eq_zFormula G w hN (zFormula G w hN)).mpr rfl

/-- Unique solvability of the linear system $\mathcal{S}^{(G)}(\underline{a}, \underline{p})$ for
every $G \in \mathrm{DC}_N$ and $w \in P^{2N}$ ($0 < N$). -/
theorem existsUnique_isLinearSystemSol {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (hN : 0 < N) :
    ∃! ζ : Fin N → ℝ, IsLinearSystemSol G w hN ζ :=
  ⟨zFormula G w hN, isLinearSystemSol_zFormula G w hN,
    fun _ h ↦ (isLinearSystemSol_iff_eq_zFormula G w hN _).mp h⟩

end UniqueSolution

/-! ### 4. Reduced system and closed-form speed formulas ($K_N$ and $L_N$) -/

noncomputable section ReducedAndExamples

/-- The reduced vertex set $B = \{i \in \mathrm{Fin}\,N \mid b_G(i - 1) \neq b_G(i)\}$ (with the
convention $b_G(-1) = 0$ in 0-indexed coordinates, i.e. `G.prevRightEnd 0 = 0`). -/
def reduxVertices {N : ℕ} (G : DCGraph N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ G.prevRightEnd i ≠ G.rightEnd i

/-- Definitional formula for `reduxVertices`. -/
theorem reduxVertices_def {N : ℕ} (G : DCGraph N) :
    reduxVertices G = Finset.univ.filter fun i ↦ G.prevRightEnd i ≠ G.rightEnd i := by rfl

@[simp, grind =]
theorem mem_reduxVertices_iff {N : ℕ} {G : DCGraph N} {i : Fin N} :
    i ∈ reduxVertices G ↔ G.prevRightEnd i ≠ G.rightEnd i := by
  simp [reduxVertices]

/-- Membership in `reduxVertices G` is equivalent to strict inequality
`G.prevRightEnd i < G.rightEnd i`. -/
theorem mem_reduxVertices_iff_lt {N : ℕ} {G : DCGraph N} {i : Fin N} :
    i ∈ reduxVertices G ↔ G.prevRightEnd i < G.rightEnd i := by
  rw [mem_reduxVertices_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (G.prevRightEnd_le_rightEnd i) hne, ne_of_lt⟩

/-- For every vertex `i ∉ reduxVertices G`, `zRaw G hN a p i` simplifies to
`stepDist a i / cumRate p (G.prevRightEnd i)`. -/
theorem zRaw_of_notMem_reduxVertices {N : ℕ} {G : DCGraph N} (hN : 0 < N) (a p : Fin N → ℝ)
    {i : Fin N} (hi : i ∉ reduxVertices G) :
    zRaw G hN a p i = stepDist a i / cumRate p (G.prevRightEnd i) := by
  have heq : G.prevRightEnd i = G.rightEnd i := not_ne_iff.mp (mt mem_reduxVertices_iff.mpr hi)
  have hstep : (∑ j : Fin N with i ≤ j,
        pathWeightRaw G p i j * (stepDist a j / cumRate p (G.prevRightEnd j))) =
      stepDist a i / cumRate p (G.prevRightEnd i) := by
    rw [Finset.sum_eq_single i]
    · rw [pathWeightRaw_self, one_mul]
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [pathWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p heq
        (lt_of_le_of_ne hj (Ne.symm hne)), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩) hnot
  have hrate : (∑ j : Fin N with i ≤ j,
        pathWeightRaw G p i j *
          ((cumRate p (G.rightEnd j) - cumRate p (G.prevRightEnd j)) /
            cumRate p (G.prevRightEnd j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [heq, sub_self, zero_div, mul_zero]
    · rw [pathWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p heq hlt, zero_mul]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
    subst hi_eq
    have huniv : (Finset.univ.filter fun j : Fin N ↦ (⟨0, hN⟩ : Fin N) ≤ j) = Finset.univ := by
      ext j; simp [Fin.le_def]
    rw [huniv] at hstep hrate
    rw [zRaw_zero, zDenomRaw_def, hstep, hrate, add_zero, div_one]
  · rw [zRaw_of_pos G hN a p (Nat.pos_of_ne_zero hi0), hstep, hrate, mul_zero, sub_zero]

/-- For every vertex `i ∉ reduxVertices G`, $z_i^{(G)}(w) = d_i / q_{b_G(i - 1)}$. -/
theorem zFormula_of_notMem_reduxVertices {N : ℕ} {G : DCGraph N} (w : ParamSpace N) (hN : 0 < N)
    {i : Fin N} (hi : i ∉ reduxVertices G) :
    zFormula G w hN i = w.step i / w.cum (G.prevRightEnd i) := by
  rw [zFormula_def, zRaw_of_notMem_reduxVertices hN w.loc w.rate hi, w.stepDist_loc, w.cumRate_rate]

/-- Structural characterization of `reduxVertices G`: a vertex `i` belongs to `reduxVertices G`
iff either `i` is the source vertex of a maximal edge of `G` (`i < G.rightEnd i`) or `0 < i.val`
and `i` is isolated in the underlying undirected graph `G.toSimpleGraph`. -/
theorem mem_reduxVertices_iff_maximalEdges_or_isolated {N : ℕ} {G : DCGraph N} {i : Fin N} :
    i ∈ reduxVertices G ↔
      (∃ e ∈ G.maximalEdges, e.src = i) ∨
        (0 < i.val ∧ ∀ j : Fin N, ¬ G.toSimpleGraph.Adj i j) := by
  rw [mem_reduxVertices_iff_lt]
  rcases eq_or_lt_of_le (G.le_rightEnd i) with hre_eq | hre_lt
  · have hno_max : ¬ ∃ e ∈ G.maximalEdges, e.src = i := by
      rintro ⟨e, he, rfl⟩
      have hle := DCGraph.mem_edges_iff_le_rightEnd.mp (G.maximalEdges_subset_edges he)
      rw [← hre_eq] at hle
      exact (e.src_lt_dst.trans_le hle).false
    rw [or_iff_right hno_max]
    by_cases hi0 : i.val = 0
    · have hpre0 : G.prevRightEnd i = i := by
        rw [DCGraph.prevRightEnd_def, dite_eq_left hi0]; exact Fin.ext hi0.symm
      rw [hpre0, ← hre_eq]
      simp [hi0]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      let i' : Fin N := ⟨i.val - 1, by omega⟩
      have hpre : G.prevRightEnd i = G.rightEnd i' := by
        simp [DCGraph.prevRightEnd_def, hi0, i']
      rw [hpre, ← hre_eq]
      refine ⟨fun hlt ↦ ⟨hipos, fun j hadj ↦ ?_⟩, fun ⟨_, hiso⟩ ↦ ?_⟩
      · rcases (G.toSimpleGraph_adj i j).mp hadj with hij | hji
        · have hle := (DCGraph.adj_iff_lt_and_le_rightEnd.mp hij).2
          rw [← hre_eq] at hle
          exact ((G.adj_lt hij).trans_le hle).false
        · have hj_le_i' : j ≤ i' := by
            have := Fin.lt_def.mp (G.adj_lt hji)
            exact Fin.le_def.mpr (by dsimp [i']; omega)
          have hle := (DCGraph.adj_iff_lt_and_le_rightEnd.mp hji).2.trans (G.rightEnd_mono hj_le_i')
          exact (hle.trans_lt hlt).false
      · by_contra! hge
        have hi'lt : i' < i := Fin.lt_def.mpr (by dsimp [i']; omega)
        have hadj : G.adj i' i := DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hi'lt, hge⟩
        exact hiso i' ((G.toSimpleGraph_adj i i').mpr (Or.inr hadj))
  · have hnot_iso : ¬ (0 < i.val ∧ ∀ j : Fin N, ¬ G.toSimpleGraph.Adj i j) := by
      rintro ⟨_, hiso⟩
      exact hiso (G.rightEnd i)
        ((G.toSimpleGraph_adj i (G.rightEnd i)).mpr
          (Or.inl (DCGraph.lt_rightEnd_iff_adj.mp hre_lt)))
    rw [or_iff_left hnot_iso]
    refine ⟨fun hprev ↦ ⟨DirectedEdge.mk' i (G.rightEnd i) hre_lt, ?_, DirectedEdge.src_mk' _ _ _⟩,
      ?_⟩
    · rw [DCGraph.mem_maximalEdges_iff_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
      exact ⟨rfl, hprev⟩
    · rintro ⟨e, he, rfl⟩
      exact (DCGraph.mem_maximalEdges_iff_rightEnd.mp he).2

/-- Closed-form value of $z_1^{(K_N)}$ on the complete graph `DCGraph.complete N`. -/
theorem zFormula_zero_complete {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    zFormula (DCGraph.complete N) w hN ⟨0, hN⟩ =
      (∑ j : Fin N, (w.cum ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ - w.pref j.val) * w.step j) /
        (w.cum ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) ^ 2 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hq0 : w.cum ⟨0, hN⟩ ≠ 0 := (w.cum_pos ⟨0, hN⟩).ne'
  have hqN : w.cum last ≠ 0 := (w.cum_pos last).ne'
  have hpre0 : (DCGraph.complete N).prevRightEnd ⟨0, hN⟩ = ⟨0, hN⟩ := by
    simp [DCGraph.prevRightEnd_def]
  have hnum : (∑ j : Fin N, pathWeight (DCGraph.complete N) w ⟨0, hN⟩ j *
        (w.step j / w.cum ((DCGraph.complete N).prevRightEnd j))) =
      (∑ j : Fin N, (w.cum last - w.pref j.val) * w.step j) / (w.cum ⟨0, hN⟩ * w.cum last) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
      subst hj_eq
      rw [pathWeight_self, hpre0, one_mul, Fin.val_mk, w.pref_zero, sub_zero]
      field_simp [hq0, hqN]
    · have hlt : (⟨0, hN⟩ : Fin N) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0)
      have hpre_j : (DCGraph.complete N).prevRightEnd j = last := by
        rw [DCGraph.prevRightEnd_def, dite_eq_right hj0, DCGraph.rightEnd_complete]
      rw [pathWeight_complete_of_lt w hlt, ite_eq_left rfl, hpre_j]
      change ((w.cum last - w.pref j.val) / w.cum ⟨0, hN⟩) * (w.step j / w.cum last) = _
      field_simp [hq0, hqN]
  have hden : 1 + (∑ j : Fin N, pathWeight (DCGraph.complete N) w ⟨0, hN⟩ j *
        ((w.cum ((DCGraph.complete N).rightEnd j) -
            w.cum ((DCGraph.complete N).prevRightEnd j)) /
          w.cum ((DCGraph.complete N).prevRightEnd j))) =
      w.cum last / w.cum ⟨0, hN⟩ := by
    have hsum : (∑ j : Fin N, pathWeight (DCGraph.complete N) w ⟨0, hN⟩ j *
          ((w.cum ((DCGraph.complete N).rightEnd j) -
              w.cum ((DCGraph.complete N).prevRightEnd j)) /
            w.cum ((DCGraph.complete N).prevRightEnd j))) =
        (w.cum last - w.cum ⟨0, hN⟩) / w.cum ⟨0, hN⟩ := by
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · rw [pathWeight_self, one_mul, hpre0, DCGraph.rightEnd_complete]
      · intro j _ hne
        have hj0 : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hpre_j : (DCGraph.complete N).prevRightEnd j = last := by
          rw [DCGraph.prevRightEnd_def, dite_eq_right hj0, DCGraph.rightEnd_complete]
        rw [hpre_j, DCGraph.rightEnd_complete]
        change pathWeight (DCGraph.complete N) w ⟨0, hN⟩ j *
          ((w.cum last - w.cum last) / w.cum last) = 0
        rw [sub_self, zero_div, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsum]
    field_simp [hq0]
    ring
  rw [zFormula_zero, hnum, hden]
  dsimp only [last] at hqN ⊢
  field_simp [hq0, hqN]

/-- Closed-form front-speed formula $1 / z_1^{(K_N)}$ on `DCGraph.complete N`. -/
theorem inv_zFormula_zero_complete {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    1 / zFormula (DCGraph.complete N) w hN ⟨0, hN⟩ =
      (w.cum ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) ^ 2 /
        ∑ j : Fin N, (w.cum ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ - w.pref j.val) * w.step j := by
  rw [zFormula_zero_complete w hN, one_div_div]

private lemma pathWeight_line_div_cum {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (j : Fin N) :
    pathWeight (DCGraph.line N) w ⟨0, hN⟩ j / w.cum j =
      (1 / w.rate ⟨0, hN⟩) * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h) := by
  have h0j : (⟨0, hN⟩ : Fin N) ≤ j := Fin.le_def.mpr (Nat.zero_le _)
  rw [pathWeight_line_of_le w h0j, Finset.prod_div_distrib]
  have hp_ins : (Finset.univ.filter fun h : Fin N ↦ h ≤ j) =
      insert ⟨0, hN⟩ (Finset.univ.filter fun k : Fin N ↦ ⟨0, hN⟩ < k ∧ k ≤ j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.le_def, Fin.ext_iff]
    omega
  have hp_not : (⟨0, hN⟩ : Fin N) ∉
      Finset.univ.filter (fun k : Fin N ↦ ⟨0, hN⟩ < k ∧ k ≤ j) := by simp
  have hq_ins : (Finset.univ.filter fun h : Fin N ↦ h ≤ j) =
      insert j (Finset.univ.filter fun h : Fin N ↦ ⟨0, hN⟩ ≤ h ∧ h < j) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.le_def, Fin.ext_iff]
    omega
  have hq_not : j ∉ Finset.univ.filter (fun h : Fin N ↦ ⟨0, hN⟩ ≤ h ∧ h < j) := by simp
  have hp_prod : (∏ h : Fin N with h ≤ j, w.rate h) =
      w.rate ⟨0, hN⟩ * ∏ k : Fin N with ⟨0, hN⟩ < k ∧ k ≤ j, w.rate k := by
    rw [hp_ins, Finset.prod_insert hp_not]
  have hq_prod : (∏ h : Fin N with h ≤ j, w.cum h) =
      w.cum j * ∏ h : Fin N with ⟨0, hN⟩ ≤ h ∧ h < j, w.cum h := by
    rw [hq_ins, Finset.prod_insert hq_not]
  have hp0_ne : w.rate ⟨0, hN⟩ ≠ 0 := (w.rate_pos ⟨0, hN⟩).ne'
  have hqj_ne : w.cum j ≠ 0 := (w.cum_pos j).ne'
  have hqprod_ne : (∏ h : Fin N with ⟨0, hN⟩ ≤ h ∧ h < j, w.cum h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ (w.cum_pos h).ne'
  rw [hp_prod, hq_prod]
  field_simp [hp0_ne, hqj_ne, hqprod_ne]

/-- Closed-form value of $z_1^{(L_N)}$ on the line graph `DCGraph.line N`. -/
theorem zFormula_zero_line {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    zFormula (DCGraph.line N) w hN ⟨0, hN⟩ =
      (∑ j : Fin N, w.step j * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h)) /
        ∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h) := by
  have hp0_ne : w.rate ⟨0, hN⟩ ≠ 0 := (w.rate_pos ⟨0, hN⟩).ne'
  have hnum : (∑ j : Fin N, pathWeight (DCGraph.line N) w ⟨0, hN⟩ j *
        (w.step j / w.cum ((DCGraph.line N).prevRightEnd j))) =
      (1 / w.rate ⟨0, hN⟩) *
        ∑ j : Fin N, w.step j * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [DCGraph.prevRightEnd_line,
      show pathWeight (DCGraph.line N) w ⟨0, hN⟩ j * (w.step j / w.cum j) =
        w.step j * (pathWeight (DCGraph.line N) w ⟨0, hN⟩ j / w.cum j) by ring,
      pathWeight_line_div_cum w hN j]
    ring
  have hden : 1 + (∑ j : Fin N, pathWeight (DCGraph.line N) w ⟨0, hN⟩ j *
        ((w.cum ((DCGraph.line N).rightEnd j) -
            w.cum ((DCGraph.line N).prevRightEnd j)) /
          w.cum ((DCGraph.line N).prevRightEnd j))) =
      (1 / w.rate ⟨0, hN⟩) *
        ∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h) := by
    have hsplit_j : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.filter fun j : Fin N ↦ 0 < j.val) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      omega
    have hnot0 : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ 0 < j.val) := by simp
    have hrhs : (∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h)) =
        w.rate ⟨0, hN⟩ +
          ∑ j : Fin N with 0 < j.val,
            w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h) := by
      conv_lhs =>
        arg 1
        rw [hsplit_j]
      rw [Finset.sum_insert hnot0]
      have hempty : (Finset.univ.filter fun h : Fin N ↦ h < ⟨0, hN⟩) = ∅ := by
        ext h; simp [Fin.lt_def]
      rw [hempty, Finset.prod_empty, mul_one]
    have hlhs : (∑ j : Fin N, pathWeight (DCGraph.line N) w ⟨0, hN⟩ j *
          ((w.cum ((DCGraph.line N).rightEnd j) -
              w.cum ((DCGraph.line N).prevRightEnd j)) /
            w.cum ((DCGraph.line N).prevRightEnd j))) =
        (1 / w.rate ⟨0, hN⟩) *
          ∑ j : Fin N with 0 < j.val,
            w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h) := by
      have hlhs1 : (∑ j : Fin N, pathWeight (DCGraph.line N) w ⟨0, hN⟩ j *
            ((w.cum ((DCGraph.line N).rightEnd j) -
                w.cum ((DCGraph.line N).prevRightEnd j)) /
              w.cum ((DCGraph.line N).prevRightEnd j))) =
          ∑ i : Fin N with i.val + 1 < N,
            (1 / w.rate ⟨0, hN⟩) *
              (w.rate (if hi : i.val + 1 < N then ⟨i.val + 1, hi⟩ else i) *
                ∏ h : Fin N with h ≤ i, (w.rate h / w.cum h)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [DCGraph.prevRightEnd_line, DCGraph.rightEnd_line]
        split_ifs with hi
        · have hcum_succ : w.cum ⟨i.val + 1, hi⟩ - w.cum i = w.rate ⟨i.val + 1, hi⟩ := by
            rw [w.cum_mk_succ i.val hi]; ring
          rw [hcum_succ,
            show pathWeight (DCGraph.line N) w ⟨0, hN⟩ i * (w.rate ⟨i.val + 1, hi⟩ / w.cum i) =
              w.rate ⟨i.val + 1, hi⟩ *
                (pathWeight (DCGraph.line N) w ⟨0, hN⟩ i / w.cum i) by ring,
            pathWeight_line_div_cum w hN i]
          ring
        · rw [sub_self, zero_div, mul_zero]
      rw [hlhs1, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (fun i : Fin N ↦ if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i)
        ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp [hi]
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        simp only [hi₁, hi₂, ↓reduceDIte, Fin.ext_iff] at heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have := j.isLt; omega
        · have hlt : (⟨j.val - 1, by omega⟩ : Fin N).val + 1 < N := by
            have := j.isLt; dsimp; omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext h
        simp only [hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          Fin.lt_def]
        omega
    rw [hlhs, hrhs, mul_add, one_div_mul_cancel hp0_ne]
  rw [zFormula_zero, hnum, hden, mul_div_mul_left _ _ (one_div_ne_zero hp0_ne)]

/-- Closed-form front-speed formula $1 / z_1^{(L_N)}$ on `DCGraph.line N`. -/
theorem inv_zFormula_zero_line {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    1 / zFormula (DCGraph.line N) w hN ⟨0, hN⟩ =
      (∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h)) /
        ∑ j : Fin N, w.step j * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h) := by
  rw [zFormula_zero_line w hN, one_div_div]

end ReducedAndExamples

end Papers.arxiv_2504_00301

end
