module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mao Shi, "Counterexamples to a Conjecture
   on First Derivative Bounds of Rational Bézier Curves", arXiv:2510.17300,
   https://arxiv.org/abs/2510.17300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Shared Definitions for Rational Bézier First-Derivative Bounds

Formalizes the shared definitions from Sections 1 and 3 of Mao Shi, *"Counterexamples to a
Conjecture on First Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`):
the adjacent weight-ratio variation `M`, the maximum control-polygon edge length, the Zhang--Ma
bounding expression and the Li et al. general-degree conjecture, the degree-`2n` rational Bézier
representation parameters of the first derivative (`ω^{[1]}_{i,2n}`, `R^{[1]}_{j,2n}`,
`R̂^{[1]}_{i,2n}`, `Q^{[1]}_{i,2n}`), and the degree-elevated derivative coefficients and
computable upper bound (`R̂^{[1]}_{i,2n+e}`, `ω^{[1]}_{i,2n+e}`, `Q^{[1]}_{i,2n+e}`).

## Main declarations

* `Papers.«arxiv-2510.17300».weightVariation`, `Papers.«arxiv-2510.17300».maxControlEdge`,
  `Papers.«arxiv-2510.17300».zhangMaBound`: weight variation measure `M`, maximum edge length of
  the control polygon, and conjectured derivative bound `n * M * max_i ‖r_{i+1} - r_i‖`.
* `Papers.«arxiv-2510.17300».LiConjectureAt`, `Papers.«arxiv-2510.17300».LiConjecture`: the
  conjecture of Li et al. (2013) specialized to `(n, d)` and universally quantified over all
  positive degrees `n` and ambient dimensions `d`.
* `Papers.«arxiv-2510.17300».derivWeightCoeff`, `Papers.«arxiv-2510.17300».derivIntermCtrl`,
  `Papers.«arxiv-2510.17300».derivElevCtrl`, `Papers.«arxiv-2510.17300».derivFinalCtrl`:
  constituent weights and control vectors for the explicit degree-`2n` rational Bézier
  representation of `r'(t)`.
* `Papers.«arxiv-2510.17300».elevDerivCtrl`, `Papers.«arxiv-2510.17300».elevDerivWeight`,
  `Papers.«arxiv-2510.17300».elevDerivFinalCtrl`,
  `Papers.«arxiv-2510.17300».degreeElevationUpperBound`: degree-elevated derivative weights,
  control points, and computable upper bound for `sup_{t ∈ [0, 1]} ‖r'(t)‖`.

## Source correspondence

`Zhengshigao.tex` (`arXiv:2510.17300v1`):
* Equation (`\label{eq:weight_parameter}`): `Papers.«arxiv-2510.17300».weightVariation`,
  `Papers.«arxiv-2510.17300».one_le_weightVariation`.
* Equation (`\label{eq:zhang_ma_bound}`): `Papers.«arxiv-2510.17300».maxControlEdge`,
  `Papers.«arxiv-2510.17300».zhangMaBound`, `Papers.«arxiv-2510.17300».zhangMaBound_nonneg`.
* Conjecture (`\label{conj:Li}`): `Papers.«arxiv-2510.17300».LiConjectureAt`,
  `Papers.«arxiv-2510.17300».LiConjecture`.
* Equations (`\label{eq:weight_coeff}`--`\label{eq:final_Q}`):
  `Papers.«arxiv-2510.17300».derivWeightCoeff`, `Papers.«arxiv-2510.17300».derivIntermCtrl`,
  `Papers.«arxiv-2510.17300».derivElevCtrl`, `Papers.«arxiv-2510.17300».derivFinalCtrl`.
* Equations (`\label{eq:elevated_R}`, `\label{eq:elevated_omega}`, `\label{eq:bound}`):
  `Papers.«arxiv-2510.17300».elevDerivCtrl`, `Papers.«arxiv-2510.17300».elevDerivWeight`,
  `Papers.«arxiv-2510.17300».elevDerivFinalCtrl`,
  `Papers.«arxiv-2510.17300».degreeElevationUpperBound`.
-/

public section

namespace Papers.arxiv_2510_17300

/-! ### Weight Variation, Control-Polygon Edges, and the Li et al. Conjecture -/

/-- The weight variation measure
`M = max(max_{0 ≤ i ≤ n - 1} w_i / w_{i+1}, max_{0 ≤ i ≤ n - 1} w_{i+1} / w_i)`
of a degree-`n` rational Bézier curve (`0 < n`). -/
noncomputable def weightVariation {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) : ℝ :=
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  max (Finset.univ.sup' hne fun i : Fin n ↦ w i.castSucc / w i.succ)
      (Finset.univ.sup' hne fun i : Fin n ↦ w i.succ / w i.castSucc)

theorem weightVariation_def {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) :
    weightVariation hn w =
      let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      max (Finset.univ.sup' hne fun i : Fin n ↦ w i.castSucc / w i.succ)
          (Finset.univ.sup' hne fun i : Fin n ↦ w i.succ / w i.castSucc) := by
  unfold weightVariation; rfl

/-- Each forward adjacent weight ratio `w_i / w_{i+1}` is bounded by `weightVariation`. -/
theorem div_succ_le_weightVariation {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) (i : Fin n) :
    w i.castSucc / w i.succ ≤ weightVariation hn w := by
  rw [weightVariation_def]
  exact le_max_of_le_left
    (Finset.le_sup' (fun j : Fin n ↦ w j.castSucc / w j.succ) (Finset.mem_univ i))

/-- Each backward adjacent weight ratio `w_{i+1} / w_i` is bounded by `weightVariation`. -/
theorem succ_div_le_weightVariation {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) (i : Fin n) :
    w i.succ / w i.castSucc ≤ weightVariation hn w := by
  rw [weightVariation_def]
  exact le_max_of_le_right
    (Finset.le_sup' (fun j : Fin n ↦ w j.succ / w j.castSucc) (Finset.mem_univ i))

/-- Upper-bound characterization of `weightVariation`: `weightVariation hn w ≤ C` holds if and
only if every forward and backward adjacent weight ratio is at most `C`. -/
theorem weightVariation_le_iff {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) (C : ℝ) :
    weightVariation hn w ≤ C ↔
      (∀ i : Fin n, w i.castSucc / w i.succ ≤ C) ∧
        (∀ i : Fin n, w i.succ / w i.castSucc ≤ C) := by
  unfold weightVariation
  rw [max_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun i ↦ le_trans (Finset.le_sup' (fun j : Fin n ↦ w j.castSucc / w j.succ)
        (Finset.mem_univ i)) h1,
       fun i ↦ le_trans (Finset.le_sup' (fun j : Fin n ↦ w j.succ / w j.castSucc)
        (Finset.mem_univ i)) h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Finset.sup'_le _ _ fun i _ ↦ h1 i, Finset.sup'_le _ _ fun i _ ↦ h2 i⟩⟩

/-- For positive weights `w_i > 0`, the weight variation `M` satisfies `1 ≤ M`. -/
theorem one_le_weightVariation {n : ℕ} (hn : 0 < n) {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) :
    1 ≤ weightVariation hn w := by
  let i0 : Fin n := ⟨0, hn⟩
  rcases le_total (w i0.succ) (w i0.castSucc) with hle | hle
  · exact le_trans ((one_le_div (hw i0.succ)).mpr hle) (div_succ_le_weightVariation hn w i0)
  · exact le_trans ((one_le_div (hw i0.castSucc)).mpr hle) (succ_div_le_weightVariation hn w i0)

/-- Strict positivity of `weightVariation` for positive weights. -/
theorem weightVariation_pos {n : ℕ} (hn : 0 < n) {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) :
    0 < weightVariation hn w :=
  lt_of_lt_of_le zero_lt_one (one_le_weightVariation hn hw)

/-- The maximum Euclidean edge length `max_{0 ≤ i ≤ n - 1} ‖r_{i+1} - r_i‖` of a degree-`n`
control polygon in `ℝ^d` (`0 < n`). -/
noncomputable def maxControlEdge {n d : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne fun i : Fin n ↦ ‖r i.succ - r i.castSucc‖

theorem maxControlEdge_def {n d : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    maxControlEdge hn r =
      let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      Finset.univ.sup' hne fun i : Fin n ↦ ‖r i.succ - r i.castSucc‖ := by
  unfold maxControlEdge; rfl

/-- Each control-polygon edge length `‖r_{i+1} - r_i‖` is bounded by `maxControlEdge`. -/
theorem norm_sub_le_maxControlEdge {n d : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖r i.succ - r i.castSucc‖ ≤ maxControlEdge hn r := by
  rw [maxControlEdge_def]
  exact Finset.le_sup' (fun j : Fin n ↦ ‖r j.succ - r j.castSucc‖) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxControlEdge`. -/
theorem maxControlEdge_le_iff {n d : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (C : ℝ) :
    maxControlEdge hn r ≤ C ↔ ∀ i : Fin n, ‖r i.succ - r i.castSucc‖ ≤ C := by
  unfold maxControlEdge
  exact ⟨fun h i ↦ le_trans (Finset.le_sup' (fun j : Fin n ↦ ‖r j.succ - r j.castSucc‖)
      (Finset.mem_univ i)) h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- Nonnegativity of the maximum control-polygon edge length. -/
theorem maxControlEdge_nonneg {n d : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxControlEdge hn r :=
  le_trans (norm_nonneg _) (norm_sub_le_maxControlEdge hn r ⟨0, hn⟩)

/-- The Zhang--Ma first-derivative bound expression `n * M * max_{0 ≤ i ≤ n - 1} ‖r_{i+1} - r_i‖`
for a degree-`n` rational Bézier curve in `ℝ^d` (`0 < n`). -/
noncomputable def zhangMaBound {n d : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * weightVariation hn w * maxControlEdge hn r

theorem zhangMaBound_def {n d : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    zhangMaBound hn w r = (n : ℝ) * weightVariation hn w * maxControlEdge hn r := by
  unfold zhangMaBound; rfl

@[simp]
theorem zhangMaBound_apply {n d : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    zhangMaBound hn w r = (n : ℝ) * weightVariation hn w * maxControlEdge hn r := by
  unfold zhangMaBound; rfl

/-- Nonnegativity of `zhangMaBound` for positive weights. -/
theorem zhangMaBound_nonneg {n d : ℕ} (hn : 0 < n) {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ zhangMaBound hn w r := by
  rw [zhangMaBound_def]
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (weightVariation_pos hn hw).le)
    (maxControlEdge_nonneg hn r)

/-- The conjecture of Li et al. (2013) specialized to degree `n > 0` and ambient dimension `d`:
for every positive weight vector `w`, control polygon `r` in `ℝ^d`, and parameter `t ∈ [0, 1]`,
`‖r'(t)‖ ≤ n * M * max_{0 ≤ i ≤ n - 1} ‖r_{i+1} - r_i‖`. -/
def LiConjectureAt (n d : ℕ) (hn : 0 < n) : Prop :=
  ∀ (w : Fin (n + 1) → ℝ), (∀ i, 0 < w i) →
    ∀ (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 →
        ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖ ≤ zhangMaBound hn w r

theorem liConjectureAt_def (n d : ℕ) (hn : 0 < n) :
    LiConjectureAt n d hn =
      (∀ (w : Fin (n + 1) → ℝ), (∀ i, 0 < w i) →
        ∀ (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ),
          t ∈ Set.Icc (0 : ℝ) 1 →
            ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖ ≤ zhangMaBound hn w r) := by
  unfold LiConjectureAt; rfl

@[simp]
theorem liConjectureAt_iff (n d : ℕ) (hn : 0 < n) :
    LiConjectureAt n d hn ↔
      ∀ (w : Fin (n + 1) → ℝ), (∀ i, 0 < w i) →
        ∀ (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ),
          t ∈ Set.Icc (0 : ℝ) 1 →
            ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖ ≤ zhangMaBound hn w r := by
  unfold LiConjectureAt; rfl

/-- The conjecture of Li et al. (2013): the Zhang--Ma first-derivative bound holds universally
for rational Bézier curves of arbitrary positive degree `n` in every Euclidean space `ℝ^d`. -/
def LiConjecture : Prop :=
  ∀ (n d : ℕ) (hn : 0 < n), LiConjectureAt n d hn

theorem liConjecture_def :
    LiConjecture = ∀ (n d : ℕ) (hn : 0 < n), LiConjectureAt n d hn := by
  unfold LiConjecture; rfl

@[simp]
theorem liConjecture_iff :
    LiConjecture ↔ ∀ (n d : ℕ) (hn : 0 < n), LiConjectureAt n d hn := by
  unfold LiConjecture; rfl

/-! ### Explicit Degree-`2n` First-Derivative Representation Coefficients -/

/-- Denominator weight coefficients
`ω^{[1]}_{i,2n} = ∑_{j = max(0, i - n)}^{min(i, n)} (C(n,j) C(n,i-j) / C(2n,i)) w_j w_{i-j}`
for `i = 0, ..., 2n` in the rational Bézier representation of `r'(t)`. -/
noncomputable def derivWeightCoeff (n : ℕ) (w : Fin (n + 1) → ℝ)
    (i : Fin (2 * n + 1)) : ℝ :=
  ∑ j ∈ Finset.Icc ((i : ℕ) - n) (min (i : ℕ) n),
    (((n.choose j * n.choose ((i : ℕ) - j) : ℕ) : ℝ) /
      (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) *
      (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) *
      (if hij : (i : ℕ) - j < n + 1 then w ⟨(i : ℕ) - j, hij⟩ else 0)

theorem derivWeightCoeff_def (n : ℕ) (w : Fin (n + 1) → ℝ) :
    derivWeightCoeff n w = fun i : Fin (2 * n + 1) ↦
      ∑ j ∈ Finset.Icc ((i : ℕ) - n) (min (i : ℕ) n),
        (((n.choose j * n.choose ((i : ℕ) - j) : ℕ) : ℝ) /
          (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) *
          (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) *
          (if hij : (i : ℕ) - j < n + 1 then w ⟨(i : ℕ) - j, hij⟩ else 0) := by
  unfold derivWeightCoeff; rfl

@[simp]
theorem derivWeightCoeff_apply (n : ℕ) (w : Fin (n + 1) → ℝ) (i : Fin (2 * n + 1)) :
    derivWeightCoeff n w i =
      ∑ j ∈ Finset.Icc ((i : ℕ) - n) (min (i : ℕ) n),
        (((n.choose j * n.choose ((i : ℕ) - j) : ℕ) : ℝ) /
          (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) *
          (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) *
          (if hij : (i : ℕ) - j < n + 1 then w ⟨(i : ℕ) - j, hij⟩ else 0) := by
  unfold derivWeightCoeff; rfl

/-- Strict positivity of `derivWeightCoeff n w i` when all original weights `w_j` are positive. -/
theorem derivWeightCoeff_pos (n : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin (2 * n + 1)) :
    0 < derivWeightCoeff n w i := by
  rw [derivWeightCoeff_apply]
  have hden : 0 < (((2 * n).choose (i : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : (i : ℕ) ≤ 2 * n)
  refine Finset.sum_pos ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hjlt : j < n + 1 := by omega
    have hijlt : (i : ℕ) - j < n + 1 := by omega
    have hnum : 0 < ((n.choose j * n.choose ((i : ℕ) - j) : ℕ) : ℝ) := by
      have hc1 : 0 < n.choose j := Nat.choose_pos (by omega : j ≤ n)
      have hc2 : 0 < n.choose ((i : ℕ) - j) := Nat.choose_pos (by omega : (i : ℕ) - j ≤ n)
      exact_mod_cast Nat.mul_pos hc1 hc2
    simp only [hjlt, hijlt, ↓reduceDIte]
    exact mul_pos (mul_pos (div_pos hnum hden) (hw ⟨j, hjlt⟩)) (hw ⟨(i : ℕ) - j, hijlt⟩)
  · refine ⟨min (i : ℕ) n, Finset.mem_Icc.mpr ⟨?_, le_rfl⟩⟩
    omega

/-- Intermediate degree-`(2n - 1)` derivative control vectors `R^{[1]}_{j,2n}` for
`j = 0, ..., 2n - 1` before single-step degree elevation to degree `2n`. -/
noncomputable def derivIntermCtrl {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin (2 * n)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ h ∈ Finset.Icc ((j : ℕ) - n) (min (n - 1) (j : ℕ)),
    ((((n - 1).choose h * n.choose ((j : ℕ) - h) : ℕ) : ℝ) /
      (((2 * n - 1).choose (j : ℕ) : ℕ) : ℝ)) •
      if hh : h + 1 < n + 1 ∧ (j : ℕ) - h < n + 1 then
        (w ⟨h + 1, hh.1⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
          (r ⟨h + 1, hh.1⟩ - r ⟨(j : ℕ) - h, hh.2⟩) +
        (w ⟨h, by omega⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
          (r ⟨(j : ℕ) - h, hh.2⟩ - r ⟨h, by omega⟩)
      else 0

theorem derivIntermCtrl_def {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    derivIntermCtrl w r = fun j : Fin (2 * n) ↦
      ∑ h ∈ Finset.Icc ((j : ℕ) - n) (min (n - 1) (j : ℕ)),
        ((((n - 1).choose h * n.choose ((j : ℕ) - h) : ℕ) : ℝ) /
          (((2 * n - 1).choose (j : ℕ) : ℕ) : ℝ)) •
          if hh : h + 1 < n + 1 ∧ (j : ℕ) - h < n + 1 then
            (w ⟨h + 1, hh.1⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
              (r ⟨h + 1, hh.1⟩ - r ⟨(j : ℕ) - h, hh.2⟩) +
            (w ⟨h, by omega⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
              (r ⟨(j : ℕ) - h, hh.2⟩ - r ⟨h, by omega⟩)
          else 0 := by
  unfold derivIntermCtrl; rfl

@[simp]
theorem derivIntermCtrl_apply {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin (2 * n)) :
    derivIntermCtrl w r j =
      ∑ h ∈ Finset.Icc ((j : ℕ) - n) (min (n - 1) (j : ℕ)),
        ((((n - 1).choose h * n.choose ((j : ℕ) - h) : ℕ) : ℝ) /
          (((2 * n - 1).choose (j : ℕ) : ℕ) : ℝ)) •
          if hh : h + 1 < n + 1 ∧ (j : ℕ) - h < n + 1 then
            (w ⟨h + 1, hh.1⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
              (r ⟨h + 1, hh.1⟩ - r ⟨(j : ℕ) - h, hh.2⟩) +
            (w ⟨h, by omega⟩ * w ⟨(j : ℕ) - h, hh.2⟩) •
              (r ⟨(j : ℕ) - h, hh.2⟩ - r ⟨h, by omega⟩)
          else 0 := by
  unfold derivIntermCtrl; rfl

/-- Elevated degree-`2n` derivative control vectors
`R̂^{[1]}_{i,2n} = ∑_{j = max(0, i - 1)}^{min(2n - 1, i)} (C(2n-1, j) / C(2n, i)) R^{[1]}_{j,2n}`
for `i = 0, ..., 2n`. -/
noncomputable def derivElevCtrl {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.Icc ((i : ℕ) - 1) (min (2 * n - 1) (i : ℕ)),
    ((((2 * n - 1).choose j : ℕ) : ℝ) / (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) •
      if hj : j < 2 * n then derivIntermCtrl w r ⟨j, hj⟩ else 0

theorem derivElevCtrl_def {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    derivElevCtrl w r = fun i : Fin (2 * n + 1) ↦
      ∑ j ∈ Finset.Icc ((i : ℕ) - 1) (min (2 * n - 1) (i : ℕ)),
        ((((2 * n - 1).choose j : ℕ) : ℝ) / (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) •
          if hj : j < 2 * n then derivIntermCtrl w r ⟨j, hj⟩ else 0 := by
  unfold derivElevCtrl; rfl

@[simp]
theorem derivElevCtrl_apply {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + 1)) :
    derivElevCtrl w r i =
      ∑ j ∈ Finset.Icc ((i : ℕ) - 1) (min (2 * n - 1) (i : ℕ)),
        ((((2 * n - 1).choose j : ℕ) : ℝ) / (((2 * n).choose (i : ℕ) : ℕ) : ℝ)) •
          if hj : j < 2 * n then derivIntermCtrl w r ⟨j, hj⟩ else 0 := by
  unfold derivElevCtrl; rfl

/-- Final degree-`2n` tangent control vectors
`Q^{[1]}_{i,2n} = (n / ω^{[1]}_{i,2n}) R̂^{[1]}_{i,2n}` for `i = 0, ..., 2n`. -/
noncomputable def derivFinalCtrl {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ) / derivWeightCoeff n w i) • derivElevCtrl w r i

theorem derivFinalCtrl_def {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    derivFinalCtrl w r =
      fun i : Fin (2 * n + 1) ↦ ((n : ℝ) / derivWeightCoeff n w i) • derivElevCtrl w r i := by
  unfold derivFinalCtrl; rfl

@[simp]
theorem derivFinalCtrl_apply {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + 1)) :
    derivFinalCtrl w r i = ((n : ℝ) / derivWeightCoeff n w i) • derivElevCtrl w r i := by
  unfold derivFinalCtrl; rfl

/-! ### Degree-Elevated Derivative Coefficients and Computable Upper Bound -/

/-- Degree-elevated numerator control vectors `R̂^{[1]}_{i,2n+e}` obtained by elevating
`derivElevCtrl w r` from degree `2n` to `2n + e`. -/
noncomputable def elevDerivCtrl {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  NumericalAnalysis.degreeElevate (2 * n) e (derivElevCtrl w r) i

theorem elevDerivCtrl_def {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    elevDerivCtrl e w r = NumericalAnalysis.degreeElevate (2 * n) e (derivElevCtrl w r) := by
  unfold elevDerivCtrl; rfl

@[simp]
theorem elevDerivCtrl_apply {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    elevDerivCtrl e w r i = NumericalAnalysis.degreeElevate (2 * n) e (derivElevCtrl w r) i := by
  unfold elevDerivCtrl; rfl

/-- Explicit binomial convolution expansion of `elevDerivCtrl`. -/
theorem elevDerivCtrl_eq_sum {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    elevDerivCtrl e w r i =
      (((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ •
        ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℝ)) •
            if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0 := by
  rw [elevDerivCtrl_apply, NumericalAnalysis.degreeElevate_def]

/-- Degree-elevated denominator weights `ω^{[1]}_{i,2n+e}` obtained by elevating
`derivWeightCoeff n w` from degree `2n` to `2n + e`. -/
noncomputable def elevDerivWeight (n e : ℕ) (w : Fin (n + 1) → ℝ)
    (i : Fin (2 * n + e + 1)) : ℝ :=
  NumericalAnalysis.degreeElevate (2 * n) e (derivWeightCoeff n w) i

theorem elevDerivWeight_def (n e : ℕ) (w : Fin (n + 1) → ℝ) :
    elevDerivWeight n e w = NumericalAnalysis.degreeElevate (2 * n) e (derivWeightCoeff n w) := by
  unfold elevDerivWeight; rfl

@[simp]
theorem elevDerivWeight_apply (n e : ℕ) (w : Fin (n + 1) → ℝ) (i : Fin (2 * n + e + 1)) :
    elevDerivWeight n e w i =
      NumericalAnalysis.degreeElevate (2 * n) e (derivWeightCoeff n w) i := by
  unfold elevDerivWeight; rfl

/-- Explicit binomial convolution expansion of `elevDerivWeight`. -/
theorem elevDerivWeight_eq_sum (n e : ℕ) (w : Fin (n + 1) → ℝ) (i : Fin (2 * n + e + 1)) :
    elevDerivWeight n e w i =
      (((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℝ)) *
            if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0 := by
  rw [elevDerivWeight_apply, NumericalAnalysis.degreeElevate_def]
  simp [smul_eq_mul]

/-- Strict positivity of `elevDerivWeight` when all original weights are positive. -/
theorem elevDerivWeight_pos (n e : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin (2 * n + e + 1)) :
    0 < elevDerivWeight n e w i := by
  rw [elevDerivWeight_apply]
  exact NumericalAnalysis.degreeElevate_pos (2 * n) e (derivWeightCoeff_pos n hw) i

/-- Degree-elevated tangent control points
`Q^{[1]}_{i,2n+e} = (n / ω^{[1]}_{i,2n+e}) R̂^{[1]}_{i,2n+e}` for `i = 0, ..., 2n + e`. -/
noncomputable def elevDerivFinalCtrl {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ) / elevDerivWeight n e w i) • elevDerivCtrl e w r i

theorem elevDerivFinalCtrl_def {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    elevDerivFinalCtrl e w r =
      fun i : Fin (2 * n + e + 1) ↦
        ((n : ℝ) / elevDerivWeight n e w i) • elevDerivCtrl e w r i := by
  unfold elevDerivFinalCtrl; rfl

@[simp]
theorem elevDerivFinalCtrl_apply {n d : ℕ} (e : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    elevDerivFinalCtrl e w r i =
      ((n : ℝ) / elevDerivWeight n e w i) • elevDerivCtrl e w r i := by
  unfold elevDerivFinalCtrl; rfl

/-- The computable degree-elevation upper bound
`max_{0 ≤ i ≤ 2n + e}` of
`n ‖∑_j C(2n,j) C(e,i-j) R̂^{[1]}_{j,2n}‖ / ∑_j C(2n,j) C(e,i-j) ω^{[1]}_{j,2n}`
for `sup_{t ∈ [0, 1]} ‖r'(t)‖` at elevation order `e`. -/
noncomputable def degreeElevationUpperBound {n d : ℕ} (e : ℕ)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 * n + e + 1) ↦
    ((n : ℝ) * ‖∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
      (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) •
        if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0‖) /
    (∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
      (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) *
        if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0)

theorem degreeElevationUpperBound_def {n d : ℕ} (e : ℕ)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    degreeElevationUpperBound e w r =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 * n + e + 1) ↦
        ((n : ℝ) * ‖∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) •
            if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0‖) /
        (∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) *
            if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0) := by
  unfold degreeElevationUpperBound; rfl

@[simp]
theorem degreeElevationUpperBound_apply {n d : ℕ} (e : ℕ)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    degreeElevationUpperBound e w r =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 * n + e + 1) ↦
        ((n : ℝ) * ‖∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) •
            if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0‖) /
        (∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
          (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) *
            if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0) := by
  unfold degreeElevationUpperBound; rfl

/-- Canceling the common `C(2n + e, i)⁻¹` factor identifies `degreeElevationUpperBound e w r`
with the maximum norm `max_i ‖Q^{[1]}_{i,2n+e}‖` of the elevated tangent control points. -/
theorem degreeElevationUpperBound_eq_sup_norm_elevDerivFinalCtrl {n d : ℕ} (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    degreeElevationUpperBound e w r =
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin (2 * n + e + 1) ↦ ‖elevDerivFinalCtrl e w r i‖ := by
  rw [degreeElevationUpperBound_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  have hcpos : 0 < (((2 * n + e).choose (i : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : (i : ℕ) ≤ 2 * n + e)
  have hwpos : 0 < elevDerivWeight n e w i := elevDerivWeight_pos n e hw i
  have hscalar : 0 ≤ (n : ℝ) / elevDerivWeight n e w i :=
    div_nonneg (Nat.cast_nonneg n) hwpos.le
  rw [elevDerivFinalCtrl_apply, norm_smul, Real.norm_of_nonneg hscalar,
    elevDerivCtrl_eq_sum, elevDerivWeight_eq_sum, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le)]
  set V := ‖∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
    (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℝ)) •
      if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0‖
  set W := ∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
    (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℝ)) *
      if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0
  have hcastV : ‖∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
      (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) •
        if hj : j < 2 * n + 1 then derivElevCtrl w r ⟨j, hj⟩ else 0‖ = V := by
    simp [V, Nat.cast_mul]
  have hcastW : (∑ j ∈ Finset.Icc ((i : ℕ) - e) (min (2 * n) (i : ℕ)),
      (((2 * n).choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) *
        if hj : j < 2 * n + 1 then derivWeightCoeff n w ⟨j, hj⟩ else 0) = W := by
    simp [W, Nat.cast_mul]
  rw [hcastV, hcastW]
  have hcne : (((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hcpos.ne')
  calc
    (n : ℝ) * V / W = ((n : ℝ) * ((((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ * V)) /
        ((((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ * W) := by
      rw [← mul_div_mul_left ((n : ℝ) * V) W hcne]
      ring
    _ = ((n : ℝ) / ((((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ * W)) *
        ((((2 * n + e).choose (i : ℕ) : ℝ))⁻¹ * V) := by
      ring

end Papers.arxiv_2510_17300
