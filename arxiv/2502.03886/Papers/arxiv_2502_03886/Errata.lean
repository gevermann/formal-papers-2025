module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_03886.Admissibility
public import Papers.arxiv_2502_03886.ClassicalACA
public import Papers.arxiv_2502_03886.CrossApproximation

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2502.03886`)

This module records concrete planar point-cloud counterexamples and sharp repaired identities for
three compiled-source discrepancies in Vladislav A. Yastrebov and Camille Noûs, *Adaptive Cross
Approximation with a Geometrical Pivot Choice: ACA-GP Method* (`arXiv:2502.03886v1`). Every
counterexample is constructed on non-degenerate, affinely spanning, strictly separated planar point
clouds in `EuclideanSpace ℝ (Fin 2)` equipped with the smooth Euclidean Green kernel matrix
`greenMatrix`.

## Main declarations

* **Relaxed distance direction, diameter-difference sign, and unequal-diameter reduction
  (`EuclideanGeometry`)**:
  `erratum1SquareY`, `erratum1SquareX`,
  `erratum1_congruent_squares_relaxed_dist_counterexample`,
  `erratum1UnequalX`, `erratum1UnequalY`,
  `erratum1_unequal_diam_admissibility_counterexample`.
* **Absolute value inside `\sqrt{|p_k|}` for negative higher-rank Green-kernel pivots (`Matrix`)**:
  `erratum2CloudX`, `erratum2CloudY`,
  `erratum2_negative_second_pivot_counterexample`.
* **Residual row/column subtraction subscripts in `a'^{l-1}` (`Matrix`)**:
  `acaResidual_eq_sub_acaApprox`,
  `erratum3_residual_subscript_counterexample`.

## Source correspondence

* `arxiv_article.tex`, Section 2.1 (`\label{eq:admissibility}`, lines 206–224) and Section 3.1
  (line 697): relaxed distance inequalities and barycentric admissibility reduction
  (`erratum1_congruent_squares_relaxed_dist_counterexample`,
  `erratum1_unequal_diam_admissibility_counterexample`), paired with the sharp
  valid bounds `relaxedHalfSumDist_le_cloudDist`,
  `isAdmissibleClouds_of_relaxedHalfSumDist`, and
  `isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq`.
* `arxiv_article.tex`, Section 2.2 (`\label{alg:aca}`, line 309), Section 2.3 (lines 337–338), and
  Section 2.5 (`\label{alg:acagp}`, lines 638, 659): signed square-root pivot scaling at negative
  rank-2 Green-kernel pivots (`erratum2_negative_second_pivot_counterexample`), paired with
  `vecMulVec_acaSkeletonCol_acaSkeletonRow`.
* `arxiv_article.tex`, Section 2.3 (lines 342–343) and Section 2.5 (line 663): residual column and
  row subtraction formulas (`acaResidual_eq_sub_acaApprox`,
  `erratum3_residual_subscript_counterexample`).

## Formalization Notes

* **Section 2.1, lines 210–224 & Section 3.1, line 697 (relaxed distance chain and unequal-diameter
  reduction)**:
  1. Line 213 writes `‖x̄ - ȳ‖ - (diam(X) - diam(Y)) / 2 ≤ ‖x̄ - ȳ‖ - min{diam(X), diam(Y)}`
     (with a minus sign inside the diameter combination, whereas the preceding prose specifies the
     half-sum) and lines 210, 212 state the upper-bound direction `dist(X, Y) ≤ dist'(X, Y)`. On
     congruent `1 × 1` planar squares (`erratum1SquareX`, `erratum1SquareY`) with `cloudDist = 2`
     and `radialDiam = cloudDiam = √2`, both inequalities fail (`3 > 3 - √2` and `2 > 3 - √2`); the
     valid triangle-inequality bound is `relaxedHalfSumDist x y ≤ cloudDist x y`.
  2. Line 223 reduces `min{diam(X), diam(Y)} ≤ η dist(X, Y)` to
     `min{diam(X), diam(Y)} ≤ (η / (1 + η)) ‖x̄ - ȳ‖` via `dist'(X, Y) = ‖x̄ - ȳ‖ -
     min{diam(X), diam(Y)}`. When `diam(X) ≠ diam(Y)` (`erratum1UnequalX`, `erratum1UnequalY`),
     this reduced barycenter inequality can hold while exact `η`-admissibility fails for both
     `radialDiam` and `cloudDiam`; equality of radial diameters (as in Section 3.1's congruent
     rectangular clouds) restores exact admissibility via
     `isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq`.
* **Section 2.2, Algorithm 1 (line 309) & Section 2.5, Algorithm 5 (line 638) and line 659
  (`\sqrt{p_k}` vs `\sqrt{|p_k|}`)**:
  Lines 337–338 write `\sqrt{|p(i_l, j_l)|}` with absolute value bars, whereas Algorithm 1 (line
  309), Algorithm 5 (line 638), and line 659 omit `|·|` inside `\sqrt{p_k}`. On separated
  `1/4`-admissible 5-point planar clouds (`erratum2CloudX`, `erratum2CloudY`), the strict partial
  pivot selected at step 2 of the Green-kernel matrix has negative value `p₂ = -1 / 990 < 0` (so no
  real square root exists, and omitting `|·|` in `Real.sqrt` collapses the rank-one update to `0`),
  whereas `acaSkeletonCol` and `acaSkeletonRow` with `Real.sqrt |p₂|` reconstruct
  `rankOneCross` identically.
* **Section 2.3, lines 342–343 (subscript `j_{l-1}` / `i_{l-1}` instead of `j_l` / `i_l`)**:
  Lines 342–343 write `R^{l-1}_{i, j_l} = a_{i, j_l} - a'^{l-1}_{i, j_{l-1}}` and
  `R^{l-1}_{i_l, j} = a_{i_l, j} - a'^{l-1}_{i_{l-1}, j}`. Because `A'_1` interpolates `A` along the
  first pivot column `j_1` and row `i_1`, at `l = 2` those expressions evaluate to `A i j₂ - A i j₁`
  and `A i₂ j - A i₁ j` rather than the residual vectors `R^1_{i, j_2}` and `R^1_{i_2, j}`; the
  consistent formula (matching Section 2.5, line 663) subtracts `acaApprox` at the same index `(i,
  j_l)` and `(i_l, j)` (`acaResidual_eq_sub_acaApprox`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix

/-! ### 1. Planar Geometry Helpers -/

private lemma norm_sub_toLp_two (a₁ b₁ a₂ b₂ : ℝ) :
    ‖(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂]‖ =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_toLp_two_eq {a₁ b₁ a₂ b₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂]‖ = r := by
  rw [norm_sub_toLp_two, hsq, Real.sqrt_sq hr]


section Helpers

private lemma sub_apply_zero_le_norm_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    p 0 - q 0 ≤ ‖p - q‖ := by
  calc p 0 - q 0 ≤ |p 0 - q 0| := le_abs_self _
    _ = ‖(p - q) 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖p - q‖ := PiLp.norm_apply_le (p - q) 0

private lemma radialDiam_eq_of_norm_sub {N : Type*} [Fintype N] [Nonempty N]
    {x : N → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc : cloudBarycenter x = c) (hle : ∀ i : N, ‖x i - c‖ ≤ r)
    (i₀ : N) (heq : ‖x i₀ - c‖ = r) :
    radialDiam x = 2 * r := by
  rw [radialDiam_def]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i - cloudBarycenter x‖) = r := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      simpa only [hc] using hle i
    · have hmem := Finset.le_sup' (fun i ↦ ‖x i - cloudBarycenter x‖) (Finset.mem_univ i₀)
      simpa only [hc, heq] using hmem
  rw [hsup]

private lemma cloudDiam_eq_of_radialDiam_eq {N : Type*} [Fintype N] [Nonempty N]
    {x : N → EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hrad : radialDiam x = D) (i₁ i₂ : N) (hpair : ‖x i₁ - x i₂‖ = D) :
    cloudDiam x = D :=
  le_antisymm ((cloudDiam_le_radialDiam x).trans_eq hrad)
    (hpair ▸ norm_sub_le_cloudDiam x i₁ i₂)

private lemma cloudDist_eq_of_coord_zero_bounds {N M : Type*}
    [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]
    {x : N → EuclideanSpace ℝ (Fin 2)} {y : M → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hx : ∀ i : N, x i 0 ≤ a) (hy : ∀ j : M, b ≤ y j 0)
    (i₀ : N) (j₀ : M) (hpair : ‖x i₀ - y j₀‖ = b - a) :
    cloudDist x y = b - a := by
  apply le_antisymm
  · exact hpair ▸ cloudDist_le_norm_sub x y i₀ j₀
  · rw [le_cloudDist_iff]
    intro i j
    rw [norm_sub_rev]
    linarith [hx i, hy j, sub_apply_zero_le_norm_sub (y j) (x i)]

private lemma affineIndependent_fin_three_of_det_ne_zero
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 2 0 - p 0 0) * (p 1 1 - p 0 1) ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  intro g hg
  let e₁ : {i : Fin 3 // i ≠ 0} := ⟨1, by decide⟩
  let e₂ : {i : Fin 3 // i ≠ 0} := ⟨2, by decide⟩
  have hsum : ∀ k : Fin 2,
      g e₁ * (p 1 k - p 0 k) + g e₂ * (p 2 k - p 0 k) = 0 := by
    intro k
    have hk := congr_fun (congr_arg WithLp.ofLp hg) k
    have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {e₁, e₂} := by
      ext ⟨i, hi⟩
      fin_cases i <;> simp [e₁, e₂] at hi ⊢
    rw [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, huniv,
      Finset.sum_pair (by decide : e₁ ≠ e₂)] at hk
    simpa [e₁, e₂, vsub_eq_sub] using hk
  have h0 := hsum 0
  have h1 := hsum 1
  have hg1 : g e₁ = 0 := by
    apply mul_right_cancel₀ hdet
    linear_combination (p 2 1 - p 0 1) * h0 - (p 2 0 - p 0 0) * h1
  have hg2 : g e₂ = 0 := by
    apply mul_right_cancel₀ hdet
    linear_combination -(p 1 1 - p 0 1) * h0 + (p 1 0 - p 0 0) * h1
  rintro ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hg1
  · exact hg2

end Helpers

/-! ### 2. Discrepancy 1a: Congruent Planar Squares and Relaxed Distance Direction -/

section CongruentSquares

/-- Four-vertex origin-centered unit square point cloud $(\pm 1/2, \pm 1/2)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def erratum1SquareY : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1 / 2, -1 / 2],
    WithLp.toLp 2 ![-1 / 2, 1 / 2],
    WithLp.toLp 2 ![1 / 2, -1 / 2],
    WithLp.toLp 2 ![1 / 2, 1 / 2]]

/-- Definitional unfolding of `erratum1SquareY`. -/
lemma erratum1SquareY_def :
    erratum1SquareY =
      ![WithLp.toLp 2 ![-1 / 2, -1 / 2],
        WithLp.toLp 2 ![-1 / 2, 1 / 2],
        WithLp.toLp 2 ![1 / 2, -1 / 2],
        WithLp.toLp 2 ![1 / 2, 1 / 2]] := rfl

@[simp, grind =] lemma erratum1SquareY_zero :
    erratum1SquareY 0 = WithLp.toLp 2 ![-1 / 2, -1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareY_one :
    erratum1SquareY 1 = WithLp.toLp 2 ![-1 / 2, 1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareY_two :
    erratum1SquareY 2 = WithLp.toLp 2 ![1 / 2, -1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareY_three :
    erratum1SquareY 3 = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl

/-- Four-vertex unit square point cloud in `EuclideanSpace ℝ (Fin 2)` centered at $(3, 0)$, with
vertices $(5/2, \pm 1/2)$ and $(7/2, \pm 1/2)$. -/
noncomputable def erratum1SquareX : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![5 / 2, -1 / 2],
    WithLp.toLp 2 ![5 / 2, 1 / 2],
    WithLp.toLp 2 ![7 / 2, -1 / 2],
    WithLp.toLp 2 ![7 / 2, 1 / 2]]

/-- Definitional unfolding of `erratum1SquareX`. -/
lemma erratum1SquareX_def :
    erratum1SquareX =
      ![WithLp.toLp 2 ![5 / 2, -1 / 2],
        WithLp.toLp 2 ![5 / 2, 1 / 2],
        WithLp.toLp 2 ![7 / 2, -1 / 2],
        WithLp.toLp 2 ![7 / 2, 1 / 2]] := rfl

@[simp, grind =] lemma erratum1SquareX_zero :
    erratum1SquareX 0 = WithLp.toLp 2 ![5 / 2, -1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareX_one :
    erratum1SquareX 1 = WithLp.toLp 2 ![5 / 2, 1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareX_two :
    erratum1SquareX 2 = WithLp.toLp 2 ![7 / 2, -1 / 2] := rfl

@[simp, grind =] lemma erratum1SquareX_three :
    erratum1SquareX 3 = WithLp.toLp 2 ![7 / 2, 1 / 2] := rfl

private lemma cloudBarycenter_erratum1SquareY :
    cloudBarycenter erratum1SquareY = 0 := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma cloudBarycenter_erratum1SquareX :
    cloudBarycenter erratum1SquareX = WithLp.toLp 2 ![3, 0] := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma half_sqrt_two_eq :
    Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma radialDiam_erratum1SquareY :
    radialDiam erratum1SquareY = Real.sqrt 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;> simp
  have hnorm : ∀ i : Fin 4, ‖erratum1SquareY i - 0‖ = Real.sqrt 2 / 2 := by
    intro i
    rw [h0]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, erratum1SquareY_zero,
          erratum1SquareY_one, erratum1SquareY_two, erratum1SquareY_three, norm_sub_toLp_two]
        rw [show _ + _ = (1 / 2 : ℝ) by norm_num, half_sqrt_two_eq]
  calc radialDiam erratum1SquareY
      = 2 * (Real.sqrt 2 / 2) :=
        radialDiam_eq_of_norm_sub cloudBarycenter_erratum1SquareY
          (fun i ↦ (hnorm i).le) 0 (hnorm 0)
    _ = Real.sqrt 2 := by ring

private lemma radialDiam_erratum1SquareX :
    radialDiam erratum1SquareX = Real.sqrt 2 := by
  have hnorm : ∀ i : Fin 4,
      ‖erratum1SquareX i - WithLp.toLp 2 ![3, 0]‖ = Real.sqrt 2 / 2 := by
    intro i
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, erratum1SquareX_zero,
          erratum1SquareX_one, erratum1SquareX_two, erratum1SquareX_three, norm_sub_toLp_two]
        rw [show _ + _ = (1 / 2 : ℝ) by norm_num, half_sqrt_two_eq]
  calc radialDiam erratum1SquareX
      = 2 * (Real.sqrt 2 / 2) :=
        radialDiam_eq_of_norm_sub cloudBarycenter_erratum1SquareX
          (fun i ↦ (hnorm i).le) 0 (hnorm 0)
    _ = Real.sqrt 2 := by ring

private lemma cloudDiam_erratum1SquareY :
    cloudDiam erratum1SquareY = Real.sqrt 2 := by
  refine cloudDiam_eq_of_radialDiam_eq radialDiam_erratum1SquareY 3 0 ?_
  simp only [erratum1SquareY_three, erratum1SquareY_zero, norm_sub_toLp_two]
  congr 1
  norm_num

private lemma cloudDiam_erratum1SquareX :
    cloudDiam erratum1SquareX = Real.sqrt 2 := by
  refine cloudDiam_eq_of_radialDiam_eq radialDiam_erratum1SquareX 3 0 ?_
  simp only [erratum1SquareX_three, erratum1SquareX_zero, norm_sub_toLp_two]
  congr 1
  norm_num

private lemma cloudDist_erratum1SquareX_erratum1SquareY :
    cloudDist erratum1SquareX erratum1SquareY = 2 := by
  rw [cloudDist_symm]
  have hy : ∀ j : Fin 4, erratum1SquareY j 0 ≤ 1 / 2 := by
    intro j; fin_cases j <;> norm_num
  have hx : ∀ i : Fin 4, (5 / 2 : ℝ) ≤ erratum1SquareX i 0 := by
    intro i; fin_cases i <;> norm_num
  have hpair : ‖erratum1SquareY 2 - erratum1SquareX 0‖ = (5 / 2 : ℝ) - 1 / 2 := by
    simp only [erratum1SquareY_two, erratum1SquareX_zero]
    exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  exact (cloudDist_eq_of_coord_zero_bounds hy hx 2 0 hpair).trans (by norm_num)

/-- On the congruent separated planar unit-square clouds `erratum1SquareX` and `erratum1SquareY`
(`cloudDist = 2 > 0`, `radialDiam = cloudDiam = √2 > 0`, `1`-admissible with strictly positive
Green kernel matrix entries), subtracting `(diam X - diam Y) / 2` from `‖x̄ - ȳ‖` strictly exceeds
`‖x̄ - ȳ‖ - min (diam X) (diam Y)`, and even the half-sum estimator `relaxedHalfSumDist` (`3 - √2`)
strictly underestimates `cloudDist` (`2 > 3 - √2`) rather than upper-bounding it, satisfying the
reverse lower bound `relaxedHalfSumDist ≤ cloudDist` instead. -/
theorem erratum1_congruent_squares_relaxed_dist_counterexample :
    AffineIndependent ℝ (erratum1SquareX ∘ ![0, 1, 2]) ∧
    AffineIndependent ℝ (erratum1SquareY ∘ ![0, 1, 2]) ∧
    radialDiam erratum1SquareX = Real.sqrt 2 ∧
    cloudDiam erratum1SquareX = Real.sqrt 2 ∧
    radialDiam erratum1SquareY = Real.sqrt 2 ∧
    cloudDiam erratum1SquareY = Real.sqrt 2 ∧
    0 < Real.sqrt 2 ∧
    cloudDist erratum1SquareX erratum1SquareY = 2 ∧
    IsAdmissibleClouds 1 (radialDiam erratum1SquareX) (radialDiam erratum1SquareY)
      erratum1SquareX erratum1SquareY ∧
    (∀ (i j : Fin 4), 0 < greenMatrix erratum1SquareX erratum1SquareY i j) ∧
    ¬ (‖cloudBarycenter erratum1SquareX - cloudBarycenter erratum1SquareY‖ -
          (radialDiam erratum1SquareX - radialDiam erratum1SquareY) / 2 ≤
        ‖cloudBarycenter erratum1SquareX - cloudBarycenter erratum1SquareY‖ -
          min (radialDiam erratum1SquareX) (radialDiam erratum1SquareY)) ∧
    relaxedHalfSumDist erratum1SquareX erratum1SquareY =
      relaxedMinDiamDist (radialDiam erratum1SquareX) (radialDiam erratum1SquareY)
        erratum1SquareX erratum1SquareY ∧
    relaxedHalfSumDist erratum1SquareX erratum1SquareY = 3 - Real.sqrt 2 ∧
    ¬ (cloudDist erratum1SquareX erratum1SquareY ≤
        relaxedHalfSumDist erratum1SquareX erratum1SquareY) ∧
    relaxedHalfSumDist erratum1SquareX erratum1SquareY ≤
      cloudDist erratum1SquareX erratum1SquareY := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_le_two : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hbar_norm :
      ‖cloudBarycenter erratum1SquareX - cloudBarycenter erratum1SquareY‖ = 3 := by
    rw [cloudBarycenter_erratum1SquareX, cloudBarycenter_erratum1SquareY,
      show (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] by ext k; fin_cases k <;> simp]
    exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  have hdist_pos : 0 < cloudDist erratum1SquareX erratum1SquareY := by
    rw [cloudDist_erratum1SquareX_erratum1SquareY]; norm_num
  have hhalf_eq : relaxedHalfSumDist erratum1SquareX erratum1SquareY = 3 - Real.sqrt 2 := by
    rw [relaxedHalfSumDist_def, hbar_norm, radialDiam_erratum1SquareX, radialDiam_erratum1SquareY]
    ring
  have hmin_eq :
      relaxedMinDiamDist (radialDiam erratum1SquareX) (radialDiam erratum1SquareY)
        erratum1SquareX erratum1SquareY = 3 - Real.sqrt 2 := by
    rw [relaxedMinDiamDist_def, hbar_norm, radialDiam_erratum1SquareX, radialDiam_erratum1SquareY,
      min_self]
  refine ⟨affineIndependent_fin_three_of_det_ne_zero (by norm_num),
    affineIndependent_fin_three_of_det_ne_zero (by norm_num),
    radialDiam_erratum1SquareX, cloudDiam_erratum1SquareX,
    radialDiam_erratum1SquareY, cloudDiam_erratum1SquareY, hsqrt_pos,
    cloudDist_erratum1SquareX_erratum1SquareY, ?_,
    fun i j ↦ greenMatrix_apply_pos hdist_pos i j, ?_,
    hhalf_eq.trans hmin_eq.symm, hhalf_eq, ?_,
    relaxedHalfSumDist_le_cloudDist erratum1SquareX erratum1SquareY⟩
  · rw [isAdmissibleClouds_iff, radialDiam_erratum1SquareX, radialDiam_erratum1SquareY,
      cloudDist_erratum1SquareX_erratum1SquareY, min_self]
    linarith
  · rw [hbar_norm, radialDiam_erratum1SquareX, radialDiam_erratum1SquareY, min_self]
    linarith
  · rw [cloudDist_erratum1SquareX_erratum1SquareY, hhalf_eq]
    linarith

end CongruentSquares

/-! ### 3. Discrepancy 1b: Unequal-Diameter Clouds and Reduced Barycenter Criterion -/

section UnequalDiameters

/-- Four-vertex rotated square point cloud $(\pm 1/10, 0), (0, \pm 1/10)$ in
`EuclideanSpace ℝ (Fin 2)` with barycenter $0$ and diameter $1/5$. -/
noncomputable def erratum1UnequalX : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1 / 10, 0],
    WithLp.toLp 2 ![1 / 10, 0],
    WithLp.toLp 2 ![0, -1 / 10],
    WithLp.toLp 2 ![0, 1 / 10]]

/-- Definitional unfolding of `erratum1UnequalX`. -/
lemma erratum1UnequalX_def :
    erratum1UnequalX =
      ![WithLp.toLp 2 ![-1 / 10, 0],
        WithLp.toLp 2 ![1 / 10, 0],
        WithLp.toLp 2 ![0, -1 / 10],
        WithLp.toLp 2 ![0, 1 / 10]] := rfl

@[simp, grind =] lemma erratum1UnequalX_zero :
    erratum1UnequalX 0 = WithLp.toLp 2 ![-1 / 10, 0] := rfl

@[simp, grind =] lemma erratum1UnequalX_one :
    erratum1UnequalX 1 = WithLp.toLp 2 ![1 / 10, 0] := rfl

@[simp, grind =] lemma erratum1UnequalX_two :
    erratum1UnequalX 2 = WithLp.toLp 2 ![0, -1 / 10] := rfl

@[simp, grind =] lemma erratum1UnequalX_three :
    erratum1UnequalX 3 = WithLp.toLp 2 ![0, 1 / 10] := rfl

/-- Four-vertex rotated square point cloud $(1, 0), (5, 0), (3, \pm 2)$ in
`EuclideanSpace ℝ (Fin 2)` with barycenter $(3, 0)$ and diameter $4$. -/
noncomputable def erratum1UnequalY : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![5, 0],
    WithLp.toLp 2 ![3, -2],
    WithLp.toLp 2 ![3, 2]]

/-- Definitional unfolding of `erratum1UnequalY`. -/
lemma erratum1UnequalY_def :
    erratum1UnequalY =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![5, 0],
        WithLp.toLp 2 ![3, -2],
        WithLp.toLp 2 ![3, 2]] := rfl

@[simp, grind =] lemma erratum1UnequalY_zero :
    erratum1UnequalY 0 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] lemma erratum1UnequalY_one :
    erratum1UnequalY 1 = WithLp.toLp 2 ![5, 0] := rfl

@[simp, grind =] lemma erratum1UnequalY_two :
    erratum1UnequalY 2 = WithLp.toLp 2 ![3, -2] := rfl

@[simp, grind =] lemma erratum1UnequalY_three :
    erratum1UnequalY 3 = WithLp.toLp 2 ![3, 2] := rfl

private lemma cloudBarycenter_erratum1UnequalX :
    cloudBarycenter erratum1UnequalX = 0 := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma cloudBarycenter_erratum1UnequalY :
    cloudBarycenter erratum1UnequalY = WithLp.toLp 2 ![3, 0] := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four]
  norm_num

private lemma radialDiam_erratum1UnequalX :
    radialDiam erratum1UnequalX = 1 / 5 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;> simp
  have hnorm : ∀ i : Fin 4, ‖erratum1UnequalX i - 0‖ = 1 / 10 := by
    intro i
    rw [h0]
    fin_cases i <;> exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  calc radialDiam erratum1UnequalX
      = 2 * (1 / 10) :=
        radialDiam_eq_of_norm_sub cloudBarycenter_erratum1UnequalX
          (fun i ↦ (hnorm i).le) 0 (hnorm 0)
    _ = 1 / 5 := by norm_num

private lemma radialDiam_erratum1UnequalY :
    radialDiam erratum1UnequalY = 4 := by
  have hnorm : ∀ j : Fin 4,
      ‖erratum1UnequalY j - WithLp.toLp 2 ![3, 0]‖ = 2 := by
    intro j
    fin_cases j <;> exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  calc radialDiam erratum1UnequalY
      = 2 * 2 :=
        radialDiam_eq_of_norm_sub cloudBarycenter_erratum1UnequalY
          (fun j ↦ (hnorm j).le) 0 (hnorm 0)
    _ = 4 := by norm_num

private lemma cloudDiam_erratum1UnequalX :
    cloudDiam erratum1UnequalX = 1 / 5 :=
  cloudDiam_eq_of_radialDiam_eq radialDiam_erratum1UnequalX 1 0
    (norm_sub_toLp_two_eq (by norm_num) (by norm_num))

private lemma cloudDiam_erratum1UnequalY :
    cloudDiam erratum1UnequalY = 4 :=
  cloudDiam_eq_of_radialDiam_eq radialDiam_erratum1UnequalY 1 0
    (norm_sub_toLp_two_eq (by norm_num) (by norm_num))

private lemma cloudDist_erratum1UnequalX_erratum1UnequalY :
    cloudDist erratum1UnequalX erratum1UnequalY = 9 / 10 := by
  have hx : ∀ i : Fin 4, erratum1UnequalX i 0 ≤ 1 / 10 := by
    intro i; fin_cases i <;> norm_num
  have hy : ∀ j : Fin 4, (1 : ℝ) ≤ erratum1UnequalY j 0 := by
    intro j; fin_cases j <;> norm_num
  have hpair : ‖erratum1UnequalX 1 - erratum1UnequalY 0‖ = (1 : ℝ) - 1 / 10 := by
    simp only [erratum1UnequalX_one, erratum1UnequalY_zero]
    exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  exact (cloudDist_eq_of_coord_zero_bounds hx hy 1 0 hpair).trans (by norm_num)

/-- On the separated unequal-diameter planar square clouds `erratum1UnequalX` (`radialDiam =
cloudDiam = 1 / 5`) and `erratum1UnequalY` (`radialDiam = cloudDiam = 4`) with `‖x̄ - ȳ‖ = 3` and
`cloudDist = 9 / 10 > 0`, the reduced barycentric inequality
`min D_X D_Y ≤ (η / (1 + η)) * ‖x̄ - ȳ‖` holds at `η = 1 / 10 > 0` (`1 / 5 ≤ 3 / 11`), yet exact
`η`-admissibility `IsAdmissibleClouds (1 / 10) D_X D_Y erratum1UnequalX erratum1UnequalY` fails
(`¬ (1 / 5 ≤ (1 / 10) * (9 / 10))`) for both `radialDiam` and `cloudDiam`. -/
theorem erratum1_unequal_diam_admissibility_counterexample :
    AffineIndependent ℝ (erratum1UnequalX ∘ ![0, 1, 3]) ∧
    AffineIndependent ℝ (erratum1UnequalY ∘ ![0, 1, 3]) ∧
    radialDiam erratum1UnequalX = 1 / 5 ∧
    cloudDiam erratum1UnequalX = 1 / 5 ∧
    radialDiam erratum1UnequalY = 4 ∧
    cloudDiam erratum1UnequalY = 4 ∧
    cloudDist erratum1UnequalX erratum1UnequalY = 9 / 10 ∧
    (∀ (i j : Fin 4), 0 < greenMatrix erratum1UnequalX erratum1UnequalY i j) ∧
    min (radialDiam erratum1UnequalX) (radialDiam erratum1UnequalY) ≤
      ((1 / 10 : ℝ) / (1 + 1 / 10)) *
        ‖cloudBarycenter erratum1UnequalX - cloudBarycenter erratum1UnequalY‖ ∧
    min (cloudDiam erratum1UnequalX) (cloudDiam erratum1UnequalY) ≤
      ((1 / 10 : ℝ) / (1 + 1 / 10)) *
        ‖cloudBarycenter erratum1UnequalX - cloudBarycenter erratum1UnequalY‖ ∧
    ¬ IsAdmissibleClouds (1 / 10) (radialDiam erratum1UnequalX) (radialDiam erratum1UnequalY)
        erratum1UnequalX erratum1UnequalY ∧
    ¬ IsAdmissibleClouds (1 / 10) (cloudDiam erratum1UnequalX) (cloudDiam erratum1UnequalY)
        erratum1UnequalX erratum1UnequalY := by
  have hbar_norm :
      ‖cloudBarycenter erratum1UnequalX - cloudBarycenter erratum1UnequalY‖ = 3 := by
    rw [cloudBarycenter_erratum1UnequalX, cloudBarycenter_erratum1UnequalY,
      show (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] by ext k; fin_cases k <;> simp]
    exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  have hdist_pos : 0 < cloudDist erratum1UnequalX erratum1UnequalY := by
    rw [cloudDist_erratum1UnequalX_erratum1UnequalY]; norm_num
  refine ⟨affineIndependent_fin_three_of_det_ne_zero (by norm_num),
    affineIndependent_fin_three_of_det_ne_zero (by norm_num),
    radialDiam_erratum1UnequalX, cloudDiam_erratum1UnequalX,
    radialDiam_erratum1UnequalY, cloudDiam_erratum1UnequalY,
    cloudDist_erratum1UnequalX_erratum1UnequalY,
    fun i j ↦ greenMatrix_apply_pos hdist_pos i j, ?_, ?_, ?_, ?_⟩
  · rw [radialDiam_erratum1UnequalX, radialDiam_erratum1UnequalY, hbar_norm]
    norm_num
  · rw [cloudDiam_erratum1UnequalX, cloudDiam_erratum1UnequalY, hbar_norm]
    norm_num
  · rw [isAdmissibleClouds_iff, radialDiam_erratum1UnequalX, radialDiam_erratum1UnequalY,
      cloudDist_erratum1UnequalX_erratum1UnequalY]
    norm_num
  · rw [isAdmissibleClouds_iff, cloudDiam_erratum1UnequalX, cloudDiam_erratum1UnequalY,
      cloudDist_erratum1UnequalX_erratum1UnequalY]
    norm_num

end UnequalDiameters

/-! ### 4. Five-Point Planar Stencil Clouds for Higher-Rank Green-Kernel Pivots -/

section StencilClouds

/-- Five-point origin-centered planar cross cloud $(0, 0), (\pm 1, 0), (0, \pm 1)$ in
`EuclideanSpace ℝ (Fin 2)` with barycenter $(0, 0)$ and diameter $2$. -/
noncomputable def erratum2CloudX : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![0, -1]]

/-- Definitional unfolding of `erratum2CloudX`. -/
lemma erratum2CloudX_def :
    erratum2CloudX =
      ![WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![0, -1]] := rfl

@[simp, grind =] lemma erratum2CloudX_zero :
    erratum2CloudX 0 = WithLp.toLp 2 ![0, 0] := rfl

@[simp, grind =] lemma erratum2CloudX_one :
    erratum2CloudX 1 = WithLp.toLp 2 ![-1, 0] := rfl

@[simp, grind =] lemma erratum2CloudX_two :
    erratum2CloudX 2 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] lemma erratum2CloudX_three :
    erratum2CloudX 3 = WithLp.toLp 2 ![0, 1] := rfl

@[simp, grind =] lemma erratum2CloudX_four :
    erratum2CloudX 4 = WithLp.toLp 2 ![0, -1] := rfl

/-- Five-point planar cross cloud $(10, 0), (9, 0), (11, 0), (10, \pm 1)$ in
`EuclideanSpace ℝ (Fin 2)` with barycenter $(10, 0)$ and diameter $2$. -/
noncomputable def erratum2CloudY : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![10, 0],
    WithLp.toLp 2 ![9, 0],
    WithLp.toLp 2 ![11, 0],
    WithLp.toLp 2 ![10, 1],
    WithLp.toLp 2 ![10, -1]]

/-- Definitional unfolding of `erratum2CloudY`. -/
lemma erratum2CloudY_def :
    erratum2CloudY =
      ![WithLp.toLp 2 ![10, 0],
        WithLp.toLp 2 ![9, 0],
        WithLp.toLp 2 ![11, 0],
        WithLp.toLp 2 ![10, 1],
        WithLp.toLp 2 ![10, -1]] := rfl

@[simp, grind =] lemma erratum2CloudY_zero :
    erratum2CloudY 0 = WithLp.toLp 2 ![10, 0] := rfl

@[simp, grind =] lemma erratum2CloudY_one :
    erratum2CloudY 1 = WithLp.toLp 2 ![9, 0] := rfl

@[simp, grind =] lemma erratum2CloudY_two :
    erratum2CloudY 2 = WithLp.toLp 2 ![11, 0] := rfl

@[simp, grind =] lemma erratum2CloudY_three :
    erratum2CloudY 3 = WithLp.toLp 2 ![10, 1] := rfl

@[simp, grind =] lemma erratum2CloudY_four :
    erratum2CloudY 4 = WithLp.toLp 2 ![10, -1] := rfl

/-- Exact barycenter `0` of `erratum2CloudX`. -/
theorem cloudBarycenter_erratum2CloudX :
    cloudBarycenter erratum2CloudX = 0 := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_five]

/-- Exact barycenter `(10, 0)` of `erratum2CloudY`. -/
theorem cloudBarycenter_erratum2CloudY :
    cloudBarycenter erratum2CloudY = WithLp.toLp 2 ![10, 0] := by
  rw [cloudBarycenter_eq_smul_sum]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_five]
  norm_num

private lemma norm_erratum2CloudX_sub_zero_of_ne_zero {i : Fin 5} (hi : i ≠ 0) :
    ‖erratum2CloudX i - WithLp.toLp 2 ![0, 0]‖ = 1 := by
  fin_cases i
  · exact absurd rfl hi
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)

private lemma norm_erratum2CloudY_sub_ten_of_ne_zero {j : Fin 5} (hj : j ≠ 0) :
    ‖erratum2CloudY j - WithLp.toLp 2 ![10, 0]‖ = 1 := by
  fin_cases j
  · exact absurd rfl hj
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  · exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)

/-- Unique strict minimality of index `0` for the distance to `cloudBarycenter erratum2CloudX`. -/
theorem norm_sub_cloudBarycenter_erratum2CloudX_pos {i : Fin 5} (hi : i ≠ 0) :
    ‖erratum2CloudX 0 - cloudBarycenter erratum2CloudX‖ <
      ‖erratum2CloudX i - cloudBarycenter erratum2CloudX‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;> simp
  rw [cloudBarycenter_erratum2CloudX, h0, erratum2CloudX_zero,
    norm_sub_toLp_two_eq (r := 0) (by norm_num) (by norm_num),
    norm_erratum2CloudX_sub_zero_of_ne_zero hi]
  norm_num

/-- Unique strict minimality of index `0` for the distance to `cloudBarycenter erratum2CloudY`. -/
theorem norm_sub_cloudBarycenter_erratum2CloudY_pos {j : Fin 5} (hj : j ≠ 0) :
    ‖erratum2CloudY 0 - cloudBarycenter erratum2CloudY‖ <
      ‖erratum2CloudY j - cloudBarycenter erratum2CloudY‖ := by
  rw [cloudBarycenter_erratum2CloudY, erratum2CloudY_zero,
    norm_sub_toLp_two_eq (r := 0) (by norm_num) (by norm_num),
    norm_erratum2CloudY_sub_ten_of_ne_zero hj]
  norm_num

/-- Radial diameter `2` of `erratum2CloudX`. -/
theorem radialDiam_erratum2CloudX :
    radialDiam erratum2CloudX = 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;> simp
  have hle : ∀ i : Fin 5, ‖erratum2CloudX i - 0‖ ≤ 1 := by
    intro i; rw [h0]
    by_cases hi : i = 0
    · subst hi
      rw [erratum2CloudX_zero, norm_sub_toLp_two_eq (r := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [norm_erratum2CloudX_sub_zero_of_ne_zero hi]
  have heq : ‖erratum2CloudX 1 - 0‖ = 1 := by
    rw [h0, erratum2CloudX_one]; exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  calc radialDiam erratum2CloudX
      = 2 * 1 := radialDiam_eq_of_norm_sub cloudBarycenter_erratum2CloudX hle 1 heq
    _ = 2 := by norm_num

/-- Radial diameter `2` of `erratum2CloudY`. -/
theorem radialDiam_erratum2CloudY :
    radialDiam erratum2CloudY = 2 := by
  have hle : ∀ j : Fin 5, ‖erratum2CloudY j - WithLp.toLp 2 ![10, 0]‖ ≤ 1 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [erratum2CloudY_zero, norm_sub_toLp_two_eq (r := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [norm_erratum2CloudY_sub_ten_of_ne_zero hj]
  have heq : ‖erratum2CloudY 1 - WithLp.toLp 2 ![10, 0]‖ = 1 := by
    rw [erratum2CloudY_one]; exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  calc radialDiam erratum2CloudY
      = 2 * 1 := radialDiam_eq_of_norm_sub cloudBarycenter_erratum2CloudY hle 1 heq
    _ = 2 := by norm_num

/-- Exact inter-cloud distance `8` between `erratum2CloudX` and `erratum2CloudY`. -/
theorem cloudDist_erratum2CloudX_erratum2CloudY :
    cloudDist erratum2CloudX erratum2CloudY = 8 := by
  have hx : ∀ i : Fin 5, erratum2CloudX i 0 ≤ 1 := by
    intro i; fin_cases i <;> norm_num
  have hy : ∀ j : Fin 5, (9 : ℝ) ≤ erratum2CloudY j 0 := by
    intro j; fin_cases j <;> norm_num
  have hpair : ‖erratum2CloudX 2 - erratum2CloudY 1‖ = (9 : ℝ) - 1 := by
    simp only [erratum2CloudX_two, erratum2CloudY_one]
    exact norm_sub_toLp_two_eq (by norm_num) (by norm_num)
  exact (cloudDist_eq_of_coord_zero_bounds hx hy 2 1 hpair).trans (by norm_num)

/-- Affine independence of the planar basis triple `(0, 2, 3)` in `erratum2CloudX` and
`erratum2CloudY`. -/
theorem affineIndependent_erratum2Clouds :
    AffineIndependent ℝ (erratum2CloudX ∘ ![0, 2, 3]) ∧
    AffineIndependent ℝ (erratum2CloudY ∘ ![0, 2, 3]) :=
  ⟨affineIndependent_fin_three_of_det_ne_zero (by norm_num),
    affineIndependent_fin_three_of_det_ne_zero (by norm_num)⟩

end StencilClouds


/-! ### 5. Discrepancy 2 & Discrepancy 3: Negative Second Pivot and Residual Subscripts -/


section NegativePivotAndResidualSubscripts

private lemma greenMatrix_erratum2_00 :
    greenMatrix erratum2CloudX erratum2CloudY 0 0 = 1 / 10 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_zero, erratum2CloudY_zero,
    norm_sub_toLp_two_eq (r := 10) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_10 :
    greenMatrix erratum2CloudX erratum2CloudY 1 0 = 1 / 11 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_one, erratum2CloudY_zero,
    norm_sub_toLp_two_eq (r := 11) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_01 :
    greenMatrix erratum2CloudX erratum2CloudY 0 1 = 1 / 9 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_zero, erratum2CloudY_one,
    norm_sub_toLp_two_eq (r := 9) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_11 :
    greenMatrix erratum2CloudX erratum2CloudY 1 1 = 1 / 10 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_one, erratum2CloudY_one,
    norm_sub_toLp_two_eq (r := 10) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_02 :
    greenMatrix erratum2CloudX erratum2CloudY 0 2 = 1 / 11 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_zero, erratum2CloudY_two,
    norm_sub_toLp_two_eq (r := 11) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_12 :
    greenMatrix erratum2CloudX erratum2CloudY 1 2 = 1 / 12 := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_one, erratum2CloudY_two,
    norm_sub_toLp_two_eq (r := 12) (by norm_num) (by norm_num)]; norm_num

private lemma greenMatrix_erratum2_03 :
    greenMatrix erratum2CloudX erratum2CloudY 0 3 = (Real.sqrt 101)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_zero, erratum2CloudY_three,
    norm_sub_toLp_two]; congr 2; norm_num

private lemma greenMatrix_erratum2_13 :
    greenMatrix erratum2CloudX erratum2CloudY 1 3 = (Real.sqrt 122)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_one, erratum2CloudY_three,
    norm_sub_toLp_two]; congr 2; norm_num

private lemma greenMatrix_erratum2_04 :
    greenMatrix erratum2CloudX erratum2CloudY 0 4 = (Real.sqrt 101)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_zero, erratum2CloudY_four,
    norm_sub_toLp_two]; congr 2; norm_num

private lemma greenMatrix_erratum2_14 :
    greenMatrix erratum2CloudX erratum2CloudY 1 4 = (Real.sqrt 122)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def, erratum2CloudX_one, erratum2CloudY_four,
    norm_sub_toLp_two]; congr 2; norm_num

private lemma abs_offAxis_green_residual_lt :
    |(Real.sqrt 122)⁻¹ - (1 / 11 : ℝ) * (Real.sqrt 101)⁻¹ / (1 / 10)| < 1 / 990 := by
  have h122_pos : (0 : ℝ) < Real.sqrt 122 := Real.sqrt_pos.mpr (by norm_num)
  have h101_pos : (0 : ℝ) < Real.sqrt 101 := Real.sqrt_pos.mpr (by norm_num)
  have h11_lt : (11 : ℝ) < Real.sqrt 122 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h101_lt : Real.sqrt 101 < 101 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv122_lt : (Real.sqrt 122)⁻¹ < 1 / 11 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) h11_lt
  have hinv101_gt : 10 / 101 < (Real.sqrt 101)⁻¹ := by
    rw [show (10 / 101 : ℝ) = (101 / 10)⁻¹ by norm_num]
    exact inv_strictAnti₀ h101_pos h101_lt
  have hcross_le : 10 * Real.sqrt 122 ≤ 11 * Real.sqrt 101 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hnonneg : 0 ≤ (Real.sqrt 122)⁻¹ - (10 / 11 : ℝ) * (Real.sqrt 101)⁻¹ := by
    have hdiv : (10 / 11 : ℝ) * (Real.sqrt 101)⁻¹ ≤ (Real.sqrt 122)⁻¹ := by
      rw [show (10 / 11 : ℝ) * (Real.sqrt 101)⁻¹ = 10 / (11 * Real.sqrt 101) by ring,
        ← one_div (Real.sqrt 122), div_le_div_iff₀ (by positivity) h122_pos]
      linarith
    linarith
  rw [show (1 / 11 : ℝ) * (Real.sqrt 101)⁻¹ / (1 / 10) = (10 / 11) * (Real.sqrt 101)⁻¹ by ring,
    abs_of_nonneg hnonneg]
  linarith

private lemma acaStep_erratum2_11 :
    acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 1 = -1 / 990 := by
  rw [acaStep_apply, greenMatrix_erratum2_11, greenMatrix_erratum2_10, greenMatrix_erratum2_01,
    greenMatrix_erratum2_00]
  norm_num

private lemma abs_acaStep_erratum2_row1_lt {j : Fin 5} (hj : j ≠ 1) :
    |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 j| <
      |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 1| := by
  rw [acaStep_erratum2_11, show |(-1 / 990 : ℝ)| = 1 / 990 by norm_num]
  fin_cases j
  · change |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 0| < 1 / 990
    have h0 : acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 0 = 0 :=
      acaStep_pivot_col (by rw [greenMatrix_erratum2_00]; norm_num) 1
    rw [h0]; norm_num
  · exact absurd rfl hj
  · change |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 2| < 1 / 990
    rw [acaStep_apply, greenMatrix_erratum2_12, greenMatrix_erratum2_10, greenMatrix_erratum2_02,
      greenMatrix_erratum2_00]
    norm_num
  · change |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 3| < 1 / 990
    rw [acaStep_apply, greenMatrix_erratum2_13, greenMatrix_erratum2_10, greenMatrix_erratum2_03,
      greenMatrix_erratum2_00]
    exact abs_offAxis_green_residual_lt
  · change |acaStep (greenMatrix erratum2CloudX erratum2CloudY) 0 0 1 4| < 1 / 990
    rw [acaStep_apply, greenMatrix_erratum2_14, greenMatrix_erratum2_10, greenMatrix_erratum2_04,
      greenMatrix_erratum2_00]
    exact abs_offAxis_green_residual_lt

/-- On the separated `(1 / 4)`-admissible planar 5-point clouds `erratum2CloudX` and
`erratum2CloudY` (`cloudDist = 8 > 0`, `radialDiam = 2 > 0`, affinely spanning `ℝ²`, with `(0, 0)`
as the unique closest point pair to the cloud barycenters), the Green-kernel matrix
`A = greenMatrix erratum2CloudX erratum2CloudY` after deflating the barycenter pivot `(0, 0)` has
column `j₂ = 1` as the strict global maximizer of `|acaStep A 0 0 1 j|` (selected by
`classicalACAPivotCol`), yet the pivot value `p₂ = acaStep A 0 0 1 1 = -1 / 990` is strictly
negative: no real scalar satisfies `s ^ 2 = p₂`, scaling by `Real.sqrt p₂` without `|·|` collapses
the rank-one outer product to `0 ≠ rankOneCross (acaStep A 0 0) 1 1`, whereas
`acaSkeletonCol p₂` and `acaSkeletonRow p₂` (using `Real.sqrt |p₂|`) recover
`rankOneCross (acaStep A 0 0) 1 1` exactly. -/
theorem erratum2_negative_second_pivot_counterexample :
    let A : Matrix (Fin 5) (Fin 5) ℝ := greenMatrix erratum2CloudX erratum2CloudY
    let R₁ : Matrix (Fin 5) (Fin 5) ℝ := acaStep A 0 0
    let uTilde : Fin 5 → ℝ := fun i ↦ R₁ i 1
    let vTilde : Fin 5 → ℝ := fun j ↦ R₁ 1 j
    let p₂ : ℝ := R₁ 1 1
    0 < cloudDist erratum2CloudX erratum2CloudY ∧
    0 < radialDiam erratum2CloudX ∧
    0 < radialDiam erratum2CloudY ∧
    IsAdmissibleClouds (1 / 4) (radialDiam erratum2CloudX) (radialDiam erratum2CloudY)
      erratum2CloudX erratum2CloudY ∧
    AffineIndependent ℝ (erratum2CloudX ∘ ![0, 2, 3]) ∧
    AffineIndependent ℝ (erratum2CloudY ∘ ![0, 2, 3]) ∧
    (∀ i : Fin 5, i ≠ 0 →
      ‖erratum2CloudX 0 - cloudBarycenter erratum2CloudX‖ <
        ‖erratum2CloudX i - cloudBarycenter erratum2CloudX‖) ∧
    (∀ j : Fin 5, j ≠ 0 →
      ‖erratum2CloudY 0 - cloudBarycenter erratum2CloudY‖ <
        ‖erratum2CloudY j - cloudBarycenter erratum2CloudY‖) ∧
    (∀ j : Fin 5, j ≠ 1 → |R₁ 1 j| < |R₁ 1 1|) ∧
    classicalACAPivotCol vTilde = 1 ∧
    p₂ = -1 / 990 ∧
    p₂ < 0 ∧
    (¬ ∃ s : ℝ, s ^ 2 = p₂) ∧
    vecMulVec ((Real.sign p₂ / Real.sqrt p₂) • uTilde) ((1 / Real.sqrt p₂) • vTilde) = 0 ∧
    vecMulVec ((Real.sign p₂ / Real.sqrt p₂) • uTilde) ((1 / Real.sqrt p₂) • vTilde) ≠
      rankOneCross R₁ 1 1 ∧
    vecMulVec (acaSkeletonCol p₂ uTilde) (acaSkeletonRow p₂ vTilde) = rankOneCross R₁ 1 1 := by
  intro A R₁ uTilde vTilde p₂
  have hdist : cloudDist erratum2CloudX erratum2CloudY = 8 :=
    cloudDist_erratum2CloudX_erratum2CloudY
  have hradX : radialDiam erratum2CloudX = 2 := radialDiam_erratum2CloudX
  have hradY : radialDiam erratum2CloudY = 2 := radialDiam_erratum2CloudY
  have hp₂ : p₂ = -1 / 990 := acaStep_erratum2_11
  have hp₂_neg : p₂ < 0 := by rw [hp₂]; norm_num
  have hp₂_ne : p₂ ≠ 0 := hp₂_neg.ne
  obtain ⟨haffX, haffY⟩ := affineIndependent_erratum2Clouds
  have hcol : classicalACAPivotCol vTilde = 1 := by
    by_contra hne
    exact lt_irrefl _
      ((abs_acaStep_erratum2_row1_lt hne).trans_le (abs_le_classicalACAPivotCol vTilde 1))
  have hzero_vec :
      vecMulVec ((Real.sign p₂ / Real.sqrt p₂) • uTilde) ((1 / Real.sqrt p₂) • vTilde) = 0 := by
    ext i j
    simp [vecMulVec_apply, Real.sqrt_eq_zero_of_nonpos hp₂_neg.le]
  have hcross_ne : rankOneCross R₁ 1 1 ≠ 0 := by
    intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    rw [rankOneCross_apply, Matrix.zero_apply, mul_div_cancel_right₀ _ hp₂_ne] at h11
    exact hp₂_ne h11
  have hskel :
      vecMulVec (acaSkeletonCol p₂ uTilde) (acaSkeletonRow p₂ vTilde) = rankOneCross R₁ 1 1 := by
    rw [vecMulVec_acaSkeletonCol_acaSkeletonRow hp₂_ne, rankOneCross_def]
  refine ⟨by rw [hdist]; norm_num, by rw [hradX]; norm_num, by rw [hradY]; norm_num,
    by rw [isAdmissibleClouds_iff, hradX, hradY, hdist]; norm_num,
    haffX, haffY, fun _ hi ↦ norm_sub_cloudBarycenter_erratum2CloudX_pos hi,
    fun _ hj ↦ norm_sub_cloudBarycenter_erratum2CloudY_pos hj,
    fun _ hj ↦ abs_acaStep_erratum2_row1_lt hj, hcol, hp₂, hp₂_neg,
    fun ⟨s, hs⟩ ↦ by nlinarith [sq_nonneg s],
    hzero_vec, by rw [hzero_vec]; exact hcross_ne.symm, hskel⟩

/-- Pointwise identity expressing the `k`-th ACA residual entry `acaResidual A pivots k i j` as
`A i j - acaApprox A pivots k i j`; in particular, evaluating column `j_l` or row `i_l` of
`acaResidual A pivots (l - 1)` subtracts `acaApprox A pivots (l - 1)` at the matching entry `(i,
j_l)` or `(i_l, j)`. -/
theorem acaResidual_eq_sub_acaApprox {N M K : Type*} [Field K]
    (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) (i : N) (j : M) :
    acaResidual A pivots k i j = A i j - acaApprox A pivots k i j := by
  rw [acaApprox_def, Matrix.sub_apply, sub_sub_cancel]

/-- On the separated `(1 / 4)`-admissible planar Green-kernel matrix
`A = greenMatrix erratum2CloudX erratum2CloudY` with first pivot `(i₁, j₁) = (0, 0)` and second
pivot `(i₂, j₂) = (1, 1)`, `acaApprox A pivots 1` interpolates `A` along pivot column `j₁` and
pivot row `i₁`, so subtracting `acaApprox A pivots 1` at the previous-step indices `j₁` and `i₁`
yields `(fun i ↦ A i j₂ - acaApprox A pivots 1 i j₁) ≠ (fun i ↦ acaResidual A pivots 1 i j₂)` and
`(fun j ↦ A i₂ j - acaApprox A pivots 1 i₁ j) ≠ (fun j ↦ acaResidual A pivots 1 i₂ j)`, whereas
subtracting `acaApprox A pivots 1` at the current-step indices `j₂` and `i₂` recovers
`acaResidual A pivots 1` identically. -/
theorem erratum3_residual_subscript_counterexample :
    let A : Matrix (Fin 5) (Fin 5) ℝ := greenMatrix erratum2CloudX erratum2CloudY
    let i₁ : Fin 5 := 0
    let j₁ : Fin 5 := 0
    let i₂ : Fin 5 := 1
    let j₂ : Fin 5 := 1
    let pivots : ℕ → Fin 5 × Fin 5 := fun l ↦ if l = 0 then (i₁, j₁) else (i₂, j₂)
    0 < cloudDist erratum2CloudX erratum2CloudY ∧
    IsAdmissibleClouds (1 / 4) (radialDiam erratum2CloudX) (radialDiam erratum2CloudY)
      erratum2CloudX erratum2CloudY ∧
    (∀ i : Fin 5, acaApprox A pivots 1 i j₁ = A i j₁) ∧
    (∀ j : Fin 5, acaApprox A pivots 1 i₁ j = A i₁ j) ∧
    (fun i ↦ A i j₂ - acaApprox A pivots 1 i j₁) ≠ (fun i ↦ acaResidual A pivots 1 i j₂) ∧
    (fun j ↦ A i₂ j - acaApprox A pivots 1 i₁ j) ≠ (fun j ↦ acaResidual A pivots 1 i₂ j) ∧
    (∀ i : Fin 5, acaResidual A pivots 1 i j₂ = A i j₂ - acaApprox A pivots 1 i j₂) ∧
    (∀ j : Fin 5, acaResidual A pivots 1 i₂ j = A i₂ j - acaApprox A pivots 1 i₂ j) := by
  intro A i₁ j₁ i₂ j₂ pivots
  have hp0 : ∀ l < 1, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0 := by
    intro l hl; obtain rfl : l = 0 := by omega
    change greenMatrix erratum2CloudX erratum2CloudY 0 0 ≠ 0
    rw [greenMatrix_erratum2_00]; norm_num
  have hcol_interp : ∀ i : Fin 5, acaApprox A pivots 1 i j₁ = A i j₁ :=
    fun i ↦ acaApprox_col_eq hp0 Nat.zero_lt_one i
  have hrow_interp : ∀ j : Fin 5, acaApprox A pivots 1 i₁ j = A i₁ j :=
    fun j ↦ acaApprox_row_eq hp0 Nat.zero_lt_one j
  have hcol_ne :
      (fun i ↦ A i j₂ - acaApprox A pivots 1 i j₁) ≠ (fun i ↦ acaResidual A pivots 1 i j₂) := by
    intro heq; have h0 := congr_fun heq 0
    have hres0 : acaResidual A pivots 1 0 j₂ = 0 := acaResidual_row_eq_zero hp0 Nat.zero_lt_one j₂
    dsimp only [j₁, j₂] at h0 hcol_interp hres0; rw [hcol_interp 0, hres0] at h0
    change greenMatrix erratum2CloudX erratum2CloudY 0 1 -
      greenMatrix erratum2CloudX erratum2CloudY 0 0 = 0 at h0
    rw [greenMatrix_erratum2_01, greenMatrix_erratum2_00] at h0; norm_num at h0
  have hrow_ne :
      (fun j ↦ A i₂ j - acaApprox A pivots 1 i₁ j) ≠ (fun j ↦ acaResidual A pivots 1 i₂ j) := by
    intro heq; have h0 := congr_fun heq 0
    have hres0 : acaResidual A pivots 1 i₂ 0 = 0 := acaResidual_col_eq_zero hp0 Nat.zero_lt_one i₂
    dsimp only [i₁, i₂] at h0 hrow_interp hres0; rw [hrow_interp 0, hres0] at h0
    change greenMatrix erratum2CloudX erratum2CloudY 1 0 -
      greenMatrix erratum2CloudX erratum2CloudY 0 0 = 0 at h0
    rw [greenMatrix_erratum2_10, greenMatrix_erratum2_00] at h0; norm_num at h0
  refine ⟨by rw [cloudDist_erratum2CloudX_erratum2CloudY]; norm_num,
    by rw [isAdmissibleClouds_iff, radialDiam_erratum2CloudX, radialDiam_erratum2CloudY,
         cloudDist_erratum2CloudX_erratum2CloudY]; norm_num,
    hcol_interp, hrow_interp, hcol_ne, hrow_ne,
    fun i ↦ acaResidual_eq_sub_acaApprox A pivots 1 i j₂,
    fun j ↦ acaResidual_eq_sub_acaApprox A pivots 1 i₂ j⟩

end NegativePivotAndResidualSubscripts


end Papers.arxiv_2502_03886
