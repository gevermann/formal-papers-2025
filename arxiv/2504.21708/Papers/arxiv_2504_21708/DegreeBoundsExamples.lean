module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21708.DegreeBounds

/-!
# Worked Examples for Weighted and Invariant-Ring Degree Bounds (Examples 4.1, 4.3, 4.6, 4.7) and
Theorem 4.8

This module formalizes the concrete worked examples from Section 4 (*Some degree bounds*) of
Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`), together with a complete joint non-vacuity instantiation of Theorem 4.8
on the non-trivial finite pseudo-reflection group $S_2 \le \mathrm{GL}_2(\mathbb{Q})$:
* Example 4.1 (lines 746–748): weighted homogeneous generators
  $g_1 = x_1^2 + x_2^5$ and $g_2 = x_2$ for $W = (5, 2)$.
* Example 4.3 (lines 793–795): weighted representation $h = x_1^2 = f(g_1, g_2)$ with
  $f = u_1 - u_2^5$ and $\deg_{W'}(f) = \deg_W(h) = 10$.
* Examples 4.6 and 4.7 (lines 836–858): trivariate power-sum and elementary symmetric invariant
  representations illustrating $\deg(f) = \deg(h) = 3$ and strict inequality
  $\deg(f) = 1 < 3 = \deg(h)$.
* Theorem 4.8 (lines 803–815, 862–873): joint non-vacuity instantiation on
  $S_2 = \langle \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \rangle \le
  \mathrm{GL}_2(\mathbb{Q})$, elementary symmetric invariants $g = (x_1 + x_2, x_1 x_2)$, and
  $h = x_1^2 + x_2^2 = f(g_1, g_2)$ with $f = u_1^2 - 2 u_2$, including the characteristic-zero
  eigenvalue characterization `isPseudoReflection_iff_charpoly_of_mem_finite` and all four
  Theorem 4.8 formulations (`theorem_4_8_pseudoReflectionGroup`,
  `theorem_4_8_pseudoReflectionGroup_row`, `theorem_4_8_of_isPseudoReflectionGroup`, and
  `theorem_4_8_of_isPseudoReflectionGroup_row`).

## Main declarations

* `Papers.«arxiv-2504.21708».example4_1_W`, `Papers.«arxiv-2504.21708».example4_1_g1`,
  `Papers.«arxiv-2504.21708».example4_1_g2`, `Papers.«arxiv-2504.21708».example4_1_g`,
  `Papers.«arxiv-2504.21708».example4_1_isWeightedHomogeneous_g1`,
  `Papers.«arxiv-2504.21708».example4_1_isWeightedHomogeneous_g2`,
  `Papers.«arxiv-2504.21708».example4_1_weightedTotalDegree_g1`,
  `Papers.«arxiv-2504.21708».example4_1_weightedTotalDegree_g2`.
* `Papers.«arxiv-2504.21708».example4_3_h`, `Papers.«arxiv-2504.21708».example4_3_f`,
  `Papers.«arxiv-2504.21708».example4_3_W'`,
  `Papers.«arxiv-2504.21708».example4_3_generatorWeights`,
  `Papers.«arxiv-2504.21708».example4_3_aeval`,
  `Papers.«arxiv-2504.21708».example4_3_weightedTotalDegree_h`,
  `Papers.«arxiv-2504.21708».example4_3_weightedTotalDegree_f`,
  `Papers.«arxiv-2504.21708».example4_3_weightedTotalDegree_f_eq_h`.
* `Papers.«arxiv-2504.21708».example4_6_g`, `Papers.«arxiv-2504.21708».example4_6_h`,
  `Papers.«arxiv-2504.21708».example4_6_f`, `Papers.«arxiv-2504.21708».example4_6_W'`,
  `Papers.«arxiv-2504.21708».example4_6_totalDegreeWeights`,
  `Papers.«arxiv-2504.21708».example4_6_aeval`,
  `Papers.«arxiv-2504.21708».example4_6_totalDegree_h`,
  `Papers.«arxiv-2504.21708».example4_6_weightedTotalDegree_f`,
  `Papers.«arxiv-2504.21708».example4_6_totalDegree_f`.
* `Papers.«arxiv-2504.21708».example4_7_g`, `Papers.«arxiv-2504.21708».example4_7_h`,
  `Papers.«arxiv-2504.21708».example4_7_f`,
  `Papers.«arxiv-2504.21708».example4_7_totalDegreeWeights`,
  `Papers.«arxiv-2504.21708».example4_7_aeval`,
  `Papers.«arxiv-2504.21708».example4_7_totalDegree_h`,
  `Papers.«arxiv-2504.21708».example4_7_weightedTotalDegree_f`,
  `Papers.«arxiv-2504.21708».example4_7_totalDegree_f`,
  `Papers.«arxiv-2504.21708».example4_7_totalDegree_f_lt_totalDegree_h`.
* `Papers.«arxiv-2504.21708».s2SwapGL`, `Papers.«arxiv-2504.21708».s2SwapGL_sq`,
  `Papers.«arxiv-2504.21708».s2SwapGL_inv`, `Papers.«arxiv-2504.21708».s2SwapGL_ne_one`,
  `Papers.«arxiv-2504.21708».charpoly_s2SwapGL`,
  `Papers.«arxiv-2504.21708».isPseudoReflection_s2SwapGL`,
  `Papers.«arxiv-2504.21708».s2SubgroupRat`, `Papers.«arxiv-2504.21708».mem_s2SubgroupRat_iff`,
  `Papers.«arxiv-2504.21708».instFiniteS2SubgroupRat`,
  `Papers.«arxiv-2504.21708».isPseudoReflectionGroup_s2SubgroupRat`,
  `Papers.«arxiv-2504.21708».s2_isPseudoReflection_iff_charpoly`,
  `Papers.«arxiv-2504.21708».s2_g`, `Papers.«arxiv-2504.21708».s2_α`,
  `Papers.«arxiv-2504.21708».s2_α_def`, `Papers.«arxiv-2504.21708».s2_mem_fullRankLocus`,
  `Papers.«arxiv-2504.21708».s2_g_algebraicIndependent`,
  `Papers.«arxiv-2504.21708».s2_g_isHomogeneous`,
  `Papers.«arxiv-2504.21708».fixedPoints_subalgebra_s2SubgroupRat`,
  `Papers.«arxiv-2504.21708».rowInvariant_s2SubgroupRat`,
  `Papers.«arxiv-2504.21708».s2_γ₁`, `Papers.«arxiv-2504.21708».s2_γ₁_computesFamily`,
  `Papers.«arxiv-2504.21708».s2_h`, `Papers.«arxiv-2504.21708».s2_f`,
  `Papers.«arxiv-2504.21708».s2_γ₂`, `Papers.«arxiv-2504.21708».s2_γ₂_computesPoly`,
  `Papers.«arxiv-2504.21708».s2_h_mem_fixedPoints`,
  `Papers.«arxiv-2504.21708».s2_h_rowInvariant`,
  `Papers.«arxiv-2504.21708».s2_representationAlg_eq_f`,
  `Papers.«arxiv-2504.21708».s2_theorem_4_8_pseudoReflectionGroup`,
  `Papers.«arxiv-2504.21708».s2_theorem_4_8_pseudoReflectionGroup_row`,
  `Papers.«arxiv-2504.21708».s2_theorem_4_8_of_isPseudoReflectionGroup`,
  `Papers.«arxiv-2504.21708».s2_theorem_4_8_of_isPseudoReflectionGroup_row`.

## Source correspondence

* `main.tex`:
  - Example 4.1 (lines 746–748).
  - Example 4.3 (lines 793–795).
  - Examples 4.6 and 4.7 (lines 836–858).
  - Theorem 4.4 / Theorem 4.8 (lines 803–815, 862–873).
-/

public section

namespace Papers.arxiv_2504_21708

/-! ### 1. Example 4.1: Weighted Homogeneous Generators ($W = (5, 2)$) -/

/-- The weight vector $W = (5, 2)$ in two variables. -/
def example4_1_W : Fin 2 → ℕ := ![5, 2]

/-- The polynomial $g_1 = x_1^2 + x_2^5 \in \mathbb{Q}[x_1, x_2]$. -/
noncomputable def example4_1_g1 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 5

/-- The polynomial $g_2 = x_2 \in \mathbb{Q}[x_1, x_2]$. -/
noncomputable def example4_1_g2 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1

/-- The pair of generators $g = (g_1, g_2) = (x_1^2 + x_2^5, x_2)$. -/
noncomputable def example4_1_g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![example4_1_g1, example4_1_g2]

/-- $g_1 = x_1^2 + x_2^5$ is $(5, 2)$-weighted homogeneous of weighted degree $10$. -/
theorem example4_1_isWeightedHomogeneous_g1 :
    example4_1_g1.IsWeightedHomogeneous example4_1_W 10 := by
  have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous
      example4_1_W 10 := by
    simpa [example4_1_W] using
      (MvPolynomial.isWeightedHomogeneous_X ℚ example4_1_W (0 : Fin 2)).pow 2
  have h1 : (MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous
      example4_1_W 10 := by
    simpa [example4_1_W] using
      (MvPolynomial.isWeightedHomogeneous_X ℚ example4_1_W (1 : Fin 2)).pow 5
  exact h0.add h1

/-- $g_2 = x_2$ is $(5, 2)$-weighted homogeneous of weighted degree $2$. -/
theorem example4_1_isWeightedHomogeneous_g2 :
    example4_1_g2.IsWeightedHomogeneous example4_1_W 2 := by
  simpa [example4_1_g2, example4_1_W] using
    MvPolynomial.isWeightedHomogeneous_X ℚ example4_1_W (1 : Fin 2)

/-- The $(5, 2)$-weighted total degree of $g_1 = x_1^2 + x_2^5$ is $10$. -/
theorem example4_1_weightedTotalDegree_g1 :
    example4_1_g1.weightedTotalDegree example4_1_W = 10 := by
  refine weightedTotalDegree_of_isWeightedHomogeneous example4_1_isWeightedHomogeneous_g1 ?_
  intro h0
  have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
  simp [example4_1_g1] at heval

/-- The $(5, 2)$-weighted total degree of $g_2 = x_2$ is $2$. -/
theorem example4_1_weightedTotalDegree_g2 :
    example4_1_g2.weightedTotalDegree example4_1_W = 2 := by
  simp [example4_1_g2, example4_1_W, weightedTotalDegree_X]

/-! ### 2. Example 4.3: Weighted Representation ($h = x_1^2 = g_1 - g_2^5$) -/

/-- The target polynomial $h = x_1^2 \in \mathbb{Q}[x_1, x_2]$. -/
noncomputable def example4_3_h : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2

/-- The representing polynomial $f = u_1 - u_2^5 \in \mathbb{Q}[u_1, u_2]$ such that
$f(g_1, g_2) = (x_1^2 + x_2^5) - x_2^5 = x_1^2 = h$. -/
noncomputable def example4_3_f : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 - MvPolynomial.X 1 ^ 5

/-- The induced generator weight vector $W' = (\deg_W(g_1), \deg_W(g_2)) = (10, 2)$. -/
def example4_3_W' : Fin 2 → ℕ := ![10, 2]

/-- The generator weights of `example4_1_g` with respect to `example4_1_W = (5, 2)` equal
`example4_3_W' = (10, 2)`. -/
theorem example4_3_generatorWeights :
    generatorWeights example4_1_W example4_1_g = example4_3_W' := by
  ext i
  fin_cases i
  · simpa [generatorWeights_apply, example4_1_g, example4_3_W'] using
      example4_1_weightedTotalDegree_g1
  · simpa [generatorWeights_apply, example4_1_g, example4_3_W'] using
      example4_1_weightedTotalDegree_g2

/-- Substituting $(g_1, g_2) = (x_1^2 + x_2^5, x_2)$ into $f = u_1 - u_2^5$ yields $h = x_1^2$. -/
theorem example4_3_aeval :
    MvPolynomial.aeval example4_1_g example4_3_f = example4_3_h := by
  simp [example4_3_f, example4_1_g, example4_1_g1, example4_1_g2, example4_3_h]

/-- The $(5, 2)$-weighted total degree of $h = x_1^2$ is $10$. -/
theorem example4_3_weightedTotalDegree_h :
    example4_3_h.weightedTotalDegree example4_1_W = 10 := by
  have hhom : example4_3_h.IsWeightedHomogeneous example4_1_W 10 := by
    simpa [example4_3_h, example4_1_W] using
      (MvPolynomial.isWeightedHomogeneous_X ℚ example4_1_W (0 : Fin 2)).pow 2
  refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
  intro h0
  have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
  simp [example4_3_h] at heval

/-- The $(10, 2)$-weighted total degree of $f = u_1 - u_2^5$ is $10$. -/
theorem example4_3_weightedTotalDegree_f :
    example4_3_f.weightedTotalDegree example4_3_W' = 10 := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous
      example4_3_W' 10 := by
    simpa [example4_3_W'] using
      MvPolynomial.isWeightedHomogeneous_X ℚ example4_3_W' (0 : Fin 2)
  have h1 : (MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous
      example4_3_W' 10 := by
    simpa [example4_3_W'] using
      (MvPolynomial.isWeightedHomogeneous_X ℚ example4_3_W' (1 : Fin 2)).pow 5
  refine weightedTotalDegree_of_isWeightedHomogeneous (h0.sub h1) ?_
  intro hzero
  have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) hzero
  simp [example4_3_f] at heval

/-- In the example $h = x_1^2 = f(g_1, g_2)$, $\deg_{W'}(f) = \deg_W(h) = 10$. -/
theorem example4_3_weightedTotalDegree_f_eq_h :
    example4_3_f.weightedTotalDegree example4_3_W' =
      example4_3_h.weightedTotalDegree example4_1_W := by
  rw [example4_3_weightedTotalDegree_f, example4_3_weightedTotalDegree_h]

/-! ### 3. Examples 4.6 and 4.7: Symmetric Polynomial Examples in Three Variables -/

/-- The power-sum symmetric generators
$g = (x_1 + x_2 + x_3,\; x_1^2 + x_2^2 + x_3^2,\; x_1^3 + x_2^3 + x_3^3)$ in
$\mathbb{Q}[x_1, x_2, x_3]$. -/
noncomputable def example4_6_g : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2,
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3]

/-- The symmetric polynomial
$h = x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3 \in \mathbb{Q}[x_1, x_2, x_3]$. -/
noncomputable def example4_6_h : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 -
    MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2

/-- The representing polynomial
$f = -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3 \in \mathbb{Q}[u_1, u_2, u_3]$. -/
noncomputable def example4_6_f : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.X 0 +
    MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2

/-- The degree weight vector $W' = (1, 2, 3)$. -/
def example4_6_W' : Fin 3 → ℕ := ![1, 2, 3]

/-- Each power-sum generator `example4_6_g i` has total degree $i + 1$, so
`totalDegreeWeights example4_6_g = (1, 2, 3)`. -/
theorem example4_6_totalDegreeWeights :
    totalDegreeWeights example4_6_g = example4_6_W' := by
  ext i
  rw [totalDegreeWeights_apply]
  fin_cases i
  · change (example4_6_g 0).totalDegree = 1
    rw [← MvPolynomial.weightedTotalDegree_one]
    have hhom : (example4_6_g 0).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).add
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).add
        (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3))
    refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
    simp [example4_6_g] at heval
  · change (example4_6_g 1).totalDegree = 2
    rw [← MvPolynomial.weightedTotalDegree_one]
    have hhom : (example4_6_g 1).IsHomogeneous (1 * 2) :=
      (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 2).add
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 2)).add
        ((MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 2)
    refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
    simp [example4_6_g] at heval
  · change (example4_6_g 2).totalDegree = 3
    rw [← MvPolynomial.weightedTotalDegree_one]
    have hhom : (example4_6_g 2).IsHomogeneous (1 * 3) :=
      (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 3).add
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 3)).add
        ((MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 3)
    refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
    simp [example4_6_g] at heval

/-- Substituting the power-sum generators `example4_6_g` into `example4_6_f` recovers
`example4_6_h`. -/
theorem example4_6_aeval :
    MvPolynomial.aeval example4_6_g example4_6_f = example4_6_h := by
  have hC1 : MvPolynomial.C (-1 / 3 : ℚ) =
      -(MvPolynomial.C (1 / 3 : ℚ) : MvPolynomial (Fin 3) ℚ) := by
    rw [← map_neg, neg_div]
  have hC3 : (3 : MvPolynomial (Fin 3) ℚ) * MvPolynomial.C (1 / 3 : ℚ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 3, ← map_mul]; norm_num
  have hC2 : (MvPolynomial.C (2 : ℚ) : MvPolynomial (Fin 3) ℚ) = 2 :=
    map_ofNat MvPolynomial.C 2
  have hg2 : example4_6_g 2 =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 := rfl
  simp only [example4_6_f, example4_6_h, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  rw [show example4_6_g 0 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 from rfl,
    show example4_6_g 1 =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 from rfl,
    hg2, hC1, hC2]
  linear_combination
    -(MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) * hC3

/-- The total degree of $h = x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3$ is $3$. -/
theorem example4_6_totalDegree_h :
    example4_6_h.totalDegree = 3 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  let p₃ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 -
      MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let p₁ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have hsplit : example4_6_h = p₃ - p₁ := by
    dsimp [example4_6_h, p₃, p₁]; ring
  have hp₃_hom : p₃.IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
    have hpow : (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 :
        MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
      simpa using (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 3).add
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 3)).add
        ((MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 3)
    have hxyz : (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
      simpa [mul_assoc] using
        (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
          (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).mul
          (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3))).C_mul (2 : ℚ)
    exact hpow.sub hxyz
  have hp₃_ne : p₃ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
    simp [p₃] at heval
  have hp₁_hom : p₁.IsWeightedHomogeneous (fun _ ↦ 1) 1 :=
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).add
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).add
      (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3))
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
    simp [p₁] at heval
  have hp₁_deg : p₁.weightedTotalDegree (fun _ ↦ 1) < 3 := by
    rw [weightedTotalDegree_of_isWeightedHomogeneous hp₁_hom hp₁_ne]
    decide
  rw [hsplit]
  exact weightedTotalDegree_sub_eq_left_of_isWeightedHomogeneous hp₃_hom hp₃_ne hp₁_deg

/-- The $(1, 2, 3)$-weighted total degree of
$f = -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3$ is $3$. -/
theorem example4_6_weightedTotalDegree_f :
    example4_6_f.weightedTotalDegree example4_6_W' = 3 := by
  let q₃ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2
  let q₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  have hsplit : example4_6_f = q₃ - q₁ := by
    dsimp [example4_6_f, q₃, q₁]; ring
  have hq₃_hom : q₃.IsWeightedHomogeneous example4_6_W' 3 := by
    have ht1 : (MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 :
        MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous example4_6_W' 3 := by
      simpa [example4_6_W'] using
        ((MvPolynomial.isWeightedHomogeneous_X ℚ example4_6_W' (0 : Fin 3)).pow 3).C_mul
          (-1 / 3 : ℚ)
    have ht2 : (MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous example4_6_W' 3 := by
      simpa [example4_6_W'] using
        (MvPolynomial.isWeightedHomogeneous_X ℚ example4_6_W' (0 : Fin 3)).mul
          (MvPolynomial.isWeightedHomogeneous_X ℚ example4_6_W' (1 : Fin 3))
    have ht3 : (MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous example4_6_W' 3 := by
      simpa [example4_6_W'] using
        (MvPolynomial.isWeightedHomogeneous_X ℚ example4_6_W' (2 : Fin 3)).C_mul (1 / 3 : ℚ)
    exact (ht1.add ht2).add ht3
  have hq₃_ne : q₃ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![0, 0, 3] : Fin 3 → ℚ)) h0
    simp [q₃] at heval
  have hq₁_deg : q₁.weightedTotalDegree example4_6_W' < 3 := by
    simp [q₁, example4_6_W', weightedTotalDegree_X]
  rw [hsplit]
  exact weightedTotalDegree_sub_eq_left_of_isWeightedHomogeneous hq₃_hom hq₃_ne hq₁_deg

/-- The standard total degree of $f = -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3$
is $3$. -/
theorem example4_6_totalDegree_f :
    example4_6_f.totalDegree = 3 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  let r₃ : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3
  let r₂ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 +
      MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2
  have hsplit : example4_6_f = r₃ + r₂ := by
    dsimp [example4_6_f, r₃, r₂]; ring
  have hr₃_hom : r₃.IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
    change r₃.IsHomogeneous 3
    simpa [r₃] using ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).pow 3).C_mul (-1 / 3 : ℚ)
  have hr₃_ne : r₃ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![3, 0, 0] : Fin 3 → ℚ)) h0
    simp [r₃] at heval
  have hr₂_deg : r₂.weightedTotalDegree (fun _ ↦ 1) < 3 := by
    change r₂.weightedTotalDegree 1 < 3
    rw [MvPolynomial.weightedTotalDegree_one]
    have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 := by simp
    have h3 : (MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    have hsub : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 :
        MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)
    have hadd : r₂.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hsub h3)
    omega
  rw [hsplit]
  exact weightedTotalDegree_add_eq_left_of_isWeightedHomogeneous hr₃_hom hr₃_ne hr₂_deg

/-- The elementary symmetric generators
$g = (x_1 + x_2 + x_3,\; x_1 x_2 + x_2 x_3 + x_1 x_3,\; x_1 x_2 x_3)$ in
$\mathbb{Q}[x_1, x_2, x_3]$. -/
noncomputable def example4_7_g : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2,
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2]

/-- The symmetric polynomial $h = x_1 x_2 x_3 \in \mathbb{Q}[x_1, x_2, x_3]$. -/
noncomputable def example4_7_h : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- The representing polynomial $f = u_3 \in \mathbb{Q}[u_1, u_2, u_3]$. -/
noncomputable def example4_7_f : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 2

/-- The total degree weights of the elementary symmetric generators `example4_7_g` equal
$W' = (1, 2, 3)$. -/
theorem example4_7_totalDegreeWeights :
    totalDegreeWeights example4_7_g = example4_6_W' := by
  ext i
  rw [totalDegreeWeights_apply]
  fin_cases i
  · change (example4_7_g 0).totalDegree = 1
    simpa [totalDegreeWeights_apply, example4_6_g, example4_7_g, example4_6_W'] using
      congrFun example4_6_totalDegreeWeights 0
  · change (example4_7_g 1).totalDegree = 2
    rw [← MvPolynomial.weightedTotalDegree_one]
    have hhom : (example4_7_g 1).IsHomogeneous 2 :=
      (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).add
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).mul
          (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)))).add
        ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
          (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)))
    refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℚ)) h0
    simp [example4_7_g] at heval
  · change (example4_7_g 2).totalDegree = 3
    rw [← MvPolynomial.weightedTotalDegree_one]
    have hhom : (example4_7_g 2).IsHomogeneous 3 :=
      ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).mul
        (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3))
    refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℚ)) h0
    simp [example4_7_g] at heval

/-- Substituting the elementary symmetric generators `example4_7_g` into $f = u_3$ gives
$h = x_1 x_2 x_3$. -/
theorem example4_7_aeval :
    MvPolynomial.aeval example4_7_g example4_7_f = example4_7_h := by
  simp [example4_7_f, example4_7_g, example4_7_h]

/-- The total degree of $h = x_1 x_2 x_3$ is $3$. -/
theorem example4_7_totalDegree_h :
    example4_7_h.totalDegree = 3 := by
  simpa [totalDegreeWeights_apply, example4_7_g, example4_7_h, example4_6_W'] using
    congrFun example4_7_totalDegreeWeights 2

/-- The $(1, 2, 3)$-weighted total degree of $f = u_3$ is $3$. -/
theorem example4_7_weightedTotalDegree_f :
    example4_7_f.weightedTotalDegree example4_6_W' = 3 := by
  simp [example4_7_f, example4_6_W', weightedTotalDegree_X]

/-- The standard total degree of $f = u_3$ is $1$. -/
theorem example4_7_totalDegree_f :
    example4_7_f.totalDegree = 1 := by
  simp [example4_7_f]

/-- In the elementary symmetric example $h = x_1 x_2 x_3 = f(g_1, g_2, g_3)$ with $f = u_3$,
the standard degree inequality $\deg(f) = 1 < 3 = \deg(h)$ is strict while
$\deg_{W'}(f) = 3 = \deg(h)$. -/
theorem example4_7_totalDegree_f_lt_totalDegree_h :
    example4_7_f.totalDegree < example4_7_h.totalDegree := by
  rw [example4_7_totalDegree_f, example4_7_totalDegree_h]
  decide

/-! ### 4. Joint Non-Vacuity Instantiation of Theorem 4.8 on $S_2 \le \mathrm{GL}_2(\mathbb{Q})$ -/

section S2Theorem4_8Example

/-- The coordinate-swap reflection matrix $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}
\in \mathrm{GL}_2(\mathbb{Q})$. -/
def s2SwapGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Units.mk !![(0 : ℚ), 1; 1, 0] !![(0 : ℚ), 1; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Definitional expansion of `s2SwapGL`. -/
theorem s2SwapGL_def :
    s2SwapGL =
      Units.mk !![(0 : ℚ), 1; 1, 0] !![(0 : ℚ), 1; 1, 0]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp) := by rfl

/-- Underlying matrix of `s2SwapGL` is $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp]
theorem coe_s2SwapGL :
    ((s2SwapGL : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![(0 : ℚ), 1; 1, 0] := by rfl

/-- `s2SwapGL` is an involution: `s2SwapGL ^ 2 = 1`. -/
@[simp]
theorem s2SwapGL_sq : s2SwapGL ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Inverse of `s2SwapGL` equals `s2SwapGL`. -/
@[simp]
theorem s2SwapGL_inv : s2SwapGL⁻¹ = s2SwapGL := by
  rw [inv_eq_iff_mul_eq_one, ← sq, s2SwapGL_sq]

/-- `s2SwapGL` is distinct from the identity matrix $I_2 \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem s2SwapGL_ne_one : s2SwapGL ≠ 1 := by
  intro h
  have h00 := congrArg
    (fun A : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (A : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  norm_num at h00

/-- Characteristic polynomial of `s2SwapGL` is $(X - 1)(X + 1)$. -/
theorem charpoly_s2SwapGL :
    (s2SwapGL : Matrix (Fin 2) (Fin 2) ℚ).charpoly =
      (Polynomial.X - 1) ^ 1 * (Polynomial.X - Polynomial.C (-1)) := by
  rw [Matrix.charpoly_fin_two, coe_s2SwapGL]
  have htr : (!![(0 : ℚ), 1; 1, 0]).trace = 0 := by
    simp [Matrix.trace]
  have hdet : (!![(0 : ℚ), 1; 1, 0]).det = -1 := by
    rw [Matrix.det_fin_two]
    norm_num
  rw [htr, hdet, map_zero, zero_mul, sub_zero, map_neg, map_one, pow_one]
  ring

/-- The coordinate-swap matrix `s2SwapGL` is a pseudo-reflection in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem isPseudoReflection_s2SwapGL :
    Matrix.GeneralLinearGroup.IsPseudoReflection s2SwapGL := by
  have hfin : IsOfFinOrder s2SwapGL :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, s2SwapGL_sq⟩
  refine (isPseudoReflection_iff_charpoly_of_isOfFinOrder s2SwapGL hfin).mpr ?_
  refine ⟨by decide, -1, by norm_num, ?_⟩
  simpa only [Nat.reduceSub] using charpoly_s2SwapGL

/-- The non-trivial symmetric subgroup $S_2 = \langle S \rangle \le \mathrm{GL}_2(\mathbb{Q})$
generated by `s2SwapGL`. -/
def s2SubgroupRat : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
  Subgroup.zpowers s2SwapGL

/-- Definitional expansion of `s2SubgroupRat`. -/
theorem s2SubgroupRat_def :
    s2SubgroupRat = Subgroup.zpowers s2SwapGL := by rfl

/-- Membership characterization of `s2SubgroupRat`: every element is $1$ or `s2SwapGL`. -/
theorem mem_s2SubgroupRat_iff (A : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
    A ∈ s2SubgroupRat ↔ A = 1 ∨ A = s2SwapGL := by
  rw [s2SubgroupRat_def, Subgroup.mem_zpowers_iff]
  have hsq : s2SwapGL ^ (2 : ℤ) = 1 := s2SwapGL_sq
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right
      rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- Finiteness instance for the order-$2$ subgroup `s2SubgroupRat`. -/
instance instFiniteS2SubgroupRat : Finite s2SubgroupRat := by
  refine Finite.of_surjective
    (fun b : Bool ↦
      if b then ⟨1, s2SubgroupRat.one_mem⟩
      else ⟨s2SwapGL, (mem_s2SubgroupRat_iff s2SwapGL).mpr (Or.inr rfl)⟩) ?_
  rintro ⟨A, hA⟩
  rcases (mem_s2SubgroupRat_iff A).mp hA with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- `s2SubgroupRat` is a pseudo-reflection group in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem isPseudoReflectionGroup_s2SubgroupRat :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup s2SubgroupRat := by
  rw [Matrix.GeneralLinearGroup.isPseudoReflectionGroup_iff_le_closure]
  intro A hA
  rcases (mem_s2SubgroupRat_iff A).mp hA with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨hA, isPseudoReflection_s2SwapGL⟩

/-- Instantiation of `isPseudoReflection_iff_charpoly_of_mem_finite` on `s2SubgroupRat`:
`s2SwapGL` satisfies the characteristic-polynomial criterion with $\zeta = -1 \neq 1$, whereas
the identity matrix $1 \in S_2$ is not a pseudo-reflection. -/
theorem s2_isPseudoReflection_iff_charpoly :
    (Matrix.GeneralLinearGroup.IsPseudoReflection s2SwapGL ↔
      0 < 2 ∧ ∃ ζ : ℚ, ζ ≠ 1 ∧
        (s2SwapGL : Matrix (Fin 2) (Fin 2) ℚ).charpoly =
          (Polynomial.X - 1) ^ (2 - 1) * (Polynomial.X - Polynomial.C ζ)) ∧
      (Matrix.GeneralLinearGroup.IsPseudoReflection
          (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) ↔
        0 < 2 ∧ ∃ ζ : ℚ, ζ ≠ 1 ∧
          ((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).charpoly =
            (Polynomial.X - 1) ^ (2 - 1) * (Polynomial.X - Polynomial.C ζ)) ∧
      Matrix.GeneralLinearGroup.IsPseudoReflection s2SwapGL ∧
      ¬ Matrix.GeneralLinearGroup.IsPseudoReflection
          (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) := by
  refine ⟨?_, ?_, isPseudoReflection_s2SwapGL,
    Matrix.GeneralLinearGroup.not_isPseudoReflection_one⟩
  · exact isPseudoReflection_iff_charpoly_of_mem_finite s2SubgroupRat
      ((mem_s2SubgroupRat_iff s2SwapGL).mpr (Or.inr rfl))
  · exact isPseudoReflection_iff_charpoly_of_mem_finite s2SubgroupRat
      s2SubgroupRat.one_mem

/-- The elementary symmetric basic invariants $g = (x_1 + x_2, x_1 x_2)$ of $S_2$ in
$\mathbb{Q}[x_1, x_2]$. -/
noncomputable def s2_g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]

/-- Definitional expansion of `s2_g`. -/
theorem s2_g_def :
    s2_g = ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1] := by
  rfl

/-- First elementary symmetric invariant $g_1 = x_1 + x_2$. -/
@[simp]
theorem s2_g_zero : s2_g 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := by rfl

/-- Second elementary symmetric invariant $g_2 = x_1 x_2$. -/
@[simp]
theorem s2_g_one : s2_g 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl

/-- Generic evaluation point $\alpha = (1, 0) \in \mathbb{Q}^2$ for `s2_g`. -/
def s2_α : Fin 2 → ℚ := ![1, 0]

/-- Definitional expansion of `s2_α`. -/
theorem s2_α_def : s2_α = ![(1 : ℚ), 0] := by rfl

/-- At $\alpha = (1, 0)$, the Jacobian matrix of `s2_g` is
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem s2_jacobiMatrixAt :
    TauCeti.jacobiMatrixAt s2_g s2_α = !![(1 : ℚ), 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.jacobiMatrixAt_apply, s2_g, s2_α, MvPolynomial.pderiv_X]

/-- At $\alpha = (1, 0)$, the Jacobian determinant of `s2_g` equals $1$. -/
theorem s2_det_jacobiMatrixAt :
    (TauCeti.jacobiMatrixAt s2_g s2_α).det = 1 := by
  rw [s2_jacobiMatrixAt, Matrix.det_fin_two]
  norm_num

/-- The point $\alpha = (1, 0)$ lies in `fullRankLocus s2_g`. -/
theorem s2_mem_fullRankLocus :
    s2_α ∈ fullRankLocus s2_g := by
  rw [mem_fullRankLocus_iff, s2_det_jacobiMatrixAt]
  exact one_ne_zero

/-- The elementary symmetric invariants `s2_g` $= (x_1 + x_2, x_1 x_2)$ are algebraically
independent over $\mathbb{Q}$. -/
theorem s2_g_algebraicIndependent : AlgebraicIndependent ℚ s2_g :=
  algebraicIndependent_of_isUnit_det_jacobiMatrixAt
    (by rw [s2_det_jacobiMatrixAt]; exact isUnit_one)

/-- Each generator `s2_g i` is homogeneous of degree `totalDegree (s2_g i)`. -/
theorem s2_g_isHomogeneous : ∀ i : Fin 2, (s2_g i).IsHomogeneous (s2_g i).totalDegree := by
  intro i
  fin_cases i
  · have hhom : (s2_g 0).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
    have hdeg : (s2_g 0).totalDegree = 1 := by
      rw [← MvPolynomial.weightedTotalDegree_one]
      refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
      intro h0
      have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
      simp [s2_g] at heval
    change (s2_g 0).IsHomogeneous (s2_g 0).totalDegree
    rw [hdeg]
    exact hhom
  · have hhom : (s2_g 1).IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
    have hdeg : (s2_g 1).totalDegree = 2 := by
      rw [← MvPolynomial.weightedTotalDegree_one]
      refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
      intro h0
      have heval := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℚ)) h0
      simp [s2_g] at heval
    change (s2_g 1).IsHomogeneous (s2_g 1).totalDegree
    rw [hdeg]
    exact hhom

/-- Total degree weight vector of `s2_g` equals `(1, 2)`. -/
theorem s2_totalDegreeWeights : totalDegreeWeights s2_g = ![1, 2] := by
  ext i
  rw [totalDegreeWeights_apply]
  fin_cases i
  · change (s2_g 0).totalDegree = 1
    rw [← MvPolynomial.weightedTotalDegree_one]
    refine weightedTotalDegree_of_isWeightedHomogeneous
      ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))) ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    simp [s2_g] at heval
  · change (s2_g 1).totalDegree = 2
    rw [← MvPolynomial.weightedTotalDegree_one]
    refine weightedTotalDegree_of_isWeightedHomogeneous
      ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))) ?_
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℚ)) h0
    simp [s2_g] at heval

private theorem s2SwapGL_smul_mvPolynomial (q : MvPolynomial (Fin 2) ℚ) :
    s2SwapGL • q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q := by
  rw [MvPolynomial.generalLinearGroup_smul_def]
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext (R := ℚ) fun j ↦ ?_) q
  fin_cases j <;> simp [MvPolynomial.generalLinearAlgHom_X]

private theorem generalLinearRowAlgHom_s2SwapGL (q : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.generalLinearRowAlgHom s2SwapGL q =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext (R := ℚ) fun i ↦ ?_) q
  fin_cases i <;> simp [MvPolynomial.generalLinearRowAlgHom_X]

private theorem generalLinearRowAlgHom_one (q : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.generalLinearRowAlgHom (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) q = q := by
  change MvPolynomial.generalLinearRowAlgHom (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) q =
    (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) q
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext (R := ℚ) fun i ↦ ?_) q
  fin_cases i <;> simp [MvPolynomial.generalLinearRowAlgHom_X]

private theorem rename_swap_s2_g (i : Fin 2) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (s2_g i) = s2_g i := by
  fin_cases i
  · simp [s2_g, add_comm]
  · simp [s2_g, mul_comm]

private theorem rename_swap_eq_self_of_mem_generatedSubalgebra
    {a : MvPolynomial (Fin 2) ℚ} (ha : a ∈ generatedSubalgebra s2_g) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) a = a := by
  rw [generatedSubalgebra_def] at ha
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    exact rename_swap_s2_g i
  · intro r
    simp [MvPolynomial.algebraMap_eq]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

private theorem exists_linear_X0_decomp (q : MvPolynomial (Fin 2) ℚ) :
    ∃ a b : MvPolynomial (Fin 2) ℚ,
      a ∈ generatedSubalgebra s2_g ∧ b ∈ generatedSubalgebra s2_g ∧
        q = a + b * MvPolynomial.X 0 := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨MvPolynomial.C r, 0, ?_, (generatedSubalgebra s2_g).zero_mem, by ring⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact (generatedSubalgebra s2_g).algebraMap_mem r
  | add p₁ p₂ hp₁ hp₂ =>
    rcases hp₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    rcases hp₂ with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, (generatedSubalgebra s2_g).add_mem ha₁ ha₂,
      (generatedSubalgebra s2_g).add_mem hb₁ hb₂, by ring⟩
  | mul_X p i hp =>
    rcases hp with ⟨a, b, ha, hb, rfl⟩
    have hg₀ : s2_g 0 ∈ generatedSubalgebra s2_g := by
      rw [generatedSubalgebra_def]
      exact Algebra.subset_adjoin ⟨0, rfl⟩
    have hg₁ : s2_g 1 ∈ generatedSubalgebra s2_g := by
      rw [generatedSubalgebra_def]
      exact Algebra.subset_adjoin ⟨1, rfl⟩
    fin_cases i
    · refine ⟨-(b * s2_g 1), a + b * s2_g 0,
        (generatedSubalgebra s2_g).neg_mem ((generatedSubalgebra s2_g).mul_mem hb hg₁),
        (generatedSubalgebra s2_g).add_mem ha ((generatedSubalgebra s2_g).mul_mem hb hg₀), ?_⟩
      change (a + b * MvPolynomial.X 0) * MvPolynomial.X 0 =
        -(b * (MvPolynomial.X 0 * MvPolynomial.X 1)) +
          (a + b * (MvPolynomial.X 0 + MvPolynomial.X 1)) * MvPolynomial.X 0
      ring
    · refine ⟨a * s2_g 0 + b * s2_g 1, -a,
        (generatedSubalgebra s2_g).add_mem
          ((generatedSubalgebra s2_g).mul_mem ha hg₀)
          ((generatedSubalgebra s2_g).mul_mem hb hg₁),
        (generatedSubalgebra s2_g).neg_mem ha, ?_⟩
      change (a + b * MvPolynomial.X 0) * MvPolynomial.X 1 =
        (a * (MvPolynomial.X 0 + MvPolynomial.X 1) + b * (MvPolynomial.X 0 * MvPolynomial.X 1)) +
          -a * MvPolynomial.X 0
      ring

private theorem rename_swap_eq_self_iff_mem_generatedSubalgebra (q : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q = q ↔ q ∈ generatedSubalgebra s2_g := by
  refine ⟨fun hq ↦ ?_, rename_swap_eq_self_of_mem_generatedSubalgebra⟩
  rcases exists_linear_X0_decomp q with ⟨a, b, ha, hb, hdecomp⟩
  have hren_a : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) a = a :=
    rename_swap_eq_self_of_mem_generatedSubalgebra ha
  have hren_b : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) b = b :=
    rename_swap_eq_self_of_mem_generatedSubalgebra hb
  have hswap : a + b * MvPolynomial.X 1 = a + b * MvPolynomial.X 0 := by
    calc
      a + b * MvPolynomial.X 1
        = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (a + b * MvPolynomial.X 0) := by
          simp [hren_a, hren_b]
      _ = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q := by rw [← hdecomp]
      _ = q := hq
      _ = a + b * MvPolynomial.X 0 := hdecomp
  have hmul : b * (MvPolynomial.X 0 - MvPolynomial.X 1) = 0 := by
    linear_combination -hswap
  have hne : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    simp at heval
  have hb0 : b = 0 := (mul_eq_zero.mp hmul).resolve_right hne
  rw [hdecomp, hb0, zero_mul, add_zero]
  exact ha

/-- The column-action invariant subalgebra of `s2SubgroupRat` in $\mathbb{Q}[x_1, x_2]$ equals
$\mathbb{Q}[x_1 + x_2, x_1 x_2]$. -/
theorem fixedPoints_subalgebra_s2SubgroupRat :
    FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) s2SubgroupRat =
      generatedSubalgebra s2_g := by
  ext q
  rw [FixedPoints.mem_subalgebra]
  refine ⟨fun h ↦ ?_, fun h ⟨A, hA⟩ ↦ ?_⟩
  · have hmem : s2SwapGL ∈ s2SubgroupRat :=
      (mem_s2SubgroupRat_iff s2SwapGL).mpr (Or.inr rfl)
    have hsmul : s2SwapGL • q = q := h ⟨s2SwapGL, hmem⟩
    rw [s2SwapGL_smul_mvPolynomial] at hsmul
    exact (rename_swap_eq_self_iff_mem_generatedSubalgebra q).mp hsmul
  · change A • q = q
    rcases (mem_s2SubgroupRat_iff A).mp hA with rfl | rfl
    · exact one_smul _ q
    · rw [s2SwapGL_smul_mvPolynomial]
      exact (rename_swap_eq_self_iff_mem_generatedSubalgebra q).mpr h

/-- Row-substitution invariant characterization for `s2SubgroupRat`: a polynomial $q \in
\mathbb{Q}[x_1, x_2]$ satisfies $q(A \cdot \mathbf{x}) = q(\mathbf{x})$ for all $A \in S_2$ if
and only if $q \in \mathbb{Q}[x_1 + x_2, x_1 x_2]$. -/
theorem rowInvariant_s2SubgroupRat (q : MvPolynomial (Fin 2) ℚ) :
    (∀ A ∈ s2SubgroupRat, MvPolynomial.generalLinearRowAlgHom A q = q) ↔
      q ∈ generatedSubalgebra s2_g := by
  refine ⟨fun h ↦ ?_, fun h A hA ↦ ?_⟩
  · have hmem : s2SwapGL ∈ s2SubgroupRat :=
      (mem_s2SubgroupRat_iff s2SwapGL).mpr (Or.inr rfl)
    have hrow := h s2SwapGL hmem
    rw [generalLinearRowAlgHom_s2SwapGL] at hrow
    exact (rename_swap_eq_self_iff_mem_generatedSubalgebra q).mp hrow
  · rcases (mem_s2SubgroupRat_iff A).mp hA with rfl | rfl
    · exact generalLinearRowAlgHom_one q
    · rw [generalLinearRowAlgHom_s2SwapGL]
      exact (rename_swap_eq_self_iff_mem_generatedSubalgebra q).mpr h

private theorem s2_polyNodes_var {K : Type*} [CommRing K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (i : ℕ) (hi : i < n) (hi' : i < n + L) :
    γ.polyNodes ⟨i, hi'⟩ = MvPolynomial.X ⟨i, hi⟩ := by
  rw [← Computability.StraightLineProgram.varIdx_def L ⟨i, hi⟩]
  exact γ.polyNodes_varIdx ⟨i, hi⟩

private theorem s2_polyNodes_snoc_lt {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k < n + L) (hk' : k < n + (L + 1)) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = prog.polyNodes ⟨k, hk⟩ :=
  prog.polyNodes_snoc_castLE instr ⟨k, hk⟩

private theorem s2_polyNodes_snoc_eq {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k = n + L) (hk' : k < n + (L + 1)) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = instr.eval prog.polyNodes := by
  subst hk
  rw [← Computability.StraightLineProgram.lastIdx_def n L,
    Computability.StraightLineProgram.polyNodes_snoc_last]

/-- Concrete $2$-gate division-free straight-line program over $\mathbb{Q}$ in $2$ variables
computing `s2_g` $= (x_1 + x_2, x_1 x_2)$. -/
def s2_γ₁ : StraightLineProgram ℚ 2 2 :=
  ((Computability.StraightLineProgram.nil.snoc
    (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨0, by omega⟩ ⟨1, by omega⟩))

/-- Definitional expansion of `s2_γ₁`. -/
theorem s2_γ₁_def :
    s2_γ₁ =
      ((Computability.StraightLineProgram.nil.snoc
        (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨0, by omega⟩ ⟨1, by omega⟩)) := by rfl

/-- The $2$-gate straight-line program `s2_γ₁` computes `s2_g` (at nodes $2$ and $3$). -/
theorem s2_γ₁_computesFamily : s2_γ₁.ComputesFamily s2_g := by
  rw [Computability.StraightLineProgram.computesFamily_iff]
  intro i
  rw [Computability.StraightLineProgram.computesPoly_iff]
  fin_cases i
  · refine ⟨⟨2, by omega⟩, ?_⟩
    rw [s2_γ₁_def]
    simp (disch := omega) only [s2_polyNodes_var, s2_polyNodes_snoc_lt, s2_polyNodes_snoc_eq,
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add]
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, s2_g_zero]
  · refine ⟨⟨3, by omega⟩, ?_⟩
    rw [s2_γ₁_def]
    simp (disch := omega) only [s2_polyNodes_var, s2_polyNodes_snoc_eq,
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_mul]
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, s2_g_one]

/-- The $S_2$-invariant polynomial $h = x_1^2 + x_2^2 \in \mathbb{Q}[x_1, x_2]$. -/
noncomputable def s2_h : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- Definitional expansion of `s2_h`. -/
theorem s2_h_def : s2_h = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by rfl

/-- The unique representing polynomial $f = u_1^2 - 2 u_2 \in \mathbb{Q}[u_1, u_2]$ satisfying
$f(x_1 + x_2, x_1 x_2) = x_1^2 + x_2^2 = h$. -/
noncomputable def s2_f : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 1

/-- Definitional expansion of `s2_f`. -/
theorem s2_f_def : s2_f = MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 1 := by rfl

/-- Substituting `s2_g` $= (x_1 + x_2, x_1 x_2)$ into `s2_f` $= u_1^2 - 2 u_2$ gives `s2_h`. -/
theorem s2_aeval_f_eq_h : MvPolynomial.aeval s2_g s2_f = s2_h := by
  rw [s2_f_def, s2_h_def]
  simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, s2_g_zero, s2_g_one]
  rw [map_ofNat]
  ring

/-- The total degree of `s2_h` $= x_1^2 + x_2^2$ is $2$. -/
theorem s2_totalDegree_h : s2_h.totalDegree = 2 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  have hhom : s2_h.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2).add
      ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2)
  refine weightedTotalDegree_of_isWeightedHomogeneous hhom ?_
  intro h0
  have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
  simp [s2_h] at heval

/-- The total degree of `s2_f` $= u_1^2 - 2 u_2$ is $2$. -/
theorem s2_totalDegree_f : s2_f.totalDegree = 2 := by
  rw [← MvPolynomial.weightedTotalDegree_one]
  let p₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2
  let p₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.C 2 * MvPolynomial.X 1
  have hsplit : s2_f = p₂ - p₁ := rfl
  have hp₂_hom : p₂.IsWeightedHomogeneous (fun _ ↦ 1) 2 := by
    change p₂.IsHomogeneous 2
    simpa [p₂] using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    simp [p₂] at heval
  have hp₁_hom : p₁.IsWeightedHomogeneous (fun _ ↦ 1) 1 := by
    change p₁.IsHomogeneous 1
    simpa [p₁] using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).C_mul (2 : ℚ)
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) h0
    simp [p₁] at heval
  have hp₁_deg : p₁.weightedTotalDegree (fun _ ↦ 1) < 2 := by
    rw [weightedTotalDegree_of_isWeightedHomogeneous hp₁_hom hp₁_ne]
    decide
  rw [hsplit]
  exact weightedTotalDegree_sub_eq_left_of_isWeightedHomogeneous hp₂_hom hp₂_ne hp₁_deg

/-- Concrete $3$-gate division-free straight-line program over $\mathbb{Q}$ in $2$ variables
computing `s2_h` $= x_1^2 + x_2^2$. -/
def s2_γ₂ : StraightLineProgram ℚ 2 3 :=
  (((Computability.StraightLineProgram.nil.snoc
    (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .add ⟨2, by omega⟩ ⟨3, by omega⟩))

/-- Definitional expansion of `s2_γ₂`. -/
theorem s2_γ₂_def :
    s2_γ₂ =
      (((Computability.StraightLineProgram.nil.snoc
        (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .add ⟨2, by omega⟩ ⟨3, by omega⟩)) := by rfl

/-- The $3$-gate straight-line program `s2_γ₂` computes `s2_h` at node $4$. -/
theorem s2_γ₂_computesPoly : s2_γ₂.ComputesPoly s2_h := by
  rw [Computability.StraightLineProgram.computesPoly_iff]
  refine ⟨⟨4, by omega⟩, ?_⟩
  rw [s2_γ₂_def]
  simp (disch := omega) only [s2_polyNodes_var, s2_polyNodes_snoc_lt, s2_polyNodes_snoc_eq,
    Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add,
    Computability.ArithOp.eval_mul]
  rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
    show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, s2_h_def]
  ring

/-- `s2_h` $= x_1^2 + x_2^2$ lies in the fixed-point subalgebra of `s2SubgroupRat`. -/
theorem s2_h_mem_fixedPoints :
    s2_h ∈ FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) s2SubgroupRat := by
  rw [fixedPoints_subalgebra_s2SubgroupRat, mem_generatedSubalgebra_iff]
  exact ⟨s2_f, s2_aeval_f_eq_h⟩

/-- `s2_h` $= x_1^2 + x_2^2$ is row-substitution invariant under `s2SubgroupRat`. -/
theorem s2_h_rowInvariant :
    ∀ A ∈ s2SubgroupRat, MvPolynomial.generalLinearRowAlgHom A s2_h = s2_h := by
  rw [rowInvariant_s2SubgroupRat, mem_generatedSubalgebra_iff]
  exact ⟨s2_f, s2_aeval_f_eq_h⟩

/-- For every $\alpha \in \mathrm{fullRankLocus}\, \mathrm{s2\_g}$, Algorithm 2 recovers the exact
representing polynomial `s2_f` $= u_1^2 - 2 u_2$. -/
theorem s2_representationAlg_eq_f {α : Fin 2 → ℚ} (hα : α ∈ fullRankLocus s2_g) :
    representationAlg s2_g s2_h α s2_h.totalDegree = s2_f := by
  have hh_gen : s2_h ∈ generatedSubalgebra s2_g :=
    mem_generatedSubalgebra_iff.mpr ⟨s2_f, s2_aeval_f_eq_h⟩
  have hrep : representationPoly s2_g_algebraicIndependent ⟨s2_h, hh_gen⟩ = s2_f :=
    ((eq_representationPoly_iff s2_g_algebraicIndependent ⟨s2_h, hh_gen⟩
      s2_f).mpr s2_aeval_f_eq_h).symm
  have hdeg : (representationPoly s2_g_algebraicIndependent ⟨s2_h, hh_gen⟩).totalDegree ≤
      s2_h.totalDegree := by
    rw [hrep, s2_totalDegree_f, s2_totalDegree_h]
  rw [representationAlg_eq_representationPoly s2_g_algebraicIndependent hα ⟨s2_h, hh_gen⟩ hdeg,
    hrep]

/-- **Joint non-vacuity witness for `theorem_4_8_pseudoReflectionGroup` on $S_2 \le
\mathrm{GL}_2(\mathbb{Q})$**: unconditionally instantiates `theorem_4_8_pseudoReflectionGroup` on
`s2SubgroupRat`, `s2_g`, `s2_h`, `s2_γ₁` ($L_1 = 2$), `s2_γ₂` ($L_2 = 3$), and
`kroneckerSeriesMulCostModel`. -/
theorem s2_theorem_4_8_pseudoReflectionGroup :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup s2SubgroupRat ∧
      (fullRankLocus s2_g).Nonempty ∧
      (∀ S : Finset ℚ, 2 * (MvPolynomial.jacobianMatrix s2_g).det.totalDegree < S.card →
        S.card ^ 2 <
          2 * (Finset.univ.filter
            (fun α : Fin 2 → S ↦ (fun i ↦ (α i : ℚ)) ∈ fullRankLocus s2_g)).card) ∧
      (∀ (α : Fin 2 → ℚ) (hα : α ∈ fullRankLocus s2_g),
        (∀ i : Fin 2, ∃ idx₁ : Fin (2 + 2), s2_γ₁.evalNodes α idx₁ = MvPolynomial.eval α (s2_g i)) ∧
        (∃ idx₂ : Fin (2 + 3),
          MvPowerSeries.truncTotal (s2_h.totalDegree + 1)
            (s2_γ₂.evalNodes
              (newtonLiftSeq (shiftedPolySystem s2_g α) α (Nat.clog 2 (s2_h.totalDegree + 1)))
              idx₂) =
            representationShiftedPoly s2_g s2_h α s2_h.totalDegree) ∧
        (let f := representationAlg s2_g s2_h α s2_h.totalDegree
        MvPolynomial.aeval s2_g f = s2_h ∧
          f.weightedTotalDegree (totalDegreeWeights s2_g) = s2_h.totalDegree ∧
          f.totalDegree ≤ s2_h.totalDegree ∧
          (∀ f' : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval s2_g f' = s2_h → f' = f)) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (2 * 2 + 2 ^ 4))
          (γ_step : StraightLineProgram ℚ (2 + 2) L_step) (detIdx : Fin (2 + 2 + L_step))
          (adjMulIdx : Fin 2 → Fin (2 + 2 + L_step)),
          (∀ w : Fin 2 → MvPowerSeries (Fin 2) ℚ,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem s2_g α) w).det ∧
            (∀ i : Fin 2, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              (Matrix.mulVec (jacobianXSeries (shiftedPolySystem s2_g α) w).adjugate
                (evalSeriesVec (shiftedPolySystem s2_g α) w)) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem s2_g α) w).det) (i : Fin 2),
              newtonHenselStep (shiftedPolySystem s2_g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem s2_g α)
            (newtonLiftSeq (shiftedPolySystem s2_g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin 2),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem s2_g α)
                (newtonLiftSeq (shiftedPolySystem s2_g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self s2_g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem s2_g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem s2_g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ) *
                  γ_step.evalNodes
                    (seriesInputVec (newtonLiftSeq (shiftedPolySystem s2_g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost 2 L_step 2 3 kroneckerSeriesMulCostModel.M
              s2_h.totalDegree ≤
            22 * representationTotalCost 2 2 3 kroneckerSeriesMulCostModel.M s2_h.totalDegree)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          representationTotalCost p.1.val p.2.1 p.2.2.1 kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1
            kroneckerSeriesMulCostModel.M p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.1.2.2.2.2) p.1.1.val) :=
  theorem_4_8_pseudoReflectionGroup (by decide : 0 < 2) s2SubgroupRat
    s2_g_algebraicIndependent s2_g_isHomogeneous fixedPoints_subalgebra_s2SubgroupRat
    s2_h_mem_fixedPoints s2_γ₁_computesFamily s2_γ₂_computesPoly kroneckerSeriesMulCostModel
    kroneckerSeriesMulCostModel_ge_deg

/-- **Joint non-vacuity witness for `theorem_4_8_pseudoReflectionGroup_row` on $S_2 \le
\mathrm{GL}_2(\mathbb{Q})$**: unconditionally instantiates `theorem_4_8_pseudoReflectionGroup_row`
on `s2SubgroupRat`, `s2_g`, `s2_h`, `s2_γ₁` ($L_1 = 2$), `s2_γ₂` ($L_2 = 3$), and
`kroneckerSeriesMulCostModel`. -/
theorem s2_theorem_4_8_pseudoReflectionGroup_row :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup s2SubgroupRat ∧
      (fullRankLocus s2_g).Nonempty ∧
      (∀ S : Finset ℚ, 2 * (MvPolynomial.jacobianMatrix s2_g).det.totalDegree < S.card →
        S.card ^ 2 <
          2 * (Finset.univ.filter
            (fun α : Fin 2 → S ↦ (fun i ↦ (α i : ℚ)) ∈ fullRankLocus s2_g)).card) ∧
      (∀ (α : Fin 2 → ℚ) (hα : α ∈ fullRankLocus s2_g),
        (∀ i : Fin 2, ∃ idx₁ : Fin (2 + 2), s2_γ₁.evalNodes α idx₁ = MvPolynomial.eval α (s2_g i)) ∧
        (∃ idx₂ : Fin (2 + 3),
          MvPowerSeries.truncTotal (s2_h.totalDegree + 1)
            (s2_γ₂.evalNodes
              (newtonLiftSeq (shiftedPolySystem s2_g α) α (Nat.clog 2 (s2_h.totalDegree + 1)))
              idx₂) =
            representationShiftedPoly s2_g s2_h α s2_h.totalDegree) ∧
        (let f := representationAlg s2_g s2_h α s2_h.totalDegree
        MvPolynomial.aeval s2_g f = s2_h ∧
          f.weightedTotalDegree (totalDegreeWeights s2_g) = s2_h.totalDegree ∧
          f.totalDegree ≤ s2_h.totalDegree ∧
          (∀ f' : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval s2_g f' = s2_h → f' = f)) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (2 * 2 + 2 ^ 4))
          (γ_step : StraightLineProgram ℚ (2 + 2) L_step) (detIdx : Fin (2 + 2 + L_step))
          (adjMulIdx : Fin 2 → Fin (2 + 2 + L_step)),
          (∀ w : Fin 2 → MvPowerSeries (Fin 2) ℚ,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem s2_g α) w).det ∧
            (∀ i : Fin 2, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              (Matrix.mulVec (jacobianXSeries (shiftedPolySystem s2_g α) w).adjugate
                (evalSeriesVec (shiftedPolySystem s2_g α) w)) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem s2_g α) w).det) (i : Fin 2),
              newtonHenselStep (shiftedPolySystem s2_g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem s2_g α)
            (newtonLiftSeq (shiftedPolySystem s2_g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin 2),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem s2_g α)
                (newtonLiftSeq (shiftedPolySystem s2_g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self s2_g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem s2_g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem s2_g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ) *
                  γ_step.evalNodes
                    (seriesInputVec (newtonLiftSeq (shiftedPolySystem s2_g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost 2 L_step 2 3 kroneckerSeriesMulCostModel.M
              s2_h.totalDegree ≤
            22 * representationTotalCost 2 2 3 kroneckerSeriesMulCostModel.M s2_h.totalDegree)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          representationTotalCost p.1.val p.2.1 p.2.2.1 kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1
            kroneckerSeriesMulCostModel.M p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.1.2.2.2.2) p.1.1.val) :=
  theorem_4_8_pseudoReflectionGroup_row (by decide : 0 < 2) s2SubgroupRat
    s2_g_algebraicIndependent s2_g_isHomogeneous rowInvariant_s2SubgroupRat s2_h_rowInvariant
    s2_γ₁_computesFamily s2_γ₂_computesPoly kroneckerSeriesMulCostModel
    kroneckerSeriesMulCostModel_ge_deg

/-- **Joint non-vacuity witness for `theorem_4_8_of_isPseudoReflectionGroup` on $S_2 \le
\mathrm{GL}_2(\mathbb{Q})$**: unconditionally instantiates the existential Theorem 4.8 from
`isPseudoReflectionGroup_s2SubgroupRat` and `kroneckerSeriesMulCostModel`. -/
theorem s2_theorem_4_8_of_isPseudoReflectionGroup :
    ∃ g : Fin 2 → MvPolynomial (Fin 2) ℚ,
      AlgebraicIndependent ℚ g ∧
      (∀ i : Fin 2, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) s2SubgroupRat =
        generatedSubalgebra g ∧
      (fullRankLocus g).Nonempty ∧
      (∀ h ∈ FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) s2SubgroupRat,
        ∀ α ∈ fullRankLocus g,
          let f := representationAlg g h α h.totalDegree
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            (∀ f' : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval g f' = h → f' = f)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          representationTotalCost p.1.val p.2.1 p.2.2.1 kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.1.val) :=
  theorem_4_8_of_isPseudoReflectionGroup s2SubgroupRat isPseudoReflectionGroup_s2SubgroupRat
    kroneckerSeriesMulCostModel kroneckerSeriesMulCostModel_ge_deg

/-- **Joint non-vacuity witness for `theorem_4_8_of_isPseudoReflectionGroup_row` on $S_2 \le
\mathrm{GL}_2(\mathbb{Q})$**: unconditionally instantiates the row-substitution existential
Theorem 4.8 from `isPseudoReflectionGroup_s2SubgroupRat` and `kroneckerSeriesMulCostModel`. -/
theorem s2_theorem_4_8_of_isPseudoReflectionGroup_row :
    ∃ g : Fin 2 → MvPolynomial (Fin 2) ℚ,
      AlgebraicIndependent ℚ g ∧
      (∀ i : Fin 2, (g i).IsHomogeneous (g i).totalDegree) ∧
      (∀ h : MvPolynomial (Fin 2) ℚ,
        (∀ A ∈ s2SubgroupRat, MvPolynomial.generalLinearRowAlgHom A h = h) ↔
          h ∈ generatedSubalgebra g) ∧
      (fullRankLocus g).Nonempty ∧
      (∀ h : MvPolynomial (Fin 2) ℚ,
        (∀ A ∈ s2SubgroupRat, MvPolynomial.generalLinearRowAlgHom A h = h) →
        ∀ α ∈ fullRankLocus g,
          let f := representationAlg g h α h.totalDegree
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            (∀ f' : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval g f' = h → f' = f)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          representationTotalCost p.1.val p.2.1 p.2.2.1 kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.1.val) :=
  theorem_4_8_of_isPseudoReflectionGroup_row s2SubgroupRat isPseudoReflectionGroup_s2SubgroupRat
    kroneckerSeriesMulCostModel kroneckerSeriesMulCostModel_ge_deg

end S2Theorem4_8Example

end Papers.arxiv_2504_21708
