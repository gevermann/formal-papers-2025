module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk
   Park, Won-Yong Shin, "Leveraging Member-Group Relations via Multi-View Graph Filtering for
   Effective Group Recommendation", arXiv:2502.09050 (v1), https://arxiv.org/abs/2502.09050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.TikhonovFilter
public import Papers.arxiv_2502_09050.GraphConstruction

import Mathlib.Tactic.FinCases

/-!
# Multi-View Polynomial Graph Filter Design and Smoothness Regularization (`Group-GF`)

Formalization of Section 3.3 and Theorem 1 (Eq. (12)) of
*Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group
Recommendation* (`arXiv:2502.09050v1`):

1. **Polynomial graph filters and multi-view aggregation** (Section 3.3, Eqs. (10) and (11)):
   - Polynomial graph filters $f_1(\bar{P}_u) = \sum_{k=1}^{K_u} a_k \bar{P}_u^k$,
     $f_2(\bar{P}_g) = \sum_{k=1}^{K_g} b_k \bar{P}_g^k$, and
     $f_3(\bar{P}_{\mathrm{uni}}) = \sum_{k=1}^{K_{\mathrm{uni}}} c_k \bar{P}_{\mathrm{uni}}^k$,
     alongside the quadratic low-pass example $f_2(\bar{P}_g) = 2\bar{P}_g - \bar{P}_g^2$
     matching spectral response $h(\lambda) = 1 - \lambda^2$ on $L_g = I - \bar{P}_g$.
   - Multi-view aggregated group score vector
     $\mathbf{s}_g = \mathbf{r}_g\bigl((1-\alpha-\beta)f_1(\bar{P}_u) + \alpha f_2(\bar{P}_g)
     + \beta f_3(\bar{P}_{\mathrm{uni}})\bigr)$,
     together with its $(1+\lambda)^{-1}\mathbf{r}_g$-shifted Neumann realization.
2. **Smoothness regularization bridge (Theorem 1, Eq. (12))**:
   - Proves that for entrywise nonnegative $R_u, R_g, M \ge 0$, simplex weights
     $0 < \alpha, \beta$ with $\alpha + \beta < 1$, $\lambda > 0$, and either natural
     Hadamard exponent $k \ge 1$ or real Hadamard exponent $s \ge 1$, the Tikhonov objective
     $\|\mathbf{s} - \mathbf{r}_g\|_2^2 + \lambda \mathbf{s}^\top
     ((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}})\mathbf{s}$
     has a unique global minimizer
     $\mathbf{s}_g^* = \bigl(I + \lambda((1-\alpha-\beta)L_u + \alpha L_g
     + \beta L_{\mathrm{uni}})\bigr)^{-1}\mathbf{r}_g$.
   - Proves quantitative $\ell^2$ approximation bounds for arbitrary polynomial coefficients
     $a_k, b_k, c_k$ (for both natural $k \ge 1$ and real $s \ge \max(1, |\mathcal{I}| - 2)$)
     measuring the distance to $\mathbf{s}_g^*$ in terms of the Neumann truncation error,
     the $2\lambda^2$ multi-view decoupling error, and the coefficient deviations from
     `neumannPolyCoeff lam`, specializing to `groupGF_neumann_approx_minimizer` and
     `groupGF_neumann_approx_minimizer_of_real`.
   - Formalizes the $\lambda = 0$ and $\lambda \to 0^+$ limit properties (showing both that
     $\mathbf{s}_g^*(\lambda) \to \mathbf{r}_g$ and why the zero-order baseline
     $(1+\lambda)^{-1}\mathbf{r}_g$ is necessary for the Neumann realization as $\lambda \to 0^+$),
     together with simplex sharpness and `Fin 2` non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2502_09050.polyGraphFilter`,
  `Papers.arxiv_2502_09050.polyGraphFilter_quad_eq_spectralFilter`,
  `Papers.arxiv_2502_09050.multiViewPolyFilter`, `Papers.arxiv_2502_09050.groupGFScore`,
  `Papers.arxiv_2502_09050.neumannPolyCoeff`, `Papers.arxiv_2502_09050.neumannGroupGFScore`,
  `Papers.arxiv_2502_09050.neumannGroupGFScore_eq_baseline_add_groupGFScore`,
  `Papers.arxiv_2502_09050.groupGFApproxBound`.
- `Papers.arxiv_2502_09050.viewGraphLaplacian`, `Papers.arxiv_2502_09050.aggViewLaplacian`,
  `Papers.arxiv_2502_09050.groupSmoothnessObj`,
  `Papers.arxiv_2502_09050.groupSmoothnessMinimizer`.
- `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique`,
  `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique_of_real`,
  `Papers.arxiv_2502_09050.groupGF_approx_minimizer`,
  `Papers.arxiv_2502_09050.groupGF_approx_minimizer_of_real`,
  `Papers.arxiv_2502_09050.groupGFScore_sub_minimizer_le`,
  `Papers.arxiv_2502_09050.groupGFScore_sub_minimizer_le_of_real`,
  `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer`,
  `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer_of_real`,
  `Papers.arxiv_2502_09050.groupSmoothnessMinimizer_zero_lam`,
  `Papers.arxiv_2502_09050.tendsto_groupSmoothnessMinimizer_zero`,
  `Papers.arxiv_2502_09050.tendsto_groupSmoothnessMinimizer_zero_of_real`,
  `Papers.arxiv_2502_09050.tendsto_groupGFScore_neumann_zero`,
  `Papers.arxiv_2502_09050.tendsto_neumannGroupGFScore_zero`,
  `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one`,
  `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one_raw`,
  `Papers.arxiv_2502_09050.groupGF_endToEnd_fin2_witness`,
  `Papers.arxiv_2502_09050.groupGF_real_endToEnd_fin2_witness`.

## Source correspondence

- `arXiv:2502.09050v1`:
  - Section 3.3 (Eqs. (10), (11), Theorem 1 / Eq. (12), and post-theorem discussion).
-/

public section

namespace Papers.arxiv_2502_09050

open Matrix

/-! ### 1. Polynomial Graph Filters and Multi-View Aggregation (Section 3.3) -/

section PolynomialFilters

variable {I G : Type*} [Fintype I] [DecidableEq I]

/-- Polynomial graph filter $f(\bar{P}) = \sum_{k=1}^{K} a_k \bar{P}^k$ of maximum order `K`
with coefficient sequence `coeff : ℕ → ℝ`. -/
@[expose] def polyGraphFilter (P : Matrix I I ℝ) (K : ℕ) (coeff : ℕ → ℝ) : Matrix I I ℝ :=
  ∑ k ∈ Finset.Icc 1 K, coeff k • P ^ k

/-- Definitional expansion of `polyGraphFilter`. -/
theorem polyGraphFilter_def (P : Matrix I I ℝ) (K : ℕ) (coeff : ℕ → ℝ) :
    polyGraphFilter P K coeff = ∑ k ∈ Finset.Icc 1 K, coeff k • P ^ k :=
  rfl

/-- At `K = 0`, `polyGraphFilter` vanishes. -/
@[simp]
theorem polyGraphFilter_zero (P : Matrix I I ℝ) (coeff : ℕ → ℝ) :
    polyGraphFilter P 0 coeff = 0 := by
  simp [polyGraphFilter_def]

/-- Quadratic polynomial graph filter $f_2(\bar{P}_g) = 2 \bar{P}_g - \bar{P}_g^2$ (`K = 2`,
$b_1 = 2$, $b_2 = -1$) equals the spectral graph filter with frequency response
$h(\lambda) = 1 - \lambda^2$ evaluated at $L_g = I - \bar{P}_g$. -/
theorem polyGraphFilter_quad_eq_spectralFilter {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {b : ℕ → ℝ} (hb1 : b 1 = 2) (hb2 : b 2 = -1) :
    polyGraphFilter P 2 b =
      (isHermitian_one.sub hP).spectralFilter (fun t ↦ 1 - t ^ 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [polyGraphFilter_def, hIcc, Finset.sum_pair (by decide), hb1, hb2, pow_one,
    IsHermitian.spectralFilter_one_sub_sq_eq_two_mul_sub_sq hP, neg_one_smul, sub_eq_add_neg]

/-- Aggregated multi-view polynomial graph filter
$(1 - \alpha - \beta) f_1(\bar{P}_u) + \alpha f_2(\bar{P}_g)
+ \beta f_3(\bar{P}_{\mathrm{uni}})$. -/
@[expose] def multiViewPolyFilter (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
    (a b c : ℕ → ℝ) (α β : ℝ) : Matrix I I ℝ :=
  (1 - α - β) • polyGraphFilter Pu Ku a +
    α • polyGraphFilter Pg Kg b +
    β • polyGraphFilter Puni Kuni c

/-- Definitional expansion of `multiViewPolyFilter`. -/
theorem multiViewPolyFilter_def (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
    (a b c : ℕ → ℝ) (α β : ℝ) :
    multiViewPolyFilter Pu Pg Puni Ku Kg Kuni a b c α β =
      (1 - α - β) • polyGraphFilter Pu Ku a +
        α • polyGraphFilter Pg Kg b +
        β • polyGraphFilter Puni Kuni c :=
  rfl

/-- Predicted group preference score vector
$\mathbf{s}_g = \mathbf{r}_g\bigl((1-\alpha-\beta)f_1(\bar{P}_u) + \alpha f_2(\bar{P}_g)
+ \beta f_3(\bar{P}_{\mathrm{uni}})\bigr)$
where `Rg g` is the `g`-th row of the group–item interaction matrix `Rg`. -/
@[expose] def groupGFScore (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
    (a b c : ℕ → ℝ) (α β : ℝ) (g : G) : I → ℝ :=
  Rg g ᵥ* multiViewPolyFilter Pu Pg Puni Ku Kg Kuni a b c α β

/-- Definitional expansion of `groupGFScore`. -/
theorem groupGFScore_def (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
    (a b c : ℕ → ℝ) (α β : ℝ) (g : G) :
    groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g =
      Rg g ᵥ* multiViewPolyFilter Pu Pg Puni Ku Kg Kuni a b c α β :=
  rfl

/-- Truncated Neumann series polynomial coefficient $(1 + \lambda)^{-1} (\lambda / (1 + \lambda))^k$
for degree $k \ge 1$. -/
@[expose] noncomputable def neumannPolyCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  (1 + lam)⁻¹ * (lam / (1 + lam)) ^ k

/-- Definitional expansion of `neumannPolyCoeff`. -/
theorem neumannPolyCoeff_def (lam : ℝ) (k : ℕ) :
    neumannPolyCoeff lam k = (1 + lam)⁻¹ * (lam / (1 + lam)) ^ k :=
  rfl

/-- With coefficients `neumannPolyCoeff lam`, `polyGraphFilter P K` equals
`Matrix.neumannPolyNoConst P lam K`. -/
theorem polyGraphFilter_neumannPolyCoeff_eq_noConst (P : Matrix I I ℝ) (lam : ℝ) (K : ℕ) :
    polyGraphFilter P K (neumannPolyCoeff lam) = neumannPolyNoConst P lam K := by
  rw [polyGraphFilter_def, neumannPolyNoConst_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neumannPolyCoeff_def, smul_smul]

/-- Baseline-shifted multi-view Neumann polynomial group score vector
$(1 + \lambda)^{-1} \mathbf{r}_g + \mathbf{s}_g$ using `neumannPolyCoeff lam` in all three views. -/
@[expose] noncomputable def neumannGroupGFScore (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (Ku Kg Kuni : ℕ) (α β lam : ℝ) (g : G) : I → ℝ :=
  (1 + lam)⁻¹ • Rg g +
    groupGFScore Rg Pu Pg Puni Ku Kg Kuni
      (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β g

/-- Exact decomposition showing that `neumannGroupGFScore` differs from Eq. (11)
(`groupGFScore` with Neumann polynomial coefficients) solely by the uniform reference-signal
baseline `(1 + lam)⁻¹ • Rg g`. -/
theorem neumannGroupGFScore_eq_baseline_add_groupGFScore (Rg : Matrix G I ℝ)
    (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ) (α β lam : ℝ) (g : G) :
    neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g =
      (1 + lam)⁻¹ • Rg g +
        groupGFScore Rg Pu Pg Puni Ku Kg Kuni
          (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β g :=
  rfl

/-- Quantitative relative $\ell^2$ error factor for approximating `groupSmoothnessMinimizer` by
the baseline-shifted multi-view polynomial filter with coefficients `a b c : ℕ → ℝ`, combining the
$2\lambda^2$ decoupling error, the Neumann truncation tail, and the weighted $\ell^1$ coefficient
deviations from `neumannPolyCoeff lam`. -/
@[expose] noncomputable def groupGFApproxBound (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) (α β lam : ℝ) :
    ℝ :=
  2 * lam ^ 2 +
    (1 - α - β) * ((lam / (1 + lam)) ^ (Ku + 1) +
      ∑ j ∈ Finset.Icc 1 Ku, |a j - neumannPolyCoeff lam j|) +
    α * ((lam / (1 + lam)) ^ (Kg + 1) +
      ∑ j ∈ Finset.Icc 1 Kg, |b j - neumannPolyCoeff lam j|) +
    β * ((lam / (1 + lam)) ^ (Kuni + 1) +
      ∑ j ∈ Finset.Icc 1 Kuni, |c j - neumannPolyCoeff lam j|)

/-- Definitional expansion of `groupGFApproxBound`. -/
theorem groupGFApproxBound_def (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) (α β lam : ℝ) :
    groupGFApproxBound Ku Kg Kuni a b c α β lam =
      2 * lam ^ 2 +
        (1 - α - β) * ((lam / (1 + lam)) ^ (Ku + 1) +
          ∑ j ∈ Finset.Icc 1 Ku, |a j - neumannPolyCoeff lam j|) +
        α * ((lam / (1 + lam)) ^ (Kg + 1) +
          ∑ j ∈ Finset.Icc 1 Kg, |b j - neumannPolyCoeff lam j|) +
        β * ((lam / (1 + lam)) ^ (Kuni + 1) +
          ∑ j ∈ Finset.Icc 1 Kuni, |c j - neumannPolyCoeff lam j|) :=
  rfl

/-- At `a = b = c = neumannPolyCoeff lam`, `groupGFApproxBound` simplifies to the pure decoupling
and truncation error. -/
@[simp]
theorem groupGFApproxBound_neumann (Ku Kg Kuni : ℕ) (α β lam : ℝ) :
    groupGFApproxBound Ku Kg Kuni
        (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β lam =
      2 * lam ^ 2 +
        (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
        α * (lam / (1 + lam)) ^ (Kg + 1) +
        β * (lam / (1 + lam)) ^ (Kuni + 1) := by
  simp only [groupGFApproxBound_def, sub_self, abs_zero, Finset.sum_const_zero, add_zero]

end PolynomialFilters

/-! ### 2. Smoothness Regularization Objective and Theorem 1 (Section 3.3) -/

section SmoothnessRegularization

section LaplaciansAndObjectives

/-- Normalized graph Laplacian $L_* = I - \bar{P}_*$ associated with an adjusted item similarity
matrix `P : Matrix I I ℝ`. -/
@[expose] def viewGraphLaplacian {I : Type*} [DecidableEq I] (P : Matrix I I ℝ) : Matrix I I ℝ :=
  1 - P

/-- Definitional expansion of `viewGraphLaplacian`. -/
theorem viewGraphLaplacian_def {I : Type*} [DecidableEq I] (P : Matrix I I ℝ) :
    viewGraphLaplacian P = 1 - P :=
  rfl

/-- Multi-view convexly aggregated graph Laplacian
$L_{\mathrm{agg}} = (1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$. -/
@[expose] def aggViewLaplacian {I : Type*} [DecidableEq I] (Pu Pg Puni : Matrix I I ℝ)
    (α β : ℝ) : Matrix I I ℝ :=
  (1 - α - β) • viewGraphLaplacian Pu +
    α • viewGraphLaplacian Pg +
    β • viewGraphLaplacian Puni

/-- Definitional expansion of `aggViewLaplacian`. -/
theorem aggViewLaplacian_def {I : Type*} [DecidableEq I] (Pu Pg Puni : Matrix I I ℝ)
    (α β : ℝ) :
    aggViewLaplacian Pu Pg Puni α β =
      (1 - α - β) • viewGraphLaplacian Pu +
        α • viewGraphLaplacian Pg +
        β • viewGraphLaplacian Puni :=
  rfl

/-- Multi-view smoothness-regularized objective
$\|\mathbf{s} - \mathbf{r}_g\|_2^2 + \lambda \mathbf{s}^\top
\bigl((1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}\bigr) \mathbf{s}$. -/
@[expose] def groupSmoothnessObj {I G : Type*} [Fintype I] [DecidableEq I]
    (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (α β lam : ℝ) (g : G) (s : I → ℝ) : ℝ :=
  smoothnessObj (aggViewLaplacian Pu Pg Puni α β) (Rg g) lam s

/-- Definitional expansion of `groupSmoothnessObj`. -/
theorem groupSmoothnessObj_def {I G : Type*} [Fintype I] [DecidableEq I]
    (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (α β lam : ℝ) (g : G) (s : I → ℝ) :
    groupSmoothnessObj Rg Pu Pg Puni α β lam g s =
      smoothnessObj (aggViewLaplacian Pu Pg Puni α β) (Rg g) lam s :=
  rfl

/-- Closed-form exact minimizer
$\mathbf{s}_g^* = \bigl(I + \lambda ((1 - \alpha - \beta) L_u + \alpha L_g
+ \beta L_{\mathrm{uni}})\bigr)^{-1} \mathbf{r}_g$
of `groupSmoothnessObj`. -/
@[expose] noncomputable def groupSmoothnessMinimizer {I G : Type*} [Fintype I] [DecidableEq I]
    (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (α β lam : ℝ) (g : G) : I → ℝ :=
  smoothnessMinimizer (aggViewLaplacian Pu Pg Puni α β) (Rg g) lam

/-- Definitional expansion of `groupSmoothnessMinimizer`. -/
theorem groupSmoothnessMinimizer_def {I G : Type*} [Fintype I] [DecidableEq I]
    (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (α β lam : ℝ) (g : G) :
    groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g =
      smoothnessMinimizer (aggViewLaplacian Pu Pg Puni α β) (Rg g) lam :=
  rfl

/-- **Zero-regularization identity (`main.tex:444`)**:
When `lam = 0`, the exact smoothness-regularized minimizer `groupSmoothnessMinimizer` reduces
to the observed group-level interaction vector `Rg g`. -/
@[simp]
theorem groupSmoothnessMinimizer_zero_lam {I G : Type*} [Fintype I] [DecidableEq I]
    (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ) (α β : ℝ) (g : G) :
    groupSmoothnessMinimizer Rg Pu Pg Puni α β 0 g = Rg g :=
  smoothnessMinimizer_zero_lam _ _

end LaplaciansAndObjectives

private def viewWeights (α β : ℝ) : Fin 3 → ℝ :=
  ![1 - α - β, α, β]

private lemma viewWeights_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (m : Fin 3) : 0 ≤ viewWeights α β m := by
  fin_cases m <;> simp [viewWeights] <;> linarith

private lemma viewWeights_sum {α β : ℝ} : ∑ m : Fin 3, viewWeights α β m = 1 := by
  simp [viewWeights, Fin.sum_univ_three]
  ring

private def viewSims {I : Type*} (Pu Pg Puni : Matrix I I ℝ) : Fin 3 → Matrix I I ℝ :=
  ![Pu, Pg, Puni]

private lemma aggViewLaplacian_eq_sum {I : Type*} [DecidableEq I]
    (Pu Pg Puni : Matrix I I ℝ) (α β : ℝ) :
    aggViewLaplacian Pu Pg Puni α β =
      ∑ m : Fin 3, viewWeights α β m • (1 - viewSims Pu Pg Puni m) := by
  simp [aggViewLaplacian_def, viewGraphLaplacian_def, viewWeights, viewSims,
    Fin.sum_univ_three, add_assoc]

section MainTheorems

variable {U I G : Type*} [Fintype U] [Fintype I] [Fintype G]
  [DecidableEq U] [DecidableEq I] [DecidableEq G]

omit [Fintype I] in
private lemma posSemidef_aggViewLaplacian_of_loewner {Pu Pg Puni : Matrix I I ℝ}
    (hPu : (1 - Pu).PosSemidef) (hPg : (1 - Pg).PosSemidef) (hPuni : (1 - Puni).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (aggViewLaplacian Pu Pg Puni α β).PosSemidef := by
  rw [aggViewLaplacian_eq_sum]
  refine posSemidef_sum_smul (viewWeights_nonneg hα hβ hαβ) fun m ↦ ?_
  fin_cases m
  · exact hPu
  · exact hPg
  · exact hPuni

omit [Fintype I] in
private lemma posSemidef_one_sub_aggViewLaplacian_of_loewner {Pu Pg Puni : Matrix I I ℝ}
    (hPu : Pu.PosSemidef) (hPg : Pg.PosSemidef) (hPuni : Puni.PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (1 - aggViewLaplacian Pu Pg Puni α β).PosSemidef := by
  rw [aggViewLaplacian_eq_sum]
  refine posSemidef_one_sub_sum_smul (viewWeights_nonneg hα hβ hαβ) viewWeights_sum fun m ↦ ?_
  fin_cases m
  · simpa [viewSims] using hPu
  · simpa [viewSims] using hPg
  · simpa [viewSims] using hPuni

private lemma isSymm_pow {P : Matrix I I ℝ} (hP : P.IsSymm) (m : ℕ) : (P ^ m).IsSymm := by
  induction m with
  | zero => simp [isSymm_one]
  | succ m ih =>
    rw [pow_succ, IsSymm, transpose_mul, ih.eq, hP.eq, ← pow_succ, pow_succ']

private lemma isSymm_polyGraphFilter {P : Matrix I I ℝ} (hP : P.IsSymm)
    (K : ℕ) (coeff : ℕ → ℝ) : (polyGraphFilter P K coeff).IsSymm := by
  rw [polyGraphFilter_def, IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [transpose_smul, (isSymm_pow hP m).eq]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_polyGraphFilter_sub_neumannPolyNoConst_le {P : Matrix I I ℝ}
    (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) (K : ℕ) (coeff : ℕ → ℝ) (lam : ℝ) :
    ‖polyGraphFilter P K coeff - neumannPolyNoConst P lam K‖ ≤
      ∑ j ∈ Finset.Icc 1 K, |coeff j - neumannPolyCoeff lam j| := by
  rw [← polyGraphFilter_neumannPolyCoeff_eq_noConst P lam K, polyGraphFilter_def,
    polyGraphFilter_def, ← Finset.sum_sub_distrib]
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub hP h1P
  calc
    ‖∑ j ∈ Finset.Icc 1 K, (coeff j • P ^ j - neumannPolyCoeff lam j • P ^ j)‖
        ≤ ∑ j ∈ Finset.Icc 1 K, ‖coeff j • P ^ j - neumannPolyCoeff lam j • P ^ j‖ :=
          norm_sum_le _ _
    _ = ∑ j ∈ Finset.Icc 1 K, |coeff j - neumannPolyCoeff lam j| * ‖P ^ j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.Icc 1 K, |coeff j - neumannPolyCoeff lam j| := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
          have hpow_le : ‖P ^ j‖ ≤ 1 := by
            calc
              ‖P ^ j‖ ≤ ‖P‖ ^ j := norm_pow_le' P hj_pos
              _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg P) hP_norm j
              _ = 1 := one_pow j
          calc
            |coeff j - neumannPolyCoeff lam j| * ‖P ^ j‖
                ≤ |coeff j - neumannPolyCoeff lam j| * 1 :=
                  mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
            _ = |coeff j - neumannPolyCoeff lam j| := mul_one _

open scoped Matrix.Norms.L2Operator in
private lemma l2Norm_toLp_mulVec_le (A : Matrix I I ℝ) (r : I → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ r)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 r‖ := by
  rw [← toEuclideanCLM_toLp (𝕜 := ℝ) A r, ← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) A]
  exact (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 r)

open scoped Matrix.Norms.L2Operator in
omit [Fintype G] [DecidableEq G] in
private lemma l2Norm_neumannGroupGFScore_sub_minimizer_of_loewner (Rg : Matrix G I ℝ)
    {Pu Pg Puni : Matrix I I ℝ} (hPu : Pu.PosSemidef) (hPg : Pg.PosSemidef)
    (hPuni : Puni.PosSemidef) (h1Pu : (1 - Pu).PosSemidef) (h1Pg : (1 - Pg).PosSemidef)
    (h1Puni : (1 - Puni).PosSemidef) (Ku Kg Kuni : ℕ) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    ‖WithLp.toLp 2
        (neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      (2 * lam ^ 2 +
        (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
        α * (lam / (1 + lam)) ^ (Kg + 1) +
        β * (lam / (1 + lam)) ^ (Kuni + 1)) * ‖WithLp.toLp 2 (Rg g)‖ := by
  let K : Fin 3 → ℕ := ![Ku, Kg, Kuni]
  have hP_psd : ∀ m : Fin 3, (viewSims Pu Pg Puni m).PosSemidef := by
    intro m
    fin_cases m
    · exact hPu
    · exact hPg
    · exact hPuni
  have h1P_psd : ∀ m : Fin 3, (1 - viewSims Pu Pg Puni m).PosSemidef := by
    intro m
    fin_cases m
    · exact h1Pu
    · exact h1Pg
    · exact h1Puni
  have hsym_u : Pu.IsSymm := hPu.isHermitian.isSymm
  have hsym_g : Pg.IsSymm := hPg.isHermitian.isSymm
  have hsym_uni : Puni.IsSymm := hPuni.isHermitian.isSymm
  have hfilter_eq :
      neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g =
        (∑ m : Fin 3, viewWeights α β m • neumannPoly (viewSims Pu Pg Puni m) lam (K m)) *ᵥ
          Rg g := by
    have hmat :
        ∑ m : Fin 3, viewWeights α β m • neumannPoly (viewSims Pu Pg Puni m) lam (K m) =
          (1 + lam)⁻¹ • (1 : Matrix I I ℝ) +
            multiViewPolyFilter Pu Pg Puni Ku Kg Kuni
              (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β := by
      rw [sum_smul_neumannPoly_eq_smul_one_add_noConst viewWeights_sum]
      congr 1
      simp only [viewWeights, viewSims, K, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two,
        multiViewPolyFilter_def, polyGraphFilter_neumannPolyCoeff_eq_noConst]
      abel
    have hsym_mv :
        (multiViewPolyFilter Pu Pg Puni Ku Kg Kuni
          (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β).IsSymm := by
      rw [multiViewPolyFilter_def]
      exact (((isSymm_polyGraphFilter hsym_u Ku _).smul _).add
        ((isSymm_polyGraphFilter hsym_g Kg _).smul _)).add
        ((isSymm_polyGraphFilter hsym_uni Kuni _).smul _)
    rw [hmat, add_mulVec, smul_mulVec, one_mulVec, neumannGroupGFScore, groupGFScore_def,
      ← mulVec_transpose, hsym_mv.eq]
  have hagg_eq :
      1 - ∑ m : Fin 3, viewWeights α β m • viewSims Pu Pg Puni m =
        aggViewLaplacian Pu Pg Puni α β := by
    ext i j
    simp [aggViewLaplacian_def, viewGraphLaplacian_def, viewWeights, viewSims, Fin.sum_univ_three]
    ring
  have hsum_w :
      ∑ m : Fin 3, viewWeights α β m * (lam / (1 + lam)) ^ (K m + 1) =
        (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
          α * (lam / (1 + lam)) ^ (Kg + 1) +
          β * (lam / (1 + lam)) ^ (Kuni + 1) := by
    simp [viewWeights, K, Fin.sum_univ_three, add_assoc]
  have hbound := l2Norm_convexNeumannPoly_mulVec_sub_minimizer_le
    (viewWeights_nonneg hα hβ hαβ) viewWeights_sum hP_psd h1P_psd K hlam.le (Rg g)
  rw [hfilter_eq]
  change ‖WithLp.toLp 2
      ((∑ m : Fin 3, viewWeights α β m • neumannPoly (viewSims Pu Pg Puni m) lam (K m)) *ᵥ
          Rg g -
        smoothnessMinimizer (aggViewLaplacian Pu Pg Puni α β) (Rg g) lam)‖ ≤ _
  rw [← hagg_eq]
  calc
    ‖WithLp.toLp 2
        ((∑ m : Fin 3, viewWeights α β m • neumannPoly (viewSims Pu Pg Puni m) lam (K m)) *ᵥ
            Rg g -
          smoothnessMinimizer (1 - ∑ m : Fin 3, viewWeights α β m • viewSims Pu Pg Puni m)
            (Rg g) lam)‖
        ≤ (2 * lam ^ 2 + ∑ m : Fin 3, viewWeights α β m * (lam / (1 + lam)) ^ (K m + 1)) *
            ‖WithLp.toLp 2 (Rg g)‖ := hbound
    _ = (2 * lam ^ 2 +
          (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
          α * (lam / (1 + lam)) ^ (Kg + 1) +
          β * (lam / (1 + lam)) ^ (Kuni + 1)) * ‖WithLp.toLp 2 (Rg g)‖ := by
        rw [hsum_w]
        ring

open scoped Matrix.Norms.L2Operator in
omit [Fintype G] [DecidableEq G] in
private lemma l2Norm_groupGF_approx_minimizer_of_loewner (Rg : Matrix G I ℝ)
    {Pu Pg Puni : Matrix I I ℝ} (hPu : Pu.PosSemidef) (hPg : Pg.PosSemidef)
    (hPuni : Puni.PosSemidef) (h1Pu : (1 - Pu).PosSemidef) (h1Pg : (1 - Pg).PosSemidef)
    (h1Puni : (1 - Puni).PosSemidef) (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    ‖WithLp.toLp 2
        ((1 + lam)⁻¹ • Rg g + groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      groupGFApproxBound Ku Kg Kuni a b c α β lam * ‖WithLp.toLp 2 (Rg g)‖ := by
  let F := multiViewPolyFilter Pu Pg Puni Ku Kg Kuni a b c α β
  let F0 := multiViewPolyFilter Pu Pg Puni Ku Kg Kuni
    (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β
  have hsym_F : F.IsSymm := by
    dsimp only [F]
    rw [multiViewPolyFilter_def]
    exact (((isSymm_polyGraphFilter hPu.isHermitian.isSymm Ku a).smul _).add
      ((isSymm_polyGraphFilter hPg.isHermitian.isSymm Kg b).smul _)).add
      ((isSymm_polyGraphFilter hPuni.isHermitian.isSymm Kuni c).smul _)
  have hsym_F0 : F0.IsSymm := by
    dsimp only [F0]
    rw [multiViewPolyFilter_def]
    exact (((isSymm_polyGraphFilter hPu.isHermitian.isSymm Ku _).smul _).add
      ((isSymm_polyGraphFilter hPg.isHermitian.isSymm Kg _).smul _)).add
      ((isSymm_polyGraphFilter hPuni.isHermitian.isSymm Kuni _).smul _)
  have hcoeff_norm : ‖F - F0‖ ≤
      (1 - α - β) * (∑ j ∈ Finset.Icc 1 Ku, |a j - neumannPolyCoeff lam j|) +
        α * (∑ j ∈ Finset.Icc 1 Kg, |b j - neumannPolyCoeff lam j|) +
        β * (∑ j ∈ Finset.Icc 1 Kuni, |c j - neumannPolyCoeff lam j|) := by
    have hdiff : F - F0 =
        (1 - α - β) • (polyGraphFilter Pu Ku a - neumannPolyNoConst Pu lam Ku) +
          α • (polyGraphFilter Pg Kg b - neumannPolyNoConst Pg lam Kg) +
          β • (polyGraphFilter Puni Kuni c - neumannPolyNoConst Puni lam Kuni) := by
      simp only [F, F0, multiViewPolyFilter_def, polyGraphFilter_neumannPolyCoeff_eq_noConst,
        smul_sub]
      abel
    have hw0 : 0 ≤ 1 - α - β := by linarith
    have hu := l2_opNorm_polyGraphFilter_sub_neumannPolyNoConst_le hPu h1Pu Ku a lam
    have hg := l2_opNorm_polyGraphFilter_sub_neumannPolyNoConst_le hPg h1Pg Kg b lam
    have huni := l2_opNorm_polyGraphFilter_sub_neumannPolyNoConst_le hPuni h1Puni Kuni c lam
    rw [hdiff]
    calc
      ‖(1 - α - β) • (polyGraphFilter Pu Ku a - neumannPolyNoConst Pu lam Ku) +
          α • (polyGraphFilter Pg Kg b - neumannPolyNoConst Pg lam Kg) +
          β • (polyGraphFilter Puni Kuni c - neumannPolyNoConst Puni lam Kuni)‖
          ≤ ‖(1 - α - β) • (polyGraphFilter Pu Ku a - neumannPolyNoConst Pu lam Ku) +
              α • (polyGraphFilter Pg Kg b - neumannPolyNoConst Pg lam Kg)‖ +
            ‖β • (polyGraphFilter Puni Kuni c - neumannPolyNoConst Puni lam Kuni)‖ :=
              norm_add_le _ _
      _ ≤ (‖(1 - α - β) • (polyGraphFilter Pu Ku a - neumannPolyNoConst Pu lam Ku)‖ +
            ‖α • (polyGraphFilter Pg Kg b - neumannPolyNoConst Pg lam Kg)‖) +
            ‖β • (polyGraphFilter Puni Kuni c - neumannPolyNoConst Puni lam Kuni)‖ := by
              gcongr
              exact norm_add_le _ _
      _ = (1 - α - β) * ‖polyGraphFilter Pu Ku a - neumannPolyNoConst Pu lam Ku‖ +
            α * ‖polyGraphFilter Pg Kg b - neumannPolyNoConst Pg lam Kg‖ +
            β * ‖polyGraphFilter Puni Kuni c - neumannPolyNoConst Puni lam Kuni‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw0,
                Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]
      _ ≤ (1 - α - β) * (∑ j ∈ Finset.Icc 1 Ku, |a j - neumannPolyCoeff lam j|) +
            α * (∑ j ∈ Finset.Icc 1 Kg, |b j - neumannPolyCoeff lam j|) +
            β * (∑ j ∈ Finset.Icc 1 Kuni, |c j - neumannPolyCoeff lam j|) := by
              gcongr
  have hscore_diff :
      WithLp.toLp 2
          ((1 + lam)⁻¹ • Rg g + groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
            groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g) =
        WithLp.toLp 2 ((F - F0) *ᵥ Rg g) +
          WithLp.toLp 2
            (neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g -
              groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g) := by
    apply WithLp.ofLp_injective 2
    ext i
    have hmul_F : groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g = F *ᵥ Rg g := by
      rw [groupGFScore_def, ← mulVec_transpose, hsym_F.eq]
    have hmul_F0 :
        groupGFScore Rg Pu Pg Puni Ku Kg Kuni
          (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β g =
          F0 *ᵥ Rg g := by
      rw [groupGFScore_def, ← mulVec_transpose, hsym_F0.eq]
    simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply, sub_mulVec]
    rw [neumannGroupGFScore_eq_baseline_add_groupGFScore, hmul_F, hmul_F0]
    simp only [Pi.add_apply]
    ring
  have hneum := l2Norm_neumannGroupGFScore_sub_minimizer_of_loewner Rg hPu hPg hPuni
    h1Pu h1Pg h1Puni Ku Kg Kuni hα hβ hαβ hlam g
  have hF := (l2Norm_toLp_mulVec_le (F - F0) (Rg g)).trans
    (mul_le_mul_of_nonneg_right hcoeff_norm (norm_nonneg _))
  rw [hscore_diff, groupGFApproxBound_def]
  have hsum_add := add_le_add hF hneum
  have htri := norm_add_le (WithLp.toLp 2 ((F - F0) *ᵥ Rg g))
    (WithLp.toLp 2 (neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g -
      groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g))
  linarith [htri, hsum_add]

open scoped Matrix.Norms.L2Operator in
omit [Fintype G] [DecidableEq G] in
private lemma l2Norm_groupGFScore_sub_minimizer_of_loewner (Rg : Matrix G I ℝ)
    {Pu Pg Puni : Matrix I I ℝ} (hPu : Pu.PosSemidef) (hPg : Pg.PosSemidef)
    (hPuni : Puni.PosSemidef) (h1Pu : (1 - Pu).PosSemidef) (h1Pg : (1 - Pg).PosSemidef)
    (h1Puni : (1 - Puni).PosSemidef) (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    ‖WithLp.toLp 2
        (groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      ((1 + lam)⁻¹ + groupGFApproxBound Ku Kg Kuni a b c α β lam) *
        ‖WithLp.toLp 2 (Rg g)‖ := by
  have hsplit :
      WithLp.toLp 2
          (groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
            groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g) =
        WithLp.toLp 2
            ((1 + lam)⁻¹ • Rg g + groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
              groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g) -
          (1 + lam)⁻¹ • WithLp.toLp 2 (Rg g) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Pi.sub_apply]
    ring
  have hbase : ‖(1 + lam)⁻¹ • WithLp.toLp 2 (Rg g)‖ = (1 + lam)⁻¹ * ‖WithLp.toLp 2 (Rg g)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  have hmain := l2Norm_groupGF_approx_minimizer_of_loewner Rg hPu hPg hPuni h1Pu h1Pg h1Puni
    Ku Kg Kuni a b c hα hβ hαβ hlam g
  rw [hsplit]
  have htri := norm_sub_le
    (WithLp.toLp 2 ((1 + lam)⁻¹ • Rg g +
      groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
      groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g))
    ((1 + lam)⁻¹ • WithLp.toLp 2 (Rg g))
  linarith [htri, hmain, hbase]

/-- Positive semidefiniteness of the aggregated multi-view Laplacian
$(1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$ for nonnegative interaction
matrices `Ru, Rg, M`, natural Hadamard exponent `k ≥ 1`, and simplex weights `0 < α, β` with
`α + β < 1`. -/
theorem posSemidef_aggViewLaplacian {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ} {M : Matrix G U ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i) (hM : ∀ g u, 0 ≤ M g u)
    {k : ℕ} (hk : 1 ≤ k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (aggViewLaplacian (adjMemberItemSimNat Ru M k) (adjGroupItemSimNat Rg M k)
      (adjUnifiedItemSimNat Ru Rg k) α β).PosSemidef :=
  posSemidef_aggViewLaplacian_of_loewner (posSemidef_one_sub_adjMemberItemSimNat hRu hM hk)
    (posSemidef_one_sub_adjGroupItemSimNat hRg hM hk)
    (posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg hk) hα hβ hαβ

/-- Positive semidefiniteness of the aggregated multi-view Laplacian
$(1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$ for nonnegative interaction
matrices `Ru, Rg, M`, real Hadamard exponent `s ≥ 1`, and simplex weights `0 < α, β` with
`α + β < 1`. -/
theorem posSemidef_aggViewLaplacian_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs : 1 ≤ s) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (aggViewLaplacian (adjMemberItemSim Ru M s) (adjGroupItemSim Rg M s)
      (adjUnifiedItemSim Ru Rg s) α β).PosSemidef :=
  posSemidef_aggViewLaplacian_of_loewner (posSemidef_one_sub_adjMemberItemSim hRu hM hs)
    (posSemidef_one_sub_adjGroupItemSim hRg hM hs)
    (posSemidef_one_sub_adjUnifiedItemSim hRu hRg hs) hα hβ hαβ

/-- Loewner upper bound $1 - L_{\mathrm{agg}} \succeq 0$ for the aggregated multi-view Laplacian
under the hypotheses of `posSemidef_aggViewLaplacian`. -/
theorem posSemidef_one_sub_aggViewLaplacian {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (1 - aggViewLaplacian (adjMemberItemSimNat Ru M k) (adjGroupItemSimNat Rg M k)
      (adjUnifiedItemSimNat Ru Rg k) α β).PosSemidef :=
  posSemidef_one_sub_aggViewLaplacian_of_loewner (posSemidef_adjMemberItemSimNat Ru M k)
    (posSemidef_adjGroupItemSimNat Rg M k) (posSemidef_adjUnifiedItemSimNat Ru Rg k) hα hβ hαβ

/-- Loewner upper bound $1 - L_{\mathrm{agg}} \succeq 0$ for real Hadamard exponent
$s \ge \max(0, |\mathcal{I}| - 2)$ when `Ru, Rg, M ≥ 0` and `0 < α, β` with `α + β < 1`. -/
theorem posSemidef_one_sub_aggViewLaplacian_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs0 : 0 ≤ s) (hs : (Fintype.card I : ℝ) - 2 ≤ s)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (1 - aggViewLaplacian (adjMemberItemSim Ru M s) (adjGroupItemSim Rg M s)
      (adjUnifiedItemSim Ru Rg s) α β).PosSemidef :=
  posSemidef_one_sub_aggViewLaplacian_of_loewner (posSemidef_adjMemberItemSim hRu hM hs0 hs)
    (posSemidef_adjGroupItemSim hRg hM hs0 hs) (posSemidef_adjUnifiedItemSim hRu hRg hs0 hs)
    hα hβ hαβ

/-- **Theorem 1 (Exact Optimality and Uniqueness, `main.tex:428-440`)**:
For entrywise nonnegative interaction matrices `Ru, Rg, M`, natural Hadamard adjustment exponent
`k ≥ 1`, simplex parameters `0 < α, β` with `α + β < 1`, and regularization weight `0 < lam`,
`groupSmoothnessMinimizer` is the unique global minimizer of `groupSmoothnessObj` over all score
vectors `s : I → ℝ`. -/
theorem groupSmoothnessObj_isMin_and_unique {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSimNat Ru M k
    let Pg := adjGroupItemSimNat Rg M k
    let Puni := adjUnifiedItemSimNat Ru Rg k
    let sStar := groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g
    (∀ s : I → ℝ, groupSmoothnessObj Rg Pu Pg Puni α β lam g sStar ≤
      groupSmoothnessObj Rg Pu Pg Puni α β lam g s) ∧
      (∀ s : I → ℝ, (∀ u : I → ℝ, groupSmoothnessObj Rg Pu Pg Puni α β lam g s ≤
        groupSmoothnessObj Rg Pu Pg Puni α β lam g u) → s = sStar) := by
  dsimp only
  set Pu := adjMemberItemSimNat Ru M k
  set Pg := adjGroupItemSimNat Rg M k
  set Puni := adjUnifiedItemSimNat Ru Rg k
  have hL : (aggViewLaplacian Pu Pg Puni α β).PosSemidef :=
    posSemidef_aggViewLaplacian hRu hRg hM hk hα hβ hαβ
  have hpd := posDef_one_add_smul_of_posSemidef hL hlam.le
  refine ⟨fun s ↦ isMin_smoothnessMinimizer_of_posDef hL.isHermitian.isSymm (Rg g) hpd s,
    fun s hs ↦ eq_smoothnessMinimizer_of_isMin_of_posDef hL.isHermitian.isSymm (Rg g) hpd hs⟩

/-- **Theorem 1 (Exact Optimality and Uniqueness for Real Exponent, `main.tex:428-440`)**:
For entrywise nonnegative interaction matrices `Ru, Rg, M`, real Hadamard adjustment exponent
`s ≥ 1`, simplex parameters `0 < α, β` with `α + β < 1`, and regularization weight `0 < lam`,
`groupSmoothnessMinimizer` is the unique global minimizer of `groupSmoothnessObj` over all score
vectors `x : I → ℝ`. -/
theorem groupSmoothnessObj_isMin_and_unique_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs : 1 ≤ s) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSim Ru M s
    let Pg := adjGroupItemSim Rg M s
    let Puni := adjUnifiedItemSim Ru Rg s
    let sStar := groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g
    (∀ x : I → ℝ, groupSmoothnessObj Rg Pu Pg Puni α β lam g sStar ≤
      groupSmoothnessObj Rg Pu Pg Puni α β lam g x) ∧
      (∀ x : I → ℝ, (∀ u : I → ℝ, groupSmoothnessObj Rg Pu Pg Puni α β lam g x ≤
        groupSmoothnessObj Rg Pu Pg Puni α β lam g u) → x = sStar) := by
  dsimp only
  set Pu := adjMemberItemSim Ru M s
  set Pg := adjGroupItemSim Rg M s
  set Puni := adjUnifiedItemSim Ru Rg s
  have hL : (aggViewLaplacian Pu Pg Puni α β).PosSemidef :=
    posSemidef_aggViewLaplacian_of_real hRu hRg hM hs hα hβ hαβ
  have hpd := posDef_one_add_smul_of_posSemidef hL hlam.le
  refine ⟨fun x ↦ isMin_smoothnessMinimizer_of_posDef hL.isHermitian.isSymm (Rg g) hpd x,
    fun x hx ↦ eq_smoothnessMinimizer_of_isMin_of_posDef hL.isHermitian.isSymm (Rg g) hpd hx⟩

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1 (General-Coefficient Quantitative Approximation, `main.tex:405-440`)**:
For arbitrary polynomial filter coefficients `a b c : ℕ → ℝ`, nonnegative interaction matrices
`Ru, Rg, M`, natural Hadamard exponent `k ≥ 1`, simplex weights `0 < α, β` with `α + β < 1`, and
`0 < lam`, the baseline-shifted multi-view score `(1 + lam)⁻¹ • Rg g + groupGFScore ... a b c`
approximates `groupSmoothnessMinimizer` in $\ell^2$ norm within
`groupGFApproxBound Ku Kg Kuni a b c α β lam * ‖WithLp.toLp 2 (Rg g)‖`. -/
theorem groupGF_approx_minimizer {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ)
    {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSimNat Ru M k
    let Pg := adjGroupItemSimNat Rg M k
    let Puni := adjUnifiedItemSimNat Ru Rg k
    ‖WithLp.toLp 2
        ((1 + lam)⁻¹ • Rg g + groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      groupGFApproxBound Ku Kg Kuni a b c α β lam * ‖WithLp.toLp 2 (Rg g)‖ :=
  l2Norm_groupGF_approx_minimizer_of_loewner Rg (posSemidef_adjMemberItemSimNat Ru M k)
    (posSemidef_adjGroupItemSimNat Rg M k) (posSemidef_adjUnifiedItemSimNat Ru Rg k)
    (posSemidef_one_sub_adjMemberItemSimNat hRu hM hk)
    (posSemidef_one_sub_adjGroupItemSimNat hRg hM hk)
    (posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg hk) Ku Kg Kuni a b c hα hβ hαβ hlam g

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1 (General-Coefficient Approximation for Real Exponent, `main.tex:405-440`)**:
Real-exponent version of `groupGF_approx_minimizer` for $s \ge 1$ and $s \ge |\mathcal{I}| - 2$. -/
theorem groupGF_approx_minimizer_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs1 : 1 ≤ s) (hs : (Fintype.card I : ℝ) - 2 ≤ s)
    (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSim Ru M s
    let Pg := adjGroupItemSim Rg M s
    let Puni := adjUnifiedItemSim Ru Rg s
    ‖WithLp.toLp 2
        ((1 + lam)⁻¹ • Rg g + groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      groupGFApproxBound Ku Kg Kuni a b c α β lam * ‖WithLp.toLp 2 (Rg g)‖ :=
  l2Norm_groupGF_approx_minimizer_of_loewner Rg
    (posSemidef_adjMemberItemSim hRu hM (by linarith) hs)
    (posSemidef_adjGroupItemSim hRg hM (by linarith) hs)
    (posSemidef_adjUnifiedItemSim hRu hRg (by linarith) hs)
    (posSemidef_one_sub_adjMemberItemSim hRu hM hs1)
    (posSemidef_one_sub_adjGroupItemSim hRg hM hs1)
    (posSemidef_one_sub_adjUnifiedItemSim hRu hRg hs1) Ku Kg Kuni a b c hα hβ hαβ hlam g

open scoped Matrix.Norms.L2Operator in
/-- Direct $\ell^2$ bound comparing the unshifted score vector `groupGFScore` (Eq. (11)) for
arbitrary polynomial coefficients `a b c : ℕ → ℝ` against `groupSmoothnessMinimizer`, isolating the
zero-order `(1 + lam)⁻¹` baseline residual alongside `groupGF_approx_minimizer`. -/
theorem groupGFScore_sub_minimizer_le {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ)
    {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSimNat Ru M k
    let Pg := adjGroupItemSimNat Rg M k
    let Puni := adjUnifiedItemSimNat Ru Rg k
    ‖WithLp.toLp 2
        (groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      ((1 + lam)⁻¹ + groupGFApproxBound Ku Kg Kuni a b c α β lam) *
        ‖WithLp.toLp 2 (Rg g)‖ :=
  l2Norm_groupGFScore_sub_minimizer_of_loewner Rg (posSemidef_adjMemberItemSimNat Ru M k)
    (posSemidef_adjGroupItemSimNat Rg M k) (posSemidef_adjUnifiedItemSimNat Ru Rg k)
    (posSemidef_one_sub_adjMemberItemSimNat hRu hM hk)
    (posSemidef_one_sub_adjGroupItemSimNat hRg hM hk)
    (posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg hk) Ku Kg Kuni a b c hα hβ hαβ hlam g

open scoped Matrix.Norms.L2Operator in
/-- Real-exponent version of `groupGFScore_sub_minimizer_le` for $s \ge 1$ and
$s \ge |\mathcal{I}| - 2$. -/
theorem groupGFScore_sub_minimizer_le_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs1 : 1 ≤ s) (hs : (Fintype.card I : ℝ) - 2 ≤ s)
    (Ku Kg Kuni : ℕ) (a b c : ℕ → ℝ) {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSim Ru M s
    let Pg := adjGroupItemSim Rg M s
    let Puni := adjUnifiedItemSim Ru Rg s
    ‖WithLp.toLp 2
        (groupGFScore Rg Pu Pg Puni Ku Kg Kuni a b c α β g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      ((1 + lam)⁻¹ + groupGFApproxBound Ku Kg Kuni a b c α β lam) *
        ‖WithLp.toLp 2 (Rg g)‖ :=
  l2Norm_groupGFScore_sub_minimizer_of_loewner Rg
    (posSemidef_adjMemberItemSim hRu hM (by linarith) hs)
    (posSemidef_adjGroupItemSim hRg hM (by linarith) hs)
    (posSemidef_adjUnifiedItemSim hRu hRg (by linarith) hs)
    (posSemidef_one_sub_adjMemberItemSim hRu hM hs1)
    (posSemidef_one_sub_adjGroupItemSim hRg hM hs1)
    (posSemidef_one_sub_adjUnifiedItemSim hRu hRg hs1) Ku Kg Kuni a b c hα hβ hαβ hlam g

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1 (Quantitative Multi-View Polynomial Filter Approximation, `main.tex:428-440`)**:
Under the hypotheses of `groupSmoothnessObj_isMin_and_unique`, when the three polynomial filters
use the truncated Neumann coefficients `neumannPolyCoeff lam`, the baseline-shifted multi-view
score vector `neumannGroupGFScore` approximates the unique Tikhonov minimizer
`groupSmoothnessMinimizer` in Euclidean $\ell^2$ norm within
`(2 * lam ^ 2 + (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) + α * (lam / (1 + lam)) ^ (Kg + 1) +
β * (lam / (1 + lam)) ^ (Kuni + 1)) * ‖WithLp.toLp 2 (Rg g)‖`. -/
theorem groupGF_neumann_approx_minimizer {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) (Ku Kg Kuni : ℕ)
    {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSimNat Ru M k
    let Pg := adjGroupItemSimNat Rg M k
    let Puni := adjUnifiedItemSimNat Ru Rg k
    ‖WithLp.toLp 2
        (neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      (2 * lam ^ 2 +
        (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
        α * (lam / (1 + lam)) ^ (Kg + 1) +
        β * (lam / (1 + lam)) ^ (Kuni + 1)) * ‖WithLp.toLp 2 (Rg g)‖ := by
  simpa [neumannGroupGFScore_eq_baseline_add_groupGFScore, groupGFApproxBound_neumann] using
    groupGF_approx_minimizer hRu hRg hM hk Ku Kg Kuni
      (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) hα hβ hαβ hlam g

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1 (Neumann Filter Approximation for Real Exponent, `main.tex:428-440`)**:
Real-exponent version of `groupGF_neumann_approx_minimizer` for $s \ge 1$ and
$s \ge |\mathcal{I}| - 2$. -/
theorem groupGF_neumann_approx_minimizer_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs1 : 1 ≤ s) (hs : (Fintype.card I : ℝ) - 2 ≤ s)
    (Ku Kg Kuni : ℕ) {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hlam : 0 < lam) (g : G) :
    let Pu := adjMemberItemSim Ru M s
    let Pg := adjGroupItemSim Rg M s
    let Puni := adjUnifiedItemSim Ru Rg s
    ‖WithLp.toLp 2
        (neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g -
          groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g)‖ ≤
      (2 * lam ^ 2 +
        (1 - α - β) * (lam / (1 + lam)) ^ (Ku + 1) +
        α * (lam / (1 + lam)) ^ (Kg + 1) +
        β * (lam / (1 + lam)) ^ (Kuni + 1)) * ‖WithLp.toLp 2 (Rg g)‖ := by
  simpa [neumannGroupGFScore_eq_baseline_add_groupGFScore, groupGFApproxBound_neumann] using
    groupGF_approx_minimizer_of_real hRu hRg hM hs1 hs Ku Kg Kuni
      (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) hα hβ hαβ hlam g

open scoped Topology in
/-- **Zero-regularization limit (`main.tex:444`)**:
As `lam → 0⁺` (`𝓝[≥] 0`), `groupSmoothnessMinimizer Rg Pu Pg Puni α β lam g` converges to the
observed group-level interaction vector `Rg g`. -/
theorem tendsto_groupSmoothnessMinimizer_zero {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (g : G) :
    Filter.Tendsto
      (fun lam ↦ groupSmoothnessMinimizer Rg (adjMemberItemSimNat Ru M k)
        (adjGroupItemSimNat Rg M k) (adjUnifiedItemSimNat Ru Rg k) α β lam g)
      (𝓝[≥] 0) (𝓝 (Rg g)) :=
  tendsto_smoothnessMinimizer_zero
    (posSemidef_aggViewLaplacian hRu hRg hM hk hα hβ hαβ) (Rg g)

open scoped Topology in
/-- **Zero-regularization limit for real Hadamard exponent (`main.tex:444`)**:
As `lam → 0⁺` (`𝓝[≥] 0`), `groupSmoothnessMinimizer` with real exponent `s ≥ 1` converges to
`Rg g`. -/
theorem tendsto_groupSmoothnessMinimizer_zero_of_real {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i)
    (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs : 1 ≤ s) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (g : G) :
    Filter.Tendsto
      (fun lam ↦ groupSmoothnessMinimizer Rg (adjMemberItemSim Ru M s)
        (adjGroupItemSim Rg M s) (adjUnifiedItemSim Ru Rg s) α β lam g)
      (𝓝[≥] 0) (𝓝 (Rg g)) :=
  tendsto_smoothnessMinimizer_zero
    (posSemidef_aggViewLaplacian_of_real hRu hRg hM hs hα hβ hαβ) (Rg g)

open scoped Topology in
private lemma tendsto_polyGraphFilter_neumann_zero (P : Matrix I I ℝ) (K : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ polyGraphFilter P K (neumannPolyCoeff lam)) (𝓝[≥] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun lam : ℝ ↦ polyGraphFilter P K (neumannPolyCoeff lam)) 0 := by
    simp only [polyGraphFilter_def, neumannPolyCoeff_def]
    fun_prop (disch := norm_num)
  have h0 : polyGraphFilter P K (neumannPolyCoeff 0) = 0 := by
    rw [polyGraphFilter_def]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [neumannPolyCoeff_def, hk_ne]
  simpa [h0] using (hcont.continuousWithinAt (s := Set.Ici (0 : ℝ))).tendsto

open scoped Topology in
omit [Fintype G] [DecidableEq G] in
/-- Under Neumann polynomial coefficients `neumannPolyCoeff lam`, the unshifted Eq. (11) score
vector `groupGFScore` vanishes as `lam → 0⁺`, showing that the zero-order baseline
`(1 + lam)⁻¹ • Rg g` is required to recover `Rg g` at `lam = 0`. -/
theorem tendsto_groupGFScore_neumann_zero (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (Ku Kg Kuni : ℕ) (α β : ℝ) (g : G) :
    Filter.Tendsto
      (fun lam ↦ groupGFScore Rg Pu Pg Puni Ku Kg Kuni
        (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β g)
      (𝓝[≥] 0) (𝓝 0) := by
  have hmv : Filter.Tendsto
      (fun lam : ℝ ↦ multiViewPolyFilter Pu Pg Puni Ku Kg Kuni
        (neumannPolyCoeff lam) (neumannPolyCoeff lam) (neumannPolyCoeff lam) α β)
      (𝓝[≥] 0) (𝓝 0) := by
    have hu : Filter.Tendsto
        (fun lam : ℝ ↦ (1 - α - β) • polyGraphFilter Pu Ku (neumannPolyCoeff lam))
        (𝓝[≥] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 - α - β)).smul
        (tendsto_polyGraphFilter_neumann_zero Pu Ku)
    have hg : Filter.Tendsto
        (fun lam : ℝ ↦ α • polyGraphFilter Pg Kg (neumannPolyCoeff lam)) (𝓝[≥] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := α)).smul
        (tendsto_polyGraphFilter_neumann_zero Pg Kg)
    have huni : Filter.Tendsto
        (fun lam : ℝ ↦ β • polyGraphFilter Puni Kuni (neumannPolyCoeff lam)) (𝓝[≥] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := β)).smul
        (tendsto_polyGraphFilter_neumann_zero Puni Kuni)
    simpa [multiViewPolyFilter_def] using (hu.add hg).add huni
  have hvec : Continuous (fun M : Matrix I I ℝ ↦ Rg g ᵥ* M) := by
    rw [continuous_pi_iff]
    intro i
    simp only [vecMul, dotProduct]
    fun_prop
  have hcomp := (hvec.continuousAt (x := (0 : Matrix I I ℝ))).tendsto.comp hmv
  simpa [groupGFScore_def, Function.comp_def] using hcomp

open scoped Topology in
omit [Fintype G] [DecidableEq G] in
/-- Under Neumann polynomial coefficients, the baseline-shifted `neumannGroupGFScore` converges to
`Rg g` as `lam → 0⁺`, matching `tendsto_groupSmoothnessMinimizer_zero`. -/
theorem tendsto_neumannGroupGFScore_zero (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
    (Ku Kg Kuni : ℕ) (α β : ℝ) (g : G) :
    Filter.Tendsto
      (fun lam ↦ neumannGroupGFScore Rg Pu Pg Puni Ku Kg Kuni α β lam g)
      (𝓝[≥] 0) (𝓝 (Rg g)) := by
  have hbase : Filter.Tendsto (fun lam : ℝ ↦ (1 + lam)⁻¹ • Rg g) (𝓝[≥] 0) (𝓝 (Rg g)) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ (1 + lam)⁻¹) 0 := by fun_prop (disch := norm_num)
    simpa using (hcont.continuousWithinAt.tendsto.smul (tendsto_const_nhds (x := Rg g)))
  simpa [neumannGroupGFScore_eq_baseline_add_groupGFScore] using
    hbase.add (tendsto_groupGFScore_neumann_zero Rg Pu Pg Puni Ku Kg Kuni α β g)

end MainTheorems

section SharpnessAndWitnesses

/-- **Simplex sharpness counterexample (`main.tex:438`)**:
Assuming only `0 < α, β < 1` without `α + β ≤ 1` (for instance `α = β = 4 / 5`) makes
`1 - α - β = -3 / 5 < 0`, so `groupSmoothnessObj` can be unbounded below for `lam > 5 / 3` even
when `Pu = 0`, `Pg = 1`, and `Puni = 1`. -/
theorem not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one (B : ℝ) :
    let Rg : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Pg : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Puni : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ s : Fin 1 → ℝ,
      groupSmoothnessObj Rg Pu Pg Puni (4 / 5 : ℝ) (4 / 5 : ℝ) 2 (0 : Fin 1) s < B := by
  dsimp only
  obtain ⟨s, hs⟩ := not_bddBelow_smoothnessObj_neg_one_fin1 (lam := 6 / 5) (by norm_num) ![1] B
  refine ⟨s, ?_⟩
  have heq :
      groupSmoothnessObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 (4 / 5 : ℝ) (4 / 5 : ℝ) 2 0 s =
        smoothnessObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (6 / 5 : ℝ) s := by
    simp only [groupSmoothnessObj_def, smoothnessObj_def, aggViewLaplacian_def,
      viewGraphLaplacian_def, sub_self, smul_zero, add_zero, sub_zero, dotProduct, mulVec,
      Fin.sum_univ_one, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, Matrix.cons_val_zero]
    ring
  rwa [heq]

/-- **Simplex sharpness counterexample on constructed graphs (`main.tex:438`)**:
Constructs a strictly positive-degree binary counterexample with $U = \mathrm{Fin}\,1$,
$I = \mathrm{Fin}\,1$, $G = \mathrm{Fin}\,3$, all-ones matrices $R_u, R_g, M$, Hadamard exponent
$s = 1$, $\alpha = \beta = 4 / 5$, and $\lambda = 40$. Every diagonal degree matrix
($D_{\mathcal{U}} = [4]$, $D_{\mathcal{I}_u} = I_4$, $D_{\mathcal{G}} = 2 I_3$,
$D_{\mathcal{I}_g} = 3 I_2$, $D_{\mathrm{uni}} = I_4$, $D_{\mathcal{I}_{\mathrm{uni}}} = [4]$)
is strictly positive, yielding $\bar{P}_u = [1 / 4]$, $\bar{P}_g = [1 / 2]$,
$\bar{P}_{\mathrm{uni}} = [1]$, $L_{\mathrm{agg}} = [-1 / 20]$, and unboundedness below of
`groupSmoothnessObj`. -/
theorem not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one_raw (B : ℝ) :
    let Ru : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Rg : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Pu := adjMemberItemSim Ru M 1
    let Pg := adjGroupItemSim Rg M 1
    let Puni := adjUnifiedItemSim Ru Rg 1
    ∃ v : Fin 1 → ℝ,
      groupSmoothnessObj Rg Pu Pg Puni (4 / 5 : ℝ) (4 / 5 : ℝ) 40 (0 : Fin 3) v < B := by
  dsimp only
  set Ru : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  set Rg : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  set M : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hrow_u : ∀ u : Fin 1, (augMemberInteraction Ru M).rowSum u = 4 := by
    intro u
    simp [Matrix.rowSum, Fintype.sum_sum_type, Ru, M]
    norm_num
  have hcol_u : ∀ k : Fin 1 ⊕ Fin 3, (augMemberInteraction Ru M).colSum k = 1 := by
    intro k
    rcases k with i | g <;> simp [Matrix.colSum, Ru, M]
  have hrow_g : ∀ g : Fin 3, (augGroupInteraction Rg M).rowSum g = 2 := by
    intro g
    simp [Matrix.rowSum, Fintype.sum_sum_type, Rg, M]
    norm_num
  have hcol_g : ∀ k : Fin 1 ⊕ Fin 1, (augGroupInteraction Rg M).colSum k = 3 := by
    intro k
    rcases k with i | u <;> simp [Matrix.colSum, Rg, M]
  have hrow_uni : ∀ k : Fin 3 ⊕ Fin 1, (unifiedInteraction Ru Rg).rowSum k = 1 := by
    intro k
    rcases k with g | u <;> simp [Matrix.rowSum, Ru, Rg]
  have hcol_uni : ∀ i : Fin 1, (unifiedInteraction Ru Rg).colSum i = 4 := by
    intro i
    simp [Matrix.colSum, Fintype.sum_sum_type, Ru, Rg]
    norm_num
  have hPu : adjMemberItemSim Ru M 1 = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [adjMemberItemSim_apply, augMemberItemSim_apply, augMemberFullSim_def,
      biNormGram_apply, biNormalize_apply, hrow_u, hcol_u, Ru, h4]
    norm_num
  have hPg : adjGroupItemSim Rg M 1 = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    have hsq6 : (Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹) =
        (1 / 6 : ℝ) := by
      calc
        (Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹)
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
                ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) := by ring
        _ = (2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num),
              ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        _ = 1 / 6 := by norm_num
    simp [adjGroupItemSim_apply, augGroupItemSim_apply, augGroupFullSim_def,
      biNormGram_apply, biNormalize_apply, hrow_g, hcol_g, Rg, hsq6]
    norm_num
  have hPuni : adjUnifiedItemSim Ru Rg 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [adjUnifiedItemSim_apply, unadjUnifiedItemSim_def, biNormGram_apply, biNormalize_apply,
      Fintype.sum_sum_type, hrow_uni, hcol_uni, Ru, Rg, h4]
    norm_num
  rw [hPu, hPg, hPuni]
  obtain ⟨v, hv⟩ := not_bddBelow_smoothnessObj_neg_one_fin1 (lam := 2) (by norm_num) ![1] B
  refine ⟨v, ?_⟩
  have heq :
      groupSmoothnessObj Rg (Matrix.of fun _ _ ↦ (1 / 4 : ℝ))
          (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) 1 (4 / 5 : ℝ) (4 / 5 : ℝ) 40 0 v =
        smoothnessObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (2 : ℝ) v := by
    simp only [groupSmoothnessObj_def, smoothnessObj_def, aggViewLaplacian_def,
      viewGraphLaplacian_def, sub_self, smul_zero, add_zero, dotProduct, mulVec,
      Fin.sum_univ_one, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Rg]
    ring
  rwa [heq]

open scoped Matrix.Norms.L2Operator in
/-- **End-to-end non-vacuity witness on `Fin 2`**:
Instantiates all hypotheses of `groupSmoothnessObj_isMin_and_unique` and
`groupGF_neumann_approx_minimizer` on non-trivial `2 × 2` interaction matrices `Ru, Rg, M` with
`s = 2`, `α = 1 / 4`, `β = 1 / 2`, and `lam = 1 / 10`. -/
theorem groupGF_endToEnd_fin2_witness :
    let Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
    let Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let Pu := adjMemberItemSimNat Ru M 2
    let Pg := adjGroupItemSimNat Rg M 2
    let Puni := adjUnifiedItemSimNat Ru Rg 2
    let sStar := groupSmoothnessMinimizer Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0
    (∀ s : Fin 2 → ℝ, groupSmoothnessObj Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0 sStar ≤
      groupSmoothnessObj Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0 s) ∧
      ‖WithLp.toLp 2
          (neumannGroupGFScore Rg Pu Pg Puni 2 2 2 (1 / 4) (1 / 2) (1 / 10) 0 - sStar)‖ ≤
        (2 * (1 / 10 : ℝ) ^ 2 +
          (1 - 1 / 4 - 1 / 2) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3 +
          (1 / 4) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3 +
          (1 / 2) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3) * ‖WithLp.toLp 2 (Rg 0)‖ := by
  dsimp only
  set Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  set Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hRu : ∀ u i, 0 ≤ Ru u i := fun u i ↦ by fin_cases u <;> fin_cases i <;> norm_num [Ru]
  have hRg : ∀ g i, 0 ≤ Rg g i := fun g i ↦ by fin_cases g <;> fin_cases i <;> norm_num [Rg]
  have hM : ∀ g u, 0 ≤ M g u := fun g u ↦ by fin_cases g <;> fin_cases u <;> norm_num [M]
  exact ⟨(groupSmoothnessObj_isMin_and_unique hRu hRg hM (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).1,
    groupGF_neumann_approx_minimizer hRu hRg hM (by norm_num) 2 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0⟩

open scoped Matrix.Norms.L2Operator in
/-- **End-to-end non-integer real-exponent witness on `Fin 2`**:
Instantiates `groupSmoothnessObj_isMin_and_unique_of_real` and
`groupGF_neumann_approx_minimizer_of_real` on `2 × 2` matrices `Ru, Rg, M` at `s = 3 / 2`. -/
theorem groupGF_real_endToEnd_fin2_witness :
    let Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
    let Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let Pu := adjMemberItemSim Ru M (3 / 2)
    let Pg := adjGroupItemSim Rg M (3 / 2)
    let Puni := adjUnifiedItemSim Ru Rg (3 / 2)
    let sStar := groupSmoothnessMinimizer Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0
    (∀ x : Fin 2 → ℝ, groupSmoothnessObj Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0 sStar ≤
      groupSmoothnessObj Rg Pu Pg Puni (1 / 4) (1 / 2) (1 / 10) 0 x) ∧
      ‖WithLp.toLp 2
          (neumannGroupGFScore Rg Pu Pg Puni 2 2 2 (1 / 4) (1 / 2) (1 / 10) 0 - sStar)‖ ≤
        (2 * (1 / 10 : ℝ) ^ 2 +
          (1 - 1 / 4 - 1 / 2) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3 +
          (1 / 4) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3 +
          (1 / 2) * ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 3) * ‖WithLp.toLp 2 (Rg 0)‖ := by
  dsimp only
  set Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  set Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hRu : ∀ u i, 0 ≤ Ru u i := fun u i ↦ by fin_cases u <;> fin_cases i <;> norm_num [Ru]
  have hRg : ∀ g i, 0 ≤ Rg g i := fun g i ↦ by fin_cases g <;> fin_cases i <;> norm_num [Rg]
  have hM : ∀ g u, 0 ≤ M g u := fun g u ↦ by fin_cases g <;> fin_cases u <;> norm_num [M]
  exact ⟨(groupSmoothnessObj_isMin_and_unique_of_real hRu hRg hM (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).1,
    groupGF_neumann_approx_minimizer_of_real hRu hRg hM (by norm_num) (by norm_num) 2 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0⟩

end SharpnessAndWitnesses

end SmoothnessRegularization

end Papers.arxiv_2502_09050
