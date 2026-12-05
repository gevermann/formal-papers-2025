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
   - Proves that for entrywise nonnegative $R_u, R_g, M \ge 0$, integer Hadamard exponent
     $s \ge 1$, simplex weights $0 < \alpha, \beta$ with $\alpha + \beta < 1$, and $\lambda > 0$,
     the Tikhonov objective
     $\|\mathbf{s} - \mathbf{r}_g\|_2^2 + \lambda \mathbf{s}^\top
     ((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}})\mathbf{s}$
     has a unique global minimizer
     $\mathbf{s}_g^* = \bigl(I + \lambda((1-\alpha-\beta)L_u + \alpha L_g
     + \beta L_{\mathrm{uni}})\bigr)^{-1}\mathbf{r}_g$.
   - Proves the quantitative $\ell^2$ approximation bound showing that under truncated Neumann
     polynomial coefficients $a_k = b_k = c_k = (1+\lambda)^{-1}(\lambda/(1+\lambda))^k$,
     the baseline-shifted multi-view polynomial filter approximates $\mathbf{s}_g^*$ within
     $\bigl(2\lambda^2 + (1-\alpha-\beta)(\lambda/(1+\lambda))^{K_u+1}
     + \alpha(\lambda/(1+\lambda))^{K_g+1}
     + \beta(\lambda/(1+\lambda))^{K_{\mathrm{uni}}+1}\bigr)\|\mathbf{r}_g\|_2$,
     and Eq. (11) coincides with that Neumann filter up to the uniform baseline
     $(1+\lambda)^{-1}\mathbf{r}_g$.
   - Formalizes the $\lambda = 0$ and $\lambda \to 0^+$ limit property, as well
     as concrete sharpness witnesses for the simplex condition $\alpha + \beta < 1$.

## Main declarations

- `Papers.arxiv_2502_09050.polyGraphFilter`,
  `Papers.arxiv_2502_09050.polyGraphFilter_quad_eq_spectralFilter`,
  `Papers.arxiv_2502_09050.multiViewPolyFilter`, `Papers.arxiv_2502_09050.groupGFScore`,
  `Papers.arxiv_2502_09050.neumannPolyCoeff`, `Papers.arxiv_2502_09050.neumannGroupGFScore`,
  `Papers.arxiv_2502_09050.neumannGroupGFScore_eq_baseline_add_groupGFScore`.
- `Papers.arxiv_2502_09050.viewGraphLaplacian`, `Papers.arxiv_2502_09050.aggViewLaplacian`,
  `Papers.arxiv_2502_09050.groupSmoothnessObj`,
  `Papers.arxiv_2502_09050.groupSmoothnessMinimizer`.
- `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique`,
  `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer`,
  `Papers.arxiv_2502_09050.groupSmoothnessMinimizer_zero_lam`,
  `Papers.arxiv_2502_09050.tendsto_groupSmoothnessMinimizer_zero`,
  `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one`,
  `Papers.arxiv_2502_09050.groupGF_endToEnd_fin2_witness`.

## Source correspondence

- `arXiv:2502.09050v1`:
  - Section 3.3 (Eqs. (10), (11), Theorem 1 / Eq. (12), and post-theorem discussion).
-/

@[expose] public section

namespace Papers.arxiv_2502_09050

open Matrix

/-! ### 1. Polynomial Graph Filters and Multi-View Aggregation (Section 3.3) -/

section PolynomialFilters

variable {I G : Type*} [Fintype I] [DecidableEq I]

/-- Polynomial graph filter $f(\bar{P}) = \sum_{k=1}^{K} a_k \bar{P}^k$ of maximum order `K`
with coefficient sequence `coeff : ℕ → ℝ`. -/
def polyGraphFilter (P : Matrix I I ℝ) (K : ℕ) (coeff : ℕ → ℝ) : Matrix I I ℝ :=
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
def multiViewPolyFilter (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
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
def groupGFScore (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ) (Ku Kg Kuni : ℕ)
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
noncomputable def neumannPolyCoeff (lam : ℝ) (k : ℕ) : ℝ :=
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
noncomputable def neumannGroupGFScore (Rg : Matrix G I ℝ) (Pu Pg Puni : Matrix I I ℝ)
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

end PolynomialFilters

/-! ### 2. Smoothness Regularization Objective and Theorem 1 (Section 3.3) -/

section SmoothnessRegularization

section LaplaciansAndObjectives

/-- Normalized graph Laplacian $L_* = I - \bar{P}_*$ associated with an adjusted item similarity
matrix `P : Matrix I I ℝ`. -/
def viewGraphLaplacian {I : Type*} [DecidableEq I] (P : Matrix I I ℝ) : Matrix I I ℝ :=
  1 - P

/-- Definitional expansion of `viewGraphLaplacian`. -/
theorem viewGraphLaplacian_def {I : Type*} [DecidableEq I] (P : Matrix I I ℝ) :
    viewGraphLaplacian P = 1 - P :=
  rfl

/-- Multi-view convexly aggregated graph Laplacian
$L_{\mathrm{agg}} = (1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$. -/
def aggViewLaplacian {I : Type*} [DecidableEq I] (Pu Pg Puni : Matrix I I ℝ)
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
def groupSmoothnessObj {I G : Type*} [Fintype I] [DecidableEq I]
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
noncomputable def groupSmoothnessMinimizer {I G : Type*} [Fintype I] [DecidableEq I]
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

/-- Positive semidefiniteness of the aggregated multi-view Laplacian
$(1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$ for nonnegative interaction
matrices `Ru, Rg, M`, natural Hadamard exponent `k ≥ 1`, and simplex weights `0 < α, β` with
`α + β < 1`. -/
theorem posSemidef_aggViewLaplacian {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ} {M : Matrix G U ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i) (hM : ∀ g u, 0 ≤ M g u)
    {k : ℕ} (hk : 1 ≤ k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (aggViewLaplacian (adjMemberItemSimNat Ru M k) (adjGroupItemSimNat Rg M k)
      (adjUnifiedItemSimNat Ru Rg k) α β).PosSemidef := by
  rw [aggViewLaplacian_eq_sum]
  refine posSemidef_sum_smul (viewWeights_nonneg hα hβ hαβ) fun m ↦ ?_
  fin_cases m
  · exact posSemidef_one_sub_adjMemberItemSimNat hRu hM hk
  · exact posSemidef_one_sub_adjGroupItemSimNat hRg hM hk
  · exact posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg hk

/-- Loewner upper bound $1 - L_{\mathrm{agg}} \succeq 0$ for the aggregated multi-view Laplacian
under the hypotheses of `posSemidef_aggViewLaplacian`. -/
theorem posSemidef_one_sub_aggViewLaplacian {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    {M : Matrix G U ℝ} (k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (1 - aggViewLaplacian (adjMemberItemSimNat Ru M k) (adjGroupItemSimNat Rg M k)
      (adjUnifiedItemSimNat Ru Rg k) α β).PosSemidef := by
  rw [aggViewLaplacian_eq_sum]
  refine posSemidef_one_sub_sum_smul (viewWeights_nonneg hα hβ hαβ) viewWeights_sum fun m ↦ ?_
  fin_cases m
  · simpa [viewSims] using posSemidef_adjMemberItemSimNat Ru M k
  · simpa [viewSims] using posSemidef_adjGroupItemSimNat Rg M k
  · simpa [viewSims] using posSemidef_adjUnifiedItemSimNat Ru Rg k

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
  dsimp only
  set Pu := adjMemberItemSimNat Ru M k
  set Pg := adjGroupItemSimNat Rg M k
  set Puni := adjUnifiedItemSimNat Ru Rg k
  let K : Fin 3 → ℕ := ![Ku, Kg, Kuni]
  have hP_psd : ∀ m : Fin 3, (viewSims Pu Pg Puni m).PosSemidef := by
    intro m
    fin_cases m
    · exact posSemidef_adjMemberItemSimNat Ru M k
    · exact posSemidef_adjGroupItemSimNat Rg M k
    · exact posSemidef_adjUnifiedItemSimNat Ru Rg k
  have h1P_psd : ∀ m : Fin 3, (1 - viewSims Pu Pg Puni m).PosSemidef := by
    intro m
    fin_cases m
    · exact posSemidef_one_sub_adjMemberItemSimNat hRu hM hk
    · exact posSemidef_one_sub_adjGroupItemSimNat hRg hM hk
    · exact posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg hk
  have hsym_u : Pu.IsSymm := (posSemidef_adjMemberItemSimNat Ru M k).isHermitian.isSymm
  have hsym_g : Pg.IsSymm := (posSemidef_adjGroupItemSimNat Rg M k).isHermitian.isSymm
  have hsym_uni : Puni.IsSymm := (posSemidef_adjUnifiedItemSimNat Ru Rg k).isHermitian.isSymm
  have hsym_pow : ∀ (P : Matrix I I ℝ), P.IsSymm → ∀ m : ℕ, (P ^ m).IsSymm := by
    intro P hP m
    induction m with
    | zero => simp [isSymm_one]
    | succ m ih =>
      rw [pow_succ, IsSymm, transpose_mul, ih.eq, hP.eq, ← pow_succ, pow_succ']
  have hsym_poly : ∀ (P : Matrix I I ℝ), P.IsSymm → ∀ N : ℕ,
      (neumannPolyNoConst P lam N).IsSymm := by
    intro P hP N
    rw [neumannPolyNoConst_def, IsSymm, transpose_smul, transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [transpose_smul, (hsym_pow P hP m).eq]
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
      rw [multiViewPolyFilter_def, polyGraphFilter_neumannPolyCoeff_eq_noConst,
        polyGraphFilter_neumannPolyCoeff_eq_noConst, polyGraphFilter_neumannPolyCoeff_eq_noConst]
      exact (((hsym_poly Pu hsym_u Ku).smul _).add ((hsym_poly Pg hsym_g Kg).smul _)).add
        ((hsym_poly Puni hsym_uni Kuni).smul _)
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

end SharpnessAndWitnesses

end SmoothnessRegularization

end Papers.arxiv_2502_09050
