module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2508_01973.SmoothAlternatives

/-!
# Score Projections, Order- and Subset-Selection Statistics, and Shifted Legendre CDF Basis

Parametric score projections, generalized score and penalized order/subset selection smooth test
statistics, and the shifted Legendre cumulative-distribution smooth basis (Sections 2 and 4.2 of
Xiangyu Zhang and Sara Algeri, *A New Class of Asymptotically Distribution-Free Smooth Tests*,
`arXiv:2508.01973`).

## Main declarations

- `Papers.arxiv_2508_01973.paramScoreVec`, `Papers.arxiv_2508_01973.gramMatrixL2`,
  `Papers.arxiv_2508_01973.fisherInfoMatrix`, `Papers.arxiv_2508_01973.orthonormalizeVec`,
  `Papers.arxiv_2508_01973.scoreResidualFun`: parametric score gradient, $L^2$ Gram/Fisher
  matrices, inverse-square-root whitening, square-root reconstruction, raw-score orthogonality, and
  score-residual covariance.
- `Papers.arxiv_2508_01973.genScoreSubsetStat`, `Papers.arxiv_2508_01973.genScoreStat`,
  `Papers.arxiv_2508_01973.unnormScoreSubsetStat`, `Papers.arxiv_2508_01973.unnormScoreStat`,
  `Papers.arxiv_2508_01973.orderSelectionStat`, `Papers.arxiv_2508_01973.nonemptySubsets`,
  `Papers.arxiv_2508_01973.subsetSelectionStat`: generalized score and penalized order/subset
  selection statistics, threshold equivalences, prefix-to-subset dominance, singleton reduction, and
  continuity.
- `Papers.arxiv_2508_01973.cdfLegendreBasis`: normalized shifted Legendre CDF smooth basis,
  closed forms of degrees $1$–$4$, and $L^2$ zero-mean and orthonormality under atomless Borel
  probability laws.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:2}`, `\eqref{eqn:tildeh}`: `paramScoreVec`, `paramScoreVec_def`, `gramMatrixL2`,
  `gramMatrixL2_def`, `gramMatrixL2_apply`, `fisherInfoMatrix`, `fisherInfoMatrix_def`,
  `fisherInfoMatrix_apply`, `isSymm_gramMatrixL2`, `gramMatrixL2_eq_gram_toLp`,
  `posSemidef_gramMatrixL2`, `posDef_gramMatrixL2_iff`, `orthonormalizeVec`,
  `orthonormalizeVec_def`, `memLp_orthonormalizeVec`, `integral_orthonormalizeVec_mul`,
  `orthonormal_toLp_orthonormalizeVec`, `integral_orthonormalizeVec_eq_zero`,
  `sum_covSqrt_mul_orthonormalizeVec`, `scoreResidualFun`, `scoreResidualFun_def`,
  `memLp_scoreResidualFun`, `integral_scoreResidualFun_mul_basis`,
  `integral_scoreResidualFun_orthonormalizeVec_mul_score`, `integral_scoreResidualFun_eq_zero`,
  `mem_zeroMeanL2_scoreResidualFun`, `integral_scoreResidualFun_mul_scoreResidualFun`,
  `integral_scoreResidualFun_mul_scoreResidualFun_orthonormal`,
  `integral_mul_funcEmpiricalProcess_scoreResidualFun`.
- `\eqref{eqn:gst}`, `\eqref{eqn:selection_criteria}`, `\eqref{eqn:non_norm}`,
  `\eqref{eqn:ordersel}`, `\eqref{eqn:selection_criteria_subset}`, `\eqref{eqn:subsetsel}`:
  `genScoreSubsetStat`, `genScoreSubsetStat_def`, `genScoreStat`, `genScoreStat_def`,
  `genScoreStat_zero`, `genScoreSubsetStat_one_eq_sum_sq`, `genScoreSubsetStat_nonneg`,
  `unnormScoreSubsetStat`, `unnormScoreSubsetStat_def`, `unnormScoreSubsetStat_empty`,
  `unnormScoreSubsetStat_nonneg`, `unnormScoreStat`, `unnormScoreStat_def`,
  `unnormScoreStat_zero`, `unnormScoreStat_eq_unnormScoreSubsetStat_range`, `orderSelectionStat`,
  `orderSelectionStat_def`, `orderSelectionStat_zero`,
  `exists_pos_selection_criterion_iff_lt_orderSelectionStat`,
  `exists_nonneg_selection_criterion_iff_le_orderSelectionStat`, `nonemptySubsets`,
  `mem_nonemptySubsets_iff`, `nonempty_nonemptySubsets_iff`, `subsetSelectionStat`,
  `subsetSelectionStat_def`, `subsetSelectionStat_zero`,
  `exists_pos_subset_criterion_iff_lt_subsetSelectionStat`,
  `exists_nonneg_subset_criterion_iff_le_subsetSelectionStat`,
  `orderSelectionStat_le_subsetSelectionStat`, `subsetSelectionStat_unnormScoreSubsetStat`,
  `continuous_orderSelectionStat_euclidean`, `continuous_subsetSelectionStat_euclidean`.
- `\eqref{eqn:legendre}`: `cdfLegendreBasis`, `cdfLegendreBasis_def`, `cdfLegendreBasis_zero`,
  `cdfLegendreBasis_one`, `cdfLegendreBasis_two`, `cdfLegendreBasis_three`,
  `memLp_cdfLegendreBasis`, `integral_cdfLegendreBasis_eq_zero`, `mem_zeroMeanL2_cdfLegendreBasis`,
  `integral_cdfLegendreBasis_mul`, `orthonormal_toLp_cdfLegendreBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Section 2: Score Function, Fisher Information, Whitening, and Score Residuals -/

section ScoreProjections
variable {𝒳 : Type*}

/-- Parametric score vector $u_\beta(x) = \nabla_\beta \log g_\beta(x)$ in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def paramScoreVec {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (x : 𝒳) : EuclideanSpace ℝ (Fin p) :=
  gradient (fun b ↦ Real.log (g b x)) β

lemma paramScoreVec_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (x : 𝒳) :
    paramScoreVec g β x = gradient (fun b ↦ Real.log (g b x)) β := rfl

variable [MeasurableSpace 𝒳] {p : ℕ} {μ : Measure 𝒳}

private lemma integrable_mul_of_memLp {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg

/-- The $L^2(\mu)$ Gram matrix $\Gamma_{ij} = \int u_i(x) u_j(x)\,\mathrm{d}\mu(x)$. -/
noncomputable def gramMatrixL2 {ι : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x, u i x * u j x ∂μ

lemma gramMatrixL2_def {ι : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) :
    gramMatrixL2 μ u = Matrix.of fun i j ↦ ∫ x, u i x * u j x ∂μ := rfl

@[simp, grind =] theorem gramMatrixL2_apply {ι : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) (i j : ι) :
    gramMatrixL2 μ u i j = ∫ x, u i x * u j x ∂μ := rfl

/-- Fisher information matrix $\Gamma_\beta = \langle u_\beta, u_\beta^\top \rangle_{G_\beta}$. -/
noncomputable def fisherInfoMatrix (g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (G : EuclideanSpace ℝ (Fin p) → Measure 𝒳) (β : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ := gramMatrixL2 (G β) (fun k x ↦ paramScoreVec g β x k)

lemma fisherInfoMatrix_def (g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (G : EuclideanSpace ℝ (Fin p) → Measure 𝒳) (β : EuclideanSpace ℝ (Fin p)) :
    fisherInfoMatrix g G β = gramMatrixL2 (G β) (fun k x ↦ paramScoreVec g β x k) := rfl

@[simp, grind =] theorem fisherInfoMatrix_apply (g : EuclideanSpace ℝ (Fin p) → 𝒳 → ℝ)
    (G : EuclideanSpace ℝ (Fin p) → Measure 𝒳) (β : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    fisherInfoMatrix g G β i j = ∫ x, paramScoreVec g β x i * paramScoreVec g β x j ∂(G β) := rfl

/-- Every $L^2(\mu)$ Gram matrix `gramMatrixL2 μ u` is symmetric. -/
theorem isSymm_gramMatrixL2 {ι : Type*} (μ : Measure 𝒳) (u : ι → 𝒳 → ℝ) :
    (gramMatrixL2 μ u).IsSymm := by ext i j; simp [mul_comm]

/-- Identification of `gramMatrixL2 μ u` with `Matrix.gram ℝ` of `(hu k).toLp (u k)`. -/
theorem gramMatrixL2_eq_gram_toLp {ι : Type*} {u : ι → 𝒳 → ℝ} (hu : ∀ k, MemLp (u k) 2 μ) :
    gramMatrixL2 μ u = Matrix.gram ℝ (fun k ↦ (hu k).toLp (u k)) := by
  ext i j; rw [gramMatrixL2_apply, Matrix.gram_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(hu i).coeFn_toLp, (hu j).coeFn_toLp] with x hxi hxj; simp [hxi, hxj, mul_comm]

/-- For finite $\iota$ and $u_k \in L^2(\mu)$, `gramMatrixL2 μ u` is positive semidefinite. -/
theorem posSemidef_gramMatrixL2 {ι : Type*} [Finite ι] {u : ι → 𝒳 → ℝ}
    (hu : ∀ k, MemLp (u k) 2 μ) : (gramMatrixL2 μ u).PosSemidef := by
  rw [gramMatrixL2_eq_gram_toLp hu]; exact Matrix.posSemidef_gram ℝ _

/-- For finite $\iota$ and $u_k \in L^2(\mu)$, `gramMatrixL2 μ u` is positive definite iff
`(hu k).toLp (u k)` are $\mathbb{R}$-linearly independent in $L^2(\mu)$. -/
theorem posDef_gramMatrixL2_iff {ι : Type*} [Finite ι] {u : ι → 𝒳 → ℝ} (hu : ∀ k, MemLp (u k) 2 μ) :
    (gramMatrixL2 μ u).PosDef ↔ LinearIndependent ℝ (fun k ↦ (hu k).toLp (u k)) := by
  rw [gramMatrixL2_eq_gram_toLp hu]; exact Matrix.posDef_gram_iff_linearIndependent

/-- Principal inverse-square-root orthonormalization $b = \Gamma^{-1/2} u$ of a $p$-tuple $u$. -/
noncomputable def orthonormalizeVec (μ : Measure 𝒳) (u : Fin p → 𝒳 → ℝ) (k : Fin p) (x : 𝒳) : ℝ :=
  ∑ l : Fin p, Matrix.posDefInvSqrt (gramMatrixL2 μ u) k l * u l x

lemma orthonormalizeVec_def (μ : Measure 𝒳) (u : Fin p → 𝒳 → ℝ) (k : Fin p) (x : 𝒳) :
    orthonormalizeVec μ u k x = ∑ l : Fin p, (gramMatrixL2 μ u).posDefInvSqrt k l * u l x := rfl

/-- If each $u_\ell \in L^2(\mu)$, then `orthonormalizeVec μ u k` belongs to $L^2(\mu)$. -/
theorem memLp_orthonormalizeVec {u : Fin p → 𝒳 → ℝ} (hu : ∀ k, MemLp (u k) 2 μ) (k : Fin p) :
    MemLp (orthonormalizeVec μ u k) 2 μ := memLp_finsetSum Finset.univ fun l _ ↦ (hu l).const_mul _

/-- When `gramMatrixL2 μ u` is positive definite and $u_\ell \in L^2(\mu)$, the whitened tuple
`orthonormalizeVec μ u` is $L^2(\mu)$-orthonormal. -/
theorem integral_orthonormalizeVec_mul {u : Fin p → 𝒳 → ℝ} (hpos : (gramMatrixL2 μ u).PosDef)
    (hu : ∀ k, MemLp (u k) 2 μ) (k l : Fin p) :
    ∫ x, orthonormalizeVec μ u k x * orthonormalizeVec μ u l x ∂μ = if k = l then 1 else 0 := by
  set Γ : Matrix (Fin p) (Fin p) ℝ := gramMatrixL2 μ u
  set W : Matrix (Fin p) (Fin p) ℝ := Matrix.posDefInvSqrt Γ
  have hexp : (fun x ↦ orthonormalizeVec μ u k x * orthonormalizeVec μ u l x) =
      fun x ↦ ∑ i : Fin p, ∑ j : Fin p, (W k i * W l j) * (u i x * u j x) := by
    ext x; rw [orthonormalizeVec_def, orthonormalizeVec_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [W, Γ]; ring
  have hint_ij (i j : Fin p) : Integrable (fun x ↦ (W k i * W l j) * (u i x * u j x)) μ :=
    (integrable_mul_of_memLp (hu i) (hu j)).const_mul (W k i * W l j)
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hinner (i : Fin p) : ∫ x, (∑ j : Fin p, W k i * W l j * (u i x * u j x)) ∂μ =
      ∑ j : Fin p, W k i * Γ i j * W j l := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : W l j = W j l := Matrix.IsSymm.apply hpos.isSymm_posDefInvSqrt j l
    rw [integral_const_mul, hsymm]; dsimp only [Γ]; rw [gramMatrixL2_apply]; ring
  simp_rw [hinner]
  have hmat : (W * Γ * W) k l = ∑ i : Fin p, ∑ j : Fin p, W k i * Γ i j * W j l := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hWΓW : W * Γ * W = 1 := by
    calc W * Γ * W
      _ = W * (Matrix.covSqrt Γ * Matrix.covSqrt Γ) * W := by rw [hpos.posSemidef.covSqrt_mul_self]
      _ = (W * Matrix.covSqrt Γ) * (Matrix.covSqrt Γ * W) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hpos.posDefInvSqrt_mul_covSqrt, hpos.covSqrt_mul_posDefInvSqrt, mul_one]
  rw [← hmat, hWΓW, Matrix.one_apply]

/-- Hilbert-space `Orthonormal ℝ` packaging of `orthonormalizeVec μ u` in `Lp ℝ 2 μ`. -/
theorem orthonormal_toLp_orthonormalizeVec {u : Fin p → 𝒳 → ℝ} (hpos : (gramMatrixL2 μ u).PosDef)
    (hu : ∀ k, MemLp (u k) 2 μ) :
    Orthonormal ℝ (fun k ↦ (memLp_orthonormalizeVec hu k).toLp (orthonormalizeVec μ u k)) := by
  rw [← Matrix.gram_eq_one_iff_orthonormal, ← gramMatrixL2_eq_gram_toLp]
  ext k l; rw [gramMatrixL2_apply, integral_orthonormalizeVec_mul hpos hu k l, Matrix.one_apply]

/-- Zero-mean preservation under `orthonormalizeVec` for $L^1(\mu)$ zero-mean functions. -/
theorem integral_orthonormalizeVec_eq_zero {u : Fin p → 𝒳 → ℝ} (hu_int : ∀ k, Integrable (u k) μ)
    (hu_zero : ∀ k, ∫ x, u k x ∂μ = 0) (k : Fin p) : ∫ x, orthonormalizeVec μ u k x ∂μ = 0 := by
  simp_rw [orthonormalizeVec_def]
  rw [integral_finsetSum Finset.univ fun l _ ↦ (hu_int l).const_mul _]
  simp [integral_const_mul, hu_zero]

/-- Pointwise reconstruction $u_k(x) = \sum_{\ell=0}^{p-1} (\Gamma^{1/2})_{k\ell}\,b_\ell(x)$ when
`gramMatrixL2 μ u` is positive definite. -/
theorem sum_covSqrt_mul_orthonormalizeVec {u : Fin p → 𝒳 → ℝ} (hpos : (gramMatrixL2 μ u).PosDef)
    (k : Fin p) (x : 𝒳) :
    (∑ l : Fin p, Matrix.covSqrt (gramMatrixL2 μ u) k l * orthonormalizeVec μ u l x) = u k x := by
  simp_rw [orthonormalizeVec_def, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, hpos.covSqrt_mul_posDefInvSqrt, Matrix.one_apply]
  simp

/-- Orthogonal residual $\widetilde{h} = h - \sum_{k=0}^{p-1} \langle h, b_k \rangle_\mu b_k$
after projecting out $b$. -/
noncomputable def scoreResidualFun (μ : Measure 𝒳) (b : Fin p → 𝒳 → ℝ) (h : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  h x - ∑ k : Fin p, (∫ z, h z * b k z ∂μ) * b k x

lemma scoreResidualFun_def (μ : Measure 𝒳) (b : Fin p → 𝒳 → ℝ) (h : 𝒳 → ℝ) (x : 𝒳) :
    scoreResidualFun μ b h x = h x - ∑ k : Fin p, (∫ z, h z * b k z ∂μ) * b k x := rfl

/-- If $h \in L^2(\mu)$ and every $b_k \in L^2(\mu)$, `scoreResidualFun μ b h` is in $L^2(\mu)$. -/
theorem memLp_scoreResidualFun {b : Fin p → 𝒳 → ℝ} {h : 𝒳 → ℝ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hh : MemLp h 2 μ) : MemLp (scoreResidualFun μ b h) 2 μ :=
  hh.sub (memLp_finsetSum Finset.univ fun k _ ↦ (hb k).const_mul _)

/-- Orthogonality of `scoreResidualFun μ b h` to each $L^2(\mu)$-orthonormal basis element $b_k$. -/
theorem integral_scoreResidualFun_mul_basis {b : Fin p → 𝒳 → ℝ} {h : 𝒳 → ℝ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hb_ortho : ∀ k l, ∫ x, b k x * b l x ∂μ = if k = l then 1 else 0)
    (hh : MemLp h 2 μ) (k : Fin p) : ∫ x, scoreResidualFun μ b h x * b k x ∂μ = 0 := by
  have hexp : (fun x ↦ scoreResidualFun μ b h x * b k x) =
      fun x ↦ h x * b k x - ∑ l : Fin p, (∫ z, h z * b l z ∂μ) * (b l x * b k x) := by
    ext x; rw [scoreResidualFun_def, sub_mul, Finset.sum_mul]; simp_rw [mul_assoc]
  have hint_lk (l : Fin p) : Integrable (fun x ↦ (∫ z, h z * b l z ∂μ) * (b l x * b k x)) μ :=
    (integrable_mul_of_memLp (hb l) (hb k)).const_mul _
  rw [hexp, integral_sub (integrable_mul_of_memLp hh (hb k))
    (integrable_finsetSum Finset.univ fun l _ ↦ hint_lk l),
    integral_finsetSum Finset.univ fun l _ ↦ hint_lk l]
  simp_rw [integral_const_mul, hb_ortho]; simp

/-- Orthogonality of `scoreResidualFun μ (orthonormalizeVec μ u) h` to every raw score coordinate
$u_k$ when `gramMatrixL2 μ u` is positive definite. -/
theorem integral_scoreResidualFun_orthonormalizeVec_mul_score {u : Fin p → 𝒳 → ℝ}
    (hpos : (gramMatrixL2 μ u).PosDef) (hu : ∀ k, MemLp (u k) 2 μ) {h : 𝒳 → ℝ} (hh : MemLp h 2 μ)
    (k : Fin p) : ∫ x, scoreResidualFun μ (orthonormalizeVec μ u) h x * u k x ∂μ = 0 := by
  set b := orthonormalizeVec μ u; set res := scoreResidualFun μ b h
  have hb : ∀ l, MemLp (b l) 2 μ := memLp_orthonormalizeVec hu
  have hres : MemLp res 2 μ := memLp_scoreResidualFun hb hh
  let c : Fin p → ℝ := fun l ↦ (gramMatrixL2 μ u).covSqrt k l
  have hexp : (fun x ↦ res x * u k x) = fun x ↦ ∑ l : Fin p, c l * (res x * b l x) := by
    ext x; rw [← sum_covSqrt_mul_orthonormalizeVec hpos k x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [b, c]; ring
  have hint_l (l : Fin p) : Integrable (fun x ↦ c l * (res x * b l x)) μ :=
    (integrable_mul_of_memLp hres (hb l)).const_mul (c l)
  have horth_l (l : Fin p) : ∫ x, res x * b l x ∂μ = 0 :=
    integral_scoreResidualFun_mul_basis hb (integral_orthonormalizeVec_mul hpos hu) hh l
  rw [hexp, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
  simp_rw [integral_const_mul, horth_l, mul_zero, Finset.sum_const_zero]

/-- Zero-mean preservation of `scoreResidualFun` for $L^1(\mu)$ zero-mean inputs. -/
theorem integral_scoreResidualFun_eq_zero {b : Fin p → 𝒳 → ℝ} {h : 𝒳 → ℝ}
    (hb_int : ∀ k, Integrable (b k) μ) (hh_int : Integrable h μ)
    (hb_zero : ∀ k, ∫ x, b k x ∂μ = 0) (hh_zero : ∫ x, h x ∂μ = 0) :
    ∫ x, scoreResidualFun μ b h x ∂μ = 0 := by
  simp_rw [scoreResidualFun_def]
  rw [integral_sub hh_int (integrable_finsetSum Finset.univ fun k _ ↦ (hb_int k).const_mul _),
    hh_zero, integral_finsetSum Finset.univ fun k _ ↦ (hb_int k).const_mul _]
  simp [integral_const_mul, hb_zero]

/-- Membership of the $L^2$ class of `scoreResidualFun μ b h` in `MeasureTheory.zeroMeanL2 μ`
under a finite measure $\mu$ when $h$ and every $b_k$ have zero $\mu$-integral. -/
theorem mem_zeroMeanL2_scoreResidualFun [IsFiniteMeasure μ] {b : Fin p → 𝒳 → ℝ} {h : 𝒳 → ℝ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hh : MemLp h 2 μ) (hb_zero : ∀ k, ∫ x, b k x ∂μ = 0)
    (hh_zero : ∫ x, h x ∂μ = 0) :
    (memLp_scoreResidualFun hb hh).toLp (scoreResidualFun μ b h) ∈ zeroMeanL2 μ := by
  rw [mem_zeroMeanL2_iff, integral_congr_ae (memLp_scoreResidualFun hb hh).coeFn_toLp]
  exact integral_scoreResidualFun_eq_zero (fun k ↦ (hb k).integrable one_le_two)
    (hh.integrable one_le_two) hb_zero hh_zero

/-- General $L^2(\mu)$ inner-product identity for orthogonal score residuals. -/
theorem integral_scoreResidualFun_mul_scoreResidualFun {b : Fin p → 𝒳 → ℝ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hb_ortho : ∀ k l, ∫ x, b k x * b l x ∂μ = if k = l then 1 else 0)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ) :
    ∫ x, scoreResidualFun μ b h₁ x * scoreResidualFun μ b h₂ x ∂μ =
      (∫ x, h₁ x * h₂ x ∂μ) - ∑ k : Fin p, (∫ z, b k z * h₁ z ∂μ) * (∫ z, b k z * h₂ z ∂μ) := by
  set r₁ := scoreResidualFun μ b h₁; have hr₁ : MemLp r₁ 2 μ := memLp_scoreResidualFun hb hh₁
  have hsplit₁ : (fun x ↦ r₁ x * scoreResidualFun μ b h₂ x) =
      fun x ↦ r₁ x * h₂ x - ∑ k : Fin p, (∫ z, h₂ z * b k z ∂μ) * (r₁ x * b k x) := by
    ext x; rw [scoreResidualFun_def, mul_sub, Finset.mul_sum]
    exact congrArg (r₁ x * h₂ x - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hint₁ (k : Fin p) : Integrable (fun x ↦ (∫ z, h₂ z * b k z ∂μ) * (r₁ x * b k x)) μ :=
    (integrable_mul_of_memLp hr₁ (hb k)).const_mul _
  have hr₁_orth (k : Fin p) : ∫ x, r₁ x * b k x ∂μ = 0 :=
    integral_scoreResidualFun_mul_basis hb hb_ortho hh₁ k
  rw [hsplit₁, integral_sub (integrable_mul_of_memLp hr₁ hh₂)
    (integrable_finsetSum Finset.univ fun k _ ↦ hint₁ k),
    integral_finsetSum Finset.univ fun k _ ↦ hint₁ k]
  simp_rw [integral_const_mul, hr₁_orth, mul_zero, Finset.sum_const_zero, sub_zero]
  have hsplit₂ : (fun x ↦ r₁ x * h₂ x) =
      fun x ↦ h₁ x * h₂ x - ∑ k : Fin p, (∫ z, h₁ z * b k z ∂μ) * (b k x * h₂ x) := by
    ext x; dsimp only [r₁]; rw [scoreResidualFun_def, sub_mul, Finset.sum_mul]; simp_rw [mul_assoc]
  have hint₂ (k : Fin p) : Integrable (fun x ↦ (∫ z, h₁ z * b k z ∂μ) * (b k x * h₂ x)) μ :=
    (integrable_mul_of_memLp (hb k) hh₂).const_mul _
  rw [hsplit₂, integral_sub (integrable_mul_of_memLp hh₁ hh₂)
    (integrable_finsetSum Finset.univ fun k _ ↦ hint₂ k),
    integral_finsetSum Finset.univ fun k _ ↦ hint₂ k]
  refine congrArg ((∫ x, h₁ x * h₂ x ∂μ) - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_const_mul]
  exact congrArg (· * ∫ x, b k x * h₂ x ∂μ) (integral_congr_ae (ae_of_all μ fun _ ↦ mul_comm _ _))

/-- Score-residual inner-product matrix formula for $L^2(\mu)$-orthonormal `{h i}` and `{b k}`. -/
theorem integral_scoreResidualFun_mul_scoreResidualFun_orthonormal {ι : Type*} [DecidableEq ι]
    {b : Fin p → 𝒳 → ℝ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hb_ortho : ∀ k l, ∫ x, b k x * b l x ∂μ = if k = l then 1 else 0) {h : ι → 𝒳 → ℝ}
    (hh : ∀ i, MemLp (h i) 2 μ) (hh_ortho : ∀ i j, ∫ x, h i x * h j x ∂μ = if i = j then 1 else 0)
    (i j : ι) : ∫ x, scoreResidualFun μ b (h i) x * scoreResidualFun μ b (h j) x ∂μ =
      (if i = j then 1 else 0) - ∑ k, (∫ z, b k z * h i z ∂μ) * (∫ z, b k z * h j z ∂μ) := by
  rw [integral_scoreResidualFun_mul_scoreResidualFun hb hb_ortho (hh i) (hh j), hh_ortho i j]

/-- Exact finite-sample covariance matrix $(\Sigma_m)_{ij} = \mathbb{E}_P[v_{\mu,n}(\widetilde{h}_i)
v_{\mu,n}(\widetilde{h}_j)]$ of the empirical process at score residuals ($n \ge 1$). -/
theorem integral_mul_funcEmpiricalProcess_scoreResidualFun {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} (hX : ∀ r, HasLaw (X r) μ P) (hindep : Pairwise fun r s ↦ X r ⟂ᵢ[P] X s)
    {n : ℕ} (hn : 1 ≤ n) {b : Fin p → 𝒳 → ℝ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hb_ortho : ∀ k l, ∫ x, b k x * b l x ∂μ = if k = l then 1 else 0)
    (hb_zero : ∀ k, ∫ x, b k x ∂μ = 0) {h : ι → 𝒳 → ℝ} (hh : ∀ i, MemLp (h i) 2 μ)
    (hh_ortho : ∀ i j, ∫ x, h i x * h j x ∂μ = if i = j then 1 else 0)
    (hh_zero : ∀ i, ∫ x, h i x ∂μ = 0) (i j : ι) :
    ∫ ω, funcEmpiricalProcess X μ n (scoreResidualFun μ b (h i)) ω *
        funcEmpiricalProcess X μ n (scoreResidualFun μ b (h j)) ω ∂P =
      (if i = j then 1 else 0) - ∑ k, (∫ z, b k z * h i z ∂μ) * (∫ z, b k z * h j z ∂μ) := by
  have : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp inferInstance
  have hr_zero : ∫ x, scoreResidualFun μ b (h i) x ∂μ = 0 :=
    integral_scoreResidualFun_eq_zero (fun k ↦ (hb k).integrable one_le_two)
      ((hh i).integrable one_le_two) hb_zero (hh_zero i)
  rw [integral_mul_funcEmpiricalProcess_of_integral_eq_zero hX hindep hn
      (memLp_scoreResidualFun hb (hh i)) (memLp_scoreResidualFun hb (hh j)) (Or.inl hr_zero),
    integral_scoreResidualFun_mul_scoreResidualFun_orthonormal hb hb_ortho hh hh_ortho i j]

end ScoreProjections

/-! ### Section 2: Generalized Score, Order-Selection, and Subset-Selection Test Statistics -/

section SelectionStatistics

/-- The generalized score test statistic $\sum_{i, j \in \iota} v_i (S^{-1})_{ij} v_j$. -/
noncomputable def genScoreSubsetStat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (S : Matrix ι ι ℝ) : ℝ := ∑ i : ι, ∑ j : ι, v i * S⁻¹ i j * v j

lemma genScoreSubsetStat_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (S : Matrix ι ι ℝ) :
    genScoreSubsetStat v S = ∑ i : ι, ∑ j : ι, v i * S⁻¹ i j * v j := rfl

/-- Prefix generalized score test statistic $\widehat{S}_{m, n}$ on `Fin m`. -/
noncomputable def genScoreStat (m : ℕ) (v : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  genScoreSubsetStat v S

lemma genScoreStat_def (m : ℕ) (v : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    genScoreStat m v S = genScoreSubsetStat v S := rfl

@[simp, grind =] theorem genScoreStat_zero (v : Fin 0 → ℝ) (S : Matrix (Fin 0) (Fin 0) ℝ) :
    genScoreStat 0 v S = 0 := by simp [genScoreStat_def, genScoreSubsetStat_def]

/-- At the identity covariance matrix $S = I$, `genScoreSubsetStat` reduces to $\sum_{i} v_i^2$. -/
@[simp] theorem genScoreSubsetStat_one_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) : genScoreSubsetStat v (1 : Matrix ι ι ℝ) = ∑ i : ι, (v i) ^ 2 := by
  rw [genScoreSubsetStat_def, inv_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)]) (by simp)]
  simp [sq]

/-- For any positive-definite covariance matrix $S$, `genScoreSubsetStat v S` is nonnegative. -/
theorem genScoreSubsetStat_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 ≤ genScoreSubsetStat v S := by
  have hdot : genScoreSubsetStat v S = star v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    simp only [genScoreSubsetStat_def, dotProduct, mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, mul_assoc]
  rw [hdot]; exact hS.inv.posSemidef.dotProduct_mulVec_nonneg v

/-- Unnormalized score subset statistic $\sum_{j \in B} v_j^2$ over $B \subseteq \mathbb{N}$. -/
def unnormScoreSubsetStat (B : Finset ℕ) (v : ℕ → ℝ) : ℝ := ∑ j ∈ B, (v j) ^ 2

lemma unnormScoreSubsetStat_def (B : Finset ℕ) (v : ℕ → ℝ) :
    unnormScoreSubsetStat B v = ∑ j ∈ B, (v j) ^ 2 := rfl

@[simp, grind =] theorem unnormScoreSubsetStat_empty (v : ℕ → ℝ) :
    unnormScoreSubsetStat ∅ v = 0 := by simp [unnormScoreSubsetStat_def]

/-- Nonnegativity of `unnormScoreSubsetStat`. -/
theorem unnormScoreSubsetStat_nonneg (B : Finset ℕ) (v : ℕ → ℝ) :
    0 ≤ unnormScoreSubsetStat B v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Unnormalized prefix score statistic $\sum_{j=0}^{m-1} v_j^2$. -/
def unnormScoreStat (m : ℕ) (v : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range m, (v j) ^ 2

lemma unnormScoreStat_def (m : ℕ) (v : ℕ → ℝ) :
    unnormScoreStat m v = ∑ j ∈ Finset.range m, (v j) ^ 2 := rfl

@[simp, grind =] theorem unnormScoreStat_zero (v : ℕ → ℝ) : unnormScoreStat 0 v = 0 := by
  simp [unnormScoreStat_def]

/-- Prefix identification `unnormScoreStat m v = unnormScoreSubsetStat (Finset.range m) v`. -/
theorem unnormScoreStat_eq_unnormScoreSubsetStat_range (m : ℕ) (v : ℕ → ℝ) :
    unnormScoreStat m v = unnormScoreSubsetStat (Finset.range m) v := rfl

private lemma exists_pos_sub_iff_lt_sup'_div {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f w : α → ℝ) (hw : ∀ a ∈ s, 0 < w a) (C : ℝ) :
    (∃ a ∈ s, 0 < f a - C * w a) ↔ C < s.sup' hs (fun a ↦ f a / w a) := by
  rw [Finset.lt_sup'_iff]
  exact exists_congr fun a ↦ and_congr_right fun ha ↦ by rw [lt_div_iff₀ (hw a ha), sub_pos]

private lemma exists_nonneg_sub_iff_le_sup'_div {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f w : α → ℝ) (hw : ∀ a ∈ s, 0 < w a) (C : ℝ) :
    (∃ a ∈ s, 0 ≤ f a - C * w a) ↔ C ≤ s.sup' hs (fun a ↦ f a / w a) := by
  constructor
  · rintro ⟨a, ha, hcrit⟩
    exact ((le_div_iff₀ (hw a ha)).mpr (sub_nonneg.mp hcrit)).trans
      (Finset.le_sup' (fun b ↦ f b / w b) ha)
  · intro hle
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun b ↦ f b / w b)
    exact ⟨a, ha, sub_nonneg.mpr ((le_div_iff₀ (hw a ha)).mp (hsup ▸ hle))⟩

/-- Order-selection smooth test statistic $\widehat{T}_n = \max_{1 \le m \le M} S_m / m$
($0$ when $M = 0$). -/
noncomputable def orderSelectionStat (M : ℕ) (S : ℕ → ℝ) : ℝ :=
  if hM : 1 ≤ M then (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (fun m ↦ S m / (m : ℝ))
  else 0

lemma orderSelectionStat_def (M : ℕ) (S : ℕ → ℝ) : orderSelectionStat M S =
    if hM : 1 ≤ M then (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (fun m ↦ S m / (m : ℝ))
    else 0 := rfl

@[simp, grind =] theorem orderSelectionStat_zero (S : ℕ → ℝ) : orderSelectionStat 0 S = 0 := by
  simp [orderSelectionStat_def]

/-- Strict threshold equivalence between $S_m - C m > 0$ ($1 \le m \le M$) and
$C < \mathrm{orderSelectionStat}\,M\,S$ when $1 \le M$. -/
theorem exists_pos_selection_criterion_iff_lt_orderSelectionStat {M : ℕ} (hM : 1 ≤ M) (S : ℕ → ℝ)
    (C : ℝ) : (∃ m ∈ Finset.Icc 1 M, 0 < S m - C * (m : ℝ)) ↔ C < orderSelectionStat M S := by
  rw [orderSelectionStat_def]; simp only [hM, ↓reduceDIte]
  exact exists_pos_sub_iff_lt_sup'_div _ S _
    (fun m hm ↦ Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1) C

/-- Non-strict threshold equivalence between $S_m - C m \ge 0$ ($1 \le m \le M$) and
$C \le \mathrm{orderSelectionStat}\,M\,S$ when $1 \le M$. -/
theorem exists_nonneg_selection_criterion_iff_le_orderSelectionStat {M : ℕ} (hM : 1 ≤ M) (S : ℕ → ℝ)
    (C : ℝ) : (∃ m ∈ Finset.Icc 1 M, 0 ≤ S m - C * (m : ℝ)) ↔ C ≤ orderSelectionStat M S := by
  rw [orderSelectionStat_def]; simp only [hM, ↓reduceDIte]
  exact exists_nonneg_sub_iff_le_sup'_div _ S _
    (fun m hm ↦ Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1) C

/-- The finite collection of nonempty index subsets $B \subseteq \{0, \dots, M - 1\}$. -/
def nonemptySubsets (M : ℕ) : Finset (Finset ℕ) :=
  (Finset.range M).powerset.filter (fun B ↦ B.Nonempty)

@[simp, grind =] theorem mem_nonemptySubsets_iff {M : ℕ} {B : Finset ℕ} :
    B ∈ nonemptySubsets M ↔ B ⊆ Finset.range M ∧ B.Nonempty := by simp [nonemptySubsets]

/-- `nonemptySubsets M` is nonempty if and only if $1 \le M$. -/
theorem nonempty_nonemptySubsets_iff {M : ℕ} : (nonemptySubsets M).Nonempty ↔ 1 ≤ M := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hM ↦ ⟨{0}, mem_nonemptySubsets_iff.mpr
    ⟨by rw [Finset.singleton_subset_iff, Finset.mem_range]; omega, Finset.singleton_nonempty 0⟩⟩⟩
  obtain ⟨hsub, ⟨j, hj⟩⟩ := mem_nonemptySubsets_iff.mp hB
  have := Finset.mem_range.mp (hsub hj); omega

/-- Subset-selection smooth test statistic $\widetilde{T}_n = \max_{\emptyset \ne B} S_B / |B|$
($0$ when $M = 0$). -/
noncomputable def subsetSelectionStat (M : ℕ) (S_sub : Finset ℕ → ℝ) : ℝ :=
  if hne : (nonemptySubsets M).Nonempty then
    (nonemptySubsets M).sup' hne (fun B ↦ S_sub B / (B.card : ℝ)) else 0

lemma subsetSelectionStat_def (M : ℕ) (S_sub : Finset ℕ → ℝ) : subsetSelectionStat M S_sub =
    if hne : (nonemptySubsets M).Nonempty then
      (nonemptySubsets M).sup' hne (fun B ↦ S_sub B / (B.card : ℝ)) else 0 := rfl

@[simp, grind =] theorem subsetSelectionStat_zero (S_sub : Finset ℕ → ℝ) :
    subsetSelectionStat 0 S_sub = 0 := by
  have hne : ¬ (nonemptySubsets 0).Nonempty := by simp [nonempty_nonemptySubsets_iff]
  simp [subsetSelectionStat_def, hne]

/-- Strict threshold equivalence for `subsetSelectionStat` when $1 \le M$. -/
theorem exists_pos_subset_criterion_iff_lt_subsetSelectionStat {M : ℕ} (hM : 1 ≤ M)
    (S_sub : Finset ℕ → ℝ) (C : ℝ) :
    (∃ B ⊆ Finset.range M, B.Nonempty ∧ 0 < S_sub B - C * (B.card : ℝ)) ↔
      C < subsetSelectionStat M S_sub := by
  have hne : (nonemptySubsets M).Nonempty := nonempty_nonemptySubsets_iff.mpr hM
  rw [subsetSelectionStat_def]; simp only [hne, ↓reduceDIte]
  rw [← exists_pos_sub_iff_lt_sup'_div hne S_sub _
    (fun B hB ↦ Nat.cast_pos.mpr (mem_nonemptySubsets_iff.mp hB).2.card_pos) C]
  simp [mem_nonemptySubsets_iff, and_assoc]

/-- Non-strict threshold equivalence for `subsetSelectionStat` when $1 \le M$. -/
theorem exists_nonneg_subset_criterion_iff_le_subsetSelectionStat {M : ℕ} (hM : 1 ≤ M)
    (S_sub : Finset ℕ → ℝ) (C : ℝ) :
    (∃ B ⊆ Finset.range M, B.Nonempty ∧ 0 ≤ S_sub B - C * (B.card : ℝ)) ↔
      C ≤ subsetSelectionStat M S_sub := by
  have hne : (nonemptySubsets M).Nonempty := nonempty_nonemptySubsets_iff.mpr hM
  rw [subsetSelectionStat_def]; simp only [hne, ↓reduceDIte]
  rw [← exists_nonneg_sub_iff_le_sup'_div hne S_sub _
    (fun B hB ↦ Nat.cast_pos.mpr (mem_nonemptySubsets_iff.mp hB).2.card_pos) C]
  simp [mem_nonemptySubsets_iff, and_assoc]

/-- Prefix-to-subset dominance: `orderSelectionStat` along prefixes never exceeds
`subsetSelectionStat`. -/
theorem orderSelectionStat_le_subsetSelectionStat (M : ℕ) (S_sub : Finset ℕ → ℝ) :
    orderSelectionStat M (fun m ↦ S_sub (Finset.range m)) ≤ subsetSelectionStat M S_sub := by
  by_cases hM : 1 ≤ M
  · have hne : (nonemptySubsets M).Nonempty := nonempty_nonemptySubsets_iff.mpr hM
    rw [orderSelectionStat_def, subsetSelectionStat_def]; simp only [hM, hne, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hmem : Finset.range m ∈ nonemptySubsets M := mem_nonemptySubsets_iff.mpr
      ⟨Finset.range_mono hmM, Finset.nonempty_range_iff.mpr (by omega)⟩
    have h := Finset.le_sup' (fun B : Finset ℕ ↦ S_sub B / (B.card : ℝ)) hmem
    rwa [Finset.card_range] at h
  · obtain rfl : M = 0 := by omega
    simp

/-- For the additive unnormalized score statistic $S_B = \sum_{j \in B} v_j^2$ ($1 \le M$), the
subset-selection maximum collapses to $\max_{0 \le j < M} v_j^2$. -/
theorem subsetSelectionStat_unnormScoreSubsetStat {M : ℕ} (hM : 1 ≤ M) (v : ℕ → ℝ) :
    subsetSelectionStat M (fun B ↦ unnormScoreSubsetStat B v) =
      (Finset.range M).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ (v j) ^ 2) := by
  have hne : (nonemptySubsets M).Nonempty := nonempty_nonemptySubsets_iff.mpr hM
  rw [subsetSelectionStat_def]; simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le _ _ fun B hB ↦ ?_) (Finset.sup'_le _ _ fun j hj ↦ ?_)
  · obtain ⟨hsub, hBne⟩ := mem_nonemptySubsets_iff.mp hB
    rw [div_le_iff₀ (Nat.cast_pos.mpr hBne.card_pos), unnormScoreSubsetStat_def]
    exact (Finset.sum_le_sum fun j hj ↦ Finset.le_sup' (fun i ↦ (v i) ^ 2) (hsub hj)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  · have hmem : ({j} : Finset ℕ) ∈ nonemptySubsets M := mem_nonemptySubsets_iff.mpr
      ⟨Finset.singleton_subset_iff.mpr hj, Finset.singleton_nonempty j⟩
    have h := Finset.le_sup' (fun B : Finset ℕ ↦ unnormScoreSubsetStat B v / (B.card : ℝ)) hmem
    rwa [unnormScoreSubsetStat_def, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
      div_one] at h

private lemma continuous_weighted_sq_sum_euclidean {M : ℕ} (p : Fin M → Prop) [DecidablePred p]
    (d : ℝ) : Continuous (fun w : EuclideanSpace ℝ (Fin M) ↦
      (∑ j : Fin M, if p j then (w j) ^ 2 else 0) / d) := by
  refine Continuous.div_const (continuous_finsetSum Finset.univ fun j _ ↦ ?_) d
  by_cases hp : p j <;> simp only [hp, ↓reduceIte]
  · exact (EuclideanSpace.proj j).continuous.pow 2
  · exact continuous_const

/-- Continuity of the unnormalized order-selection functional on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_orderSelectionStat_euclidean (M : ℕ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin M) ↦
      orderSelectionStat M (fun m ↦ ∑ j : Fin M, if j.val < m then (w j) ^ 2 else 0)) := by
  by_cases hM : 1 ≤ M
  · have hfn : (fun w : EuclideanSpace ℝ (Fin M) ↦
        orderSelectionStat M (fun m ↦ ∑ j : Fin M, if j.val < m then (w j) ^ 2 else 0)) =
      fun w ↦ (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
        (fun m ↦ (∑ j : Fin M, if j.val < m then (w j) ^ 2 else 0) / (m : ℝ)) := by
      ext w; simp [orderSelectionStat_def, hM]
    rw [hfn]
    exact Continuous.finset_sup'_apply _ fun m _ ↦
      continuous_weighted_sq_sum_euclidean (fun j ↦ j.val < m) (m : ℝ)
  · obtain rfl : M = 0 := by omega
    simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ))

/-- Continuity of the unnormalized subset-selection functional on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_subsetSelectionStat_euclidean (M : ℕ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin M) ↦
      subsetSelectionStat M (fun B ↦ ∑ j : Fin M, if j.val ∈ B then (w j) ^ 2 else 0)) := by
  by_cases hM : 1 ≤ M
  · have hne : (nonemptySubsets M).Nonempty := nonempty_nonemptySubsets_iff.mpr hM
    have hfn : (fun w : EuclideanSpace ℝ (Fin M) ↦
        subsetSelectionStat M (fun B ↦ ∑ j : Fin M, if j.val ∈ B then (w j) ^ 2 else 0)) =
      fun w ↦ (nonemptySubsets M).sup' hne
        (fun B ↦ (∑ j : Fin M, if j.val ∈ B then (w j) ^ 2 else 0) / (B.card : ℝ)) := by
      ext w; simp [subsetSelectionStat_def, hne]
    rw [hfn]
    exact Continuous.finset_sup'_apply _ fun B _ ↦
      continuous_weighted_sq_sum_euclidean (fun j ↦ j.val ∈ B) (B.card : ℝ)
  · obtain rfl : M = 0 := by omega
    simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ))

end SelectionStatistics

/-! ### Section 4.2: Shifted Legendre CDF Smooth Basis on $\mathbb{R}$ -/

section LegendreCdfBasis
variable (μ : Measure ℝ)

/-- The $(j + 1)$-th normalized shifted Legendre CDF smooth basis function
$h_{j+1, \mu}(x) = \varphi_{j+1}(F_\mu(x))$ on $\mathbb{R}$. -/
noncomputable def cdfLegendreBasis (j : ℕ) (x : ℝ) : ℝ :=
  Polynomial.shiftedLegendreOrthonormal (j + 1) (ProbabilityTheory.cdf μ x)

lemma cdfLegendreBasis_def (j : ℕ) (x : ℝ) :
    cdfLegendreBasis μ j x =
      Polynomial.shiftedLegendreOrthonormal (j + 1) (ProbabilityTheory.cdf μ x) := rfl

private lemma shiftedLegendreOrthonormal_eq_aeval_shiftedLegendre (m : ℕ) (u : ℝ) :
    Polynomial.shiftedLegendreOrthonormal m u = Real.sqrt (2 * (m : ℝ) + 1) *
      ((-1 : ℝ) ^ m * Polynomial.aeval u (Polynomial.shiftedLegendre m)) := by
  rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_eval,
    show (1 - (2 * u - 1)) / 2 = 1 - u by ring, Polynomial.shiftedLegendre_eval_symm m (1 - u),
    sub_sub_cancel]

private lemma shiftedLegendre_three : Polynomial.shiftedLegendre 3 =
    1 - 12 * Polynomial.X + 30 * Polynomial.X ^ 2 - 20 * Polynomial.X ^ 3 := by
  have hc : Nat.choose 3 2 = 3 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 5 3 = 10 ∧
      Nat.choose 6 3 = 20 := by decide
  rcases hc with ⟨hc2, hc31, hc32, hc33⟩
  simp only [Polynomial.shiftedLegendre, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    hc2, hc31, hc32, hc33, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]; ring

private lemma shiftedLegendre_four : Polynomial.shiftedLegendre 4 =
    1 - 20 * Polynomial.X + 90 * Polynomial.X ^ 2 - 140 * Polynomial.X ^ 3 +
      70 * Polynomial.X ^ 4 := by
  have hc : Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 5 4 = 5 ∧ Nat.choose 6 4 = 15 ∧
      Nat.choose 7 4 = 35 ∧ Nat.choose 8 4 = 70 := by decide
  rcases hc with ⟨hc2, hc3, hc41, hc42, hc43, hc44⟩
  simp only [Polynomial.shiftedLegendre, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    hc2, hc3, hc41, hc42, hc43, hc44, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]; ring

/-- Closed-form degree-$1$ shifted Legendre CDF basis: $\sqrt{12}\,(F_\mu(x) - 1/2)$. -/
theorem cdfLegendreBasis_zero (x : ℝ) :
    cdfLegendreBasis μ 0 x = Real.sqrt 12 * (ProbabilityTheory.cdf μ x - 1 / 2) := by
  rw [cdfLegendreBasis_def, zero_add, shiftedLegendreOrthonormal_eq_aeval_shiftedLegendre,
    Polynomial.aeval_shiftedLegendre_one, show Real.sqrt 12 = 2 * Real.sqrt 3 by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]]; norm_num; ring

/-- Degree-$2$ shifted Legendre CDF basis: $\sqrt{5}\,(6 F_\mu(x)^2 - 6 F_\mu(x) + 1)$. -/
theorem cdfLegendreBasis_one (x : ℝ) : cdfLegendreBasis μ 1 x =
    Real.sqrt 5 * (6 * (ProbabilityTheory.cdf μ x) ^ 2 - 6 * ProbabilityTheory.cdf μ x + 1) := by
  rw [cdfLegendreBasis_def, show 1 + 1 = 2 by rfl,
    shiftedLegendreOrthonormal_eq_aeval_shiftedLegendre, Polynomial.aeval_shiftedLegendre_two]
  norm_num; ring

/-- Degree-$3$ shifted Legendre CDF basis:
$\sqrt{7}\,(20 F_\mu(x)^3 - 30 F_\mu(x)^2 + 12 F_\mu(x) - 1)$. -/
theorem cdfLegendreBasis_two (x : ℝ) : cdfLegendreBasis μ 2 x =
    Real.sqrt 7 * (20 * (ProbabilityTheory.cdf μ x) ^ 3 -
      30 * (ProbabilityTheory.cdf μ x) ^ 2 + 12 * ProbabilityTheory.cdf μ x - 1) := by
  rw [cdfLegendreBasis_def, show 2 + 1 = 3 by rfl,
    shiftedLegendreOrthonormal_eq_aeval_shiftedLegendre, shiftedLegendre_three]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  norm_num; ring

/-- Degree-$4$ shifted Legendre CDF basis:
$3\,(70 F_\mu(x)^4 - 140 F_\mu(x)^3 + 90 F_\mu(x)^2 - 20 F_\mu(x) + 1)$. -/
theorem cdfLegendreBasis_three (x : ℝ) : cdfLegendreBasis μ 3 x =
    3 * (70 * (ProbabilityTheory.cdf μ x) ^ 4 - 140 * (ProbabilityTheory.cdf μ x) ^ 3 +
      90 * (ProbabilityTheory.cdf μ x) ^ 2 - 20 * ProbabilityTheory.cdf μ x + 1) := by
  have hsqrt9 : Real.sqrt (2 * ((4 : ℕ) : ℝ) + 1) = 3 := by
    rw [show (2 * ((4 : ℕ) : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [cdfLegendreBasis_def, show 3 + 1 = 4 by rfl,
    shiftedLegendreOrthonormal_eq_aeval_shiftedLegendre, hsqrt9, shiftedLegendre_four]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  norm_num; ring

/-- For any finite Borel measure $\mu$ on $\mathbb{R}$, `cdfLegendreBasis μ j` is in $L^2(\mu)$. -/
theorem memLp_cdfLegendreBasis [IsFiniteMeasure μ] (j : ℕ) : MemLp (cdfLegendreBasis μ j) 2 μ := by
  have hmeas : Measurable (cdfLegendreBasis μ j) :=
    (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).measurable.comp
      (ProbabilityTheory.monotone_cdf μ).measurable
  refine MemLp.of_bound hmeas.aestronglyMeasurable (Real.sqrt (2 * ((j + 1 : ℕ) : ℝ) + 1))
    (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs, cdfLegendreBasis_def]
  exact Polynomial.abs_shiftedLegendreOrthonormal_le (j + 1)
    ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩

private lemma integral_comp_cdf_eq_intervalIntegral [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ x, ψ (ProbabilityTheory.cdf μ x) ∂μ = ∫ u in (0 : ℝ)..1, ψ u := by
  rw [← integral_map (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
      hψ.aestronglyMeasurable,
    Measure.cdf_map_eq_volume_restrict μ, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Under any atomless Borel probability measure $\mu$ on $\mathbb{R}$, `cdfLegendreBasis μ j`
has zero mean. -/
theorem integral_cdfLegendreBasis_eq_zero [IsProbabilityMeasure μ] [NullSingletonClass μ] (j : ℕ) :
    ∫ x, cdfLegendreBasis μ j x ∂μ = 0 := by
  let φ : ℝ → ℝ := fun u ↦
    Polynomial.shiftedLegendreOrthonormal (j + 1) u * Polynomial.shiftedLegendreOrthonormal 0 u
  have hcomp : (fun x ↦ cdfLegendreBasis μ j x) = fun x ↦ φ (ProbabilityTheory.cdf μ x) := by
    ext x; simp [φ, cdfLegendreBasis_def]
  have hφ_cont : Continuous φ := (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).mul
    (Polynomial.continuous_shiftedLegendreOrthonormal 0)
  rw [hcomp, integral_comp_cdf_eq_intervalIntegral μ hφ_cont]
  simpa [φ] using Polynomial.integral_shiftedLegendreOrthonormal_mul (j + 1) 0

/-- Membership of `cdfLegendreBasis μ j` in `MeasureTheory.zeroMeanL2 μ` for atomless $\mu$. -/
theorem mem_zeroMeanL2_cdfLegendreBasis [IsProbabilityMeasure μ] [NullSingletonClass μ] (j : ℕ) :
    (memLp_cdfLegendreBasis μ j).toLp (cdfLegendreBasis μ j) ∈ zeroMeanL2 μ := by
  rw [mem_zeroMeanL2_iff, integral_congr_ae (memLp_cdfLegendreBasis μ j).coeFn_toLp]
  exact integral_cdfLegendreBasis_eq_zero μ j

/-- Under any atomless Borel probability measure $\mu$ on $\mathbb{R}$, `cdfLegendreBasis μ` is
$L^2(\mu)$-orthonormal. -/
theorem integral_cdfLegendreBasis_mul [IsProbabilityMeasure μ] [NullSingletonClass μ] (i j : ℕ) :
    ∫ x, cdfLegendreBasis μ i x * cdfLegendreBasis μ j x ∂μ = if i = j then 1 else 0 := by
  let ψ : ℝ → ℝ := fun u ↦ Polynomial.shiftedLegendreOrthonormal (i + 1) u *
    Polynomial.shiftedLegendreOrthonormal (j + 1) u
  have hcomp : (fun x ↦ cdfLegendreBasis μ i x * cdfLegendreBasis μ j x) =
      fun x ↦ ψ (ProbabilityTheory.cdf μ x) := rfl
  have hψ_cont : Continuous ψ := (Polynomial.continuous_shiftedLegendreOrthonormal (i + 1)).mul
    (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1))
  rw [hcomp, integral_comp_cdf_eq_intervalIntegral μ hψ_cont]
  simpa [ψ, Nat.add_right_cancel_iff] using
    Polynomial.integral_shiftedLegendreOrthonormal_mul (i + 1) (j + 1)

/-- `Orthonormal ℝ` packaging of `cdfLegendreBasis μ` in `Lp ℝ 2 μ` for atomless $\mu$. -/
theorem orthonormal_toLp_cdfLegendreBasis [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Orthonormal ℝ (fun j : ℕ ↦ (memLp_cdfLegendreBasis μ j).toLp (cdfLegendreBasis μ j)) := by
  rw [← Matrix.gram_eq_one_iff_orthonormal, ← gramMatrixL2_eq_gram_toLp]
  ext i j; rw [gramMatrixL2_apply, integral_cdfLegendreBasis_mul μ i j, Matrix.one_apply]

end LegendreCdfBasis

end Papers.arxiv_2508_01973
