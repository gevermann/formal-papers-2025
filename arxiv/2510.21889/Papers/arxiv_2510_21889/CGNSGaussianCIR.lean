module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_21889.BackwardCIR
public import Papers.arxiv_2510_21889.CGNSOnlineSmoother
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# CGNS Gaussian Signal–Dispersion Decomposition and Discrete CIR Lengths

Formalization of Appendix G.2 (`sec:Tool_Forward_CIR`, Eqs. (34)–(38)) and Appendix G.3
(`sec:Tool_Backward_CIR`, Eqs. (39)–(44)), together with the multivariate Gaussian mean and
covariance identities from Theorem 3 (`thm:onlinesmoother`), proved directly on
`ProbabilityTheory.multivariateGaussian`.

## Main declarations

* `Papers.arxiv_2510_21889.gaussianPosterior`,
  `Papers.arxiv_2510_21889.integral_id_gaussianPosterior`,
  `Papers.arxiv_2510_21889.covMatrix_gaussianPosterior`,
  `Papers.arxiv_2510_21889.cgnsSignalPart`,
  `Papers.arxiv_2510_21889.cgnsDispersionPart`,
  `Papers.arxiv_2510_21889.aciMetric_gaussianPosterior_eq`,
  `Papers.arxiv_2510_21889.covRatioMatrix`,
  `Papers.arxiv_2510_21889.aciMetric_onlineSmoother_oneStep_eq`: multivariate Gaussian posterior
  moments, signal–dispersion relative-entropy decomposition, and one-step online smoother KL
  identity.
* `Papers.arxiv_2510_21889.gridL1Norm`, `Papers.arxiv_2510_21889.gridLInfNorm`,
  `Papers.arxiv_2510_21889.cgnsSubjForwardCirLen`,
  `Papers.arxiv_2510_21889.cgnsApproxObjForwardCirLen`,
  `Papers.arxiv_2510_21889.cgnsApproxObjForwardCirLen_mem_Icc`,
  `Papers.arxiv_2510_21889.cgnsSubjBackwardCirLen`,
  `Papers.arxiv_2510_21889.cgnsApproxObjBackwardCirLen`,
  `Papers.arxiv_2510_21889.cgnsApproxObjBackwardCirLen_mem_Icc`: discrete grid norms and CGNS
  forward/backward CIR length bounds.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Appendix G.1, Theorem 3:
    posterior Gaussian mean and covariance identities.
  - Appendix G.2, Eqs. (34)–(38).
  - Appendix G.3, Eqs. (39)–(44).

## Formalization Notes

None in this module.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_21889

/-! ### 1. Gaussian Posterior Moments and KL Signal–Dispersion Decomposition
(Appendix G.1 Theorem 3; Appendix G.2 Eq. (35); Appendix G.3 Eqs. (40)–(41)) -/

section GaussianDecomposition

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Canonical multivariate Gaussian posterior `ProbabilityMeasure (EuclideanSpace ℝ l)` with mean
`μ : l → ℝ` and covariance `R : Matrix l l ℝ`. -/
noncomputable def gaussianPosterior (μ : l → ℝ) (R : Matrix l l ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ l) :=
  (multivariateGaussian (WithLp.toLp 2 μ) R).toProbabilityMeasure

/-- The expectation of the state vector under `gaussianPosterior μ R` equals `WithLp.toLp 2 μ`. -/
theorem integral_id_gaussianPosterior (μ : l → ℝ) (R : Matrix l l ℝ) :
    ∫ y, y ∂(gaussianPosterior μ R : Measure (EuclideanSpace ℝ l)) = WithLp.toLp 2 μ := by
  rw [gaussianPosterior, Measure.coe_toProbabilityMeasure]
  exact ProbabilityTheory.integral_id_multivariateGaussian

/-- When `R` is positive semidefinite, the covariance matrix of `gaussianPosterior μ R` equals
`R`. -/
theorem covMatrix_gaussianPosterior (μ : l → ℝ) {R : Matrix l l ℝ} (hR : R.PosSemidef) :
    TauCeti.covMatrix (gaussianPosterior μ R : Measure (EuclideanSpace ℝ l)) = R := by
  rw [gaussianPosterior, Measure.coe_toProbabilityMeasure]
  exact TauCeti.Probability.covMatrix_multivariateGaussian (WithLp.toLp 2 μ) hR

/-- Signal component $\frac{1}{2}(\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2)^\mathtt{T}
\mathbf{R}_2^{-1}(\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2)$ of the Gaussian relative entropy. -/
noncomputable def cgnsSignalPart (μ₁ μ₂ : l → ℝ) (R₂ : Matrix l l ℝ) : ℝ :=
  2⁻¹ * ((μ₁ - μ₂) ⬝ᵥ R₂⁻¹ *ᵥ (μ₁ - μ₂))

/-- Dispersion (half Burg / log-det divergence) component $\frac{1}{2}(\mathrm{tr}(\mathbf{R}_1
\mathbf{R}_2^{-1}) - l - \log\det(\mathbf{R}_1 \mathbf{R}_2^{-1}))$. -/
noncomputable def cgnsDispersionPart (R₁ R₂ : Matrix l l ℝ) : ℝ :=
  2⁻¹ * ((R₁ * R₂⁻¹).trace - (Fintype.card l : ℝ) - Real.log (R₁ * R₂⁻¹).det)

/-- Signal–dispersion decomposition of `aciMetric` for nondegenerate multivariate Gaussian
posteriors. -/
theorem aciMetric_gaussianPosterior_eq {μ₁ μ₂ : l → ℝ} {R₁ R₂ : Matrix l l ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    aciMetric (gaussianPosterior μ₁ R₁) (gaussianPosterior μ₂ R₂) =
      cgnsSignalPart μ₁ μ₂ R₂ + cgnsDispersionPart R₁ R₂ := by
  rw [aciMetric_def, aciDivergence_def, gaussianPosterior, gaussianPosterior,
    Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    toReal_klDiv_multivariateGaussian (WithLp.toLp 2 μ₁) (WithLp.toLp 2 μ₂) hR₁ hR₂]
  have hinner : ⟪WithLp.toLp 2 μ₂ - WithLp.toLp 2 μ₁,
      R₂⁻¹.toEuclideanLin (WithLp.toLp 2 μ₂ - WithLp.toLp 2 μ₁)⟫ =
      (μ₁ - μ₂) ⬝ᵥ R₂⁻¹ *ᵥ (μ₁ - μ₂) := by
    have hneg : WithLp.toLp 2 μ₂ - WithLp.toLp 2 μ₁ = -(WithLp.toLp 2 μ₁ - WithLp.toLp 2 μ₂) := by
      abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have hsub : WithLp.toLp 2 μ₁ - WithLp.toLp 2 μ₂ = WithLp.toLp 2 (μ₁ - μ₂) := rfl
    rw [hsub, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct_comm]
  have htrace : (R₂⁻¹ * R₁).trace = (R₁ * R₂⁻¹).trace := Matrix.trace_mul_comm _ _
  have hdet : Real.log (R₂.det / R₁.det) = -Real.log (R₁ * R₂⁻¹).det := by
    have hpos₁ : 0 < R₁.det := hR₁.det_pos
    have hpos₂ : 0 < R₂.det := hR₂.det_pos
    have hdet_prod : (R₁ * R₂⁻¹).det = R₁.det / R₂.det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]
    rw [hdet_prod, Real.log_div hpos₂.ne' hpos₁.ne', Real.log_div hpos₁.ne' hpos₂.ne']
    ring
  rw [hinner, htrace, hdet, cgnsSignalPart, cgnsDispersionPart]
  ring

/-- Nonnegativity of the Gaussian signal component when `R₂` is positive definite. -/
theorem cgnsSignalPart_nonneg {μ₁ μ₂ : l → ℝ} {R₂ : Matrix l l ℝ} (hR₂ : R₂.PosDef) :
    0 ≤ cgnsSignalPart μ₁ μ₂ R₂ := by
  have h0 := aciMetric_nonneg (gaussianPosterior μ₁ R₂) (gaussianPosterior μ₂ R₂)
  rw [aciMetric_gaussianPosterior_eq hR₂ hR₂] at h0
  have hdisp : cgnsDispersionPart R₂ R₂ = 0 := by
    have hmul : R₂ * R₂⁻¹ = 1 :=
      Matrix.mul_nonsing_inv R₂ (isUnit_iff_ne_zero.mpr hR₂.det_pos.ne')
    simp [cgnsDispersionPart, hmul]
  linarith

/-- Nonnegativity of the Gaussian dispersion (Burg log-det) component for positive-definite
covariances `R₁` and `R₂`. -/
theorem cgnsDispersionPart_nonneg {R₁ R₂ : Matrix l l ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    0 ≤ cgnsDispersionPart R₁ R₂ := by
  have h0 := aciMetric_nonneg (gaussianPosterior (0 : l → ℝ) R₁) (gaussianPosterior 0 R₂)
  rw [aciMetric_gaussianPosterior_eq hR₁ hR₂] at h0
  have hsig : cgnsSignalPart (0 : l → ℝ) 0 R₂ = 0 := by simp [cgnsSignalPart]
  linarith

/-- Covariance ratio matrix $\mathbf{Q}^{j,N} :=
(\mathbf{R}_{\mathrm{s}}^{j, N-1} + \mathbf{D}^{j, N-2}
(\mathbf{R}_{\mathrm{s}}^{N-1,N} - \mathbf{R}_{\mathrm{f}}^{N-1})
(\mathbf{D}^{j, N-2})^\mathtt{T}) (\mathbf{R}_{\mathrm{s}}^{j, N-1})^{-1}$. -/
noncomputable def covRatioMatrix (RsPrev D RsOneStep RfPrev : Matrix l l ℝ) : Matrix l l ℝ :=
  (RsPrev + D * (RsOneStep - RfPrev) * Dᵀ) * RsPrev⁻¹

/-- Equivalent additive form $\mathbf{Q}^{j, N} = \mathbf{I} + \mathbf{D}^{j, N-2}
(\mathbf{R}_{\mathrm{s}}^{N-1,N} - \mathbf{R}_{\mathrm{f}}^{N-1})
(\mathbf{D}^{j, N-2})^\mathtt{T} (\mathbf{R}_{\mathrm{s}}^{j, N-1})^{-1}$
when $\mathbf{R}_{\mathrm{s}}^{j, N-1}$ is positive definite. -/
theorem covRatioMatrix_eq_one_add {RsPrev : Matrix l l ℝ} (hPrev : RsPrev.PosDef)
    (D RsOneStep RfPrev : Matrix l l ℝ) :
    covRatioMatrix RsPrev D RsOneStep RfPrev =
      1 + (D * (RsOneStep - RfPrev) * Dᵀ) * RsPrev⁻¹ := by
  have hmul : RsPrev * RsPrev⁻¹ = 1 :=
    Matrix.mul_nonsing_inv RsPrev (isUnit_iff_ne_zero.mpr hPrev.det_pos.ne')
  rw [covRatioMatrix, Matrix.add_mul, hmul]

/-- Substituting the online smoother one-step update at horizon $N$ expresses the Gaussian
information gain $\mathcal{P}^j_T$ via the propagation product $\mathbf{D}^{j, N-2}$ and covariance
ratio $\mathbf{Q}^{j, N}$. -/
theorem aciMetric_onlineSmoother_oneStep_eq
    {μsN μsPrev μsOneStep μfPrev : l → ℝ} {RsN RsPrev RsOneStep RfPrev D : Matrix l l ℝ}
    (hRsN : RsN.PosDef) (hRsPrev : RsPrev.PosDef)
    (hμ : μsN = μsPrev + D *ᵥ (μsOneStep - μfPrev))
    (hR : RsN = RsPrev + D * (RsOneStep - RfPrev) * Dᵀ) :
    aciMetric (gaussianPosterior μsN RsN) (gaussianPosterior μsPrev RsPrev) =
      2⁻¹ * ((μsOneStep - μfPrev) ⬝ᵥ (Dᵀ * RsPrev⁻¹ * D) *ᵥ (μsOneStep - μfPrev)) +
      2⁻¹ * ((covRatioMatrix RsPrev D RsOneStep RfPrev).trace - (Fintype.card l : ℝ) -
        Real.log (covRatioMatrix RsPrev D RsOneStep RfPrev).det) := by
  rw [aciMetric_gaussianPosterior_eq hRsN hRsPrev, cgnsSignalPart, cgnsDispersionPart, hμ, hR]
  have hdiff : μsPrev + D *ᵥ (μsOneStep - μfPrev) - μsPrev = D *ᵥ (μsOneStep - μfPrev) := by
    ext i; simp
  rw [hdiff]
  have hquad : (D *ᵥ (μsOneStep - μfPrev)) ⬝ᵥ RsPrev⁻¹ *ᵥ (D *ᵥ (μsOneStep - μfPrev)) =
      (μsOneStep - μfPrev) ⬝ᵥ (Dᵀ * RsPrev⁻¹ * D) *ᵥ (μsOneStep - μfPrev) := by
    calc (D *ᵥ (μsOneStep - μfPrev)) ⬝ᵥ RsPrev⁻¹ *ᵥ (D *ᵥ (μsOneStep - μfPrev))
        = ((μsOneStep - μfPrev) ᵥ* Dᵀ) ⬝ᵥ RsPrev⁻¹ *ᵥ (D *ᵥ (μsOneStep - μfPrev)) := by
            rw [← Matrix.vecMul_transpose]
      _ = (μsOneStep - μfPrev) ⬝ᵥ (Dᵀ *ᵥ (RsPrev⁻¹ *ᵥ (D *ᵥ (μsOneStep - μfPrev)))) :=
            (Matrix.dotProduct_mulVec (μsOneStep - μfPrev) Dᵀ _).symm
      _ = (μsOneStep - μfPrev) ⬝ᵥ (Dᵀ * RsPrev⁻¹ * D) *ᵥ (μsOneStep - μfPrev) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad]
  rfl

end GaussianDecomposition

/-! ### 2. Discrete Grid Norms and CGNS Forward/Backward CIR Lengths
(Appendix G.2 Eqs. (36)–(38); Appendix G.3 Eqs. (42)–(44)) -/

section DiscreteCIR

/-- Discrete $L^1$ norm $\|g\|_{L^1(\{a, \dots, b\})} := \Delta t \sum_{n=a}^b |g(n)|$ on a
uniform grid of mesh size `dt`. -/
def gridL1Norm (dt : ℝ) (a b : ℕ) (g : ℕ → ℝ) : ℝ :=
  dt * ∑ n ∈ Finset.Icc a b, |g n|

/-- Discrete $L^\infty$ norm $\|g\|_{L^\infty(\{a, \dots, b\})} := \max_{n \in \{a, \dots, b\}}
|g(n)|$ (returning `0` when `b < a`). -/
def gridLInfNorm (a b : ℕ) (g : ℕ → ℝ) : ℝ :=
  if h : a ≤ b then (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr h) (fun n ↦ |g n|) else 0

/-- Nonnegativity of the discrete $L^1$ grid norm when `0 ≤ dt`. -/
theorem gridL1Norm_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (a b : ℕ) (g : ℕ → ℝ) :
    0 ≤ gridL1Norm dt a b g :=
  mul_nonneg hdt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Nonnegativity of the discrete $L^\infty$ grid norm. -/
theorem gridLInfNorm_nonneg (a b : ℕ) (g : ℕ → ℝ) : 0 ≤ gridLInfNorm a b g := by
  rw [gridLInfNorm]
  split_ifs with h
  · obtain ⟨m, hm⟩ := Finset.nonempty_Icc.mpr h
    exact (abs_nonneg (g m)).trans (Finset.le_sup' (fun n ↦ |g n|) hm)
  · exact le_rfl

/-- Pointwise domination `|g n| ≤ gridLInfNorm a b g` for `n ∈ Finset.Icc a b`. -/
theorem abs_le_gridLInfNorm {a b n : ℕ} {g : ℕ → ℝ} (hn : n ∈ Finset.Icc a b) :
    |g n| ≤ gridLInfNorm a b g := by
  have hab : a ≤ b := (Finset.mem_Icc.mp hn).1.trans (Finset.mem_Icc.mp hn).2
  rw [gridLInfNorm, dite_eq_left hab]
  exact Finset.le_sup' (fun m ↦ |g m|) hn

/-- General discrete $L^1$–$L^\infty$ bound over `Finset.Icc a b`. -/
theorem gridL1Norm_le_card_mul_gridLInfNorm {dt : ℝ} (hdt : 0 ≤ dt) {a b : ℕ} (hab : a ≤ b)
    (g : ℕ → ℝ) :
    gridL1Norm dt a b g ≤ ((b - a + 1 : ℕ) : ℝ) * dt * gridLInfNorm a b g := by
  have hsum : ∑ n ∈ Finset.Icc a b, |g n| ≤ ((b - a + 1 : ℕ) : ℝ) * gridLInfNorm a b g := by
    calc ∑ n ∈ Finset.Icc a b, |g n|
        ≤ ∑ _n ∈ Finset.Icc a b, gridLInfNorm a b g :=
          Finset.sum_le_sum fun n hn ↦ abs_le_gridLInfNorm hn
      _ = ((Finset.Icc a b).card : ℝ) * gridLInfNorm a b g := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((b - a + 1 : ℕ) : ℝ) * gridLInfNorm a b g := by
          rw [Nat.card_Icc]
          have hsub : b + 1 - a = b - a + 1 := by omega
          rw [hsub]
  rw [gridL1Norm]
  nlinarith [mul_le_mul_of_nonneg_left hsum hdt]

/-- Sharpened discrete $L^1$–$L^\infty$ bound with `(b - a)` terms when `g b = 0`. -/
theorem gridL1Norm_le_diff_mul_gridLInfNorm_of_right_zero {dt : ℝ} (hdt : 0 ≤ dt) {a b : ℕ}
    (hab : a ≤ b) {g : ℕ → ℝ} (hb0 : g b = 0) :
    gridL1Norm dt a b g ≤ ((b - a : ℕ) : ℝ) * dt * gridLInfNorm a b g := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [gridL1Norm, hb0]
  · have hsplit : Finset.Icc a b = insert b (Finset.Ico a b) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hb_notMem : b ∉ Finset.Ico a b := by simp
    have hsum : ∑ n ∈ Finset.Icc a b, |g n| ≤ ((b - a : ℕ) : ℝ) * gridLInfNorm a b g := by
      rw [hsplit, Finset.sum_insert hb_notMem, hb0, abs_zero, zero_add]
      calc ∑ n ∈ Finset.Ico a b, |g n|
          ≤ ∑ _n ∈ Finset.Ico a b, gridLInfNorm a b g := by
            refine Finset.sum_le_sum fun n hn ↦ abs_le_gridLInfNorm ?_
            simp only [Finset.mem_Ico] at hn
            exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.le⟩
        _ = ((Finset.Ico a b).card : ℝ) * gridLInfNorm a b g := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((b - a : ℕ) : ℝ) * gridLInfNorm a b g := by rw [Nat.card_Ico]
    rw [gridL1Norm]
    nlinarith [mul_le_mul_of_nonneg_left hsum hdt]

/-- Sharpened discrete $L^1$–$L^\infty$ bound with `(b - a)` terms when `g a = 0`. -/
theorem gridL1Norm_le_diff_mul_gridLInfNorm_of_left_zero {dt : ℝ} (hdt : 0 ≤ dt) {a b : ℕ}
    (hab : a ≤ b) {g : ℕ → ℝ} (ha0 : g a = 0) :
    gridL1Norm dt a b g ≤ ((b - a : ℕ) : ℝ) * dt * gridLInfNorm a b g := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [gridL1Norm, ha0]
  · have hsplit : Finset.Icc a b = insert a (Finset.Ioc a b) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have ha_notMem : a ∉ Finset.Ioc a b := by simp
    have hsum : ∑ n ∈ Finset.Icc a b, |g n| ≤ ((b - a : ℕ) : ℝ) * gridLInfNorm a b g := by
      rw [hsplit, Finset.sum_insert ha_notMem, ha0, abs_zero, zero_add]
      calc ∑ n ∈ Finset.Ioc a b, |g n|
          ≤ ∑ _n ∈ Finset.Ioc a b, gridLInfNorm a b g := by
            refine Finset.sum_le_sum fun n hn ↦ abs_le_gridLInfNorm ?_
            simp only [Finset.mem_Ioc] at hn
            exact Finset.mem_Icc.mpr ⟨hn.1.le, hn.2⟩
        _ = ((Finset.Ioc a b).card : ℝ) * gridLInfNorm a b g := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((b - a : ℕ) : ℝ) * gridLInfNorm a b g := by rw [Nat.card_Ioc]
    rw [gridL1Norm]
    nlinarith [mul_le_mul_of_nonneg_left hsum hdt]

/-- Discrete subjective forward CIR length on `{j, ..., N}` at mesh size `dt`. -/
noncomputable def cgnsSubjForwardCirLen (P : ℕ → ℕ → ℝ) (dt : ℝ) (j N : ℕ) (ε : ℝ) : ℝ :=
  let S := (Finset.Icc j N).filter (fun n ↦ ε < P j n)
  if h : S.Nonempty then ((S.sup' h id - j : ℕ) : ℝ) * dt else 0

/-- Discrete objective forward CIR approximation
$\tau^{\mathrm{f}}_{\mathrm{approx}}(t_j) =
\|\mathcal{P}^j_{\cdot}\|_{L^1(\{j,\ldots,N\})} /
\|\mathcal{P}^j_{\cdot}\|_{L^\infty(\{j,\ldots,N\})}$. -/
noncomputable def cgnsApproxObjForwardCirLen (P : ℕ → ℕ → ℝ) (dt : ℝ) (j N : ℕ) : ℝ :=
  gridL1Norm dt j N (P j) / gridLInfNorm j N (P j)

/-- Range bound `cgnsSubjForwardCirLen P dt j N ε ∈ [0, (N - j) * dt]` when `0 ≤ dt`. -/
theorem cgnsSubjForwardCirLen_mem_Icc {P : ℕ → ℕ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) {j N : ℕ} (ε : ℝ) :
    cgnsSubjForwardCirLen P dt j N ε ∈ Icc 0 (((N - j : ℕ) : ℝ) * dt) := by
  dsimp only [cgnsSubjForwardCirLen]
  set S := (Finset.Icc j N).filter (fun n ↦ ε < P j n)
  by_cases h : S.Nonempty
  · rw [dite_eq_left h]
    have hle : S.sup' h id ≤ N :=
      Finset.sup'_le h id fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hdt, ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hdt
  · rw [dite_eq_right h]
    exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) hdt⟩

/-- Since $\mathcal{P}^j_N = 0$, the discrete forward CIR approximation belongs to
$[0, (N - j)\Delta t] = [0, T - t_j]$. -/
theorem cgnsApproxObjForwardCirLen_mem_Icc {P : ℕ → ℕ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) {j N : ℕ}
    (hjN : j ≤ N) (hN0 : P j N = 0) :
    cgnsApproxObjForwardCirLen P dt j N ∈ Icc 0 (((N - j : ℕ) : ℝ) * dt) := by
  rw [cgnsApproxObjForwardCirLen]
  refine ⟨div_nonneg (gridL1Norm_nonneg hdt j N (P j)) (gridLInfNorm_nonneg j N (P j)), ?_⟩
  by_cases hinf : gridLInfNorm j N (P j) = 0
  · rw [hinf, div_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hdt
  · have hpos : 0 < gridLInfNorm j N (P j) :=
      lt_of_le_of_ne (gridLInfNorm_nonneg j N (P j)) (Ne.symm hinf)
    have hle := gridL1Norm_le_diff_mul_gridLInfNorm_of_right_zero hdt hjN hN0
    exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Discrete subjective backward CIR length on `{0, ..., N}` at mesh size `dt`:
$T - \sup\{j \in \llbracket N \rrbracket :
|\mathcal{P}^j_T - \mathcal{P}^0_T| \le \varepsilon\}\Delta t$,
with value `0` when $\varepsilon < 0$. -/
noncomputable def cgnsSubjBackwardCirLen (P_T : ℕ → ℝ) (dt : ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  if ε < 0 then 0
  else
    let S := (Finset.Icc 0 N).filter (fun j ↦ |P_T j - P_T 0| ≤ ε)
    if hS : S.Nonempty then ((N - S.sup' hS id : ℕ) : ℝ) * dt
    else (N : ℝ) * dt

/-- Discrete objective backward CIR approximation
$\|\mathcal{P}^{\cdot}_T - \mathcal{P}^0_T\|_{L^1(\llbracket N \rrbracket)} /
\|\mathcal{P}^{\cdot}_T - \mathcal{P}^0_T\|_{L^\infty(\llbracket N \rrbracket)}$. -/
noncomputable def cgnsApproxObjBackwardCirLen (P_T : ℕ → ℝ) (dt : ℝ) (N : ℕ) : ℝ :=
  gridL1Norm dt 0 N (fun j ↦ P_T j - P_T 0) / gridLInfNorm 0 N (fun j ↦ P_T j - P_T 0)

/-- Range bound `cgnsSubjBackwardCirLen P_T dt N ε ∈ [0, N * dt]` when `0 ≤ dt`. -/
theorem cgnsSubjBackwardCirLen_mem_Icc {P_T : ℕ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (ε : ℝ) :
    cgnsSubjBackwardCirLen P_T dt N ε ∈ Icc 0 ((N : ℝ) * dt) := by
  rw [cgnsSubjBackwardCirLen]
  by_cases hε : ε < 0
  · rw [ite_eq_left hε]
    exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) hdt⟩
  · rw [ite_eq_right hε]
    dsimp only
    set S := (Finset.Icc 0 N).filter (fun j ↦ |P_T j - P_T 0| ≤ ε)
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hdt,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N _)) hdt⟩
    · rw [dite_eq_right hS]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hdt, le_rfl⟩

/-- Since $|\mathcal{P}^0_T - \mathcal{P}^0_T| = 0$, the discrete backward CIR approximation
belongs to $[0, N \Delta t] = [0, T]$. -/
theorem cgnsApproxObjBackwardCirLen_mem_Icc {P_T : ℕ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) :
    cgnsApproxObjBackwardCirLen P_T dt N ∈ Icc 0 ((N : ℝ) * dt) := by
  rw [cgnsApproxObjBackwardCirLen]
  set g : ℕ → ℝ := fun j ↦ P_T j - P_T 0
  refine ⟨div_nonneg (gridL1Norm_nonneg hdt 0 N g) (gridLInfNorm_nonneg 0 N g), ?_⟩
  by_cases hinf : gridLInfNorm 0 N g = 0
  · rw [hinf, div_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hdt
  · have hpos : 0 < gridLInfNorm 0 N g :=
      lt_of_le_of_ne (gridLInfNorm_nonneg 0 N g) (Ne.symm hinf)
    have h0 : g 0 = 0 := sub_self (P_T 0)
    have hle := gridL1Norm_le_diff_mul_gridLInfNorm_of_left_zero hdt (Nat.zero_le N) h0
    simp only [Nat.sub_zero] at hle
    exact (div_le_iff₀ hpos).mpr (by linarith)

end DiscreteCIR

end Papers.arxiv_2510_21889
