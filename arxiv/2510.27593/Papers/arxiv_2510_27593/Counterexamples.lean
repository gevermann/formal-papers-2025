module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.Defs
import Papers.arxiv_2510_27593.DiscriminantSubspace
import Papers.arxiv_2510_27593.MulticlassAndF

/-!
# Source Discrepancy Counterexamples (`arXiv:2510.27593v2`)

Formalizes compiling counterexamples on genuine positive-definite models satisfying the standing
assumptions of Boonstra, Kim, and Young (`arXiv:2510.27593v2`), together with explicit
`¬ (∀ ...)` refutations of the unguarded Theorem 2(2), Lemma 1 CDS, Theorem 1, and Theorem 4(2)
claims, covering items #1–#4 documented in `Papers/arxiv_2510_27593/README.md`
(`## Formalization Notes`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Eqs. `\eqref{eq:qda_og}` and `\eqref{eq:qda}` (Section 2.2, `main.tex` lines 270 & 277–279)**:
   Plus signs on both $+\frac{1}{2}\log|\boldsymbol{\Sigma}_h|$ and
   $+\frac{1}{2}(\mathbf{X}-\boldsymbol{\mu}_h)^\top\boldsymbol{\Sigma}_h^{-1}
   (\mathbf{X}-\boldsymbol{\mu}_h)$ in `\eqref{eq:qda_og}`, and sign reversals in the
   class-1-subtracted QDA discriminant expansion `\eqref{eq:qda}`.
2. **Eq. `\eqref{eq:1D_oer}` (Section 2.2, `main.tex` line 335)**:
   Writing $(\sigma_{2j}^{*2} - \sigma_{1j}^{*2})\log(\sigma_{2j}^{*2}/\sigma_{2j}^{*2})$ (which
   identically evaluates to $0$) instead of
   $(\sigma_{2j}^{*2} - \sigma_{1j}^{*2})\log(\sigma_{2j}^{*2}/\sigma_{1j}^{*2})$ in $\tau$.
3. **Theorem 2 (`thm:T_Bayes`), Part 2 (Section 3.2, `main.tex` line 430)**:
   Omitting the equal-variance condition under population 1
   ($\mathbf{v}_j^\top \boldsymbol{\Sigma}_1 \mathbf{v}_j =
   \mathbf{v}_\ell^\top \boldsymbol{\Sigma}_1 \mathbf{v}_\ell$).
4. **Lemma 1 (`lem:qda_cds`), Theorem 1 (`thm:T_CDS`), and Theorem 4(2) (`thm:F_CDS_CS`)
   (`main.tex` lines 290–292, 415–417, 507)**:
   Without the non-domination condition `hUnique`, under heteroscedastic unequal priors a minority
   class can be strictly dominated everywhere on $\mathbb{R}^p$, collapsing
   $\mathcal{S}_{D(Y \mid \mathbf{X})} = \{\mathbf{0}\} \ne \mathcal{L} \sqcup \mathcal{Q}$ even
   when $\Delta_j > 0$ and $\Psi_j > 0$.

Item #5 (score-separation condition `hsep` in Theorems 3 and 5) is formalized separately in
`Papers/arxiv_2510_27593/RankTieCounterexample.lean`, and the homoscedastic LDA formula
`\eqref{eq:lda}` (`main.tex` line 297) was corrected by the authors in `v2` and is proved in
`Papers/arxiv_2510_27593/DiscriminantSubspace.lean` (`lda_formula_eq_true_log_ratio`).

## Main declarations

- `Papers.arxiv_2510_27593.counterexample_qda_og_formula_ne_true_log_likelihood`
- `Papers.arxiv_2510_27593.counterexample_qda_sub_formula_ne_true_log_ratio`
- `Papers.arxiv_2510_27593.counterexample_1D_oer_tau_typo`
- `Papers.arxiv_2510_27593.counterexample_theorem2_part2`
- `Papers.arxiv_2510_27593.refutes_unguarded_theorem2_part2`
- `Papers.arxiv_2510_27593.counterexample_hUnique_qda_cds_and_thm1_thm4`
- `Papers.arxiv_2510_27593.refutes_unguarded_qda_cds_thm1_thm4`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2510_27593

section Section22Discrepancies

/-- **Counterexample 1a (`\eqref{eq:qda_og}`, `arXiv:2510.27593v2`, Section 2.2, `main.tex` line
270)**: On $p = 1$, $H = 2$, $\pi_1 = \pi_2 = 1/2$, $\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2 =
\mathbf{0}$, $\boldsymbol{\Sigma}_1 = (1) \in \mathbb{S}^1_+$, $\boldsymbol{\Sigma}_2 = (4) \in
\mathbb{S}^1_+$ at $\mathbf{x} = \mathbf{0}$, the true log-density difference
$\log(\pi_2 f_2(\mathbf{0})) - \log(\pi_1 f_1(\mathbf{0})) = -\frac{1}{2}\log 4 < 0$, whereas the
printed formula $\log \pi_h + \frac{1}{2}\log|\boldsymbol{\Sigma}_h| +
\frac{1}{2}(\mathbf{x} - \boldsymbol{\mu}_h)^\top \boldsymbol{\Sigma}_h^{-1}
(\mathbf{x} - \boldsymbol{\mu}_h)$ yields a difference of $+\frac{1}{2}\log 4 > 0$. -/
theorem counterexample_qda_og_formula_ne_true_log_likelihood :
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.diagonal ![1], Matrix.diagonal ![4]]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let printedQDAOg (h : Fin 2) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
      Real.log (pi h) + (1 / 2 : ℝ) * Real.log (Sigma h).det +
        (1 / 2 : ℝ) * ⟪y - μ h, (Sigma h)⁻¹.toEuclideanLin (y - μ h)⟫
    (∀ h : Fin 2, (Sigma h).PosDef) ∧
      Real.log (pi 1 * normalPopDensities μ Sigma 1 x) <
        Real.log (pi 0 * normalPopDensities μ Sigma 0 x) ∧
      printedQDAOg 0 x < printedQDAOg 1 x := by
  intro pi μ Sigma x printedQDAOg
  have hSigma : ∀ h : Fin 2, (Sigma h).PosDef := by
    intro h
    fin_cases h
    · simp [Sigma, Matrix.posDef_diagonal_iff]
    · simp [Sigma, Matrix.posDef_diagonal_iff]
  have hdet0 : (Sigma 0).det = 1 := by simp [Sigma]
  have hdet1 : (Sigma 1).det = 4 := by simp [Sigma]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨hSigma, ?_, ?_⟩
  · have hf0 : normalPopDensities μ Sigma 0 x = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      simp [normalPopDensities_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
        Sigma, x, μ]
    have hf1 : normalPopDensities μ Sigma 1 x =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 : ℝ) ^ (-(1 : ℝ) / 2) := by
      simp [normalPopDensities_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
        Sigma, x, μ]
    rw [hf0, hf1]
    have hpos_c : 0 < (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
    rw [Real.log_lt_log_iff (by positivity) (by positivity)]
    have h4pow : (4 : ℝ) ^ (-(1 : ℝ) / 2) < 1 := by
      rw [show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
      have hgt : 1 < (4 : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by norm_num) (by norm_num)
      exact inv_lt_one_of_one_lt₀ hgt
    nlinarith
  · simp only [printedQDAOg, hdet0, hdet1, x, μ, map_zero, inner_zero_right, mul_zero,
      sub_zero, add_zero, Real.log_one]
    dsimp [pi]
    have : 0 < (1 / 2 : ℝ) * Real.log 4 := by positivity
    linarith

/-- **Counterexample 1b (`\eqref{eq:qda}`, `arXiv:2510.27593v2`, Section 2.2, `main.tex` lines
277–279)**: On $p = 1$, $H = 2$, $\pi_1 = \pi_2 = 1/2$, $\boldsymbol{\mu}_1 = (0)$,
$\boldsymbol{\mu}_2 = (1)$, $\boldsymbol{\Sigma}_1 = (1) \in \mathbb{S}^1_+$,
$\boldsymbol{\Sigma}_2 = (2) \in \mathbb{S}^1_+$ at $\mathbf{x} = (1)$, the printed subtracted QDA
expression $c_2 - \mathbf{x}^\top(\boldsymbol{\Sigma}_2^{-1}\boldsymbol{\mu}_2 -
\boldsymbol{\Sigma}_1^{-1}\boldsymbol{\mu}_1) + \frac{1}{2}\mathbf{x}^\top
(\boldsymbol{\Sigma}_2^{-1} - \boldsymbol{\Sigma}_1^{-1})\mathbf{x}$ differs from the true
log-posterior difference $\log(\pi_2 f_2(\mathbf{x})) - \log(\pi_1 f_1(\mathbf{x}))$. -/
theorem counterexample_qda_sub_formula_ne_true_log_ratio :
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.diagonal ![1], Matrix.diagonal ![2]]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let c₂ : ℝ := Real.log (pi 1) + Real.log (Sigma 1).det / 2 +
      ⟪μ 1, (Sigma 1)⁻¹.toEuclideanLin (μ 1)⟫ / 2
    let printedQDASub : ℝ :=
      c₂ - ⟪x, (Sigma 1)⁻¹.toEuclideanLin (μ 1) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ +
        (1 / 2 : ℝ) * ⟪x, ((Sigma 1)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin x⟫
    (∀ h : Fin 2, (Sigma h).PosDef) ∧
      printedQDASub ≠
        Real.log (pi 1 * normalPopDensities μ Sigma 1 x) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 x) := by
  intro pi μ Sigma x c₂ printedQDASub
  have hSigma : ∀ h : Fin 2, (Sigma h).PosDef := by
    intro h
    fin_cases h
    · simp [Sigma, Matrix.posDef_diagonal_iff]
    · simp [Sigma, Matrix.posDef_diagonal_iff]
  have hdet1 : (Sigma 1).det = 2 := by simp [Sigma]
  have hinv0 : (Sigma 0)⁻¹ = Matrix.diagonal ![1] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Sigma]
  have hinv1 : (Sigma 1)⁻¹ = Matrix.diagonal ![1 / 2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Sigma]
  refine ⟨hSigma, ?_⟩
  have hprinted : printedQDASub = Real.log (1 / 2) + Real.log 2 / 2 - 1 / 2 := by
    simp only [printedQDASub, c₂, hdet1, hinv0, hinv1, pi, μ, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, sub_zero, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one]
    simp [Matrix.mulVec_diagonal]
    ring
  have htrue :
      Real.log (pi 1 * normalPopDensities μ Sigma 1 x) -
        Real.log (pi 0 * normalPopDensities μ Sigma 0 x) = 1 / 2 - Real.log 2 / 2 := by
    have hf0 : normalPopDensities μ Sigma 0 x =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) := by
      simp [normalPopDensities_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
        Sigma, x, μ, PiLp.norm_sq_eq_of_L2]
      norm_num
    have hf1 : normalPopDensities μ Sigma 1 x =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      simp [normalPopDensities_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
        Sigma, x, μ]
    rw [hf0, hf1]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_rpow (by positivity : (0 : ℝ) < 2 * Real.pi),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_exp]
    ring
  rw [hprinted, htrue]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog_half]
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Counterexample 2 (`\eqref{eq:1D_oer}`, `arXiv:2510.27593v2`, Section 2.2, `main.tex` line
335)**: When $\mu_{1j}^* = \mu_{2j}^* = 0$, $\sigma_{1j}^{*2} = 1$, and $\sigma_{2j}^{*2} = 4$, the
printed radical $\tau_{\mathrm{printed}} = \sqrt{(\mu_{2j}^* - \mu_{1j}^*)^2 +
(\sigma_{2j}^{*2} - \sigma_{1j}^{*2})\log(\sigma_{2j}^{*2}/\sigma_{2j}^{*2})}$ evaluates to $0$
(forcing the printed Bayes error rate formula to equal $1/2$), whereas the true $\tau =
\sqrt{3 \log 4} > 0$ and the true 1D Bayes optimal error rate is strictly less than $1/2$. -/
theorem counterexample_1D_oer_tau_typo :
    let m₁ : ℝ := 0
    let m₂ : ℝ := 0
    let v₁ : ℝ := 1
    let v₂ : ℝ := 4
    let tauPrinted : ℝ :=
      Real.sqrt ((m₂ - m₁) ^ 2 + (v₂ - v₁) * Real.log (v₂ / v₂))
    let oerPrinted : ℝ :=
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) *
          stdNormCDF ((Real.sqrt v₁ * (m₂ - m₁) - Real.sqrt v₂ * tauPrinted) / (v₂ - v₁)) -
        (1 / 2 : ℝ) *
          stdNormCDF ((Real.sqrt v₁ * (m₂ - m₁) + Real.sqrt v₂ * tauPrinted) / (v₂ - v₁)) +
        (1 / 2 : ℝ) *
          stdNormCDF ((Real.sqrt v₂ * (m₂ - m₁) + Real.sqrt v₁ * tauPrinted) / (v₂ - v₁)) -
        (1 / 2 : ℝ) *
          stdNormCDF ((Real.sqrt v₂ * (m₂ - m₁) - Real.sqrt v₁ * tauPrinted) / (v₂ - v₁))
    tauPrinted = 0 ∧ oerPrinted = 1 / 2 ∧ oneDimBayesOER m₁ m₂ v₁ v₂ < 1 / 2 := by
  intro m₁ m₂ v₁ v₂ tauPrinted oerPrinted
  have htau0 : tauPrinted = 0 := by simp [tauPrinted, m₁, m₂, v₂]
  refine ⟨htau0, ?_, ?_⟩
  · simp only [oerPrinted, htau0, m₁, m₂, sub_self, mul_zero, add_zero, zero_div]
    ring
  · rw [oneDimBayesOER_of_lt (by norm_num : v₁ < v₂)]
    simp only [oneDimBayesOERHet_def, m₁, m₂, v₁, v₂, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_one, zero_add, mul_zero, zero_sub]
    set τ := Real.sqrt ((4 - 1) * Real.log (4 / 1))
    have hlog4 : 0 < Real.log (4 / 1) := Real.log_pos (by norm_num)
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hsqrt4_gt : (1 : ℝ) < Real.sqrt 4 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hmono : StrictMono stdNormCDF :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    have hlt3 : (1 * τ) / (4 - 1) < (Real.sqrt 4 * τ) / (4 - 1) := by
      gcongr
    have hlt4 : (-(Real.sqrt 4 * τ)) / (4 - 1) < (-(1 * τ)) / (4 - 1) := by
      gcongr
    have hc3 := hmono hlt3
    have hc4 := hmono hlt4
    simp only [stdNormCDF_apply] at hc3 hc4 ⊢
    ring_nf at hc3 hc4 ⊢
    have hhalf3 := mul_lt_mul_of_pos_right hc3 (by norm_num : (0 : ℝ) < 1 / 2)
    have hhalf4 := mul_lt_mul_of_pos_right hc4 (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [neg_div, mul_neg] at hhalf3 hhalf4 ⊢
    linarith

end Section22Discrepancies

section Theorem2Part2Counterexample

/-- **Counterexample 3 (`thm:T_Bayes`, Part 2, `arXiv:2510.27593v2`, Section 3.2, `main.tex` line
430)**: Counterexample on $p = 2$, $H = 2$, $\pi_1 = \pi_2 = 1/2$, $\boldsymbol{\mu}_1 =
\boldsymbol{\mu}_2 = \mathbf{0}$, $\boldsymbol{\Sigma}_1 = \mathrm{diag}(1, 2) \in \mathbb{S}^2_+$,
$\boldsymbol{\Sigma}_2 = \mathrm{diag}(4, 4) \in \mathbb{S}^2_+$ ($\boldsymbol{\Sigma}_1 \ne
\boldsymbol{\Sigma}_2$), with distinct coordinate directions $\mathbf{v}_1 = (1, 0)^\top$ and
$\mathbf{v}_2 = (0, 1)^\top$:
- $\mathbf{v}_1^\top \boldsymbol{\Sigma}_2 \mathbf{v}_1 = 4 =
  \mathbf{v}_2^\top \boldsymbol{\Sigma}_2 \mathbf{v}_2$, satisfying the paper's stated hypothesis,
- yet $\Delta_1 = \Delta_2 = 0$, whereas $\varphi_1 < \varphi_2$. -/
theorem counterexample_theorem2_part2 :
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, 2], Matrix.diagonal ![4, 4]]
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let v₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    (∀ h : Fin 2, (Sigma h).PosDef) ∧
      Sigma 0 ≠ Sigma 1 ∧
      v₁ ≠ v₂ ∧
      ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ = ⟪v₂, (Sigma 1).toEuclideanLin v₂⟫ ∧
      projectedSNR pi μ Sigma v₁ = 0 ∧
      projectedSNR pi μ Sigma v₂ = 0 ∧
      oneDimBayesOER ⟪v₁, μ 0⟫ ⟪v₁, μ 1⟫ ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫
          ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ <
        oneDimBayesOER ⟪v₂, μ 0⟫ ⟪v₂, μ 1⟫ ⟪v₂, (Sigma 0).toEuclideanLin v₂⟫
          ⟪v₂, (Sigma 1).toEuclideanLin v₂⟫ := by
  intro pi μ Sigma v₁ v₂
  have hSigma : ∀ h : Fin 2, (Sigma h).PosDef := by
    intro h
    fin_cases h
    · simp [Sigma, Matrix.posDef_diagonal_iff]
    · simp [Sigma, Matrix.posDef_diagonal_iff]
  have hSigma_ne : Sigma 0 ≠ Sigma 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Sigma, Matrix.diagonal] at h00
  have hv_ne : v₁ ≠ v₂ := by
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) heq
    simp [v₁, v₂] at h0
  have hvar2_eq : ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ = ⟪v₂, (Sigma 1).toEuclideanLin v₂⟫ := by
    simp [Sigma, v₁, v₂, Matrix.mulVec_diagonal, PiLp.inner_apply]
  have hvar1_0 : ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ = 1 := by
    simp [Sigma, v₁, Matrix.mulVec_diagonal, PiLp.inner_apply]
  have hvar1_1 : ⟪v₂, (Sigma 0).toEuclideanLin v₂⟫ = 2 := by
    simp [Sigma, v₂, Matrix.mulVec_diagonal, PiLp.inner_apply]
  have hvar2_0 : ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ = 4 := by
    simp [Sigma, v₁, Matrix.mulVec_diagonal, PiLp.inner_apply]
  have hvar2_1 : ⟪v₂, (Sigma 1).toEuclideanLin v₂⟫ = 4 := by
    simp [Sigma, v₂, Matrix.mulVec_diagonal, PiLp.inner_apply]
  refine ⟨hSigma, hSigma_ne, hv_ne, hvar2_eq, ?_, ?_, ?_⟩
  · simp [projectedSNR_def, μ]
  · simp [projectedSNR_def, μ]
  · simp only [μ, inner_zero_right, hvar1_0, hvar1_1, hvar2_0, hvar2_1]
    rw [oneDimBayesOER_of_lt (by norm_num : (1 : ℝ) < 4),
      oneDimBayesOER_of_lt (by norm_num : (2 : ℝ) < 4)]
    simp only [oneDimBayesOERHet_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, mul_zero, zero_sub]
    set τ₁ := Real.sqrt ((4 - 1) * Real.log (4 / 1))
    set τ₂ := Real.sqrt ((4 - 2) * Real.log (4 / 2))
    have hτ₁_pos : 0 < τ₁ := Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    have hτ₂_pos : 0 < τ₂ := Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    have hτ_lt : τ₂ < τ₁ := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hlog_lt : Real.log (4 / 2) < Real.log (4 / 1) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have hlog_pos : 0 < Real.log (4 / 2) := Real.log_pos (by norm_num)
      linarith
    have hmono : StrictMono stdNormCDF :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt1 : Real.sqrt 1 = 1 := Real.sqrt_one
    rw [hsqrt4, hsqrt1]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hτ₁_sq : τ₁ ^ 2 = 6 * Real.log 2 := by
      dsimp [τ₁]
      rw [Real.sq_sqrt (by positivity), show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hτ₂_sq : τ₂ ^ 2 = 2 * Real.log 2 := by
      dsimp [τ₂]
      rw [Real.sq_sqrt (by positivity), show (4 : ℝ) / 2 = 2 by norm_num]
      norm_num
    have h_a1 : τ₂ < 2 * τ₁ / 3 := by
      nlinarith [sq_nonneg (2 * τ₁ / 3 - τ₂)]
    have h_a2 : τ₁ / 3 < Real.sqrt 2 * τ₂ / 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos_r : 0 < Real.sqrt 2 * τ₂ / 2 := by positivity
      nlinarith [sq_nonneg (Real.sqrt 2 * τ₂ / 2 - τ₁ / 3)]
    have hc1 : stdNormCDF (-(2 * τ₁) / (4 - 1)) < stdNormCDF (-(2 * τ₂) / (4 - 2)) :=
      hmono (by linarith)
    have hc2 : stdNormCDF ((2 * τ₂) / (4 - 2)) < stdNormCDF ((2 * τ₁) / (4 - 1)) :=
      hmono (by linarith)
    have hc3 : stdNormCDF ((1 * τ₁) / (4 - 1)) < stdNormCDF ((Real.sqrt 2 * τ₂) / (4 - 2)) :=
      hmono (by linarith)
    have hc4 : stdNormCDF (-(Real.sqrt 2 * τ₂) / (4 - 2)) < stdNormCDF (-(1 * τ₁) / (4 - 1)) :=
      hmono (by linarith)
    linarith

/-- **Refutation of unguarded Theorem 2, Part 2 (`thm:T_Bayes`, `arXiv:2510.27593v2`, Section 3.2,
`main.tex` line 430)**: The universally quantified claim that $\boldsymbol{\Sigma}_1 \ne
\boldsymbol{\Sigma}_2$ and $\mathbf{v}_j^\top \boldsymbol{\Sigma}_2 \mathbf{v}_j =
\mathbf{v}_\ell^\top \boldsymbol{\Sigma}_2 \mathbf{v}_\ell$ alone imply $\Delta_j > \Delta_\ell
\iff \varphi_j < \varphi_\ell$—without also requiring $\mathbf{v}_j^\top \boldsymbol{\Sigma}_1
\mathbf{v}_j = \mathbf{v}_\ell^\top \boldsymbol{\Sigma}_1 \mathbf{v}_\ell$—is false. -/
theorem refutes_unguarded_theorem2_part2 :
    ¬ (∀ {pi : Fin 2 → ℝ}, pi 0 = 1 / 2 → pi 1 = 1 / 2 →
      ∀ (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) {Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ},
      (∀ h, (Sigma h).PosDef) →
      Sigma 0 ≠ Sigma 1 →
      ∀ {vⱼ vₗ : EuclideanSpace ℝ (Fin 2)}, vⱼ ≠ 0 → vₗ ≠ 0 → vⱼ ≠ vₗ →
      ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫ = ⟪vₗ, (Sigma 1).toEuclideanLin vₗ⟫ →
      (projectedSNR pi μ Sigma vₗ < projectedSNR pi μ Sigma vⱼ ↔
        oneDimBayesOER ⟪vⱼ, μ 0⟫ ⟪vⱼ, μ 1⟫ ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫
            ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫ <
          oneDimBayesOER ⟪vₗ, μ 0⟫ ⟪vₗ, μ 1⟫ ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫
            ⟪vₗ, (Sigma 1).toEuclideanLin vₗ⟫)) := by
  intro hall
  obtain ⟨hSigma, hSigma_ne, hv_ne, hvar2_eq, hsnr1, hsnr2, hoer_lt⟩ :=
    counterexample_theorem2_part2
  have hv₁_ne : EuclideanSpace.basisFun (Fin 2) ℝ 0 ≠ 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0
  have hv₂_ne : EuclideanSpace.basisFun (Fin 2) ℝ 1 ≠ 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1
  have hiff := @hall (fun _ ↦ 1 / 2) rfl rfl (fun _ ↦ 0)
    ![Matrix.diagonal ![1, 2], Matrix.diagonal ![4, 4]] hSigma hSigma_ne
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    hv₁_ne hv₂_ne hv_ne hvar2_eq
  have hsnr_lt := hiff.mpr hoer_lt
  linarith

end Theorem2Part2Counterexample

section HeteroscedasticDominationCounterexample

/-- **Counterexample 4 (`lem:qda_cds` CDS, `thm:T_CDS`, and `thm:F_CDS_CS`(2), `arXiv:2510.27593v2`,
`main.tex` lines 290–292, 415–417, 507)**:
On $p = 1$, $H = 2$, $\pi_1 = 99/100$, $\pi_2 = 1/100$, $\boldsymbol{\mu}_1 = (0)$,
$\boldsymbol{\mu}_2 = (1)$, $\boldsymbol{\Sigma}_1 = (2) \in \mathbb{S}^1_+$,
$\boldsymbol{\Sigma}_2 = (1) \in \mathbb{S}^1_+$, and $\mathbf{v}_1 = (1)$:
- Every standing hypothesis holds ($\pi_h > 0$, $\pi_1 + \pi_2 = 1$,
  $\boldsymbol{\Sigma}_h \in \mathbb{S}^1_+$), and both $\Delta_1 > 0$ and $\Psi_1 > 0$;
- Yet $\pi_2 f_2(x) < \pi_1 f_1(x)$ for every $x \in \mathbb{R}^1$ (violating `hUnique`), so the
  Bayes rule identically predicts class $1$ everywhere, collapsing
  $\mathcal{S}_{D(Y \mid \mathbf{X})} = \{\mathbf{0}\} \ne \mathbb{R}^1 =
  \mathcal{L} \sqcup \mathcal{Q}$ and making $\boldsymbol{\Sigma}\mathbf{v}_1 \perp
  \mathcal{S}_{D(Y \mid \mathbf{X})}$. -/
theorem counterexample_hUnique_qda_cds_and_thm1_thm4 :
    let pi : Fin 2 → ℝ := ![99 / 100, 1 / 100]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.diagonal ![2], Matrix.diagonal ![1]]
    let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (∀ h : Fin 2, 0 < pi h) ∧
      (∑ h : Fin 2, pi h = 1) ∧
      (∀ h : Fin 2, (Sigma h).PosDef) ∧
      0 < projectedSNR pi μ Sigma v₁ ∧
      0 < projectedF pi μ Sigma v₁ ∧
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) = ⊥ ∧
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) ≠
        qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ∧
      (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v₁, u⟫ = 0) := by
  intro pi μ Sigma v₁
  have hpi : ∀ h : Fin 2, 0 < pi h := by
    intro h
    fin_cases h
    · norm_num [pi]
    · norm_num [pi]
  have hpi_sum : ∑ h : Fin 2, pi h = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [pi]
  have hSigma : ∀ h : Fin 2, (Sigma h).PosDef := by
    intro h
    fin_cases h
    · simp [Sigma, Matrix.posDef_diagonal_iff]
    · simp [Sigma, Matrix.posDef_diagonal_iff]
  have hinv0 : (Sigma 0)⁻¹ = Matrix.diagonal ![1 / 2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Sigma]
  have hinv1 : (Sigma 1)⁻¹ = Matrix.diagonal ![1] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Sigma]
  have hdet0 : (Sigma 0).det = 2 := by simp [Sigma]
  have hdet1 : (Sigma 1).det = 1 := by simp [Sigma]
  have hdom : ∀ x : EuclideanSpace ℝ (Fin 1),
      pi 1 * normalPopDensities μ Sigma 1 x < pi 0 * normalPopDensities μ Sigma 0 x := by
    intro x
    have hpos0 : 0 < pi 0 * normalPopDensities μ Sigma 0 x :=
      mul_pos (hpi 0)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma 0).det_pos (μ 0) x)
    have hpos1 : 0 < pi 1 * normalPopDensities μ Sigma 1 x :=
      mul_pos (hpi 1)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma 1).det_pos (μ 1) x)
    rw [← Real.log_lt_log_iff hpos1 hpos0]
    have hsub := log_prior_mul_normalPopDensities_sub (μ := μ) hpi hSigma 1 x
    have hlog_pi : Real.log (pi 1) - Real.log (pi 0) = -Real.log 99 := by
      dsimp [pi]
      rw [← Real.log_div (by norm_num) (by norm_num),
        show (1 / 100 : ℝ) / (99 / 100) = 99⁻¹ by norm_num, Real.log_inv]
    have hquad_eval :
        ⟪μ 1, (Sigma 1)⁻¹.toEuclideanLin (μ 1)⟫ = 1 ∧
        ⟪μ 0, (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ = 0 ∧
        ⟪x, (Sigma 1)⁻¹.toEuclideanLin (μ 1) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ = x.ofLp 0 ∧
        ⟪x, ((Sigma 1)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin x⟫ = (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hinv1, μ, PiLp.inner_apply, Matrix.mulVec_diagonal]
      · simp [μ]
      · simp [hinv1, hinv0, μ, PiLp.inner_apply, Matrix.mulVec_diagonal]
      · simp [hinv1, hinv0, PiLp.inner_apply, Matrix.mulVec_diagonal]
        ring
    have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hprod := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
      linarith
    have hexp1_le : Real.exp 1 ≤ 4 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      rw [h1]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp2_lt : Real.exp 2 < 99 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    have hlog99_gt : 2 < Real.log 99 := by
      have h := Real.log_lt_log (Real.exp_pos 2) hexp2_lt
      rwa [Real.log_exp] at h
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) h2le
      rwa [Real.log_exp] at h
    rw [hdet0, hdet1, Real.log_one, mul_zero, sub_zero, hquad_eval.1, hquad_eval.2.1,
      hquad_eval.2.2.1, hquad_eval.2.2.2] at hsub
    have hdiff_eq :
        Real.log (pi 1 * normalPopDensities μ Sigma 1 x) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 x) =
        (Real.log (pi 1) - Real.log (pi 0)) + (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) -
          (1 / 4 : ℝ) * (x.ofLp 0 - 2) ^ 2 := by
      linarith
    have hsq_nonneg : 0 ≤ (1 / 4 : ℝ) * (x.ofLp 0 - 2) ^ 2 := by positivity
    linarith [hdiff_eq, hlog_pi]
  have hopt_zero : ∀ x : EuclideanSpace ℝ (Fin 1),
      bayesOptimalClasses pi (normalPopDensities μ Sigma) x = {0} := by
    intro x
    have hsum_pos : 0 < ∑ k : Fin 2, pi k * normalPopDensities μ Sigma k x :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hpi k)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma k).det_pos (μ k) x))
        Finset.univ_nonempty
    ext h
    simp only [mem_bayesOptimalClasses_iff, mem_singleton_iff, bayesPosterior_apply]
    fin_cases h
    · refine ⟨fun _ ↦ rfl, fun _ k ↦ ?_⟩
      fin_cases k
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (hdom x).le hsum_pos.le
    · refine ⟨fun hall ↦ ?_, fun h10 ↦ by nomatch h10⟩
      have hle :
          pi 0 * normalPopDensities μ Sigma 0 x / ∑ k, pi k * normalPopDensities μ Sigma k x ≤
            pi 1 * normalPopDensities μ Sigma 1 x /
              ∑ k, pi k * normalPopDensities μ Sigma k x := hall 0
      have hlt :
          pi 1 * normalPopDensities μ Sigma 1 x / ∑ k, pi k * normalPopDensities μ Sigma k x <
            pi 0 * normalPopDensities μ Sigma 0 x / ∑ k, pi k * normalPopDensities μ Sigma k x :=
        div_lt_div_of_pos_right (hdom x) hsum_pos
      linarith
  have hbot_disc : IsDiscriminantSubspace pi (normalPopDensities μ Sigma) ⊥ := by
    intro x
    rw [hopt_zero x, hopt_zero ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).starProjection x)]
  have hcds_bot : centralDiscriminantSubspace pi (normalPopDensities μ Sigma) = ⊥ :=
    le_bot_iff.mp (sInf_le hbot_disc)
  have hsnr_pos : 0 < projectedSNR pi μ Sigma v₁ := by
    rw [projectedSNR_def]
    have hinner : ⟪v₁, μ 1 - μ 0⟫ = 1 := by
      simp only [v₁, μ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
      norm_num
    have hnum : |⟪v₁, μ 1 - μ 0⟫| = 1 := by
      rw [hinner]
      norm_num
    have hden : pi 1 * ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ +
        pi 0 * ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ = 199 / 100 := by
      simp [pi, v₁, Sigma, PiLp.inner_apply, Matrix.mulVec_diagonal]
      norm_num
    rw [hnum, hden]
    positivity
  have hF_pos : 0 < projectedF pi μ Sigma v₁ := by
    have hden_nonneg : 0 ≤ pi 1 * ⟪v₁, (Sigma 1).toEuclideanLin v₁⟫ +
        pi 0 * ⟪v₁, (Sigma 0).toEuclideanLin v₁⟫ := by
      simp [pi, v₁, Sigma, PiLp.inner_apply, Matrix.mulVec_diagonal]
      norm_num
    have hpi_sum2 : pi 0 + pi 1 = 1 := by norm_num [pi]
    rw [projectedF_eq_mul_sq_projectedSNR hpi_sum2 μ hden_nonneg]
    have hp01 : 0 < pi 0 * pi 1 := mul_pos (hpi 0) (hpi 1)
    exact mul_pos hp01 (pow_pos hsnr_pos 2)
  have hLQ_ne_bot : qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ≠ ⊥ := by
    intro heq
    have hmem : (Sigma 1)⁻¹.toEuclideanLin (μ 1) - (Sigma 0)⁻¹.toEuclideanLin (μ 0) ∈
        qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
    rw [heq, Submodule.mem_bot] at hmem
    have hv0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hmem
    simp [hinv1, hinv0, μ, Matrix.mulVec_diagonal] at hv0
  refine ⟨hpi, hpi_sum, hSigma, hsnr_pos, hF_pos, hcds_bot, ?_, ?_⟩
  · rw [hcds_bot]
    exact hLQ_ne_bot.symm
  · intro u hu
    rw [hcds_bot, Submodule.mem_bot] at hu
    rw [hu, inner_zero_right]

/-- **Refutation of unguarded heteroscedastic Lemma 1 CDS, Theorem 1, and Theorem 4(2)
(`lem:qda_cds`, `thm:T_CDS`, `thm:F_CDS_CS`, `arXiv:2510.27593v2`, `main.tex` lines 290–292,
415–417, 507)**: Without the non-dominance / unique-Bayes-optimality hypothesis `hUnique`, the
universally quantified heteroscedastic statements $\mathcal{S}_{D(Y \mid \mathbf{X})} =
\mathcal{L} \sqcup \mathcal{Q}$, $\Delta_j \ne 0 \implies \boldsymbol{\Sigma} \mathbf{v}_j
\not\perp \mathcal{S}_{D(Y \mid \mathbf{X})}$, and $\Psi_j \ne 0 \implies \boldsymbol{\Sigma}
\mathbf{v}_j \not\perp \mathcal{S}_{D(Y \mid \mathbf{X})}$ are false (all three fail
simultaneously on the dominated model of `counterexample_hUnique_qda_cds_and_thm1_thm4`). -/
theorem refutes_unguarded_qda_cds_thm1_thm4 :
    ¬ (∀ {pi : Fin 2 → ℝ} (μ : Fin 2 → EuclideanSpace ℝ (Fin 1))
        {Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ},
        (∀ h, 0 < pi h) →
        (∑ h : Fin 2, pi h = 1) →
        (∀ h, (Sigma h).PosDef) →
        Sigma 0 ≠ Sigma 1 →
        centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
          qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ∧
        (∀ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 →
          projectedSNR pi μ Sigma v ≠ 0 →
          ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
              ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0)) ∧
        (∀ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 →
          projectedF pi μ Sigma v ≠ 0 →
          ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
              ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0))) := by
  intro hall
  obtain ⟨hpi, hpi_sum, hSigma, _, _, _, hcds_ne, _⟩ :=
    counterexample_hUnique_qda_cds_and_thm1_thm4
  have hSigma_ne :
      (![Matrix.diagonal ![2], Matrix.diagonal ![1]] :
        Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) 0 ≠
      (![Matrix.diagonal ![2], Matrix.diagonal ![1]] :
        Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Matrix.diagonal] at h00
  exact hcds_ne (@hall ![99 / 100, 1 / 100] ![0, WithLp.toLp 2 ![1]]
    ![Matrix.diagonal ![2], Matrix.diagonal ![1]] hpi hpi_sum hSigma hSigma_ne).1

end HeteroscedasticDominationCounterexample

end Papers.arxiv_2510_27593
