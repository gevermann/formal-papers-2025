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

/-!
# Bayes Error Rate Monotonicity and Analytical Example

Formalizes the LDA global Bayes error optimality bound and the Bayes error rate ordering theorems
and illustrative example of Boonstra, Kim, and Young (`arXiv:2510.27593v2`), Sections 2.2 and 3:

- **Section 2.2 (`\eqref{eq:lda_oer}`)**: Any 1D projection $\mathbf{v} \ne \mathbf{0}$ has Bayes
  optimal error rate at least the global LDA Bayes optimal error rate, with equality (when
  $\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$) if and only if $\mathbf{v} = c\,
  \boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ for some $c \ne 0$, and
  strict inequality otherwise.
- **Theorem 2 (`thm:T_Bayes`), Part 1**: Under equal covariance matrices
  $\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2$ and equal priors $\pi_1 = \pi_2 = 1/2$,
  $\Delta_j > \Delta_\ell \iff \varphi_j < \varphi_\ell$.
- **Theorem 2 (`thm:T_Bayes`), Part 2 (repaired)**: Under heteroscedastic covariances
  $\boldsymbol{\Sigma}_1 \ne \boldsymbol{\Sigma}_2$ with equal projected variances along both
  populations ($\mathbf{v}_j^\top \boldsymbol{\Sigma}_1 \mathbf{v}_j =
  \mathbf{v}_\ell^\top \boldsymbol{\Sigma}_1 \mathbf{v}_\ell$ and
  $\mathbf{v}_j^\top \boldsymbol{\Sigma}_2 \mathbf{v}_j =
  \mathbf{v}_\ell^\top \boldsymbol{\Sigma}_2 \mathbf{v}_\ell$),
  $\Delta_j > \Delta_\ell \iff \varphi_j < \varphi_\ell$.
- **Section 3.1 Analytical Example**: Closed-form evaluation of $\Delta_1, \Delta_2, \Delta_3$
  and $\varphi_1, \varphi_2, \varphi_3$ for $\boldsymbol{\Sigma}_X = \mathrm{diag}(3, 2, 1)$,
  $\boldsymbol{\mu}_1 = (0, \varepsilon, \alpha)^\top$, $\boldsymbol{\mu}_2 = \mathbf{0}$, showing
  $\Delta_3 > \Delta_2 > \Delta_1$ and $\varphi_3 < \varphi_2 < \varphi_1$ while the PCA eigenvalues
  satisfy $\lambda_1 > \lambda_2 > \lambda_3$.

## Main declarations

- `Papers.arxiv_2510_27593.oneDimBayesOERHet_even`: symmetry of the heteroscedastic 1D Bayes
  error rate in the mean difference $m_2 - m_1$.
- `Papers.arxiv_2510_27593.strictAntiOn_oneDimBayesOERHet`: strict antitonicity of
  $m \mapsto \varphi(0, m; v_1, v_2)$ on $[0, \infty)$ for $0 < v_1 < v_2$.
- `Papers.arxiv_2510_27593.ldaGlobalOER_le_oneDimBayesOER`,
  `Papers.arxiv_2510_27593.ldaGlobalOER_eq_oneDimBayesOER_of_collinear`,
  `Papers.arxiv_2510_27593.ldaGlobalOER_eq_oneDimBayesOER_iff`,
  `Papers.arxiv_2510_27593.ldaGlobalOER_lt_oneDimBayesOER_of_not_collinear` (Section 2.2
  `\eqref{eq:lda_oer}`).
- `Papers.arxiv_2510_27593.projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov` (Theorem 2, Part 1).
- `Papers.arxiv_2510_27593.projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_proj_var` (Theorem 2,
  Part 2, repaired).
- `Papers.arxiv_2510_27593.illExample_projectedSNR`,
  `Papers.arxiv_2510_27593.illExample_strict_order`,
  `Papers.arxiv_2510_27593.illExample_bayesOER_strict_order` (Section 3.1 example).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`), Sections 2.2 & 3:
- Section 2.2 (`\eqref{eq:lda_oer}`): `ldaGlobalOER_le_oneDimBayesOER`,
  `ldaGlobalOER_eq_oneDimBayesOER_of_collinear`, `ldaGlobalOER_eq_oneDimBayesOER_iff`,
  `ldaGlobalOER_lt_oneDimBayesOER_of_not_collinear`.
- Section 3.1: `illExampleCov`, `illExampleMean1`, `illExampleMean2`,
  `illExample_projectedSNR`, `illExample_strict_order`, `illExample_bayesOER_strict_order`.
- Section 3.2: `projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov`,
  `projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_proj_var`.

## Source notes

See `Papers/arxiv_2510_27593/Counterexamples.lean` and `Papers/arxiv_2510_27593/README.md`
(`## Formalization Notes` #3): in Theorem 2(2), assuming only
$\mathbf{v}_j^\top \boldsymbol{\Sigma}_2 \mathbf{v}_j =
\mathbf{v}_\ell^\top \boldsymbol{\Sigma}_2 \mathbf{v}_\ell$ without also requiring
$\mathbf{v}_j^\top \boldsymbol{\Sigma}_1 \mathbf{v}_j =
\mathbf{v}_\ell^\top \boldsymbol{\Sigma}_1 \mathbf{v}_\ell$ is insufficient when the two
directions have different variances under $\boldsymbol{\Sigma}_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section HeteroscedasticBayesCalculus

/-- Evenness of `oneDimBayesOERHet` in the mean separation:
$\varphi_{\mathrm{het}}(m_1, m_2; v_1, v_2) = \varphi_{\mathrm{het}}(0, |m_2 - m_1|; v_1, v_2)$. -/
theorem oneDimBayesOERHet_even (m₁ m₂ v₁ v₂ : ℝ) :
    oneDimBayesOERHet m₁ m₂ v₁ v₂ = oneDimBayesOERHet 0 |m₂ - m₁| v₁ v₂ := by
  rcases le_total 0 (m₂ - m₁) with hm | hm
  · simp [oneDimBayesOERHet_def, abs_of_nonneg hm]
  · simp only [oneDimBayesOERHet_def, sub_zero, abs_of_nonpos hm, neg_sq]
    set s₁ := Real.sqrt v₁
    set s₂ := Real.sqrt v₂
    set d := v₂ - v₁
    set δ := m₂ - m₁
    set τ := Real.sqrt (δ ^ 2 + d * Real.log (v₂ / v₁))
    have h1 : (s₁ * -δ - s₂ * τ) / d = -((s₁ * δ + s₂ * τ) / d) := by ring
    have h2 : (s₁ * -δ + s₂ * τ) / d = -((s₁ * δ - s₂ * τ) / d) := by ring
    have h3 : (s₂ * -δ + s₁ * τ) / d = -((s₂ * δ - s₁ * τ) / d) := by ring
    have h4 : (s₂ * -δ - s₁ * τ) / d = -((s₂ * δ + s₁ * τ) / d) := by ring
    rw [h1, h2, h3, h4]
    simp only [stdNormCDF_apply, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring

private lemma hasDerivAt_oneDimBayesOERHet_right {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₂)
    {m : ℝ} (hm : 0 < m) :
    let a := Real.sqrt v₁
    let b := Real.sqrt v₂
    let d := v₂ - v₁
    let τ := Real.sqrt (m ^ 2 + d * Real.log (v₂ / v₁))
    let z₁ := (a * m - b * τ) / d
    let z₂ := (a * m + b * τ) / d
    let z₃ := (b * m + a * τ) / d
    let z₄ := (b * m - a * τ) / d
    let φ := gaussianPDFReal 0 1
    HasDerivAt (fun t ↦ oneDimBayesOERHet 0 t v₁ v₂)
      ((1 / 2 : ℝ) * (φ z₁ * ((a - b * (m / τ)) / d)) -
       (1 / 2 : ℝ) * (φ z₂ * ((a + b * (m / τ)) / d)) +
       (1 / 2 : ℝ) * (φ z₃ * ((b + a * (m / τ)) / d)) -
       (1 / 2 : ℝ) * (φ z₄ * ((b - a * (m / τ)) / d))) m := by
  intro a b d τ z₁ z₂ z₃ z₄ φ
  have hd_pos : 0 < d := sub_pos.mpr hv
  have hratio_gt_one : 1 < v₂ / v₁ := (one_lt_div hv₁).mpr hv
  have hL_pos : 0 < Real.log (v₂ / v₁) := Real.log_pos hratio_gt_one
  have hrad_pos : 0 < m ^ 2 + d * Real.log (v₂ / v₁) := by positivity
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hrad_pos
  have hrad_deriv : HasDerivAt (fun t ↦ t ^ 2 + d * Real.log (v₂ / v₁)) (2 * m) m := by
    simpa using ((hasDerivAt_pow 2 m).add_const (d * Real.log (v₂ / v₁)))
  have hτ_deriv : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + d * Real.log (v₂ / v₁))) (m / τ) m := by
    have h := hrad_deriv.sqrt hrad_pos.ne'
    have hsimp : 2 * m / (2 * τ) = m / τ := by field_simp
    rwa [hsimp] at h
  have hz₁_deriv :
      HasDerivAt (fun t ↦ (a * t - b * Real.sqrt (t ^ 2 + d * Real.log (v₂ / v₁))) / d)
        ((a - b * (m / τ)) / d) m := by
    simpa using (((hasDerivAt_id m).const_mul a).sub (hτ_deriv.const_mul b)).div_const d
  have hz₂_deriv :
      HasDerivAt (fun t ↦ (a * t + b * Real.sqrt (t ^ 2 + d * Real.log (v₂ / v₁))) / d)
        ((a + b * (m / τ)) / d) m := by
    simpa using (((hasDerivAt_id m).const_mul a).add (hτ_deriv.const_mul b)).div_const d
  have hz₃_deriv :
      HasDerivAt (fun t ↦ (b * t + a * Real.sqrt (t ^ 2 + d * Real.log (v₂ / v₁))) / d)
        ((b + a * (m / τ)) / d) m := by
    simpa using (((hasDerivAt_id m).const_mul b).add (hτ_deriv.const_mul a)).div_const d
  have hz₄_deriv :
      HasDerivAt (fun t ↦ (b * t - a * Real.sqrt (t ^ 2 + d * Real.log (v₂ / v₁))) / d)
        ((b - a * (m / τ)) / d) m := by
    simpa using (((hasDerivAt_id m).const_mul b).sub (hτ_deriv.const_mul a)).div_const d
  have hcdf : ∀ z : ℝ, HasDerivAt stdNormCDF (φ z) z := fun z ↦
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
  have h1 := ((hcdf z₁).comp m hz₁_deriv).const_mul (1 / 2 : ℝ)
  have h2 := ((hcdf z₂).comp m hz₂_deriv).const_mul (1 / 2 : ℝ)
  have h3 := ((hcdf z₃).comp m hz₃_deriv).const_mul (1 / 2 : ℝ)
  have h4 := ((hcdf z₄).comp m hz₄_deriv).const_mul (1 / 2 : ℝ)
  convert (((h1.const_add (1 / 2 : ℝ)).sub h2).add h3).sub h4 using 1
  ext t
  simp [oneDimBayesOERHet_def, a, b, d]

private lemma deriv_oneDimBayesOERHet_neg {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₂)
    {m : ℝ} (hm : 0 < m) :
    let a := Real.sqrt v₁
    let b := Real.sqrt v₂
    let d := v₂ - v₁
    let τ := Real.sqrt (m ^ 2 + d * Real.log (v₂ / v₁))
    let z₁ := (a * m - b * τ) / d
    let z₂ := (a * m + b * τ) / d
    let z₃ := (b * m + a * τ) / d
    let z₄ := (b * m - a * τ) / d
    let φ := gaussianPDFReal 0 1
    (1 / 2 : ℝ) * (φ z₁ * ((a - b * (m / τ)) / d)) -
      (1 / 2 : ℝ) * (φ z₂ * ((a + b * (m / τ)) / d)) +
      (1 / 2 : ℝ) * (φ z₃ * ((b + a * (m / τ)) / d)) -
      (1 / 2 : ℝ) * (φ z₄ * ((b - a * (m / τ)) / d)) < 0 := by
  intro a b d τ z₁ z₂ z₃ z₄ φ
  have hv₂ : 0 < v₂ := hv₁.trans hv
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hv₁
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hv₂
  have hd_pos : 0 < d := sub_pos.mpr hv
  have hL_pos : 0 < Real.log (v₂ / v₁) := Real.log_pos ((one_lt_div hv₁).mpr hv)
  have hrad_pos : 0 < m ^ 2 + d * Real.log (v₂ / v₁) := by positivity
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hrad_pos
  have ha_sq : a ^ 2 = v₁ := Real.sq_sqrt hv₁.le
  have hb_sq : b ^ 2 = v₂ := Real.sq_sqrt hv₂.le
  have hτ_sq : τ ^ 2 = m ^ 2 + d * Real.log (v₂ / v₁) := Real.sq_sqrt hrad_pos.le
  have hd_ab : d = b ^ 2 - a ^ 2 := by dsimp [d]; linarith
  have hexp_half_L : Real.exp (Real.log (v₂ / v₁) / 2) = b / a := by
    have hlog_div : Real.log (v₂ / v₁) = 2 * Real.log (b / a) := by
      have hba_sq : (b / a) ^ 2 = v₂ / v₁ := by rw [div_pow, ha_sq, hb_sq]
      rw [← hba_sq, Real.log_pow]
      ring
    rw [hlog_div, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (div_pos hb_pos ha_pos)]
  have hz₁_z₄ : z₁ ^ 2 - z₄ ^ 2 = Real.log (v₂ / v₁) := by
    dsimp [z₁, z₄]
    have hnum : (a * m - b * τ) ^ 2 - (b * m - a * τ) ^ 2 =
        (b ^ 2 - a ^ 2) * (τ ^ 2 - m ^ 2) := by ring
    rw [div_pow, div_pow, ← sub_div, hnum, ← hd_ab, hτ_sq]
    have : m ^ 2 + d * Real.log (v₂ / v₁) - m ^ 2 = d * Real.log (v₂ / v₁) := by ring
    rw [this]
    field_simp
  have hz₂_z₃ : z₂ ^ 2 - z₃ ^ 2 = Real.log (v₂ / v₁) := by
    dsimp [z₂, z₃]
    have hnum : (a * m + b * τ) ^ 2 - (b * m + a * τ) ^ 2 =
        (b ^ 2 - a ^ 2) * (τ ^ 2 - m ^ 2) := by ring
    rw [div_pow, div_pow, ← sub_div, hnum, ← hd_ab, hτ_sq]
    have : m ^ 2 + d * Real.log (v₂ / v₁) - m ^ 2 = d * Real.log (v₂ / v₁) := by ring
    rw [this]
    field_simp
  have hφ_def : ∀ z : ℝ, φ z = (√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2) := by
    intro z
    simp [φ, gaussianPDFReal_def]
  have hφ₄ : φ z₄ = (b / a) * φ z₁ := by
    rw [hφ_def z₄, hφ_def z₁]
    have hexp : Real.exp (-z₄ ^ 2 / 2) =
        Real.exp (Real.log (v₂ / v₁) / 2) * Real.exp (-z₁ ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith [hz₁_z₄]
    rw [hexp, hexp_half_L]
    ring
  have hφ₂ : φ z₂ = (a / b) * φ z₃ := by
    rw [hφ_def z₂, hφ_def z₃]
    have hexp : Real.exp (-z₂ ^ 2 / 2) =
        (Real.exp (Real.log (v₂ / v₁) / 2))⁻¹ * Real.exp (-z₃ ^ 2 / 2) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      linarith [hz₂_z₃]
    rw [hexp, hexp_half_L, inv_div]
    ring
  have hφ₃ : φ z₃ = (b / a) * φ z₂ := by
    rw [hφ₂]
    field_simp
  have hderiv_simpl :
      (1 / 2 : ℝ) * (φ z₁ * ((a - b * (m / τ)) / d)) -
        (1 / 2 : ℝ) * (φ z₂ * ((a + b * (m / τ)) / d)) +
        (1 / 2 : ℝ) * (φ z₃ * ((b + a * (m / τ)) / d)) -
        (1 / 2 : ℝ) * (φ z₄ * ((b - a * (m / τ)) / d)) =
      -(1 / (2 * a)) * (φ z₁ - φ z₂) := by
    rw [hφ₃, hφ₄]
    have hτ_ne : τ ≠ 0 := hτ_pos.ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hd_ne : d ≠ 0 := hd_pos.ne'
    field_simp [hτ_ne, ha_ne, hd_ne]
    rw [hd_ab]
    ring
  rw [hderiv_simpl]
  have hz_diff : z₁ ^ 2 < z₂ ^ 2 := by
    dsimp [z₁, z₂]
    rw [div_pow, div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hd_pos)]
    have h4 : (a * m + b * τ) ^ 2 - (a * m - b * τ) ^ 2 = 4 * a * b * m * τ := by ring
    have h4pos : 0 < 4 * a * b * m * τ := by positivity
    linarith
  have hφ_lt : φ z₂ < φ z₁ := by
    rw [hφ_def z₂, hφ_def z₁]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ?_
    positivity
  have hpos_pref : 0 < 1 / (2 * a) := by positivity
  nlinarith

/-- Strict antitonicity of $m \mapsto \varphi_{\mathrm{het}}(0, m; v_1, v_2)$ on $[0, \infty)$
for $0 < v_1 < v_2$. -/
theorem strictAntiOn_oneDimBayesOERHet {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₂) :
    StrictAntiOn (fun m ↦ oneDimBayesOERHet 0 m v₁ v₂) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · have hcont_cdf : Continuous stdNormCDF :=
      continuous_iff_continuousAt.mpr fun z ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
    rw [show (fun m ↦ oneDimBayesOERHet 0 m v₁ v₂) =
        fun m ↦
          let s₁ := Real.sqrt v₁
          let s₂ := Real.sqrt v₂
          let d := v₂ - v₁
          let τ := Real.sqrt ((m - 0) ^ 2 + d * Real.log (v₂ / v₁))
          (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m - 0) - s₂ * τ) / d) -
            (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m - 0) + s₂ * τ) / d) +
            (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m - 0) + s₁ * τ) / d) -
            (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m - 0) - s₁ * τ) / d) from
      funext fun m ↦ oneDimBayesOERHet_def 0 m v₁ v₂]
    fun_prop
  · intro m hm
    rw [interior_Ici] at hm
    rw [(hasDerivAt_oneDimBayesOERHet_right hv₁ hv hm).deriv]
    exact deriv_oneDimBayesOERHet_neg hv₁ hv hm

end HeteroscedasticBayesCalculus

section LdaGlobalOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ofLp_toEuclideanLin (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (A.toEuclideanLin v).ofLp i = ∑ j : ι, A i j * v.ofLp j :=
  rfl

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  simp only [PiLp.inner_apply, ofLp_toEuclideanLin, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := by simpa using hA.apply i j
  rw [hji]
  ring

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [ofLp_toEuclideanLin, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma posDef_quadForm_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hpos := hA.re_dotProduct_pos hv_lp
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using hpos

private lemma posDef_quadForm_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (posDef_quadForm_pos hA hv).le

private lemma posDef_toEuclideanLin_inv_cancel {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [← toEuclideanLin_mul_apply, hmul]
  simp

/-- For any nonzero projection direction $\mathbf{v}$, the 1D Bayes optimal error rate under
equal covariance $\boldsymbol{\Sigma}$ is at least the global LDA Bayes optimal error rate
(`arXiv:2510.27593v2`, Section 2.2, `\eqref{eq:lda_oer}`). -/
theorem ldaGlobalOER_le_oneDimBayesOER
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ldaGlobalOER μ₁ μ₂ Sigma ≤
      oneDimBayesOER ⟪v, μ₁⟫ ⟪v, μ₂⟫ ⟪v, Sigma.toEuclideanLin v⟫
        ⟪v, Sigma.toEuclideanLin v⟫ := by
  rw [ldaGlobalOER_def, oneDimBayesOER_of_eq]
  have hmono : StrictMono stdNormCDF :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine hmono.monotone ?_
  set d : EuclideanSpace ℝ ι := μ₂ - μ₁
  set w : EuclideanSpace ℝ ι := Sigma⁻¹.toEuclideanLin d
  have hq_pos : 0 < ⟪v, Sigma.toEuclideanLin v⟫ := posDef_quadForm_pos hSigma hv
  have hle : |⟪v, μ₂⟫ - ⟪v, μ₁⟫| / Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ ≤
      Real.sqrt ⟪d, w⟫ := by
    rw [← inner_sub_right]
    change |⟪v, d⟫| / Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ ≤ Real.sqrt ⟪d, w⟫
    by_cases hd : d = 0
    · simp [hd]
    · have hw_ne : w ≠ 0 := by
        intro hw0
        apply hd
        rw [← posDef_toEuclideanLin_inv_cancel hSigma d]
        change Sigma.toEuclideanLin w = 0
        rw [hw0, map_zero]
      have hSw : Sigma.toEuclideanLin w = d := posDef_toEuclideanLin_inv_cancel hSigma d
      have hdw_pos : 0 < ⟪d, w⟫ := by
        have h1 : ⟪w, Sigma.toEuclideanLin w⟫ = ⟪d, w⟫ := by
          rw [hSw, real_inner_comm]
        rw [← h1]
        exact posDef_quadForm_pos hSigma hw_ne
      have hquad : ∀ t : ℝ, 0 ≤ ⟪v - t • w, Sigma.toEuclideanLin (v - t • w)⟫ :=
        fun t ↦ posDef_quadForm_nonneg hSigma (v - t • w)
      have hexp : ∀ t : ℝ,
          ⟪v - t • w, Sigma.toEuclideanLin (v - t • w)⟫ =
            ⟪v, Sigma.toEuclideanLin v⟫ - 2 * t * ⟪v, d⟫ + t ^ 2 * ⟪d, w⟫ := by
        intro t
        have hsymm : ⟪w, Sigma.toEuclideanLin v⟫ = ⟪v, d⟫ := by
          rw [inner_toEuclideanLin_symm hSigma.isHermitian, hSw, real_inner_comm]
        have hwd : ⟪w, d⟫ = ⟪d, w⟫ := real_inner_comm d w
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, hSw, hsymm, hwd]
        ring
      have hdisc := hquad (⟪v, d⟫ / ⟪d, w⟫)
      rw [hexp] at hdisc
      have hsq_le : ⟪v, d⟫ ^ 2 ≤ ⟪v, Sigma.toEuclideanLin v⟫ * ⟪d, w⟫ := by
        have h1 : ⟪v, Sigma.toEuclideanLin v⟫ -
            2 * (⟪v, d⟫ / ⟪d, w⟫) * ⟪v, d⟫ + (⟪v, d⟫ / ⟪d, w⟫) ^ 2 * ⟪d, w⟫ =
            (⟪v, Sigma.toEuclideanLin v⟫ * ⟪d, w⟫ - ⟪v, d⟫ ^ 2) / ⟪d, w⟫ := by
          field_simp [hdw_pos.ne']
          ring
        rw [h1] at hdisc
        have hnum : 0 ≤ ⟪v, Sigma.toEuclideanLin v⟫ * ⟪d, w⟫ - ⟪v, d⟫ ^ 2 := by
          have := mul_nonneg hdisc hdw_pos.le
          rwa [div_mul_cancel₀ _ hdw_pos.ne'] at this
        linarith
      have hsqrt_le : |⟪v, d⟫| ≤ Real.sqrt ⟪d, w⟫ * Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ := by
        rw [← Real.sqrt_sq_eq_abs, mul_comm, ← Real.sqrt_mul hq_pos.le]
        exact Real.sqrt_le_sqrt hsq_le
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)).mpr hsqrt_le
  linarith

/-- Equality in `ldaGlobalOER_le_oneDimBayesOER` holds whenever $\mathbf{v} = c\,
\boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ for any $c \neq 0$
(`arXiv:2510.27593v2`, Section 2.2, `\eqref{eq:lda_oer}`). -/
theorem ldaGlobalOER_eq_oneDimBayesOER_of_collinear
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι} {c : ℝ} (hc : c ≠ 0)
    (hv : v = c • Sigma⁻¹.toEuclideanLin (μ₂ - μ₁)) :
    oneDimBayesOER ⟪v, μ₁⟫ ⟪v, μ₂⟫ ⟪v, Sigma.toEuclideanLin v⟫
        ⟪v, Sigma.toEuclideanLin v⟫ =
      ldaGlobalOER μ₁ μ₂ Sigma := by
  rw [ldaGlobalOER_def, oneDimBayesOER_of_eq]
  congr 2
  set d : EuclideanSpace ℝ ι := μ₂ - μ₁
  set w : EuclideanSpace ℝ ι := Sigma⁻¹.toEuclideanLin d
  by_cases hd : d = 0
  · have hv0 : v = 0 := by
      change v = c • Sigma⁻¹.toEuclideanLin d at hv
      rw [hv, hd, map_zero, smul_zero]
    simp [hv0, hd]
  · have hw_ne : w ≠ 0 := by
      intro hw0
      apply hd
      rw [← posDef_toEuclideanLin_inv_cancel hSigma d]
      change Sigma.toEuclideanLin w = 0
      rw [hw0, map_zero]
    have hSw : Sigma.toEuclideanLin w = d := posDef_toEuclideanLin_inv_cancel hSigma d
    have hdw_pos : 0 < ⟪d, w⟫ := by
      have h1 : ⟪w, Sigma.toEuclideanLin w⟫ = ⟪d, w⟫ := by
        rw [hSw, real_inner_comm]
      rw [← h1]
      exact posDef_quadForm_pos hSigma hw_ne
    have hnum : |⟪v, μ₂⟫ - ⟪v, μ₁⟫| = |c| * ⟪d, w⟫ := by
      rw [← inner_sub_right]
      change |⟪v, d⟫| = |c| * ⟪d, w⟫
      rw [hv, real_inner_smul_left, real_inner_comm d w, abs_mul, abs_of_pos hdw_pos]
    have hden : Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ = |c| * Real.sqrt ⟪d, w⟫ := by
      have hquad : ⟪v, Sigma.toEuclideanLin v⟫ = c ^ 2 * ⟪d, w⟫ := by
        rw [hv, map_smul, real_inner_smul_left, real_inner_smul_right, hSw, real_inner_comm d w]
        ring
      rw [hquad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hnum, hden]
    have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
    have hsqrt_ne : Real.sqrt ⟪d, w⟫ ≠ 0 := (Real.sqrt_pos.mpr hdw_pos).ne'
    field_simp [hc_abs, hsqrt_ne]
    rw [Real.sq_sqrt hdw_pos.le]

/-- Equality in `ldaGlobalOER_le_oneDimBayesOER` holds for distinct means
$\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$ and $\mathbf{v} \ne \mathbf{0}$ if and only if
$\mathbf{v} = c\,\boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ for some
$c \neq 0$ (`arXiv:2510.27593v2`, Section 2.2, `\eqref{eq:lda_oer}`). -/
theorem ldaGlobalOER_eq_oneDimBayesOER_iff
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ : μ₁ ≠ μ₂)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    oneDimBayesOER ⟪v, μ₁⟫ ⟪v, μ₂⟫ ⟪v, Sigma.toEuclideanLin v⟫
        ⟪v, Sigma.toEuclideanLin v⟫ =
      ldaGlobalOER μ₁ μ₂ Sigma ↔
      ∃ c : ℝ, c ≠ 0 ∧ v = c • Sigma⁻¹.toEuclideanLin (μ₂ - μ₁) := by
  constructor
  · intro heq
    rw [oneDimBayesOER_of_eq, ldaGlobalOER_def] at heq
    have hmono : StrictMono stdNormCDF :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    have harg := hmono.injective heq
    set d : EuclideanSpace ℝ ι := μ₂ - μ₁
    set w : EuclideanSpace ℝ ι := Sigma⁻¹.toEuclideanLin d
    have hd : d ≠ 0 := sub_ne_zero.mpr hμ.symm
    have hSw : Sigma.toEuclideanLin w = d := posDef_toEuclideanLin_inv_cancel hSigma d
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hd
      rw [← hSw, hw0, map_zero]
    have hdw_pos : 0 < ⟪d, w⟫ := by
      have h1 : ⟪w, Sigma.toEuclideanLin w⟫ = ⟪d, w⟫ := by
        rw [hSw, real_inner_comm]
      rw [← h1]
      exact posDef_quadForm_pos hSigma hw_ne
    have hq_pos : 0 < ⟪v, Sigma.toEuclideanLin v⟫ := posDef_quadForm_pos hSigma hv
    have hnorm_eq : |⟪v, d⟫| / Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ = Real.sqrt ⟪d, w⟫ := by
      rw [← inner_sub_right] at harg
      change -(1 / 2 : ℝ) * (|⟪v, d⟫| / Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫) =
        -(1 / 2 : ℝ) * Real.sqrt ⟪d, w⟫ at harg
      linarith
    have hsqrt_q_pos : 0 < Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ := Real.sqrt_pos.mpr hq_pos
    have hmul_eq : |⟪v, d⟫| = Real.sqrt ⟪d, w⟫ * Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ := by
      calc |⟪v, d⟫| = (|⟪v, d⟫| / Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫) *
            Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ :=
          (div_mul_cancel₀ _ hsqrt_q_pos.ne').symm
        _ = Real.sqrt ⟪d, w⟫ * Real.sqrt ⟪v, Sigma.toEuclideanLin v⟫ := by rw [hnorm_eq]
    have hsq_eq : ⟪v, d⟫ ^ 2 = ⟪v, Sigma.toEuclideanLin v⟫ * ⟪d, w⟫ := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hmul_eq
      rw [sq_abs, mul_pow, Real.sq_sqrt hdw_pos.le, Real.sq_sqrt hq_pos.le] at hsq
      exact hsq.trans (mul_comm _ _)
    set t : ℝ := ⟪v, d⟫ / ⟪d, w⟫
    have hexp :
        ⟪v - t • w, Sigma.toEuclideanLin (v - t • w)⟫ =
          ⟪v, Sigma.toEuclideanLin v⟫ - 2 * t * ⟪v, d⟫ + t ^ 2 * ⟪d, w⟫ := by
      have hsymm : ⟪w, Sigma.toEuclideanLin v⟫ = ⟪v, d⟫ := by
        rw [inner_toEuclideanLin_symm hSigma.isHermitian, hSw, real_inner_comm]
      have hwd : ⟪w, d⟫ = ⟪d, w⟫ := real_inner_comm d w
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hSw, hsymm, hwd]
      ring
    have hquad_zero : ⟪v - t • w, Sigma.toEuclideanLin (v - t • w)⟫ = 0 := by
      rw [hexp]
      have h1 : ⟪v, Sigma.toEuclideanLin v⟫ - 2 * t * ⟪v, d⟫ + t ^ 2 * ⟪d, w⟫ =
          (⟪v, Sigma.toEuclideanLin v⟫ * ⟪d, w⟫ - ⟪v, d⟫ ^ 2) / ⟪d, w⟫ := by
        dsimp [t]
        field_simp [hdw_pos.ne']
        ring
      rw [h1, hsq_eq, sub_self, zero_div]
    have hv_eq : v = t • w := by
      by_contra hne
      have hsub_ne : v - t • w ≠ 0 := sub_ne_zero.mpr hne
      have hpos := posDef_quadForm_pos hSigma hsub_ne
      linarith
    have ht_ne : t ≠ 0 := by
      intro ht0
      apply hv
      rw [hv_eq, ht0, zero_smul]
    exact ⟨t, ht_ne, hv_eq⟩
  · rintro ⟨c, hc, hvc⟩
    exact ldaGlobalOER_eq_oneDimBayesOER_of_collinear hSigma μ₁ μ₂ hc hvc

/-- Any nonzero direction $\mathbf{v}$ not collinear with
$\boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ has 1D Bayes optimal error
rate strictly exceeding the global LDA Bayes optimal error rate when
$\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$ (`arXiv:2510.27593v2`, Section 2.2,
`\eqref{eq:lda_oer}`). -/
theorem ldaGlobalOER_lt_oneDimBayesOER_of_not_collinear
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ : μ₁ ≠ μ₂)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0)
    (hnot : ¬ ∃ c : ℝ, v = c • Sigma⁻¹.toEuclideanLin (μ₂ - μ₁)) :
    ldaGlobalOER μ₁ μ₂ Sigma <
      oneDimBayesOER ⟪v, μ₁⟫ ⟪v, μ₂⟫ ⟪v, Sigma.toEuclideanLin v⟫
        ⟪v, Sigma.toEuclideanLin v⟫ := by
  refine lt_of_le_of_ne (ldaGlobalOER_le_oneDimBayesOER hSigma μ₁ μ₂ hv) ?_
  intro heq
  obtain ⟨c, _, hc⟩ := (ldaGlobalOER_eq_oneDimBayesOER_iff hSigma hμ hv).mp heq.symm
  exact hnot ⟨c, hc⟩

end LdaGlobalOptimality

section Theorem2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2 (`thm:T_Bayes`), Part 1**: Under equal covariance matrices
$\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2$ and equal priors $\pi_1 = \pi_2 = 1/2$,
$\Delta_j > \Delta_\ell$ if and only if $\varphi_j < \varphi_\ell$. -/
theorem projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov
    {pi : Fin 2 → ℝ} (hpi0 : pi 0 = 1 / 2) (hpi1 : pi 1 = 1 / 2)
    (μ : Fin 2 → EuclideanSpace ℝ ι) {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma0 : (Sigma 0).PosDef) (hSigma_eq : Sigma 0 = Sigma 1)
    {vⱼ vₗ : EuclideanSpace ℝ ι} (hvⱼ : vⱼ ≠ 0) (hvₗ : vₗ ≠ 0) :
    projectedSNR pi μ Sigma vₗ < projectedSNR pi μ Sigma vⱼ ↔
      oneDimBayesOER ⟪vⱼ, μ 0⟫ ⟪vⱼ, μ 1⟫ ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫
          ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫ <
        oneDimBayesOER ⟪vₗ, μ 0⟫ ⟪vₗ, μ 1⟫ ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫
          ⟪vₗ, (Sigma 1).toEuclideanLin vₗ⟫ := by
  have hsⱼ : 0 < Real.sqrt ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫ :=
    Real.sqrt_pos.mpr (posDef_quadForm_pos hSigma0 hvⱼ)
  have hsₗ : 0 < Real.sqrt ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫ :=
    Real.sqrt_pos.mpr (posDef_quadForm_pos hSigma0 hvₗ)
  have hsnr : ∀ {v : EuclideanSpace ℝ ι},
      projectedSNR pi μ Sigma v =
        |⟪v, μ 1 - μ 0⟫| / Real.sqrt ⟪v, (Sigma 0).toEuclideanLin v⟫ := by
    intro v
    rw [projectedSNR_def, ← hSigma_eq, hpi0, hpi1]
    have hden : (1 / 2 : ℝ) * ⟪v, (Sigma 0).toEuclideanLin v⟫ +
        (1 / 2 : ℝ) * ⟪v, (Sigma 0).toEuclideanLin v⟫ = ⟪v, (Sigma 0).toEuclideanLin v⟫ := by ring
    rw [hden]
  have hoer : ∀ {v : EuclideanSpace ℝ ι},
      oneDimBayesOER ⟪v, μ 0⟫ ⟪v, μ 1⟫ ⟪v, (Sigma 0).toEuclideanLin v⟫
          ⟪v, (Sigma 1).toEuclideanLin v⟫ =
        stdNormCDF (-(1 / 2 : ℝ) *
          (|⟪v, μ 1 - μ 0⟫| / Real.sqrt ⟪v, (Sigma 0).toEuclideanLin v⟫)) := by
    intro v
    rw [← hSigma_eq, oneDimBayesOER_of_eq, inner_sub_right]
  have hmono : StrictMono stdNormCDF :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  rw [hsnr, hsnr, hoer, hoer, hmono.lt_iff_lt, div_lt_div_iff₀ hsₗ hsⱼ]
  constructor <;> intro h
  · have hdiv : |⟪vₗ, μ 1 - μ 0⟫| / Real.sqrt ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫ <
        |⟪vⱼ, μ 1 - μ 0⟫| / Real.sqrt ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫ :=
      (div_lt_div_iff₀ hsₗ hsⱼ).mpr h
    linarith
  · have hdiv : |⟪vₗ, μ 1 - μ 0⟫| / Real.sqrt ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫ <
        |⟪vⱼ, μ 1 - μ 0⟫| / Real.sqrt ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫ := by
      linarith
    exact (div_lt_div_iff₀ hsₗ hsⱼ).mp hdiv

/-- **Theorem 2 (`thm:T_Bayes`), Part 2 (repaired)**: Under heteroscedastic covariances
$\boldsymbol{\Sigma}_1 \ne \boldsymbol{\Sigma}_2$ with equal priors $\pi_1 = \pi_2 = 1/2$, when
the two candidate directions have equal projected variances under both populations
($\mathbf{v}_j^\top \boldsymbol{\Sigma}_1 \mathbf{v}_j =
\mathbf{v}_\ell^\top \boldsymbol{\Sigma}_1 \mathbf{v}_\ell$ and
$\mathbf{v}_j^\top \boldsymbol{\Sigma}_2 \mathbf{v}_j =
\mathbf{v}_\ell^\top \boldsymbol{\Sigma}_2 \mathbf{v}_\ell$),
$\Delta_j > \Delta_\ell$ if and only if $\varphi_j < \varphi_\ell$. -/
theorem projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_proj_var
    {pi : Fin 2 → ℝ} (hpi0 : pi 0 = 1 / 2) (hpi1 : pi 1 = 1 / 2)
    (μ : Fin 2 → EuclideanSpace ℝ ι) {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    {vⱼ vₗ : EuclideanSpace ℝ ι} (hvⱼ : vⱼ ≠ 0) (hvₗ : vₗ ≠ 0)
    (hvar0 : ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫ = ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫)
    (hvar1 : ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫ = ⟪vₗ, (Sigma 1).toEuclideanLin vₗ⟫) :
    projectedSNR pi μ Sigma vₗ < projectedSNR pi μ Sigma vⱼ ↔
      oneDimBayesOER ⟪vⱼ, μ 0⟫ ⟪vⱼ, μ 1⟫ ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫
          ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫ <
        oneDimBayesOER ⟪vₗ, μ 0⟫ ⟪vₗ, μ 1⟫ ⟪vₗ, (Sigma 0).toEuclideanLin vₗ⟫
          ⟪vₗ, (Sigma 1).toEuclideanLin vₗ⟫ := by
  set w₀ := ⟪vⱼ, (Sigma 0).toEuclideanLin vⱼ⟫
  set w₁ := ⟪vⱼ, (Sigma 1).toEuclideanLin vⱼ⟫
  have hw₀_pos : 0 < w₀ := by
    rw [hvar0]
    exact posDef_quadForm_pos (hSigma 0) hvₗ
  have hw₁_pos : 0 < w₁ := posDef_quadForm_pos (hSigma 1) hvⱼ
  have hden_pos : 0 < Real.sqrt (pi 1 * w₁ + pi 0 * w₀) := by
    rw [hpi0, hpi1]
    positivity
  have hsnr_iff :
      projectedSNR pi μ Sigma vₗ < projectedSNR pi μ Sigma vⱼ ↔
        |⟪vₗ, μ 1⟫ - ⟪vₗ, μ 0⟫| < |⟪vⱼ, μ 1⟫ - ⟪vⱼ, μ 0⟫| := by
    simp only [projectedSNR_def, ← hvar0, ← hvar1, ← inner_sub_right]
    exact div_lt_div_iff_of_pos_right hden_pos
  rw [hsnr_iff, ← hvar0, ← hvar1]
  rcases lt_trichotomy w₀ w₁ with hlt | heq | hgt
  · rw [oneDimBayesOER_of_lt hlt, oneDimBayesOER_of_lt hlt,
      oneDimBayesOERHet_even ⟪vⱼ, μ 0⟫ ⟪vⱼ, μ 1⟫ w₀ w₁,
      oneDimBayesOERHet_even ⟪vₗ, μ 0⟫ ⟪vₗ, μ 1⟫ w₀ w₁]
    exact ((strictAntiOn_oneDimBayesOERHet hw₀_pos hlt).lt_iff_gt
      (abs_nonneg _) (abs_nonneg _)).symm
  · rw [heq, oneDimBayesOER_of_eq, oneDimBayesOER_of_eq]
    have hmono : StrictMono stdNormCDF :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    rw [hmono.lt_iff_lt]
    have hsqrt_pos : 0 < Real.sqrt w₁ := Real.sqrt_pos.mpr hw₁_pos
    constructor <;> intro h
    · have : |⟪vₗ, μ 1⟫ - ⟪vₗ, μ 0⟫| / Real.sqrt w₁ < |⟪vⱼ, μ 1⟫ - ⟪vⱼ, μ 0⟫| / Real.sqrt w₁ :=
        div_lt_div_of_pos_right h hsqrt_pos
      linarith
    · have : |⟪vₗ, μ 1⟫ - ⟪vₗ, μ 0⟫| / Real.sqrt w₁ < |⟪vⱼ, μ 1⟫ - ⟪vⱼ, μ 0⟫| / Real.sqrt w₁ := by
        linarith
      exact (div_lt_div_iff_of_pos_right hsqrt_pos).mp this
  · rw [oneDimBayesOER_of_gt hgt, oneDimBayesOER_of_gt hgt,
      oneDimBayesOERHet_even ⟪vⱼ, μ 1⟫ ⟪vⱼ, μ 0⟫ w₁ w₀,
      oneDimBayesOERHet_even ⟪vₗ, μ 1⟫ ⟪vₗ, μ 0⟫ w₁ w₀,
      abs_sub_comm ⟪vⱼ, μ 0⟫ ⟪vⱼ, μ 1⟫, abs_sub_comm ⟪vₗ, μ 0⟫ ⟪vₗ, μ 1⟫]
    exact ((strictAntiOn_oneDimBayesOERHet hw₁_pos hgt).lt_iff_gt
      (abs_nonneg _) (abs_nonneg _)).symm

end Theorem2

section IllustrativeExample

/-- Covariance matrix $\boldsymbol{\Sigma}_X = \mathrm{diag}(3, 2, 1)$ in the illustrative
example of Section 3.1. -/
@[expose] def illExampleCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![3, 2, 1]

lemma illExampleCov_def : illExampleCov = Matrix.diagonal ![3, 2, 1] :=
  rfl

/-- Mean vector $\boldsymbol{\mu}_1 = (0, \varepsilon, \alpha)^\top$ in Section 3.1. -/
@[expose] def illExampleMean1 (eps alpha : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, eps, alpha]

lemma illExampleMean1_def (eps alpha : ℝ) :
    illExampleMean1 eps alpha = WithLp.toLp 2 ![0, eps, alpha] :=
  rfl

/-- Mean vector $\boldsymbol{\mu}_2 = (0, 0, 0)^\top$ in Section 3.1. -/
@[expose] def illExampleMean2 : EuclideanSpace ℝ (Fin 3) :=
  0

lemma illExampleMean2_def : illExampleMean2 = 0 :=
  rfl

/-- Standard coordinate eigenvectors $\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3$ of
$\boldsymbol{\Sigma}_X = \mathrm{diag}(3, 2, 1)$. -/
@[expose] def illExampleDir (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ j

lemma illExampleDir_def (j : Fin 3) :
    illExampleDir j = EuclideanSpace.basisFun (Fin 3) ℝ j :=
  rfl

lemma illExampleCov_posDef : illExampleCov.PosDef := by
  rw [illExampleCov, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

lemma illExampleCov_mul_dir (j : Fin 3) :
    illExampleCov.toEuclideanLin (illExampleDir j) = (![3, 2, 1] j) • illExampleDir j := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [illExampleCov, illExampleDir, Matrix.mulVec_diagonal]

/-- Closed-form projected SNR values $\Delta_1 = 0$, $\Delta_2 = |\varepsilon| / \sqrt{2}$, and
$\Delta_3 = |\alpha|$ in the Section 3.1 illustrative example. -/
theorem illExample_projectedSNR (eps alpha : ℝ) :
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![illExampleMean1 eps alpha, illExampleMean2]
    let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ illExampleCov
    projectedSNR pi μ Sigma (illExampleDir 0) = 0 ∧
      projectedSNR pi μ Sigma (illExampleDir 1) = |eps| / Real.sqrt 2 ∧
      projectedSNR pi μ Sigma (illExampleDir 2) = |alpha| := by
  intro pi μ Sigma
  refine ⟨?_, ?_, ?_⟩
  · simp [projectedSNR_def, pi, μ, Sigma, illExampleMean1, illExampleMean2, illExampleDir,
      PiLp.inner_apply]
  · have hnum : |⟪illExampleDir 1, μ 1 - μ 0⟫| = |eps| := by
      simp [μ, illExampleMean1, illExampleMean2, illExampleDir, PiLp.inner_apply, abs_neg]
    have hden : pi 1 * ⟪illExampleDir 1, (Sigma 1).toEuclideanLin (illExampleDir 1)⟫ +
        pi 0 * ⟪illExampleDir 1, (Sigma 0).toEuclideanLin (illExampleDir 1)⟫ = 2 := by
      simp [pi, Sigma, illExampleCov, illExampleDir, Matrix.mulVec_diagonal, PiLp.inner_apply]
      norm_num
    rw [projectedSNR_def, hnum, hden]
  · have hnum : |⟪illExampleDir 2, μ 1 - μ 0⟫| = |alpha| := by
      simp [μ, illExampleMean1, illExampleMean2, illExampleDir, PiLp.inner_apply, abs_neg]
    have hden : pi 1 * ⟪illExampleDir 2, (Sigma 1).toEuclideanLin (illExampleDir 2)⟫ +
        pi 0 * ⟪illExampleDir 2, (Sigma 0).toEuclideanLin (illExampleDir 2)⟫ = 1 := by
      simp [pi, Sigma, illExampleCov, illExampleDir, Matrix.mulVec_diagonal, PiLp.inner_apply]
      norm_num
    rw [projectedSNR_def, hnum, hden, Real.sqrt_one, div_one]

/-- When $0 < |\varepsilon|$ and $|\varepsilon| < \sqrt{2}\,|\alpha|$ (in particular for
$0 < |\varepsilon| \le |\alpha|$), the projected SNRs satisfy $\Delta_3 > \Delta_2 > \Delta_1$,
reversing the eigenvalue order $\lambda_1 = 3 > \lambda_2 = 2 > \lambda_3 = 1$. -/
theorem illExample_strict_order {eps alpha : ℝ} (heps : 0 < |eps|)
    (hlt : |eps| < Real.sqrt 2 * |alpha|) :
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![illExampleMean1 eps alpha, illExampleMean2]
    let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ illExampleCov
    projectedSNR pi μ Sigma (illExampleDir 0) < projectedSNR pi μ Sigma (illExampleDir 1) ∧
      projectedSNR pi μ Sigma (illExampleDir 1) < projectedSNR pi μ Sigma (illExampleDir 2) := by
  intro pi μ Sigma
  obtain ⟨h0, h1, h2⟩ := illExample_projectedSNR eps alpha
  change projectedSNR pi μ Sigma (illExampleDir 0) = 0 at h0
  change projectedSNR pi μ Sigma (illExampleDir 1) = |eps| / Real.sqrt 2 at h1
  change projectedSNR pi μ Sigma (illExampleDir 2) = |alpha| at h2
  rw [h0, h1, h2]
  refine ⟨by positivity, ?_⟩
  rwa [div_lt_iff₀ (by positivity), mul_comm]

/-- When $0 < |\varepsilon|$ and $|\varepsilon| < \sqrt{2}\,|\alpha|$, the 1D Bayes optimal error
rates in the Section 3.1 illustrative example satisfy $\varphi_3 < \varphi_2 < \varphi_1$ (via
Theorem 2 Part 1, `projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov`). -/
theorem illExample_bayesOER_strict_order {eps alpha : ℝ} (heps : 0 < |eps|)
    (hlt : |eps| < Real.sqrt 2 * |alpha|) :
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![illExampleMean1 eps alpha, illExampleMean2]
    let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ illExampleCov
    oneDimBayesOER ⟪illExampleDir 2, μ 0⟫ ⟪illExampleDir 2, μ 1⟫
        ⟪illExampleDir 2, (Sigma 0).toEuclideanLin (illExampleDir 2)⟫
        ⟪illExampleDir 2, (Sigma 1).toEuclideanLin (illExampleDir 2)⟫ <
      oneDimBayesOER ⟪illExampleDir 1, μ 0⟫ ⟪illExampleDir 1, μ 1⟫
        ⟪illExampleDir 1, (Sigma 0).toEuclideanLin (illExampleDir 1)⟫
        ⟪illExampleDir 1, (Sigma 1).toEuclideanLin (illExampleDir 1)⟫ ∧
    oneDimBayesOER ⟪illExampleDir 1, μ 0⟫ ⟪illExampleDir 1, μ 1⟫
        ⟪illExampleDir 1, (Sigma 0).toEuclideanLin (illExampleDir 1)⟫
        ⟪illExampleDir 1, (Sigma 1).toEuclideanLin (illExampleDir 1)⟫ <
      oneDimBayesOER ⟪illExampleDir 0, μ 0⟫ ⟪illExampleDir 0, μ 1⟫
        ⟪illExampleDir 0, (Sigma 0).toEuclideanLin (illExampleDir 0)⟫
        ⟪illExampleDir 0, (Sigma 1).toEuclideanLin (illExampleDir 0)⟫ := by
  intro μ Sigma
  obtain ⟨h01, h12⟩ := illExample_strict_order heps hlt
  have hne : ∀ j : Fin 3, illExampleDir j ≠ 0 := fun j ↦
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero j
  refine ⟨?_, ?_⟩
  · exact (projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov (pi := fun _ ↦ 1 / 2) rfl rfl μ
      illExampleCov_posDef rfl (hne 2) (hne 1)).mp h12
  · exact (projectedSNR_gt_iff_oneDimBayesOER_lt_of_eq_cov (pi := fun _ ↦ 1 / 2) rfl rfl μ
      illExampleCov_posDef rfl (hne 1) (hne 0)).mp h01

end IllustrativeExample

end Papers.arxiv_2510_27593
