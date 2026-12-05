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
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Discriminant Subspaces, Pooled Covariance Equivalence, and CDS Alignment

Formalizes the discriminant-subspace characterizations and alignment results of Boonstra, Kim,
and Young (`arXiv:2510.27593v2`), Sections 2.2, 3.2, and 4:

- Exact log-likelihood-ratio decomposition for multivariate normal populations under QDA and LDA,
  including exact agreement of the `v2` LDA rule `\eqref{eq:lda}` (`lda_formula_eq_true_log_ratio`).
- **Lemma 1 (`lem:qda_cds`)**: Under the heteroscedastic normal population model,
  $\mathcal{S}_{Y \mid \mathbf{X}} = \mathcal{L} \sqcup \mathcal{Q}$ holds unconditionally
  (`qda_centralSubspace_eq`), while $\mathcal{S}_{D(Y \mid \mathbf{X})} =
  \mathcal{L} \sqcup \mathcal{Q}$ holds under the repaired non-dominance /
  unique-Bayes-optimality hypothesis `hUnique` (`qda_centralDiscriminantSubspace_eq`,
  `qda_centralDiscriminantSubspace_eq_lda_sup_quad`). In the binary ($H = 2$) equal-prior
  ($\pi_0 = \pi_1 = 1/2$) heteroscedastic setting, `hUnique` holds automatically whenever
  $\boldsymbol{\mu}_0 \ne \boldsymbol{\mu}_1$ (`unique_bayesOptimal_of_two_eq_prior_ne_mean`).
- **Lemma 2 (`lem:lda_cds`)**: Under equal covariance matrices $\boldsymbol{\Sigma}_1 = \cdots =
  \boldsymbol{\Sigma}_H = \boldsymbol{\Sigma}$,
  $\mathcal{S}_{Y \mid \mathbf{X}} = \mathcal{S}_{D(Y \mid \mathbf{X})} = \mathcal{B}$
  (unconditionally, without non-dominance).
- **Lemma 3 (`lem:L_and_B`)**: For the pooled covariance $\boldsymbol{\Sigma} = \sum_{h=1}^H \pi_h
  \boldsymbol{\Sigma}_h$, $\mathcal{L} \sqcup \mathcal{Q} = \mathcal{B} \sqcup \mathcal{Q}$
  (unconditionally).
- **Theorem 1 (`thm:T_CDS`)**: For a binary response ($H = 2$), if $\Delta_j \ne 0$, then
  $\boldsymbol{\Sigma} \mathbf{v}_j \not\perp \mathcal{S}_{D(Y \mid \mathbf{X})}$ holds
  unconditionally in the homoscedastic specialization
  (`projectedSNR_ne_zero_not_ortho_cds_of_eq_cov`), unconditionally for equal priors
  $\pi_0 = \pi_1 = 1/2$ even in the heteroscedastic setting
  (`projectedSNR_ne_zero_not_ortho_cds_of_two_eq_prior`), and under the repaired non-dominance /
  unique-Bayes-optimality hypothesis `hUnique` in the general heteroscedastic setting
  (`projectedSNR_ne_zero_not_ortho_cds`).

## Main declarations

- `Papers.arxiv_2510_27593.log_prior_mul_normalPopDensities_sub`,
  `Papers.arxiv_2510_27593.lda_formula_eq_true_log_ratio`.
- `Papers.arxiv_2510_27593.qda_sup_le_of_isDensityDRS`,
  `Papers.arxiv_2510_27593.qda_centralSubspace_eq`,
  `Papers.arxiv_2510_27593.qda_centralDiscriminantSubspace_eq` (Lemma 1).
- `Papers.arxiv_2510_27593.lda_centralSubspace_eq`,
  `Papers.arxiv_2510_27593.lda_centralDiscriminantSubspace_eq` (Lemma 2, unconditionally
  without non-dominance).
- `Papers.arxiv_2510_27593.qda_linear_sup_quad_eq_lda_sup_quad` (Lemma 3),
  `Papers.arxiv_2510_27593.qda_centralDiscriminantSubspace_eq_lda_sup_quad`,
  `Papers.arxiv_2510_27593.qda_centralSubspace_eq_lda_sup_quad`.
- `Papers.arxiv_2510_27593.unique_bayesOptimal_of_two_eq_cov_eq_prior`,
  `Papers.arxiv_2510_27593.unique_bayesOptimal_of_two_eq_prior_ne_mean`.
- `Papers.arxiv_2510_27593.projectedSNR_ne_zero_not_ortho_cds` (Theorem 1),
  `Papers.arxiv_2510_27593.projectedSNR_ne_zero_not_ortho_cds_of_eq_cov`,
  `Papers.arxiv_2510_27593.projectedSNR_ne_zero_not_ortho_cds_of_two_eq_prior`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`):
- Section 2.2 (`\eqref{eq:lda}`): `lda_formula_eq_true_log_ratio`, `qda_centralSubspace_eq`,
  `qda_centralDiscriminantSubspace_eq`, `lda_centralSubspace_eq`,
  `lda_centralDiscriminantSubspace_eq`, `qda_linear_sup_quad_eq_lda_sup_quad`,
  `qda_centralDiscriminantSubspace_eq_lda_sup_quad`, `qda_centralSubspace_eq_lda_sup_quad`.
- Section 3.2: `projectedSNR_ne_zero_not_ortho_cds`,
  `projectedSNR_ne_zero_not_ortho_cds_of_eq_cov`,
  `projectedSNR_ne_zero_not_ortho_cds_of_two_eq_prior`.

## Source notes

See `Papers/arxiv_2510_27593/Counterexamples.lean` and `Papers/arxiv_2510_27593/README.md`
(`## Formalization Notes` #1, #4) for sign discrepancies in the intermediate QDA expansions
`\eqref{eq:qda_og}` and `\eqref{eq:qda}` in Section 2.2 and for the non-dominance counterexample
(`\eqref{eq:lda}` was fixed by the authors in `v2` and matches the true homoscedastic
log-posterior ratio, verified by `lda_formula_eq_true_log_ratio`). Lemmas 2–3, the
central-subspace equality of Lemma 1 (`qda_centralSubspace_eq`,
`qda_centralSubspace_eq_lda_sup_quad`), the homoscedastic specialization of Theorem 1
(`projectedSNR_ne_zero_not_ortho_cds_of_eq_cov`), and the equal-prior binary heteroscedastic
specialization of Theorem 1 (`projectedSNR_ne_zero_not_ortho_cds_of_two_eq_prior`, via
`unique_bayesOptimal_of_two_eq_prior_ne_mean`) hold unconditionally, whereas general
heteroscedastic Lemma 1 (`qda_centralDiscriminantSubspace_eq`,
`qda_centralDiscriminantSubspace_eq_lda_sup_quad`) and general heteroscedastic Theorem 1
(`projectedSNR_ne_zero_not_ortho_cds`) require the non-dominance / unique-Bayes-optimality
hypothesis `hUnique` (with unguarded heteroscedastic statements refuted in `Counterexamples.lean`
and documented in `README.md` `## Formalization Notes` #4).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

section NormalLogRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ofLp_toEuclideanLin (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (A.toEuclideanLin v).ofLp i = ∑ j : ι, A i j * v.ofLp j :=
  rfl

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  simp only [PiLp.inner_apply, ofLp_toEuclideanLin, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply j i]
  ring

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [ofLp_toEuclideanLin, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact log-likelihood ratio $\log(\pi_h f_h(x)) - \log(\pi_0 f_0(x))$ under the multivariate
normal population model with positive priors and positive-definite covariance matrices. -/
lemma log_prior_mul_normalPopDensities_sub {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (h : Fin H) (x : EuclideanSpace ℝ ι) :
    Real.log (pi h * normalPopDensities μ Sigma h x) -
      Real.log (pi 0 * normalPopDensities μ Sigma 0 x) =
      (Real.log (pi h) - (1 / 2 : ℝ) * Real.log (Sigma h).det -
        (1 / 2 : ℝ) * ⟪μ h, (Sigma h)⁻¹.toEuclideanLin (μ h)⟫) -
      (Real.log (pi 0) - (1 / 2 : ℝ) * Real.log (Sigma 0).det -
        (1 / 2 : ℝ) * ⟪μ 0, (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫) +
      ⟪x, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ -
      (1 / 2 : ℝ) * ⟪x, ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin x⟫ := by
  have hlog : ∀ k : Fin H,
      Real.log (pi k * normalPopDensities μ Sigma k x) =
        Real.log (pi k) + (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (Sigma k).det -
        (1 / 2 : ℝ) * ⟪x - μ k, (Sigma k)⁻¹.toEuclideanLin (x - μ k)⟫ := by
    intro k
    have hdet : 0 < (Sigma k).det := (hSigma k).det_pos
    have hf : 0 < normalPopDensities μ Sigma k x :=
      TauCeti.Probability.multivariateGaussianPDFReal_pos hdet (μ k) x
    rw [normalPopDensities_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul (hpi k).ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
    ring
  have hquad : ∀ k : Fin H,
      ⟪x - μ k, (Sigma k)⁻¹.toEuclideanLin (x - μ k)⟫ =
        ⟪x, (Sigma k)⁻¹.toEuclideanLin x⟫ - 2 * ⟪x, (Sigma k)⁻¹.toEuclideanLin (μ k)⟫ +
        ⟪μ k, (Sigma k)⁻¹.toEuclideanLin (μ k)⟫ := by
    intro k
    have hsymm : ((Sigma k)⁻¹).IsSymm := (hSigma k).inv.isHermitian
    have hadj : ⟪μ k, (Sigma k)⁻¹.toEuclideanLin x⟫ = ⟪x, (Sigma k)⁻¹.toEuclideanLin (μ k)⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_symm hsymm]
    simp only [map_sub, inner_sub_left, inner_sub_right, hadj]
    ring
  rw [hlog h, hlog 0, hquad h, hquad 0]
  simp only [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]
  ring

/-- Exact homoscedastic LDA log-posterior ratio (`arXiv:2510.27593v2`, Section 2.2,
`\eqref{eq:lda}`): when $\boldsymbol{\Sigma}_1 = \cdots = \boldsymbol{\Sigma}_H =
\boldsymbol{\Sigma}$, the printed score
$\log(\pi_h / \pi_1) + (\boldsymbol{\mu}_h - \boldsymbol{\mu}_1)^\top \boldsymbol{\Sigma}^{-1}
(\mathbf{x} - \frac{1}{2}(\boldsymbol{\mu}_h + \boldsymbol{\mu}_1))$ equals the true
log-likelihood ratio $\log(\pi_h f_h(\mathbf{x})) - \log(\pi_1 f_1(\mathbf{x}))$. -/
theorem lda_formula_eq_true_log_ratio {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma₀ : Matrix ι ι ℝ} (hSigma₀ : Sigma₀.PosDef)
    (h : Fin H) (x : EuclideanSpace ℝ ι) :
    Real.log (pi h / pi 0) +
      ⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin (x - (1 / 2 : ℝ) • (μ h + μ 0))⟫ =
      Real.log (pi h * normalPopDensities μ (fun _ ↦ Sigma₀) h x) -
        Real.log (pi 0 * normalPopDensities μ (fun _ ↦ Sigma₀) 0 x) := by
  rw [log_prior_mul_normalPopDensities_sub hpi (fun _ ↦ hSigma₀) h x]
  have hsymm : Sigma₀⁻¹.IsSymm := hSigma₀.inv.isHermitian
  have hlog_div : Real.log (pi h / pi 0) = Real.log (pi h) - Real.log (pi 0) :=
    Real.log_div (hpi h).ne' (hpi 0).ne'
  have hzero : ⟪x, (Sigma₀⁻¹ - Sigma₀⁻¹).toEuclideanLin x⟫ = 0 := by simp
  have hlin_x :
      ⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin x⟫ =
        ⟪x, Sigma₀⁻¹.toEuclideanLin (μ h) - Sigma₀⁻¹.toEuclideanLin (μ 0)⟫ := by
    rw [inner_toEuclideanLin_symm hsymm, real_inner_comm, map_sub]
  have hcross : ⟪μ h, Sigma₀⁻¹.toEuclideanLin (μ 0)⟫ = ⟪μ 0, Sigma₀⁻¹.toEuclideanLin (μ h)⟫ := by
    rw [inner_toEuclideanLin_symm hsymm, real_inner_comm]
  have h1 :
      ⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin (x - (1 / 2 : ℝ) • (μ h + μ 0))⟫ =
        ⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin x⟫ -
          (1 / 2 : ℝ) * (⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin (μ h)⟫ +
            ⟪μ h - μ 0, Sigma₀⁻¹.toEuclideanLin (μ 0)⟫) := by
    simp only [map_sub, map_smul, map_add, inner_sub_right, inner_smul_right, inner_add_right]
  rw [hlog_div, hzero, mul_zero, sub_zero, h1, hlin_x, inner_sub_left, inner_sub_left, hcross]
  ring

/-- On `S₀ = ℒ ⊔ 𝒬`, the log-likelihood ratio between class `h` and class `0` is invariant under
orthogonal projection onto `S₀`. -/
lemma log_prior_mul_normalPopDensities_sub_starProjection {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (h : Fin H) (x : EuclideanSpace ℝ ι) :
    let S₀ := qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma
    Real.log (pi h * normalPopDensities μ Sigma h x) -
      Real.log (pi 0 * normalPopDensities μ Sigma 0 x) =
    Real.log (pi h * normalPopDensities μ Sigma h (S₀.starProjection x)) -
      Real.log (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x)) := by
  intro S₀
  set p : EuclideanSpace ℝ ι := S₀.starProjection x
  set w : EuclideanSpace ℝ ι := x - p
  have hw_orth : w ∈ S₀ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hx_eq : x = p + w := (add_sub_cancel p x).symm
  have hlin_mem : (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0) ∈ S₀ :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨h, rfl⟩)
  have hlin_orth : ⟪w, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hlin_mem hw_orth
  set Q := ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin
  have hQ_range : LinearMap.range Q ≤ S₀ :=
    le_trans
      (le_iSup (fun k : Fin H ↦ LinearMap.range ((Sigma k)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin) h)
      le_sup_right
  have hQ_symm : ((Sigma h)⁻¹ - (Sigma 0)⁻¹).IsSymm :=
    (hSigma h).inv.isHermitian.sub (hSigma 0).inv.isHermitian
  have hQw : Q w = 0 := by
    apply ext_inner_left ℝ
    intro u
    rw [inner_zero_right, inner_toEuclideanLin_symm hQ_symm]
    exact Submodule.inner_right_of_mem_orthogonal (hQ_range ⟨u, rfl⟩) hw_orth
  have hQp_orth : ⟪w, Q p⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hQ_range ⟨p, rfl⟩) hw_orth
  have hlin_eq :
      ⟪x, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ =
        ⟪p, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ := by
    conv_lhs => rw [hx_eq]
    rw [inner_add_left, hlin_orth, add_zero]
  have hquad_eq : ⟪x, Q x⟫ = ⟪p, Q p⟫ := by
    conv_lhs => rw [hx_eq]
    rw [map_add, hQw, add_zero, inner_add_left, hQp_orth, add_zero]
  rw [log_prior_mul_normalPopDensities_sub hpi hSigma h x,
    log_prior_mul_normalPopDensities_sub hpi hSigma h p, hlin_eq, hquad_eq]

/-- `ℒ ⊔ 𝒬` is a dimension reduction subspace under the multivariate normal population model. -/
theorem qda_sup_isDensityDRS {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef) :
    IsDensityDRS pi (normalPopDensities μ Sigma)
      (qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma) := by
  intro h x
  set S₀ := qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma
  have hpos : ∀ (k : Fin H) (y : EuclideanSpace ℝ ι),
      0 < pi k * normalPopDensities μ Sigma k y := fun k y ↦
    mul_pos (hpi k)
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma k).det_pos (μ k) y)
  have hratio : ∀ k : Fin H,
      (pi k * normalPopDensities μ Sigma k x) / (pi 0 * normalPopDensities μ Sigma 0 x) =
        (pi k * normalPopDensities μ Sigma k (S₀.starProjection x)) /
          (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x)) := by
    intro k
    have hlog :=
      @log_prior_mul_normalPopDensities_sub_starProjection _ _ _ _ _ pi hpi μ Sigma hSigma k x
    have h1 := Real.log_div (hpos k x).ne' (hpos 0 x).ne'
    have h2 := Real.log_div (hpos k (S₀.starProjection x)).ne'
      (hpos 0 (S₀.starProjection x)).ne'
    exact Real.log_injOn_pos (div_pos (hpos k x) (hpos 0 x))
      (div_pos (hpos k (S₀.starProjection x)) (hpos 0 (S₀.starProjection x)))
      (by linarith)
  simp only [bayesPosterior_apply]
  have hden1 : (pi 0 * normalPopDensities μ Sigma 0 x) ≠ 0 := (hpos 0 x).ne'
  have hden2 : (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x)) ≠ 0 :=
    (hpos 0 (S₀.starProjection x)).ne'
  have hsum_ratio :
      (∑ k : Fin H, pi k * normalPopDensities μ Sigma k x) /
        (pi 0 * normalPopDensities μ Sigma 0 x) =
        (∑ k : Fin H, pi k * normalPopDensities μ Sigma k (S₀.starProjection x)) /
          (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x)) := by
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ hratio k
  calc (pi h * normalPopDensities μ Sigma h x) / ∑ k : Fin H, pi k * normalPopDensities μ Sigma k x
    _ = ((pi h * normalPopDensities μ Sigma h x) / (pi 0 * normalPopDensities μ Sigma 0 x)) /
          ((∑ k : Fin H, pi k * normalPopDensities μ Sigma k x) /
            (pi 0 * normalPopDensities μ Sigma 0 x)) := by
          rw [div_div_div_cancel_right₀ hden1]
    _ = ((pi h * normalPopDensities μ Sigma h (S₀.starProjection x)) /
            (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x))) /
          ((∑ k : Fin H, pi k * normalPopDensities μ Sigma k (S₀.starProjection x)) /
            (pi 0 * normalPopDensities μ Sigma 0 (S₀.starProjection x))) := by
          rw [hratio h, hsum_ratio]
    _ = (pi h * normalPopDensities μ Sigma h (S₀.starProjection x)) /
          ∑ k : Fin H, pi k * normalPopDensities μ Sigma k (S₀.starProjection x) := by
          rw [div_div_div_cancel_right₀ hden2]

end NormalLogRatio

section Lemma123

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadratic_nonneg_all_real (a b c : ℝ) (h : ∀ s : ℝ, 0 ≤ a + b * s - c * s ^ 2) :
    c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < c := hc
  set u := Real.sqrt (|a| + 1) + 1
  set s := (|b| + u) / c + u
  have hu_pos : 0 < u := by positivity
  have hu_lt_s : u < s := by
    have : 0 < (|b| + u) / c := by positivity
    linarith
  have hs_pos : 0 < s := hu_pos.trans hu_lt_s
  have hcs_gt : |b| + u < c * s := by
    have : c * s = |b| + u + c * u := by
      dsimp [s]
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']
    have hcu : 0 < c * u := mul_pos hpos hu_pos
    linarith
  have ha_lt_usq : |a| + 1 < u ^ 2 := by
    have ha1 : 0 ≤ |a| + 1 := by positivity
    have hsr_nonneg : 0 ≤ Real.sqrt (|a| + 1) := Real.sqrt_nonneg _
    have hsr_sq : Real.sqrt (|a| + 1) ^ 2 = |a| + 1 := Real.sq_sqrt ha1
    dsimp [u]
    nlinarith
  have h1 : |a| + 1 < (c * s - |b|) * s := by
    have hdiff : u < c * s - |b| := by linarith
    have husq_lt : u ^ 2 < u * s := by nlinarith
    have hprod2 : 0 < (c * s - |b| - u) * s := by positivity
    nlinarith
  have h3 := h s
  have ha : a ≤ |a| := le_abs_self a
  have hb : b * s ≤ |b| * s := mul_le_mul_of_nonneg_right (le_abs_self b) hs_pos.le
  have hsq_eq : (c * s - |b|) * s = c * s ^ 2 - |b| * s := by ring
  linarith

private lemma quadratic_nonpos_all_real (a b c : ℝ) (hc0 : 0 ≤ c)
    (h : ∀ s : ℝ, a + b * s + c * s ^ 2 ≤ 0) :
    c = 0 ∧ b = 0 := by
  have hc_le : c ≤ 0 := quadratic_nonneg_all_real (-a) (-b) c fun s ↦ by linarith [h s]
  have hc_zero : c = 0 := le_antisymm hc_le hc0
  refine ⟨hc_zero, ?_⟩
  by_contra hb
  set s := (|a| + 1) / b
  have h3 := h s
  rw [hc_zero] at h3
  have hbs : b * s = |a| + 1 := mul_div_cancel₀ _ hb
  linarith [neg_abs_le a]

private lemma continuous_normalPopDensities {H : ℕ}
    (μ : Fin H → EuclideanSpace ℝ ι) (Sigma : Fin H → Matrix ι ι ℝ) (k : Fin H) :
    Continuous (normalPopDensities μ Sigma k) := by
  rw [show normalPopDensities μ Sigma k =
    fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ k) (Sigma k) x from
    funext fun x ↦ normalPopDensities_apply μ Sigma k x]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  fun_prop

omit [DecidableEq ι] in
private lemma inner_starProjection_eq_right (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, S.starProjection v⟫ = ⟪S.starProjection u, v⟫ := by
  have hu : u - S.starProjection u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hv : v - S.starProjection v ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h1 : ⟪u - S.starProjection u, S.starProjection v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem S v) hu
  have h2 : ⟪S.starProjection u, v - S.starProjection v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S u) hv
  calc ⟪u, S.starProjection v⟫
    _ = ⟪(u - S.starProjection u) + S.starProjection u, S.starProjection v⟫ := by
        rw [sub_add_cancel]
    _ = ⟪S.starProjection u, S.starProjection v⟫ := by
        rw [inner_add_left, h1, zero_add]
    _ = ⟪S.starProjection u, S.starProjection v + (v - S.starProjection v)⟫ := by
        rw [inner_add_right, h2, add_zero]
    _ = ⟪S.starProjection u, v⟫ := by rw [add_sub_cancel]

omit [DecidableEq ι] in
private lemma starProjection_eq_zero_of_mem_orthogonal (S : Submodule ℝ (EuclideanSpace ℝ ι))
    {w : EuclideanSpace ℝ ι} (hw : w ∈ Sᗮ) :
    S.starProjection w = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_zero_right, inner_starProjection_eq_right]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S u) hw

/-- Every dimension reduction subspace contains `ℒ ⊔ 𝒬` under the heteroscedastic normal
population model, without requiring any unique-optimality condition. -/
theorem qda_sup_le_of_isDensityDRS {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hS : IsDensityDRS pi (normalPopDensities μ Sigma) S) :
    qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ≤ S := by
  have horth_all : ∀ (h : Fin H) (w : EuclideanSpace ℝ ι), w ∈ Sᗮ →
      ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin w = 0 ∧
        ⟪w, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ = 0 := by
    intro h w hw
    set Q := ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin
    set l := (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)
    have hQ_symm : ((Sigma h)⁻¹ - (Sigma 0)⁻¹).IsSymm :=
      (hSigma h).inv.isHermitian.sub (hSigma 0).inv.isHermitian
    have hpos : ∀ (k : Fin H) (y : EuclideanSpace ℝ ι),
        0 < pi k * normalPopDensities μ Sigma k y := fun k y ↦
      mul_pos (hpi k)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma k).det_pos (μ k) y)
    have hsum_pos : ∀ y : EuclideanSpace ℝ ι,
        0 < ∑ k : Fin H, pi k * normalPopDensities μ Sigma k y := fun y ↦
      Finset.sum_pos (fun k _ ↦ hpos k y) Finset.univ_nonempty
    have hlog_inv : ∀ (x : EuclideanSpace ℝ ι) (s : ℝ),
        Real.log (pi h * normalPopDensities μ Sigma h (x + s • w)) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 (x + s • w)) =
        Real.log (pi h * normalPopDensities μ Sigma h x) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 x) := by
      intro x s
      have hw0 : S.starProjection w = 0 := starProjection_eq_zero_of_mem_orthogonal S hw
      have hproj : S.starProjection (x + s • w) = S.starProjection x := by
        rw [map_add, map_smul, hw0, smul_zero, add_zero]
      have hph : bayesPosterior pi (normalPopDensities μ Sigma) h (x + s • w) =
          bayesPosterior pi (normalPopDensities μ Sigma) h x := by
        rw [hS h (x + s • w), hS h x, hproj]
      have hp0 : bayesPosterior pi (normalPopDensities μ Sigma) 0 (x + s • w) =
          bayesPosterior pi (normalPopDensities μ Sigma) 0 x := by
        rw [hS 0 (x + s • w), hS 0 x, hproj]
      have hratio :
          (pi h * normalPopDensities μ Sigma h (x + s • w)) /
            (pi 0 * normalPopDensities μ Sigma 0 (x + s • w)) =
          (pi h * normalPopDensities μ Sigma h x) /
            (pi 0 * normalPopDensities μ Sigma 0 x) := by
        calc (pi h * normalPopDensities μ Sigma h (x + s • w)) /
              (pi 0 * normalPopDensities μ Sigma 0 (x + s • w))
          _ = bayesPosterior pi (normalPopDensities μ Sigma) h (x + s • w) /
                bayesPosterior pi (normalPopDensities μ Sigma) 0 (x + s • w) := by
                simp only [bayesPosterior_apply]
                rw [div_div_div_cancel_right₀ (hsum_pos (x + s • w)).ne']
          _ = bayesPosterior pi (normalPopDensities μ Sigma) h x /
                bayesPosterior pi (normalPopDensities μ Sigma) 0 x := by
                rw [hph, hp0]
          _ = (pi h * normalPopDensities μ Sigma h x) /
                (pi 0 * normalPopDensities μ Sigma 0 x) := by
                simp only [bayesPosterior_apply]
                rw [div_div_div_cancel_right₀ (hsum_pos x).ne']
      have h1 := Real.log_div (hpos h (x + s • w)).ne' (hpos 0 (x + s • w)).ne'
      have h2 := Real.log_div (hpos h x).ne' (hpos 0 x).ne'
      rw [← h1, ← h2, hratio]
    have h_expand : ∀ (x : EuclideanSpace ℝ ι) (s : ℝ),
        Real.log (pi h * normalPopDensities μ Sigma h (x + s • w)) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 (x + s • w)) =
        (Real.log (pi h * normalPopDensities μ Sigma h x) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 x)) +
        (⟪w, l⟫ - ⟪Q w, x⟫) * s - ((1 / 2 : ℝ) * ⟪w, Q w⟫) * s ^ 2 := by
      intro x s
      rw [log_prior_mul_normalPopDensities_sub hpi hSigma h (x + s • w),
        log_prior_mul_normalPopDensities_sub hpi hSigma h x]
      have hQw_symm : ⟪w, ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin x⟫ = ⟪Q w, x⟫ :=
        inner_toEuclideanLin_symm hQ_symm w x
      simp only [inner_add_left, inner_smul_left, map_add, map_smul, inner_add_right,
        inner_smul_right, RCLike.conj_to_real]
      rw [hQw_symm, real_inner_comm x (Q w)]
      dsimp [Q, l]
      ring
    have hcoeff : ∀ x : EuclideanSpace ℝ ι, ⟪w, l⟫ - ⟪Q w, x⟫ = 0 := by
      intro x
      have h1 := h_expand x 1
      have hm1 := h_expand x (-1)
      rw [hlog_inv x 1] at h1
      rw [hlog_inv x (-1)] at hm1
      linarith
    have hwl : ⟪w, l⟫ = 0 := by
      have h0 := hcoeff 0
      simpa using h0
    have hQw : Q w = 0 := by
      have hself := hcoeff (Q w)
      rw [hwl, zero_sub, neg_eq_zero, inner_self_eq_zero] at hself
      exact hself
    exact ⟨hQw, hwl⟩
  refine sup_le ?_ ?_
  · rw [qdaLinearSubspace_def, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro w hw
    exact (horth_all h w hw).2
  · refine iSup_le fun h ↦ ?_
    rintro _ ⟨u, rfl⟩
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro w hw
    have hQ_symm : ((Sigma h)⁻¹ - (Sigma 0)⁻¹).IsSymm :=
      (hSigma h).inv.isHermitian.sub (hSigma 0).inv.isHermitian
    rw [inner_toEuclideanLin_symm hQ_symm, (horth_all h w hw).1, inner_zero_left]

/-- Every discriminant subspace contains `ℒ ⊔ 𝒬` whenever each class attains unique Bayes
optimality at some point in $\mathbb{R}^p$. -/
theorem qda_sup_le_of_isDiscriminantSubspace {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hUnique : ∀ h : Fin H, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin H, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀)
    {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hS : IsDiscriminantSubspace pi (normalPopDensities μ Sigma) S) :
    qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma ≤ S := by
  have horth_all : ∀ (h : Fin H) (w : EuclideanSpace ℝ ι), w ∈ Sᗮ →
      ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin w = 0 ∧
        ⟪w, (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)⟫ = 0 := by
    intro h w hw
    by_cases hh0 : h = 0
    · subst hh0
      simp
    set Q := ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin
    set l := (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)
    have hQ_symm : ((Sigma h)⁻¹ - (Sigma 0)⁻¹).IsSymm :=
      (hSigma h).inv.isHermitian.sub (hSigma 0).inv.isHermitian
    have h_inv : ∀ (x : EuclideanSpace ℝ ι) (s : ℝ),
        bayesOptimalClasses pi (normalPopDensities μ Sigma) (x + s • w) =
          bayesOptimalClasses pi (normalPopDensities μ Sigma) x := by
      intro x s
      have hw0 : S.starProjection w = 0 := starProjection_eq_zero_of_mem_orthogonal S hw
      have hproj : S.starProjection (x + s • w) = S.starProjection x := by
        rw [map_add, map_smul, hw0, smul_zero, add_zero]
      rw [hS (x + s • w), hS x, hproj]
    have h_expand : ∀ (x : EuclideanSpace ℝ ι) (s : ℝ),
        Real.log (pi h * normalPopDensities μ Sigma h (x + s • w)) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 (x + s • w)) =
        (Real.log (pi h * normalPopDensities μ Sigma h x) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 x)) +
        (⟪w, l⟫ - ⟪Q w, x⟫) * s - ((1 / 2 : ℝ) * ⟪w, Q w⟫) * s ^ 2 := by
      intro x s
      rw [log_prior_mul_normalPopDensities_sub hpi hSigma h (x + s • w),
        log_prior_mul_normalPopDensities_sub hpi hSigma h x]
      have hQw_symm : ⟪w, ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin x⟫ = ⟪Q w, x⟫ :=
        inner_toEuclideanLin_symm hQ_symm w x
      simp only [inner_add_left, inner_smul_left, map_add, map_smul, inner_add_right,
        inner_smul_right, RCLike.conj_to_real]
      rw [hQw_symm, real_inner_comm x (Q w)]
      dsimp [Q, l]
      ring
    have hpos : ∀ (k : Fin H) (y : EuclideanSpace ℝ ι),
        0 < pi k * normalPopDensities μ Sigma k y := fun k y ↦
      mul_pos (hpi k)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos (hSigma k).det_pos (μ k) y)
    have hsum_pos : ∀ y : EuclideanSpace ℝ ι,
        0 < ∑ k : Fin H, pi k * normalPopDensities μ Sigma k y := fun y ↦
      Finset.sum_pos (fun k _ ↦ hpos k y) Finset.univ_nonempty
    obtain ⟨xh, hxh⟩ := hUnique h
    have hxh_opt : h ∈ bayesOptimalClasses pi (normalPopDensities μ Sigma) xh := by
      intro k
      rcases eq_or_ne k h with rfl | hkh
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (hxh k hkh).le (hsum_pos xh).le
    have hc_le : (1 / 2 : ℝ) * ⟪w, Q w⟫ ≤ 0 := by
      apply quadratic_nonneg_all_real
        (Real.log (pi h * normalPopDensities μ Sigma h xh) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 xh))
        (⟪w, l⟫ - ⟪Q w, xh⟫)
      intro s
      rw [← h_expand xh s]
      have hopt : h ∈ bayesOptimalClasses pi (normalPopDensities μ Sigma) (xh + s • w) := by
        rw [h_inv xh s]
        exact hxh_opt
      have hle := hopt 0
      simp only [bayesPosterior_apply] at hle
      have h0le : pi 0 * normalPopDensities μ Sigma 0 (xh + s • w) ≤
          pi h * normalPopDensities μ Sigma h (xh + s • w) :=
        (div_le_div_iff_of_pos_right (hsum_pos (xh + s • w))).mp hle
      have hlog_le := Real.log_le_log (hpos 0 (xh + s • w)) h0le
      linarith
    obtain ⟨x₀, hx₀⟩ := hUnique 0
    have hx₀_opt : ∀ y : EuclideanSpace ℝ ι,
        (∀ k : Fin H, k ≠ 0 →
          pi k * normalPopDensities μ Sigma k y ≤ pi 0 * normalPopDensities μ Sigma 0 y) →
        ⟪w, Q w⟫ = 0 ∧ ⟪w, l⟫ - ⟪Q w, y⟫ = 0 := by
      intro y hy
      have hy_opt : 0 ∈ bayesOptimalClasses pi (normalPopDensities μ Sigma) y := by
        intro k
        rcases eq_or_ne k 0 with rfl | hk0
        · exact le_rfl
        · exact div_le_div_of_nonneg_right (hy k hk0) (hsum_pos y).le
      have hq := quadratic_nonpos_all_real
        (Real.log (pi h * normalPopDensities μ Sigma h y) -
          Real.log (pi 0 * normalPopDensities μ Sigma 0 y))
        (⟪w, l⟫ - ⟪Q w, y⟫)
        (-((1 / 2 : ℝ) * ⟪w, Q w⟫))
        (by linarith [hc_le]) fun s ↦ by
        have hopt : 0 ∈ bayesOptimalClasses pi (normalPopDensities μ Sigma) (y + s • w) := by
          rw [h_inv y s]
          exact hy_opt
        have hle := hopt h
        simp only [bayesPosterior_apply] at hle
        have hle' : pi h * normalPopDensities μ Sigma h (y + s • w) ≤
            pi 0 * normalPopDensities μ Sigma 0 (y + s • w) :=
          (div_le_div_iff_of_pos_right (hsum_pos (y + s • w))).mp hle
        have hlog_le := Real.log_le_log (hpos h (y + s • w)) hle'
        linarith [h_expand y s]
      exact ⟨by linarith [hq.1], hq.2⟩
    obtain ⟨hwQw, hlin_x₀⟩ := hx₀_opt x₀ fun k hk0 ↦ (hx₀ k hk0).le
    have hopen : IsOpen {y : EuclideanSpace ℝ ι | ∀ k : Fin H, k ≠ 0 →
        pi k * normalPopDensities μ Sigma k y < pi 0 * normalPopDensities μ Sigma 0 y} := by
      have : {y : EuclideanSpace ℝ ι | ∀ k : Fin H, k ≠ 0 →
          pi k * normalPopDensities μ Sigma k y < pi 0 * normalPopDensities μ Sigma 0 y} =
        ⋂ k ∈ (Finset.univ.filter fun k : Fin H ↦ k ≠ 0),
          {y | pi k * normalPopDensities μ Sigma k y < pi 0 * normalPopDensities μ Sigma 0 y} := by
        ext y
        simp
      rw [this]
      refine isOpen_biInter_finset fun k _ ↦ isOpen_lt ?_ ?_
      · exact continuous_const.mul (continuous_normalPopDensities μ Sigma k)
      · exact continuous_const.mul (continuous_normalPopDensities μ Sigma 0)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hQw_zero : Q w = 0 := by
      by_contra hQw_ne
      have hnorm_pos : 0 < ‖Q w‖ := norm_pos_iff.mpr hQw_ne
      set t := r / (2 * ‖Q w‖)
      have ht_pos : 0 < t := by positivity
      have hball : x₀ + t • Q w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp [t]
        have : r / (2 * ‖Q w‖) * ‖Q w‖ = r / 2 := by field_simp
        linarith
      have hlin_pert := (hx₀_opt (x₀ + t • Q w) fun k hk0 ↦ (hr_sub hball k hk0).le).2
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hlin_pert
      have ht_norm : t * ‖Q w‖ ^ 2 = 0 := by linarith
      exact (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hnorm_pos.ne')) ht_norm
    rw [hQw_zero, inner_zero_left, sub_zero] at hlin_x₀
    exact ⟨hQw_zero, hlin_x₀⟩
  refine sup_le ?_ ?_
  · rw [qdaLinearSubspace_def, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro w hw
    exact (horth_all h w hw).2
  · refine iSup_le fun h ↦ ?_
    rintro _ ⟨u, rfl⟩
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro w hw
    have hQ_symm : ((Sigma h)⁻¹ - (Sigma 0)⁻¹).IsSymm :=
      (hSigma h).inv.isHermitian.sub (hSigma 0).inv.isHermitian
    rw [inner_toEuclideanLin_symm hQ_symm, (horth_all h w hw).1, inner_zero_left]

/-- **Lemma 1 (`lem:qda_cds`, repaired)**: Under the heteroscedastic multivariate normal
population model together with the non-dominance / unique-Bayes-optimality hypothesis `hUnique`,
the central discriminant subspace equals $\mathcal{L} \sqcup \mathcal{Q}$. -/
theorem qda_centralDiscriminantSubspace_eq {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hUnique : ∀ h : Fin H, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin H, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀) :
    centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
      qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma := by
  apply le_antisymm
  · exact sInf_le (qda_sup_isDensityDRS hpi hSigma).isDiscriminantSubspace
  · exact le_sInf fun _ hS ↦ qda_sup_le_of_isDiscriminantSubspace hpi hSigma hUnique hS

/-- **Lemma 1 (`lem:qda_cds`, central subspace equality)**:
$\mathcal{S}_{Y \mid \mathbf{X}} = \mathcal{L} \sqcup \mathcal{Q}$ unconditionally for positive
priors and positive-definite covariance matrices. -/
theorem qda_centralSubspace_eq {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef) :
    centralSubspace pi (normalPopDensities μ Sigma) =
      qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma := by
  apply le_antisymm
  · exact sInf_le (qda_sup_isDensityDRS hpi hSigma)
  · exact le_sInf fun _ hS ↦ qda_sup_le_of_isDensityDRS hpi hSigma hS

/-- **Lemma 2 (`lem:lda_cds`)**: Under equal covariance matrices $\boldsymbol{\Sigma}_1 = \cdots =
\boldsymbol{\Sigma}_H = \boldsymbol{\Sigma}$, the central discriminant subspace
$\mathcal{S}_{D(Y \mid \mathbf{X})}$ unconditionally coincides with $\mathcal{B}$ (without
requiring non-dominance). -/
theorem lda_centralDiscriminantSubspace_eq {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma₀ : Matrix ι ι ℝ} (hSigma₀ : Sigma₀.PosDef) :
    centralDiscriminantSubspace pi (normalPopDensities μ (fun _ ↦ Sigma₀)) =
      ldaSubspace Sigma₀ μ := by
  have hQ_bot : qdaQuadSubspace (fun _ : Fin H ↦ Sigma₀) = ⊥ := by
    simp [qdaQuadSubspace_def]
  have hL_eq : qdaLinearSubspace μ (fun _ : Fin H ↦ Sigma₀) = ldaSubspace Sigma₀ μ := by
    simp [qdaLinearSubspace_def, ldaSubspace_def, map_sub]
  apply le_antisymm
  · have hmem : centralDiscriminantSubspace pi (normalPopDensities μ (fun _ ↦ Sigma₀)) ≤
        qdaLinearSubspace μ (fun _ ↦ Sigma₀) ⊔ qdaQuadSubspace (fun _ ↦ Sigma₀) :=
      sInf_le (s := {S | IsDiscriminantSubspace pi (normalPopDensities μ (fun _ ↦ Sigma₀)) S})
        (qda_sup_isDensityDRS (μ := μ) hpi (fun _ ↦ hSigma₀)).isDiscriminantSubspace
    rw [hQ_bot, hL_eq, sup_bot_eq] at hmem
    exact hmem
  · refine le_sInf fun S hS ↦ ?_
    have hpos : ∀ (h : Fin H) (y : EuclideanSpace ℝ ι),
        0 < pi h * normalPopDensities μ (fun _ ↦ Sigma₀) h y := fun h y ↦
      mul_pos (hpi h)
        (TauCeti.Probability.multivariateGaussianPDFReal_pos hSigma₀.det_pos (μ h) y)
    have hsum_pos : ∀ y : EuclideanSpace ℝ ι,
        0 < ∑ h : Fin H, pi h * normalPopDensities μ (fun _ ↦ Sigma₀) h y := fun y ↦
      Finset.sum_pos (fun h _ ↦ hpos h y) Finset.univ_nonempty
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ
      (fun h : Fin H ↦ pi h * normalPopDensities μ (fun _ ↦ Sigma₀) h 0) Finset.univ_nonempty
    have hk_opt0 : k ∈ bayesOptimalClasses pi (normalPopDensities μ (fun _ ↦ Sigma₀)) 0 := by
      rw [mem_bayesOptimalClasses_iff]
      intro h
      simp only [bayesPosterior_apply]
      exact div_le_div_of_nonneg_right (hk_max h (Finset.mem_univ h)) (hsum_pos 0).le
    have horth_k : ∀ (j : Fin H) (w : EuclideanSpace ℝ ι), w ∈ Sᗮ →
        ⟪w, Sigma₀⁻¹.toEuclideanLin (μ j - μ k)⟫ = 0 := by
      intro j w hw
      have hw0 : S.starProjection w = 0 := starProjection_eq_zero_of_mem_orthogonal S hw
      have h_inv : ∀ s : ℝ,
          bayesOptimalClasses pi (normalPopDensities μ (fun _ ↦ Sigma₀)) (s • w) =
            bayesOptimalClasses pi (normalPopDensities μ (fun _ ↦ Sigma₀)) 0 := by
        intro s
        rw [hS (s • w), hS 0, map_smul, hw0, smul_zero, map_zero]
      set a : ℝ :=
        (Real.log (pi j) - (1 / 2 : ℝ) * Real.log Sigma₀.det -
          (1 / 2 : ℝ) * ⟪μ j, Sigma₀⁻¹.toEuclideanLin (μ j)⟫) -
        (Real.log (pi k) - (1 / 2 : ℝ) * Real.log Sigma₀.det -
          (1 / 2 : ℝ) * ⟪μ k, Sigma₀⁻¹.toEuclideanLin (μ k)⟫)
      have hquad := quadratic_nonpos_all_real a ⟪w, Sigma₀⁻¹.toEuclideanLin (μ j - μ k)⟫ 0 le_rfl
        fun s ↦ by
        have hopt :
            k ∈ bayesOptimalClasses pi (normalPopDensities μ (fun _ ↦ Sigma₀)) (s • w) := by
          rw [h_inv s]
          exact hk_opt0
        rw [mem_bayesOptimalClasses_iff] at hopt
        have hle := hopt j
        simp only [bayesPosterior_apply] at hle
        have hle' : pi j * normalPopDensities μ (fun _ ↦ Sigma₀) j (s • w) ≤
            pi k * normalPopDensities μ (fun _ ↦ Sigma₀) k (s • w) :=
          (div_le_div_iff_of_pos_right (hsum_pos (s • w))).mp hle
        have hlog_le := Real.log_le_log (hpos j (s • w)) hle'
        have hj := log_prior_mul_normalPopDensities_sub (μ := μ) hpi (fun _ ↦ hSigma₀) j (s • w)
        have hk := log_prior_mul_normalPopDensities_sub (μ := μ) hpi (fun _ ↦ hSigma₀) k (s • w)
        have hzero : ⟪s • w, (Sigma₀⁻¹ - Sigma₀⁻¹).toEuclideanLin (s • w)⟫ = 0 := by simp
        have hin : ⟪s • w, Sigma₀⁻¹.toEuclideanLin (μ j) - Sigma₀⁻¹.toEuclideanLin (μ k)⟫ =
            ⟪w, Sigma₀⁻¹.toEuclideanLin (μ j - μ k)⟫ * s := by
          rw [inner_smul_left, RCLike.conj_to_real, map_sub]
          ring
        have hdiff :
            ⟪s • w, Sigma₀⁻¹.toEuclideanLin (μ j) - Sigma₀⁻¹.toEuclideanLin (μ 0)⟫ -
              ⟪s • w, Sigma₀⁻¹.toEuclideanLin (μ k) - Sigma₀⁻¹.toEuclideanLin (μ 0)⟫ =
            ⟪s • w, Sigma₀⁻¹.toEuclideanLin (μ j) - Sigma₀⁻¹.toEuclideanLin (μ k)⟫ := by
          rw [← inner_sub_right]
          congr 1
          abel
        have hsub :
            Real.log (pi j * normalPopDensities μ (fun _ ↦ Sigma₀) j (s • w)) -
              Real.log (pi k * normalPopDensities μ (fun _ ↦ Sigma₀) k (s • w)) =
            a + ⟪w, Sigma₀⁻¹.toEuclideanLin (μ j - μ k)⟫ * s := by
          have hcancel :
              Real.log (pi j * normalPopDensities μ (fun _ ↦ Sigma₀) j (s • w)) -
                Real.log (pi k * normalPopDensities μ (fun _ ↦ Sigma₀) k (s • w)) =
              (Real.log (pi j * normalPopDensities μ (fun _ ↦ Sigma₀) j (s • w)) -
                Real.log (pi 0 * normalPopDensities μ (fun _ ↦ Sigma₀) 0 (s • w))) -
              (Real.log (pi k * normalPopDensities μ (fun _ ↦ Sigma₀) k (s • w)) -
                Real.log (pi 0 * normalPopDensities μ (fun _ ↦ Sigma₀) 0 (s • w))) := by
            ring
          rw [hcancel, hj, hk, hzero]
          dsimp only [a]
          linarith [hdiff, hin]
        rw [zero_mul, add_zero, ← hsub]
        exact sub_nonpos.mpr hlog_le
      exact hquad.2
    rw [ldaSubspace_def, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro w hw
    have hhk := horth_k h w hw
    have h0k := horth_k 0 w hw
    have hsub : μ h - μ 0 = (μ h - μ k) - (μ 0 - μ k) := by abel
    dsimp only
    rw [hsub, map_sub, inner_sub_right, hhk, h0k, sub_zero]

/-- **Lemma 2 (`lem:lda_cds`, central subspace equality)**:
$\mathcal{S}_{Y \mid \mathbf{X}} = \mathcal{B}$ under homoscedasticity. -/
theorem lda_centralSubspace_eq {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma₀ : Matrix ι ι ℝ} (hSigma₀ : Sigma₀.PosDef) :
    centralSubspace pi (normalPopDensities μ (fun _ ↦ Sigma₀)) =
      ldaSubspace Sigma₀ μ := by
  rw [qda_centralSubspace_eq hpi (fun _ ↦ hSigma₀)]
  have hQ_bot : qdaQuadSubspace (fun _ : Fin H ↦ Sigma₀) = ⊥ := by
    simp [qdaQuadSubspace_def]
  have hL_eq : qdaLinearSubspace μ (fun _ : Fin H ↦ Sigma₀) = ldaSubspace Sigma₀ μ := by
    simp [qdaLinearSubspace_def, ldaSubspace_def, map_sub]
  rw [hQ_bot, hL_eq, sup_bot_eq]

/-- **Lemma 3 (`lem:L_and_B`)**: For the pooled covariance matrix $\boldsymbol{\Sigma} =
\sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$, $\mathcal{L} \sqcup \mathcal{Q} =
\mathcal{B} \sqcup \mathcal{Q}$. -/
theorem qda_linear_sup_quad_eq_lda_sup_quad {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi_sum : ∑ h : Fin H, pi h = 1)
    (μ : Fin H → EuclideanSpace ℝ ι) {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hPool : (pooledCov pi Sigma).PosDef) :
    qdaLinearSubspace μ Sigma ⊔ qdaQuadSubspace Sigma =
      ldaSubspace (pooledCov pi Sigma) μ ⊔ qdaQuadSubspace Sigma := by
  set S := pooledCov pi Sigma
  have hdiff_mem_Q : ∀ (h : Fin H) (v : EuclideanSpace ℝ ι),
      ((Sigma h)⁻¹ - S⁻¹).toEuclideanLin v ∈ qdaQuadSubspace Sigma := by
    intro h v
    have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hPool.det_pos.ne'
    have h_id : (Sigma h)⁻¹ - S⁻¹ =
        ∑ k : Fin H, pi k • (((Sigma h)⁻¹ - (Sigma k)⁻¹) * Sigma k * S⁻¹) := by
      have hterm : ∀ k : Fin H,
          ((Sigma h)⁻¹ - (Sigma k)⁻¹) * Sigma k = (Sigma h)⁻¹ * Sigma k - 1 := by
        intro k
        rw [Matrix.sub_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hSigma k).det_pos.ne')]
      simp_rw [hterm, ← smul_mul_assoc]
      rw [← Finset.sum_mul]
      have hsum_inner : ∑ k : Fin H, pi k • ((Sigma h)⁻¹ * Sigma k - 1) =
          (Sigma h)⁻¹ * S - 1 := by
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hpi_sum, one_smul]
        congr 1
        ext i j
        simp only [S, pooledCov_def, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hsum_inner, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hS_unit, Matrix.mul_one]
    rw [h_id, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hsplit : (Sigma h)⁻¹ - (Sigma k)⁻¹ =
        ((Sigma h)⁻¹ - (Sigma 0)⁻¹) - ((Sigma k)⁻¹ - (Sigma 0)⁻¹) := by abel
    rw [hsplit, Matrix.sub_mul, Matrix.sub_mul, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem h ⟨(Sigma k * S⁻¹).toEuclideanLin v, ?_⟩
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    · refine Submodule.mem_iSup_of_mem k ⟨(Sigma k * S⁻¹).toEuclideanLin v, ?_⟩
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [qdaLinearSubspace_def, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have hdecomp :
        (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0) =
          S⁻¹.toEuclideanLin (μ h - μ 0) +
            (((Sigma h)⁻¹ - S⁻¹).toEuclideanLin (μ h) -
              ((Sigma 0)⁻¹ - S⁻¹).toEuclideanLin (μ 0)) := by
      simp only [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub]
      abel
    change (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0) ∈ _
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨h, rfl⟩)) ?_
    exact Submodule.mem_sup_right (Submodule.sub_mem _ (hdiff_mem_Q h (μ h)) (hdiff_mem_Q 0 (μ 0)))
  · refine sup_le ?_ le_sup_right
    rw [ldaSubspace_def, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have hdecomp :
        S⁻¹.toEuclideanLin (μ h - μ 0) =
          ((Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)) -
            (((Sigma h)⁻¹ - S⁻¹).toEuclideanLin (μ h) -
              ((Sigma 0)⁻¹ - S⁻¹).toEuclideanLin (μ 0)) := by
      simp only [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub]
      abel
    change S⁻¹.toEuclideanLin (μ h - μ 0) ∈ _
    rw [hdecomp]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨h, rfl⟩)) ?_
    exact Submodule.mem_sup_right (Submodule.sub_mem _ (hdiff_mem_Q h (μ h)) (hdiff_mem_Q 0 (μ 0)))

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_posDef {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (M : α → Matrix ι ι ℝ) (hM : ∀ a ∈ s, (M a).PosDef) :
    (∑ a ∈ s, M a).PosDef := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hM a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    rw [Finset.sum_cons]
    exact (hM a (Finset.mem_cons_self a t)).add
      (ih fun b hb ↦ hM b (Finset.mem_cons_of_mem hb))

omit [Fintype ι] [DecidableEq ι] in
private lemma pooledCov_posDef {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {Sigma : Fin H → Matrix ι ι ℝ} (hSigma : ∀ h, (Sigma h).PosDef) :
    (pooledCov pi Sigma).PosDef := by
  rw [pooledCov_def]
  exact sum_posDef Finset.univ Finset.univ_nonempty (fun h ↦ pi h • Sigma h)
    fun h _ ↦ (hSigma h).smul (hpi h)

/-- Combination of Lemma 1 and Lemma 3: under the heteroscedastic multivariate normal population
model with unique Bayes optimality, the central discriminant subspace equals
$\mathcal{B} \sqcup \mathcal{Q}$ for the pooled covariance $\boldsymbol{\Sigma} =
\sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$. -/
theorem qda_centralDiscriminantSubspace_eq_lda_sup_quad {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin H, pi h = 1)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hUnique : ∀ h : Fin H, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin H, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀) :
    centralDiscriminantSubspace pi (normalPopDensities μ Sigma) =
      ldaSubspace (pooledCov pi Sigma) μ ⊔ qdaQuadSubspace Sigma := by
  rw [qda_centralDiscriminantSubspace_eq hpi hSigma hUnique,
    qda_linear_sup_quad_eq_lda_sup_quad hpi_sum μ hSigma (pooledCov_posDef hpi hSigma)]

/-- Combination of Lemma 1 (central subspace equality) and Lemma 3: under the heteroscedastic
multivariate normal population model, the central subspace unconditionally equals
$\mathcal{B} \sqcup \mathcal{Q}$ for the pooled covariance $\boldsymbol{\Sigma} =
\sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$. -/
theorem qda_centralSubspace_eq_lda_sup_quad {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin H, pi h = 1)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef) :
    centralSubspace pi (normalPopDensities μ Sigma) =
      ldaSubspace (pooledCov pi Sigma) μ ⊔ qdaQuadSubspace Sigma := by
  rw [qda_centralSubspace_eq hpi hSigma,
    qda_linear_sup_quad_eq_lda_sup_quad hpi_sum μ hSigma (pooledCov_posDef hpi hSigma)]

private lemma inner_toEuclideanLin_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hv' : v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 i
  have hpos := hA.dotProduct_mulVec_pos hv'
  have heq : ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simp only [PiLp.inner_apply, ofLp_toEuclideanLin, RCLike.inner_apply, conj_trivial,
      dotProduct, star_trivial, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  rw [heq]
  exact hpos

/-- For two equal-prior homoscedastic normal populations with distinct means
$\boldsymbol{\mu}_0 \ne \boldsymbol{\mu}_1$ and positive-definite common covariance
$\boldsymbol{\Sigma}_0 = \boldsymbol{\Sigma}_1$, each class attains unique Bayes optimality at its
own mean $\mathbf{x}_0 = \boldsymbol{\mu}_h$. -/
theorem unique_bayesOptimal_of_two_eq_cov_eq_prior
    {pi : Fin 2 → ℝ} (hpi0 : pi 0 = 1 / 2) (hpi1 : pi 1 = 1 / 2)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma0 : (Sigma 0).PosDef) (hSigma_eq : Sigma 0 = Sigma 1) (hμ : μ 0 ≠ μ 1) :
    ∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin 2, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀ := by
  have hpi_val : ∀ j : Fin 2, pi j = 1 / 2 := fun j ↦ by
    fin_cases j
    · exact hpi0
    · exact hpi1
  have hSig_val : ∀ j : Fin 2, Sigma j = Sigma 0 := fun j ↦ by
    fin_cases j
    · rfl
    · exact hSigma_eq.symm
  intro h
  refine ⟨μ h, fun k hkh ↦ ?_⟩
  have hμ_ne : μ h - μ k ≠ 0 := by
    rw [sub_ne_zero]
    fin_cases k <;> fin_cases h
    · exact (hkh rfl).elim
    · exact hμ.symm
    · exact hμ
    · exact (hkh rfl).elim
  have hquad_pos : 0 < ⟪μ h - μ k, (Sigma 0)⁻¹.toEuclideanLin (μ h - μ k)⟫ :=
    inner_toEuclideanLin_pos hSigma0.inv hμ_ne
  rw [hpi_val k, hpi_val h, normalPopDensities_apply, normalPopDensities_apply,
    hSig_val k, hSig_val h, TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : 0 < (Sigma 0).det := hSigma0.det_pos
  refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (by positivity)) (by norm_num)
  rw [sub_self, map_zero, inner_zero_left]
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma exists_lt_multivariateGaussianPDFReal
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {m₁ m₂ : EuclideanSpace ℝ ι} (hm : m₁ ≠ m₂) :
    ∃ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal m₁ A x <
        TauCeti.Probability.multivariateGaussianPDFReal m₂ B x := by
  have hdetA : 0 < A.det := hA.det_pos
  have hdetB : 0 < B.det := hB.det_pos
  by_cases hdet : B.det ≤ A.det
  · refine ⟨m₂, ?_⟩
    have hm_ne : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm.symm
    have hquad_pos : 0 < ⟪m₂ - m₁, A⁻¹.toEuclideanLin (m₂ - m₁)⟫ :=
      inner_toEuclideanLin_pos hA.inv hm_ne
    have hrpow : A.det ^ (-(1 : ℝ) / 2) ≤ B.det ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hdetB hdet (by norm_num)
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_self, map_zero, inner_zero_left]
    have hexp_lt :
        Real.exp (-⟪m₂ - m₁, A⁻¹.toEuclideanLin (m₂ - m₁)⟫ / 2) < Real.exp (-0 / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪m₂ - m₁, A⁻¹.toEuclideanLin (m₂ - m₁)⟫ / 2)
      _ < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-0 / 2) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-0 / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.exp_pos _).le
  · push Not at hdet
    have hu_ex : ∃ u : EuclideanSpace ℝ ι,
        ⟪u, B⁻¹.toEuclideanLin u⟫ < ⟪u, A⁻¹.toEuclideanLin u⟫ := by
      by_contra hu
      push Not at hu
      have hdiff_psd : (B⁻¹ - A⁻¹).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hB.inv.isHermitian.sub hA.inv.isHermitian, fun v ↦ ?_⟩
        set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
        have hdot : star v ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ v) = ⟪u, (B⁻¹ - A⁻¹).toEuclideanLin u⟫ := by
          simp only [u, PiLp.inner_apply, ofLp_toEuclideanLin, RCLike.inner_apply, conj_trivial,
            dotProduct, star_trivial, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm]
        rw [hdot, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]
        linarith [hu u]
      have hdet_inv : A⁻¹.det ≤ B⁻¹.det := by
        simpa only [add_sub_cancel] using hA.inv.posSemidef.det_le_det_add hdiff_psd
      rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet_inv
      have hB_le_A : B.det ≤ A.det := (inv_le_inv₀ hdetA hdetB).mp hdet_inv
      linarith
    obtain ⟨u, hu⟩ := hu_ex
    by_contra hle
    push Not at hle
    have hlog : ∀ (m : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ} (hM : M.PosDef) (s : ℝ),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m M (s • u)) =
          (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * Real.log M.det -
          (1 / 2 : ℝ) * ⟪m, M⁻¹.toEuclideanLin m⟫ +
          ⟪u, M⁻¹.toEuclideanLin m⟫ * s -
          ((1 / 2 : ℝ) * ⟪u, M⁻¹.toEuclideanLin u⟫) * s ^ 2 := by
      intro m M hM s
      have hMdet : 0 < M.det := hM.det_pos
      have hMsymm : M⁻¹.IsSymm := hM.inv.isHermitian
      have hadj : ⟪m, M⁻¹.toEuclideanLin u⟫ = ⟪u, M⁻¹.toEuclideanLin m⟫ := by
        rw [real_inner_comm, inner_toEuclideanLin_symm hMsymm]
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hMdet _).ne',
        Real.log_rpow (by positivity), Real.log_rpow hMdet, Real.log_exp]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hadj]
      ring
    set a : ℝ :=
      (-(1 / 2 : ℝ) * Real.log B.det - (1 / 2 : ℝ) * ⟪m₂, B⁻¹.toEuclideanLin m₂⟫) -
      (-(1 / 2 : ℝ) * Real.log A.det - (1 / 2 : ℝ) * ⟪m₁, A⁻¹.toEuclideanLin m₁⟫)
    set b : ℝ := ⟪u, B⁻¹.toEuclideanLin m₂⟫ - ⟪u, A⁻¹.toEuclideanLin m₁⟫
    set c : ℝ := (1 / 2 : ℝ) * (⟪u, A⁻¹.toEuclideanLin u⟫ - ⟪u, B⁻¹.toEuclideanLin u⟫)
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hq := quadratic_nonpos_all_real a b c hc_pos.le fun s ↦ by
      have hposB : 0 < TauCeti.Probability.multivariateGaussianPDFReal m₂ B (s • u) :=
        TauCeti.Probability.multivariateGaussianPDFReal_pos hdetB m₂ (s • u)
      have hlog_le :
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₂ B (s • u)) ≤
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₁ A (s • u)) :=
        Real.log_le_log hposB (hle (s • u))
      have hsub :
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₂ B (s • u)) -
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₁ A (s • u)) =
          a + b * s + c * s ^ 2 := by
        rw [hlog m₂ hB s, hlog m₁ hA s]
        dsimp [a, b, c]
        ring
      linarith
    linarith [hq.1]

/-- For two equal-prior normal populations with distinct means
$\boldsymbol{\mu}_0 \ne \boldsymbol{\mu}_1$ and arbitrary positive-definite covariance matrices
$\boldsymbol{\Sigma}_0, \boldsymbol{\Sigma}_1$ (possibly heteroscedastic), each class attains
unique Bayes optimality at some point $\mathbf{x}_0 \in \mathbb{R}^p$. -/
theorem unique_bayesOptimal_of_two_eq_prior_ne_mean
    {pi : Fin 2 → ℝ} (hpi0 : pi 0 = 1 / 2) (hpi1 : pi 1 = 1 / 2)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef) (hμ : μ 0 ≠ μ 1) :
    ∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin 2, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀ := by
  intro h
  fin_cases h
  · obtain ⟨x₀, hx₀⟩ := exists_lt_multivariateGaussianPDFReal (hSigma 1) (hSigma 0) hμ.symm
    refine ⟨x₀, fun k hk ↦ ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · simp only [Fin.zero_eta, Fin.mk_one, hpi1, hpi0, normalPopDensities_apply]
      exact mul_lt_mul_of_pos_left hx₀ (by norm_num)
  · obtain ⟨x₀, hx₀⟩ := exists_lt_multivariateGaussianPDFReal (hSigma 0) (hSigma 1) hμ
    refine ⟨x₀, fun k hk ↦ ?_⟩
    fin_cases k
    · simp only [Fin.zero_eta, Fin.mk_one, hpi0, hpi1, normalPopDensities_apply]
      exact mul_lt_mul_of_pos_left hx₀ (by norm_num)
    · exact (hk rfl).elim

/-- **Theorem 1 (`thm:T_CDS`, repaired)**: For a binary response ($H = 2$) with pooled covariance
$\boldsymbol{\Sigma} = \pi_1 \boldsymbol{\Sigma}_1 + \pi_2 \boldsymbol{\Sigma}_2$ and the
non-dominance / unique-Bayes-optimality hypothesis `hUnique`, if $\Delta_j \ne 0$, then
$\boldsymbol{\Sigma} \mathbf{v}_j$ is not orthogonal to the central discriminant subspace
$\mathcal{S}_{D(Y \mid \mathbf{X})}$. -/
theorem projectedSNR_ne_zero_not_ortho_cds
    {pi : Fin 2 → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin 2, pi h = 1)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hUnique : ∀ h : Fin 2, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin 2, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀)
    {v : EuclideanSpace ℝ ι} (hDelta : projectedSNR pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  have hPool : (pooledCov pi Sigma).PosDef := pooledCov_posDef hpi hSigma
  set S := pooledCov pi Sigma
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hPool.det_pos.ne'
  have hS_symm : S.IsSymm := hPool.isHermitian
  have hB_le : ldaSubspace S μ ≤ centralDiscriminantSubspace pi (normalPopDensities μ Sigma) := by
    rw [qda_centralDiscriminantSubspace_eq_lda_sup_quad hpi hpi_sum hSigma hUnique]
    exact le_sup_left
  have hmem : S⁻¹.toEuclideanLin (μ 1 - μ 0) ∈
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) :=
    hB_le (Submodule.subset_span ⟨1, rfl⟩)
  intro horth
  have h0 := horth (S⁻¹.toEuclideanLin (μ 1 - μ 0)) hmem
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin (μ 1 - μ 0) = μ 1 - μ 0 := by
    ext i
    simp
  have hadj : ⟪S.toEuclideanLin v, S⁻¹.toEuclideanLin (μ 1 - μ 0)⟫ = ⟪v, μ 1 - μ 0⟫ := by
    rw [← inner_toEuclideanLin_symm hS_symm v (S⁻¹.toEuclideanLin (μ 1 - μ 0)),
      ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hS_unit, hone]
  rw [hadj] at h0
  apply hDelta
  rw [projectedSNR_def, h0, abs_zero, zero_div]

/-- **Theorem 1 (`thm:T_CDS`, homoscedastic case)**: For a binary response ($H = 2$) with equal
class covariances $\boldsymbol{\Sigma}_1 = \boldsymbol{\Sigma}_2$, if $\Delta_j \ne 0$, then
$\boldsymbol{\Sigma} \mathbf{v}_j$ is unconditionally not orthogonal to the central discriminant
subspace $\mathcal{S}_{D(Y \mid \mathbf{X})}$ (without requiring non-dominance). -/
theorem projectedSNR_ne_zero_not_ortho_cds_of_eq_cov
    {pi : Fin 2 → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin 2, pi h = 1)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma0 : (Sigma 0).PosDef) (hSigma_eq : Sigma 0 = Sigma 1)
    {v : EuclideanSpace ℝ ι} (hDelta : projectedSNR pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  have hSigma_const : Sigma = fun _ : Fin 2 ↦ Sigma 0 := by
    funext h
    fin_cases h
    · rfl
    · exact hSigma_eq.symm
  have hPool : pooledCov pi Sigma = Sigma 0 := by
    rw [pooledCov_def, hSigma_const]
    dsimp only
    rw [← Finset.sum_smul, hpi_sum, one_smul]
  have hCDS :
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) = ldaSubspace (Sigma 0) μ := by
    rw [hSigma_const]
    exact lda_centralDiscriminantSubspace_eq hpi hSigma0
  have hmem : (Sigma 0)⁻¹.toEuclideanLin (μ 1 - μ 0) ∈
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) := by
    rw [hCDS]
    exact Submodule.subset_span ⟨1, rfl⟩
  intro horth
  have h0 := horth ((Sigma 0)⁻¹.toEuclideanLin (μ 1 - μ 0)) hmem
  rw [hPool] at h0
  have hS_unit : IsUnit (Sigma 0).det := isUnit_iff_ne_zero.mpr hSigma0.det_pos.ne'
  have hS_symm : (Sigma 0).IsSymm := hSigma0.isHermitian
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin (μ 1 - μ 0) = μ 1 - μ 0 := by
    ext i
    simp
  have hadj :
      ⟪(Sigma 0).toEuclideanLin v, (Sigma 0)⁻¹.toEuclideanLin (μ 1 - μ 0)⟫ = ⟪v, μ 1 - μ 0⟫ := by
    rw [← inner_toEuclideanLin_symm hS_symm v ((Sigma 0)⁻¹.toEuclideanLin (μ 1 - μ 0)),
      ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hS_unit, hone]
  rw [hadj] at h0
  apply hDelta
  rw [projectedSNR_def, h0, abs_zero, zero_div]

/-- **Theorem 1 (`thm:T_CDS`, equal-prior heteroscedastic case)**: For a binary response ($H = 2$)
with equal priors $\pi_0 = \pi_1 = 1/2$ and arbitrary positive-definite class covariances
$\boldsymbol{\Sigma}_0, \boldsymbol{\Sigma}_1$ (possibly heteroscedastic), if $\Delta_j \ne 0$,
then $\boldsymbol{\Sigma} \mathbf{v}_j$ is unconditionally not orthogonal to the central
discriminant subspace $\mathcal{S}_{D(Y \mid \mathbf{X})}$. -/
theorem projectedSNR_ne_zero_not_ortho_cds_of_two_eq_prior
    {pi : Fin 2 → ℝ} (hpi0 : pi 0 = 1 / 2) (hpi1 : pi 1 = 1 / 2)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    {v : EuclideanSpace ℝ ι} (hDelta : projectedSNR pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  have hpi : ∀ h : Fin 2, 0 < pi h := fun h ↦ by
    fin_cases h
    · simp only [Fin.zero_eta, hpi0]
      norm_num
    · simp only [Fin.mk_one, hpi1]
      norm_num
  have hpi_sum : ∑ h : Fin 2, pi h = 1 := by
    rw [Fin.sum_univ_two, hpi0, hpi1]
    norm_num
  have hμ : μ 0 ≠ μ 1 := by
    intro heq
    apply hDelta
    rw [projectedSNR_def, heq, sub_self, inner_zero_right, abs_zero, zero_div]
  exact projectedSNR_ne_zero_not_ortho_cds hpi hpi_sum hSigma
    (unique_bayesOptimal_of_two_eq_prior_ne_mean hpi0 hpi1 hSigma hμ) hDelta

end Lemma123

end Papers.arxiv_2510_27593
