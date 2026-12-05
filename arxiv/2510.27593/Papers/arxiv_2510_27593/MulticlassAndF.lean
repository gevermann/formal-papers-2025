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

/-!
# Multiclass and Continuous F-Criterion Ordering (`cor:T_and_F` and `thm:F_CDS_CS`)

Formalizes the $F$-statistic subspace ordering theory of Boonstra, Kim, and Young
(`arXiv:2510.27593v2`), Section 4:

- **Corollary 1 (`cor:T_and_F`)**: When $H = 2$ with $\pi_1 + \pi_2 = 1$ and $\pi_1, \pi_2 \ge 0$,
  $\Psi_j = \pi_1 \pi_2 \Delta_j^2$, $\sqrt{\Psi_j} = \sqrt{\pi_1 \pi_2}\,\Delta_j$ (so
  $\Delta_j \propto \sqrt{\Psi_j}$), and for $\pi_1, \pi_2 > 0$ the induced rank-orderings
  coincide: $\mathcal{R}(\Psi_1, \ldots, \Psi_p) = \mathcal{R}(\Delta_1, \ldots, \Delta_p)$.
- **Theorem 4 (`thm:F_CDS_CS`), Part 1**: For a sliced/continuous response on a probability space
  `(Ω, P)` satisfying `IsCondIndepDRS` and `IsLinearCondExp` on the central subspace
  $\mathcal{S}_{Y \mid \mathbf{X}}$, if $\Psi_j \ne 0$, then
  $\boldsymbol{\Sigma} \mathbf{v}_j \not\perp \mathcal{S}_{Y \mid \mathbf{X}}$ (proved for both
  the total predictor covariance $\boldsymbol{\Sigma}_{\mathbf{X}}$ and the pooled within-slice
  covariance $\boldsymbol{\Sigma} = \sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$).
- **Theorem 4 (`thm:F_CDS_CS`), Part 2**: For a multiclass categorical response under the
  multivariate normal population model, if $\Psi_j \ne 0$, then
  $\boldsymbol{\Sigma} \mathbf{v}_j \not\perp \mathcal{S}_{D(Y \mid \mathbf{X})}$ (both in the
  heteroscedastic non-dominated setting and unconditionally in the homoscedastic case).
- Intended-domain non-vacuity witnesses live in `GaussianWitness.lean` (`Fin 3` homoscedastic and
  heteroscedastic Gaussian models) and `ContinuousWitness.lean` (`Fin 2 × ℝ × ℝ` SIR models).

## Main declarations

- `Papers.arxiv_2510_27593.projectedF_eq_mul_sq_projectedSNR`,
  `Papers.arxiv_2510_27593.sqrt_projectedF_eq_mul_projectedSNR`,
  `Papers.arxiv_2510_27593.rankOrder_projectedF_eq_projectedSNR` (Corollary 1).
- `Papers.arxiv_2510_27593.projectedF_ne_zero_not_ortho_cs_totalCov`,
  `Papers.arxiv_2510_27593.projectedF_ne_zero_not_ortho_cs_withinCov` (Theorem 4, Part 1).
- `Papers.arxiv_2510_27593.projectedF_ne_zero_not_ortho_cds`,
  `Papers.arxiv_2510_27593.projectedF_ne_zero_not_ortho_cds_of_eq_cov` (Theorem 4, Part 2).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`), Section 4:
- `\label{cor:T_and_F}`: `projectedF_eq_mul_sq_projectedSNR`,
  `sqrt_projectedF_eq_mul_projectedSNR`, `rankOrder_projectedF_eq_projectedSNR`.
- `\label{thm:F_CDS_CS}` (1): `projectedF_ne_zero_not_ortho_cs_totalCov`,
  `projectedF_ne_zero_not_ortho_cs_withinCov`.
- `\label{thm:F_CDS_CS}` (2): `projectedF_ne_zero_not_ortho_cds`,
  `projectedF_ne_zero_not_ortho_cds_of_eq_cov`.

## Source notes

Corollary 1 (`cor:T_and_F`), Theorem 4(1) (`thm:F_CDS_CS`), and the homoscedastic specialization
of Theorem 4(2) (`projectedF_ne_zero_not_ortho_cds_of_eq_cov`) hold unconditionally. The
heteroscedastic Theorem 4(2) (`projectedF_ne_zero_not_ortho_cds`) requires the non-dominance /
unique-Bayes-optimality hypothesis `hUnique` (each class attains strict unique Bayes optimality at
some point in $\mathbb{R}^p$), matching `README.md` (`## Formalization Notes` #4); the unguarded
statement is refuted by `counterexample_hUnique_qda_cds_and_thm1_thm4` and
`refutes_unguarded_qda_cds_thm1_thm4` in `Papers/arxiv_2510_27593/Counterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

section Corollary1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Corollary 1 (`cor:T_and_F`), proportionality identity**: For $H = 2$ with $\pi_1 + \pi_2 = 1$
and positive-definite covariances (or non-negative denominator),
$\Psi_j = \pi_1 \pi_2 \Delta_j^2$. -/
theorem projectedF_eq_mul_sq_projectedSNR
    {pi : Fin 2 → ℝ} (hpi_sum : pi 0 + pi 1 = 1)
    (μ : Fin 2 → EuclideanSpace ℝ ι) {Sigma : Fin 2 → Matrix ι ι ℝ}
    {v : EuclideanSpace ℝ ι}
    (hden : 0 ≤ pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ + pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫) :
    projectedF pi μ Sigma v = (pi 0 * pi 1) * (projectedSNR pi μ Sigma v) ^ 2 := by
  rw [projectedF_def, projectedSNR_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  set m₀ := ⟪v, μ 0⟫
  set m₁ := ⟪v, μ 1⟫
  set d₀ := ⟪v, (Sigma 0).toEuclideanLin v⟫
  set d₁ := ⟪v, (Sigma 1).toEuclideanLin v⟫
  have hm₀ : m₀ - (pi 0 * m₀ + pi 1 * m₁) = pi 1 * (m₀ - m₁) := by
    calc m₀ - (pi 0 * m₀ + pi 1 * m₁) = (pi 0 + pi 1) * m₀ - (pi 0 * m₀ + pi 1 * m₁) := by
          rw [hpi_sum, one_mul]
      _ = pi 1 * (m₀ - m₁) := by ring
  have hm₁ : m₁ - (pi 0 * m₀ + pi 1 * m₁) = pi 0 * (m₁ - m₀) := by
    calc m₁ - (pi 0 * m₀ + pi 1 * m₁) = (pi 0 + pi 1) * m₁ - (pi 0 * m₀ + pi 1 * m₁) := by
          rw [hpi_sum, one_mul]
      _ = pi 0 * (m₁ - m₀) := by ring
  have hnum :
      pi 0 * (m₀ - (pi 0 * m₀ + pi 1 * m₁)) ^ 2 + pi 1 * (m₁ - (pi 0 * m₀ + pi 1 * m₁)) ^ 2 =
        (pi 0 * pi 1) * |⟪v, μ 1 - μ 0⟫| ^ 2 := by
    rw [hm₀, hm₁, inner_sub_right, sq_abs]
    change pi 0 * (pi 1 * (m₀ - m₁)) ^ 2 + pi 1 * (pi 0 * (m₁ - m₀)) ^ 2 =
      pi 0 * pi 1 * (m₁ - m₀) ^ 2
    calc pi 0 * (pi 1 * (m₀ - m₁)) ^ 2 + pi 1 * (pi 0 * (m₁ - m₀)) ^ 2
      _ = pi 0 * pi 1 * (pi 0 + pi 1) * (m₁ - m₀) ^ 2 := by ring
      _ = pi 0 * pi 1 * (m₁ - m₀) ^ 2 := by rw [hpi_sum, mul_one]
  have hden_eq : pi 0 * d₀ + pi 1 * d₁ = pi 1 * d₁ + pi 0 * d₀ := add_comm _ _
  rw [hnum, hden_eq, div_pow, Real.sq_sqrt hden, mul_div_assoc]

/-- **Corollary 1 (`cor:T_and_F`), square-root proportionality**: For $H = 2$ with
$\pi_1, \pi_2 \ge 0$, $\pi_1 + \pi_2 = 1$, and non-negative denominator,
$\sqrt{\Psi_j} = \sqrt{\pi_1 \pi_2}\,\Delta_j$ (so $\Delta_j \propto \sqrt{\Psi_j}$). -/
theorem sqrt_projectedF_eq_mul_projectedSNR
    {pi : Fin 2 → ℝ} (hpi₀ : 0 ≤ pi 0) (hpi₁ : 0 ≤ pi 1) (hpi_sum : pi 0 + pi 1 = 1)
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    {v : EuclideanSpace ℝ ι}
    (hden : 0 ≤ pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ + pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫) :
    Real.sqrt (projectedF pi μ Sigma v) =
      Real.sqrt (pi 0 * pi 1) * projectedSNR pi μ Sigma v := by
  rw [projectedF_eq_mul_sq_projectedSNR hpi_sum μ hden,
    Real.sqrt_mul (mul_nonneg hpi₀ hpi₁),
    Real.sqrt_sq (projectedSNR_nonneg pi μ Sigma v)]

private lemma ofLp_toEuclideanLin'
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (A.toEuclideanLin v).ofLp i = ∑ j : ι, A i j * v.ofLp j :=
  rfl

/-- **Corollary 1 (`cor:T_and_F`), rank-order equality**: For $H = 2$ with $\pi_1, \pi_2 > 0$ and
$\pi_1 + \pi_2 = 1$, the rank-order induced by $(\Psi_1, \ldots, \Psi_p)$ equals that induced by
$(\Delta_1, \ldots, \Delta_p)$. -/
theorem rankOrder_projectedF_eq_projectedSNR {α : Type*} [Fintype α]
    {pi : Fin 2 → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : pi 0 + pi 1 = 1)
    (μ : Fin 2 → EuclideanSpace ℝ ι) {Sigma : Fin 2 → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosSemidef)
    (v : α → EuclideanSpace ℝ ι) :
    rankOrder (fun j ↦ projectedF pi μ Sigma (v j)) =
      rankOrder (fun j ↦ projectedSNR pi μ Sigma (v j)) := by
  have hden : ∀ w : EuclideanSpace ℝ ι,
      0 ≤ pi 1 * ⟪w, (Sigma 1).toEuclideanLin w⟫ + pi 0 * ⟪w, (Sigma 0).toEuclideanLin w⟫ := by
    intro w
    have hq : ∀ h : Fin 2, 0 ≤ ⟪w, (Sigma h).toEuclideanLin w⟫ := by
      intro h
      have hpsd := (hSigma h).re_dotProduct_nonneg w.ofLp
      simpa [PiLp.inner_apply, ofLp_toEuclideanLin', Matrix.mulVec, dotProduct, mul_comm] using hpsd
    exact add_nonneg (mul_nonneg (hpi 1).le (hq 1)) (mul_nonneg (hpi 0).le (hq 0))
  classical
  ext j
  simp only [rankOrder_apply]
  have hfilt :
      Finset.univ.filter (fun i : α ↦ projectedF pi μ Sigma (v j) < projectedF pi μ Sigma (v i)) =
      Finset.univ.filter (fun i : α ↦
        projectedSNR pi μ Sigma (v j) < projectedSNR pi μ Sigma (v i)) := by
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [projectedF_eq_mul_sq_projectedSNR hpi_sum μ (hden (v j)),
      projectedF_eq_mul_sq_projectedSNR hpi_sum μ (hden (v i))]
    have hpi_prod : 0 < pi 0 * pi 1 := mul_pos (hpi 0) (hpi 1)
    rw [mul_lt_mul_iff_right₀ hpi_prod]
    exact sq_lt_sq₀ (projectedSNR_nonneg pi μ Sigma (v j)) (projectedSNR_nonneg pi μ Sigma (v i))
  rw [hfilt]

end Corollary1

section Theorem4

section AlgHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm' {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  simp only [PiLp.inner_apply, ofLp_toEuclideanLin', RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply j i]
  ring

private lemma toEuclideanLin_mul_apply' (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [ofLp_toEuclideanLin', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma posDef_quadForm_pos' {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hpos := hA.re_dotProduct_pos hv_lp
  simpa [PiLp.inner_apply, ofLp_toEuclideanLin', Matrix.mulVec, dotProduct, mul_comm] using hpos

private lemma vecMulVec_toEuclideanLin (u x : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin x = ⟪u, x⟫ • u := by
  ext i
  simp only [ofLp_toEuclideanLin', Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma not_ortho_cs_totalCov_aux {H : ℕ}
    {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} (Sigma : Fin H → Matrix ι ι ℝ)
    {SigmaX : Matrix ι ι ℝ} (hSigmaX : SigmaX.IsSymm)
    {S_CS : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hLin : ∀ h : Fin H, ∃ u_h ∈ S_CS,
      μ h - ∑ i : Fin H, pi i • μ i = SigmaX.toEuclideanLin u_h)
    {v : EuclideanSpace ℝ ι} (hPsi : projectedF pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ S_CS, ⟪SigmaX.toEuclideanLin v, u⟫ = 0) := by
  intro horth
  have hmean_eq : ∀ h : Fin H, ⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫ = 0 := by
    intro h
    obtain ⟨u_h, hu_mem, hu_eq⟩ := hLin h
    have h1 : ⟪v, μ h - ∑ i : Fin H, pi i • μ i⟫ = 0 := by
      rw [hu_eq, inner_toEuclideanLin_symm' hSigmaX]
      exact horth u_h hu_mem
    simpa [inner_sub_right, inner_sum, inner_smul_right] using h1
  apply hPsi
  rw [projectedF_def]
  have hnum_zero :
      ∑ h : Fin H, pi h * (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [hmean_eq h, sq, mul_zero, mul_zero]
  rw [hnum_zero, zero_div]

private lemma not_ortho_cs_withinCov_aux {H : ℕ}
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    {SigmaX : Matrix ι ι ℝ}
    (hTotalCov : ∀ x : EuclideanSpace ℝ ι,
      SigmaX.toEuclideanLin x =
        (pooledCov pi Sigma).toEuclideanLin x +
          ∑ h : Fin H, (pi h * ⟪μ h - ∑ i : Fin H, pi i • μ i, x⟫) •
            (μ h - ∑ i : Fin H, pi i • μ i))
    {S_CS : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hLin : ∀ h : Fin H, ∃ u_h ∈ S_CS,
      μ h - ∑ i : Fin H, pi i • μ i = SigmaX.toEuclideanLin u_h)
    {v : EuclideanSpace ℝ ι} (hPsi : projectedF pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ S_CS, ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  intro horth
  choose u_h hu_mem hu_eq using hLin
  set μBar : EuclideanSpace ℝ ι := ∑ i : Fin H, pi i • μ i
  set α : Fin H → ℝ := fun h ↦ ⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫
  have hα_inner : ∀ h : Fin H, α h = ⟪v, μ h - μBar⟫ := by
    intro h
    dsimp [α, μBar]
    simp [inner_sub_right, inner_sum, inner_smul_right]
  have hnum_pos : 0 < ∑ h : Fin H, pi h * α h ^ 2 := by
    have hnum_ne : ∑ h : Fin H, pi h * α h ^ 2 ≠ 0 := by
      intro h0
      apply hPsi
      rw [projectedF_def]
      change (∑ h : Fin H, pi h * α h ^ 2) / _ = 0
      rw [h0, zero_div]
    exact lt_of_le_of_ne
      (Finset.sum_nonneg fun h _ ↦ mul_nonneg (hpi h).le (sq_nonneg _)) hnum_ne.symm
  set w : EuclideanSpace ℝ ι := ∑ h : Fin H, (pi h * α h) • u_h h
  have hw_mem : w ∈ S_CS := Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (hu_mem h)
  set z : EuclideanSpace ℝ ι := ∑ h : Fin H, (pi h * α h) • (μ h - μBar)
  have hSigmaX_w : SigmaX.toEuclideanLin w = z := by
    dsimp [w, z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, ← hu_eq h]
  have hPool_pos : (pooledCov pi Sigma).PosDef := by
    rw [pooledCov_def]
    have hsum : ∀ s : Finset (Fin H), s.Nonempty → (∑ h ∈ s, pi h • Sigma h).PosDef := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using (hSigma a).smul (hpi a)
        · exact ((hSigma a).smul (hpi a)).add (ih hs')
    have huniv : (Finset.univ : Finset (Fin H)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ h : Fin H, pi h * α h ^ 2 = 0 := by
        rw [← Finset.sum_coe_sort]
        simp [hempty]
      linarith
    exact hsum Finset.univ huniv
  have hPool_symm : (pooledCov pi Sigma).IsSymm := hPool_pos.isHermitian
  have hvw0 : ⟪(pooledCov pi Sigma).toEuclideanLin v, w⟫ = 0 := horth w hw_mem
  have hv_SigmaX_w : ⟪SigmaX.toEuclideanLin w, v⟫ = ∑ h : Fin H, pi h * α h ^ 2 := by
    rw [hSigmaX_w]
    dsimp [z]
    simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [real_inner_comm v (μ h - μBar), ← hα_inner]
    ring
  have hzw_eq : ⟪z, w⟫ = ∑ h : Fin H, pi h * α h ^ 2 := by
    have htot := hTotalCov w
    have hinner := congrArg (fun u ↦ ⟪u, v⟫) htot
    rw [hv_SigmaX_w, inner_add_left, ← inner_toEuclideanLin_symm' hPool_symm,
      real_inner_comm ((pooledCov pi Sigma).toEuclideanLin v) w, hvw0, zero_add] at hinner
    have hsum_v :
        ⟪∑ h : Fin H, (pi h * ⟪μ h - μBar, w⟫) • (μ h - μBar), v⟫ = ⟪z, w⟫ := by
      dsimp [z]
      simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [real_inner_comm v (μ h - μBar), ← hα_inner, real_inner_comm w (μ h - μBar)]
      ring
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_right] at hzw_eq
    linarith
  have hzw_quad :
      ⟪z, w⟫ = ⟪w, (pooledCov pi Sigma).toEuclideanLin w⟫ +
        ∑ h : Fin H, pi h * ⟪μ h - μBar, w⟫ ^ 2 := by
    have htot := hTotalCov w
    have hinner := congrArg (fun u ↦ ⟪u, w⟫) htot
    rw [hSigmaX_w, inner_add_left, ← inner_toEuclideanLin_symm' hPool_symm] at hinner
    have hsum_w :
        ⟪∑ h : Fin H, (pi h * ⟪μ h - μBar, w⟫) • (μ h - μBar), w⟫ =
          ∑ h : Fin H, pi h * ⟪μ h - μBar, w⟫ ^ 2 := by
      simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun h _ ↦ by ring
    linarith
  have hwithin_pos : 0 < ⟪w, (pooledCov pi Sigma).toEuclideanLin w⟫ :=
    posDef_quadForm_pos' hPool_pos hw_ne
  have hcs :
      (∑ h : Fin H, pi h * α h ^ 2) ^ 2 ≤
        (∑ h : Fin H, pi h * α h ^ 2) * (∑ h : Fin H, pi h * ⟪μ h - μBar, w⟫ ^ 2) := by
    have hzw_sum : ⟪z, w⟫ = ∑ h : Fin H, (Real.sqrt (pi h) * α h) *
        (Real.sqrt (pi h) * ⟪μ h - μBar, w⟫) := by
      dsimp [z]
      simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hsq : Real.sqrt (pi h) * Real.sqrt (pi h) = pi h := Real.mul_self_sqrt (hpi h).le
      calc (pi h * α h) * ⟪μ h - μBar, w⟫
        _ = (Real.sqrt (pi h) * Real.sqrt (pi h)) * α h * ⟪μ h - μBar, w⟫ := by rw [hsq]
        _ = Real.sqrt (pi h) * α h * (Real.sqrt (pi h) * ⟪μ h - μBar, w⟫) := by ring
    conv_lhs => rw [← hzw_eq, hzw_sum]
    have hsq1 : (∑ h : Fin H, (Real.sqrt (pi h) * α h) ^ 2) = ∑ h : Fin H, pi h * α h ^ 2 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hpi h).le]
    have hsq2 : (∑ h : Fin H, (Real.sqrt (pi h) * ⟪μ h - μBar, w⟫) ^ 2) =
        ∑ h : Fin H, pi h * ⟪μ h - μBar, w⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hpi h).le]
    rw [← hsq1, ← hsq2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  nlinarith

omit [DecidableEq ι] in
private lemma sum_real_smul_condSliceMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hXL2 : MemLp X 2 P)
    {H : ℕ} {Ytilde : Ω → Fin H} (hYtilde : Measurable Ytilde)
    (hpos : ∀ h : Fin H, 0 < P.real {ω | Ytilde ω = h}) :
    ∑ h : Fin H, P.real {ω | Ytilde ω = h} • condSliceMean P X Ytilde h = ∫ ω, X ω ∂P := by
  let A : Fin H → Set Ω := fun h ↦ {ω | Ytilde ω = h}
  have hA_meas : ∀ h, MeasurableSet (A h) := fun h ↦ hYtilde (measurableSet_singleton h)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun h₁ h₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hA_union : (⋃ h : Fin H, A h) = Set.univ := by ext ω; simp [A]
  have hXint : Integrable X P := hXL2.integrable one_le_two
  have hcond : ∀ h : Fin H, P.real (A h) • condSliceMean P X Ytilde h = ∫ ω in A h, X ω ∂P := by
    intro h
    rw [condSliceMean_def]
    change P.real (A h) • ∫ ω, X ω ∂((P (A h))⁻¹ • P.restrict (A h)) = ∫ ω in A h, X ω ∂P
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real]
    exact smul_inv_smul₀ (hpos h).ne' _
  calc ∑ h : Fin H, P.real (A h) • condSliceMean P X Ytilde h
      = ∑ h : Fin H, ∫ ω in A h, X ω ∂P := Finset.sum_congr rfl fun h _ ↦ hcond h
    _ = ∫ ω in ⋃ h : Fin H, A h, X ω ∂P :=
        (integral_iUnion_fintype hA_meas hA_disj fun _ ↦ hXint.integrableOn).symm
    _ = ∫ ω, X ω ∂P := by rw [hA_union, setIntegral_univ]

end AlgHelpers

/-- **Theorem 4 (`thm:F_CDS_CS`), Part 1 (total predictor covariance $\boldsymbol{\Sigma}_X$)**:
For a response `Y` sliced into `H` positive-probability categories via `slice : β → Fin H`, under
the conditional-independence dimension reduction condition `IsCondIndepDRS` and the SIR linearity
condition `IsLinearCondExp` on the central subspace $\mathcal{S}_{Y \mid \mathbf{X}}$, if
$\Psi_j \ne 0$, then $\boldsymbol{\Sigma}_X \mathbf{v}_j \not\perp
\mathcal{S}_{Y \mid \mathbf{X}}$. -/
theorem projectedF_ne_zero_not_ortho_cs_totalCov
    {Ω ι β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X) (hXL2 : MemLp X 2 P)
    {Y : Ω → β} (hY : Measurable Y)
    (hCS : IsCondIndepDRS P X hX Y (condCentralSubspace P X hX Y))
    (hLin : IsLinearCondExp P X (condCentralSubspace P X hX Y))
    {H : ℕ} {slice : β → Fin H} (hslice : Measurable slice)
    (hpos : ∀ h : Fin H, 0 < P.real {ω | slice (Y ω) = h})
    {v : EuclideanSpace ℝ ι}
    (hPsi : projectedF (fun h ↦ P.real {ω | slice (Y ω) = h})
      (fun h ↦ condSliceMean P X (slice ∘ Y) h)
      (fun h ↦ condSliceCov P X (slice ∘ Y) h) v ≠ 0) :
    ¬ (∀ u ∈ condCentralSubspace P X hX Y,
      ⟪(TauCeti.covMatrix (P.map X)).toEuclideanLin v, u⟫ = 0) := by
  have hSigmaX : (TauCeti.covMatrix (P.map X)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix (P.map X))
  have hmean_sum := sum_real_smul_condSliceMean hXL2 (hslice.comp hY) hpos
  have hLinRange :
      ∀ h : Fin H, ∃ u_h ∈ condCentralSubspace P X hX Y,
        condSliceMean P X (slice ∘ Y) h -
            ∑ i : Fin H, P.real {ω | slice (Y ω) = i} • condSliceMean P X (slice ∘ Y) i =
          (TauCeti.covMatrix (P.map X)).toEuclideanLin u_h := by
    intro h
    have hmem := sir_centered_slice_mean_mem_cov_range hX hXL2 hY hCS hLin hslice h (hpos h)
    rcases LinearMap.mem_range.mp hmem with ⟨⟨u_h, hu_mem⟩, hu_eq⟩
    rw [← hmean_sum] at hu_eq
    exact ⟨u_h, hu_mem, hu_eq.symm⟩
  exact not_ortho_cs_totalCov_aux (fun h ↦ condSliceCov P X (slice ∘ Y) h) hSigmaX hLinRange hPsi

/-- **Theorem 4 (`thm:F_CDS_CS`), Part 1 (pooled within-slice covariance
$\boldsymbol{\Sigma} = \sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$)**: Under the SIR hypotheses
`IsCondIndepDRS` and `IsLinearCondExp` on $\mathcal{S}_{Y \mid \mathbf{X}}$ and positive-definite
within-slice covariances, by the law of total covariance across slices
(`covMatrix_eq_pooledSliceCov_add_between`), $\Psi_j \ne 0$ also implies
$\boldsymbol{\Sigma} \mathbf{v}_j \not\perp \mathcal{S}_{Y \mid \mathbf{X}}$. -/
theorem projectedF_ne_zero_not_ortho_cs_withinCov
    {Ω ι β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X) (hXL2 : MemLp X 2 P)
    {Y : Ω → β} (hY : Measurable Y)
    (hCS : IsCondIndepDRS P X hX Y (condCentralSubspace P X hX Y))
    (hLin : IsLinearCondExp P X (condCentralSubspace P X hX Y))
    {H : ℕ} {slice : β → Fin H} (hslice : Measurable slice)
    (hpos : ∀ h : Fin H, 0 < P.real {ω | slice (Y ω) = h})
    (hSigma : ∀ h : Fin H, (condSliceCov P X (slice ∘ Y) h).PosDef)
    {v : EuclideanSpace ℝ ι}
    (hPsi : projectedF (fun h ↦ P.real {ω | slice (Y ω) = h})
      (fun h ↦ condSliceMean P X (slice ∘ Y) h)
      (fun h ↦ condSliceCov P X (slice ∘ Y) h) v ≠ 0) :
    ¬ (∀ u ∈ condCentralSubspace P X hX Y,
      ⟪(pooledSliceCov P X (slice ∘ Y)).toEuclideanLin v, u⟫ = 0) := by
  let pi : Fin H → ℝ := fun h ↦ P.real {ω | slice (Y ω) = h}
  let μ : Fin H → EuclideanSpace ℝ ι := fun h ↦ condSliceMean P X (slice ∘ Y) h
  let Sigma : Fin H → Matrix ι ι ℝ := fun h ↦ condSliceCov P X (slice ∘ Y) h
  have hmean_sum := sum_real_smul_condSliceMean hXL2 (hslice.comp hY) hpos
  have hLinRange :
      ∀ h : Fin H, ∃ u_h ∈ condCentralSubspace P X hX Y,
        μ h - ∑ i : Fin H, pi i • μ i = (TauCeti.covMatrix (P.map X)).toEuclideanLin u_h := by
    intro h
    have hmem := sir_centered_slice_mean_mem_cov_range hX hXL2 hY hCS hLin hslice h (hpos h)
    rcases LinearMap.mem_range.mp hmem with ⟨⟨u_h, hu_mem⟩, hu_eq⟩
    rw [← hmean_sum] at hu_eq
    exact ⟨u_h, hu_mem, hu_eq.symm⟩
  have hTotalCov : ∀ x : EuclideanSpace ℝ ι,
      (TauCeti.covMatrix (P.map X)).toEuclideanLin x =
        (pooledCov pi Sigma).toEuclideanLin x +
          ∑ h : Fin H, (pi h * ⟪μ h - ∑ i : Fin H, pi i • μ i, x⟫) •
            (μ h - ∑ i : Fin H, pi i • μ i) := by
    intro x
    have hcov := covMatrix_eq_pooledSliceCov_add_between hXL2 (hslice.comp hY) hpos
    have hlin := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin x) hcov
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, vecMulVec_toEuclideanLin, smul_smul] at hlin
    rw [hlin, ← hmean_sum]
    rfl
  have hwithin : ¬ (∀ u ∈ condCentralSubspace P X hX Y,
      ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) :=
    not_ortho_cs_withinCov_aux hpos hSigma hTotalCov hLinRange hPsi
  simpa only [pooledCov_def, pooledSliceCov_def, Function.comp_apply] using hwithin

/-- **Theorem 4 (`thm:F_CDS_CS`), Part 2 (repaired)**: For a multiclass categorical response under
the multivariate normal population model with pooled covariance $\boldsymbol{\Sigma} =
\sum_{h=1}^H \pi_h \boldsymbol{\Sigma}_h$, under the non-dominance / unique-Bayes-optimality
hypothesis `hUnique` (each class attains strict unique Bayes optimality at some point in
$\mathbb{R}^p$), if $\Psi_j \ne 0$, then
$\boldsymbol{\Sigma} \mathbf{v}_j \not\perp \mathcal{S}_{D(Y \mid \mathbf{X})}$. -/
theorem projectedF_ne_zero_not_ortho_cds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin H, pi h = 1)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma : ∀ h, (Sigma h).PosDef)
    (hUnique : ∀ h : Fin H, ∃ x₀ : EuclideanSpace ℝ ι,
      ∀ k : Fin H, k ≠ h →
        pi k * normalPopDensities μ Sigma k x₀ < pi h * normalPopDensities μ Sigma h x₀)
    {v : EuclideanSpace ℝ ι} (hPsi : projectedF pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  have hPool : (pooledCov pi Sigma).PosDef := by
    rw [pooledCov_def]
    have hsum : ∀ s : Finset (Fin H), s.Nonempty → (∑ h ∈ s, pi h • Sigma h).PosDef := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using (hSigma a).smul (hpi a)
        · exact ((hSigma a).smul (hpi a)).add (ih hs')
    exact hsum Finset.univ Finset.univ_nonempty
  set S := pooledCov pi Sigma
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hPool.det_pos.ne'
  have hS_symm : S.IsSymm := hPool.isHermitian
  have hB_le : ldaSubspace S μ ≤ centralDiscriminantSubspace pi (normalPopDensities μ Sigma) := by
    rw [qda_centralDiscriminantSubspace_eq hpi hSigma hUnique,
      qda_linear_sup_quad_eq_lda_sup_quad hpi_sum μ hSigma hPool]
    exact le_sup_left
  intro horth
  have hmean_eq : ∀ h : Fin H, ⟪v, μ h⟫ = ⟪v, μ 0⟫ := by
    intro h
    have hmem : S⁻¹.toEuclideanLin (μ h - μ 0) ∈
        centralDiscriminantSubspace pi (normalPopDensities μ Sigma) :=
      hB_le (Submodule.subset_span ⟨h, rfl⟩)
    have h0 := horth (S⁻¹.toEuclideanLin (μ h - μ 0)) hmem
    have hone : (1 : Matrix ι ι ℝ).toEuclideanLin (μ h - μ 0) = μ h - μ 0 := by
      simp
    have hadj : ⟪S.toEuclideanLin v, S⁻¹.toEuclideanLin (μ h - μ 0)⟫ = ⟪v, μ h - μ 0⟫ := by
      rw [← inner_toEuclideanLin_symm' hS_symm v (S⁻¹.toEuclideanLin (μ h - μ 0)),
        ← toEuclideanLin_mul_apply', Matrix.mul_nonsing_inv _ hS_unit, hone]
    rw [hadj, inner_sub_right] at h0
    linarith
  apply hPsi
  rw [projectedF_def]
  have hbar : ∑ i : Fin H, pi i * ⟪v, μ i⟫ = ⟪v, μ 0⟫ := by
    simp_rw [hmean_eq]
    rw [← Finset.sum_mul, hpi_sum, one_mul]
  have hnum_zero :
      ∑ h : Fin H, pi h * (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [hmean_eq h, hbar, sub_self, sq, mul_zero, mul_zero]
  rw [hnum_zero, zero_div]

/-- **Theorem 4 (`thm:F_CDS_CS`), Part 2 (homoscedastic case)**: For a multiclass categorical
response under equal class covariances $\boldsymbol{\Sigma}_0 = \cdots = \boldsymbol{\Sigma}_{H-1}$
and pooled covariance $\boldsymbol{\Sigma}$, if $\Psi_j \ne 0$, then
$\boldsymbol{\Sigma} \mathbf{v}_j$ is unconditionally not orthogonal to the central discriminant
subspace $\mathcal{S}_{D(Y \mid \mathbf{X})}$ (without requiring non-dominance). -/
theorem projectedF_ne_zero_not_ortho_cds_of_eq_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℕ} [NeZero H]
    {pi : Fin H → ℝ} (hpi : ∀ h, 0 < pi h) (hpi_sum : ∑ h : Fin H, pi h = 1)
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (hSigma0 : (Sigma 0).PosDef) (hSigma_eq : ∀ h : Fin H, Sigma h = Sigma 0)
    {v : EuclideanSpace ℝ ι} (hPsi : projectedF pi μ Sigma v ≠ 0) :
    ¬ (∀ u ∈ centralDiscriminantSubspace pi (normalPopDensities μ Sigma),
        ⟪(pooledCov pi Sigma).toEuclideanLin v, u⟫ = 0) := by
  have hSigma_const : Sigma = fun _ : Fin H ↦ Sigma 0 := funext hSigma_eq
  have hPool : pooledCov pi Sigma = Sigma 0 := by
    rw [pooledCov_def, hSigma_const]
    dsimp only
    rw [← Finset.sum_smul, hpi_sum, one_smul]
  have hCDS :
      centralDiscriminantSubspace pi (normalPopDensities μ Sigma) = ldaSubspace (Sigma 0) μ := by
    rw [hSigma_const]
    exact lda_centralDiscriminantSubspace_eq hpi hSigma0
  have hS_unit : IsUnit (Sigma 0).det := isUnit_iff_ne_zero.mpr hSigma0.det_pos.ne'
  have hS_symm : (Sigma 0).IsSymm := hSigma0.isHermitian
  intro horth
  have hmean_eq : ∀ h : Fin H, ⟪v, μ h⟫ = ⟪v, μ 0⟫ := by
    intro h
    have hmem : (Sigma 0)⁻¹.toEuclideanLin (μ h - μ 0) ∈
        centralDiscriminantSubspace pi (normalPopDensities μ Sigma) := by
      rw [hCDS]
      exact Submodule.subset_span ⟨h, rfl⟩
    have h0 := horth ((Sigma 0)⁻¹.toEuclideanLin (μ h - μ 0)) hmem
    rw [hPool] at h0
    have hone : (1 : Matrix ι ι ℝ).toEuclideanLin (μ h - μ 0) = μ h - μ 0 := by
      simp
    have hadj :
        ⟪(Sigma 0).toEuclideanLin v, (Sigma 0)⁻¹.toEuclideanLin (μ h - μ 0)⟫ =
          ⟪v, μ h - μ 0⟫ := by
      rw [← inner_toEuclideanLin_symm' hS_symm v ((Sigma 0)⁻¹.toEuclideanLin (μ h - μ 0)),
        ← toEuclideanLin_mul_apply', Matrix.mul_nonsing_inv _ hS_unit, hone]
    rw [hadj, inner_sub_right] at h0
    linarith
  apply hPsi
  rw [projectedF_def]
  have hbar : ∑ i : Fin H, pi i * ⟪v, μ i⟫ = ⟪v, μ 0⟫ := by
    simp_rw [hmean_eq]
    rw [← Finset.sum_mul, hpi_sum, one_mul]
  have hnum_zero :
      ∑ h : Fin H, pi h * (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [hmean_eq h, hbar, sub_self, sq, mul_zero, mul_zero]
  rw [hnum_zero, zero_div]

end Theorem4

end Papers.arxiv_2510_27593
