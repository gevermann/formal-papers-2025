module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_12342.HelmholtzSurface
public import Papers.arxiv_2508_12342.OperatorSplitting

/-!
# Spectral Projections, Dilating Eigenvectors, and Angle-Universal Convergence

This module formalizes under standard Lean axioms the spectral-projection analysis, dilating
eigenvector theory, incident-angle-universal convergence results, and Hilbert-space projection
characterizations of Paul E. Barbone, Mark Spivack, and Orsola Rath Spivack, *Convergence analysis
of Left-Right splitting surface scattering method* (`arXiv:2508.12342v1`).

For the Left-Right (L-R) surface scattering operator equation $(L + R)\psi = \psi_{\mathrm{inc}}$
with data-space iterating operator $B = -R L^{-1}$ and solution-space conjugate
$\widetilde{B} = -L^{-1} R$, we establish four interconnected themes:

1. **Incident-angle-universal Left-Right convergence**: Because $L$ and $R$ depend solely on the
   surface profile $z = h(x)$, wavenumber $k$, and collocation grid rather than the incident
   angle $\theta$, whenever $\rho(-R L^{-1}) < 1$ on a discretized $N$-point grid, the L-R partial
   sums converge to $(L + R)^{-1} \psi_{\mathrm{inc}}$ simultaneously for *every* incident angle
   $\theta \in \mathbb{R}$ (grazing, normal, or backward-going) while each incident plane wave
   satisfies the global two-dimensional Helmholtz PDE. In the Banach contraction regime
   $\|B\| < 1$, convergence is uniform across $\theta \in \mathbb{R}$ for any uniformly
   norm-bounded angle-indexed incident family, including `sampledSurfacePlaneWave`.
2. **Dilating eigenpairs and single-eigenvector exact vs. partial-sum solutions**: We formalize
   `IsDilatingEigenpair`, prove the intertwining equivalences $(L v_0, \mu)$ for $B$ versus
   $(v_0, \mu)$ for $\widetilde{B}$ with $L^{-1}(B^n(L v_0)) = \mu^n v_0$, derive the exact
   eigenvalue relation $(L + R)(L^{-1} v) = (1 - \mu) v$ and exact inverse formula
   $A^{-1} v = (1 - \mu)^{-1} L^{-1} v$ valid for every $\mu \neq 1$ (both $|\mu| < 1$ and
   $|\mu| > 1$), prove the finite partial-sum closed form
   $S_n(v) = \frac{\mu^{n+1} - 1}{\mu - 1} L^{-1} v = (1 - \mu)^{-1} L^{-1} v +
   \mu^n \frac{\mu}{\mu - 1} L^{-1} v$, and prove the sharp convergence/divergence dichotomy.
3. **Oblique spectral projections, eigenvector deflation, and exact spectral inversion**: We prove
   that any finite subset sum of pairwise-orthogonal idempotents is idempotent, construct the
   rank-1 oblique coordinate projections $P_i(v) = \alpha_i v_i$ (`basisCoordProj`) associated with
   an eigenbasis of a non-self-adjoint operator, prove non-orthogonality of $\mathrm{ran}(P_i)$ and
   $\ker(P_i)$ when eigenvectors are non-orthogonal, derive the spectral partial-sum expansion,
   prove convergence after subtracting a finite set of dilating eigenmodes, establish the repaired
   exact spectral inverse formula $A^{-1} v = \sum_i (1 - \mu_i)^{-1} L^{-1} P_i v$, and verify on
   the non-self-adjoint triangular scattering benchmark $(L(2), R(1))$ that the literal printed
   formula replacing $P_i v$ by $P_i v_i$ does not hold.
4. **Hilbert-space projection equivalences and self-adjoint rank-1 deflation**: On a complete
   inner product space, we prove the four-way equivalence for nonzero continuous idempotents $Q$
   (`Q = Q.range.starProjection`, `IsSelfAdjoint Q`, `‖Q‖ = 1`, `Q.range ⟂ Q.ker`), the full
   five-way equivalence including `‖I - Q‖ = 1` when $Q \neq 0$ and $Q \neq I$, strict norm
   excess `1 < ‖Q‖` for oblique projections (instantiated on $(L(2), R(1))$), and self-adjoint
   rank-1 deflation where $Q = I - P$ removes a unit eigenvector $v$ using $v$ alone.

## Main declarations

- `Papers.arxiv_2508_12342.sampledSurfacePlaneWave`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_sampledSurfacePlaneWave_of_spectralRadius_lt_one`,
  `Papers.arxiv_2508_12342.angle_universal_lrPartialSum_convergence_toEuclidean`,
  `Papers.arxiv_2508_12342.tendstoUniformly_lrPartialSum_of_norm_lt_one`,
  `Papers.arxiv_2508_12342.tendstoUniformly_lrPartialSum_sampledSurfacePlaneWave_of_norm_lt_one`:
  sampled rough-surface Helmholtz plane waves and angle-universal L-R series convergence.
- `Papers.arxiv_2508_12342.IsDilatingEigenpair`,
  `Papers.arxiv_2508_12342.lrIterOp_apply_coe_eq_smul_iff`,
  `Papers.arxiv_2508_12342.isDilatingEigenpair_lrIterOp_apply_iff`,
  `Papers.arxiv_2508_12342.lrTotalOp_symm_eq_one_sub_smul`,
  `Papers.arxiv_2508_12342.symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul`,
  `Papers.arxiv_2508_12342.lrPartialSum_apply_of_lrIterOp_eq_smul`,
  `Papers.arxiv_2508_12342.lrPartialSum_eq_inv_one_sub_add_pow_smul`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_of_lrIterOp_eq_smul_of_norm_lt_one`,
  `Papers.arxiv_2508_12342.not_exists_tendsto_lrPartialSum_of_isDilatingEigenpair`:
  dilating eigenpairs, solution/data-space similarity, exact single-eigenvector inversion, partial
  sums, and convergence/divergence dichotomy.
- `Papers.arxiv_2508_12342.isIdempotentElem_sum_of_pairwise_comp_eq_zero`,
  `Papers.arxiv_2508_12342.basisCoordProj`,
  `Papers.arxiv_2508_12342.not_isOrtho_range_ker_basisCoordProj`,
  `Papers.arxiv_2508_12342.lrPartialSum_eq_symm_sum_geom_div`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_sub_dilating_modes`,
  `Papers.arxiv_2508_12342.symm_apply_eq_sum_basisCoordProj`,
  `Papers.arxiv_2508_12342.literalEqExactRHS`,
  `Papers.arxiv_2508_12342.lrBenchDivergentBasis`,
  `Papers.arxiv_2508_12342.literalEqExactRHS_counterexample_lrBench`:
  oblique basis projections, spectral partial sums, dominant-eigenvector subtraction, repaired
  exact spectral inverse formula, and non-self-adjoint triangular counterexample.
- `Papers.arxiv_2508_12342.hilbert_projection_tfae_of_ne_zero`,
  `Papers.arxiv_2508_12342.hilbert_projection_tfae`,
  `Papers.arxiv_2508_12342.one_lt_norm_and_not_isSelfAdjoint_of_not_isOrtho_range_ker`,
  `Papers.arxiv_2508_12342.oblique_basisCoordProj_lrBench_one_lt_norm`,
  `Papers.arxiv_2508_12342.selfAdjoint_rankOne_orthogonal_deflation`:
  Hilbert-space projection equivalences, oblique norm > 1 theorem, and self-adjoint rank-1
  orthogonal eigenvector deflation.

## Source correspondence

- `convergence-new.tex`, Section 1 `(a)` (lines 215--217),
  Section 3 `(1)`--`(2)` (lines 431--439), and Section 6 `(3)` (lines 881--882):
  `sampledSurfacePlaneWave`,
  `tendsto_lrPartialSum_sampledSurfacePlaneWave_of_spectralRadius_lt_one`,
  `angle_universal_lrPartialSum_convergence_toEuclidean`,
  `angle_universal_lrPartialSum_convergence_of_norm_lt_one`,
  `tendstoUniformly_lrPartialSum_sampledSurfacePlaneWave_of_norm_lt_one`.
- Section 4 (`\label{eigvecresults}`, lines 446--460) and Section 4.1 (`\label{projectionmethod}`,
  lines 510--535, Equations `\label{finitesum}`):
  `IsDilatingEigenpair`, `lrIterOp_apply_coe_eq_smul_iff`,
  `isDilatingEigenpair_lrIterOp_apply_iff`, `symm_lrIterOp_pow_apply_coe_eq_pow_smul`,
  `lrTotalOp_symm_eq_one_sub_smul`, `symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul`,
  `lrPartialSum_apply_of_lrIterOp_eq_smul`, `lrPartialSum_eq_inv_one_sub_add_pow_smul`,
  `tendsto_lrPartialSum_of_lrIterOp_eq_smul_of_norm_lt_one`,
  `not_exists_tendsto_lrPartialSum_of_isDilatingEigenpair`.
- Section 4.1 (lines 475--509 & 535--539, Equations `\label{snv}` and `\label{exact}`) and
  Appendix A (lines 947--965, Equation `\label{modified}`):
  `isIdempotentElem_sum_of_pairwise_comp_eq_zero`, `basisCoordProj`,
  `not_isOrtho_range_ker_basisCoordProj`, `lrPartialSum_eq_symm_sum_pow_coord`,
  `lrPartialSum_eq_symm_sum_geom_div`, `tendsto_lrPartialSum_sub_dilating_modes`,
  `tendsto_lrPartialSum_sub_add_exact_dilating_modes`,
  `symm_apply_eq_sum_basisCoordProj`, `symm_apply_eq_sum_coord_div`,
  `literalEqExactRHS`, `literalEqExactRHS_counterexample_lrBench`.
- Appendix A (lines 923--945 and Footnote 3, lines 934--938):
  `hilbert_projection_tfae_of_ne_zero`, `hilbert_projection_tfae`,
  `one_lt_norm_and_not_isSelfAdjoint_of_not_isOrtho_range_ker`,
  `oblique_basisCoordProj_lrBench_one_lt_norm`, `selfAdjoint_rankOne_orthogonal_deflation`.

## Formalization Notes

- `arXiv:2508.12342v1`, Section 4.1, Equation `(16)` (`\label{exact}`, lines 536--539): In
  extending the single-eigenvector inverse formula $A^{-1} v_i = (1 - \lambda_i)^{-1} L^{-1} v_i$
  linearly to a general vector $v = \sum_i P_i v$, Equation `\label{exact}` prints
  $A^{-1} v = \sum_i \frac{1}{1 - \lambda_i} L^{-1} P_i v_i$ with $v_i$ in place of $v$ on the
  right-hand side, making the right-hand side independent of $v$ since $P_i v_i = v_i$. The
  counterexample `literalEqExactRHS_counterexample_lrBench` on the discretized non-self-adjoint
  triangular pair $(L(2), R(1))$ verifies this discrepancy, while
  `symm_apply_eq_sum_basisCoordProj` and `symm_apply_eq_sum_coord_div` prove the intended identity
  $A^{-1} v = \sum_i (1 - \lambda_i)^{-1} L^{-1} P_i v$.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Matrix NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2508_12342

/-! ### Incident-angle-universal Left-Right convergence -/

section AngleUniversalConvergence

/-- Discretized incident plane wave sampled at collocation abscissae $x_0, \dots, x_{N-1}$ along a
rough surface graph $z = h(x)$ at wavenumber $k$ and grazing angle $\theta$. -/
def sampledSurfacePlaneWave (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i ↦ incidentPlaneWave2D k θ (surfacePoint h (xs i))

/-- Definitional formula for `sampledSurfacePlaneWave`. -/
theorem sampledSurfacePlaneWave_def (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ) :
    sampledSurfacePlaneWave k θ h xs =
      WithLp.toLp 2 fun i ↦ incidentPlaneWave2D k θ (surfacePoint h (xs i)) := rfl

/-- Coordinate evaluation of `sampledSurfacePlaneWave`. -/
@[simp, grind =]
theorem sampledSurfacePlaneWave_apply (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ)
    (i : Fin N) :
    sampledSurfacePlaneWave k θ h xs i = incidentPlaneWave2D k θ (surfacePoint h (xs i)) := rfl

/-- Every coordinate of `sampledSurfacePlaneWave` has unit complex modulus, independently of the
incident angle $\theta$, wavenumber $k$, and surface profile $h$. -/
@[grind =]
theorem norm_sampledSurfacePlaneWave_apply (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ)
    (i : Fin N) :
    ‖sampledSurfacePlaneWave k θ h xs i‖ = 1 := by
  rw [sampledSurfacePlaneWave_apply, norm_incidentPlaneWave2D]

/-- Euclidean norm squared of `sampledSurfacePlaneWave` on an $N$-point surface grid equals $N$,
independently of the incident angle $\theta$. -/
theorem norm_sq_sampledSurfacePlaneWave (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ) :
    ‖sampledSurfacePlaneWave k θ h xs‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Euclidean norm of `sampledSurfacePlaneWave` on an $N$-point surface grid equals $\sqrt{N}$,
independently of the incident angle $\theta$. -/
@[simp, grind =]
theorem norm_sampledSurfacePlaneWave (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ) :
    ‖sampledSurfacePlaneWave k θ h xs‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sampledSurfacePlaneWave]

/-- On any nonempty collocation grid ($N > 0$), `sampledSurfacePlaneWave` is nonzero for every
wavenumber $k$, incident angle $\theta$, and surface profile $h$. -/
theorem sampledSurfacePlaneWave_ne_zero (k θ : ℝ) (h : ℝ → ℝ) {N : ℕ} (xs : Fin N → ℝ)
    (hN : 0 < N) :
    sampledSurfacePlaneWave k θ h xs ≠ 0 := by
  intro hzero
  let i₀ : Fin N := ⟨0, hN⟩
  have hi₀ : sampledSurfacePlaneWave k θ h xs i₀ = 0 := by rw [hzero]; rfl
  rw [sampledSurfacePlaneWave_apply] at hi₀
  exact incidentPlaneWave2D_ne_zero k θ (surfacePoint h (xs i₀)) hi₀

/-- Discretized Left-Right partial sums converge to $(L + R)^{-1} \psi_{\mathrm{inc}}$ for a
sampled incident plane wave at *any* angle $\theta \in \mathbb{R}$ whenever $L$ is lower
triangular with nonzero diagonal and $\rho(-R L^{-1}) < 1$. -/
theorem tendsto_lrPartialSum_sampledSurfacePlaneWave_of_spectralRadius_lt_one {N : ℕ}
    {L R : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) (hrho : spectralRadius ℂ (-(R * L⁻¹)) < 1)
    (k θ : ℝ) (h : ℝ → ℝ) (xs : Fin N → ℝ) :
    Tendsto (fun n : ℕ ↦
        lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n
          (sampledSurfacePlaneWave k θ h xs))
      atTop (𝓝 ((L + R)⁻¹.toEuclideanLin (sampledSurfacePlaneWave k θ h xs))) := by
  have hA : IsUnit (L + R) := isUnit_add_of_spectralRadius_lt_one hL hdiag hrho
  exact (forall_tendsto_lrPartialSum_toEuclidean_iff_spectralRadius_lt_one hL hdiag hA).mpr hrho
    (sampledSurfacePlaneWave k θ h xs)

/-- **Incident-angle-universal discretized Left-Right convergence**: when a surface discretization
$(L, R)$ has lower-triangular $L$ with nonzero diagonal and $\rho(-R L^{-1}) < 1$, the total matrix
$L + R$ is invertible and, simultaneously for every incident angle $\theta \in \mathbb{R}$
(grazing, near-normal, or backward-going), `incidentPlaneWave2D k θ` solves the global planar
Helmholtz PDE while the Left-Right partial sums converge to the exact discretized surface field. -/
theorem angle_universal_lrPartialSum_convergence_toEuclidean {N : ℕ}
    {L R : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) (hrho : spectralRadius ℂ (-(R * L⁻¹)) < 1)
    (k : ℝ) (h : ℝ → ℝ) (xs : Fin N → ℝ) :
    IsUnit (L + R) ∧
      ∀ θ : ℝ,
        SatisfiesHelmholtz2D k (incidentPlaneWave2D k θ) Set.univ ∧
          Tendsto (fun n : ℕ ↦
              lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n
                (sampledSurfacePlaneWave k θ h xs))
            atTop (𝓝 ((L + R)⁻¹.toEuclideanLin (sampledSurfacePlaneWave k θ h xs))) :=
  ⟨isUnit_add_of_spectralRadius_lt_one hL hdiag hrho, fun θ ↦
    ⟨satisfiesHelmholtz2D_incidentPlaneWave2D k θ,
      tendsto_lrPartialSum_sampledSurfacePlaneWave_of_spectralRadius_lt_one
        hL hdiag hrho k θ h xs⟩⟩

/-- Continuous Banach/Hilbert counterpart of incident-angle-universal convergence: under
`‖lrIterOp L R‖ < 1` on a complete normed space, the Left-Right partial sums converge to
`(lrTotalEquiv L R hB).symm (hInc θ)` for every incident angle $\theta \in \mathbb{R}$ and any
angle-indexed family of surface fields `hInc : ℝ → E`. -/
theorem angle_universal_lrPartialSum_convergence_of_norm_lt_one
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} (hB : ‖lrIterOp L R‖ < 1) (hInc : ℝ → E) :
    ∀ θ : ℝ,
      Tendsto (fun n : ℕ ↦ lrPartialSum L R n (hInc θ))
        atTop (𝓝 ((lrTotalEquiv L R hB).symm (hInc θ))) :=
  fun θ ↦ tendsto_lrPartialSum_of_norm_lt_one hB (hInc θ)

/-- Uniform-in-angle geometric truncation bound and `TendstoUniformly` convergence across all
incident angles $\theta \in \mathbb{R}$ for any uniformly norm-bounded family `hInc : ℝ → E` when
`‖lrIterOp L R‖ < 1`. -/
theorem tendstoUniformly_lrPartialSum_of_norm_lt_one
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} (hB : ‖lrIterOp L R‖ < 1) {hInc : ℝ → E} {M : ℝ}
    (hM : ∀ θ : ℝ, ‖hInc θ‖ ≤ M) :
    TendstoUniformly (fun (n : ℕ) (θ : ℝ) ↦ lrPartialSum L R n (hInc θ))
      (fun θ : ℝ ↦ (lrTotalEquiv L R hB).symm (hInc θ)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1sub : 0 < 1 - ‖lrIterOp L R‖ := sub_pos.mpr hB
  let C : ℝ := ‖L.symm.toContinuousLinearMap‖ / (1 - ‖lrIterOp L R‖) * max M 0
  have hpow : Tendsto (fun n : ℕ ↦ C * ‖lrIterOp L R‖ ^ (n + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖lrIterOp L R‖ ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hB)
    simpa using h0.const_mul C
  filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn θ
  rw [dist_eq_norm, norm_sub_rev]
  have hbd := norm_lrPartialSum_sub_lrTotalEquiv_symm_le hB n (hInc θ)
  have hθM : ‖hInc θ‖ ≤ max M 0 := (hM θ).trans (le_max_left M 0)
  have hfac_nn : 0 ≤ ‖L.symm.toContinuousLinearMap‖ * ‖lrIterOp L R‖ ^ (n + 1) /
      (1 - ‖lrIterOp L R‖) :=
    div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) h1sub.le
  have hle : ‖lrPartialSum L R n (hInc θ) - (lrTotalEquiv L R hB).symm (hInc θ)‖ ≤
      C * ‖lrIterOp L R‖ ^ (n + 1) := by
    calc
      ‖lrPartialSum L R n (hInc θ) - (lrTotalEquiv L R hB).symm (hInc θ)‖
          ≤ ‖L.symm.toContinuousLinearMap‖ * ‖lrIterOp L R‖ ^ (n + 1) /
              (1 - ‖lrIterOp L R‖) * ‖hInc θ‖ := hbd
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖lrIterOp L R‖ ^ (n + 1) /
            (1 - ‖lrIterOp L R‖) * max M 0 := mul_le_mul_of_nonneg_left hθM hfac_nn
      _ = C * ‖lrIterOp L R‖ ^ (n + 1) := by dsimp [C]; ring
  exact hle.trans_lt hn

/-- Uniform convergence in $\theta \in \mathbb{R}$ (`TendstoUniformly`) of discretized Left-Right
partial sums on `sampledSurfacePlaneWave k · h xs` whenever the Euclidean iterating operator is a
strict contraction. -/
theorem tendstoUniformly_lrPartialSum_sampledSurfacePlaneWave_of_norm_lt_one {N : ℕ}
    {L R : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0)
    (hB : ‖lrIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R)‖ < 1)
    (k : ℝ) (h : ℝ → ℝ) (xs : Fin N → ℝ) :
    TendstoUniformly
      (fun (n : ℕ) (θ : ℝ) ↦
        lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n
          (sampledSurfacePlaneWave k θ h xs))
      (fun θ : ℝ ↦
        (lrTotalEquiv (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R)
            hB).symm
          (sampledSurfacePlaneWave k θ h xs))
      atTop :=
  tendstoUniformly_lrPartialSum_of_norm_lt_one hB (M := Real.sqrt N) fun θ ↦
    (norm_sampledSurfacePlaneWave k θ h xs).le

end AngleUniversalConvergence

/-! ### Dilating eigenpairs and single-eigenvector exact & partial-sum solutions -/

section DilatingEigenvectors

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A nonzero vector $v$ and scalar $\mu$ form a *dilating eigenpair* of a continuous linear
operator $B : E \to_L E$ if $B v = \mu v$ and $1 < \|\mu\|$. -/
def IsDilatingEigenpair (B : E →L[𝕜] E) (v : E) (μ : 𝕜) : Prop :=
  v ≠ 0 ∧ B v = μ • v ∧ 1 < ‖μ‖

/-- Definitional unfolding of `IsDilatingEigenpair`. -/
theorem isDilatingEigenpair_def (B : E →L[𝕜] E) (v : E) (μ : 𝕜) :
    IsDilatingEigenpair B v μ ↔ v ≠ 0 ∧ B v = μ • v ∧ 1 < ‖μ‖ := Iff.rfl

/-- Simplification characterization of `IsDilatingEigenpair`. -/
@[simp, grind =]
theorem isDilatingEigenpair_iff {B : E →L[𝕜] E} {v : E} {μ : 𝕜} :
    IsDilatingEigenpair B v μ ↔ v ≠ 0 ∧ B v = μ • v ∧ 1 < ‖μ‖ := Iff.rfl

/-- The eigenvector in a dilating eigenpair is nonzero. -/
theorem IsDilatingEigenpair.vec_ne_zero {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : v ≠ 0 := h.1

/-- Eigenvalue equation `B v = μ • v` of a dilating eigenpair. -/
theorem IsDilatingEigenpair.apply_eq_smul {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : B v = μ • v := h.2.1

/-- Modulus bound `1 < ‖μ‖` of a dilating eigenpair. -/
theorem IsDilatingEigenpair.one_lt_norm {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : 1 < ‖μ‖ := h.2.2

/-- Every dilating eigenvalue is nonzero. -/
theorem IsDilatingEigenpair.eigenvalue_ne_zero {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : μ ≠ 0 := by
  intro h0
  have hn := h.one_lt_norm
  rw [h0, norm_zero] at hn
  linarith

/-- Every dilating eigenvalue satisfies $\mu \neq 1$. -/
theorem IsDilatingEigenpair.eigenvalue_ne_one {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : μ ≠ 1 := by
  intro h1
  have hn := h.one_lt_norm
  rw [h1, norm_one] at hn
  exact lt_irrefl 1 hn

/-- An operator admitting a dilating eigenpair necessarily has operator norm strictly exceeding
$1$. -/
theorem IsDilatingEigenpair.one_lt_opNorm {B : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (h : IsDilatingEigenpair B v μ) : 1 < ‖B‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr h.vec_ne_zero
  have hle : ‖μ‖ * ‖v‖ ≤ ‖B‖ * ‖v‖ := by
    rw [← norm_smul, ← h.apply_eq_smul]
    exact B.le_opNorm v
  exact h.one_lt_norm.trans_le (le_of_mul_le_mul_right hle hv_pos)

/-- Powers of a continuous linear operator scale any eigenvector by powers of its eigenvalue:
if $T v = \mu v$, then $T^k v = \mu^k v$ for all $k \in \mathbb{N}$. -/
theorem continuousLinearMap_pow_apply_of_eq_smul {T : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : T v = μ • v) (k : ℕ) :
    (T ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]

/-- Data/solution-space eigenvector intertwining: $L v_0$ is an eigenvector of $B = -R L^{-1}$ with
eigenvalue $\mu$ if and only if $v_0$ is an eigenvector of $\widetilde{B} = -L^{-1} R$ with
eigenvalue $\mu$. -/
theorem lrIterOp_apply_coe_eq_smul_iff (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (v₀ : E) (μ : 𝕜) :
    lrIterOp L R (L v₀) = μ • L v₀ ↔ lrSolIterOp L R v₀ = μ • v₀ := by
  have hconj := DFunLike.congr_fun (lrSolIterOp_eq_conj L R) v₀
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hconj
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hconj, h, map_smul, L.symm_apply_apply]
  · apply L.symm.injective
    rw [← hconj, h, map_smul, L.symm_apply_apply]

/-- Dilating eigenpair intertwining: $(L v_0, \mu)$ is a dilating eigenpair of `lrIterOp L R` if
and only if $(v_0, \mu)$ is a dilating eigenpair of `lrSolIterOp L R`. -/
theorem isDilatingEigenpair_lrIterOp_apply_iff (L : E ≃L[𝕜] E) (R : E →L[𝕜] E) (v₀ : E) (μ : 𝕜) :
    IsDilatingEigenpair (lrIterOp L R) (L v₀) μ ↔ IsDilatingEigenpair (lrSolIterOp L R) v₀ μ := by
  rw [isDilatingEigenpair_iff, isDilatingEigenpair_iff, ne_eq, L.map_eq_zero_iff, ← ne_eq,
    lrIterOp_apply_coe_eq_smul_iff]

/-- If $L v_0$ is a $\mu$-eigenvector of $B = -R L^{-1}$, then the $n$-th term of the Left-Right
series at incident field $L v_0$ equals $\mu^n v_0$. -/
theorem symm_lrIterOp_pow_apply_coe_eq_pow_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v₀ : E} {μ : 𝕜}
    (hv : lrIterOp L R (L v₀) = μ • L v₀) (n : ℕ) :
    L.symm ((lrIterOp L R ^ n) (L v₀)) = μ ^ n • v₀ := by
  rw [continuousLinearMap_pow_apply_of_eq_smul hv n, map_smul, L.symm_apply_apply]

/-- Iterates of `lrIterOp L R` on a $\mu$-eigenvector $v$ satisfy $B^k v = \mu^k v$. -/
theorem lrIterOp_pow_apply_of_eq_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) (k : ℕ) :
    (lrIterOp L R ^ k) v = μ ^ k • v :=
  continuousLinearMap_pow_apply_of_eq_smul hv k

/-- Expanded preconditioned eigenvalue identity $v + R(L^{-1} v) = (1 - \mu) v$ for any
$\mu$-eigenvector $v$ of $B = -R L^{-1}$. -/
theorem add_apply_symm_eq_one_sub_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) :
    v + R (L.symm v) = (1 - μ) • v := by
  have hRL : R (L.symm v) = -(μ • v) := by
    rw [← neg_neg (R (L.symm v)), ← lrIterOp_apply, hv]
  rw [hRL, sub_smul, one_smul, sub_eq_add_neg]

/-- Exact preconditioned forward-operator identity $(L + R)(L^{-1} v) = (1 - \mu) v$ for any
$\mu$-eigenvector $v$ of `lrIterOp L R`. -/
theorem lrTotalOp_symm_eq_one_sub_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) :
    lrTotalOp L R (L.symm v) = (1 - μ) • v := by
  have h := DFunLike.congr_fun (lrTotalOp_comp_symm L R) v
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [h, hv, sub_smul, one_smul]

/-- **Exact single-eigenvector inverse formula**: whenever $A : E \simeq_L E$ represents
`lrTotalOp L R` and $v$ satisfies $B v = \mu v$ with $\mu \neq 1$, the exact solution is
$A^{-1} v = (1 - \mu)^{-1} L^{-1} v$, regardless of whether $\|\mu\| < 1$ or $1 < \|\mu\|$. -/
theorem symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) (hμ : μ ≠ 1) :
    A.symm v = (1 - μ)⁻¹ • L.symm v := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  apply A.injective
  rw [A.apply_symm_apply]
  symm
  change A.toContinuousLinearMap ((1 - μ)⁻¹ • L.symm v) = v
  rw [hA, map_smul, lrTotalOp_symm_eq_one_sub_smul hv, smul_smul, inv_mul_cancel₀ h1μ, one_smul]

/-- Finite geometric-sum formula $S_n(v) = \bigl(\sum_{k=0}^n \mu^k\bigr) L^{-1} v$ for any
$\mu$-eigenvector $v$ of `lrIterOp L R`. -/
theorem lrPartialSum_apply_of_lrIterOp_eq_smul_geom {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E}
    {μ : 𝕜} (hv : lrIterOp L R v = μ • v) (n : ℕ) :
    lrPartialSum L R n v = (∑ k ∈ Finset.range (n + 1), μ ^ k) • L.symm v := by
  rw [lrPartialSum_apply_eq_symm_sum]
  have hsum : ∑ k ∈ Finset.range (n + 1), (lrIterOp L R ^ k) v =
      (∑ k ∈ Finset.range (n + 1), μ ^ k) • v := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ lrIterOp_pow_apply_of_eq_smul hv k
  rw [hsum, map_smul]

/-- Closed-form single-eigenvector Left-Right partial sum
$S_n(v) = \frac{\mu^{n+1} - 1}{\mu - 1} L^{-1} v$ for $\mu \neq 1$. -/
theorem lrPartialSum_apply_of_lrIterOp_eq_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) (hμ : μ ≠ 1) (n : ℕ) :
    lrPartialSum L R n v = ((μ ^ (n + 1) - 1) / (μ - 1)) • L.symm v := by
  rw [lrPartialSum_apply_of_lrIterOp_eq_smul_geom hv n, geom_sum_eq hμ (n + 1)]

/-- Decomposition of the single-eigenvector partial sum into the exact limit
$(1 - \mu)^{-1} L^{-1} v$ (obtained by discarding $\mu^{n+1}$ in $\frac{\mu^{n+1} - 1}{\mu - 1}$)
plus the transient/divergent geometric mode $\mu^n \bigl(\frac{\mu}{\mu - 1} L^{-1} v\bigr)$. -/
theorem lrPartialSum_eq_inv_one_sub_add_pow_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) (hμ : μ ≠ 1) (n : ℕ) :
    lrPartialSum L R n v = (1 - μ)⁻¹ • L.symm v + μ ^ n • ((μ / (μ - 1)) • L.symm v) := by
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hsc : (μ ^ (n + 1) - 1) / (μ - 1) = (1 - μ)⁻¹ + μ ^ n * (μ / (μ - 1)) := by
    rw [pow_succ]
    field_simp [hμ1, h1μ]
    ring
  rw [lrPartialSum_apply_of_lrIterOp_eq_smul hv hμ n, hsc, add_smul, mul_smul]

/-- Norm of the $(n + 1)$-st partial-sum increment along a $\mu$-eigenvector $v$:
$\|S_{n+1}(v) - S_n(v)\| = \|\mu\|^{n+1} \|L^{-1} v\|$. -/
theorem norm_lrPartialSum_succ_sub_of_lrIterOp_eq_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v : E}
    {μ : 𝕜} (hv : lrIterOp L R v = μ • v) (n : ℕ) :
    ‖lrPartialSum L R (n + 1) v - lrPartialSum L R n v‖ = ‖μ‖ ^ (n + 1) * ‖L.symm v‖ := by
  rw [lrPartialSum_succ_sub, lrIterOp_pow_apply_of_eq_smul hv (n + 1), map_smul, norm_smul,
    norm_pow]

/-- **Contractive-eigenvector convergence**: if $B v = \mu v$ with $\|\mu\| < 1$, then the partial
sums $S_n(v)$ converge as $n \to \infty$ to $(1 - \mu)^{-1} L^{-1} v$. -/
theorem tendsto_lrPartialSum_of_lrIterOp_eq_smul_of_norm_lt_one {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {v : E} {μ : 𝕜} (hv : lrIterOp L R v = μ • v) (hμ : ‖μ‖ < 1) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop (𝓝 ((1 - μ)⁻¹ • L.symm v)) := by
  have hμ1 : μ ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hμ
    exact lt_irrefl 1 hμ
  simp_rw [lrPartialSum_eq_inv_one_sub_add_pow_smul hv hμ1]
  have hp : Tendsto (fun n : ℕ ↦ μ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ
  have hsmul : Tendsto (fun n : ℕ ↦ μ ^ n • ((μ / (μ - 1)) • L.symm v)) atTop (𝓝 0) := by
    simpa using hp.smul_const ((μ / (μ - 1)) • L.symm v)
  simpa using tendsto_const_nhds.add hsmul

/-- When $A : E \simeq_L E$ represents `lrTotalOp L R` and $B v = \mu v$ with $\|\mu\| < 1$, the
partial sums $S_n(v)$ converge to the exact solution $A^{-1} v$. -/
theorem tendsto_lrPartialSum_symm_of_lrIterOp_eq_smul_of_norm_lt_one {L A : E ≃L[𝕜] E}
    {R : E →L[𝕜] E} (hA : A.toContinuousLinearMap = lrTotalOp L R) {v : E} {μ : 𝕜}
    (hv : lrIterOp L R v = μ • v) (hμ : ‖μ‖ < 1) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop (𝓝 (A.symm v)) := by
  have hμ1 : μ ≠ 1 := fun h1 ↦ lt_irrefl 1 (by simp [h1] at hμ)
  rw [symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA hv hμ1]
  exact tendsto_lrPartialSum_of_lrIterOp_eq_smul_of_norm_lt_one hv hμ

/-- Along a dilating eigenpair $(v, \mu)$ of `lrIterOp L R`, the step-increment norms
$\|S_{n+1}(v) - S_n(v)\|$ grow without bound as $n \to \infty$. -/
theorem tendsto_norm_lrPartialSum_succ_sub_atTop_of_isDilatingEigenpair {L : E ≃L[𝕜] E}
    {R : E →L[𝕜] E} {v : E} {μ : 𝕜} (h : IsDilatingEigenpair (lrIterOp L R) v μ) :
    Tendsto (fun n : ℕ ↦ ‖lrPartialSum L R (n + 1) v - lrPartialSum L R n v‖) atTop atTop := by
  simp_rw [norm_lrPartialSum_succ_sub_of_lrIterOp_eq_smul h.apply_eq_smul]
  have hLpos : 0 < ‖L.symm v‖ := norm_pos_iff.mpr (L.symm.map_eq_zero_iff.not.mpr h.vec_ne_zero)
  have hpow : Tendsto (fun n : ℕ ↦ ‖μ‖ ^ (n + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_atTop_of_one_lt h.one_lt_norm)
  exact hpow.atTop_mul_const hLpos

/-- **Dilating-eigenvector divergence**: if $(v, \mu)$ is a dilating eigenpair of `lrIterOp L R`,
then the Left-Right partial sums $S_n(v)$ diverge and have no limit in $E$. -/
theorem not_exists_tendsto_lrPartialSum_of_isDilatingEigenpair {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {v : E} {μ : 𝕜} (h : IsDilatingEigenpair (lrIterOp L R) v μ) :
    ¬ ∃ w : E, Tendsto (fun n : ℕ ↦ lrPartialSum L R n v) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have hshift : Tendsto (fun n : ℕ ↦ lrPartialSum L R (n + 1) v) atTop (𝓝 w) :=
    (tendsto_add_atTop_iff_nat 1).mpr hw
  have hdiff0 : Tendsto (fun n : ℕ ↦ ‖lrPartialSum L R (n + 1) v - lrPartialSum L R n v‖)
      atTop (𝓝 0) := by
    simpa [sub_self] using (hshift.sub hw).norm
  have hdiv := tendsto_norm_lrPartialSum_succ_sub_atTop_of_isDilatingEigenpair h
  exact not_tendsto_nhds_of_tendsto_atTop hdiv 0 hdiff0

end DilatingEigenvectors

/-! ### Oblique spectral projections, spectral series expansion, and exact-formula erratum -/

section ObliqueSpectralProjections

section PairwiseOrthogonalIdempotents

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any finite subset sum of pairwise-orthogonal continuous idempotent operators is again an
idempotent operator (a projection). -/
theorem isIdempotentElem_sum_of_pairwise_comp_eq_zero {P : ι → E →L[𝕜] E}
    (hidem : ∀ i : ι, IsIdempotentElem (P i))
    (horth : ∀ i j : ι, i ≠ j → P i ∘L P j = 0) (s : Finset ι) :
    IsIdempotentElem (∑ i ∈ s, P i) := by
  classical
  change (∑ i ∈ s, P i) * (∑ j ∈ s, P j) = ∑ i ∈ s, P i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hni ↦ (hni hi).elim)).trans (hidem i).eq
  exact horth i j hji.symm

/-- Disjoint finite subset sums of pairwise-orthogonal operators compose to zero. -/
theorem sum_comp_sum_eq_zero_of_disjoint {P : ι → E →L[𝕜] E}
    (horth : ∀ i j : ι, i ≠ j → P i ∘L P j = 0) {s t : Finset ι} (hst : Disjoint s t) :
    (∑ i ∈ s, P i) ∘L (∑ j ∈ t, P j) = 0 := by
  change (∑ i ∈ s, P i) * (∑ j ∈ t, P j) = 0
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact horth i j fun hEq ↦ Finset.disjoint_left.mp hst hi (hEq ▸ hj)

end PairwiseOrthogonalIdempotents

section BasisProjections

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Rank-1 oblique coordinate projection $P_i(v) = \alpha_i v_i$ onto the span of the $i$-th basis
vector $b_i$ along the span of the remaining basis vectors, where $\alpha_i$ is the $i$-th basis
coordinate of $v$. -/
def basisCoordProj (b : Module.Basis ι 𝕜 E) (i : ι) : E →L[𝕜] E :=
  ((b.coord i).smulRight (b i)).toContinuousLinearMap

/-- Definitional formula for `basisCoordProj`. -/
theorem basisCoordProj_def (b : Module.Basis ι 𝕜 E) (i : ι) :
    basisCoordProj b i = ((b.coord i).smulRight (b i)).toContinuousLinearMap := rfl

/-- Pointwise evaluation `basisCoordProj b i v = (b.coord i v) • b i`. -/
@[simp, grind =]
theorem basisCoordProj_apply (b : Module.Basis ι 𝕜 E) (i : ι) (v : E) :
    basisCoordProj b i v = (b.coord i v) • b i := rfl

/-- `basisCoordProj b i` fixes the $i$-th basis vector $b_i$. -/
@[grind =]
theorem basisCoordProj_self (b : Module.Basis ι 𝕜 E) (i : ι) :
    basisCoordProj b i (b i) = b i := by
  rw [basisCoordProj_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same, one_smul]

/-- `basisCoordProj b i` annihilates every basis vector $b_j$ with $j \neq i$. -/
theorem basisCoordProj_of_ne (b : Module.Basis ι 𝕜 E) {i j : ι} (hij : j ≠ i) :
    basisCoordProj b i (b j) = 0 := by
  rw [basisCoordProj_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hij.symm,
    zero_smul]

/-- Every `basisCoordProj b i` is nonzero. -/
theorem basisCoordProj_ne_zero (b : Module.Basis ι 𝕜 E) (i : ι) :
    basisCoordProj b i ≠ 0 := by
  intro h0
  have hb := DFunLike.congr_fun h0 (b i)
  rw [basisCoordProj_self, zero_apply] at hb
  exact b.ne_zero i hb

/-- Every `basisCoordProj b i` is idempotent. -/
theorem isIdempotentElem_basisCoordProj (b : Module.Basis ι 𝕜 E) (i : ι) :
    IsIdempotentElem (basisCoordProj b i) := by
  ext v
  change basisCoordProj b i (basisCoordProj b i v) = basisCoordProj b i v
  rw [basisCoordProj_apply b i v, map_smul, basisCoordProj_self]

/-- Distinct basis projections satisfy $P_i P_j = 0$ for $i \neq j$. -/
theorem basisCoordProj_comp_of_ne (b : Module.Basis ι 𝕜 E) {i j : ι} (hij : i ≠ j) :
    basisCoordProj b i ∘L basisCoordProj b j = 0 := by
  ext v
  simp [basisCoordProj_of_ne b hij.symm]

/-- The sum of `basisCoordProj b i` over any finite subset $s$ of indices is a projection. -/
theorem isIdempotentElem_sum_basisCoordProj (b : Module.Basis ι 𝕜 E) (s : Finset ι) :
    IsIdempotentElem (∑ i ∈ s, basisCoordProj b i) :=
  isIdempotentElem_sum_of_pairwise_comp_eq_zero
    (isIdempotentElem_basisCoordProj b) (fun _ _ h ↦ basisCoordProj_comp_of_ne b h) s

/-- Resolution of the identity $\sum_i P_i = I$ for a finite basis `b`. -/
theorem sum_basisCoordProj_eq_id [Fintype ι] (b : Module.Basis ι 𝕜 E) :
    ∑ i : ι, basisCoordProj b i = ContinuousLinearMap.id 𝕜 E := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, basisCoordProj_apply,
    Module.Basis.coord_apply, ContinuousLinearMap.id_apply]
  exact b.sum_repr v

/-- The range of `basisCoordProj b i` is the one-dimensional line $\mathbb{K} \cdot b_i$. -/
theorem range_basisCoordProj (b : Module.Basis ι 𝕜 E) (i : ι) :
    LinearMap.range (basisCoordProj b i).toLinearMap = 𝕜 ∙ b i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b i))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨b i, basisCoordProj_self b i⟩

/-- Each `basisCoordProj b i` has rank $1$. -/
theorem finrank_range_basisCoordProj (b : Module.Basis ι 𝕜 E) (i : ι) :
    Module.finrank 𝕜 (LinearMap.range (basisCoordProj b i).toLinearMap) = 1 := by
  rw [range_basisCoordProj, finrank_span_singleton (b.ne_zero i)]

end BasisProjections

section NonOrthogonalRangeKer

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Whenever a basis vector $b_i$ has nonzero inner product with another basis vector $b_j$
($j \neq i$), the range and null space of `basisCoordProj b i` are *not* orthogonal subspaces. -/
theorem not_isOrtho_range_ker_basisCoordProj (b : Module.Basis ι 𝕜 E) {i : ι}
    (h : ∃ j : ι, j ≠ i ∧ ⟪b i, b j⟫_𝕜 ≠ 0) :
    ¬ (LinearMap.range (basisCoordProj b i).toLinearMap ⟂
        LinearMap.ker (basisCoordProj b i).toLinearMap) := by
  obtain ⟨j, hji, hinner⟩ := h
  intro horth
  have hmem_range : b i ∈ LinearMap.range (basisCoordProj b i).toLinearMap :=
    ⟨b i, basisCoordProj_self b i⟩
  have hmem_ker : b j ∈ LinearMap.ker (basisCoordProj b i).toLinearMap :=
    basisCoordProj_of_ne b hji
  exact hinner (inner_eq_zero_symm.mp (horth hmem_range (b j) hmem_ker))

end NonOrthogonalRangeKer

section SpectralPartialSumAndInverse

private lemma tendsto_sum_finset {ι α E' : Type*} [NormedAddCommGroup E'] {l : Filter α}
    (s : Finset ι) {f : ι → α → E'} {g : ι → E'}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- Spectral expansion of the $k$-th power of `lrIterOp L R` in terms of an eigenbasis $b$ with
eigenvalues $\mu$: $B^k v = \sum_i \mu_i^k P_i v$. -/
theorem lrIterOp_pow_eq_sum_basisCoordProj {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i)
    (k : ℕ) (v : E) :
    (lrIterOp L R ^ k) v = ∑ i : ι, (μ i ^ k) • basisCoordProj b i v := by
  have hv : v = ∑ i : ι, basisCoordProj b i v := by
    have hid := DFunLike.congr_fun (sum_basisCoordProj_eq_id b) v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] at hid
    exact hid.symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisCoordProj_apply, map_smul, lrIterOp_pow_apply_of_eq_smul (heig i) k, smul_comm]

/-- Spectral partial-sum expansion in projection form:
$S_n(v) = L^{-1} \sum_i \sum_{k=0}^n \mu_i^k P_i v$. -/
theorem lrPartialSum_eq_symm_sum_pow_basisCoordProj {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i)
    (n : ℕ) (v : E) :
    lrPartialSum L R n v =
      L.symm (∑ i : ι, ∑ k ∈ Finset.range (n + 1), (μ i ^ k) • basisCoordProj b i v) := by
  rw [lrPartialSum_apply_eq_symm_sum]
  congr 1
  calc
    ∑ k ∈ Finset.range (n + 1), (lrIterOp L R ^ k) v
        = ∑ k ∈ Finset.range (n + 1), ∑ i : ι, (μ i ^ k) • basisCoordProj b i v :=
          Finset.sum_congr rfl fun k _ ↦ lrIterOp_pow_eq_sum_basisCoordProj heig k v
    _ = ∑ i : ι, ∑ k ∈ Finset.range (n + 1), (μ i ^ k) • basisCoordProj b i v := Finset.sum_comm

/-- Spectral partial-sum expansion in basis-coordinate form:
$S_n(v) = L^{-1} \sum_i \sum_{k=0}^n (\mu_i^k \alpha_i) b_i$, where
$\alpha_i = b.\mathrm{coord}_i(v)$. -/
theorem lrPartialSum_eq_symm_sum_pow_coord {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i)
    (n : ℕ) (v : E) :
    lrPartialSum L R n v =
      L.symm (∑ i : ι, ∑ k ∈ Finset.range (n + 1), (μ i ^ k * b.coord i v) • b i) := by
  rw [lrPartialSum_eq_symm_sum_pow_basisCoordProj heig n v]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [basisCoordProj_apply, smul_smul]

/-- Closed-form spectral partial-sum expansion when every eigenvalue satisfies $\mu_i \neq 1$:
$S_n(v) = L^{-1} \sum_i \alpha_i \frac{\mu_i^{n+1} - 1}{\mu_i - 1} b_i$. -/
theorem lrPartialSum_eq_symm_sum_geom_div {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i)
    (hμ : ∀ i : ι, μ i ≠ 1) (n : ℕ) (v : E) :
    lrPartialSum L R n v =
      L.symm (∑ i : ι, (b.coord i v * ((μ i ^ (n + 1) - 1) / (μ i - 1))) • b i) := by
  rw [lrPartialSum_eq_symm_sum_pow_coord heig n v]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgeom := geom_sum_eq (hμ i) (n + 1)
  calc
    ∑ k ∈ Finset.range (n + 1), (μ i ^ k * b.coord i v) • b i
        = (∑ k ∈ Finset.range (n + 1), μ i ^ k * b.coord i v) • b i := (Finset.sum_smul ..).symm
    _ = ((∑ k ∈ Finset.range (n + 1), μ i ^ k) * b.coord i v) • b i := by rw [Finset.sum_mul]
    _ = (b.coord i v * ((μ i ^ (n + 1) - 1) / (μ i - 1))) • b i := by rw [hgeom, mul_comm]

/-- **Repaired exact spectral inverse formula** in projection form: when $A : E \simeq_L E$
represents `lrTotalOp L R` and `b` is an eigenbasis of `lrIterOp L R` with eigenvalues
$\mu_i \neq 1$, for every incident vector $v \in E$,
$A^{-1} v = \sum_i (1 - \mu_i)^{-1} L^{-1}(P_i v)$. -/
theorem symm_apply_eq_sum_basisCoordProj {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜}
    (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i) (hμ : ∀ i : ι, μ i ≠ 1) (v : E) :
    A.symm v = ∑ i : ι, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v) := by
  have hv : v = ∑ i : ι, basisCoordProj b i v := by
    have hid := DFunLike.congr_fun (sum_basisCoordProj_eq_id b) v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] at hid
    exact hid.symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisCoordProj_apply, map_smul,
    symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA (heig i) (hμ i), map_smul, smul_comm]

/-- Repaired exact spectral inverse formula in coordinate form:
$A^{-1} v = \sum_i \frac{\alpha_i}{1 - \mu_i} L^{-1} b_i$. -/
theorem symm_apply_eq_sum_coord_div {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜}
    (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i) (hμ : ∀ i : ι, μ i ≠ 1) (v : E) :
    A.symm v = ∑ i : ι, (b.coord i v / (1 - μ i)) • L.symm (b i) := by
  rw [symm_apply_eq_sum_basisCoordProj hA heig hμ v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisCoordProj_apply, map_smul, smul_smul, div_eq_inv_mul]

/-- **Multi-eigenvector spectral deflation**: subtracting a finite set $D$ of dominant/dilating
eigencomponents $P_i v$ ($i \in D$) from $v$ leaves a modified incident vector
$v' = v - \sum_{i \in D} P_i v$ whose Left-Right partial sums converge whenever all remaining
eigenvalues satisfy $\|\mu_i\| < 1$. -/
theorem tendsto_lrPartialSum_sub_dilating_modes [DecidableEq ι] {L : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i)
    (D : Finset ι) (hrem : ∀ i : ι, i ∉ D → ‖μ i‖ < 1) (v : E) :
    Tendsto (fun n : ℕ ↦ lrPartialSum L R n (v - ∑ i ∈ D, basisCoordProj b i v))
      atTop (𝓝 (∑ i ∈ Dᶜ, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v))) := by
  have hv' : v - ∑ i ∈ D, basisCoordProj b i v = ∑ i ∈ Dᶜ, basisCoordProj b i v := by
    have hid := DFunLike.congr_fun (sum_basisCoordProj_eq_id b) v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] at hid
    have hsplit := Finset.sum_add_sum_compl D (fun i ↦ basisCoordProj b i v)
    rw [hid] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  have hlin : ∀ n : ℕ, lrPartialSum L R n (v - ∑ i ∈ D, basisCoordProj b i v) =
      ∑ i ∈ Dᶜ, b.coord i v • lrPartialSum L R n (b i) := fun n ↦ by
    rw [hv', map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisCoordProj_apply, map_smul]
  simp_rw [hlin]
  refine tendsto_sum_finset Dᶜ fun i hi ↦ ?_
  have hlt : ‖μ i‖ < 1 := hrem i (Finset.mem_compl.mp hi)
  have heq : (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v) =
      b.coord i v • ((1 - μ i)⁻¹ • L.symm (b i)) := by
    rw [basisCoordProj_apply, map_smul, smul_comm]
  rw [heq]
  exact (tendsto_lrPartialSum_of_lrIterOp_eq_smul_of_norm_lt_one (heig i) hlt).const_smul
    (b.coord i v)

omit [Fintype ι] in
/-- Adding the exact analytic inverse contribution $\sum_{i \in D} (1 - \mu_i)^{-1} L^{-1}(P_i v)$
of the subtracted dilating modes to the deflated Left-Right partial sums recovers the exact full
solution $A^{-1} v$ in the limit $n \to \infty$. -/
theorem tendsto_lrPartialSum_sub_add_exact_dilating_modes {L A : E ≃L[𝕜] E}
    {R : E →L[𝕜] E} (hA : A.toContinuousLinearMap = lrTotalOp L R) {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, lrIterOp L R (b i) = μ i • b i) (D : Finset ι)
    (hD : ∀ i ∈ D, μ i ≠ 1) (hrem : ∀ i : ι, i ∉ D → ‖μ i‖ < 1) (v : E) :
    Tendsto
      (fun n : ℕ ↦
        lrPartialSum L R n (v - ∑ i ∈ D, basisCoordProj b i v) +
          ∑ i ∈ D, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v))
      atTop (𝓝 (A.symm v)) := by
  classical
  let _ : Finite ι := b.linearIndependent.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  have hμ_all : ∀ i : ι, μ i ≠ 1 := fun i ↦ by
    by_cases hi : i ∈ D
    · exact hD i hi
    · intro h1
      have hlt := hrem i hi
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have hsum_eq : (∑ i ∈ Dᶜ, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v)) +
      (∑ i ∈ D, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i v)) = A.symm v := by
    rw [add_comm, Finset.sum_add_sum_compl, symm_apply_eq_sum_basisCoordProj hA heig hμ_all v]
  rw [← hsum_eq]
  exact (tendsto_lrPartialSum_sub_dilating_modes heig D hrem v).add tendsto_const_nhds

/-- Constant right-hand side $\sum_i (1 - \mu_i)^{-1} L^{-1}(P_i b_i)$ obtained when the basis
eigenvectors $b_i$ are substituted in place of the incident vector $v$. -/
def literalEqExactRHS (L : E ≃L[𝕜] E) (b : Module.Basis ι 𝕜 E) (μ : ι → 𝕜) : E :=
  ∑ i : ι, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i (b i))

/-- Definitional formula for `literalEqExactRHS`. -/
theorem literalEqExactRHS_def (L : E ≃L[𝕜] E) (b : Module.Basis ι 𝕜 E) (μ : ι → 𝕜) :
    literalEqExactRHS L b μ = ∑ i : ι, (1 - μ i)⁻¹ • L.symm (basisCoordProj b i (b i)) := rfl

/-- Simplification of `literalEqExactRHS` via $P_i b_i = b_i$. -/
@[simp, grind =]
theorem literalEqExactRHS_eq_sum (L : E ≃L[𝕜] E) (b : Module.Basis ι 𝕜 E) (μ : ι → 𝕜) :
    literalEqExactRHS L b μ = ∑ i : ι, (1 - μ i)⁻¹ • L.symm (b i) := by
  simp [literalEqExactRHS_def]

end SpectralPartialSumAndInverse

/-! ### Non-orthogonal eigenbasis of the divergent `Fin 2` scattering benchmark -/

section DivergentBenchmarkEigenbasis

/-- Explicit non-orthogonal eigenbasis $b_0 = (1, 0)^{\mathsf{T}}, b_1 = (1, -2)^{\mathsf{T}}$ of
the non-self-adjoint iterating operator $B = -R(1) L(2)^{-1}$ on `EuclideanSpace ℂ (Fin 2)` with
simple eigenvalues $\mu_0 = -2$ (dilating) and $\mu_1 = 0$. -/
def lrBenchDivergentBasis : Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  Module.Basis.mk (v := ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), -2]])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      have h1 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add] at h1
      have hg1 : g 1 = 0 := by linear_combination -(1 / 2 : ℂ) * h1
      have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_one, hg1, add_zero] at h0
      intro i
      fin_cases i
      · exact h0
      · exact hg1)
    (by
      intro x _
      let vec : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), -2]]
      have hx : x = (x 0 + (1 / 2 : ℂ) * x 1) • vec 0 + (-(1 / 2 : ℂ) * x 1) • vec 1 := by
        ext i
        fin_cases i
        · simp [vec, PiLp.add_apply, PiLp.smul_apply]
        · simp [vec, PiLp.add_apply, PiLp.smul_apply]; ring
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- Evaluation of `lrBenchDivergentBasis` at index $i \in \{0, 1\}$. -/
theorem lrBenchDivergentBasis_apply (i : Fin 2) :
    lrBenchDivergentBasis i = ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), -2]] i :=
  Module.Basis.mk_apply _ _ i

/-- First eigenvector $b_0 = (1, 0)^{\mathsf{T}}$ of `lrBenchDivergentBasis`. -/
@[simp, grind =]
theorem lrBenchDivergentBasis_zero : lrBenchDivergentBasis 0 = !₂[(1 : ℂ), 0] := by
  rw [lrBenchDivergentBasis_apply]; rfl

/-- Second eigenvector $b_1 = (1, -2)^{\mathsf{T}}$ of `lrBenchDivergentBasis`. -/
@[simp, grind =]
theorem lrBenchDivergentBasis_one : lrBenchDivergentBasis 1 = !₂[(1 : ℂ), -2] := by
  rw [lrBenchDivergentBasis_apply]; rfl

/-- The eigenvectors $b_0$ and $b_1$ of $-R(1) L(2)^{-1}$ are non-orthogonal:
$\langle b_0, b_1 \rangle_{\mathbb{C}} = 1 \neq 0$. -/
theorem inner_lrBenchDivergentBasis_zero_one :
    ⟪lrBenchDivergentBasis 0, lrBenchDivergentBasis 1⟫_ℂ = 1 := by
  rw [lrBenchDivergentBasis_zero, lrBenchDivergentBasis_one]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Eigenvalue equations $B b_i = \mu_i b_i$ for `lrBenchDivergentBasis` with simple eigenvalues
$\mu = (-2, 0)$ on the triangular benchmark $(L(2), R(1))$. -/
theorem lrIterOp_lrBenchDivergentBasis_eq_smul (i : Fin 2) :
    lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrBenchL 2) (diag_ne_zero_lrBenchL 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (lrBenchR 1)) (lrBenchDivergentBasis i) =
      (![(-2 : ℂ), 0] i) • lrBenchDivergentBasis i := by
  rw [lrIterOp_triangularPrecondEquiv, neg_mul_inv_lrBench]
  ext j
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Counterexample on the genuine discretized non-self-adjoint triangular scattering pair
$(L(2), R(1))$ satisfying all standing structural and multiplicity-one spectral assumptions: for
the nonzero incident field $v = 2 b_0$, the repaired projection formula equals $(L + R)^{-1} v$
whereas `literalEqExactRHS` does not. -/
theorem literalEqExactRHS_counterexample_lrBench :
    let L := lrBenchL (2 : ℂ)
    let R := lrBenchR (1 : ℂ)
    let hL := isLowerTriangularMat_lrBenchL (2 : ℂ)
    let hdiag := diag_ne_zero_lrBenchL (2 : ℂ)
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    let b := lrBenchDivergentBasis
    let μ : Fin 2 → ℂ := ![-2, 0]
    let v : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • b 0
    IsLowerTriangularMat L ∧
      (∀ i : Fin 2, L i i ≠ 0) ∧
      IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧
      (lrIterOp L_equiv R_clm).adjoint ≠ lrIterOp L_equiv R_clm ∧
      Function.Injective μ ∧
      (∀ i : Fin 2, lrIterOp L_equiv R_clm (b i) = μ i • b i) ∧
      (∀ i : Fin 2, μ i ≠ 1) ∧
      IsDilatingEigenpair (lrIterOp L_equiv R_clm) (b 0) (μ 0) ∧
      ⟪b 0, b 1⟫_ℂ ≠ 0 ∧
      v ≠ 0 ∧
      (L + R)⁻¹.toEuclideanLin v =
        ∑ i : Fin 2, (1 - μ i)⁻¹ • L_equiv.symm (basisCoordProj b i v) ∧
      (L + R)⁻¹.toEuclideanLin v ≠ literalEqExactRHS L_equiv b μ := by
  intro L R hL hdiag L_equiv R_clm b μ v
  have hunit : IsUnit (L + R) := (isUnit_add_lrBench_iff (2 : ℂ) 1).mpr (by norm_num)
  have hAdet : (L + R).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hunit)
  let A_equiv := (L + R).toEuclideanCLE hAdet
  have hA_coe : A_equiv.toContinuousLinearMap = lrTotalOp L_equiv R_clm := by
    rw [Matrix.coe_toEuclideanCLE, lrTotalOp_triangularPrecondEquiv]
  have hinj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have heig : ∀ i : Fin 2, lrIterOp L_equiv R_clm (b i) = μ i • b i :=
    lrIterOp_lrBenchDivergentBasis_eq_smul
  have hμ1 : ∀ i : Fin 2, μ i ≠ 1 := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hdil : IsDilatingEigenpair (lrIterOp L_equiv R_clm) (b 0) (μ 0) :=
    ⟨b.ne_zero 0, heig 0, by simp [μ]⟩
  have hnonorth : ⟪b 0, b 1⟫_ℂ ≠ 0 := by
    rw [inner_lrBenchDivergentBasis_zero_one]; exact one_ne_zero
  have hv_ne : v ≠ 0 := smul_ne_zero two_ne_zero (b.ne_zero 0)
  have hrep : (L + R)⁻¹.toEuclideanLin v =
      ∑ i : Fin 2, (1 - μ i)⁻¹ • L_equiv.symm (basisCoordProj b i v) := by
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet v]
    exact symm_apply_eq_sum_basisCoordProj hA_coe heig hμ1 v
  have hne : (L + R)⁻¹.toEuclideanLin v ≠ literalEqExactRHS L_equiv b μ := by
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet v]
    intro heq
    have hL_lhs : L_equiv (A_equiv.symm v) = (2 * (1 - μ 0)⁻¹) • b 0 := by
      change L_equiv (A_equiv.symm ((2 : ℂ) • b 0)) = _
      rw [map_smul, symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA_coe (heig 0) (hμ1 0),
        map_smul, map_smul, L_equiv.apply_symm_apply, smul_smul]
    have hL_rhs : L_equiv (literalEqExactRHS L_equiv b μ) =
        (1 - μ 0)⁻¹ • b 0 + (1 - μ 1)⁻¹ • b 1 := by
      rw [literalEqExactRHS_eq_sum, Fin.sum_univ_two, map_add, map_smul, map_smul,
        L_equiv.apply_symm_apply, L_equiv.apply_symm_apply]
    have hL_eq : b.coord 1 (L_equiv (A_equiv.symm v)) =
        b.coord 1 (L_equiv (literalEqExactRHS L_equiv b μ)) := by rw [heq]
    rw [hL_lhs, hL_rhs] at hL_eq
    simp only [map_add, map_smul, Module.Basis.coord_apply, b.repr_self, smul_eq_mul, μ] at hL_eq
    norm_num [Finsupp.single_eq_same, Finsupp.single_eq_of_ne] at hL_eq
  exact ⟨hL, hdiag, isStrictUpperTriangularMat_lrBenchR 1, hunit,
    lrIterOp_lrBench_adjoint_ne_self 2 one_ne_zero, hinj, heig, hμ1, hdil, hnonorth, hv_ne,
    hrep, hne⟩

end DivergentBenchmarkEigenbasis

end ObliqueSpectralProjections

/-! ### Hilbert-space projection equivalences and self-adjoint rank-1 orthogonal deflation -/

section HilbertProjections

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Three-way characterization of self-adjointness on a complete inner product space:
`IsSelfAdjoint T`, `T.adjoint = T`, and `(T : E →ₗ[𝕜] E).IsSymmetric` are equivalent. -/
theorem isSelfAdjoint_tfae (T : E →L[𝕜] E) :
    List.TFAE [IsSelfAdjoint T, T.adjoint = T, (T : E →ₗ[𝕜] E).IsSymmetric] := by
  tfae_have 1 ↔ 2 := ContinuousLinearMap.isSelfAdjoint_iff'
  tfae_have 1 ↔ 3 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric
  tfae_finish

omit [CompleteSpace E] in
/-- Every nonzero continuous idempotent operator $Q : E \to_L E$ satisfies $1 \le \|Q\|$. -/
theorem one_le_opNorm_of_isIdempotentElem {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q)
    (hQ0 : Q ≠ 0) : 1 ≤ ‖Q‖ := by
  have hpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hmul : 1 * ‖Q‖ ≤ ‖Q‖ * ‖Q‖ := by
    rw [one_mul]
    calc
      ‖Q‖ = ‖Q ∘L Q‖ := by rw [← ContinuousLinearMap.mul_def, hQ.eq]
      _ ≤ ‖Q‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le Q Q
  exact le_of_mul_le_mul_right hmul hpos

/-- **Four-way Hilbert-space projection equivalence** for any nonzero continuous idempotent
operator $Q : E \to_L E$:
1. $Q$ equals the orthogonal projection `(LinearMap.range Q.toLinearMap).starProjection`;
2. $Q$ is self-adjoint (`IsSelfAdjoint Q`);
3. $\|Q\| = 1$;
4. $\mathrm{ran}(Q)$ and $\ker(Q)$ are orthogonal subspaces
   (`LinearMap.range Q.toLinearMap ⟂ LinearMap.ker Q.toLinearMap`). -/
theorem hilbert_projection_tfae_of_ne_zero {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q)
    (hQ0 : Q ≠ 0) :
    List.TFAE
      [Q = @Submodule.starProjection 𝕜 E _ _ _ (LinearMap.range Q.toLinearMap)
          (ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hQ),
        IsSelfAdjoint Q,
        ‖Q‖ = 1,
        LinearMap.range Q.toLinearMap ⟂ LinearMap.ker Q.toLinearMap] := by
  let _ : (LinearMap.range Q.toLinearMap).HasOrthogonalProjection :=
    ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hQ
  tfae_have 1 → 2 := fun hstar ↦ by
    rw [hstar]
    exact isSelfAdjoint_starProjection (LinearMap.range Q.toLinearMap)
  tfae_have 2 → 3 := fun hSA ↦ by
    have hcstar : ‖Q.adjoint ∘L Q‖ = ‖Q‖ * ‖Q‖ := ContinuousLinearMap.norm_adjoint_comp_self Q
    rw [hSA.adjoint_eq, ← ContinuousLinearMap.mul_def, hQ.eq] at hcstar
    have hpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    nlinarith
  tfae_have 3 → 4 := fun hnorm x hx y hy ↦ by
    obtain ⟨u, rfl⟩ := hx
    have hQx : Q (Q u) = Q u := DFunLike.congr_fun hQ.eq u
    set x := Q u
    have hQy : Q y = 0 := hy
    by_cases hy0 : y = 0
    · rw [hy0, inner_zero_left]
    · have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_sq_ne : ((‖y‖ : 𝕜) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hy_norm.ne')
      let α : 𝕜 := ⟪y, x⟫_𝕜 / ((‖y‖ : 𝕜) ^ 2)
      let z : E := x - α • y
      have hQz : Q z = x := by
        dsimp [z]
        rw [map_sub, hQx, map_smul, hQy, smul_zero, sub_zero]
      have hxz_le : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : ‖x‖ ≤ ‖z‖ := by
          calc
            ‖x‖ = ‖Q z‖ := by rw [hQz]
            _ ≤ ‖Q‖ * ‖z‖ := Q.le_opNorm z
            _ = ‖z‖ := by rw [hnorm, one_mul]
        exact pow_le_pow_left₀ (norm_nonneg x) h1 2
      have hyz : ⟪y, z⟫_𝕜 = 0 := by
        dsimp [z, α]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          div_mul_cancel₀ _ hy_sq_ne, sub_self]
      have hz_orth : ⟪z, α • y⟫_𝕜 = 0 := by
        rw [inner_smul_right, inner_eq_zero_symm.mp hyz, mul_zero]
      have hpyth : ‖x‖ ^ 2 = ‖z‖ ^ 2 + ‖α • y‖ ^ 2 := by
        have hx_add : x = z + α • y := (sub_add_cancel x (α • y)).symm
        conv_lhs => rw [hx_add]
        simp only [sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (α • y) hz_orth
      have hαy_zero : α • y = 0 := by
        have h0 : ‖α • y‖ ^ 2 ≤ 0 := by linarith
        have hsq0 : ‖α • y‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
      have hα0 : α = 0 := (smul_eq_zero.mp hαy_zero).resolve_right hy0
      have hyx0 : ⟪y, x⟫_𝕜 = 0 := by
        dsimp [α] at hα0
        exact (div_eq_zero_iff.mp hα0).resolve_right hy_sq_ne
      exact hyx0
  tfae_have 4 → 1 := fun horth ↦ by
    ext v
    refine (Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self Q.toLinearMap v)
      ?_).symm
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hv_ker : v - Q v ∈ LinearMap.ker Q.toLinearMap := by
      have hQQv : Q (Q v) = Q v := DFunLike.congr_fun hQ.eq v
      change Q (v - Q v) = 0
      rw [map_sub, hQQv, sub_self]
    exact horth.symm hv_ker u hu
  tfae_finish

/-- **Five-way Hilbert-space projection equivalence** for any nonzero proper continuous idempotent
operator $Q : E \to_L E$ ($Q \neq 0$ and $Q \neq I$):
`Q = (LinearMap.range Q.toLinearMap).starProjection`, `IsSelfAdjoint Q`, `‖Q‖ = 1`,
`‖I - Q‖ = 1`, and `LinearMap.range Q.toLinearMap ⟂ LinearMap.ker Q.toLinearMap` are pairwise
equivalent. -/
theorem hilbert_projection_tfae {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q) (hQ0 : Q ≠ 0)
    (hQ1 : Q ≠ ContinuousLinearMap.id 𝕜 E) :
    List.TFAE
      [Q = @Submodule.starProjection 𝕜 E _ _ _ (LinearMap.range Q.toLinearMap)
          (ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hQ),
        IsSelfAdjoint Q,
        ‖Q‖ = 1,
        ‖ContinuousLinearMap.id 𝕜 E - Q‖ = 1,
        LinearMap.range Q.toLinearMap ⟂ LinearMap.ker Q.toLinearMap] := by
  have h4 := hilbert_projection_tfae_of_ne_zero hQ hQ0
  let Q' : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - Q
  have hQ' : IsIdempotentElem Q' := hQ.one_sub
  have hQ'0 : Q' ≠ 0 := sub_ne_zero.mpr hQ1.symm
  have h4' := hilbert_projection_tfae_of_ne_zero hQ' hQ'0
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 2 ↔ 5 := h4.out 2 4
  tfae_have 2 ↔ 4 := by
    have hSA_iff : IsSelfAdjoint Q ↔ IsSelfAdjoint Q' := by
      refine ⟨fun h ↦ (IsSelfAdjoint.one (E →L[𝕜] E)).sub h, fun h ↦ ?_⟩
      have hsub : ContinuousLinearMap.id 𝕜 E - Q' = Q := sub_sub_cancel _ Q
      rw [← hsub]
      exact (IsSelfAdjoint.one (E →L[𝕜] E)).sub h
    exact hSA_iff.trans (h4'.out 2 3)
  tfae_finish

/-- Every oblique continuous projection ($\neg(\mathrm{ran}(Q) \perp \ker(Q))$) on a complete inner
product space satisfies $1 < \|Q\|$ and is non-self-adjoint. -/
theorem one_lt_norm_and_not_isSelfAdjoint_of_not_isOrtho_range_ker {Q : E →L[𝕜] E}
    (hQ : IsIdempotentElem Q)
    (hnot : ¬ (LinearMap.range Q.toLinearMap ⟂ LinearMap.ker Q.toLinearMap)) :
    1 < ‖Q‖ ∧ ¬ IsSelfAdjoint Q := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    apply hnot
    intro x hx _ _
    rcases hx with ⟨u, rfl⟩
    simp
  have h4 := hilbert_projection_tfae_of_ne_zero hQ hQ0
  have hne1 : ‖Q‖ ≠ 1 := fun h1 ↦ hnot ((h4.out 3 4).mp h1)
  have hnotSA : ¬ IsSelfAdjoint Q := fun hSA ↦ hnot ((h4.out 2 4).mp hSA)
  exact ⟨lt_of_le_of_ne (one_le_opNorm_of_isIdempotentElem hQ hQ0) hne1.symm, hnotSA⟩

/-- Instantiation on the discretized non-self-adjoint triangular scattering benchmark
$(L(2), R(1))$: the rank-1 oblique eigenprojection `basisCoordProj lrBenchDivergentBasis 0` onto
the dilating mode has non-orthogonal range and null space, strictly super-unit operator norm
$1 < \|P_0\|$, and is not self-adjoint. -/
theorem oblique_basisCoordProj_lrBench_one_lt_norm :
    let P₀ := basisCoordProj lrBenchDivergentBasis 0
    ¬ (LinearMap.range P₀.toLinearMap ⟂ LinearMap.ker P₀.toLinearMap) ∧
      1 < ‖P₀‖ ∧
      ¬ IsSelfAdjoint P₀ := by
  intro P₀
  have hnot : ¬ (LinearMap.range P₀.toLinearMap ⟂ LinearMap.ker P₀.toLinearMap) :=
    not_isOrtho_range_ker_basisCoordProj lrBenchDivergentBasis
      ⟨1, by decide, by rw [inner_lrBenchDivergentBasis_zero_one]; exact one_ne_zero⟩
  have hob := one_lt_norm_and_not_isSelfAdjoint_of_not_isOrtho_range_ker
    (isIdempotentElem_basisCoordProj lrBenchDivergentBasis 0) hnot
  exact ⟨hnot, hob.1, hob.2⟩

/-- **Self-adjoint rank-1 orthogonal deflation**: for any unit vector $v \in E$ ($\|v\| = 1$), the
orthogonal projection $P = (\mathbb{K} \cdot v).\mathrm{starProjection}$ satisfies
$P u = \langle v, u \rangle v$, its complementary projection $Q = I - P$ equals
$(\mathbb{K} \cdot v)^{\perp}.\mathrm{starProjection}$ (hence is idempotent and self-adjoint with
$\langle v, Q u \rangle = 0$), and whenever $B : E \to_L E$ is self-adjoint with $B v = \mu v$,
$B$ commutes with $Q$ and every iterate $B^n(Q u)$ remains in $(\mathbb{K} \cdot v)^{\perp}$ for
all $n \in \mathbb{N}$ using $v$ alone without requiring any other eigenvectors of $B$. -/
theorem selfAdjoint_rankOne_orthogonal_deflation {v : E} (hv : ‖v‖ = 1) :
    let P : E →L[𝕜] E := (𝕜 ∙ v).starProjection
    let Q : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - P
    (∀ u : E, P u = ⟪v, u⟫_𝕜 • v) ∧
      Q = (𝕜 ∙ v)ᗮ.starProjection ∧
      IsIdempotentElem Q ∧
      IsSelfAdjoint Q ∧
      LinearMap.range Q.toLinearMap = (𝕜 ∙ v)ᗮ ∧
      (∀ u : E, ⟪v, Q u⟫_𝕜 = 0) ∧
      ∀ (B : E →L[𝕜] E) (μ : 𝕜),
        IsSelfAdjoint B → B v = μ • v →
          (∀ u : E, B (Q u) = Q (B u)) ∧
          ∀ (n : ℕ) (u : E), (B ^ n) (Q u) ∈ (𝕜 ∙ v)ᗮ := by
  intro P Q
  have hPu : ∀ u : E, P u = ⟪v, u⟫_𝕜 • v := fun u ↦ Submodule.starProjection_unit_singleton 𝕜 hv u
  have hQ_eq : Q = (𝕜 ∙ v)ᗮ.starProjection := by
    dsimp [Q, P]
    exact sub_eq_of_eq_add'
      (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := 𝕜 ∙ v))
  have hQ_idem : IsIdempotentElem Q := by
    rw [hQ_eq]
    exact (𝕜 ∙ v)ᗮ.isIdempotentElem_starProjection
  have hQ_sa : IsSelfAdjoint Q := by
    rw [hQ_eq]
    exact isSelfAdjoint_starProjection (𝕜 ∙ v)ᗮ
  have hQ_range : LinearMap.range Q.toLinearMap = (𝕜 ∙ v)ᗮ := by
    rw [hQ_eq]
    exact Submodule.range_starProjection (𝕜 ∙ v)ᗮ
  have hQ_mem : ∀ u : E, Q u ∈ (𝕜 ∙ v)ᗮ := fun u ↦ by
    rw [hQ_eq]
    exact Submodule.starProjection_apply_mem (𝕜 ∙ v)ᗮ u
  have hQ_orth : ∀ u : E, ⟪v, Q u⟫_𝕜 = 0 := fun u ↦
    (Submodule.mem_orthogonal (𝕜 ∙ v) (Q u)).mp (hQ_mem u) v (Submodule.mem_span_singleton_self v)
  refine ⟨hPu, hQ_eq, hQ_idem, hQ_sa, hQ_range, hQ_orth, fun B μ hB heig ↦ ?_⟩
  have hvv : ⟪v, v⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow]
  have hμ_real : starRingEnd 𝕜 μ = μ := by
    have h1 : ⟪B v, v⟫_𝕜 = starRingEnd 𝕜 μ := by
      rw [heig, inner_smul_left, hvv, mul_one]
    have h2 : ⟪B v, v⟫_𝕜 = μ := by
      rw [← B.adjoint_inner_right, hB.adjoint_eq, heig, inner_smul_right, hvv, mul_one]
    exact h1.symm.trans h2
  have hBP : ∀ u : E, B (P u) = P (B u) := fun u ↦ by
    have hBu : ⟪v, B u⟫_𝕜 = μ * ⟪v, u⟫_𝕜 := by
      rw [← B.adjoint_inner_left, hB.adjoint_eq, heig, inner_smul_left, hμ_real]
    rw [hPu u, hPu (B u), map_smul, heig, smul_smul, hBu, mul_comm]
  have hBQ : ∀ u : E, B (Q u) = Q (B u) := fun u ↦ by
    dsimp [Q]
    rw [sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, map_sub,
      hBP u]
  have hpow : ∀ (n : ℕ) (u : E), (B ^ n) (Q u) = Q ((B ^ n) u) := fun n ↦ by
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      calc
        (B ^ (n + 1)) (Q u) = (B ^ n) (B (Q u)) := by
          rw [pow_succ, mul_apply_eq_comp]
        _ = (B ^ n) (Q (B u)) := by rw [hBQ u]
        _ = Q ((B ^ n) (B u)) := ih (B u)
        _ = Q ((B ^ (n + 1)) u) := by rw [pow_succ, mul_apply_eq_comp]
  exact ⟨hBQ, fun n u ↦ by rw [hpow n u]; exact hQ_mem ((B ^ n) u)⟩

end HilbertProjections

end Papers.arxiv_2508_12342

end
