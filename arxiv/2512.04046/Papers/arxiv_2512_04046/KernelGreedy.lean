module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bruni Bruno, P. Massa, E. Perracchione,
   M. Trombini, "Greedy techniques for inverse problems", arXiv:2512.04046,
   https://arxiv.org/abs/2512.04046v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Papers.arxiv_2512_04046.GreedyScheme
public import Papers.arxiv_2512_04046.InterpolationError
public import Papers.arxiv_2512_04046.SolarImaging

/-!
# RKHS Power-Function Greedy Schemes, Two-Step Regularized Inversion, and STIX Synthesis

This module formalizes the reproducing kernel Hilbert space (RKHS) error-based greedy framework,
the two-step kernel-interpolation-and-regularization reconstruction pipeline, and their concrete
instantiations on Gaussian and Matérn kernels and on the two-dimensional STIX solar hard X-ray
Fourier imaging problem under standard Lean axioms.

When a scalar reproducing kernel on $\mathbb{R}^m$ is jointly continuous and has bounded diagonal
$K(x, x) \le B^2$, its native Hilbert space $\mathcal{N}$ embeds continuously and injectively into
the Banach space $C_b(\mathbb{R}^m) = L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m)$ of bounded
continuous functions via `rkhsToCbCLM`. Under this inclusion:

1. The reproducing kernel sections $b_i = K(\cdot, \xi_i)$ form bounded continuous basis functions
   `rkhsBasisCb` whose collocation matrix `interpMatrix` coincides identically with the RKHS Gram
   matrix `RKHS.collocationMatrix`, bridging native-space collocation (`RKHS.kernelInterpolant` and
   orthogonal projection onto `RKHS.nodalSubspace`) with the Banach-space Lagrange interpolation
   projector `lagrangeProjectorCLM`.
2. The RKHS power function $\mathcal{P}$ admits the closed-form quadratic representation
   $\mathcal{P}^2(z) = K(z, z) - b(z)^\top \Phi^{-1} b(z)$ on positive-definite node sets, belongs
   to $C_b(\mathbb{R}^m)$ (`powerFunctionCb`), and yields both the pointwise interpolation bound
   $|y(z) - (\Pi y)(z)| \le \mathcal{P}(z) \|y\|_{\mathcal{N}}$ and the multiplicative regularized
   inversion bound $\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
   (\|R_\alpha\|_{\mathrm{op}} \|y\|_{\mathcal{N}}) \|\mathcal{P}\|_\infty$.
3. Concrete instantiations establish continuity, unit diagonal bounds ($B = 1$), explicit
   $\ell^\infty$ Lebesgue constant bounds, and regularized power-function error bounds on all
   injective scattered node configurations in $\mathbb{R}^m$ for the Gaussian, Matérn-$C^0$, and
   Matérn-$C^2$ kernels.
4. Specializing the target-independent error-based greedy scheme to `rkhsFinsetPowerIndicator`
   gives the $P$-greedy algorithm (`pGreedyRun`, `pGreedySteps`, `pGreedyRanking`), guaranteeing
   $\mathcal{P}(z) \le \tau$ across the entire candidate set $\Xi$ (both selected and unselected
   nodes) upon tolerance termination, and selecting an exact $80$-frequency subset from the
   $400$-node STIX Fibonacci disk independently of target flare data.
5. Combining native-space interpolation (and optional resampling on a denser evaluation grid) with
   linear regularization yields `twoStepKernelReconstruct` and `twoStepGridKernelReconstruct`,
   verified jointly end-to-end on the two-dimensional STIX Gaussian solar flare benchmark in
   `stix_gaussian_flare_joint_verification`.

## Main declarations

- `Papers.arxiv_2512_04046.continuous_rkhs_eval`, `Papers.arxiv_2512_04046.abs_rkhs_eval_le`,
  `Papers.arxiv_2512_04046.rkhsToCbCLM`, `Papers.arxiv_2512_04046.rkhsBasisCb`: continuous
  bounded inclusion $\mathcal{N} \hookrightarrow C_b(\mathbb{R}^m)$ and kernel basis sections.
- `Papers.arxiv_2512_04046.interpMatrix_rkhsBasisCb_eq_collocationMatrix`,
  `Papers.arxiv_2512_04046.isUnisolventNodes_rkhsBasisCb_of_posDef`,
  `Papers.arxiv_2512_04046.rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM`: exact bridge
  between `RKHS.kernelInterpolant` and `lagrangeProjectorCLM`.
- `Papers.arxiv_2512_04046.powerFunction_sq_eq_kernel_sub_quadForm`,
  `Papers.arxiv_2512_04046.powerFunctionCb`,
  `Papers.arxiv_2512_04046.abs_sub_kernelInterpolant_le_powerFunction_mul_norm`,
  `Papers.arxiv_2512_04046.norm_rkhsToCb_sub_lagrangeProjector_le_powerFunction`: quadratic form,
  bounded continuity, and uniform error bounds for the power function.
- `Papers.arxiv_2512_04046.norm_lagrangeKernelInterpolant_sq_eq_nodalQuadForm`,
  `Papers.arxiv_2512_04046.exists_gaussianRKHS_2d_nodalQuadForm_counterexample`,
  `Papers.arxiv_2512_04046.not_forall_abs_sub_le_powerFunction_mul_nodalQuadForm`: native-space
  interpolant squared-norm identity and two-dimensional Gaussian RKHS counterexample.
- `Papers.arxiv_2512_04046.norm_regularized_sub_kernelProjector_le_powerFunction`,
  `Papers.arxiv_2512_04046.gaussianRKHS_unisolvent_and_lebesgueConstant_le`,
  `Papers.arxiv_2512_04046.gaussianRKHS_regularized_error_le`,
  `Papers.arxiv_2512_04046.maternC0RKHS_unisolvent_and_lebesgueConstant_le`,
  `Papers.arxiv_2512_04046.maternC0RKHS_regularized_error_le`,
  `Papers.arxiv_2512_04046.maternC2RKHS_unisolvent_and_lebesgueConstant_le`,
  `Papers.arxiv_2512_04046.maternC2RKHS_regularized_error_le`: regularized power-function bound
  and concrete Gaussian, Matérn-$C^0$, and Matérn-$C^2$ specializations.
- `Papers.arxiv_2512_04046.rkhsFinsetPowerIndicator`, `Papers.arxiv_2512_04046.pGreedyRun`,
  `Papers.arxiv_2512_04046.pGreedySteps`, `Papers.arxiv_2512_04046.pGreedyRanking`,
  `Papers.arxiv_2512_04046.rkhsFinsetPowerIndicator_pGreedyRun_le`,
  `Papers.arxiv_2512_04046.stix_pGreedySteps_fibonacci_80`: $P$-greedy node selection and STIX
  $80$-of-$400$ Fibonacci budget theorem.
- `Papers.arxiv_2512_04046.twoStepKernelReconstruct`,
  `Papers.arxiv_2512_04046.kernelGridResample`,
  `Papers.arxiv_2512_04046.twoStepGridKernelReconstruct`,
  `Papers.arxiv_2512_04046.norm_sub_twoStepKernelReconstruct_le`,
  `Papers.arxiv_2512_04046.stix_gaussian_flare_joint_verification`: two-step reconstruction
  pipeline and joint STIX intended-domain synthesis.

## Source correspondence

- `mainArxive.tex` (`arXiv:2512.04046v1`):
  - Section 3.3, lines 338–360: two-fold Banach/RKHS structure of kernel spaces, Gaussian and
    Matérn examples, and equivalence of native-space and Lagrange collocation interpolants
    (`rkhsToCbCLM`, `rkhsBasisCb`, `interpMatrix_rkhsBasisCb_eq_collocationMatrix`,
    `rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM`, Gaussian and Matérn Lebesgue constant
    bounds).
  - Section 3.3, lines 361–379: pointwise and regularized RKHS power-function error bounds,
    closed-form quadratic formula for $\mathcal{P}^2$, and $P$-greedy specialization of
    Algorithm 2 (`powerFunction_sq_eq_kernel_sub_quadForm`, `powerFunctionCb`,
    `abs_sub_kernelInterpolant_le_powerFunction_mul_norm`,
    `norm_regularized_sub_kernelProjector_le_powerFunction`, `rkhsFinsetPowerIndicator`,
    `pGreedyRun`, `pGreedySteps`).
  - Section 1 (lines 94–98) and Section 3.4 (`\label{fig:scheme}`, lines 380–431): two-step
    greedy-interpolation, grid-evaluation, and regularization inversion scheme
    (`twoStepKernelReconstruct`, `kernelGridResample`, `twoStepGridKernelReconstruct`,
    `norm_sub_twoStepKernelReconstruct_le`, `norm_sub_twoStepGridKernelReconstruct_le`).
  - Section 4 and Section 4.1, lines 484–559: $80$-frequency error-based greedy selection from
    $N = 400$ Fibonacci frequencies and quantitative STIX reconstruction synthesis
    (`stix_pGreedySteps_fibonacci_80`, `stix_gaussian_flare_joint_verification`).

## Formalization Notes

In Section 3.3 of `arXiv:2512.04046v1` (line 370), the displayed formula writes
$\|y\|_{\mathcal{N}} = (y_1, \dots, y_n) \Phi^{-1} (y_1, \dots, y_n)^\top$ alongside the RKHS norm
definition $\|\cdot\|_{\mathcal{N}} = \sqrt{\langle \cdot, \cdot \rangle}$ on line 350. The nodal
quadratic form $(y_1, \dots, y_n) \Phi^{-1} (y_1, \dots, y_n)^\top$ is the squared native-space
norm $\|\Pi y\|_{\mathcal{N}}^2$ of the kernel interpolant
(`norm_lagrangeKernelInterpolant_sq_eq_nodalQuadForm`), which satisfies
$\|\Pi y\|_{\mathcal{N}}^2 \le \|y\|_{\mathcal{N}}^2$ and vanishes whenever $y$ vanishes on the
finite node set $\tilde{\Xi}$. Both the pointwise error bound
$|y(\xi) - (\Pi y)(\xi)| \le \mathcal{P}(\xi) \|y\|_{\mathcal{N}}$ (line 363) and the regularized
error bound $\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
\|R_\alpha\|_{\mathrm{op}} \|y\|_{\mathcal{N}} \|\mathcal{P}\|_\infty$ (lines 374–375) hold for the
true Hilbert norm $\|y\|_{\mathcal{N}} = \sqrt{\langle y, y \rangle}$, whereas replacing
$\|y\|_{\mathcal{N}}$ by the nodal quadratic form (or its square root) fails for nonzero elements
of $\mathcal{N}$ vanishing at the sample nodes, as verified on the two-dimensional Gaussian RKHS in
`exists_gaussianRKHS_2d_nodalQuadForm_counterexample` and
`not_forall_abs_sub_le_powerFunction_mul_nodalQuadForm`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction InnerProductSpace Topology Matrix
open scoped Matrix.Norms.Operator ENNReal

namespace Papers.arxiv_2512_04046

/-! ### 1. Continuous Bounded RKHS Inclusion into $C_b(\mathbb{R}^m)$ and Projector Bridge -/

section RKHSHelpers

variable {Ω : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma rkhs_inner_kerFun_one (x z : Ω) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H z 1⟫_ℝ = RKHS.kernel H x z 1 := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]; simp

private lemma rkhs_kernel_one_symm (x z : Ω) :
    RKHS.kernel H x z 1 = RKHS.kernel H z x 1 := by
  rw [← rkhs_inner_kerFun_one H x z, real_inner_comm, rkhs_inner_kerFun_one H z x]

private lemma rkhs_norm_kerFun_one_sq (x : Ω) :
    ‖RKHS.kerFun H x 1‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, rkhs_inner_kerFun_one]

private lemma rkhs_norm_kerFun_one_eq_sqrt (x : Ω) :
    ‖RKHS.kerFun H x 1‖ = Real.sqrt (RKHS.kernel H x x 1) := by
  rw [← rkhs_norm_kerFun_one_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma rkhs_norm_kerFun_one_sub_sq (x z : Ω) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H z 1‖ ^ 2 =
      RKHS.kernel H x x 1 - 2 * RKHS.kernel H x z 1 + RKHS.kernel H z z 1 := by
  rw [norm_sub_sq_real, rkhs_norm_kerFun_one_sq, rkhs_norm_kerFun_one_sq, rkhs_inner_kerFun_one]

private lemma continuous_rkhs_kerFun_one [TopologicalSpace Ω]
    (hcont : Continuous fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2 1) :
    Continuous fun x : Ω ↦ RKHS.kerFun H x 1 := by
  rw [continuous_iff_continuousAt]; intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hd : Tendsto (fun x : Ω ↦ RKHS.kernel H x x 1) (𝓝 z) (𝓝 (RKHS.kernel H z z 1)) :=
    (hcont.comp (continuous_id.prodMk continuous_id)).tendsto z
  have ho : Tendsto (fun x : Ω ↦ RKHS.kernel H x z 1) (𝓝 z) (𝓝 (RKHS.kernel H z z 1)) :=
    (hcont.comp (continuous_id.prodMk continuous_const)).tendsto z
  have hsq : Tendsto (fun x : Ω ↦ ‖RKHS.kerFun H x 1 - RKHS.kerFun H z 1‖ ^ 2) (𝓝 z) (𝓝 0) := by
    simp_rw [rkhs_norm_kerFun_one_sub_sq]
    convert (hd.sub (ho.const_mul 2)).add_const (RKHS.kernel H z z 1) using 2; ring
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end RKHSHelpers

section RKHSInclusion

variable {m : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin m)) ℝ]

/-- Every element `f` of a real reproducing kernel Hilbert space over $\mathbb{R}^m$ with a jointly
continuous scalar reproducing kernel is continuous on $\mathbb{R}^m$. -/
theorem continuous_rkhs_eval
    (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel H p.1 p.2 1)
    (f : H) : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ f x) := by
  have hrep : (fun x : EuclideanSpace ℝ (Fin m) ↦ f x) =
      fun x ↦ (innerSL ℝ f) (RKHS.kerFun H x 1) := by ext x; simp [RKHS.inner_kerFun]
  rw [hrep]
  exact (innerSL ℝ f).continuous.comp (continuous_rkhs_kerFun_one H hcont)

/-- Uniform pointwise bound $|f(x)| \le B \|f\|_{\mathcal{H}}$ for every element `f` of a real
reproducing kernel Hilbert space whose scalar reproducing kernel satisfies $K(x, x) \le B^2$. -/
theorem abs_rkhs_eval_le {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2)
    (f : H) (x : EuclideanSpace ℝ (Fin m)) : |f x| ≤ B * ‖f‖ := by
  have hker_le : ‖RKHS.kerFun H x 1‖ ≤ B :=
    (sq_le_sq₀ (norm_nonneg _) hB0).mp (by rw [rkhs_norm_kerFun_one_sq]; exact hdiag x)
  have hrep : f x = ⟪f, RKHS.kerFun H x 1⟫_ℝ := by simp [RKHS.inner_kerFun]
  calc
    |f x| = |⟪f, RKHS.kerFun H x 1⟫_ℝ| := by rw [hrep]
    _ ≤ ‖f‖ * ‖RKHS.kerFun H x 1‖ := abs_real_inner_le_norm f (RKHS.kerFun H x 1)
    _ ≤ ‖f‖ * B := mul_le_mul_of_nonneg_left hker_le (norm_nonneg f)
    _ = B * ‖f‖ := mul_comm _ _

variable (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
    RKHS.kernel H p.1 p.2 1)
  {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2)

/-- Continuous linear inclusion $\mathcal{N} \hookrightarrow C_b(\mathbb{R}^m)$ of a real
reproducing kernel Hilbert space with a jointly continuous, diagonally bounded reproducing kernel
into the Banach space of bounded continuous real-valued functions on $\mathbb{R}^m$. -/
def rkhsToCbCLM : H →L[ℝ] (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f x)
          (continuous_rkhs_eval H hcont f) (B * ‖f‖) fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_rkhs_eval_le H hB0 hdiag f x
      map_add' := fun f g ↦ by ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      map_smul' := fun c f ↦ by ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup] }
    B fun f ↦
      (BoundedContinuousFunction.norm_le (mul_nonneg hB0 (norm_nonneg f))).mpr fun x ↦ by
        simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
          abs_rkhs_eval_le H hB0 hdiag f x

/-- Unfolding characterization of `rkhsToCbCLM`. -/
theorem rkhsToCbCLM_def :
    rkhsToCbCLM H hcont hB0 hdiag =
      LinearMap.mkContinuous
        { toFun := fun f ↦
            BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f x)
              (continuous_rkhs_eval H hcont f) (B * ‖f‖) fun x ↦ by
                rw [Real.norm_eq_abs]; exact abs_rkhs_eval_le H hB0 hdiag f x
          map_add' := fun f g ↦ by ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          map_smul' := fun c f ↦ by
            ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup] }
        B fun f ↦
          (BoundedContinuousFunction.norm_le (mul_nonneg hB0 (norm_nonneg f))).mpr fun x ↦ by
            simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
              abs_rkhs_eval_le H hB0 hdiag f x := by rfl

/-- Pointwise evaluation of `rkhsToCbCLM` agrees with RKHS function evaluation. -/
@[simp, grind =]
theorem rkhsToCbCLM_apply (f : H) (x : EuclideanSpace ℝ (Fin m)) :
    rkhsToCbCLM H hcont hB0 hdiag f x = f x := by
  simp [rkhsToCbCLM_def, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- The continuous linear inclusion `rkhsToCbCLM` is injective. -/
theorem injective_rkhsToCbCLM : Function.Injective (rkhsToCbCLM H hcont hB0 hdiag) := by
  intro f g hfg; ext x; simpa using DFunLike.congr_fun hfg x

/-- The operator norm of `rkhsToCbCLM` is bounded above by the diagonal bound constant `B`. -/
theorem norm_rkhsToCbCLM_le : ‖rkhsToCbCLM H hcont hB0 hdiag‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB0 _

/-- Bounded continuous reproducing kernel basis functions
$b_i = K(\cdot, \xi_i) \in C_b(\mathbb{R}^m)$ associated with nodes
`ξ : ι → EuclideanSpace ℝ (Fin m)`. -/
def rkhsBasisCb {ι : Type*} (ξ : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
  rkhsToCbCLM H hcont hB0 hdiag (RKHS.kerFun H (ξ i) 1)

/-- Unfolding characterization of `rkhsBasisCb`. -/
theorem rkhsBasisCb_def {ι : Type*} (ξ : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    rkhsBasisCb H hcont hB0 hdiag ξ i =
      rkhsToCbCLM H hcont hB0 hdiag (RKHS.kerFun H (ξ i) 1) := by rfl

/-- Pointwise evaluation of `rkhsBasisCb`: $b_i(x) = K(x, \xi_i)$. -/
@[simp, grind =]
theorem rkhsBasisCb_apply {ι : Type*} (ξ : ι → EuclideanSpace ℝ (Fin m)) (i : ι)
    (x : EuclideanSpace ℝ (Fin m)) :
    rkhsBasisCb H hcont hB0 hdiag ξ i x = RKHS.kernel H x (ξ i) 1 := by
  rw [rkhsBasisCb_def, rkhsToCbCLM_apply, RKHS.kerFun_apply]

/-- Uniform norm bound $\|b_i\|_\infty \le B^2$ on each kernel basis function `rkhsBasisCb`. -/
theorem norm_rkhsBasisCb_le {ι : Type*} (ξ : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    ‖rkhsBasisCb H hcont hB0 hdiag ξ i‖ ≤ B ^ 2 := by
  have hker_le : ‖RKHS.kerFun H (ξ i) 1‖ ≤ B :=
    (sq_le_sq₀ (norm_nonneg _) hB0).mp (by rw [rkhs_norm_kerFun_one_sq]; exact hdiag (ξ i))
  calc
    ‖rkhsBasisCb H hcont hB0 hdiag ξ i‖
      = ‖rkhsToCbCLM H hcont hB0 hdiag (RKHS.kerFun H (ξ i) 1)‖ := by rw [rkhsBasisCb_def]
    _ ≤ ‖rkhsToCbCLM H hcont hB0 hdiag‖ * ‖RKHS.kerFun H (ξ i) 1‖ :=
        (rkhsToCbCLM H hcont hB0 hdiag).le_opNorm _
    _ ≤ B * B := mul_le_mul (norm_rkhsToCbCLM_le H hcont hB0 hdiag) hker_le (norm_nonneg _) hB0
    _ = B ^ 2 := (sq B).symm

/-- The Lagrange collocation matrix `interpMatrix` of `rkhsBasisCb` coincides identically with the
native-space Gram matrix `RKHS.collocationMatrix H ξ`. -/
theorem interpMatrix_rkhsBasisCb_eq_collocationMatrix {ι : Type*}
    (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    interpMatrix (fun j x ↦ rkhsBasisCb H hcont hB0 hdiag ξ j x) ξ =
      RKHS.collocationMatrix H ξ := by
  ext i j; rw [interpMatrix_apply, rkhsBasisCb_apply, RKHS.collocationMatrix_apply]

/-- Positive definiteness of the native-space Gram matrix `(RKHS.collocationMatrix H ξ).PosDef`
implies Lagrange unisolvence `IsUnisolventNodes (rkhsBasisCb H hcont hB0 hdiag ξ) ξ`. -/
theorem isUnisolventNodes_rkhsBasisCb_of_posDef {ι : Type*} [Finite ι]
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hK : (RKHS.collocationMatrix H ξ).PosDef) :
    IsUnisolventNodes (rkhsBasisCb H hcont hB0 hdiag ξ) ξ := by
  classical
  cases nonempty_fintype ι
  rw [isUnisolventNodes_iff_isUnit_det, interpMatrix_rkhsBasisCb_eq_collocationMatrix]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit

/-- For any strictly positive-definite reproducing kernel, every injective finite node family `ξ`
is unisolvent for Lagrange interpolation in the span of `rkhsBasisCb`. -/
theorem isUnisolventNodes_rkhsBasisCb_of_isStrictlyPosDefKernel {ι : Type*} [Finite ι]
    (hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b ↦ RKHS.kernel H a b 1))
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ) :
    IsUnisolventNodes (rkhsBasisCb H hcont hB0 hdiag ξ) ξ :=
  isUnisolventNodes_rkhsBasisCb_of_posDef H hcont hB0 hdiag
    (RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hξ)

/-- Exact operator bridge: `rkhsToCbCLM` intertwines the native-space kernel interpolant
`RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i))` with the Banach-space Lagrange interpolation
projector `lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ`. -/
theorem rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ξ : ι → EuclideanSpace ℝ (Fin m)) (y : H) :
    rkhsToCbCLM H hcont hB0 hdiag (RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i))) =
      lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
        (rkhsToCbCLM H hcont hB0 hdiag y) := by
  rw [RKHS.kernelInterpolant_def, map_sum, lagrangeProjectorCLM_eq_sum_interpCoeffsVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← rkhsBasisCb_def H hcont hB0 hdiag ξ k]
  congr 1
  rw [RKHS.interpCoeffs_def, interpCoeffsVec_def, interpMatrix_rkhsBasisCb_eq_collocationMatrix]
  simp only [rkhsToCbCLM_apply]

/-- Under positive definiteness of the collocation matrix, `lagrangeProjectorCLM` on the embedded
function `rkhsToCbCLM ... y` coincides with the image of the Hilbert-space orthogonal projection
`(RKHS.nodalSubspace H ξ).starProjection y`. -/
theorem rkhsToCbCLM_starProjection_eq_lagrangeProjectorCLM {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ξ : ι → EuclideanSpace ℝ (Fin m)}
    (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) :
    rkhsToCbCLM H hcont hB0 hdiag ((RKHS.nodalSubspace H ξ).starProjection y) =
      lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
        (rkhsToCbCLM H hcont hB0 hdiag y) := by
  rw [← RKHS.kernelInterpolant_eq_starProjection hK y]
  exact rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM H hcont hB0 hdiag ξ y

end RKHSInclusion

/-! ### 2. Power Function Quadratic Form, Bounded Continuity, and Nodal Norm Counterexample -/

section PowerFunctionGeneral

variable {Ω ι : Type*} [Fintype ι]

/-- Closed-form quadratic formula for the squared RKHS power function under positive definiteness
of the collocation Gram matrix:
$\mathcal{P}^2(z) = K(z, z) - b(z)^\top \Phi^{-1} b(z)$, where $b_i(z) = K(z, \xi_i)$. -/
theorem powerFunction_sq_eq_kernel_sub_quadForm [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {ξ : ι → Ω} (hK : (RKHS.collocationMatrix H ξ).PosDef) (z : Ω) :
    (RKHS.powerFunction H ξ z) ^ 2 =
      RKHS.kernel H z z 1 -
        dotProduct (fun i ↦ RKHS.kernel H z (ξ i) 1)
          ((RKHS.collocationMatrix H ξ)⁻¹ *ᵥ fun i ↦ RKHS.kernel H z (ξ i) 1) := by
  have heval : (fun i ↦ RKHS.kernel H (ξ i) z 1) = fun i ↦ (RKHS.kerFun H z 1) (ξ i) := by
    ext i; rw [RKHS.kerFun_apply]
  have hsymm : (fun i ↦ (RKHS.kerFun H z 1) (ξ i)) = fun i ↦ RKHS.kernel H z (ξ i) 1 := by
    ext i; rw [RKHS.kerFun_apply, rkhs_kernel_one_symm H (ξ i) z]
  rw [RKHS.powerFunction_eq_norm_sub_kernelInterpolant hK z, heval,
    RKHS.norm_sub_kernelInterpolant_sq hK (RKHS.kerFun H z 1),
    rkhs_norm_kerFun_one_sq, hsymm]

/-- Pointwise diagonal bound $\mathcal{P}(z) \le \sqrt{K(z, z)}$ holding unconditionally for every
finite node tuple `ξ` and evaluation point `z`. -/
theorem powerFunction_le_sqrt_kernel_diag
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (ξ : ι → Ω) (z : Ω) :
    RKHS.powerFunction H ξ z ≤ Real.sqrt (RKHS.kernel H z z 1) := by
  rw [← rkhs_norm_kerFun_one_eq_sqrt, RKHS.powerFunction_def]
  refine csInf_le ⟨0, ?_⟩ ⟨0, by simp⟩
  rintro _ ⟨u, rfl⟩; exact norm_nonneg _

/-- Feature-space Lipschitz equicontinuity of the power function: for any finite node tuple `ξ`,
$|\mathcal{P}(x) - \mathcal{P}(z)| \le \|k_x - k_z\|_{\mathcal{H}}$. -/
theorem abs_powerFunction_sub_le_norm_kerFun_sub
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (ξ : ι → Ω) (x z : Ω) :
    |RKHS.powerFunction H ξ x - RKHS.powerFunction H ξ z| ≤
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H z 1‖ := by
  have hstep : ∀ a b : Ω,
      RKHS.powerFunction H ξ a - ‖RKHS.kerFun H a 1 - RKHS.kerFun H b 1‖ ≤
        RKHS.powerFunction H ξ b := by
    intro a b
    rw [RKHS.powerFunction_def (H := H) ξ b]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨u, rfl⟩
    have hle : RKHS.powerFunction H ξ a ≤
        ‖RKHS.kerFun H a 1 - ∑ j, u j • RKHS.kerFun H (ξ j) 1‖ := by
      rw [RKHS.powerFunction_def (H := H) ξ a]
      refine csInf_le ⟨0, ?_⟩ ⟨u, rfl⟩
      rintro _ ⟨v, rfl⟩; exact norm_nonneg _
    have htri : ‖RKHS.kerFun H a 1 - ∑ j, u j • RKHS.kerFun H (ξ j) 1‖ ≤
        ‖RKHS.kerFun H a 1 - RKHS.kerFun H b 1‖ +
          ‖RKHS.kerFun H b 1 - ∑ j, u j • RKHS.kerFun H (ξ j) 1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep x z], ?_⟩
  have hzx := hstep z x
  rw [norm_sub_rev] at hzx
  linarith

/-- Whenever the scalar reproducing kernel is jointly continuous, the power function
`RKHS.powerFunction H ξ` is continuous for every finite node family `ξ`. -/
theorem continuous_powerFunction [TopologicalSpace Ω]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (hcont : Continuous fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2 1) (ξ : ι → Ω) :
    Continuous (RKHS.powerFunction H ξ) := by
  have hproj : RKHS.powerFunction H ξ = fun z ↦
      ‖(ContinuousLinearMap.id ℝ H - (RKHS.nodalSubspace H ξ).starProjection)
        (RKHS.kerFun H z 1)‖ := by
    ext z; rw [RKHS.powerFunction_eq_norm_sub_starProjection]; rfl
  rw [hproj]
  exact continuous_norm.comp
    ((ContinuousLinearMap.id ℝ H - (RKHS.nodalSubspace H ξ).starProjection).continuous.comp
      (continuous_rkhs_kerFun_one H hcont))

/-- Under a uniform kernel diagonal bound $K(x, x) \le B^2$ with $0 \le B$, the power function is
everywhere bounded above by `B`. -/
theorem powerFunction_le_of_diag_le
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2) (ξ : ι → Ω) (z : Ω) :
    RKHS.powerFunction H ξ z ≤ B := by
  calc
    RKHS.powerFunction H ξ z ≤ Real.sqrt (RKHS.kernel H z z 1) :=
      powerFunction_le_sqrt_kernel_diag H ξ z
    _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (hdiag z)
    _ = B := Real.sqrt_sq hB0

/-- Pointwise native-space kernel interpolation error bound: under positive definiteness of the
collocation matrix, $|y(z) - (\Pi y)(z)| \le \mathcal{P}(z) \|y\|_{\mathcal{N}}$ for all $y \in H$
and $z \in \Omega$. -/
theorem abs_sub_kernelInterpolant_le_powerFunction_mul_norm [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {ξ : ι → Ω} (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) (z : Ω) :
    |y z - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i)) z| ≤
      RKHS.powerFunction H ξ z * ‖y‖ :=
  RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace H ξ (fun i ↦ y (ξ i)))
    (RKHS.kernelInterpolant_apply_node hK (fun i ↦ y (ξ i))) z

/-- The nodal quadratic form $y|_{\tilde{\Xi}}^\top \Phi^{-1} y|_{\tilde{\Xi}}$ equals the squared
native-space norm $\|\Pi y\|_{\mathcal{N}}^2$ of the kernel interpolant, and is bounded above by
$\|y\|_{\mathcal{N}}^2$. -/
theorem norm_lagrangeKernelInterpolant_sq_eq_nodalQuadForm [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {ξ : ι → Ω} (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) :
    ‖RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i))‖ ^ 2 =
        dotProduct (fun i ↦ y (ξ i))
          ((RKHS.collocationMatrix H ξ)⁻¹ *ᵥ fun i ↦ y (ξ i)) ∧
      dotProduct (fun i ↦ y (ξ i))
          ((RKHS.collocationMatrix H ξ)⁻¹ *ᵥ fun i ↦ y (ξ i)) ≤ ‖y‖ ^ 2 := by
  have hsq := RKHS.norm_kernelInterpolant_sq hK (fun i ↦ y (ξ i))
  have hres := RKHS.norm_sub_kernelInterpolant_sq hK y
  refine ⟨hsq, ?_⟩
  linarith [sq_nonneg ‖y - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i))‖]

end PowerFunctionGeneral

section PowerFunctionCb

variable {m : ℕ} {ι : Type*} [Fintype ι] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin m)) ℝ]
  (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
    RKHS.kernel H p.1 p.2 1)
  {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2)

/-- The RKHS power function bundled as a bounded continuous function
$\mathcal{P} \in C_b(\mathbb{R}^m)$ when the reproducing kernel is continuous and diagonally
bounded. -/
def powerFunctionCb (ξ : ι → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (RKHS.powerFunction H ξ)
    (continuous_powerFunction H hcont ξ) B fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (RKHS.powerFunction_nonneg ξ z)]
      exact powerFunction_le_of_diag_le H hB0 hdiag ξ z

/-- Unfolding characterization of `powerFunctionCb`. -/
theorem powerFunctionCb_def (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    powerFunctionCb H hcont hB0 hdiag ξ =
      BoundedContinuousFunction.ofNormedAddCommGroup (RKHS.powerFunction H ξ)
        (continuous_powerFunction H hcont ξ) B fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (RKHS.powerFunction_nonneg ξ z)]
          exact powerFunction_le_of_diag_le H hB0 hdiag ξ z := by rfl

/-- Pointwise evaluation of `powerFunctionCb` agrees with `RKHS.powerFunction H ξ`. -/
@[simp, grind =]
theorem powerFunctionCb_apply (ξ : ι → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    powerFunctionCb H hcont hB0 hdiag ξ z = RKHS.powerFunction H ξ z := by
  simp [powerFunctionCb_def, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Uniform supremum norm bound $\|\mathcal{P}\|_\infty \le B$ on `powerFunctionCb`. -/
theorem norm_powerFunctionCb_le (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    ‖powerFunctionCb H hcont hB0 hdiag ξ‖ ≤ B := by
  refine (BoundedContinuousFunction.norm_le hB0).mpr fun z ↦ ?_
  rw [powerFunctionCb_apply, Real.norm_eq_abs, abs_of_nonneg (RKHS.powerFunction_nonneg ξ z)]
  exact powerFunction_le_of_diag_le H hB0 hdiag ξ z

/-- `powerFunctionCb` vanishes at every interpolation node `ξ i`. -/
theorem powerFunctionCb_node_eq_zero (ξ : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    powerFunctionCb H hcont hB0 hdiag ξ (ξ i) = 0 := by
  rw [powerFunctionCb_apply, RKHS.powerFunction_apply_node]

/-- Every pointwise value `RKHS.powerFunction H ξ z` is bounded above by the uniform norm
`‖powerFunctionCb H hcont hB0 hdiag ξ‖`. -/
theorem powerFunction_le_norm_powerFunctionCb (ξ : ι → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    RKHS.powerFunction H ξ z ≤ ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by
  have h := (powerFunctionCb H hcont hB0 hdiag ξ).norm_coe_le_norm z
  rwa [powerFunctionCb_apply, Real.norm_eq_abs,
    abs_of_nonneg (RKHS.powerFunction_nonneg ξ z)] at h

/-- Uniform $C_b(\mathbb{R}^m)$ interpolation error bound: for any $y \in \mathcal{N}$ and
positive-definite collocation matrix,
$\|y - \Pi y\|_\infty \le \|\mathcal{P}\|_\infty \|y\|_{\mathcal{N}}$. -/
theorem norm_rkhsToCb_sub_lagrangeProjector_le_powerFunction [DecidableEq ι]
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) :
    ‖rkhsToCbCLM H hcont hB0 hdiag y -
        lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
          (rkhsToCbCLM H hcont hB0 hdiag y)‖ ≤
      ‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖ := by
  rw [← rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM H hcont hB0 hdiag ξ y]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z ↦ ?_
  rw [sub_apply, rkhsToCbCLM_apply, rkhsToCbCLM_apply, Real.norm_eq_abs]
  calc
    |y z - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i)) z|
      ≤ RKHS.powerFunction H ξ z * ‖y‖ :=
        abs_sub_kernelInterpolant_le_powerFunction_mul_norm hK y z
    _ ≤ ‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right (powerFunction_le_norm_powerFunctionCb H hcont hB0 hdiag ξ z)
          (norm_nonneg y)

end PowerFunctionCb

/-- Concrete witness on the two-dimensional unit-scale Gaussian RKHS over $\mathbb{R}^2$ with node
$\xi_0 = 0$:
1. The element $y = K(\cdot, e_0) - K(e_0, 0) K(\cdot, 0) \in \mathcal{N}$ vanishes at $\xi_0$, so
   its nodal quadratic form $y|_{\tilde{\Xi}}^\top \Phi^{-1} y|_{\tilde{\Xi}}$ vanishes, while at
   $e_0 = (1, 0)$ the interpolation residual is $|y(e_0) - (\Pi y)(e_0)| = 1 - e^{-2} > 0$.
2. The nodal element $y' = 2 K(\cdot, 0) \in \mathrm{span}\{K(\cdot, \xi_0)\}$ has native-space
   norm $\|y'\|_{\mathcal{N}} = 2$, whereas its nodal quadratic form equals
   $4 = \|y'\|_{\mathcal{N}}^2 \neq \|y'\|_{\mathcal{N}}$. -/
theorem exists_gaussianRKHS_2d_nodalQuadForm_counterexample :
    let hk := (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
      (V := EuclideanSpace ℝ (Fin 2)) one_pos).posSemidef
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (RKHS.collocationMatrix hk.KolmogorovSpace ξ).PosDef ∧
      (∃ y : hk.KolmogorovSpace,
        y (ξ 0) = 0 ∧
        dotProduct (fun i ↦ y (ξ i))
          ((RKHS.collocationMatrix hk.KolmogorovSpace ξ)⁻¹ *ᵥ fun i ↦ y (ξ i)) = 0 ∧
        |y e₀ - RKHS.kernelInterpolant hk.KolmogorovSpace ξ (fun i ↦ y (ξ i)) e₀| =
          1 - Real.exp (-2) ∧
        0 < 1 - Real.exp (-2)) ∧
      (∃ y' ∈ RKHS.nodalSubspace hk.KolmogorovSpace ξ,
        ‖y'‖ = 2 ∧
        dotProduct (fun i ↦ y' (ξ i))
          ((RKHS.collocationMatrix hk.KolmogorovSpace ξ)⁻¹ *ᵥ fun i ↦ y' (ξ i)) = 4) := by
  let hk := (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
    (V := EuclideanSpace ℝ (Fin 2)) one_pos).posSemidef
  let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
  let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hξ_inj : Function.Injective ξ := fun i j _ ↦ Subsingleton.elim i j
  have hspd : Matrix.IsStrictlyPosDefKernel
      (fun a b ↦ RKHS.kernel hk.KolmogorovSpace a b 1) := by
    have hkeq : (fun a b ↦ RKHS.kernel hk.KolmogorovSpace a b 1) =
        RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 2)) := by
      ext a b; exact hk.rkhs_kernel_one a b
    rw [hkeq]; exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel one_pos
  have hPosDef : (RKHS.collocationMatrix hk.KolmogorovSpace ξ).PosDef :=
    RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel hk.KolmogorovSpace hspd hξ_inj
  have hΦ_eq_one : RKHS.collocationMatrix hk.KolmogorovSpace ξ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ξ, hk.rkhs_kernel_one]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hKe₀0 : RadialBasis.gaussianKernel 1 e₀ 0 = Real.exp (-1) := by
    rw [RadialBasis.gaussianKernel_def, sub_zero, he₀_norm]; norm_num
  have hK0e₀ : RadialBasis.gaussianKernel 1 0 e₀ = Real.exp (-1) := by
    rw [RadialBasis.gaussianKernel_symm, hKe₀0]
  refine ⟨hPosDef, ?_, ?_⟩
  · let y : hk.KolmogorovSpace :=
      RKHS.kerFun hk.KolmogorovSpace e₀ 1 -
        RadialBasis.gaussianKernel 1 e₀ 0 • RKHS.kerFun hk.KolmogorovSpace 0 1
    have hy0 : y (ξ 0) = 0 := by
      change (RKHS.kerFun hk.KolmogorovSpace e₀ 1 -
        RadialBasis.gaussianKernel 1 e₀ 0 • RKHS.kerFun hk.KolmogorovSpace 0 1) 0 = 0
      rw [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        RKHS.kerFun_apply, RKHS.kerFun_apply, hk.rkhs_kernel_one, hk.rkhs_kernel_one,
        hKe₀0, hK0e₀, RadialBasis.gaussianKernel_self, mul_one, sub_self]
    have hy_vec : (fun i : Fin 1 ↦ y (ξ i)) = 0 := by ext i; fin_cases i; exact hy0
    have hquad0 : dotProduct (fun i ↦ y (ξ i))
        ((RKHS.collocationMatrix hk.KolmogorovSpace ξ)⁻¹ *ᵥ fun i ↦ y (ξ i)) = 0 := by
      rw [hy_vec, Matrix.mulVec_zero, zero_dotProduct]
    have hinterp0 : RKHS.kernelInterpolant hk.KolmogorovSpace ξ (fun i ↦ y (ξ i)) e₀ = 0 := by
      rw [hy_vec, RKHS.kernelInterpolant_apply_eq_dotProduct, Matrix.mulVec_zero, dotProduct_zero]
    have hye₀ : y e₀ = 1 - Real.exp (-2) := by
      change (RKHS.kerFun hk.KolmogorovSpace e₀ 1 -
        RadialBasis.gaussianKernel 1 e₀ 0 • RKHS.kerFun hk.KolmogorovSpace 0 1) e₀ =
          1 - Real.exp (-2)
      rw [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        RKHS.kerFun_apply, RKHS.kerFun_apply, hk.rkhs_kernel_one, hk.rkhs_kernel_one,
        RadialBasis.gaussianKernel_self, hKe₀0, ← Real.exp_add]
      norm_num
    have hpos : 0 < 1 - Real.exp (-2) := by
      have hexp : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at hexp; linarith
    refine ⟨y, hy0, hquad0, ?_, hpos⟩
    rw [hinterp0, sub_zero, hye₀, abs_of_pos hpos]
  · let y' : hk.KolmogorovSpace := (2 : ℝ) • RKHS.kerFun hk.KolmogorovSpace (ξ 0) 1
    have hy'_mem : y' ∈ RKHS.nodalSubspace hk.KolmogorovSpace ξ :=
      (RKHS.nodalSubspace hk.KolmogorovSpace ξ).smul_mem 2 (RKHS.kerFun_mem_nodalSubspace ξ 0)
    have hy'_norm : ‖y'‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        rkhs_norm_kerFun_one_eq_sqrt, hk.rkhs_kernel_one]
      simp [ξ]
    have hy'_interp : RKHS.kernelInterpolant hk.KolmogorovSpace ξ (fun i ↦ y' (ξ i)) = y' := by
      rw [RKHS.kernelInterpolant_eq_starProjection hPosDef y']
      exact Submodule.starProjection_eq_self_iff.mpr hy'_mem
    have hquad4 : dotProduct (fun i ↦ y' (ξ i))
        ((RKHS.collocationMatrix hk.KolmogorovSpace ξ)⁻¹ *ᵥ fun i ↦ y' (ξ i)) = 4 := by
      rw [← RKHS.norm_kernelInterpolant_sq hPosDef (fun i ↦ y' (ξ i)), hy'_interp, hy'_norm]
      norm_num
    exact ⟨y', hy'_mem, hy'_norm, hquad4⟩

/-- Replacing the RKHS norm $\|y\|_{\mathcal{N}}$ on the right-hand side of the pointwise power
function bound $|y(z) - (\Pi y)(z)| \le \mathcal{P}(z) \|y\|_{\mathcal{N}}$ by either the nodal
quadratic form $y|_{\tilde{\Xi}}^\top \Phi^{-1} y|_{\tilde{\Xi}}$ or its square root is false on
positive-definite Gaussian RKHS configurations in $\mathbb{R}^2$. -/
theorem not_forall_abs_sub_le_powerFunction_mul_nodalQuadForm :
    (¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ] (ξ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
        (RKHS.collocationMatrix H ξ).PosDef → ∀ (y : H) (z : EuclideanSpace ℝ (Fin 2)),
          |y z - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i)) z| ≤
            RKHS.powerFunction H ξ z *
              dotProduct (fun i ↦ y (ξ i))
                ((RKHS.collocationMatrix H ξ)⁻¹ *ᵥ fun i ↦ y (ξ i))) ∧
    (¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ] (ξ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
        (RKHS.collocationMatrix H ξ).PosDef → ∀ (y : H) (z : EuclideanSpace ℝ (Fin 2)),
          |y z - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i)) z| ≤
            RKHS.powerFunction H ξ z *
              Real.sqrt (dotProduct (fun i ↦ y (ξ i))
                ((RKHS.collocationMatrix H ξ)⁻¹ *ᵥ fun i ↦ y (ξ i)))) := by
  obtain ⟨hPosDef, ⟨y, _, hquad0, herr, hpos⟩, _⟩ :=
    exists_gaussianRKHS_2d_nodalQuadForm_counterexample
  let hk := (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
    (V := EuclideanSpace ℝ (Fin 2)) one_pos).posSemidef
  let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
  let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have h := hall hk.KolmogorovSpace ξ hPosDef y e₀
    rw [herr, hquad0, mul_zero] at h; linarith
  · have h := hall hk.KolmogorovSpace ξ hPosDef y e₀
    rw [herr, hquad0, Real.sqrt_zero, mul_zero] at h; linarith

/-! ### 3. Regularized Kernel Error Bound and Gaussian / Matérn Instantiations -/

section RegularizedKernelBounds

/-- Multiplicative error bound for linear regularization after RKHS kernel interpolation on
positive-definite node sets:
$\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
(\|R_\alpha\|_{\mathrm{op}} \|y\|_{\mathcal{N}}) \|\mathcal{P}\|_\infty$. -/
theorem norm_regularized_sub_kernelProjector_le_powerFunction {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin m)) ℝ]
    (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel H p.1 p.2 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2)
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) :
    ‖Rα (rkhsToCbCLM H hcont hB0 hdiag y) -
        Rα (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
          (rkhsToCbCLM H hcont hB0 hdiag y))‖ ≤
      (‖Rα‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by
  calc
    ‖Rα (rkhsToCbCLM H hcont hB0 hdiag y) -
        Rα (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
          (rkhsToCbCLM H hcont hB0 hdiag y))‖
      = ‖Rα (rkhsToCbCLM H hcont hB0 hdiag y -
          lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
            (rkhsToCbCLM H hcont hB0 hdiag y))‖ := by rw [← map_sub]
    _ ≤ ‖Rα‖ * ‖rkhsToCbCLM H hcont hB0 hdiag y -
          lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ
            (rkhsToCbCLM H hcont hB0 hdiag y)‖ := Rα.le_opNorm _
    _ ≤ ‖Rα‖ * (‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖) := by
        gcongr
        exact norm_rkhsToCb_sub_lagrangeProjector_le_powerFunction H hcont hB0 hdiag hK y
    _ = (‖Rα‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by ring

private lemma kolmogorov_kernel_continuous_of_continuous {m : ℕ}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} (hk : Matrix.PosSemidef K)
    (hKc : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ K p.1 p.2) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin m)) ℝ := hk.rkhs
    Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel hk.KolmogorovSpace p.1 p.2 1 := by
  intro
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel hk.KolmogorovSpace p.1 p.2 1) = fun p ↦ K p.1 p.2 := by
    ext p; exact hk.rkhs_kernel_one p.1 p.2
  rwa [heq]

private lemma rkhs_lebesgueConstant_le_of_unit_diag {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin m)) ℝ]
    (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel H p.1 p.2 1)
    (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ 1 ^ 2) (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    lebesgueConstant (rkhsBasisCb H hcont zero_le_one hdiag ξ) ξ ≤
      ‖(RKHS.collocationMatrix H ξ)⁻¹‖ * (Fintype.card ι : ℝ) := by
  have hleb := lebesgueConstant_le_linfty_inv_mul (rkhsBasisCb H hcont zero_le_one hdiag ξ) ξ
  rw [interpMatrix_rkhsBasisCb_eq_collocationMatrix] at hleb
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun ℓ ↦ ‖rkhsBasisCb H hcont zero_le_one hdiag ξ ℓ‖) ≤ 1 := by
    rw [Finset.sup'_le_iff]; intro ℓ _
    simpa using norm_rkhsBasisCb_le H hcont zero_le_one hdiag ξ ℓ
  calc
    lebesgueConstant (rkhsBasisCb H hcont zero_le_one hdiag ξ) ξ
      ≤ ‖(RKHS.collocationMatrix H ξ)⁻¹‖ * (Fintype.card ι : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun ℓ ↦ ‖rkhsBasisCb H hcont zero_le_one hdiag ξ ℓ‖) := hleb
    _ ≤ ‖(RKHS.collocationMatrix H ξ)⁻¹‖ * (Fintype.card ι : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
    _ = ‖(RKHS.collocationMatrix H ξ)⁻¹‖ * (Fintype.card ι : ℝ) := mul_one _

private lemma kolmogorov_posDef_of_injective {m : ℕ} {ι : Type*}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_spd : Matrix.IsStrictlyPosDefKernel K)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ) :
    let hk := hK_spd.posSemidef
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin m)) ℝ := hk.rkhs
    (RKHS.collocationMatrix hk.KolmogorovSpace ξ).PosDef := by
  intro hk _
  have hspd_rkhs : Matrix.IsStrictlyPosDefKernel
      (fun a b ↦ RKHS.kernel hk.KolmogorovSpace a b 1) := by
    have heq : (fun a b ↦ RKHS.kernel hk.KolmogorovSpace a b 1) = K := by
      ext a b; exact hk.rkhs_kernel_one a b
    rwa [heq]
  exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel hk.KolmogorovSpace hspd_rkhs hξ

private lemma kolmogorov_diag_le_one {m : ℕ}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} (hk : Matrix.PosSemidef K)
    (hK1 : ∀ x, K x x = 1) (x : EuclideanSpace ℝ (Fin m)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin m)) ℝ := hk.rkhs
    RKHS.kernel hk.KolmogorovSpace x x 1 ≤ 1 ^ 2 := by
  intro
  rw [hk.rkhs_kernel_one, hK1 x]; norm_num

/-- Positive-semidefinite witness for the Gaussian kernel on $\mathbb{R}^m$ (`0 < t`). -/
theorem gaussianPosSemidef (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (RadialBasis.gaussianKernel t (E := EuclideanSpace ℝ (Fin m))) :=
  (RadialBasis.isStrictlyPosDefKernel_gaussianKernel ht).posSemidef

/-- Joint continuity of `RadialBasis.gaussianKernel t` on $E \times E$. -/
theorem continuous_gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (t : ℝ) :
    Continuous fun p : E × E ↦ RadialBasis.gaussianKernel t p.1 p.2 := by
  have heq : (fun p : E × E ↦ RadialBasis.gaussianKernel t p.1 p.2) =
      fun p : E × E ↦ Real.exp (-t * ‖p.1 - p.2‖ ^ 2) := by
    ext p; exact RadialBasis.gaussianKernel_def t p.1 p.2
  rw [heq]; fun_prop

/-- Joint continuity of the Gaussian Kolmogorov reproducing kernel on $\mathbb{R}^m$ (`0 < t`). -/
theorem continuous_gaussianKolmogorov_kernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let : RKHS ℝ (gaussianPosSemidef m ht).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (gaussianPosSemidef m ht).rkhs
    Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel (gaussianPosSemidef m ht).KolmogorovSpace p.1 p.2 1 := by
  exact kolmogorov_kernel_continuous_of_continuous (gaussianPosSemidef m ht)
    (continuous_gaussianKernel t)

/-- Unit diagonal bound $K(x, x) \le 1^2$ for the Gaussian Kolmogorov reproducing kernel. -/
theorem diag_le_gaussianKolmogorov_kernel (m : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    let : RKHS ℝ (gaussianPosSemidef m ht).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (gaussianPosSemidef m ht).rkhs
    RKHS.kernel (gaussianPosSemidef m ht).KolmogorovSpace x x 1 ≤ 1 ^ 2 := by
  exact kolmogorov_diag_le_one (gaussianPosSemidef m ht) (RadialBasis.gaussianKernel_self t) x

/-- Positive definiteness, Lagrange unisolvence, and $\ell^\infty$ Lebesgue constant bound
$\Lambda \le \|\Phi^{-1}\|_\infty \cdot |\iota|$ for the Gaussian kernel (`0 < t`) on any injective
finite node family `ξ` in $\mathbb{R}^m$. -/
theorem gaussianRKHS_unisolvent_and_lebesgueConstant_le {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {t : ℝ} (ht : 0 < t)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ) :
    let : RKHS ℝ (gaussianPosSemidef m ht).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (gaussianPosSemidef m ht).rkhs
    let b := rkhsBasisCb (gaussianPosSemidef m ht).KolmogorovSpace
      (continuous_gaussianKolmogorov_kernel m ht) zero_le_one
      (diag_le_gaussianKolmogorov_kernel m ht) ξ
    (RKHS.collocationMatrix (gaussianPosSemidef m ht).KolmogorovSpace ξ).PosDef ∧
      IsUnisolventNodes b ξ ∧
      (Nonempty ι → lebesgueConstant b ξ ≤
        ‖(RKHS.collocationMatrix (gaussianPosSemidef m ht).KolmogorovSpace ξ)⁻¹‖ *
          (Fintype.card ι : ℝ)) := by
  intro _ b
  have hpd : (RKHS.collocationMatrix (gaussianPosSemidef m ht).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_gaussianKernel ht) hξ
  exact ⟨hpd, isUnisolventNodes_rkhsBasisCb_of_posDef _ _ zero_le_one _ hpd,
    fun _ ↦ rkhs_lebesgueConstant_le_of_unit_diag _ _ _ ξ⟩

/-- Regularized power-function error bound for Gaussian kernel interpolation (`0 < t`) on any
injective finite node family `ξ` in $\mathbb{R}^m$. -/
theorem gaussianRKHS_regularized_error_le {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ)
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳) :
    let : RKHS ℝ (gaussianPosSemidef m ht).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (gaussianPosSemidef m ht).rkhs
    let ιG := rkhsToCbCLM (gaussianPosSemidef m ht).KolmogorovSpace
      (continuous_gaussianKolmogorov_kernel m ht) zero_le_one
      (diag_le_gaussianKolmogorov_kernel m ht)
    let b := rkhsBasisCb (gaussianPosSemidef m ht).KolmogorovSpace
      (continuous_gaussianKolmogorov_kernel m ht) zero_le_one
      (diag_le_gaussianKolmogorov_kernel m ht) ξ
    let pCb := powerFunctionCb (gaussianPosSemidef m ht).KolmogorovSpace
      (continuous_gaussianKolmogorov_kernel m ht) zero_le_one
      (diag_le_gaussianKolmogorov_kernel m ht) ξ
    ∀ y : (gaussianPosSemidef m ht).KolmogorovSpace,
      ‖Rα (ιG y) - Rα (lagrangeProjectorCLM b ξ (ιG y))‖ ≤ (‖Rα‖ * ‖y‖) * ‖pCb‖ := by
  intro _ ιG b pCb y
  have hpd : (RKHS.collocationMatrix (gaussianPosSemidef m ht).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_gaussianKernel ht) hξ
  exact norm_regularized_sub_kernelProjector_le_powerFunction _ _ zero_le_one _ Rα hpd y

/-- Positive-semidefinite witness for the Matérn-$C^0$ kernel on $\mathbb{R}^m$ (`0 < c`). -/
theorem maternC0PosSemidef (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Matrix.PosSemidef (RadialBasis.maternC0Kernel c (E := EuclideanSpace ℝ (Fin m))) :=
  (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hc).posSemidef

/-- Joint continuity of the Matérn-$C^0$ Kolmogorov reproducing kernel on $\mathbb{R}^m$. -/
theorem continuous_maternC0Kolmogorov_kernel (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let : RKHS ℝ (maternC0PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC0PosSemidef m hc).rkhs
    Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel (maternC0PosSemidef m hc).KolmogorovSpace p.1 p.2 1 := by
  exact kolmogorov_kernel_continuous_of_continuous (maternC0PosSemidef m hc)
    (RadialBasis.continuous_maternC0Kernel c)

/-- Unit diagonal bound $K(x, x) \le 1^2$ for the Matérn-$C^0$ Kolmogorov reproducing kernel. -/
theorem diag_le_maternC0Kolmogorov_kernel (m : ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin m)) :
    let : RKHS ℝ (maternC0PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC0PosSemidef m hc).rkhs
    RKHS.kernel (maternC0PosSemidef m hc).KolmogorovSpace x x 1 ≤ 1 ^ 2 := by
  exact kolmogorov_diag_le_one (maternC0PosSemidef m hc) (RadialBasis.maternC0Kernel_self c) x

/-- Positive definiteness, Lagrange unisolvence, and $\ell^\infty$ Lebesgue constant bound
$\Lambda \le \|\Phi^{-1}\|_\infty \cdot |\iota|$ for the Matérn-$C^0$ kernel (`0 < c`) on any
injective finite node family `ξ` in $\mathbb{R}^m$. -/
theorem maternC0RKHS_unisolvent_and_lebesgueConstant_le {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ) :
    let : RKHS ℝ (maternC0PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC0PosSemidef m hc).rkhs
    let b := rkhsBasisCb (maternC0PosSemidef m hc).KolmogorovSpace
      (continuous_maternC0Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC0Kolmogorov_kernel m hc) ξ
    (RKHS.collocationMatrix (maternC0PosSemidef m hc).KolmogorovSpace ξ).PosDef ∧
      IsUnisolventNodes b ξ ∧
      (Nonempty ι → lebesgueConstant b ξ ≤
        ‖(RKHS.collocationMatrix (maternC0PosSemidef m hc).KolmogorovSpace ξ)⁻¹‖ *
          (Fintype.card ι : ℝ)) := by
  intro _ b
  have hpd : (RKHS.collocationMatrix (maternC0PosSemidef m hc).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hc) hξ
  exact ⟨hpd, isUnisolventNodes_rkhsBasisCb_of_posDef _ _ zero_le_one _ hpd,
    fun _ ↦ rkhs_lebesgueConstant_le_of_unit_diag _ _ _ ξ⟩

/-- Regularized power-function error bound for Matérn-$C^0$ kernel interpolation (`0 < c`) on any
injective finite node family `ξ` in $\mathbb{R}^m$. -/
theorem maternC0RKHS_regularized_error_le {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ)
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳) :
    let : RKHS ℝ (maternC0PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC0PosSemidef m hc).rkhs
    let ιM0 := rkhsToCbCLM (maternC0PosSemidef m hc).KolmogorovSpace
      (continuous_maternC0Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC0Kolmogorov_kernel m hc)
    let b := rkhsBasisCb (maternC0PosSemidef m hc).KolmogorovSpace
      (continuous_maternC0Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC0Kolmogorov_kernel m hc) ξ
    let pCb := powerFunctionCb (maternC0PosSemidef m hc).KolmogorovSpace
      (continuous_maternC0Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC0Kolmogorov_kernel m hc) ξ
    ∀ y : (maternC0PosSemidef m hc).KolmogorovSpace,
      ‖Rα (ιM0 y) - Rα (lagrangeProjectorCLM b ξ (ιM0 y))‖ ≤ (‖Rα‖ * ‖y‖) * ‖pCb‖ := by
  intro _ ιM0 b pCb y
  have hpd : (RKHS.collocationMatrix (maternC0PosSemidef m hc).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hc) hξ
  exact norm_regularized_sub_kernelProjector_le_powerFunction _ _ zero_le_one _ Rα hpd y

/-- Positive-semidefinite witness for the Matérn-$C^2$ kernel on $\mathbb{R}^m$ (`0 < c`). -/
theorem maternC2PosSemidef (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Matrix.PosSemidef (RadialBasis.maternC2Kernel c (E := EuclideanSpace ℝ (Fin m))) :=
  (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hc).posSemidef

/-- Joint continuity of the Matérn-$C^2$ Kolmogorov reproducing kernel on $\mathbb{R}^m$. -/
theorem continuous_maternC2Kolmogorov_kernel (m : ℕ) {c : ℝ} (hc : 0 < c) :
    let : RKHS ℝ (maternC2PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC2PosSemidef m hc).rkhs
    Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      RKHS.kernel (maternC2PosSemidef m hc).KolmogorovSpace p.1 p.2 1 := by
  exact kolmogorov_kernel_continuous_of_continuous (maternC2PosSemidef m hc)
    (RadialBasis.continuous_maternC2Kernel c)

/-- Unit diagonal bound $K(x, x) \le 1^2$ for the Matérn-$C^2$ Kolmogorov reproducing kernel. -/
theorem diag_le_maternC2Kolmogorov_kernel (m : ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin m)) :
    let : RKHS ℝ (maternC2PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC2PosSemidef m hc).rkhs
    RKHS.kernel (maternC2PosSemidef m hc).KolmogorovSpace x x 1 ≤ 1 ^ 2 := by
  exact kolmogorov_diag_le_one (maternC2PosSemidef m hc) (RadialBasis.maternC2Kernel_self c) x

/-- Positive definiteness, Lagrange unisolvence, and $\ell^\infty$ Lebesgue constant bound
$\Lambda \le \|\Phi^{-1}\|_\infty \cdot |\iota|$ for the Matérn-$C^2$ kernel (`0 < c`) on any
injective finite node family `ξ` in $\mathbb{R}^m$. -/
theorem maternC2RKHS_unisolvent_and_lebesgueConstant_le {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ) :
    let : RKHS ℝ (maternC2PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC2PosSemidef m hc).rkhs
    let b := rkhsBasisCb (maternC2PosSemidef m hc).KolmogorovSpace
      (continuous_maternC2Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC2Kolmogorov_kernel m hc) ξ
    (RKHS.collocationMatrix (maternC2PosSemidef m hc).KolmogorovSpace ξ).PosDef ∧
      IsUnisolventNodes b ξ ∧
      (Nonempty ι → lebesgueConstant b ξ ≤
        ‖(RKHS.collocationMatrix (maternC2PosSemidef m hc).KolmogorovSpace ξ)⁻¹‖ *
          (Fintype.card ι : ℝ)) := by
  intro _ b
  have hpd : (RKHS.collocationMatrix (maternC2PosSemidef m hc).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hc) hξ
  exact ⟨hpd, isUnisolventNodes_rkhsBasisCb_of_posDef _ _ zero_le_one _ hpd,
    fun _ ↦ rkhs_lebesgueConstant_le_of_unit_diag _ _ _ ξ⟩

/-- Regularized power-function error bound for Matérn-$C^2$ kernel interpolation (`0 < c`) on any
injective finite node family `ξ` in $\mathbb{R}^m$. -/
theorem maternC2RKHS_regularized_error_le {m : ℕ} {𝒳 ι : Type*}
    [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {ξ : ι → EuclideanSpace ℝ (Fin m)} (hξ : Function.Injective ξ)
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳) :
    let : RKHS ℝ (maternC2PosSemidef m hc).KolmogorovSpace
      (EuclideanSpace ℝ (Fin m)) ℝ := (maternC2PosSemidef m hc).rkhs
    let ιM2 := rkhsToCbCLM (maternC2PosSemidef m hc).KolmogorovSpace
      (continuous_maternC2Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC2Kolmogorov_kernel m hc)
    let b := rkhsBasisCb (maternC2PosSemidef m hc).KolmogorovSpace
      (continuous_maternC2Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC2Kolmogorov_kernel m hc) ξ
    let pCb := powerFunctionCb (maternC2PosSemidef m hc).KolmogorovSpace
      (continuous_maternC2Kolmogorov_kernel m hc) zero_le_one
      (diag_le_maternC2Kolmogorov_kernel m hc) ξ
    ∀ y : (maternC2PosSemidef m hc).KolmogorovSpace,
      ‖Rα (ιM2 y) - Rα (lagrangeProjectorCLM b ξ (ιM2 y))‖ ≤ (‖Rα‖ * ‖y‖) * ‖pCb‖ := by
  intro _ ιM2 b pCb y
  have hpd : (RKHS.collocationMatrix (maternC2PosSemidef m hc).KolmogorovSpace ξ).PosDef :=
    kolmogorov_posDef_of_injective (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hc) hξ
  exact norm_regularized_sub_kernelProjector_le_powerFunction _ _ zero_le_one _ Rα hpd y

end RegularizedKernelBounds

/-! ### 4. $P$-Greedy Node Selection, Two-Step Pipeline, and Joint STIX Synthesis -/

section PGreedyGeneral

variable {Ω : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Target-independent RKHS power-function error indicator $\mathcal{P}_S(z)$ associated with a
finite node subset `S : Finset Ω`. -/
def rkhsFinsetPowerIndicator (S : Finset Ω) (z : Ω) : ℝ :=
  RKHS.powerFunction H (fun s : S ↦ (s : Ω)) z

/-- Unfolding characterization of `rkhsFinsetPowerIndicator`. -/
theorem rkhsFinsetPowerIndicator_def (S : Finset Ω) (z : Ω) :
    rkhsFinsetPowerIndicator H S z = RKHS.powerFunction H (fun s : S ↦ (s : Ω)) z := by rfl

/-- Nonnegativity of `rkhsFinsetPowerIndicator`. -/
theorem rkhsFinsetPowerIndicator_nonneg (S : Finset Ω) (z : Ω) :
    0 ≤ rkhsFinsetPowerIndicator H S z :=
  RKHS.powerFunction_nonneg (fun s : S ↦ (s : Ω)) z

/-- `rkhsFinsetPowerIndicator H S` vanishes at every already-selected node `z ∈ S`. -/
theorem rkhsFinsetPowerIndicator_eq_zero_of_mem {S : Finset Ω} {z : Ω} (hz : z ∈ S) :
    rkhsFinsetPowerIndicator H S z = 0 := by
  rw [rkhsFinsetPowerIndicator_def]
  exact RKHS.powerFunction_apply_node (fun s : S ↦ (s : Ω)) ⟨z, hz⟩

/-- For a strictly positive-definite reproducing kernel, `rkhsFinsetPowerIndicator H S z` is
strictly positive at every point `z ∉ S`. -/
theorem rkhsFinsetPowerIndicator_pos_of_notMem
    (hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {S : Finset Ω} {z : Ω} (hz : z ∉ S) :
    0 < rkhsFinsetPowerIndicator H S z := by
  rw [rkhsFinsetPowerIndicator_def]
  refine RKHS.powerFunction_pos_of_notMem_range H hK_spd Subtype.val_injective ?_
  rintro ⟨⟨s, hs⟩, rfl⟩; exact hz hs

/-- Enlarging the selected node set `S₁ ⊆ S₂` monotonically decreases `rkhsFinsetPowerIndicator`
pointwise across all `z : Ω`. -/
theorem rkhsFinsetPowerIndicator_anti {S₁ S₂ : Finset Ω} (hsub : S₁ ⊆ S₂) (z : Ω) :
    rkhsFinsetPowerIndicator H S₂ z ≤ rkhsFinsetPowerIndicator H S₁ z := by
  classical
  rw [rkhsFinsetPowerIndicator_def, rkhsFinsetPowerIndicator_def,
    RKHS.powerFunction_def (H := H) (fun s : S₁ ↦ (s : Ω)) z]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨u, rfl⟩
  rw [RKHS.powerFunction_def (H := H) (fun s : S₂ ↦ (s : Ω)) z]
  let w : Ω → ℝ := fun x ↦ if hx : x ∈ S₁ then u ⟨x, hx⟩ else 0
  have hsum : (∑ s : S₂, w s • RKHS.kerFun H (s : Ω) 1) =
      ∑ s : S₁, u s • RKHS.kerFun H (s : Ω) 1 := by
    have h₁ : (∑ s : S₁, u s • RKHS.kerFun H (s : Ω) 1) =
        ∑ x ∈ S₁, w x • RKHS.kerFun H x 1 := by
      rw [← Finset.sum_coe_sort S₁]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [w, s.2]
    have h₂ : (∑ s : S₂, w s • RKHS.kerFun H (s : Ω) 1) =
        ∑ x ∈ S₂, w x • RKHS.kerFun H x 1 :=
      Finset.sum_coe_sort S₂ fun x ↦ w x • RKHS.kerFun H x 1
    rw [h₁, h₂]
    exact (Finset.sum_subset hsub fun x _ hx₁ ↦ by simp [w, hx₁]).symm
  refine csInf_le ⟨0, ?_⟩ ⟨fun s : S₂ ↦ w s, ?_⟩
  · rintro _ ⟨v, rfl⟩; exact norm_nonneg _
  · dsimp only; rw [hsum]

/-- Tolerance-driven $P$-greedy node selection loop specializing `errorGreedyRun` to the
target-independent RKHS power-function indicator `rkhsFinsetPowerIndicator H`. -/
def pGreedyRun (τ : ℝ) (Ξ S : Finset Ω) : Finset Ω :=
  errorGreedyRun (rkhsFinsetPowerIndicator H) τ Ξ S

/-- Unfolding characterization of `pGreedyRun`. -/
theorem pGreedyRun_def (τ : ℝ) (Ξ S : Finset Ω) :
    pGreedyRun H τ Ξ S = errorGreedyRun (rkhsFinsetPowerIndicator H) τ Ξ S := by rfl

/-- Fixed-budget $P$-greedy node selection performing `k` greedy insertions with respect to
`rkhsFinsetPowerIndicator H`, completely independently of target data. -/
def pGreedySteps (Ξ S : Finset Ω) (k : ℕ) : Finset Ω :=
  errorGreedySteps (rkhsFinsetPowerIndicator H) Ξ S k

/-- Unfolding characterization of `pGreedySteps`. -/
theorem pGreedySteps_def (Ξ S : Finset Ω) (k : ℕ) :
    pGreedySteps H Ξ S k = errorGreedySteps (rkhsFinsetPowerIndicator H) Ξ S k := by rfl

/-- Target-independent $P$-greedy ranking of all candidate nodes in `Ξ` starting from `ξ₁`. -/
def pGreedyRanking (Ξ : Finset Ω) (ξ₁ : Ω) : List Ω :=
  errorGreedyRanking (rkhsFinsetPowerIndicator H) Ξ ξ₁

/-- Unfolding characterization of `pGreedyRanking`. -/
theorem pGreedyRanking_def (Ξ : Finset Ω) (ξ₁ : Ω) :
    pGreedyRanking H Ξ ξ₁ = errorGreedyRanking (rkhsFinsetPowerIndicator H) Ξ ξ₁ := by rfl

/-- `pGreedyRun` preserves the initial set `S` and stays inside `Ξ` whenever `S ⊆ Ξ`. -/
theorem pGreedyRun_subset_and_preserves (τ : ℝ) {Ξ S : Finset Ω} (hS : S ⊆ Ξ) :
    S ⊆ pGreedyRun H τ Ξ S ∧ pGreedyRun H τ Ξ S ⊆ Ξ := by
  rw [pGreedyRun_def]
  exact ⟨subset_errorGreedyRun (rkhsFinsetPowerIndicator H) τ Ξ S,
    errorGreedyRun_subset (rkhsFinsetPowerIndicator H) τ hS⟩

/-- Global candidate-set stopping bound for $P$-greedy: for any nonnegative tolerance `0 ≤ τ`, upon
termination of `pGreedyRun H τ Ξ S` (equivalently `errorGreedyRun (rkhsFinsetPowerIndicator H)`),
the RKHS power function is bounded by `τ` across **every** node `z ∈ Ξ` — both selected nodes
(where the power function vanishes) and unselected nodes. -/
theorem rkhsFinsetPowerIndicator_pGreedyRun_le {τ : ℝ} (hτ : 0 ≤ τ) (Ξ S : Finset Ω)
    {z : Ω} (hz : z ∈ Ξ) :
    rkhsFinsetPowerIndicator H (pGreedyRun H τ Ξ S) z ≤ τ := by
  classical
  rw [pGreedyRun_def]
  by_cases hzS : z ∈ errorGreedyRun (rkhsFinsetPowerIndicator H) τ Ξ S
  · rw [rkhsFinsetPowerIndicator_eq_zero_of_mem H hzS]; exact hτ
  · exact errInd_le_of_mem_sdiff_errorGreedyRun (rkhsFinsetPowerIndicator H) τ Ξ S
      (Finset.mem_sdiff.mpr ⟨hz, hzS⟩)

/-- Resampling operator that constructs the native-space kernel interpolant from sparse nodal data
`yNodes : ι → ℝ` at `ξ : ι → Ω` and evaluates it on an arbitrary (typically denser) grid
`G : κ → Ω`. -/
def kernelGridResample {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → Ω) (G : κ → Ω) (yNodes : ι → ℝ) : κ → ℝ :=
  sampleOn G (RKHS.kernelInterpolant H ξ yNodes)

/-- Unfolding characterization of `kernelGridResample`. -/
theorem kernelGridResample_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → Ω) (G : κ → Ω) (yNodes : ι → ℝ) :
    kernelGridResample H ξ G yNodes = sampleOn G (RKHS.kernelInterpolant H ξ yNodes) := by rfl

/-- Grid-point evaluation of `kernelGridResample`. -/
@[simp, grind =]
theorem kernelGridResample_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → Ω) (G : κ → Ω) (yNodes : ι → ℝ) (k : κ) :
    kernelGridResample H ξ G yNodes k = RKHS.kernelInterpolant H ξ yNodes (G k) := by
  rw [kernelGridResample_def, sampleOn_apply]

end PGreedyGeneral

/-- Budgeted STIX Fibonacci $P$-greedy frequency selection: starting from any initial Fibonacci
frequency `fibonacciNode 1 400 i₀` (`i₀ : Fin 400`, in particular `i₀ = 0`) inside the $400$-node
STIX Fibonacci frequency set `fibonacciFinset 1 400`, running $79$ steps of `pGreedySteps`
(`errorGreedySteps (rkhsFinsetPowerIndicator H)`) selects a subset of `fibonacciFinset 1 400` of
exact cardinality $80$ containing the initial node, completely independently of target flare
visibilities. -/
theorem stix_pGreedySteps_fibonacci_80 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ]
    (i₀ : Fin 400) :
    let Ξ := fibonacciFinset 1 400
    let ξ₁ := fibonacciNode 1 400 i₀
    let S₈₀ := pGreedySteps H Ξ {ξ₁} 79
    ξ₁ ∈ S₈₀ ∧ S₈₀ ⊆ Ξ ∧ S₈₀.card = 80 := by
  intro Ξ ξ₁ S₈₀
  have hξ₁ : ξ₁ ∈ Ξ := (mem_fibonacciFinset 1 400 ξ₁).mpr ⟨i₀, rfl⟩
  have hmem : ξ₁ ∈ S₈₀ :=
    subset_errorGreedySteps (rkhsFinsetPowerIndicator H) Ξ {ξ₁} 79 (Finset.mem_singleton_self ξ₁)
  have hsub : S₈₀ ⊆ Ξ :=
    errorGreedySteps_subset (rkhsFinsetPowerIndicator H) (Finset.singleton_subset_iff.mpr hξ₁) 79
  have hcard : S₈₀.card = 80 := by
    have hc := card_errorGreedySteps_singleton (rkhsFinsetPowerIndicator H) hξ₁
      (by norm_num : 1 ≤ 80) (by rw [card_fibonacciFinset_400]; norm_num : 80 ≤ Ξ.card)
    simpa [S₈₀, pGreedySteps_def] using hc
  exact ⟨hmem, hsub, hcard⟩

/-- Direct specialization of `stix_pGreedySteps_fibonacci_80` to `errorGreedySteps` initialized at
`{fibonacciNode 1 400 0}`. -/
theorem card_errorGreedySteps_stix_fibonacci_80 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ] :
    errorGreedySteps (rkhsFinsetPowerIndicator H)
        (fibonacciFinset 1 400) {fibonacciNode 1 400 0} 79 ⊆ fibonacciFinset 1 400 ∧
      (errorGreedySteps (rkhsFinsetPowerIndicator H)
        (fibonacciFinset 1 400) {fibonacciNode 1 400 0} 79).card = 80 := by
  have h := stix_pGreedySteps_fibonacci_80 H 0
  exact ⟨h.2.1, h.2.2⟩

section TwoStepPipeline

variable {m : ℕ} {𝒳 ι : Type*} [SeminormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
  [Fintype ι] [DecidableEq ι]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin m)) ℝ]
  (hcont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
    RKHS.kernel H p.1 p.2 1)
  {B : ℝ} (hB0 : 0 ≤ B) (hdiag : ∀ x, RKHS.kernel H x x 1 ≤ B ^ 2)

/-- Continuous two-step kernel-interpolation-and-regularization reconstruction operator:
(i) constructs the kernel Lagrange interpolant on selected nodes `ξ : ι → EuclideanSpace ℝ (Fin m)`
and (ii) applies a continuous linear regularization operator `Rα`. -/
def twoStepKernelReconstruct (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳 :=
  Rα.comp (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ)

/-- Unfolding characterization of `twoStepKernelReconstruct`. -/
theorem twoStepKernelReconstruct_def (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) :
    twoStepKernelReconstruct H hcont hB0 hdiag Rα ξ =
      Rα.comp (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ) := by rfl

/-- Evaluation of `twoStepKernelReconstruct` on a bounded continuous data function `f`. -/
@[simp, grind =]
theorem twoStepKernelReconstruct_apply (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    twoStepKernelReconstruct H hcont hB0 hdiag Rα ξ f =
      Rα (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ f) := by rfl

/-- On any RKHS element `y : H`, `twoStepKernelReconstruct` coincides with applying `Rα` to the
embedded native-space kernel interpolant constructed solely from `sampleOn ξ y`. -/
theorem twoStepKernelReconstruct_rkhsToCbCLM_eq (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) (y : H) :
    twoStepKernelReconstruct H hcont hB0 hdiag Rα ξ (rkhsToCbCLM H hcont hB0 hdiag y) =
      Rα (rkhsToCbCLM H hcont hB0 hdiag (RKHS.kernelInterpolant H ξ (sampleOn ξ y))) := by
  rw [twoStepKernelReconstruct_apply,
    ← rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM H hcont hB0 hdiag ξ y, sampleOn_def]

/-- Combined two-step reconstruction error bound against an exact inverse-problem solution `xDag`:
$\|x^\dagger - R_\alpha(\Pi y)\|_{\mathcal{X}} \le \|x^\dagger - R_\alpha y\|_{\mathcal{X}} +
(\|R_\alpha\|_{\mathrm{op}} \|y\|_{\mathcal{N}}) \|\mathcal{P}\|_\infty$. -/
theorem norm_sub_twoStepKernelReconstruct_le (xDag : 𝒳)
    (Rα : (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] 𝒳)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hK : (RKHS.collocationMatrix H ξ).PosDef) (y : H) :
    ‖xDag - twoStepKernelReconstruct H hcont hB0 hdiag Rα ξ
        (rkhsToCbCLM H hcont hB0 hdiag y)‖ ≤
      ‖xDag - Rα (rkhsToCbCLM H hcont hB0 hdiag y)‖ +
        (‖Rα‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by
  rw [twoStepKernelReconstruct_apply]
  refine (norm_sub_regularized_projector_le xDag Rα
    (lagrangeProjectorCLM (rkhsBasisCb H hcont hB0 hdiag ξ) ξ)
    (rkhsToCbCLM H hcont hB0 hdiag y)).trans ?_
  gcongr
  exact norm_regularized_sub_kernelProjector_le_powerFunction H hcont hB0 hdiag Rα hK y

/-- Two-step grid-resampled kernel reconstruction operator: constructs the kernel interpolant on
selected nodes `ξ`, evaluates it on an evaluation grid `G : κ → EuclideanSpace ℝ (Fin m)`, and
applies a continuous linear grid regularizer `RαGrid : (κ → ℝ) →L[ℝ] 𝒳`. -/
def twoStepGridKernelReconstruct {κ : Type*} (RαGrid : (κ → ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) (G : κ → EuclideanSpace ℝ (Fin m)) (yNodes : ι → ℝ) : 𝒳 :=
  RαGrid (kernelGridResample H ξ G yNodes)

/-- Unfolding characterization of `twoStepGridKernelReconstruct`. -/
theorem twoStepGridKernelReconstruct_def {κ : Type*} (RαGrid : (κ → ℝ) →L[ℝ] 𝒳)
    (ξ : ι → EuclideanSpace ℝ (Fin m)) (G : κ → EuclideanSpace ℝ (Fin m)) (yNodes : ι → ℝ) :
    twoStepGridKernelReconstruct H RαGrid ξ G yNodes =
      RαGrid (kernelGridResample H ξ G yNodes) := by rfl

/-- Combined reconstruction error bound for the grid-resampled two-step scheme against `xDag`
on any evaluation grid `G : κ → EuclideanSpace ℝ (Fin m)`. -/
theorem norm_sub_twoStepGridKernelReconstruct_le {κ : Type*} [Fintype κ]
    (xDag : 𝒳) (RαGrid : (κ → ℝ) →L[ℝ] 𝒳)
    {ξ : ι → EuclideanSpace ℝ (Fin m)} (hK : (RKHS.collocationMatrix H ξ).PosDef)
    (G : κ → EuclideanSpace ℝ (Fin m)) (y : H) :
    ‖xDag - twoStepGridKernelReconstruct H RαGrid ξ G (sampleOn ξ y)‖ ≤
      ‖xDag - RαGrid (sampleOn G y)‖ +
        (‖RαGrid‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by
  rw [twoStepGridKernelReconstruct_def]
  have hgrid : ‖sampleOn G y - kernelGridResample H ξ G (sampleOn ξ y)‖ ≤
      ‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rw [Pi.sub_apply, sampleOn_apply, kernelGridResample_apply, sampleOn_def, Real.norm_eq_abs]
    calc
      |y (G k) - RKHS.kernelInterpolant H ξ (fun i ↦ y (ξ i)) (G k)|
        ≤ RKHS.powerFunction H ξ (G k) * ‖y‖ :=
          abs_sub_kernelInterpolant_le_powerFunction_mul_norm hK y (G k)
      _ ≤ ‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (powerFunction_le_norm_powerFunctionCb H hcont hB0 hdiag ξ (G k)) (norm_nonneg y)
  have hreg : ‖RαGrid (sampleOn G y) - RαGrid (kernelGridResample H ξ G (sampleOn ξ y))‖ ≤
      (‖RαGrid‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by
    calc
      ‖RαGrid (sampleOn G y) - RαGrid (kernelGridResample H ξ G (sampleOn ξ y))‖
        = ‖RαGrid (sampleOn G y - kernelGridResample H ξ G (sampleOn ξ y))‖ := by rw [← map_sub]
      _ ≤ ‖RαGrid‖ * ‖sampleOn G y - kernelGridResample H ξ G (sampleOn ξ y)‖ :=
          RαGrid.le_opNorm _
      _ ≤ ‖RαGrid‖ * (‖powerFunctionCb H hcont hB0 hdiag ξ‖ * ‖y‖) := by gcongr
      _ = (‖RαGrid‖ * ‖y‖) * ‖powerFunctionCb H hcont hB0 hdiag ξ‖ := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub xDag (RαGrid (sampleOn G y))
    (RαGrid (kernelGridResample H ξ G (sampleOn ξ y)))).trans (by linarith)

end TwoStepPipeline

/-- Joint intended-domain verification on the genuine two-dimensional STIX solar flare domain
$\mathbb{R}^2$: instantiates the injective $L^1$ Fourier forward operator `stixRealFluxFourierCLM`
($\|\mathcal{F}\|_{\mathrm{op}} = 1$), a unit-$L^1$-norm single-Gaussian flare source
`xDag = singleGaussianFluxLp 1 one_pos 0` ($\|x^\dagger\|_{L^1} = 1$), its exact real visibility
profile $y_{\mathrm{real}}(\xi) = e^{-\pi \|\xi\|^2}$ realized as the canonical feature
`hkPi.kolmogorovFeature 0` of norm $1$ inside the Gaussian native space `hkPi.KolmogorovSpace`
($t = \pi$), the $400$ pairwise distinct planar Fibonacci frequency nodes together with the
$80$-node $P$-greedy subset $S_{80}$, and a unit-norm linear regularizer $R_\alpha$, verifying
simultaneously with strictly positive norms all hypotheses and error bounds of the paper's
two-step greedy reconstruction pipeline and STIX visibility metrics. -/
theorem stix_gaussian_flare_joint_verification :
    let hkPi := gaussianPosSemidef 2 Real.pi_pos
    let : RKHS ℝ hkPi.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hkPi.rkhs
    let hcontPi := continuous_gaussianKolmogorov_kernel 2 Real.pi_pos
    let hdiagPi := diag_le_gaussianKolmogorov_kernel 2 Real.pi_pos
    let xDag : Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 := singleGaussianFluxLp 1 one_pos 0
    let yNat : hkPi.KolmogorovSpace := hkPi.kolmogorovFeature 0
    let yReal : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ :=
      rkhsToCbCLM hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi yNat
    let S₈₀ : Finset (EuclideanSpace ℝ (Fin 2)) :=
      pGreedySteps hkPi.KolmogorovSpace (fibonacciFinset 1 400) {fibonacciNode 1 400 0} 79
    let ξ₈₀ : S₈₀ → EuclideanSpace ℝ (Fin 2) := Subtype.val
    let b₈₀ := rkhsBasisCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀
    let Rα : (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) →L[ℝ] Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
      (BoundedContinuousFunction.evalCLM ℝ (0 : EuclideanSpace ℝ (Fin 2))).smulRight xDag
    let xRecon := twoStepKernelReconstruct hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi
      Rα ξ₈₀ yReal
    Function.Injective stixRealFluxFourierCLM ∧
      ‖stixRealFluxFourierCLM‖ = 1 ∧
      ‖xDag‖ = 1 ∧
      ‖yNat‖ = 1 ∧
      ‖yReal‖ = 1 ∧
      ‖Rα‖ = 1 ∧
      Rα yReal = xDag ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2),
        stixRealFluxFourierCLM xDag ξ = (yReal ξ : ℂ) ∧
          yReal ξ = RadialBasis.gaussianKernel Real.pi ξ 0) ∧
      Function.Injective (fibonacciNode 1 400) ∧
      (fibonacciFinset 1 400).card = 400 ∧
      S₈₀ ⊆ fibonacciFinset 1 400 ∧
      S₈₀.card = 80 ∧
      (RKHS.collocationMatrix hkPi.KolmogorovSpace ξ₈₀).PosDef ∧
      IsUnisolventNodes b₈₀ ξ₈₀ ∧
      ‖lagrangeProjectorCLM b₈₀ ξ₈₀‖ = lebesgueConstant b₈₀ ξ₈₀ ∧
      1 ≤ lebesgueConstant b₈₀ ξ₈₀ ∧
      0 < ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ ∧
      ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ ≤ 1 ∧
      ‖Rα yReal - Rα (lagrangeProjectorCLM b₈₀ ξ₈₀ yReal)‖ ≤
        ‖Rα‖ * Metric.infDist yReal (Submodule.span ℝ (Set.range b₈₀) :
          Set (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)) * (1 + lebesgueConstant b₈₀ ξ₈₀) ∧
      ‖Rα yReal - Rα (lagrangeProjectorCLM b₈₀ ξ₈₀ yReal)‖ ≤
        (‖Rα‖ * ‖yNat‖) *
          ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ ∧
      rmseMetric
          (fun i : Fin 400 ↦ stixRealFluxFourierCLM xDag (fibonacciNode 1 400 i))
          (fun i : Fin 400 ↦ stixRealFluxFourierCLM xRecon (fibonacciNode 1 400 i)) ≤
        ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ := by
  intro hkPi _ hcontPi hdiagPi xDag yNat yReal S₈₀ ξ₈₀ b₈₀ Rα xRecon
  have hxDag_norm : ‖xDag‖ = 1 := by rw [norm_singleGaussianFluxLp 1 one_pos 0]; norm_num
  have hyNat_norm : ‖yNat‖ = 1 := by
    have hsq : ‖yNat‖ ^ 2 = 1 := by
      rw [hkPi.norm_kolmogorovFeature_sq 0]; simp [RadialBasis.gaussianKernel_self]
    nlinarith [norm_nonneg yNat]
  have hyReal_eval : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      yReal ξ = RadialBasis.gaussianKernel Real.pi ξ 0 := fun ξ ↦ by
    rw [rkhsToCbCLM_apply, hkPi.rkhs_apply, hkPi.inner_kolmogorovFeature]
  have hyReal0 : yReal 0 = 1 := by rw [hyReal_eval 0, RadialBasis.gaussianKernel_self]
  have hyReal_norm : ‖yReal‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖yReal‖ ≤ ‖rkhsToCbCLM hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi‖ * ‖yNat‖ :=
          (rkhsToCbCLM hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi).le_opNorm yNat
        _ ≤ 1 * 1 := mul_le_mul (norm_rkhsToCbCLM_le _ _ _ _) (le_of_eq hyNat_norm)
          (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · calc
        (1 : ℝ) = ‖yReal 0‖ := by rw [hyReal0, norm_one]
        _ ≤ ‖yReal‖ := yReal.norm_coe_le_norm 0
  have hRα_yReal : Rα yReal = xDag := by simp [Rα, hyReal0]
  have hRα_norm : ‖Rα‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      simp only [Rα, ContinuousLinearMap.smulRight_apply, BoundedContinuousFunction.evalCLM_apply,
        norm_smul, hxDag_norm, mul_one, one_mul]
      exact f.norm_coe_le_norm 0
    · calc
        (1 : ℝ) = ‖Rα yReal‖ := by rw [hRα_yReal, hxDag_norm]
        _ ≤ ‖Rα‖ * ‖yReal‖ := Rα.le_opNorm yReal
        _ = ‖Rα‖ := by rw [hyReal_norm, mul_one]
  have hvis : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      stixRealFluxFourierCLM xDag ξ = (yReal ξ : ℂ) ∧
        yReal ξ = RadialBasis.gaussianKernel Real.pi ξ 0 := fun ξ ↦ by
    refine ⟨?_, hyReal_eval ξ⟩
    rw [stixRealFluxFourierCLM_singleGaussianFluxLp_zero 1 one_pos ξ, hyReal_eval ξ,
      RadialBasis.gaussianKernel_def, sub_zero]
    have hcast : (-Real.pi : ℂ) / (1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [div_one, Complex.ofReal_one, one_mul, hcast, Complex.ofReal_exp]
  have hS₈₀ := stix_pGreedySteps_fibonacci_80 hkPi.KolmogorovSpace 0
  have hne_S₈₀ : Nonempty S₈₀ := ⟨⟨fibonacciNode 1 400 0, hS₈₀.1⟩⟩
  have hgauss := gaussianRKHS_unisolvent_and_lebesgueConstant_le (m := 2) Real.pi_pos
    (Subtype.val_injective : Function.Injective ξ₈₀)
  have hPosDef : (RKHS.collocationMatrix hkPi.KolmogorovSpace ξ₈₀).PosDef := hgauss.1
  have hUni : IsUnisolventNodes b₈₀ ξ₈₀ := hgauss.2.1
  have hPow_pos : 0 < ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ := by
    classical
    have hsdiff_ne : (fibonacciFinset 1 400 \ S₈₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      rw [card_fibonacciFinset_400, hS₈₀.2.2] at hle; omega
    obtain ⟨z₀, hz₀⟩ := hsdiff_ne
    have hz₀_notMem : z₀ ∉ S₈₀ := (Finset.mem_sdiff.mp hz₀).2
    have hspd_pi : Matrix.IsStrictlyPosDefKernel
        (fun a b ↦ RKHS.kernel hkPi.KolmogorovSpace a b 1) := by
      have heq : (fun a b ↦ RKHS.kernel hkPi.KolmogorovSpace a b 1) =
          RadialBasis.gaussianKernel Real.pi (E := EuclideanSpace ℝ (Fin 2)) := by
        ext a b; exact hkPi.rkhs_kernel_one a b
      rw [heq]; exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel Real.pi_pos
    have hpz₀ : 0 < RKHS.powerFunction hkPi.KolmogorovSpace ξ₈₀ z₀ :=
      rkhsFinsetPowerIndicator_pos_of_notMem hkPi.KolmogorovSpace hspd_pi hz₀_notMem
    exact hpz₀.trans_le
      (powerFunction_le_norm_powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi
        ξ₈₀ z₀)
  have hPow_le : ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ ≤ 1 :=
    norm_powerFunctionCb_le hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀
  have hRegPow : ‖Rα yReal - Rα (lagrangeProjectorCLM b₈₀ ξ₈₀ yReal)‖ ≤
      (‖Rα‖ * ‖yNat‖) *
        ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ :=
    norm_regularized_sub_kernelProjector_le_powerFunction hkPi.KolmogorovSpace hcontPi
      zero_le_one hdiagPi Rα hPosDef yNat
  have hRmse : rmseMetric
      (fun i : Fin 400 ↦ stixRealFluxFourierCLM xDag (fibonacciNode 1 400 i))
      (fun i : Fin 400 ↦ stixRealFluxFourierCLM xRecon (fibonacciNode 1 400 i)) ≤
      ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ := by
    calc
      rmseMetric
          (fun i : Fin 400 ↦ stixRealFluxFourierCLM xDag (fibonacciNode 1 400 i))
          (fun i : Fin 400 ↦ stixRealFluxFourierCLM xRecon (fibonacciNode 1 400 i))
        ≤ ‖xDag - xRecon‖ :=
          rmseMetric_stixRealFluxFourierCLM_le xDag xRecon (fibonacciNode 1 400)
      _ ≤ ‖xDag - Rα yReal‖ + (‖Rα‖ * ‖yNat‖) *
            ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ :=
          norm_sub_twoStepKernelReconstruct_le hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi
            xDag Rα hPosDef yNat
      _ = ‖powerFunctionCb hkPi.KolmogorovSpace hcontPi zero_le_one hdiagPi ξ₈₀‖ := by
          rw [hRα_yReal, sub_self, norm_zero, zero_add, hRα_norm, hyNat_norm, mul_one, one_mul]
  exact ⟨injective_stixRealFluxFourierCLM, norm_stixRealFluxFourierCLM_eq_one, hxDag_norm,
    hyNat_norm, hyReal_norm, hRα_norm, hRα_yReal, hvis,
    injective_fibonacciNode one_ne_zero 400, card_fibonacciFinset_400, hS₈₀.2.1, hS₈₀.2.2,
    hPosDef, hUni, norm_lagrangeProjectorCLM_eq_lebesgueConstant hUni,
    @one_le_lebesgueConstant 2 S₈₀ _ _ hne_S₈₀ b₈₀ ξ₈₀ hUni,
    hPow_pos, hPow_le,
    norm_regularized_sub_lagrangeProjector_le_infDist Rα hUni yReal,
    hRegPow, hRmse⟩

end Papers.arxiv_2512_04046

end
