module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2504_00236.Behavior
public import Papers.arxiv_2504_00236.Schedule

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Moore–Penrose Trajectory Projection, Algorithm 1, and Admissibility (Lemma 1)

This module formalizes the orthogonal trajectory projection, least-squares maximum-likelihood
characterization, and dynamics-aware denoising algorithm for known LTI models from Section III.A
of Gadginmath and Pasqualetti (`arXiv:2504.00236v1`):

1. **Euclidean behavior operator and Moore–Penrose projection**: lifting $\mathcal{F}$ and
   $\mathcal{F}^w$ to continuous linear operators between `EuclideanSpace ℝ` carriers and
   proving $\mathcal{F}\mathcal{F}^\dagger = P_{\mathrm{im}(\mathcal{F})}$ via
   `ContinuousLinearMap.moorePenrose` and `Submodule.starProjection`.
2. **Deterministic and stochastic least-squares optimality (Equation (10))**: proving that
   $\tau' = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}$ uniquely minimizes $\|\tau - \hat{\tau}\|$
   over $\tau \in \mathrm{im}(\mathcal{F})$ and minimizes
   $\mathbb{E}_w[\|\mathcal{F} z + \mathcal{F}^w w - \hat{\tau}\|^2]$ for any zero-mean
   square-integrable process noise $w$.
3. **Algorithm 1 and Lemma 1**: defining the scheduled projection operator
   $\sqrt{1 - \beta_{i-1}} \mathcal{F}\mathcal{F}^\dagger + \sqrt{\beta_{i-1}} I$, the
   $L$-step reverse denoising recursion (`knownDynamicsDenoiseIter`), and proving that at
   $i = 1$ ($\beta_0 = 0$) the output $\tau'_0 = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}_0$
   is dynamically admissible ($x'_0(t+1) = A x'_0(t) + B u'_0(t)$) and maximum-likelihood.

## Main declarations

- `Papers.arxiv_2504_00236.behaviorCLM`, `Papers.arxiv_2504_00236.noiseBehaviorCLM`,
  `Papers.arxiv_2504_00236.admissibleSubspace`, `Papers.arxiv_2504_00236.behaviorProjector`
- `Papers.arxiv_2504_00236.behaviorCLM_comp_moorePenrose`
- `Papers.arxiv_2504_00236.norm_sub_behaviorProjector_le`,
  `Papers.arxiv_2504_00236.expected_sq_norm_sub_decomposes`,
  `Papers.arxiv_2504_00236.expected_sq_norm_sub_minimized`
- `Papers.arxiv_2504_00236.scaledProjector`,
  `Papers.arxiv_2504_00236.knownDynamicsDenoiseStep`,
  `Papers.arxiv_2504_00236.knownDynamicsDenoiseIter`
- `Papers.arxiv_2504_00236.lemma_1_admissible_trajectory`,
  `Papers.arxiv_2504_00236.lemma_1_max_likelihood_trajectory`

## Source correspondence

- `main.tex` (Subsection III.A):
  - Equation `\label{eqn:least_squares}`
    ($\arg\min_{\tau \in S} \mathbb{E}_w \|\tau - \hat{\tau}\|^2 =
    \mathcal{F}\mathcal{F}^\dagger \hat{\tau}$):
    `behaviorCLM_comp_moorePenrose`, `norm_sub_behaviorProjector_le`,
    `expected_sq_norm_sub_decomposes`, `expected_sq_norm_sub_minimized`.
  - Equations `\label{eqn:dyn_aware_denoising}`, and
    Algorithm 1:
    `scaledProjector`, `knownDynamicsDenoiseStep`, `knownDynamicsDenoiseIter`.
  - Lemma 1 (`Generation of admissible trajectories`):
    `lemma_1_admissible_trajectory`, `lemma_1_max_likelihood_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

open MeasureTheory

/-! ### Euclidean behavior operators and Moore–Penrose projection -/

section EuclideanOperators

variable {n m : ℕ}

/-- Continuous linear behavior operator $\mathcal{F} : \mathbb{R}^{n+mT} \to_L
\mathbb{R}^{n(T+1)+mT}$ on Euclidean space induced by `behaviorMat A B T`. -/
noncomputable def behaviorCLM (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    EuclideanSpace ℝ (ParamIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  (Matrix.toEuclideanLin (behaviorMat A B T)).toContinuousLinearMap

/-- Continuous linear noise behavior operator $\mathcal{F}^w : \mathbb{R}^{nT} \to_L
\mathbb{R}^{n(T+1)+mT}$ on Euclidean space induced by `noiseBehaviorMat A T`. -/
noncomputable def noiseBehaviorCLM (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    EuclideanSpace ℝ (NoiseSeqIdx T n) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  (Matrix.toEuclideanLin (noiseBehaviorMat A T)).toContinuousLinearMap

/-- The linear subspace $\mathcal{S} = \mathrm{im}(\mathcal{F}) \subseteq
\mathbb{R}^{n(T+1)+mT}$ of noiseless admissible system trajectories. -/
noncomputable def admissibleSubspace (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m)) :=
  LinearMap.range (behaviorCLM A B T).toLinearMap

/-- Every finite-dimensional trajectory subspace `admissibleSubspace A B T` is topologically
closed. -/
theorem isClosed_admissibleSubspace (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    IsClosed ((admissibleSubspace A B T : Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m))) :
      Set (EuclideanSpace ℝ (TrajIdx T n m))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Orthogonal projector $\mathcal{F}\mathcal{F}^\dagger = P_{\mathrm{im}(\mathcal{F})}$
onto the admissible trajectory subspace $\mathcal{S} = \mathrm{im}(\mathcal{F})$. -/
noncomputable def behaviorProjector (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    EuclideanSpace ℝ (TrajIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  (admissibleSubspace A B T).starProjection

/-- **Moore–Penrose projection identity**: composing $\mathcal{F}$ with its Moore–Penrose
pseudoinverse $\mathcal{F}^\dagger$ equals the orthogonal projector
`behaviorProjector A B T` onto $\mathrm{im}(\mathcal{F})$. -/
theorem behaviorCLM_comp_moorePenrose (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    (behaviorCLM A B T) ∘L
        (behaviorCLM A B T).moorePenrose (isClosed_admissibleSubspace A B T) =
      behaviorProjector A B T := by
  simpa [behaviorProjector, admissibleSubspace] using
    (behaviorCLM A B T).comp_moorePenrose_eq_starProjection_range
      (isClosed_admissibleSubspace A B T)

/-- Pointwise form of
$\mathcal{F}(\mathcal{F}^\dagger \hat{\tau}) = P_{\mathcal{S}}(\hat{\tau})$. -/
theorem behaviorCLM_apply_moorePenrose (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m)) :
    behaviorCLM A B T
        ((behaviorCLM A B T).moorePenrose (isClosed_admissibleSubspace A B T) τHat) =
      behaviorProjector A B T τHat :=
  DFunLike.congr_fun (behaviorCLM_comp_moorePenrose A B T) τHat

/-- Membership in `admissibleSubspace A B T` is equivalent to satisfying the noiseless LTI
dynamics $x(t+1) = A x(t) + B u(t)$ at every step $t : \text{Fin } T$. -/
theorem mem_admissibleSubspace_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (τ : EuclideanSpace ℝ (TrajIdx T n m)) :
    τ ∈ admissibleSubspace A B T ↔
      ∀ t : Fin T,
        unpackState τ.ofLp t.succ =
          Matrix.mulVec A (unpackState τ.ofLp t.castSucc) +
            Matrix.mulVec B (unpackControl τ.ofLp t) := by
  rw [← mem_range_behaviorMat_iff A B T τ.ofLp]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.ofLp, ?_⟩
    exact congrArg WithLp.ofLp hz
  · rintro ⟨z, hz⟩
    refine ⟨WithLp.toLp 2 z, ?_⟩
    ext idx
    exact congrFun hz idx

/-! ### Least-squares and zero-mean maximum-likelihood optimality (Equation (10)) -/

/-- **Deterministic least-squares optimality**: $\tau' = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}$
minimizes the Euclidean residual $\|\tau - \hat{\tau}\|$ among all admissible trajectories
$\tau \in \mathrm{im}(\mathcal{F})$. -/
theorem norm_sub_behaviorProjector_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m))
    {τ : EuclideanSpace ℝ (TrajIdx T n m)} (hτ : τ ∈ admissibleSubspace A B T) :
    ‖behaviorProjector A B T τHat - τHat‖ ≤ ‖τ - τHat‖ := by
  have horth : inner ℝ (τHat - behaviorProjector A B T τHat)
      (behaviorProjector A B T τHat - τ) = 0 :=
    (admissibleSubspace A B T).starProjection_inner_eq_zero τHat
      (behaviorProjector A B T τHat - τ)
      (Submodule.sub_mem _ ((admissibleSubspace A B T).starProjection_apply_mem τHat) hτ)
  have hpyth : ‖τHat - τ‖ ^ 2 =
      ‖τHat - behaviorProjector A B T τHat‖ ^ 2 +
        ‖behaviorProjector A B T τHat - τ‖ ^ 2 := by
    have hsplit : τHat - τ =
        (τHat - behaviorProjector A B T τHat) + (behaviorProjector A B T τHat - τ) := by
      abel
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hsq : ‖behaviorProjector A B T τHat - τHat‖ ^ 2 ≤ ‖τ - τHat‖ ^ 2 := by
    rw [norm_sub_rev _ τHat, norm_sub_rev τ τHat]
    nlinarith [sq_nonneg ‖behaviorProjector A B T τHat - τ‖]
  nlinarith [norm_nonneg (behaviorProjector A B T τHat - τHat), norm_nonneg (τ - τHat)]

/-- **Uniqueness of the least-squares admissible projection**: if
$\tau \in \mathrm{im}(\mathcal{F})$ achieves
$\|\tau - \hat{\tau}\| \le \|\mathcal{F}\mathcal{F}^\dagger \hat{\tau} - \hat{\tau}\|$,
then $\tau = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}$. -/
theorem eq_behaviorProjector_of_norm_sub_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m))
    {τ : EuclideanSpace ℝ (TrajIdx T n m)} (hτ : τ ∈ admissibleSubspace A B T)
    (hle : ‖τ - τHat‖ ≤ ‖behaviorProjector A B T τHat - τHat‖) :
    τ = behaviorProjector A B T τHat := by
  have horth : inner ℝ (τHat - behaviorProjector A B T τHat)
      (behaviorProjector A B T τHat - τ) = 0 :=
    (admissibleSubspace A B T).starProjection_inner_eq_zero τHat
      (behaviorProjector A B T τHat - τ)
      (Submodule.sub_mem _ ((admissibleSubspace A B T).starProjection_apply_mem τHat) hτ)
  have hpyth : ‖τHat - τ‖ ^ 2 =
      ‖τHat - behaviorProjector A B T τHat‖ ^ 2 +
        ‖behaviorProjector A B T τHat - τ‖ ^ 2 := by
    have hsplit : τHat - τ =
        (τHat - behaviorProjector A B T τHat) + (behaviorProjector A B T τHat - τ) := by
      abel
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hsq_le : ‖τHat - τ‖ ^ 2 ≤ ‖τHat - behaviorProjector A B T τHat‖ ^ 2 := by
    rw [norm_sub_rev τHat τ, norm_sub_rev τHat]
    exact sq_le_sq' (by linarith [norm_nonneg (τ - τHat)]) hle
  have hnorm_zero : ‖behaviorProjector A B T τHat - τ‖ = 0 := by
    nlinarith [norm_nonneg (behaviorProjector A B T τHat - τ)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- **Expected squared error decomposition under zero-mean process noise (Equation (10))**:
for any random noise vector $w$ with $\mathbb{E}[w] = 0$ and finite second moment,
$$\mathbb{E}_w[\|\mathcal{F} z + \mathcal{F}^w w - \hat{\tau}\|^2] =
\|\mathcal{F} z - \hat{\tau}\|^2 + \mathbb{E}_w[\|\mathcal{F}^w w\|^2].$$ -/
theorem expected_sq_norm_sub_decomposes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (z : EuclideanSpace ℝ (ParamIdx T n m))
    (τHat : EuclideanSpace ℝ (TrajIdx T n m))
    (w : Ω → EuclideanSpace ℝ (NoiseSeqIdx T n))
    (hw : MemLp w 2 μ) (hmean : ∫ ω, w ω ∂μ = 0) :
    ∫ ω, ‖behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat‖ ^ 2 ∂μ =
      ‖behaviorCLM A B T z - τHat‖ ^ 2 * (μ Set.univ).toReal +
        ∫ ω, ‖noiseBehaviorCLM (m := m) A T (w ω)‖ ^ 2 ∂μ := by
  let d : EuclideanSpace ℝ (TrajIdx T n m) := behaviorCLM A B T z - τHat
  let η : Ω → EuclideanSpace ℝ (TrajIdx T n m) :=
    fun ω ↦ noiseBehaviorCLM (m := m) A T (w ω)
  have hη_memLp : MemLp η 2 μ := (noiseBehaviorCLM (m := m) A T).comp_memLp' hw
  have hη_int : Integrable η μ := hη_memLp.integrable one_le_two
  have hη_sq_int : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ := hη_memLp.norm.integrable_sq
  have hη_mean : ∫ ω, η ω ∂μ = 0 := by
    calc
      ∫ ω, noiseBehaviorCLM (m := m) A T (w ω) ∂μ
        = noiseBehaviorCLM (m := m) A T (∫ ω, w ω ∂μ) :=
            (noiseBehaviorCLM (m := m) A T).integral_comp_comm (hw.integrable one_le_two)
      _ = 0 := by rw [hmean, map_zero]
  have hcross_int : Integrable (fun ω ↦ 2 * inner ℝ d (η ω)) μ :=
    ((innerSL ℝ d).integrable_comp hη_int).const_mul 2
  have hcross_zero : ∫ ω, 2 * inner ℝ d (η ω) ∂μ = 0 := by
    rw [integral_const_mul]
    have hinner_int : ∫ ω, inner ℝ d (η ω) ∂μ = inner ℝ d (∫ ω, η ω ∂μ) :=
      (innerSL ℝ d).integral_comp_comm hη_int
    rw [hinner_int, hη_mean, inner_zero_right, mul_zero]
  have hpointwise : ∀ ω,
      ‖behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat‖ ^ 2 =
        ‖d‖ ^ 2 + (2 * inner ℝ d (η ω) + ‖η ω‖ ^ 2) := by
    intro ω
    have hsplit : behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat =
        d + η ω := by
      dsimp [d, η]
      abel
    rw [hsplit, norm_add_sq_real]
    ring
  simp_rw [hpointwise]
  have hsum_int :
      ∫ ω, (‖d‖ ^ 2 + (2 * inner ℝ d (η ω) + ‖η ω‖ ^ 2)) ∂μ =
        (∫ _ : Ω, ‖d‖ ^ 2 ∂μ) +
          ∫ ω, (2 * inner ℝ d (η ω) + ‖η ω‖ ^ 2) ∂μ :=
    integral_add (integrable_const _) (hcross_int.add hη_sq_int)
  rw [hsum_int, integral_add hcross_int hη_sq_int, integral_const, smul_eq_mul, mul_comm,
    hcross_zero, zero_add]
  simp [Measure.real, d, η]

/-- **Maximum-likelihood least-squares optimality (Equation (10))**: under zero-mean process
noise ($\mathbb{E}[w] = 0$), the parameter $z^* = \mathcal{F}^\dagger \hat{\tau}$ minimizes
$\mathbb{E}_w[\|\mathcal{F} z + \mathcal{F}^w w - \hat{\tau}\|^2]$, producing the projected
trajectory $\mathcal{F} z^* = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}$. -/
theorem expected_sq_norm_sub_minimized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (z : EuclideanSpace ℝ (ParamIdx T n m))
    (τHat : EuclideanSpace ℝ (TrajIdx T n m))
    (w : Ω → EuclideanSpace ℝ (NoiseSeqIdx T n))
    (hw : MemLp w 2 μ) (hmean : ∫ ω, w ω ∂μ = 0) :
    ∫ ω, ‖behaviorCLM A B T
          ((behaviorCLM A B T).moorePenrose (isClosed_admissibleSubspace A B T) τHat) +
        noiseBehaviorCLM (m := m) A T (w ω) - τHat‖ ^ 2 ∂μ ≤
      ∫ ω, ‖behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat‖ ^ 2 ∂μ := by
  rw [expected_sq_norm_sub_decomposes A B T _ τHat w hw hmean,
    expected_sq_norm_sub_decomposes A B T z τHat w hw hmean,
    behaviorCLM_apply_moorePenrose]
  gcongr
  exact norm_sub_behaviorProjector_le A B T τHat ⟨z, rfl⟩

/-! ### Algorithm 1 and Lemma 1: Generation of admissible trajectories -/

/-- Scheduled projection operator
$$P(\beta_k) = \sqrt{1 - \beta_k}\, P_{\mathcal{S}} + \sqrt{\beta_k}\, I$$
from Equation (12) of `main.tex`. -/
noncomputable def scaledProjector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] (βVal : ℝ) : E →L[ℝ] E :=
  Real.sqrt (1 - βVal) • S.starProjection + Real.sqrt βVal • ContinuousLinearMap.id ℝ E

/-- At $\beta_0 = 0$, `scaledProjector` reduces to the exact orthogonal projector
$P_{\mathcal{S}}$. -/
@[simp]
theorem scaledProjector_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] :
    scaledProjector S 0 = S.starProjection := by
  simp [scaledProjector]

/-- One reverse denoising-and-projection step of Algorithm 1 at diffusion index $i$:
$$\hat{\tau}_{i-1} = \mu_\theta(\tau'_i, i) + \sqrt{\beta_i}\,\epsilon_i, \qquad
\tau'_{i-1} = \left(\sqrt{1 - \beta_{i-1}}\,\mathcal{F}\mathcal{F}^\dagger +
\sqrt{\beta_{i-1}}\,I\right)\hat{\tau}_{i-1}.$$ -/
noncomputable def knownDynamicsDenoiseStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (i : ℕ) (τCurr : EuclideanSpace ℝ (TrajIdx T n m)) :
    EuclideanSpace ℝ (TrajIdx T n m) :=
  scaledProjector (admissibleSubspace A B T) (β (i - 1))
    (μθ τCurr i + Real.sqrt (β i) • ε i)

/-- Iterated $k$-step reverse trajectory sequence $(\tau'_k, \tau'_{k-1}, \dots, \tau'_0)$
generated by Algorithm 1 starting from $\tau'_L = \tau_{\text{init}}$. -/
noncomputable def knownDynamicsDenoiseIter (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T L : ℕ)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    ℕ → EuclideanSpace ℝ (TrajIdx T n m)
  | 0 => τInit
  | k + 1 =>
      knownDynamicsDenoiseStep A B T μθ β ε (L - k)
        (knownDynamicsDenoiseIter A B T L μθ β ε τInit k)

/-- **Lemma 1 (Generation of admissible trajectories, part I)**: under schedule condition
`(C1)` ($\beta_0 = 0$) and $L \ge 1$, the terminal generated trajectory $\tau'_0$ of
Algorithm 1 satisfies $\tau'_0 = \mathcal{F}\mathcal{F}^\dagger \hat{\tau}_0 \in
\mathrm{im}(\mathcal{F})$ and hence adheres strictly to the discrete-time LTI
dynamics $x'_0(t+1) = A x'_0(t) + B u'_0(t)$ for all $t : \text{Fin } T$. -/
theorem lemma_1_admissible_trajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) {L : ℕ} (hL : 0 < L)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    let τ0 := knownDynamicsDenoiseIter A B T L μθ β ε τInit L
    τ0 ∈ admissibleSubspace A B T ∧
      ∀ t : Fin T,
        unpackState τ0.ofLp t.succ =
          Matrix.mulVec A (unpackState τ0.ofLp t.castSucc) +
            Matrix.mulVec B (unpackControl τ0.ofLp t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have hstep :
      knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) =
        behaviorProjector A B T
          (μθ (knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit k) (k + 1 - k) +
            Real.sqrt (β (k + 1 - k)) • ε (k + 1 - k)) := by
    simp [knownDynamicsDenoiseIter, knownDynamicsDenoiseStep, hβ.beta_zero,
      behaviorProjector]
  have hmem :
      knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) ∈
        admissibleSubspace A B T := by
    rw [hstep]
    exact (admissibleSubspace A B T).starProjection_apply_mem _
  exact ⟨hmem, (mem_admissibleSubspace_iff A B T _).mp hmem⟩

/-- **Lemma 1 (Generation of admissible trajectories, part II — maximum likelihood)**:
under `(C1)` ($\beta_0 = 0$) and $L \ge 1$, the terminal trajectory $\tau'_0$ of Algorithm 1
equals $\mathcal{F}\mathcal{F}^\dagger \hat{\tau}_0$ and minimizes the zero-mean expected
squared error $\mathbb{E}_w[\|\mathcal{F} z + \mathcal{F}^w w - \hat{\tau}_0\|^2]$. -/
theorem lemma_1_max_likelihood_trajectory {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) {L : ℕ} (hL : 0 < L)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m))
    (w : Ω → EuclideanSpace ℝ (NoiseSeqIdx T n))
    (hw : MemLp w 2 μ) (hmean : ∫ ω, w ω ∂μ = 0)
    (z : EuclideanSpace ℝ (ParamIdx T n m)) :
    let τ1 := knownDynamicsDenoiseIter A B T L μθ β ε τInit (L - 1)
    let τHat0 := μθ τ1 1 + Real.sqrt (β 1) • ε 1
    let τ0 := knownDynamicsDenoiseIter A B T L μθ β ε τInit L
    τ0 = behaviorCLM A B T
        ((behaviorCLM A B T).moorePenrose (isClosed_admissibleSubspace A B T) τHat0) ∧
      ∫ ω, ‖τ0 + noiseBehaviorCLM (m := m) A T (w ω) - τHat0‖ ^ 2 ∂μ ≤
        ∫ ω, ‖behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat0‖ ^ 2 ∂μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have h1 : k + 1 - k = 1 := by omega
  have hk_sub : k.succ - 1 = k := Nat.succ_sub_one k
  have hτ0 :
      knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) =
        behaviorProjector A B T
          (μθ (knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit k) 1 +
            Real.sqrt (β 1) • ε 1) := by
    simp [knownDynamicsDenoiseIter, knownDynamicsDenoiseStep, h1, hβ.beta_zero,
      behaviorProjector]
  refine ⟨?_, ?_⟩
  · simp [hτ0, behaviorCLM_apply_moorePenrose]
  · rw [hk_sub, hτ0, ← behaviorCLM_apply_moorePenrose]
    exact expected_sq_norm_sub_minimized A B T z _ w hw hmean

end EuclideanOperators

end Papers.arxiv_2504_00236
