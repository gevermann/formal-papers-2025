module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.HalfThresholding

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Optimality Theory and Fixed Point Inclusion for $\ell_{1/2}$-Regularized Huber Phase Retrieval

This module formalizes Section 4 (Optimality Theory) of `IP2025.tex` over real and complex
Euclidean spaces `EuclideanSpace 𝕜 (Fin p)` (`[RCLike 𝕜]`):

1. **Unified gradient `huberPRGrad` and Majorization–Minimization surrogate `huberPRMajorizer`**:
   the unified gradient $g(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n h'_\alpha(|\langle \mathbf{a}_i,
   \mathbf{x}\rangle|^2 - b_i)\langle \mathbf{a}_i, \mathbf{x}\rangle \mathbf{a}_i$, exact real
   Fréchet derivative `fderiv_huberPRLoss_apply`, identification with `2 • g(x)` on `ℝ` and with
   the holomorphic Riesz Wirtinger gradient `wirtingerGradHol` on `ℂ`, and the completion-of-squares
   quadratic majorizer `huberPRMajorizer` (`huberPRMajorizer_eq_quad_halfReg`).
2. **Sublevel-set compactness and local Lipschitz continuity of $g$ (Lemma 4.2,
   `\label{g-prop,g-bound,g-Lip}`)**: nonemptiness and compactness of the sublevel set
   $S = \{\mathbf{x} : F(\mathbf{x}) \le F(\mathbf{x}^0)\}$ (`isCompact_sublevelSet`), enclosure
   in the closed ball of radius $r = \frac{4}{3}(\frac{2\alpha}{n}\sum_{i=1}^n\|\mathbf{a}_i\|^2
   + 1)\sup_{\mathbf{x}\in S}\|\mathbf{x}\|$ (`sublevelSet_subset_closedBall_levelSetRadius`),
   linear growth bound (`norm_huberPRGrad_le`), and local Lipschitz constant on $B_r$
   (`norm_huberPRGrad_sub_le`).
3. **Existence and ball invariance of majorizer minimizers (Lemma 4.3, `\label{Ftau-opt}`)**:
   for any $\mathbf{y} \in S$ and $\tau \in (0, 1]$, `halfThreshVec (2 * lam * τ)
   (y - (2 * τ : 𝕜) • huberPRGrad α a b y)` minimizes $F_\tau(\cdot, \mathbf{y})$ globally and
   remains inside $B_r$ (`isGlobalMin_huberPRMajorizer_halfThreshVec`,
   `halfThreshVec_gradStep_mem_closedBall`).
4. **Majorization bound (`\label{MM-HPR}`) and Fixed Point Inclusion (Theorem 4.4,
   `\label{the1,fpe-hpr}`)**: majorization inequality
   $F(\mathbf{x}) \le F_\tau(\mathbf{x}, \mathbf{y})$ on $B_r$ for
   $\tau \in (0, \min\{1, 1/L\}]$ (`huberPRObjective_le_huberPRMajorizer`),
   existence of a global minimizer $\hat{\mathbf{x}} \in S$ (`exists_globalMin_huberPRObjective`),
   and the fixed point inclusion $\hat{x}_j \in \chi_{2\lambda\tau}((\hat{\mathbf{x}} -
   2\tau g(\hat{\mathbf{x}}))_j)$ (`mem_halfThreshSet_of_isGlobalMin_huberPRObjective`).

## Main declarations

* `Papers.«arxiv-2505.23273».huberPRGrad`
* `Papers.«arxiv-2505.23273».fderiv_huberPRLoss_apply`
* `Papers.«arxiv-2505.23273».wirtingerGradHol_huberPRLoss_eq`
* `Papers.«arxiv-2505.23273».huberPRMajorizer`
* `Papers.«arxiv-2505.23273».huberPRMajorizer_eq_quad_halfReg`
* `Papers.«arxiv-2505.23273».sublevelSet`
* `Papers.«arxiv-2505.23273».levelSetRadius`
* `Papers.«arxiv-2505.23273».isCompact_sublevelSet`
* `Papers.«arxiv-2505.23273».norm_huberPRGrad_le`
* `Papers.«arxiv-2505.23273».norm_huberPRGrad_sub_le`
* `Papers.«arxiv-2505.23273».isGlobalMin_huberPRMajorizer_halfThreshVec`
* `Papers.«arxiv-2505.23273».halfThreshVec_gradStep_mem_closedBall`
* `Papers.«arxiv-2505.23273».majorizerLipConst`
* `Papers.«arxiv-2505.23273».huberPRObjective_le_huberPRMajorizer`
* `Papers.«arxiv-2505.23273».exists_globalMin_huberPRObjective`
* `Papers.«arxiv-2505.23273».mem_halfThreshSet_of_isGlobalMin_huberPRObjective`

## Source correspondence

Anchored to `IP2025.tex` (Section 4, lines 841–1023):

* Lines 841–879: `huberPRGrad`, `fderiv_huberPRLoss_apply`, `wirtingerGradHol_huberPRLoss_eq`,
  `huberPRMajorizer`, `huberPRMajorizer_self`, `huberPRMajorizer_eq_quad_halfReg`.
* Lemma 4.2 (`\label{g-prop}`, `\label{g-bound}`, `\label{g-Lip}`, lines 882–915):
  `sublevelSet`, `levelSetRadius`, `isCompact_sublevelSet`,
  `sublevelSet_subset_closedBall_levelSetRadius`, `norm_huberPRGrad_le`, `norm_huberPRGrad_sub_le`.
* Lemma 4.3 (`\label{Ftau-opt}`, lines 919–938): `isGlobalMin_huberPRMajorizer_halfThreshVec`,
  `halfThreshVec_gradStep_mem_closedBall`.
* Theorem 4.4 (`\label{the1}`, `\label{fpe-hpr}`, `\label{MM-HPR}`, lines 944–1022):
  `majorizerLipConst`, `huberPRObjective_le_huberPRMajorizer`,
  `exists_globalMin_huberPRObjective`, `mem_halfThreshSet_of_isGlobalMin_huberPRObjective`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

namespace Papers.arxiv_2505_23273

/-! ### 1. Unified Gradient $g(\mathbf{x})$ and Majorizer $F_\tau(\mathbf{x}, \mathbf{y})$ -/

section GradientAndMajorizer

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Unified real/Wirtinger gradient
$g(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n
h'_\alpha(|\langle \mathbf{a}_i, \mathbf{x}\rangle|^2 - b_i)
\langle \mathbf{a}_i, \mathbf{x}\rangle \mathbf{a}_i$ of `huberPRLoss α a b`. -/
noncomputable def huberPRGrad {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) : EuclideanSpace 𝕜 (Fin p) :=
  (1 / (n : ℝ)) • ∑ i : Fin n,
    (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) • (⟪a i, x⟫_𝕜 • a i)

/-- Definitional unfolding of `huberPRGrad`. -/
theorem huberPRGrad_def {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRGrad α a b x =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) • (⟪a i, x⟫_𝕜 • a i) := rfl

/-- Continuity of `huberPRGrad α a b` on `EuclideanSpace 𝕜 (Fin p)`. -/
@[fun_prop]
theorem continuous_huberPRGrad {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) :
    Continuous (huberPRGrad α a b) := by
  rw [show huberPRGrad α a b = fun x ↦ (1 / (n : ℝ)) • ∑ i : Fin n,
      (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) • (⟪a i, x⟫_𝕜 • a i) from
      funext (huberPRGrad_def α a b)]
  have hi : ∀ i : Fin n, Continuous (fun x : EuclideanSpace 𝕜 (Fin p) ↦
      (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) • (⟪a i, x⟫_𝕜 • a i)) := fun i ↦ by
    have hc1 : Continuous (fun x : EuclideanSpace 𝕜 (Fin p) ↦
        (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜)) :=
      RCLike.continuous_ofReal.comp ((continuous_huberScoreDeriv α).comp
        (((continuous_const.inner continuous_id).norm.pow 2).sub continuous_const))
    have hc2 : Continuous (fun x : EuclideanSpace 𝕜 (Fin p) ↦ ⟪a i, x⟫_𝕜 • a i) := by
      fun_prop
    exact hc1.smul hc2
  fun_prop

/-- Real Fréchet derivative of a single Huber measurement term
`z ↦ huberScore α (‖⟪a_i, z⟫_𝕜‖ ^ 2 - b_i)` over any `[RCLike 𝕜]` (`0 < α`). -/
private lemma hasFDerivAt_huberScore_normSq_inner {p : ℕ} {α : ℝ} (hα : 0 < α)
    (a_i x : EuclideanSpace 𝕜 (Fin p)) (b_i : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace 𝕜 (Fin p) ↦ huberScore α (‖⟪a_i, z⟫_𝕜‖ ^ 2 - b_i))
      ((2 * huberScoreDeriv α (‖⟪a_i, x⟫_𝕜‖ ^ 2 - b_i)) •
        (RCLike.reCLM.comp ((innerSL 𝕜 (⟪a_i, x⟫_𝕜 • a_i)).restrictScalars ℝ))) x := by
  let L : EuclideanSpace 𝕜 (Fin p) →L[ℝ] 𝕜 := (innerSL 𝕜 a_i).restrictScalars ℝ
  have hL : HasFDerivAt (fun z : EuclideanSpace 𝕜 (Fin p) ↦ ⟪a_i, z⟫_𝕜) L x := L.hasFDerivAt
  have hsq : HasFDerivAt (fun w : 𝕜 ↦ ‖w‖ ^ 2 - b_i)
      ((2 : ℕ) • innerSL ℝ ⟪a_i, x⟫_𝕜) ⟪a_i, x⟫_𝕜 :=
    (hasStrictFDerivAt_norm_sq ⟪a_i, x⟫_𝕜).hasFDerivAt.sub_const b_i
  have hquad : HasFDerivAt (fun z : EuclideanSpace 𝕜 (Fin p) ↦ ‖⟪a_i, z⟫_𝕜‖ ^ 2 - b_i)
      (((2 : ℕ) • innerSL ℝ ⟪a_i, x⟫_𝕜).comp L) x := hsq.comp x hL
  have hcomp := (hasDerivAt_huberScore hα (‖⟪a_i, x⟫_𝕜‖ ^ 2 - b_i)).comp_hasFDerivAt x hquad
  refine hcomp.congr_fderiv ?_
  ext v
  simp [L, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.mul_re]
  ring

/-- Real Fréchet differentiability of `huberPRLoss α a b` (`0 < α`). -/
theorem differentiable_huberPRLoss {n p : ℕ} {α : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) :
    Differentiable ℝ (huberPRLoss α a b) := fun x ↦ by
  rw [show huberPRLoss α a b = fun z ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (‖⟪a i, z⟫_𝕜‖ ^ 2 - b i) from
      funext (huberPRLoss_def α a b)]
  refine DifferentiableAt.const_mul ?_ (1 / (n : ℝ))
  exact DifferentiableAt.fun_sum fun i _ ↦
    (hasFDerivAt_huberScore_normSq_inner hα (a i) x (b i)).differentiableAt

/-- Exact real directional derivative of `huberPRLoss α a b` (`0 < α`) for all `[RCLike 𝕜]`:
`fderiv ℝ (huberPRLoss α a b) x v = 2 * RCLike.re ⟪huberPRGrad α a b x, v⟫_𝕜`. -/
theorem fderiv_huberPRLoss_apply {n p : ℕ} {α : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x v : EuclideanSpace 𝕜 (Fin p)) :
    fderiv ℝ (huberPRLoss α a b) x v = 2 * RCLike.re ⟪huberPRGrad α a b x, v⟫_𝕜 := by
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace 𝕜 (Fin p) ↦ ∑ i : Fin n, huberScore α (‖⟪a i, z⟫_𝕜‖ ^ 2 - b i))
      (∑ i : Fin n, (2 * huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)) •
        (RCLike.reCLM.comp ((innerSL 𝕜 (⟪a i, x⟫_𝕜 • a i)).restrictScalars ℝ))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_huberScore_normSq_inner hα (a i) x (b i)
  have hloss : HasFDerivAt (huberPRLoss α a b)
      ((1 / (n : ℝ)) • ∑ i : Fin n, (2 * huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)) •
        (RCLike.reCLM.comp ((innerSL 𝕜 (⟪a i, x⟫_𝕜 • a i)).restrictScalars ℝ))) x := by
    rw [show huberPRLoss α a b = fun z ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (‖⟪a i, z⟫_𝕜‖ ^ 2 - b i) from
        funext (huberPRLoss_def α a b)]
    exact hsum.const_mul (1 / (n : ℝ))
  rw [hloss.fderiv, smul_apply, sum_apply, smul_eq_mul]
  rw [huberPRGrad_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, sum_inner, map_sum]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, RCLike.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.re_ofReal_mul]
  ring

/-- Real-variable specialization (`𝕜 = ℝ`): `fderiv ℝ (huberPRLoss α a b) x v =
⟪(2 : ℝ) • huberPRGrad α a b x, v⟫_ℝ`. -/
theorem fderiv_huberPRLoss_real_apply {n p : ℕ} {α : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x v : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (huberPRLoss α a b) x v = ⟪(2 : ℝ) • huberPRGrad α a b x, v⟫_ℝ := by
  rw [fderiv_huberPRLoss_apply hα, RCLike.re_to_real, inner_smul_left, conj_trivial]

/-- Complex-variable specialization (`𝕜 = ℂ`): the holomorphic Riesz Wirtinger gradient
`wirtingerGradHol (huberPRLoss α a b) x` equals `huberPRGrad α a b x`. -/
theorem wirtingerGradHol_huberPRLoss_eq {n p : ℕ} {α : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin p)) :
    wirtingerGradHol (huberPRLoss α a b) x = huberPRGrad α a b x :=
  wirtingerGradHol_eq_of_fderiv ((differentiable_huberPRLoss hα a b) x)
    (fun v ↦ fderiv_huberPRLoss_apply hα a b x v)

/-- **Source Erratum Counterexample (`IP2025.tex` lines 865 & 869)**: replacing $\mathbf{a}_i$ by
$\overline{\mathbf{a}_i}$ in $g(\mathbf{x})$ produces the wrong sign on complex inputs: for
$n = p = 1$, $\alpha = 10$, $b_1 = 0$, $\mathbf{a}_1 = (\mathrm{i})$, $\mathbf{x} = (1)$, and
$\mathbf{v} = (1)$, the true directional derivative is $2$ whereas the conjugated formula gives
$-2$. -/
theorem not_huberPRGrad_conj_fderiv :
    ∃ (α : ℝ) (a : Fin 1 → EuclideanSpace ℂ (Fin 1)) (b : Fin 1 → ℝ)
      (x v : EuclideanSpace ℂ (Fin 1)),
      0 < α ∧
      let g_conj : EuclideanSpace ℂ (Fin 1) :=
        (1 / (1 : ℝ)) • ∑ i : Fin 1,
          (huberScoreDeriv α (‖⟪a i, x⟫_ℂ‖ ^ 2 - b i) : ℂ) •
            (⟪a i, x⟫_ℂ • conjVec (a i))
      fderiv ℝ (huberPRLoss α a b) x v ≠ 2 * Complex.re ⟪g_conj, v⟫_ℂ := by
  let a : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ Complex.I
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  refine ⟨10, a, b, x, v, by norm_num, ?_⟩
  dsimp only
  rw [fderiv_huberPRLoss_apply (by norm_num : (0 : ℝ) < 10)]
  have hinner_ax : ⟪a 0, x⟫_ℂ = -Complex.I := by
    simp [a, x, PiLp.inner_apply]
  have hnorm_ax : ‖⟪a 0, x⟫_ℂ‖ ^ 2 - b 0 = 1 := by
    rw [hinner_ax]
    simp [b]
  have hderiv : huberScoreDeriv 10 (‖⟪a 0, x⟫_ℂ‖ ^ 2 - b 0) = 1 := by
    rw [hnorm_ax]
    exact huberScoreDeriv_of_abs_le (by norm_num)
  have hg1 : Complex.re ⟪huberPRGrad 10 a b x, v⟫_ℂ = 1 := by
    rw [huberPRGrad_def]
    simp [hinner_ax, a, v, PiLp.inner_apply, b]
  have hg2 : Complex.re ⟪(1 / (1 : ℝ)) • ∑ i : Fin 1,
      (huberScoreDeriv 10 (‖⟪a i, x⟫_ℂ‖ ^ 2 - b i) : ℂ) •
        (⟪a i, x⟫_ℂ • conjVec (a i)), v⟫_ℂ = -1 := by
    simp [hinner_ax, a, v, conjVec_apply, PiLp.inner_apply, b]
  change 2 * Complex.re ⟪huberPRGrad 10 a b x, v⟫_ℂ ≠ _
  rw [hg1, hg2]
  norm_num

/-- Surrogate Majorization–Minimization objective
$F_\tau(\mathbf{x}, \mathbf{y}) := f(\mathbf{y}) +
2\mathcal{R}(\langle g(\mathbf{y}), \mathbf{x} - \mathbf{y}\rangle) +
\frac{1}{2\tau}\|\mathbf{x} - \mathbf{y}\|^2 + \lambda\|\mathbf{x}\|_{1/2}^{1/2}$. -/
noncomputable def huberPRMajorizer {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (τ : ℝ) (x y : EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  huberPRLoss α a b y + 2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜 +
    (1 / (2 * τ)) * ‖x - y‖ ^ 2 + lam * halfNormPow x

/-- Definitional unfolding of `huberPRMajorizer`. -/
theorem huberPRMajorizer_def {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (τ : ℝ) (x y : EuclideanSpace 𝕜 (Fin p)) :
    huberPRMajorizer α lam a b τ x y =
      huberPRLoss α a b y + 2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜 +
        (1 / (2 * τ)) * ‖x - y‖ ^ 2 + lam * halfNormPow x := rfl

/-- Diagonal agreement $F_\tau(\mathbf{x}, \mathbf{x}) = F(\mathbf{x})$. -/
@[simp]
theorem huberPRMajorizer_self {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (τ : ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRMajorizer α lam a b τ x x = huberPRObjective α lam a b x := by
  simp [huberPRMajorizer_def, huberPRObjective_def]

/-- Completion-of-squares identity (`IP2025.tex` line 928 & line 1019): for `τ ≠ 0`,
`F_τ(x, y)` rewrites in terms of `‖x - (y - 2τ g(y))‖ ^ 2 + (2λτ) halfNormPow x`. -/
theorem huberPRMajorizer_eq_quad_halfReg {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (x y : EuclideanSpace 𝕜 (Fin p)) :
    huberPRMajorizer α lam a b τ x y =
      huberPRLoss α a b y +
        (1 / (2 * τ)) * (‖x - (y - (2 * τ : 𝕜) • huberPRGrad α a b y)‖ ^ 2 +
          (2 * lam * τ) * halfNormPow x) -
        2 * τ * ‖huberPRGrad α a b y‖ ^ 2 := by
  set g : EuclideanSpace 𝕜 (Fin p) := huberPRGrad α a b y
  set u : EuclideanSpace 𝕜 (Fin p) := x - y
  have hdiff : x - (y - (2 * τ : 𝕜) • g) = u + (2 * τ : 𝕜) • g := by
    dsimp [u]
    abel
  have hnorm_expand :
      ‖u + (2 * τ : 𝕜) • g‖ ^ 2 =
        ‖u‖ ^ 2 + 4 * τ * RCLike.re ⟪g, u⟫_𝕜 + 4 * τ ^ 2 * ‖g‖ ^ 2 := by
    have hcast : (2 * τ : 𝕜) = ((2 * τ : ℝ) : 𝕜) := by push_cast; rfl
    rw [norm_add_sq (𝕜 := 𝕜), norm_smul, hcast, RCLike.norm_ofReal,
      mul_pow, sq_abs, inner_smul_right, RCLike.re_ofReal_mul]
    have hsymm : RCLike.re ⟪u, g⟫_𝕜 = RCLike.re ⟪g, u⟫_𝕜 := by
      rw [← inner_conj_symm g u, RCLike.conj_re]
    rw [hsymm]
    ring
  rw [huberPRMajorizer_def, hdiff, hnorm_expand]
  dsimp [u, g]
  field_simp [hτ]
  ring

end GradientAndMajorizer

/-! ### 2. Level Set Compactness and Local Lipschitz Continuity (Lemma 4.2) -/

section LevelSetAndLipschitz

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Sublevel set $S = \{\mathbf{x} \in \mathbb{H}^p : F(\mathbf{x}) \le F(\mathbf{x}^0)\}$. -/
def sublevelSet {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) : Set (EuclideanSpace 𝕜 (Fin p)) :=
  {x : EuclideanSpace 𝕜 (Fin p) | huberPRObjective α lam a b x ≤ huberPRObjective α lam a b x₀}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    sublevelSet α lam a b x₀ =
      {x : EuclideanSpace 𝕜 (Fin p) |
        huberPRObjective α lam a b x ≤ huberPRObjective α lam a b x₀} := rfl

/-- The initial point `x₀` always lies in `sublevelSet α lam a b x₀`. -/
theorem mem_sublevelSet_self {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    x₀ ∈ sublevelSet α lam a b x₀ := by
  rw [sublevelSet_def, Set.mem_ofPred_eq]

/-- Nonemptiness of `sublevelSet α lam a b x₀`. -/
theorem sublevelSet_nonempty {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    (sublevelSet α lam a b x₀).Nonempty := ⟨x₀, mem_sublevelSet_self α lam a b x₀⟩

/-- Closedness of `sublevelSet α lam a b x₀`. -/
theorem isClosed_sublevelSet {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    IsClosed (sublevelSet α lam a b x₀) :=
  isClosed_le (continuous_huberPRObjective α lam a b) continuous_const

/-- Boundedness of `sublevelSet α lam a b x₀` when `0 ≤ α` and `0 < lam`. -/
theorem isBounded_sublevelSet {n p : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    Bornology.IsBounded (sublevelSet α lam a b x₀) := by
  set M : ℝ := max 0 (huberPRObjective α lam a b x₀ / lam)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace 𝕜 (Fin p))]
  refine ⟨M ^ 2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoerc := mul_sqrt_norm_le_huberPRObjective hα hlam.le a b x
  have hle : huberPRObjective α lam a b x ≤ huberPRObjective α lam a b x₀ := hx
  have hsqrt : Real.sqrt ‖x‖ ≤ M := by
    have hdiv : Real.sqrt ‖x‖ ≤ huberPRObjective α lam a b x₀ / lam :=
      (le_div_iff₀' hlam).2 (hcoerc.trans hle)
    exact hdiv.trans (le_max_right _ _)
  have hsq : Real.sqrt ‖x‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (le_max_left _ _)])
  rwa [Real.sq_sqrt (norm_nonneg x)] at hsq

/-- **Lemma 4.2 (`\label{g-prop}`, part 1)**: `sublevelSet α lam a b x₀` is compact when
`0 ≤ α` and `0 < lam`. -/
theorem isCompact_sublevelSet {n p : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    IsCompact (sublevelSet α lam a b x₀) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_sublevelSet α lam a b x₀, isBounded_sublevelSet hα hlam a b x₀⟩

/-- Ball radius $r = \frac{4}{3}\bigl(\frac{2\alpha}{n}\sum_{i=1}^n\|\mathbf{a}_i\|^2 + 1\bigr)
\sup_{\mathbf{x}\in S}\|\mathbf{x}\|$ from Lemma 4.2 (`\label{g-prop}`). -/
noncomputable def levelSetRadius {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (S : Set (EuclideanSpace 𝕜 (Fin p))) : ℝ :=
  (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) *
    sSup ((fun x ↦ ‖x‖) '' S)

/-- Definitional unfolding of `levelSetRadius`. -/
theorem levelSetRadius_def {n p : ℕ} (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (S : Set (EuclideanSpace 𝕜 (Fin p))) :
    levelSetRadius α a S =
      (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) *
        sSup ((fun x ↦ ‖x‖) '' S) := rfl

/-- Nonnegativity of `levelSetRadius α a (sublevelSet α lam a b x₀)` when `0 ≤ α` and `0 < lam`. -/
theorem levelSetRadius_nonneg {n p : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    0 ≤ levelSetRadius α a (sublevelSet α lam a b x₀) := by
  rw [levelSetRadius_def]
  have hbdd : BddAbove ((fun x ↦ ‖x‖) '' sublevelSet α lam a b x₀) :=
    ((isCompact_sublevelSet hα hlam a b x₀).image continuous_norm).bddAbove
  have hsup : 0 ≤ sSup ((fun x ↦ ‖x‖) '' sublevelSet α lam a b x₀) :=
    (norm_nonneg x₀).trans (le_csSup hbdd ⟨x₀, mem_sublevelSet_self α lam a b x₀, rfl⟩)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfac : 0 ≤ (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) := by
    positivity
  exact mul_nonneg hfac hsup

/-- Enclosure $S \subseteq B_r$ (`IP2025.tex` line 953). -/
theorem sublevelSet_subset_closedBall_levelSetRadius {n p : ℕ} {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    sublevelSet α lam a b x₀ ⊆
      Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, levelSetRadius_def]
  have hbdd : BddAbove ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
    ((isCompact_sublevelSet hα hlam a b x₀).image continuous_norm).bddAbove
  have hx_sup : ‖x‖ ≤ sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hsup_nonneg : 0 ≤ sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
    (norm_nonneg x).trans hx_sup
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfac : 1 ≤ (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) := by
    have h1 : 0 ≤ (2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 := by positivity
    linarith
  calc ‖x‖ ≤ sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) := hx_sup
    _ = 1 * sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) := (one_mul _).symm
    _ ≤ (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) *
          sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
        mul_le_mul_of_nonneg_right hfac hsup_nonneg

/-- **Lemma 4.2 (`\label{g-bound}`)**: linear growth bound
`‖huberPRGrad α a b x‖ ≤ (α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖x‖` for `0 ≤ α`. -/
theorem norm_huberPRGrad_le {n p : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    ‖huberPRGrad α a b x‖ ≤ (α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖x‖ := by
  rw [huberPRGrad_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  have hsum : ‖∑ i : Fin n, (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) •
      (⟪a i, x⟫_𝕜 • a i)‖ ≤
      α * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖x‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, RCLike.norm_ofReal, norm_smul]
    have hd : |huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)| ≤ α :=
      abs_huberScoreDeriv_le hα _
    have hcs : ‖⟪a i, x⟫_𝕜‖ ≤ ‖a i‖ * ‖x‖ := norm_inner_le_norm (a i) x
    calc |huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)| * (‖⟪a i, x⟫_𝕜‖ * ‖a i‖)
        ≤ α * ((‖a i‖ * ‖x‖) * ‖a i‖) := by
          gcongr
      _ = α * (‖a i‖ ^ 2 * ‖x‖) := by ring
  calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) : 𝕜) •
        (⟪a i, x⟫_𝕜 • a i)‖
      ≤ (1 / (n : ℝ)) * (α * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖x‖ := by ring

/-- **Lemma 4.2 (`\label{g-Lip}`)**: local Lipschitz continuity of `huberPRGrad α a b` on
`Metric.closedBall 0 r` (`0 ≤ α`, `0 ≤ r`). -/
theorem norm_huberPRGrad_sub_le {n p : ℕ} {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x y : EuclideanSpace 𝕜 (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    ‖huberPRGrad α a b x - huberPRGrad α a b y‖ ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4) * ‖x - y‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [huberPRGrad_def, huberPRGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    (by positivity)
  set dx : ℝ := huberScoreDeriv α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)
  set dy : ℝ := huberScoreDeriv α (‖⟪a i, y⟫_𝕜‖ ^ 2 - b i)
  have hsplit : (dx : 𝕜) • (⟪a i, x⟫_𝕜 • a i) - (dy : 𝕜) • (⟪a i, y⟫_𝕜 • a i) =
      (dx : 𝕜) • (⟪a i, x - y⟫_𝕜 • a i) + ((dx - dy : ℝ) : 𝕜) • (⟪a i, y⟫_𝕜 • a i) := by
    rw [inner_sub_right, sub_smul, smul_sub, RCLike.ofReal_sub, sub_smul]
    abel
  have hterm1 : ‖(dx : 𝕜) • (⟪a i, x - y⟫_𝕜 • a i)‖ ≤ α * ‖a i‖ ^ 2 * ‖x - y‖ := by
    rw [norm_smul, RCLike.norm_ofReal, norm_smul]
    have hdx : |dx| ≤ α := abs_huberScoreDeriv_le hα _
    have hcs : ‖⟪a i, x - y⟫_𝕜‖ ≤ ‖a i‖ * ‖x - y‖ := norm_inner_le_norm (a i) (x - y)
    calc |dx| * (‖⟪a i, x - y⟫_𝕜‖ * ‖a i‖)
        ≤ α * ((‖a i‖ * ‖x - y‖) * ‖a i‖) := by gcongr
      _ = α * ‖a i‖ ^ 2 * ‖x - y‖ := by ring
  have hterm2 : ‖((dx - dy : ℝ) : 𝕜) • (⟪a i, y⟫_𝕜 • a i)‖ ≤
      2 * r ^ 2 * ‖a i‖ ^ 4 * ‖x - y‖ := by
    rw [norm_smul, RCLike.norm_ofReal, norm_smul]
    have hlip_d : |dx - dy| ≤ |‖⟪a i, x⟫_𝕜‖ ^ 2 - ‖⟪a i, y⟫_𝕜‖ ^ 2| := by
      have h1 := abs_huberScoreDeriv_sub_le hα (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) (‖⟪a i, y⟫_𝕜‖ ^ 2 - b i)
      simpa [dx, dy] using h1
    have hsq_diff : |‖⟪a i, x⟫_𝕜‖ ^ 2 - ‖⟪a i, y⟫_𝕜‖ ^ 2| ≤
        (‖a i‖ * ‖x - y‖) * (2 * r * ‖a i‖) := by
      have hfact : ‖⟪a i, x⟫_𝕜‖ ^ 2 - ‖⟪a i, y⟫_𝕜‖ ^ 2 =
          (‖⟪a i, x⟫_𝕜‖ - ‖⟪a i, y⟫_𝕜‖) * (‖⟪a i, x⟫_𝕜‖ + ‖⟪a i, y⟫_𝕜‖) := by ring
      rw [hfact, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsub1 : |‖⟪a i, x⟫_𝕜‖ - ‖⟪a i, y⟫_𝕜‖| ≤ ‖a i‖ * ‖x - y‖ := by
        calc |‖⟪a i, x⟫_𝕜‖ - ‖⟪a i, y⟫_𝕜‖| ≤ ‖⟪a i, x⟫_𝕜 - ⟪a i, y⟫_𝕜‖ :=
              abs_norm_sub_norm_le _ _
          _ = ‖⟪a i, x - y⟫_𝕜‖ := by rw [inner_sub_right]
          _ ≤ ‖a i‖ * ‖x - y‖ := norm_inner_le_norm (a i) (x - y)
      have hadd1 : ‖⟪a i, x⟫_𝕜‖ + ‖⟪a i, y⟫_𝕜‖ ≤ 2 * r * ‖a i‖ := by
        have hx1 : ‖⟪a i, x⟫_𝕜‖ ≤ ‖a i‖ * r :=
          (norm_inner_le_norm (a i) x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
        have hy1 : ‖⟪a i, y⟫_𝕜‖ ≤ ‖a i‖ * r :=
          (norm_inner_le_norm (a i) y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        linarith
      exact mul_le_mul hsub1 hadd1 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have hy_bound : ‖⟪a i, y⟫_𝕜‖ * ‖a i‖ ≤ r * ‖a i‖ ^ 2 := by
      have hy1 : ‖⟪a i, y⟫_𝕜‖ ≤ ‖a i‖ * r :=
        (norm_inner_le_norm (a i) y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      calc ‖⟪a i, y⟫_𝕜‖ * ‖a i‖ ≤ (‖a i‖ * r) * ‖a i‖ :=
            mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)
        _ = r * ‖a i‖ ^ 2 := by ring
    calc |dx - dy| * (‖⟪a i, y⟫_𝕜‖ * ‖a i‖)
        ≤ ((‖a i‖ * ‖x - y‖) * (2 * r * ‖a i‖)) * (r * ‖a i‖ ^ 2) :=
          mul_le_mul (hlip_d.trans hsq_diff) hy_bound (by positivity) (by positivity)
      _ = 2 * r ^ 2 * ‖a i‖ ^ 4 * ‖x - y‖ := by ring
  rw [hsplit]
  calc ‖(dx : 𝕜) • (⟪a i, x - y⟫_𝕜 • a i) + ((dx - dy : ℝ) : 𝕜) • (⟪a i, y⟫_𝕜 • a i)‖
      ≤ ‖(dx : 𝕜) • (⟪a i, x - y⟫_𝕜 • a i)‖ + ‖((dx - dy : ℝ) : 𝕜) • (⟪a i, y⟫_𝕜 • a i)‖ :=
        norm_add_le _ _
    _ ≤ α * ‖a i‖ ^ 2 * ‖x - y‖ + 2 * r ^ 2 * ‖a i‖ ^ 4 * ‖x - y‖ :=
        add_le_add hterm1 hterm2
    _ = (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4) * ‖x - y‖ := by ring

end LevelSetAndLipschitz

/-! ### 3. Majorizer Minimization and Ball Invariance (Lemma 4.3) -/

section MajorizerMinimization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Lemma 4.3 (`\label{Ftau-opt}`, part 1)**: for `0 < lam` and `0 < τ`,
`halfThreshVec (2 * lam * τ) (y - (2 * τ : 𝕜) • huberPRGrad α a b y)` is a global minimizer
of `x ↦ huberPRMajorizer α lam a b τ x y`. -/
theorem isGlobalMin_huberPRMajorizer_halfThreshVec {n p : ℕ} {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (α : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x y : EuclideanSpace 𝕜 (Fin p)) :
    huberPRMajorizer α lam a b τ
        (halfThreshVec (2 * lam * τ) (y - (2 * τ : 𝕜) • huberPRGrad α a b y)) y ≤
      huberPRMajorizer α lam a b τ x y := by
  rw [huberPRMajorizer_eq_quad_halfReg α lam a b hτ.ne',
    huberPRMajorizer_eq_quad_halfReg α lam a b hτ.ne']
  have hsub := isGlobalMin_halfReg_halfThreshVec (by positivity : 0 < 2 * lam * τ)
    (y - (2 * τ : 𝕜) • huberPRGrad α a b y) x
  have hscaled := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 / (2 * τ))
  linarith

/-- **Lemma 4.3 (`\label{Ftau-opt}`, part 2)**: for `0 ≤ α`, `0 < lam`,
`y ∈ sublevelSet α lam a b x₀`, and `τ ∈ Set.Ioc 0 1`, the majorizer minimizer
`halfThreshVec (2 * lam * τ) (y - (2 * τ : 𝕜) • huberPRGrad α a b y)` lies in
`Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀))`. -/
theorem halfThreshVec_gradStep_mem_closedBall {n p : ℕ} {α lam τ : ℝ}
    (hα : 0 ≤ α) (hlam : 0 < lam) (hτ : τ ∈ Set.Ioc 0 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ y : EuclideanSpace 𝕜 (Fin p)} (hy : y ∈ sublevelSet α lam a b x₀) :
    halfThreshVec (2 * lam * τ) (y - (2 * τ : 𝕜) • huberPRGrad α a b y) ∈
      Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) := by
  have hτ0 : 0 < τ := hτ.1
  rw [Metric.mem_closedBall, dist_zero_right, levelSetRadius_def]
  set ξ : EuclideanSpace 𝕜 (Fin p) := y - (2 * τ : 𝕜) • huberPRGrad α a b y
  have h43 : ‖halfThreshVec (2 * lam * τ) ξ‖ ≤ (4 / 3 : ℝ) * ‖ξ‖ :=
    norm_le_four_thirds_mul_of_mem_halfThreshSet (by positivity : 0 < 2 * lam * τ)
      (fun j ↦ halfThresh_mem_halfThreshSet _ (ξ j))
  have hξ_bound : ‖ξ‖ ≤ ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) * ‖y‖ := by
    have htri : ‖ξ‖ ≤ ‖y‖ + ‖(2 * τ : 𝕜) • huberPRGrad α a b y‖ := norm_sub_le _ _
    have hsmul : ‖(2 * τ : 𝕜) • huberPRGrad α a b y‖ ≤ 2 * ‖huberPRGrad α a b y‖ := by
      have hcast : (2 * τ : 𝕜) = ((2 * τ : ℝ) : 𝕜) := by push_cast; rfl
      rw [norm_smul, hcast, RCLike.norm_ofReal, abs_of_pos (by positivity : 0 < 2 * τ)]
      exact mul_le_mul_of_nonneg_right (by linarith [hτ.2]) (norm_nonneg _)
    have hg := norm_huberPRGrad_le hα a b y
    calc ‖ξ‖ ≤ ‖y‖ + 2 * ‖huberPRGrad α a b y‖ := by linarith
      _ ≤ ‖y‖ + 2 * ((α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 * ‖y‖) := by linarith
      _ = ‖y‖ + (2 * α / (n : ℝ)) * (∑ i : Fin n, ‖a i‖ ^ 2) * ‖y‖ := by
          rw [← Finset.sum_mul]; ring
      _ = ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) * ‖y‖ := by ring
  have hbdd : BddAbove ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
    ((isCompact_sublevelSet hα hlam a b x₀).image continuous_norm).bddAbove
  have hy_sup : ‖y‖ ≤ sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
    le_csSup hbdd ⟨y, hy, rfl⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfac_nonneg : 0 ≤ (4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) := by
    positivity
  calc ‖halfThreshVec (2 * lam * τ) ξ‖
      ≤ (4 / 3 : ℝ) * ‖ξ‖ := h43
    _ ≤ (4 / 3 : ℝ) * (((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hξ_bound (by norm_num)
    _ = ((4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1)) * ‖y‖ := by ring
    _ ≤ ((4 / 3 : ℝ) * ((2 * α / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 1)) *
          sSup ((fun z ↦ ‖z‖) '' sublevelSet α lam a b x₀) :=
        mul_le_mul_of_nonneg_left hy_sup hfac_nonneg

end MajorizerMinimization

/-! ### 4. Majorization Inequality (`\label{MM-HPR}`) and Fixed Point Inclusion (Theorem 4.4) -/

section FixedPointInclusion

/-- Majorization Lipschitz constant $L$ from Theorem 4.4 (`\label{the1}`):
$L = \frac{4}{n}\sum_{i=1}^n (\alpha + 2r^2\|\mathbf{a}_i\|^2)\|\mathbf{a}_i\|^2$ when
$\mathbb{H} = \mathbb{R}$, and
$L = \frac{2}{n}\sum_{i=1}^n (\alpha + 2r^2\|\mathbf{a}_i\|^2)\|\mathbf{a}_i\|^2$ when
$\mathbb{H} = \mathbb{C}$. -/
noncomputable def majorizerLipConst (𝕜 : Type*) [RCLike 𝕜] {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then
    (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2
  else
    (2 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2

/-- Definitional unfolding of `majorizerLipConst`. -/
theorem majorizerLipConst_def (𝕜 : Type*) [RCLike 𝕜] {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) :
    majorizerLipConst 𝕜 α r a =
      if (RCLike.I : 𝕜) = 0 then
        (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2
      else
        (2 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 := rfl

/-- Real specialization of `majorizerLipConst`. -/
@[simp]
theorem majorizerLipConst_real {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) :
    majorizerLipConst ℝ α r a =
      (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 := by
  simp [majorizerLipConst_def]

/-- Complex specialization of `majorizerLipConst`. -/
@[simp]
theorem majorizerLipConst_complex {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) :
    majorizerLipConst ℂ α r a =
      (2 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 := by
  simp [majorizerLipConst_def]

/-- Nonnegativity of `majorizerLipConst 𝕜 α r a` for `0 ≤ α`. -/
theorem majorizerLipConst_nonneg (𝕜 : Type*) [RCLike 𝕜] {n p : ℕ} {α : ℝ} (hα : 0 ≤ α) (r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) :
    0 ≤ majorizerLipConst 𝕜 α r a := by
  rw [majorizerLipConst_def]
  have hsum : 0 ≤ ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  split_ifs <;> positivity

/-- Segment convexity containment in `Metric.closedBall 0 r`. -/
private lemma add_smul_sub_mem_closedBall {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} {r t : ℝ}
    {x y : EuclideanSpace 𝕜 (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y + t • (x - y) ∈ Metric.closedBall 0 r := by
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace 𝕜 (Fin p)) r) :=
    convex_closedBall 0 r
  have hrew : y + t • (x - y) = (1 - t) • y + t • x := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hrew]
  exact hconv hy hx (by linarith) ht0 (by linarith)

/-- Segment Lipschitz variation bound for `huberPRGrad` along `y + t • (x - y)` in `B_r`. -/
private lemma norm_huberPRGrad_segment_sub_le {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α r t : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x y : EuclideanSpace 𝕜 (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4)) *
        (t * ‖x - y‖) := by
  have hz : y + t • (x - y) ∈ Metric.closedBall 0 r :=
    add_smul_sub_mem_closedBall hx hy ht0 ht1
  have hlip := norm_huberPRGrad_sub_le hα hr a b hz hy
  have hsub : y + t • (x - y) - y = t • (x - y) := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← Finset.sum_mul] at hlip
  exact hlip.trans_eq (by ring)

/-- Complex majorization bound (`\label{MM-HPR}` for `𝕜 = ℂ`) using the Wirtinger quadratic
descent lemma `Complex.le_add_two_re_inner_add_mul_norm_sq`. -/
private theorem huberPRObjective_le_huberPRMajorizer_complex {n p : ℕ}
    {α lam r τ : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hτ0 : 0 < τ)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (hτL : τ * majorizerLipConst ℂ α r a ≤ 1)
    {x y : EuclideanSpace ℂ (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y := by
  set Lg : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4)
  have hL_eq : majorizerLipConst ℂ α r a = 2 * Lg := by
    rw [majorizerLipConst_complex]
    dsimp [Lg]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdesc := Complex.le_add_two_re_inner_add_mul_norm_sq
    (φ := huberPRLoss α a b) (g := huberPRGrad α a b) (x := x) (y := y) (L := Lg)
    (fun t _ ↦ (differentiable_huberPRLoss hα a b) _)
    (fun t _ v ↦ fderiv_huberPRLoss_apply hα a b _ v)
    ((continuous_huberPRGrad α a b).comp (by fun_prop)).continuousOn
    (fun t ht ↦ by
      have hlip' : ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ ≤
          Lg * (t * ‖x - y‖) :=
        norm_huberPRGrad_segment_sub_le hα.le hr ht.1 ht.2 a b hx hy
      calc ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖
          ≤ Lg * (t * ‖x - y‖) := hlip'
        _ = Lg * t * ‖x - y‖ := by ring)
  have hτ_bound : Lg ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by linarith)]
    rw [hL_eq] at hτL
    linarith
  have hre : (⟪huberPRGrad α a b y, x - y⟫_ℂ).re =
      RCLike.re ⟪huberPRGrad α a b y, x - y⟫_ℂ := rfl
  rw [huberPRObjective_def, huberPRMajorizer_def]
  have hquad : Lg * ‖x - y‖ ^ 2 ≤ (1 / (2 * τ)) * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτ_bound (sq_nonneg _)
  linarith

/-- Real majorization bound (`\label{MM-HPR}` for `𝕜 = ℝ`) via the real mean value theorem
on `[y, x]`. -/
private theorem huberPRObjective_le_huberPRMajorizer_real {n p : ℕ}
    {α lam r τ : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hτ0 : 0 < τ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (hτL : τ * majorizerLipConst ℝ α r a ≤ 1)
    {x y : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y := by
  set Lg : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4)
  have hL_eq : majorizerLipConst ℝ α r a = 4 * Lg := by
    rw [majorizerLipConst_real]
    dsimp [Lg]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let φ : ℝ → ℝ := fun t ↦
    huberPRLoss α a b (y + t • (x - y)) - 2 * ⟪huberPRGrad α a b y, y + t • (x - y) - y⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ
        (2 * ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_ℝ) t := by
    intro t _
    have hγ : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hf1 : HasDerivAt (fun s : ℝ ↦ huberPRLoss α a b (y + s • (x - y)))
        (fderiv ℝ (huberPRLoss α a b) (y + t • (x - y)) (x - y)) t :=
      ((differentiable_huberPRLoss hα a b) _).hasFDerivAt.comp_hasDerivAt t hγ
    have hlin_rew : (fun s : ℝ ↦ 2 * ⟪huberPRGrad α a b y, y + s • (x - y) - y⟫_ℝ) =
        fun s : ℝ ↦ (2 * ⟪huberPRGrad α a b y, x - y⟫_ℝ) * s := by
      funext s
      have hsub : y + s • (x - y) - y = s • (x - y) := by abel
      rw [hsub, inner_smul_right]
      ring
    have hf2 : HasDerivAt (fun s : ℝ ↦ 2 * ⟪huberPRGrad α a b y, y + s • (x - y) - y⟫_ℝ)
        (2 * ⟪huberPRGrad α a b y, x - y⟫_ℝ) t := by
      rw [hlin_rew]
      simpa using (hasDerivAt_id t).const_mul (2 * ⟪huberPRGrad α a b y, x - y⟫_ℝ)
    have hsub := hf1.sub hf2
    convert hsub using 1
    rw [fderiv_huberPRLoss_apply hα, RCLike.re_to_real, inner_sub_left]
    ring
  have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖2 * ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_ℝ‖ ≤
        2 * Lg * ‖x - y‖ ^ 2 := by
    intro t ht
    have hlip' : ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ ≤
        Lg * (t * ‖x - y‖) :=
      norm_huberPRGrad_segment_sub_le hα.le hr ht.1 ht.2 a b hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_ℝ| ≤
        ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ * ‖x - y‖ :=
      abs_real_inner_le_norm _ _
    calc 2 * |⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_ℝ|
        ≤ 2 * (‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * ((Lg * (t * ‖x - y‖)) * ‖x - y‖) := by gcongr
      _ ≤ 2 * ((Lg * (1 * ‖x - y‖)) * ‖x - y‖) := by
          gcongr
          exact ht.2
      _ = 2 * Lg * ‖x - y‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ_bound
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hφ_sub : φ 1 - φ 0 =
      huberPRLoss α a b x - (huberPRLoss α a b y + 2 * ⟪huberPRGrad α a b y, x - y⟫_ℝ) := by
    dsimp [φ]
    simp only [one_smul, zero_smul, add_sub_cancel, add_zero, sub_self, inner_zero_right,
      mul_zero, sub_zero]
    ring
  rw [hφ_sub, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
  have hle_mvt := (abs_le.1 hmvt).2
  have hτ_bound : 2 * Lg ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by linarith)]
    rw [hL_eq] at hτL
    linarith
  rw [huberPRObjective_def, huberPRMajorizer_def, RCLike.re_to_real]
  have hquad : 2 * Lg * ‖x - y‖ ^ 2 ≤ (1 / (2 * τ)) * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτ_bound (sq_nonneg _)
  linarith

/-- **Majorization inequality (`\label{MM-HPR}`)**: for any `[RCLike 𝕜]`, `0 < α`, `0 ≤ r`, `0 < τ`,
`τ * ((4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) ≤ 1`, and
`x, y ∈ Metric.closedBall 0 r`,
`huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y`. -/
theorem huberPRObjective_le_huberPRMajorizer {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α lam r τ : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hτ0 : 0 < τ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (hτL : τ * ((4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) ≤ 1)
    {x y : EuclideanSpace 𝕜 (Fin p)}
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y := by
  set Lg : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4)
  have hL_eq : (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 = 4 * Lg := by
    dsimp [Lg]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let φ : ℝ → ℝ := fun t ↦
    huberPRLoss α a b (y + t • (x - y)) -
      2 * RCLike.re ⟪huberPRGrad α a b y, y + t • (x - y) - y⟫_𝕜
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ
        (2 * RCLike.re ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_𝕜)
        t := by
    intro t _
    have hγ : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hf1 : HasDerivAt (fun s : ℝ ↦ huberPRLoss α a b (y + s • (x - y)))
        (fderiv ℝ (huberPRLoss α a b) (y + t • (x - y)) (x - y)) t :=
      ((differentiable_huberPRLoss hα a b) _).hasFDerivAt.comp_hasDerivAt t hγ
    have hlin_rew :
        (fun s : ℝ ↦ 2 * RCLike.re ⟪huberPRGrad α a b y, y + s • (x - y) - y⟫_𝕜) =
          fun s : ℝ ↦ (2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜) * s := by
      funext s
      have hsub : y + s • (x - y) - y = s • (x - y) := by abel
      rw [hsub, RCLike.real_smul_eq_coe_smul (K := 𝕜) s (x - y), inner_smul_right,
        RCLike.re_ofReal_mul]
      ring
    have hf2 : HasDerivAt
        (fun s : ℝ ↦ 2 * RCLike.re ⟪huberPRGrad α a b y, y + s • (x - y) - y⟫_𝕜)
        (2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜) t := by
      rw [hlin_rew]
      simpa using (hasDerivAt_id t).const_mul (2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜)
    have hsub := hf1.sub hf2
    convert hsub using 1
    rw [fderiv_huberPRLoss_apply hα, inner_sub_left, map_sub]
    ring
  have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖2 * RCLike.re ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_𝕜‖ ≤
        2 * Lg * ‖x - y‖ ^ 2 := by
    intro t ht
    have hlip' : ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ ≤
        Lg * (t * ‖x - y‖) :=
      norm_huberPRGrad_segment_sub_le hα.le hr ht.1 ht.2 a b hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |RCLike.re ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_𝕜| ≤
        ‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ * ‖x - y‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    calc 2 * |RCLike.re ⟪huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y, x - y⟫_𝕜|
        ≤ 2 * (‖huberPRGrad α a b (y + t • (x - y)) - huberPRGrad α a b y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * ((Lg * (t * ‖x - y‖)) * ‖x - y‖) := by gcongr
      _ ≤ 2 * ((Lg * (1 * ‖x - y‖)) * ‖x - y‖) := by
          gcongr
          exact ht.2
      _ = 2 * Lg * ‖x - y‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ_bound
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hφ_sub : φ 1 - φ 0 =
      huberPRLoss α a b x -
        (huberPRLoss α a b y + 2 * RCLike.re ⟪huberPRGrad α a b y, x - y⟫_𝕜) := by
    dsimp [φ]
    simp only [one_smul, zero_smul, add_sub_cancel, add_zero, sub_self, inner_zero_right,
      map_zero, mul_zero, sub_zero]
    ring
  rw [hφ_sub, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
  have hle_mvt := (abs_le.1 hmvt).2
  have hτ_bound : 2 * Lg ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by linarith)]
    rw [hL_eq] at hτL
    linarith
  rw [huberPRObjective_def, huberPRMajorizer_def]
  have hquad : 2 * Lg * ‖x - y‖ ^ 2 ≤ (1 / (2 * τ)) * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτ_bound (sq_nonneg _)
  linarith

/-- **Theorem 4.4 (`\label{the1}`, existence)**: for `0 ≤ α` and `0 < lam`, there exists a
global minimizer `x̂ ∈ sublevelSet α lam a b x₀` of `huberPRObjective α lam a b`. -/
theorem exists_globalMin_huberPRObjective {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    ∃ x_hat ∈ sublevelSet α lam a b x₀,
      ∀ x : EuclideanSpace 𝕜 (Fin p),
        huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x := by
  obtain ⟨x_hat, hx_mem, hx_min⟩ :=
    (isCompact_sublevelSet hα hlam a b x₀).exists_isMinOn
      (sublevelSet_nonempty α lam a b x₀)
      (continuous_huberPRObjective α lam a b).continuousOn
  refine ⟨x_hat, hx_mem, fun x ↦ ?_⟩
  by_cases hxS : x ∈ sublevelSet α lam a b x₀
  · exact hx_min hxS
  · have hgt : huberPRObjective α lam a b x₀ < huberPRObjective α lam a b x := by
      simp only [sublevelSet_def, Set.mem_ofPred, not_le] at hxS
      exact hxS
    have hle : huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x₀ := hx_mem
    linarith

/-- Core fixed point inclusion deduction from the majorization property (`\label{MM-HPR}`). -/
private theorem mem_halfThreshSet_of_majorization {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α lam τ : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hτ : τ ∈ Set.Ioc 0 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ x_hat : EuclideanSpace 𝕜 (Fin p)}
    (hx_mem : x_hat ∈ sublevelSet α lam a b x₀)
    (hx_min : ∀ x : EuclideanSpace 𝕜 (Fin p),
      huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x)
    (hmm : ∀ x y : EuclideanSpace 𝕜 (Fin p),
      x ∈ Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) →
      y ∈ Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) →
      huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y) :
    ∀ j : Fin p,
      x_hat j ∈ halfThreshSet (2 * lam * τ)
        ((x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat) j) := by
  have hτ0 : 0 < τ := hτ.1
  set r : ℝ := levelSetRadius α a (sublevelSet α lam a b x₀)
  have hx_ball : x_hat ∈ Metric.closedBall 0 r :=
    sublevelSet_subset_closedBall_levelSetRadius hα hlam a b x₀ hx_mem
  set x_tilde : EuclideanSpace 𝕜 (Fin p) :=
    halfThreshVec (2 * lam * τ) (x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat)
  have htilde_ball : x_tilde ∈ Metric.closedBall 0 r :=
    halfThreshVec_gradStep_mem_closedBall hα hlam hτ a b hx_mem
  have hmaj_min : ∀ x : EuclideanSpace 𝕜 (Fin p),
      huberPRMajorizer α lam a b τ x_tilde x_hat ≤ huberPRMajorizer α lam a b τ x x_hat :=
    fun x ↦ isGlobalMin_huberPRMajorizer_halfThreshVec hlam hτ0 α a b x x_hat
  have hchain : huberPRMajorizer α lam a b τ x_hat x_hat ≤
      huberPRMajorizer α lam a b τ x_tilde x_hat := by
    have h1 : huberPRObjective α lam a b x_hat = huberPRMajorizer α lam a b τ x_hat x_hat :=
      (huberPRMajorizer_self α lam a b τ x_hat).symm
    have h2 : huberPRObjective α lam a b x_tilde ≤ huberPRMajorizer α lam a b τ x_tilde x_hat :=
      hmm x_tilde x_hat htilde_ball hx_ball
    have h3 : huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x_tilde :=
      hx_min x_tilde
    linarith
  have hx_maj_min : ∀ x : EuclideanSpace 𝕜 (Fin p),
      huberPRMajorizer α lam a b τ x_hat x_hat ≤ huberPRMajorizer α lam a b τ x x_hat :=
    fun x ↦ hchain.trans (hmaj_min x)
  rw [← isGlobalMin_halfReg_iff (by positivity : 0 < 2 * lam * τ)]
  intro w
  have hw := hx_maj_min w
  rw [huberPRMajorizer_eq_quad_halfReg α lam a b hτ0.ne',
    huberPRMajorizer_eq_quad_halfReg α lam a b hτ0.ne'] at hw
  have hscale : 0 < 1 / (2 * τ) := by positivity
  have hdiff : (1 / (2 * τ)) * (‖x_hat - (x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat)‖ ^ 2 +
      (2 * lam * τ) * halfNormPow x_hat) ≤
      (1 / (2 * τ)) * (‖w - (x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat)‖ ^ 2 +
      (2 * lam * τ) * halfNormPow w) := by linarith
  exact le_of_mul_le_mul_left hdiff hscale

/-- Shared global-minimizer fixed point inclusion deduction from a ball majorizer bound. -/
private lemma exists_globalMin_and_fixedPointInclusion_of_majorization
    {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α lam L : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p))
    (hmaj : ∀ {τ : ℝ}, 0 ≤ levelSetRadius α a (sublevelSet α lam a b x₀) →
      0 < τ → τ * L ≤ 1 →
      ∀ (x y : EuclideanSpace 𝕜 (Fin p)),
        x ∈ Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) →
        y ∈ Metric.closedBall 0 (levelSetRadius α a (sublevelSet α lam a b x₀)) →
        huberPRObjective α lam a b x ≤ huberPRMajorizer α lam a b τ x y) :
    ∃ x_hat ∈ sublevelSet α lam a b x₀,
      (∀ x : EuclideanSpace 𝕜 (Fin p),
        huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → τ * L ≤ 1 →
        ∀ j : Fin p,
          x_hat j ∈ halfThreshSet (2 * lam * τ)
            ((x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat) j) := by
  obtain ⟨x_hat, hx_mem, hx_min⟩ := exists_globalMin_huberPRObjective hα.le hlam a b x₀
  refine ⟨x_hat, hx_mem, hx_min, fun τ hτ0 hτ1 hτL ↦ ?_⟩
  have hr : 0 ≤ levelSetRadius α a (sublevelSet α lam a b x₀) :=
    levelSetRadius_nonneg hα.le hlam a b x₀
  exact mem_halfThreshSet_of_majorization hα.le hlam ⟨hτ0, hτ1⟩ a b hx_mem hx_min
    (fun x y hx hy ↦ hmaj hr hτ0 hτL x y hx hy)

/-- **Theorem 4.4 (`\label{the1,fpe-hpr}`, real case $\mathbb{H} = \mathbb{R}$)**:
existence of a global minimizer $\hat{\mathbf{x}} \in S$ satisfying the fixed point inclusion
$\hat{\mathbf{x}} \in \mathcal{H}_{2\lambda\tau}(\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}}))$
for every $\tau \in (0, \min\{1, 1/L\}]$ with $L = \mathrm{majorizerLipConst}\;\mathbb{R}$. -/
theorem exists_globalMin_and_fixedPointInclusion_real {n p : ℕ}
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ x_hat ∈ sublevelSet α lam a b x₀,
      (∀ x : EuclideanSpace ℝ (Fin p),
        huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        τ * majorizerLipConst ℝ α (levelSetRadius α a (sublevelSet α lam a b x₀)) a ≤ 1 →
        ∀ j : Fin p,
          x_hat j ∈ halfThreshSet (2 * lam * τ)
            ((x_hat - (2 * τ : ℝ) • huberPRGrad α a b x_hat) j) :=
  exists_globalMin_and_fixedPointInclusion_of_majorization hα hlam a b x₀
    fun hr hτ0 hτL _ _ hx hy ↦ huberPRObjective_le_huberPRMajorizer_real hα hr hτ0 a b hτL hx hy

/-- **Theorem 4.4 (`\label{the1,fpe-hpr}`, complex case $\mathbb{H} = \mathbb{C}$)**:
existence of a global minimizer $\hat{\mathbf{x}} \in S$ satisfying the fixed point inclusion
$\hat{\mathbf{x}} \in \mathcal{H}_{2\lambda\tau}(\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}}))$
for every $\tau \in (0, \min\{1, 1/L\}]$ with $L = \mathrm{majorizerLipConst}\;\mathbb{C}$. -/
theorem exists_globalMin_and_fixedPointInclusion_complex {n p : ℕ}
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℂ (Fin p)) :
    ∃ x_hat ∈ sublevelSet α lam a b x₀,
      (∀ x : EuclideanSpace ℂ (Fin p),
        huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        τ * majorizerLipConst ℂ α (levelSetRadius α a (sublevelSet α lam a b x₀)) a ≤ 1 →
        ∀ j : Fin p,
          x_hat j ∈ halfThreshSet (2 * lam * τ)
            ((x_hat - (2 * τ : ℂ) • huberPRGrad α a b x_hat) j) :=
  exists_globalMin_and_fixedPointInclusion_of_majorization hα hlam a b x₀
    fun hr hτ0 hτL _ _ hx hy ↦ huberPRObjective_le_huberPRMajorizer_complex hα hr hτ0 a b hτL hx hy

/-- **Theorem 4.4 (`\label{the1,fpe-hpr}`, general `[RCLike 𝕜]` form)**:
existence of a global minimizer $\hat{\mathbf{x}} \in S$ satisfying the fixed point inclusion
$\hat{\mathbf{x}} \in \mathcal{H}_{2\lambda\tau}(\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}}))$
for every $\tau \in (0, 1]$ with
$\tau \cdot \frac{4}{n}\sum_{i=1}^n (\alpha + 2r^2\|\mathbf{a}_i\|^2)\|\mathbf{a}_i\|^2 \le 1$. -/
theorem exists_globalMin_and_fixedPointInclusion {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    ∃ x_hat ∈ sublevelSet α lam a b x₀,
      (∀ x : EuclideanSpace 𝕜 (Fin p),
        huberPRObjective α lam a b x_hat ≤ huberPRObjective α lam a b x) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        τ * ((4 / (n : ℝ)) * ∑ i : Fin n,
          (α + 2 * levelSetRadius α a (sublevelSet α lam a b x₀) ^ 2 * ‖a i‖ ^ 2) *
            ‖a i‖ ^ 2) ≤ 1 →
        ∀ j : Fin p,
          x_hat j ∈ halfThreshSet (2 * lam * τ)
            ((x_hat - (2 * τ : 𝕜) • huberPRGrad α a b x_hat) j) :=
  exists_globalMin_and_fixedPointInclusion_of_majorization hα hlam a b x₀
    fun hr hτ0 hτL _ _ hx hy ↦ huberPRObjective_le_huberPRMajorizer hα hr hτ0 a b hτL hx hy

/-- **Erratum (`IP2025.tex`, lines 947 and 1062)**: omitting the factor of `2` in the thresholding
parameter (`λτ` instead of `2λτ`) falsifies both the fixed-point inclusion of `Theorem 4.4` and the
fixed-point invariance of `Algorithm 1` on a global minimizer. For `n = p = 1`, `α = 10`,
`lam = 1 / 4`, `a₀ = ![1]`, and `b₀ = 17 / 16`, the unique global minimizer magnitudes satisfy
`|x_hat 0| = 1` (with `x₀ = ![1]` globally optimal), yet for every `τ ∈ (0, 1]`,
`x_hat 0 ∉ halfThreshSet (lam * τ) ((x_hat - (2 * τ) • huberPRGrad α a b x_hat) 0)` and
`halfThreshVec (lam * τ) (x_hat - (2 * τ) • huberPRGrad α a b x_hat) ≠ x_hat`. -/
theorem not_printed_fixedPointInclusion_without_two :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ 17 / 16
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    (∀ x : EuclideanSpace ℝ (Fin 1),
      huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x₀ ≤
        huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x) ∧
    (∀ x_hat : EuclideanSpace ℝ (Fin 1),
      (∀ x : EuclideanSpace ℝ (Fin 1),
        huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x_hat ≤
          huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x) →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        x_hat 0 ∉ halfThreshSet ((1 / 4 : ℝ) * τ)
          ((x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) 0) ∧
        halfThreshVec ((1 / 4 : ℝ) * τ)
          (x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) ≠ x_hat) := by
  intro a b x₀
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪a 0, x⟫_ℝ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [a, RCLike.inner_apply, conj_trivial]
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x =
        huberScore (10 : ℝ) ((x 0) ^ 2 - 17 / 16) +
          (1 / 4 : ℝ) * Real.sqrt |x 0| := fun x ↦ by
    simp only [huberPRObjective_def, huberPRLoss_def, halfNormPow_def, Fin.sum_univ_one,
      Nat.cast_one, one_div, inv_one, one_mul, hinner x, Real.norm_eq_abs, sq_abs, b]
  have hx₀_val : huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x₀ = 129 / 512 := by
    rw [hobj_eq]
    have hx0 : x₀ 0 = 1 := rfl
    rw [hx0, huberScore_of_abs_le (by norm_num)]
    norm_num
  have hglobal_x₀ : ∀ x : EuclideanSpace ℝ (Fin 1),
      huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x₀ ≤
        huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x := by
    intro x
    rw [hx₀_val, hobj_eq]
    set s : ℝ := Real.sqrt |x 0|
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs4 : s ^ 4 = (x 0) ^ 2 := by
      have h1 : s ^ 2 = |x 0| := Real.sq_sqrt (abs_nonneg _)
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = |x 0| ^ 2 := by rw [h1]
        _ = (x 0) ^ 2 := sq_abs _
    rw [← hs4]
    by_cases hquad : |s ^ 4 - 17 / 16| ≤ 10
    · rw [huberScore_of_abs_le hquad]
      have hpoly : (s ^ 4 - 17 / 16) ^ 2 / 2 + (1 / 4 : ℝ) * s - 129 / 512 =
          (1 / 512 : ℝ) * (s - 1) ^ 2 *
            (256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
              736 * s ^ 2 + 448 * s + 160) := by ring
      have hq_pos : 0 ≤ 256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
          736 * s ^ 2 + 448 * s + 160 := by positivity
      linarith [mul_nonneg
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 512) (sq_nonneg (s - 1))) hq_pos]
    · have hgt : 10 < |s ^ 4 - 17 / 16| := lt_of_not_ge hquad
      have hnonneg_lb : -(17 / 16 : ℝ) ≤ s ^ 4 - 17 / 16 := by
        linarith [pow_nonneg hs0 4]
      have hlin : 10 < s ^ 4 - 17 / 16 := (lt_abs.1 hgt).resolve_right (by linarith)
      rw [huberScore_of_lt_abs hgt, abs_of_pos (by linarith)]
      linarith
  refine ⟨hglobal_x₀, fun x_hat hx_min τ hτ0 hτ1 ↦ ?_⟩
  have hval_eq : huberPRObjective (10 : ℝ) (1 / 4 : ℝ) a b x_hat = 129 / 512 :=
    le_antisymm (hx_min x₀ |>.trans_eq hx₀_val) (hx₀_val ▸ hglobal_x₀ x_hat)
  rw [hobj_eq] at hval_eq
  set s : ℝ := Real.sqrt |x_hat 0|
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : s ^ 4 = (x_hat 0) ^ 2 := by
    have h1 : s ^ 2 = |x_hat 0| := Real.sq_sqrt (abs_nonneg _)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = |x_hat 0| ^ 2 := by rw [h1]
      _ = (x_hat 0) ^ 2 := sq_abs _
  rw [← hs4] at hval_eq
  have hquad : |s ^ 4 - 17 / 16| ≤ 10 := by
    by_contra hnot
    have hgt : 10 < |s ^ 4 - 17 / 16| := lt_of_not_ge hnot
    have hnonneg_lb : -(17 / 16 : ℝ) ≤ s ^ 4 - 17 / 16 := by linarith [pow_nonneg hs0 4]
    have hlin : 10 < s ^ 4 - 17 / 16 := (lt_abs.1 hgt).resolve_right (by linarith)
    rw [huberScore_of_lt_abs hgt, abs_of_pos (by linarith)] at hval_eq
    linarith
  rw [huberScore_of_abs_le hquad] at hval_eq
  have hpoly : (s ^ 4 - 17 / 16) ^ 2 / 2 + (1 / 4 : ℝ) * s - 129 / 512 =
      (1 / 512 : ℝ) * (s - 1) ^ 2 *
        (256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
          736 * s ^ 2 + 448 * s + 160) := by ring
  have hq_ge : 160 ≤ 256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
      736 * s ^ 2 + 448 * s + 160 := by
    have : 0 ≤ 256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
        736 * s ^ 2 + 448 * s := by positivity
    linarith
  have hprod0 : (s - 1) ^ 2 * (256 * s ^ 6 + 512 * s ^ 5 + 768 * s ^ 4 + 1024 * s ^ 3 +
      736 * s ^ 2 + 448 * s + 160) = 0 := by linarith
  have hs_eq1 : s = 1 :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hprod0).resolve_right (by linarith)))
  have hsq_eq1 : (x_hat 0) ^ 2 = 1 := by rw [← hs4, hs_eq1, one_pow]
  have hgrad0 : huberPRGrad (10 : ℝ) a b x_hat 0 = -(x_hat 0 / 16) := by
    rw [huberPRGrad_def, Fin.sum_univ_one]
    simp only [Nat.cast_one, one_div, inv_one, one_mul, hinner x_hat, Real.norm_eq_abs, sq_abs,
      hsq_eq1, b, PiLp.smul_apply, smul_eq_mul, a, RCLike.ofReal_real_eq_id, id_eq]
    rw [huberScoreDeriv_of_abs_le (by norm_num)]
    ring
  have harg0 : ((x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) 0) =
      x_hat 0 * (1 + τ / 8) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad0]
    ring
  have hnot_mem : x_hat 0 ∉ halfThreshSet ((1 / 4 : ℝ) * τ)
      ((x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) 0) := by
    intro hmem
    rw [harg0, ← isGlobalMin_scalar_halfReg_iff (by positivity : 0 < (1 / 4 : ℝ) * τ)] at hmem
    have hcomp := hmem (x_hat 0 * (1 + τ / 64) ^ 2)
    have hnorm_hat : ‖x_hat 0‖ = 1 := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq_eq1, Real.sqrt_one]
    have hnorm_alt : ‖x_hat 0 * (1 + τ / 64) ^ 2‖ = (1 + τ / 64) ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (x_hat 0), hnorm_hat, one_mul,
        abs_of_nonneg (by positivity)]
    have hsqrt_alt : Real.sqrt ‖x_hat 0 * (1 + τ / 64) ^ 2‖ = 1 + τ / 64 := by
      rw [hnorm_alt, Real.sqrt_sq (by linarith)]
    have hdiff_hat : ‖x_hat 0 - x_hat 0 * (1 + τ / 8)‖ ^ 2 = (τ / 8) ^ 2 := by
      rw [show x_hat 0 - x_hat 0 * (1 + τ / 8) = x_hat 0 * (-(τ / 8)) by ring, Real.norm_eq_abs,
        abs_mul, ← Real.norm_eq_abs (x_hat 0), hnorm_hat, one_mul, abs_neg,
        abs_of_pos (by positivity)]
    have hdiff_alt : ‖x_hat 0 * (1 + τ / 64) ^ 2 - x_hat 0 * (1 + τ / 8)‖ ^ 2 =
        ((1 + τ / 64) ^ 2 - (1 + τ / 8)) ^ 2 := by
      rw [show x_hat 0 * (1 + τ / 64) ^ 2 - x_hat 0 * (1 + τ / 8) =
          x_hat 0 * ((1 + τ / 64) ^ 2 - (1 + τ / 8)) by ring,
        Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (x_hat 0), hnorm_hat, one_mul, sq_abs]
    rw [hdiff_hat, hnorm_hat, Real.sqrt_one, hdiff_alt, hsqrt_alt] at hcomp
    have hgap :
        ((τ / 8) ^ 2 + (1 / 4 : ℝ) * τ * 1) -
          (((1 + τ / 64) ^ 2 - (1 + τ / 8)) ^ 2 + (1 / 4 : ℝ) * τ * (1 + τ / 64)) =
          τ ^ 2 * (49152 + 768 * τ - τ ^ 2) / 16777216 := by ring
    have hpoly_pos : 0 < τ ^ 2 * (49152 + 768 * τ - τ ^ 2) / 16777216 := by
      have hquad_pos : 0 < 49152 + 768 * τ - τ ^ 2 := by nlinarith
      exact div_pos (mul_pos (sq_pos_of_pos hτ0) hquad_pos) (by norm_num)
    linarith
  refine ⟨hnot_mem, fun heq ↦ hnot_mem ?_⟩
  have hmem := halfThresh_mem_halfThreshSet ((1 / 4 : ℝ) * τ)
    ((x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) 0)
  have hcoord : halfThresh ((1 / 4 : ℝ) * τ)
      ((x_hat - (2 * τ : ℝ) • huberPRGrad (10 : ℝ) a b x_hat) 0) = x_hat 0 := by
    simpa only [halfThreshVec_apply] using congrFun (congrArg WithLp.ofLp heq) 0
  rwa [← hcoord]

end FixedPointInclusion

end Papers.arxiv_2505_23273
