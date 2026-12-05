module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Daniel Walter, Max von
   Danwitz, Alexander Popp, "Sparse Source Identification in Transient Advection-Diffusion
   Problems with a Primal-Dual-Active-Point Strategy", arXiv:2511.02552,
   https://arxiv.org/abs/2511.02552v2, DOI: https://doi.org/10.1016/j.cma.2026.118854. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Contaminant Source Models and Quadratic Source-Space Regularization

Formalization in Lean with standard axioms of the three contaminant release models
($\mathcal{S}^1$, $\mathcal{S}^2$, $\mathcal{S}^3$), the elliptic Green-operator dual identity, and
the Hilbert-space quadratic source-space regularization problem ($\mathcal{P}_D$) from Marco
Mattuschka, Daniel Walter, Max von Danwitz, and Alexander Popp, *Sparse Source Identification in
Transient Advection-Diffusion Problems with a Primal-Dual-Active-Point Strategy*
(`arXiv:2511.02552v2`).

## Main declarations

- **Model 1 — Radial basis function source $\mathcal{S}^1$**:
  `AdvectionDiffusion.rbfSource`, `AdvectionDiffusion.rbfSource_symm`,
  `AdvectionDiffusion.rbfSource_pos`, `AdvectionDiffusion.rbfSource_le_half`,
  `AdvectionDiffusion.rbfSource_self`, `AdvectionDiffusion.continuous_rbfSource`,
  `AdvectionDiffusion.rbfSource_le_rbfSource_of_norm_sub_le`,
  `AdvectionDiffusion.rbfSource_eq_inv_of_norm_sub_eq`, `AdvectionDiffusion.rbfKernelCMap`.
- **Model 2 — Elliptic Robin PDE source $\mathcal{S}^2$ and Green integral operator**:
  `AdvectionDiffusion.robinEllipticBilin`, `AdvectionDiffusion.robinEllipticBilin_symm`,
  `AdvectionDiffusion.abs_robinEllipticBilin_le`, `AdvectionDiffusion.norm_robinEllipticBilin_le`,
  `AdvectionDiffusion.isCoercive_robinEllipticBilin`, `AdvectionDiffusion.robinEllipticEquiv`,
  `AdvectionDiffusion.existsUnique_robinEllipticBilin_eq`,
  `AdvectionDiffusion.integral_robinElliptic_ibp_Icc`, `AdvectionDiffusion.ellipticGreenInv`,
  `AdvectionDiffusion.norm_ellipticGreenInv_le`,
  `AdvectionDiffusion.integral_dirac_ellipticGreenInv`,
  `AdvectionDiffusion.integral_symmKernel_eq_ellipticGreenInv`,
  `AdvectionDiffusion.integral_ellipticGreenInv_mul_eq`.
- **Model 3 — Dirac point source $\mathcal{S}^3$**:
  `AdvectionDiffusion.diracSource`, `AdvectionDiffusion.diracSource_mass`,
  `AdvectionDiffusion.integral_diracSource`,
  `AdvectionDiffusion.integral_diracSource_of_measurableSingleton`,
  `AdvectionDiffusion.integral_sum_smul_diracSource`.
- **Quadratic regularization in source space ($\mathcal{P}_D$)**:
  `AdvectionDiffusion.quadSourcePenalty`, `AdvectionDiffusion.quadSourceObjective`,
  `AdvectionDiffusion.quadSourceHessian`, `AdvectionDiffusion.quadSourceRhs`,
  `AdvectionDiffusion.quadSourceHessian_of_isSelfAdjoint`,
  `AdvectionDiffusion.quadSourceRhs_of_isSelfAdjoint`,
  `AdvectionDiffusion.isSelfAdjoint_quadSourceHessian`,
  `AdvectionDiffusion.quadSourceObjective_sub_eq`,
  `AdvectionDiffusion.hasFDerivAt_quadSourceObjective`,
  `AdvectionDiffusion.isMinOn_quadSourceObjective_iff`,
  `AdvectionDiffusion.quadSourceHessianEquiv`,
  `AdvectionDiffusion.existsUnique_isMinOn_quadSourceObjective`,
  `AdvectionDiffusion.witness_quadSourceOptimality_ne_unstarred`,
  `AdvectionDiffusion.witness_quadSourceObjective_lp_Ioo`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.02552v2`):

- `\label{sec:shapeFunctions}`, `\label{eq:gauss_blob}` (Section 2.3, lines 335–343):
  `AdvectionDiffusion.rbfSource`, `AdvectionDiffusion.rbfKernelCMap`, and their symmetry, range,
  continuity, and radial profile properties.
- `\label{eq:elliptic_initial}` (Section 2.3, lines 344–354) and Section 5.3.2 Equation (14)
  (lines 761–770): `AdvectionDiffusion.robinEllipticBilin`, `AdvectionDiffusion.robinEllipticEquiv`,
  `AdvectionDiffusion.integral_robinElliptic_ibp_Icc`, `AdvectionDiffusion.ellipticGreenInv`,
  `AdvectionDiffusion.integral_dirac_ellipticGreenInv`, and
  `AdvectionDiffusion.integral_ellipticGreenInv_mul_eq`.
- `\label{eq:s3}` (Section 2.3, lines 355–361) and Section 5.3.3 (lines 787–789):
  `AdvectionDiffusion.diracSource`, `AdvectionDiffusion.integral_diracSource`, and
  `AdvectionDiffusion.integral_sum_smul_diracSource`.
- `\label{subsec:Ltworeg}`, `\label{eq:regObjective}` (Section 2.4, lines 371–378):
  `AdvectionDiffusion.quadSourcePenalty`, `AdvectionDiffusion.quadSourceObjective`,
  `AdvectionDiffusion.quadSourceHessian`, `AdvectionDiffusion.quadSourceRhs`,
  `AdvectionDiffusion.isMinOn_quadSourceObjective_iff`,
  `AdvectionDiffusion.quadSourceHessianEquiv`,
  `AdvectionDiffusion.existsUnique_isMinOn_quadSourceObjective`, and
  `AdvectionDiffusion.witness_quadSourceObjective_lp_Ioo`.

## Formalization Notes

- **Section 2.4, line 377 (`arXiv:2511.02552v2`) — missing adjoint symbol on $\mathcal{F}$ in the
  closed-form MAP / $L^2$-regularized normal equation**: Line 377 writes
  $\bar{m} = \mathcal{H}^{-1}((1/\sigma^2)\mathcal{F}\,\bm{d} + \mathcal{A}^2 m_{\mathrm{prior}})$
  adjacent to $\mathcal{H} = (1/\sigma^2)\mathcal{F}^*\mathcal{F} + \mathcal{A}^2$. Because
  $\mathcal{F} : D \to \mathbb{R}^{N_{\mathrm{obs}}}$ and
  $\bm{d} \in \mathbb{R}^{N_{\mathrm{obs}}}$, the Hilbert adjoint $\mathcal{F}^*\bm{d}$
  (`F.adjoint d`) is required on the right-hand side (`AdvectionDiffusion.quadSourceRhs`). Even
  when $D = \mathbb{R}^{N_{\mathrm{obs}}}$ so that $\mathcal{F}\bm{d}$ is well-typed, omitting the
  adjoint produces the wrong vector whenever $\mathcal{F}$ is non-self-adjoint
  (`AdvectionDiffusion.witness_quadSourceOptimality_ne_unstarred`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_02552
namespace AdvectionDiffusion

/-! ### 1. Model 1: Radial Basis Function Contaminant Source $\mathcal{S}^1$ -/

section RbfSource

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Closed-form radial basis contaminant source profile
`rbfSource x_s r ε y = min (1 / 2) (exp (-log ε * ‖y - x_s‖ ^ 2 / r ^ 2))` centered at `x_s : E`
with radius parameter `r : ℝ` and threshold parameter `ε : ℝ`. -/
noncomputable def rbfSource (x_s : E) (r ε : ℝ) (y : E) : ℝ :=
  min (1 / 2 : ℝ) (Real.exp (-Real.log ε * ‖y - x_s‖ ^ 2 / r ^ 2))

theorem rbfSource_def (x_s : E) (r ε : ℝ) (y : E) :
    rbfSource x_s r ε y = min (1 / 2 : ℝ) (Real.exp (-Real.log ε * ‖y - x_s‖ ^ 2 / r ^ 2)) := rfl

/-- Symmetry of `AdvectionDiffusion.rbfSource` under swapping `x_s` and `y`. -/
@[grind =]
theorem rbfSource_symm (x_s : E) (r ε : ℝ) (y : E) :
    rbfSource x_s r ε y = rbfSource y r ε x_s := by
  rw [rbfSource_def, rbfSource_def, norm_sub_rev]

/-- Strict positivity of `AdvectionDiffusion.rbfSource` everywhere. -/
theorem rbfSource_pos (x_s : E) (r ε : ℝ) (y : E) : 0 < rbfSource x_s r ε y := by
  rw [rbfSource_def]; exact lt_min (by norm_num) (Real.exp_pos _)

/-- Nonnegativity of `AdvectionDiffusion.rbfSource` everywhere. -/
theorem rbfSource_nonneg (x_s : E) (r ε : ℝ) (y : E) : 0 ≤ rbfSource x_s r ε y :=
  (rbfSource_pos x_s r ε y).le

/-- Uniform upper cap `rbfSource x_s r ε y ≤ 1 / 2`. -/
theorem rbfSource_le_half (x_s : E) (r ε : ℝ) (y : E) : rbfSource x_s r ε y ≤ 1 / 2 := by
  rw [rbfSource_def]; exact min_le_left _ _

/-- At the source center `y = x_s`, `AdvectionDiffusion.rbfSource` attains `1 / 2`. -/
@[simp, grind =]
theorem rbfSource_self (x_s : E) (r ε : ℝ) : rbfSource x_s r ε x_s = 1 / 2 := by
  rw [rbfSource_def, sub_self, norm_zero]; norm_num

/-- Joint continuity of `(x_s, y) ↦ rbfSource x_s r ε y` on `E × E`. -/
theorem continuous_rbfSource (r ε : ℝ) :
    Continuous (fun p : E × E ↦ rbfSource p.1 r ε p.2) :=
  continuous_const.min (Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const (r ^ 2)))

/-- Continuity of `y ↦ rbfSource x_s r ε y` for fixed center `x_s`. -/
theorem continuous_rbfSource_right (x_s : E) (r ε : ℝ) : Continuous (rbfSource x_s r ε) :=
  (continuous_rbfSource r ε).comp (continuous_const.prodMk continuous_id)

/-- Radial monotonicity of `AdvectionDiffusion.rbfSource` for `0 < r` and `1 < ε`. -/
theorem rbfSource_le_rbfSource_of_norm_sub_le {x_s y₁ y₂ : E} {r ε : ℝ}
    (hr : 0 < r) (hε : 1 < ε) (hdist : ‖y₁ - x_s‖ ≤ ‖y₂ - x_s‖) :
    rbfSource x_s r ε y₂ ≤ rbfSource x_s r ε y₁ := by
  rw [rbfSource_def, rbfSource_def]
  refine min_le_min_left (1 / 2 : ℝ) (Real.exp_le_exp.mpr ?_)
  have hlog : 0 < Real.log ε := Real.log_pos hε
  have hsq : ‖y₁ - x_s‖ ^ 2 ≤ ‖y₂ - x_s‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_pos_of_pos hr).le

/-- Exact value of `AdvectionDiffusion.rbfSource` on the sphere `‖y - x_s‖ = r` for `r ≠ 0` and
`0 < ε`. -/
theorem rbfSource_eq_min_inv_of_norm_sub_eq {x_s y : E} {r ε : ℝ}
    (hr : r ≠ 0) (hε : 0 < ε) (hdist : ‖y - x_s‖ = r) :
    rbfSource x_s r ε y = min (1 / 2 : ℝ) ε⁻¹ := by
  rw [rbfSource_def, hdist, mul_div_cancel_right₀ (-Real.log ε) (pow_ne_zero 2 hr),
    Real.exp_neg, Real.exp_log hε]

/-- At radius `‖y - x_s‖ = r` (`r ≠ 0`) with `2 ≤ ε`, `rbfSource x_s r ε y = ε⁻¹`. -/
theorem rbfSource_eq_inv_of_norm_sub_eq {x_s y : E} {r ε : ℝ}
    (hr : r ≠ 0) (hε : 2 ≤ ε) (hdist : ‖y - x_s‖ = r) :
    rbfSource x_s r ε y = ε⁻¹ := by
  rw [rbfSource_eq_min_inv_of_norm_sub_eq hr (by linarith) hdist, min_eq_right]
  exact (inv_anti₀ zero_lt_two hε).trans (by norm_num)

/-- Bundled continuous radial basis shape kernel `(x, y) ↦ rbfSource (ι x) r ε (ι y)` on `K × K`
induced by a continuous spatial embedding `ι : K → E`. -/
noncomputable def rbfKernelCMap {K : Type*} [TopologicalSpace K]
    (ι : K → E) (hι : Continuous ι) (r ε : ℝ) : C(K × K, ℝ) :=
  ⟨fun p ↦ rbfSource (ι p.1) r ε (ι p.2),
    (continuous_rbfSource r ε).comp ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))⟩

theorem rbfKernelCMap_def {K : Type*} [TopologicalSpace K]
    (ι : K → E) (hι : Continuous ι) (r ε : ℝ) :
    rbfKernelCMap ι hι r ε = ⟨fun p ↦ rbfSource (ι p.1) r ε (ι p.2),
      (continuous_rbfSource r ε).comp
        ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))⟩ := rfl

@[simp, grind =]
theorem rbfKernelCMap_apply {K : Type*} [TopologicalSpace K]
    (ι : K → E) (hι : Continuous ι) (r ε : ℝ) (x y : K) :
    rbfKernelCMap ι hι r ε (x, y) = rbfSource (ι x) r ε (ι y) := rfl

/-- Kernel symmetry of `AdvectionDiffusion.rbfKernelCMap`. -/
theorem rbfKernelCMap_symm {K : Type*} [TopologicalSpace K]
    (ι : K → E) (hι : Continuous ι) (r ε : ℝ) (x y : K) :
    rbfKernelCMap ι hι r ε (x, y) = rbfKernelCMap ι hι r ε (y, x) :=
  rbfSource_symm (ι x) r ε (ι y)

/-- Diagonal value `rbfKernelCMap ι hι r ε (x, x) = 1 / 2`. -/
@[grind =]
theorem rbfKernelCMap_diag {K : Type*} [TopologicalSpace K]
    (ι : K → E) (hι : Continuous ι) (r ε : ℝ) (x : K) :
    rbfKernelCMap ι hι r ε (x, x) = 1 / 2 :=
  rbfSource_self (ι x) r ε

end RbfSource

/-! ### 2. Model 2: Elliptic Robin PDE Source $\mathcal{S}^2$ and Green Integral Operator -/

section RobinEllipticVariational

variable {V H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma abs_mul_inner_comp_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : V →L[ℝ] F) (c : ℝ) (u w : V) : |c * ⟪T u, T w⟫_ℝ| ≤ |c| * ‖T‖ ^ 2 * ‖u‖ * ‖w‖ := by
  rw [abs_mul]
  have hinner : |⟪T u, T w⟫_ℝ| ≤ ‖T‖ ^ 2 * ‖u‖ * ‖w‖ := calc
    |⟪T u, T w⟫_ℝ| ≤ ‖T u‖ * ‖T w‖ := abs_real_inner_le_norm (T u) (T w)
    _ ≤ (‖T‖ * ‖u‖) * (‖T‖ * ‖w‖) :=
        mul_le_mul (T.le_opNorm u) (T.le_opNorm w) (norm_nonneg _) (by positivity)
    _ = ‖T‖ ^ 2 * ‖u‖ * ‖w‖ := by ring
  calc |c| * |⟪T u, T w⟫_ℝ|
      ≤ |c| * (‖T‖ ^ 2 * ‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_left hinner (abs_nonneg c)
    _ = |c| * ‖T‖ ^ 2 * ‖u‖ * ‖w‖ := by ring

variable (ιL2 : V →L[ℝ] H₀) (gradOp : V →L[ℝ] H₁) (traceOp : V →L[ℝ] H₂)

/-- Continuous bilinear form associated with `(η I - γ Δ) m = f` in `Ω`, `γ ∇m · n + β m = 0` on
`∂Ω`, on a Hilbert space `V` equipped with $L^2$-embedding `ιL2`, gradient `gradOp`, and trace
`traceOp`. -/
noncomputable def robinEllipticBilin (η γ β : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  η • (innerSL ℝ).bilinearComp ιL2 ιL2 + γ • (innerSL ℝ).bilinearComp gradOp gradOp +
    β • (innerSL ℝ).bilinearComp traceOp traceOp

theorem robinEllipticBilin_def (η γ β : ℝ) :
    robinEllipticBilin ιL2 gradOp traceOp η γ β =
      η • (innerSL ℝ).bilinearComp ιL2 ιL2 + γ • (innerSL ℝ).bilinearComp gradOp gradOp +
        β • (innerSL ℝ).bilinearComp traceOp traceOp := rfl

@[simp, grind =]
theorem robinEllipticBilin_apply (η γ β : ℝ) (u w : V) :
    robinEllipticBilin ιL2 gradOp traceOp η γ β u w =
      η * ⟪ιL2 u, ιL2 w⟫_ℝ + γ * ⟪gradOp u, gradOp w⟫_ℝ + β * ⟪traceOp u, traceOp w⟫_ℝ := by
  simp [robinEllipticBilin_def]

/-- Diagonal evaluation of `AdvectionDiffusion.robinEllipticBilin` as weighted squared norms. -/
theorem robinEllipticBilin_self (η γ β : ℝ) (u : V) :
    robinEllipticBilin ιL2 gradOp traceOp η γ β u u =
      η * ‖ιL2 u‖ ^ 2 + γ * ‖gradOp u‖ ^ 2 + β * ‖traceOp u‖ ^ 2 := by
  rw [robinEllipticBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Symmetry of `AdvectionDiffusion.robinEllipticBilin`. -/
theorem robinEllipticBilin_symm (η γ β : ℝ) (u w : V) :
    robinEllipticBilin ιL2 gradOp traceOp η γ β u w =
      robinEllipticBilin ιL2 gradOp traceOp η γ β w u := by
  simp only [robinEllipticBilin_apply, real_inner_comm]

@[simp, grind =]
theorem robinEllipticBilin_flip (η γ β : ℝ) :
    (robinEllipticBilin ιL2 gradOp traceOp η γ β).flip =
      robinEllipticBilin ιL2 gradOp traceOp η γ β := by
  ext u w; exact robinEllipticBilin_symm ιL2 gradOp traceOp η γ β w u

/-- Pointwise boundedness estimate for `AdvectionDiffusion.robinEllipticBilin`. -/
theorem abs_robinEllipticBilin_le (η γ β : ℝ) (u w : V) :
    |robinEllipticBilin ιL2 gradOp traceOp η γ β u w| ≤
      (|η| * ‖ιL2‖ ^ 2 + |γ| * ‖gradOp‖ ^ 2 + |β| * ‖traceOp‖ ^ 2) * ‖u‖ * ‖w‖ := by
  rw [robinEllipticBilin_apply]
  have h1 := abs_mul_inner_comp_le ιL2 η u w
  have h2 := abs_mul_inner_comp_le gradOp γ u w
  have h3 := abs_mul_inner_comp_le traceOp β u w
  calc |η * ⟪ιL2 u, ιL2 w⟫_ℝ + γ * ⟪gradOp u, gradOp w⟫_ℝ + β * ⟪traceOp u, traceOp w⟫_ℝ|
      ≤ (|η * ⟪ιL2 u, ιL2 w⟫_ℝ| + |γ * ⟪gradOp u, gradOp w⟫_ℝ|) + |β * ⟪traceOp u, traceOp w⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (|η| * ‖ιL2‖ ^ 2 + |γ| * ‖gradOp‖ ^ 2 + |β| * ‖traceOp‖ ^ 2) * ‖u‖ * ‖w‖ := by linarith

/-- Operator-norm bound for `AdvectionDiffusion.robinEllipticBilin`. -/
theorem norm_robinEllipticBilin_le (η γ β : ℝ) :
    ‖robinEllipticBilin ιL2 gradOp traceOp η γ β‖ ≤
      |η| * ‖ιL2‖ ^ 2 + |γ| * ‖gradOp‖ ^ 2 + |β| * ‖traceOp‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simpa only [Real.norm_eq_abs, mul_assoc] using
    abs_robinEllipticBilin_le ιL2 gradOp traceOp η γ β u w

/-- Quantitative coercivity bound `(min η γ * c) * ‖u‖ ^ 2 ≤ robinEllipticBilin ... u u`. -/
theorem le_robinEllipticBilin_self {η γ β c : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) (u : V) :
    (min η γ * c) * ‖u‖ ^ 2 ≤ robinEllipticBilin ιL2 gradOp traceOp η γ β u u := by
  rw [robinEllipticBilin_self]
  have htrace : 0 ≤ β * ‖traceOp u‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
  calc (min η γ * c) * ‖u‖ ^ 2 = min η γ * (c * ‖u‖ ^ 2) := by ring
    _ ≤ min η γ * (‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hV u) (lt_min hη hγ).le
    _ = min η γ * ‖ιL2 u‖ ^ 2 + min η γ * ‖gradOp u‖ ^ 2 := by ring
    _ ≤ η * ‖ιL2 u‖ ^ 2 + γ * ‖gradOp u‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left η γ) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right η γ) (sq_nonneg _))
    _ ≤ η * ‖ιL2 u‖ ^ 2 + γ * ‖gradOp u‖ ^ 2 + β * ‖traceOp u‖ ^ 2 := by linarith

/-- Coercivity (`IsCoercive`) of `AdvectionDiffusion.robinEllipticBilin` when `0 < η`, `0 < γ`,
`0 ≤ β`, and `ιL2`, `gradOp` jointly bound the `V`-norm squared from below. -/
theorem isCoercive_robinEllipticBilin {η γ β : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) :
    IsCoercive (robinEllipticBilin ιL2 gradOp traceOp η γ β) := by
  obtain ⟨c, hc, hVc⟩ := hV
  refine ⟨min η γ * c, mul_pos (lt_min hη hγ) hc, fun u ↦ ?_⟩
  simpa only [sq, mul_assoc] using le_robinEllipticBilin_self ιL2 gradOp traceOp hη hγ hβ hVc u

end RobinEllipticVariational

section RobinEllipticLaxMilgram

variable {V H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  (ιL2 : V →L[ℝ] H₀) (gradOp : V →L[ℝ] H₁) (traceOp : V →L[ℝ] H₂)

/-- Lax–Milgram continuous linear equivalence `V ≃L[ℝ] StrongDual ℝ V` induced by
`AdvectionDiffusion.robinEllipticBilin`. -/
noncomputable def robinEllipticEquiv {η γ β : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) :
    V ≃L[ℝ] StrongDual ℝ V :=
  (isCoercive_robinEllipticBilin ιL2 gradOp traceOp hη hγ hβ
    hV).continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv

theorem robinEllipticEquiv_def {η γ β : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) :
    robinEllipticEquiv ιL2 gradOp traceOp hη hγ hβ hV =
      (isCoercive_robinEllipticBilin ιL2 gradOp traceOp hη hγ hβ
        hV).continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv := rfl

@[simp, grind =]
theorem robinEllipticEquiv_apply {η γ β : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) (u w : V) :
    robinEllipticEquiv ιL2 gradOp traceOp hη hγ hβ hV u w =
      robinEllipticBilin ιL2 gradOp traceOp η γ β u w := by
  rw [robinEllipticEquiv_def, ContinuousLinearEquiv.trans_apply]
  change (InnerProductSpace.toDual ℝ V)
      ((isCoercive_robinEllipticBilin ιL2 gradOp traceOp hη hγ hβ
        hV).continuousLinearEquivOfBilin u) w = _
  rw [InnerProductSpace.toDual_apply_apply, IsCoercive.continuousLinearEquivOfBilin_apply]

/-- Evaluating `robinEllipticBilin` at `(robinEllipticEquiv ...).symm ℓ` reproduces `ℓ`. -/
@[grind =]
theorem robinEllipticBilin_robinEllipticEquiv_symm {η γ β : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2)
    (ℓ : StrongDual ℝ V) (w : V) :
    robinEllipticBilin ιL2 gradOp traceOp η γ β
        ((robinEllipticEquiv ιL2 gradOp traceOp hη hγ hβ hV).symm ℓ) w = ℓ w := by
  rw [← robinEllipticEquiv_apply ιL2 gradOp traceOp hη hγ hβ hV,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Unique solvability of the weak Robin elliptic problem for every `ℓ : StrongDual ℝ V`. -/
theorem existsUnique_robinEllipticBilin_eq {η γ β : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hV : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ ‖ιL2 u‖ ^ 2 + ‖gradOp u‖ ^ 2) (ℓ : StrongDual ℝ V) :
    ∃! u : V, ∀ w : V, robinEllipticBilin ιL2 gradOp traceOp η γ β u w = ℓ w :=
  (isCoercive_robinEllipticBilin ιL2 gradOp traceOp hη hγ hβ hV).existsUnique_forall_eq ℓ

end RobinEllipticLaxMilgram

section RobinOneDimIBP

/-- One-dimensional classical integration-by-parts verification on `[a, b]` (`a ≤ b`): if `m`
satisfies `-γ * deriv m a + β * m a = 0` (outward normal `-1` at `a`) and
`γ * deriv m b + β * m b = 0` (outward normal `+1` at `b`), then pairing `η * m - γ * m''` against
`φ` yields `η ∫ m φ + γ ∫ m' φ' + β (m(a) φ(a) + m(b) φ(b))`. -/
theorem integral_robinElliptic_ibp_Icc {a b : ℝ} (hab : a ≤ b) {m φ : ℝ → ℝ} {η γ β : ℝ}
    (hm : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ m x)
    (hm' : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv m) x)
    (hm'' : ContinuousOn (deriv (deriv m)) (Set.Icc a b))
    (hφ : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hφ' : ContinuousOn (deriv φ) (Set.Icc a b))
    (hbc_a : -γ * deriv m a + β * m a = 0) (hbc_b : γ * deriv m b + β * m b = 0) :
    ∫ x in a..b, (η * m x - γ * deriv (deriv m) x) * φ x =
      η * (∫ x in a..b, m x * φ x) + γ * (∫ x in a..b, deriv m x * deriv φ x) +
        β * (m a * φ a + m b * φ b) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hm_cont : ContinuousOn m (Set.Icc a b) :=
    fun x hx ↦ (hm x hx).continuousAt.continuousWithinAt
  have hm'_cont : ContinuousOn (deriv m) (Set.Icc a b) :=
    fun x hx ↦ (hm' x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hint_mφ : IntervalIntegrable (fun x ↦ m x * φ x) volume a b :=
    (hm_cont.mul hφ_cont).intervalIntegrable_of_Icc hab
  have hint_m''φ : IntervalIntegrable (fun x ↦ deriv (deriv m) x * φ x) volume a b :=
    (hm''.mul hφ_cont).intervalIntegrable_of_Icc hab
  have hint_m'' : IntervalIntegrable (deriv (deriv m)) volume a b :=
    hm''.intervalIntegrable_of_Icc hab
  have hint_φ' : IntervalIntegrable (deriv φ) volume a b := hφ'.intervalIntegrable_of_Icc hab
  have hint_m'φ' : IntervalIntegrable (fun x ↦ deriv m x * deriv φ x) volume a b :=
    (hm'_cont.mul hφ').intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (u := deriv m) (v := φ) (u' := deriv (deriv m)) (v' := deriv φ)
    (fun x hx ↦ (hm' x (huIcc ▸ hx)).hasDerivAt)
    (fun x hx ↦ (hφ x (huIcc ▸ hx)).hasDerivAt) hint_m'' hint_φ'
  rw [intervalIntegral.integral_add hint_m''φ hint_m'φ'] at hibp
  have hm''_eq : ∫ x in a..b, deriv (deriv m) x * φ x =
      deriv m b * φ b - deriv m a * φ a - ∫ x in a..b, deriv m x * deriv φ x :=
    eq_sub_of_add_eq hibp
  have hfun : (fun x ↦ (η * m x - γ * deriv (deriv m) x) * φ x) =
      fun x ↦ η * (m x * φ x) - γ * (deriv (deriv m) x * φ x) := by ext x; ring
  rw [hfun, intervalIntegral.integral_sub (hint_mφ.const_mul η) (hint_m''φ.const_mul γ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm''_eq]
  have hba : γ * deriv m a = β * m a := by linarith
  have hbb : -γ * deriv m b = β * m b := by linarith
  calc η * (∫ x in a..b, m x * φ x) -
        γ * (deriv m b * φ b - deriv m a * φ a - ∫ x in a..b, deriv m x * deriv φ x)
      = η * (∫ x in a..b, m x * φ x) + γ * (∫ x in a..b, deriv m x * deriv φ x) +
          ((-γ * deriv m b) * φ b + (γ * deriv m a) * φ a) := by ring
    _ = η * (∫ x in a..b, m x * φ x) + γ * (∫ x in a..b, deriv m x * deriv φ x) +
          β * (m a * φ a + m b * φ b) := by rw [hbb, hba]; ring

end RobinOneDimIBP

section EllipticGreenOperator

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]

/-- Continuity of `x ↦ ∫ z, G (x, z) * q z ∂ν` on a compact space `K` for `G : C(K × K, ℝ)` and
`q : C(K, ℝ)`. -/
theorem continuous_ellipticGreenIntegral (G : C(K × K, ℝ)) (q : C(K, ℝ)) :
    Continuous (fun x : K ↦ ∫ z, G (x, z) * q z ∂ν) := by
  let Gq : C(K × K, ℝ) :=
    ⟨fun p ↦ G p * q p.2, G.continuous.mul (q.continuous.comp continuous_snd)⟩
  exact (TauCeti.continuous_integral_continuousMap (μ := ν)).comp Gq.curry.continuous

private lemma integrable_greenSlice (G : C(K × K, ℝ)) (q : C(K, ℝ)) (x : K) :
    Integrable (fun z : K ↦ G (x, z) * q z) ν :=
  ((G.continuous.comp (continuous_const.prodMk continuous_id)).mul
    q.continuous).integrable_of_compactSpace

/-- Continuous linear Green integral operator `C(K, ℝ) →L[ℝ] C(K, ℝ)` sending `q` to
`x ↦ ∫ z, G (x, z) * q z ∂ν` on a compact measurable space `K` with finite measure `ν`. -/
noncomputable def ellipticGreenInv (G : C(K × K, ℝ)) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ ⟨fun x ↦ ∫ z, G (x, z) * q z ∂ν, continuous_ellipticGreenIntegral ν G q⟩
      map_add' := fun p q ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_greenSlice ν G p x) (integrable_greenSlice ν G q x)
      map_smul' := fun c q ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun z : K ↦ G (x, z) * (c * q z)) = fun z : K ↦ c * (G (x, z) * q z) := by
          ext z; ring
        rw [hmul, integral_const_mul] }
    (‖G‖ * ν.real Set.univ) fun q ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      have hpt : ∀ z : K, ‖G (x, z) * q z‖ ≤ ‖G‖ * ‖q‖ := fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul (G.norm_coe_le_norm (x, z)) (q.norm_coe_le_norm z)
          (norm_nonneg _) (norm_nonneg _)
      calc ‖∫ z, G (x, z) * q z ∂ν‖
          ≤ (‖G‖ * ‖q‖) * ν.real Set.univ :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)
        _ = ‖G‖ * ν.real Set.univ * ‖q‖ := by ring

theorem ellipticGreenInv_def (G : C(K × K, ℝ)) (q : C(K, ℝ)) :
    ellipticGreenInv ν G q =
      ⟨fun x ↦ ∫ z, G (x, z) * q z ∂ν, continuous_ellipticGreenIntegral ν G q⟩ := rfl

@[simp, grind =]
theorem ellipticGreenInv_apply (G : C(K × K, ℝ)) (q : C(K, ℝ)) (x : K) :
    ellipticGreenInv ν G q x = ∫ z, G (x, z) * q z ∂ν := rfl

/-- Operator-norm bound `‖ellipticGreenInv ν G‖ ≤ ‖G‖ * ν.real Set.univ`. -/
theorem norm_ellipticGreenInv_le (G : C(K × K, ℝ)) :
    ‖ellipticGreenInv ν G‖ ≤ ‖G‖ * ν.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Dirac representation identity: integrating `ellipticGreenInv ν G q` against `Measure.dirac x`
recovers `∫ z, G (x, z) * q z ∂ν = ellipticGreenInv ν G q x`. -/
theorem integral_dirac_ellipticGreenInv (G : C(K × K, ℝ)) (q : C(K, ℝ)) (x : K) :
    ∫ z, ellipticGreenInv ν G q z ∂Measure.dirac x = ∫ z, G (x, z) * q z ∂ν ∧
      ∫ z, G (x, z) * q z ∂ν = ellipticGreenInv ν G q x :=
  ⟨by rw [integral_dirac' _ x (ellipticGreenInv ν G q).continuous.stronglyMeasurable,
        ellipticGreenInv_apply], rfl⟩

/-- Symmetric-kernel dual convolution identity: when `∀ x z, G (x, z) = G (z, x)`, convolving `q`
with `z ↦ G (z, x)` equals both the Dirac integral of `ellipticGreenInv ν G q` at `x` and
`ellipticGreenInv ν G q x`. -/
theorem integral_symmKernel_eq_ellipticGreenInv {G : C(K × K, ℝ)}
    (hSymm : ∀ x z : K, G (x, z) = G (z, x)) (q : C(K, ℝ)) (x : K) :
    ∫ z, G (z, x) * q z ∂ν = ∫ z, ellipticGreenInv ν G q z ∂Measure.dirac x ∧
      ∫ z, ellipticGreenInv ν G q z ∂Measure.dirac x = ellipticGreenInv ν G q x := by
  have hswap : (fun z : K ↦ G (z, x) * q z) = fun z : K ↦ G (x, z) * q z := by
    ext z; rw [hSymm x z]
  rw [hswap]
  have hdir := (integral_dirac_ellipticGreenInv ν G q x).1
  exact ⟨hdir.symm, hdir.trans (ellipticGreenInv_apply ν G q x).symm⟩

/-- $L^2(\nu)$-symmetry of `AdvectionDiffusion.ellipticGreenInv` for symmetric `G`:
`∫ x, (ellipticGreenInv ν G p) x * q x ∂ν = ∫ x, p x * (ellipticGreenInv ν G q) x ∂ν`. -/
theorem integral_ellipticGreenInv_mul_eq {G : C(K × K, ℝ)}
    (hSymm : ∀ x z : K, G (x, z) = G (z, x)) (p q : C(K, ℝ)) :
    ∫ x, ellipticGreenInv ν G p x * q x ∂ν = ∫ x, p x * ellipticGreenInv ν G q x ∂ν := by
  let Φ : K × K → ℝ := fun r ↦ G r * p r.2 * q r.1
  have hΦ_cont : Continuous Φ :=
    (G.continuous.mul (p.continuous.comp continuous_snd)).mul (q.continuous.comp continuous_fst)
  have hΦ_int : Integrable Φ (ν.prod ν) := by
    refine (integrable_const (‖G‖ * ‖p‖ * ‖q‖)).mono'
      hΦ_cont.measurable_prod_of_sigmaCompact_of_compact.aestronglyMeasurable
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Φ]; rw [norm_mul, norm_mul]
    have hGp : ‖G r‖ * ‖p r.2‖ ≤ ‖G‖ * ‖p‖ :=
      mul_le_mul (G.norm_coe_le_norm r) (p.norm_coe_le_norm r.2) (norm_nonneg _) (norm_nonneg _)
    exact mul_le_mul hGp (q.norm_coe_le_norm r.1) (norm_nonneg _) (by positivity)
  have lhs_eq : (∫ x, ellipticGreenInv ν G p x * q x ∂ν) = ∫ x, ∫ z, Φ (x, z) ∂ν ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Φ]; rw [ellipticGreenInv_apply, ← integral_mul_const])
  have rhs_eq : (∫ x, p x * ellipticGreenInv ν G q x ∂ν) = ∫ z, ∫ x, Φ (x, z) ∂ν ∂ν :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [Φ]; rw [ellipticGreenInv_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hSymm z x]; ring))
  rw [lhs_eq, rhs_eq]
  exact integral_integral_swap hΦ_int

end EllipticGreenOperator

/-! ### 3. Model 3: Dirac Point Source $\mathcal{S}^3$ -/

section DiracPointSource

/-- Localized Dirac point source $\mathcal{S}^3(x_s) = \delta_{x_s}$ bundled as a finite Borel
measure `MeasureTheory.FiniteMeasure K`. -/
noncomputable def diracSource {K : Type*} [MeasurableSpace K] (x_s : K) : FiniteMeasure K :=
  ⟨Measure.dirac x_s, inferInstance⟩

theorem diracSource_def {K : Type*} [MeasurableSpace K] (x_s : K) :
    diracSource x_s = ⟨Measure.dirac x_s, inferInstance⟩ := rfl

/-- Coercing `AdvectionDiffusion.diracSource x_s` to `Measure K` yields `Measure.dirac x_s`. -/
theorem toMeasure_diracSource {K : Type*} [MeasurableSpace K] (x_s : K) :
    ((diracSource x_s : FiniteMeasure K) : Measure K) = Measure.dirac x_s := rfl

/-- Total mass `(diracSource x_s).mass = 1` of a unit Dirac point source. -/
@[simp, grind =]
theorem diracSource_mass {K : Type*} [MeasurableSpace K] (x_s : K) :
    (diracSource x_s).mass = 1 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, toMeasure_diracSource, measure_univ, ENNReal.coe_one]

/-- Exact convolution-free evaluation of `φ : C(K, ℝ)` against `diracSource x_s`. -/
@[simp, grind =]
theorem integral_diracSource {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (x_s : K) (φ : C(K, ℝ)) :
    ∫ z, φ z ∂(diracSource x_s : Measure K) = φ x_s := by
  rw [toMeasure_diracSource, integral_dirac' φ x_s φ.continuous.stronglyMeasurable]

/-- Exact evaluation of any strongly measurable Banach-valued map against `diracSource x_s`. -/
theorem integral_diracSource_of_stronglyMeasurable {K E : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x_s : K) {φ : K → E} (hφ : StronglyMeasurable φ) :
    ∫ z, φ z ∂(diracSource x_s : Measure K) = φ x_s := by
  rw [toMeasure_diracSource, integral_dirac' φ x_s hφ]

/-- Exact evaluation of an arbitrary Banach-valued map against `diracSource x_s` when singletons
are measurable. -/
@[simp, grind =]
theorem integral_diracSource_of_measurableSingleton {K E : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x_s : K) (φ : K → E) :
    ∫ z, φ z ∂(diracSource x_s : Measure K) = φ x_s := by
  rw [toMeasure_diracSource, integral_dirac]

private lemma integrable_smul_diracSource {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (x_s : K) (w : ℝ≥0) (φ : C(K, ℝ)) :
    Integrable φ ((w • diracSource x_s : FiniteMeasure K) : Measure K) := by
  rw [FiniteMeasure.toMeasure_smul, toMeasure_diracSource]
  exact ((integrable_const (φ x_s)).congr
    (ae_eq_dirac' φ.continuous.measurable).symm).smul_measure_nnreal

private lemma integrable_sum_smul_diracSource {K ι : Type*} [TopologicalSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (s : Finset ι) (x : ι → K) (w : ι → ℝ≥0)
    (φ : C(K, ℝ)) :
    Integrable φ ((∑ i ∈ s, w i • diracSource (x i) : FiniteMeasure K) : Measure K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, FiniteMeasure.toMeasure_add]
      exact (integrable_smul_diracSource (x a) (w a) φ).add_measure ih

/-- Evaluating a finite conic combination `∑ i, w i • diracSource (x i)` against `φ : C(K, ℝ)`
reduces directly to `∑ i, (w i : ℝ) * φ (x i)`. -/
theorem integral_sum_smul_diracSource {K ι : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (s : Finset ι) (x : ι → K) (w : ι → ℝ≥0) (φ : C(K, ℝ)) :
    ∫ z, φ z ∂((∑ i ∈ s, w i • diracSource (x i) : FiniteMeasure K) : Measure K) =
      ∑ i ∈ s, (w i : ℝ) * φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, FiniteMeasure.toMeasure_add,
        integral_add_measure (integrable_smul_diracSource (x a) (w a) φ)
          (integrable_sum_smul_diracSource t x w φ),
        ih, Finset.sum_insert ha, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
        integral_diracSource, NNReal.smul_def, smul_eq_mul]

end DiracPointSource

/-! ### 4. Quadratic Regularization in Source Space ($\mathcal{P}_D$) -/

section QuadSourceObjective

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Quadratic source-space regularization penalty `(1 / 2) * ‖A (m - mPrior)‖ ^ 2`. -/
noncomputable def quadSourcePenalty (A : D →L[ℝ] H) (mPrior m : D) : ℝ :=
  (1 / 2 : ℝ) * ‖A (m - mPrior)‖ ^ 2

theorem quadSourcePenalty_def (A : D →L[ℝ] H) (mPrior m : D) :
    quadSourcePenalty A mPrior m = (1 / 2 : ℝ) * ‖A (m - mPrior)‖ ^ 2 := rfl

/-- Nonnegativity of `AdvectionDiffusion.quadSourcePenalty`. -/
theorem quadSourcePenalty_nonneg (A : D →L[ℝ] H) (mPrior m : D) :
    0 ≤ quadSourcePenalty A mPrior m := by rw [quadSourcePenalty_def]; positivity

@[simp, grind =]
theorem quadSourcePenalty_self (A : D →L[ℝ] H) (mPrior : D) :
    quadSourcePenalty A mPrior mPrior = 0 := by simp [quadSourcePenalty_def]

/-- Quadratic Tikhonov / MAP objective functional in source space ($\mathcal{P}_D$):
`(1 / (2 * σ ^ 2)) * ‖F m - d‖ ^ 2 + quadSourcePenalty A mPrior m`. -/
noncomputable def quadSourceObjective {N_obs : ℕ}
    (F : D →L[ℝ] EuclideanSpace ℝ (Fin N_obs)) (d : EuclideanSpace ℝ (Fin N_obs))
    (σ : ℝ) (A : D →L[ℝ] H) (mPrior m : D) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖F m - d‖ ^ 2 + quadSourcePenalty A mPrior m

theorem quadSourceObjective_def {N_obs : ℕ}
    (F : D →L[ℝ] EuclideanSpace ℝ (Fin N_obs)) (d : EuclideanSpace ℝ (Fin N_obs))
    (σ : ℝ) (A : D →L[ℝ] H) (mPrior m : D) :
    quadSourceObjective F d σ A mPrior m =
      (1 / (2 * σ ^ 2)) * ‖F m - d‖ ^ 2 + quadSourcePenalty A mPrior m := rfl

/-- Nonnegativity of `AdvectionDiffusion.quadSourceObjective`. -/
theorem quadSourceObjective_nonneg {N_obs : ℕ}
    (F : D →L[ℝ] EuclideanSpace ℝ (Fin N_obs)) (d : EuclideanSpace ℝ (Fin N_obs))
    (σ : ℝ) (A : D →L[ℝ] H) (mPrior m : D) :
    0 ≤ quadSourceObjective F d σ A mPrior m := by
  rw [quadSourceObjective_def]
  exact add_nonneg (by positivity) (quadSourcePenalty_nonneg A mPrior m)

end QuadSourceObjective

section QuadSourceOptimality

variable {D H : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {N_obs : ℕ} (F : D →L[ℝ] EuclideanSpace ℝ (Fin N_obs))

/-- Normal-equation Hessian `(1 / σ ^ 2) • (F.adjoint.comp F) + A.adjoint.comp A` on `D`. -/
noncomputable def quadSourceHessian (σ : ℝ) (A : D →L[ℝ] H) : D →L[ℝ] D :=
  (1 / σ ^ 2) • (F.adjoint.comp F) + A.adjoint.comp A

theorem quadSourceHessian_def (σ : ℝ) (A : D →L[ℝ] H) :
    quadSourceHessian F σ A = (1 / σ ^ 2) • (F.adjoint.comp F) + A.adjoint.comp A := rfl

@[simp, grind =]
theorem quadSourceHessian_apply (σ : ℝ) (A : D →L[ℝ] H) (m : D) :
    quadSourceHessian F σ A m = (1 / σ ^ 2) • F.adjoint (F m) + A.adjoint (A m) := rfl

/-- Normal-equation right-hand side `(1 / σ ^ 2) • F.adjoint d + A.adjoint (A mPrior)`. -/
noncomputable def quadSourceRhs (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (A : D →L[ℝ] H)
    (mPrior : D) : D :=
  (1 / σ ^ 2) • F.adjoint d + A.adjoint (A mPrior)

theorem quadSourceRhs_def (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (A : D →L[ℝ] H) (mPrior : D) :
    quadSourceRhs F d σ A mPrior = (1 / σ ^ 2) • F.adjoint d + A.adjoint (A mPrior) := rfl

/-- Self-adjoint specialization of `AdvectionDiffusion.quadSourceHessian`: when `IsSelfAdjoint A`,
`quadSourceHessian F σ A = (1 / σ ^ 2) • (F.adjoint.comp F) + A.comp A`. -/
theorem quadSourceHessian_of_isSelfAdjoint (σ : ℝ) {A : D →L[ℝ] D} (hA : IsSelfAdjoint A) :
    quadSourceHessian F σ A = (1 / σ ^ 2) • (F.adjoint.comp F) + A.comp A := by
  have hadj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA.star_eq
  rw [quadSourceHessian_def, hadj]

/-- Self-adjoint specialization of `AdvectionDiffusion.quadSourceRhs`: when `IsSelfAdjoint A`,
`quadSourceRhs F d σ A mPrior = (1 / σ ^ 2) • F.adjoint d + (A.comp A) mPrior`. -/
theorem quadSourceRhs_of_isSelfAdjoint (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ)
    {A : D →L[ℝ] D} (hA : IsSelfAdjoint A) (mPrior : D) :
    quadSourceRhs F d σ A mPrior = (1 / σ ^ 2) • F.adjoint d + (A.comp A) mPrior := by
  have hadj : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA.star_eq
  rw [quadSourceRhs_def, hadj, ContinuousLinearMap.comp_apply]

/-- Inner-product symmetry of `AdvectionDiffusion.quadSourceHessian`. -/
theorem inner_quadSourceHessian_eq (σ : ℝ) (A : D →L[ℝ] H) (u v : D) :
    ⟪quadSourceHessian F σ A u, v⟫_ℝ = ⟪u, quadSourceHessian F σ A v⟫_ℝ := by
  simp only [quadSourceHessian_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- `AdvectionDiffusion.quadSourceHessian` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_quadSourceHessian (σ : ℝ) (A : D →L[ℝ] H) :
    IsSelfAdjoint (quadSourceHessian F σ A) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (inner_quadSourceHessian_eq F σ A)).symm

/-- Diagonal quadratic-form identity for `AdvectionDiffusion.quadSourceHessian`. -/
theorem inner_quadSourceHessian_self (σ : ℝ) (A : D →L[ℝ] H) (h : D) :
    ⟪quadSourceHessian F σ A h, h⟫_ℝ = (1 / σ ^ 2) * ‖F h‖ ^ 2 + ‖A h‖ ^ 2 := by
  rw [quadSourceHessian_apply, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Exact second-order quadratic Taylor expansion of `AdvectionDiffusion.quadSourceObjective`. -/
theorem quadSourceObjective_sub_eq (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (A : D →L[ℝ] H)
    (mPrior m₀ m : D) :
    quadSourceObjective F d σ A mPrior m - quadSourceObjective F d σ A mPrior m₀ =
      ⟪quadSourceHessian F σ A m₀ - quadSourceRhs F d σ A mPrior, m - m₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪quadSourceHessian F σ A (m - m₀), m - m₀⟫_ℝ := by
  set h : D := m - m₀
  have hm : m = m₀ + h := (add_sub_cancel m₀ m).symm
  rw [hm, quadSourceObjective_def, quadSourceObjective_def, quadSourcePenalty_def,
    quadSourcePenalty_def, inner_quadSourceHessian_self]
  have hF_split : F (m₀ + h) - d = (F m₀ - d) + F h := by rw [map_add]; abel
  have hA_split : A (m₀ + h - mPrior) = A (m₀ - mPrior) + A h := by
    rw [show m₀ + h - mPrior = (m₀ - mPrior) + h by abel, map_add]
  have hgrad : quadSourceHessian F σ A m₀ - quadSourceRhs F d σ A mPrior =
      (1 / σ ^ 2) • F.adjoint (F m₀ - d) + A.adjoint (A (m₀ - mPrior)) := by
    rw [quadSourceHessian_apply, quadSourceRhs_def, map_sub, map_sub, map_sub, smul_sub]; abel
  rw [hF_split, hA_split, norm_add_sq_real, norm_add_sq_real, hgrad, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Fréchet derivative of `AdvectionDiffusion.quadSourceObjective` at `m₀ : D`. -/
theorem hasFDerivAt_quadSourceObjective (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (A : D →L[ℝ] H)
    (mPrior m₀ : D) :
    HasFDerivAt (quadSourceObjective F d σ A mPrior)
      ((innerSL ℝ) (quadSourceHessian F σ A m₀ - quadSourceRhs F d σ A mPrior)) m₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℝ := (1 / 2 : ℝ) * ‖quadSourceHessian F σ A‖ + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : D) (div_pos hc hM_pos)] with h hh
  have hh_lt : ‖h‖ < c / M := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hdiff : quadSourceObjective F d σ A mPrior (m₀ + h) - quadSourceObjective F d σ A mPrior m₀ -
      ((innerSL ℝ) (quadSourceHessian F σ A m₀ - quadSourceRhs F d σ A mPrior)) h =
      (1 / 2 : ℝ) * ⟪quadSourceHessian F σ A h, h⟫_ℝ := by
    have hexp := quadSourceObjective_sub_eq F d σ A mPrior m₀ (m₀ + h)
    rw [add_sub_cancel_left] at hexp; rw [innerSL_apply_apply]; linarith
  rw [hdiff, Real.norm_eq_abs]
  have hquad : |(1 / 2 : ℝ) * ⟪quadSourceHessian F σ A h, h⟫_ℝ| ≤ M * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |⟪quadSourceHessian F σ A h, h⟫_ℝ| ≤ ‖quadSourceHessian F σ A‖ * ‖h‖ ^ 2 := calc
      |⟪quadSourceHessian F σ A h, h⟫_ℝ| ≤ ‖quadSourceHessian F σ A h‖ * ‖h‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖quadSourceHessian F σ A‖ * ‖h‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right ((quadSourceHessian F σ A).le_opNorm h) (norm_nonneg h)
      _ = ‖quadSourceHessian F σ A‖ * ‖h‖ ^ 2 := by ring
    dsimp only [M]; nlinarith [sq_nonneg ‖h‖]
  calc |(1 / 2 : ℝ) * ⟪quadSourceHessian F σ A h, h⟫_ℝ| ≤ M * ‖h‖ ^ 2 := hquad
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hM_pos).mp hh_lt).le (norm_nonneg h)

/-- Necessary and sufficient first-order optimality condition (`0 < σ`): `mBar` minimizes
`quadSourceObjective` on `D` iff `quadSourceHessian F σ A mBar = quadSourceRhs F d σ A mPrior`. -/
theorem isMinOn_quadSourceObjective_iff (d : EuclideanSpace ℝ (Fin N_obs)) {σ : ℝ} (hσ : 0 < σ)
    (A : D →L[ℝ] H) (mPrior mBar : D) :
    IsMinOn (quadSourceObjective F d σ A mPrior) Set.univ mBar ↔
      quadSourceHessian F σ A mBar = quadSourceRhs F d σ A mPrior := by
  constructor
  · intro hmin
    set g : D := quadSourceHessian F σ A mBar - quadSourceRhs F d σ A mPrior
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    set b : ℝ := (1 / 2 : ℝ) * ⟪quadSourceHessian F σ A g, g⟫_ℝ
    have hb_nonneg : 0 ≤ b := by
      dsimp only [b]; rw [inner_quadSourceHessian_self]
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (one_div_nonneg.mpr (sq_pos_of_pos hσ).le) (sq_nonneg _)) (sq_nonneg _))
    have hstep : ∀ t : ℝ, 0 ≤ -t * ‖g‖ ^ 2 + t ^ 2 * b := fun t ↦ by
      have hle : quadSourceObjective F d σ A mPrior mBar ≤
          quadSourceObjective F d σ A mPrior (mBar - t • g) := hmin (mem_univ _)
      have hexp := quadSourceObjective_sub_eq F d σ A mPrior mBar (mBar - t • g)
      have hsub : mBar - t • g - mBar = (-t) • g := by rw [sub_sub_cancel_left, neg_smul]
      rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, map_smul,
        real_inner_smul_left, real_inner_smul_right] at hexp
      dsimp only [g, b] at hexp ⊢; nlinarith
    rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
    · have h1 := hstep 1; rw [← hb0] at h1; linarith
    · have ht := hstep (‖g‖ ^ 2 / (2 * b))
      have hval : -(‖g‖ ^ 2 / (2 * b)) * ‖g‖ ^ 2 + (‖g‖ ^ 2 / (2 * b)) ^ 2 * b =
          -(‖g‖ ^ 2) ^ 2 / (4 * b) := by field_simp [hb_pos.ne']; ring
      have hneg : -(‖g‖ ^ 2) ^ 2 / (4 * b) < 0 :=
        div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hg_pos)) (by linarith)
      linarith
  · intro heq m _
    change quadSourceObjective F d σ A mPrior mBar ≤ quadSourceObjective F d σ A mPrior m
    have hexp := quadSourceObjective_sub_eq F d σ A mPrior mBar m
    rw [heq, sub_self, inner_zero_left, zero_add, inner_quadSourceHessian_self] at hexp
    have hquad_nonneg :
        0 ≤ (1 / 2 : ℝ) * ((1 / σ ^ 2) * ‖F (m - mBar)‖ ^ 2 + ‖A (m - mBar)‖ ^ 2) :=
      mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (one_div_nonneg.mpr (sq_pos_of_pos hσ).le) (sq_nonneg _)) (sq_nonneg _))
    linarith

/-- Quantitative coercivity of `quadSourceHessian` when `0 < σ` and `c * ‖m‖ ≤ ‖A m‖`. -/
theorem le_inner_quadSourceHessian_self {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    {A : D →L[ℝ] H} (hA : ∀ m : D, c * ‖m‖ ≤ ‖A m‖) (m : D) :
    c ^ 2 * ‖m‖ ^ 2 ≤ ⟪quadSourceHessian F σ A m, m⟫_ℝ := by
  rw [inner_quadSourceHessian_self]
  have hF_nonneg : 0 ≤ (1 / σ ^ 2) * ‖F m‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (sq_pos_of_pos hσ).le) (sq_nonneg _)
  have hA_sq : c ^ 2 * ‖m‖ ^ 2 ≤ ‖A m‖ ^ 2 := calc
    c ^ 2 * ‖m‖ ^ 2 = (c * ‖m‖) ^ 2 := by ring
    _ ≤ ‖A m‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg m)) (hA m) 2
  linarith

/-- Coercivity (`IsCoercive`) of `(u, w) ↦ ⟪quadSourceHessian F σ A u, w⟫_ℝ` when `0 < σ` and `A`
is bounded below. -/
theorem isCoercive_inner_quadSourceHessian {σ : ℝ} (hσ : 0 < σ)
    {A : D →L[ℝ] H} (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) :
    IsCoercive ((innerSL ℝ).comp (quadSourceHessian F σ A)) := by
  obtain ⟨c, hc, hAc⟩ := hA
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun m ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, sq, mul_assoc] using
    le_inner_quadSourceHessian_self F hσ hc.le hAc m

/-- Continuous linear equivalence `D ≃L[ℝ] D` upgrading `AdvectionDiffusion.quadSourceHessian` when
`0 < σ` and `A` is bounded below (`∃ c > 0, ∀ m, c * ‖m‖ ≤ ‖A m‖`). -/
noncomputable def quadSourceHessianEquiv {σ : ℝ} (hσ : 0 < σ) (A : D →L[ℝ] H)
    (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) : D ≃L[ℝ] D :=
  (isCoercive_inner_quadSourceHessian F hσ hA).continuousLinearEquivOfBilin

theorem quadSourceHessianEquiv_def {σ : ℝ} (hσ : 0 < σ) (A : D →L[ℝ] H)
    (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) :
    quadSourceHessianEquiv F hσ A hA =
      (isCoercive_inner_quadSourceHessian F hσ hA).continuousLinearEquivOfBilin := rfl

@[simp, grind =]
theorem quadSourceHessianEquiv_apply {σ : ℝ} (hσ : 0 < σ) (A : D →L[ℝ] H)
    (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) (m : D) :
    quadSourceHessianEquiv F hσ A hA m = quadSourceHessian F σ A m := by
  apply ext_inner_right ℝ; intro w
  rw [quadSourceHessianEquiv_def, IsCoercive.continuousLinearEquivOfBilin_apply]; rfl

/-- Applying `quadSourceHessian` to `(quadSourceHessianEquiv ...).symm v` reproduces `v`. -/
@[grind =]
theorem quadSourceHessian_quadSourceHessianEquiv_symm {σ : ℝ} (hσ : 0 < σ) (A : D →L[ℝ] H)
    (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) (v : D) :
    quadSourceHessian F σ A ((quadSourceHessianEquiv F hσ A hA).symm v) = v := by
  rw [← quadSourceHessianEquiv_apply F hσ A hA, ContinuousLinearEquiv.apply_symm_apply]

/-- Closed-form characterization of global minimizers of `quadSourceObjective`. -/
theorem isMinOn_quadSourceObjective_iff_eq (d : EuclideanSpace ℝ (Fin N_obs)) {σ : ℝ} (hσ : 0 < σ)
    (A : D →L[ℝ] H) (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) (mPrior mBar : D) :
    IsMinOn (quadSourceObjective F d σ A mPrior) Set.univ mBar ↔
      mBar = (quadSourceHessianEquiv F hσ A hA).symm (quadSourceRhs F d σ A mPrior) := by
  rw [isMinOn_quadSourceObjective_iff F d hσ A mPrior mBar,
    ← quadSourceHessianEquiv_apply F hσ A hA mBar, ContinuousLinearEquiv.eq_symm_apply]

/-- Existence, uniqueness, and closed-form representation of the global minimizer of
`AdvectionDiffusion.quadSourceObjective` ($\mathcal{P}_D$) when `0 < σ` and `A` is bounded below. -/
theorem existsUnique_isMinOn_quadSourceObjective (d : EuclideanSpace ℝ (Fin N_obs)) {σ : ℝ}
    (hσ : 0 < σ) (A : D →L[ℝ] H) (hA : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖) (mPrior : D) :
    ∃! mBar : D, IsMinOn (quadSourceObjective F d σ A mPrior) Set.univ mBar :=
  ⟨(quadSourceHessianEquiv F hσ A hA).symm (quadSourceRhs F d σ A mPrior),
    (isMinOn_quadSourceObjective_iff_eq F d hσ A hA mPrior _).mpr rfl,
    fun m hm ↦ (isMinOn_quadSourceObjective_iff_eq F d hσ A hA mPrior m).mp hm⟩

end QuadSourceOptimality

/-! ### 5. Non-Degenerate Benchmarks and Line 377 Adjoint Counterexample -/

section Witnesses

/-- Concrete counterexample on `D = EuclideanSpace ℝ (Fin 2)` (`N_obs = 2`, `σ = 1`, `A = id`,
`mPrior = 0`) confirming that when `F` is non-self-adjoint, the unstarred vector
`(quadSourceHessianEquiv ...).symm ((1 / σ ^ 2) • F d + (A.comp A) mPrior)` printed in line 377 of
`arXiv:2511.02552v2` does not minimize `quadSourceObjective`. -/
theorem witness_quadSourceOptimality_ne_unstarred :
    let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let hA : ∃ c > 0, ∀ m : EuclideanSpace ℝ (Fin 2), c * ‖m‖ ≤ ‖A m‖ :=
      ⟨1, one_pos, fun m ↦ by simp [A]⟩
    let mUnstarred :=
      (quadSourceHessianEquiv F one_pos A hA).symm ((1 / (1 : ℝ) ^ 2) • F d + (A.comp A) 0)
    ¬ IsMinOn (quadSourceObjective F d 1 A 0) Set.univ mUnstarred := by
  intro F A d hA mUnstarred hmin
  have heq := (isMinOn_quadSourceObjective_iff_eq F d one_pos A hA 0 mUnstarred).mp hmin
  have hrhs_eq : (1 / (1 : ℝ) ^ 2) • F d + (A.comp A) 0 = quadSourceRhs F d 1 A 0 :=
    (quadSourceHessianEquiv F one_pos A hA).symm.injective heq
  simp only [quadSourceRhs_def, one_pow, div_one, one_smul, map_zero, add_zero] at hrhs_eq
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, e₁⟫_ℝ) hrhs_eq
  rw [ContinuousLinearMap.adjoint_inner_left] at hinner
  have h1 : ⟪F d, e₁⟫_ℝ = 1 := by
    simp [F, d, e₁, inner_add_left, EuclideanSpace.inner_single_left]
  have h2 : ⟪d, F e₁⟫_ℝ = -1 := by
    simp [F, d, e₁, inner_add_right, EuclideanSpace.inner_single_left]
  linarith

/-- Concrete infinite-dimensional Hilbert-space instantiation of
`AdvectionDiffusion.quadSourceObjective` on `L²((0, 1))`
(`MeasureTheory.Lp ℝ 2 (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo 0 1))`) with
coercive self-adjoint penalty operator `A = (8 : ℝ) • ContinuousLinearMap.id ℝ _`, unit spatial
average sensor `F`, and measurement `d = 65 e₀`: `quadSourceObjective` admits a unique global
minimizer `u₀ ≠ 0` given explicitly by the constant-$1$ function in `L²((0, 1))`, while `0` is
strictly suboptimal. -/
theorem witness_quadSourceObjective_lp_Ioo :
    let μ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
    let D := Lp ℝ 2 μ
    let A : D →L[ℝ] D := (8 : ℝ) • ContinuousLinearMap.id ℝ D
    ∃ (F : D →L[ℝ] EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 1)) (u₀ : D),
      IsSelfAdjoint A ∧ u₀ ≠ 0 ∧
      IsMinOn (quadSourceObjective F d 1 A 0) Set.univ u₀ ∧
      (∀ m : D, IsMinOn (quadSourceObjective F d 1 A 0) Set.univ m → m = u₀) ∧
      ¬ IsMinOn (quadSourceObjective F d 1 A 0) Set.univ 0 := by
  intro μ D A
  have hFin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  let u₀ : D := (memLp_const (μ := μ) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hae : (fun x : ℝ ↦ ⟪u₀ x, u₀ x⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(memLp_const (μ := μ) (1 : ℝ)).coeFn_toLp] with x hx
      change u₀ x * u₀ x = 1; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hu₀_inner, h0, inner_zero_left])
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let F : D →L[ℝ] EuclideanSpace ℝ (Fin 1) := (innerSL ℝ u₀).smulRight e₀
  let d : EuclideanSpace ℝ (Fin 1) := (65 : ℝ) • e₀
  have hF_adj : ∀ y : EuclideanSpace ℝ (Fin 1), F.adjoint y = (y 0) • u₀ := fun y ↦ by
    apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [F, e₀, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun m ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [A, _root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hA_coer : ∃ c > 0, ∀ m : D, c * ‖m‖ ≤ ‖A m‖ :=
    ⟨8, by norm_num, fun m ↦ by simp [A, norm_smul]⟩
  have hHu₀ : quadSourceHessian F 1 A u₀ = quadSourceRhs F d 1 A 0 := by
    have hadjA : A.adjoint = A := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA_sa.star_eq
    rw [quadSourceHessian_apply, quadSourceRhs_def, hadjA, hF_adj, hF_adj]
    have hd0 : d 0 = 65 := by simp [d, e₀]
    have hFu0 : (F u₀) 0 = 1 := by
      change (⟪u₀, u₀⟫_ℝ • e₀) 0 = 1; rw [hu₀_inner, one_smul]; simp [e₀]
    rw [hd0, hFu0]
    simp only [A, one_pow, div_one, one_smul, map_zero, add_zero, _root_.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    nth_rw 1 [← one_smul ℝ u₀]; rw [← add_smul]; norm_num
  have hu₀_min : IsMinOn (quadSourceObjective F d 1 A 0) Set.univ u₀ :=
    (isMinOn_quadSourceObjective_iff F d one_pos A 0 u₀).mpr hHu₀
  have huniq : ∀ m : D, IsMinOn (quadSourceObjective F d 1 A 0) Set.univ m → m = u₀ := by
    intro m hm
    obtain ⟨_, _, hU⟩ := existsUnique_isMinOn_quadSourceObjective F d one_pos A hA_coer 0
    exact (hU m hm).trans (hU u₀ hu₀_min).symm
  exact ⟨F, d, u₀, hA_sa, hu₀_ne, hu₀_min, huniq, fun h0_min ↦ hu₀_ne (huniq 0 h0_min).symm⟩

end Witnesses

end AdvectionDiffusion
end Papers.arxiv_2511_02552
