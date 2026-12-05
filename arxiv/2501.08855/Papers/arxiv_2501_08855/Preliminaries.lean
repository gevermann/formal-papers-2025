module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mohebujjaman, Mengying Xiao, Cheng
   Zhang, "A simple-to-implement nonlinear preconditioning of Newton's method for solving the
   steady Navier-Stokes equations", arXiv:2501.08855, https://arxiv.org/abs/2501.08855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Decomposition
public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Mathematical Preliminaries, Picard–Newton Method, and Anderson Acceleration Residual Bounds

Under standard Lean axioms, this module formalizes Section 2 of Muhammad Mohebujjaman,
Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's
method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`):

1. **Function spaces, Temam trilinear bounds, polarization, and Young's inequality**:
   bridges the continuous velocity--pressure spaces $(Q, X, V)$ and discretely divergence-free
   finite element subspaces $V_h \le H^1_0(\Omega; \mathbb{R}^d)$ to
   `TauCeti.PDE.l2ZeroMeanSubmodule`, `TauCeti.PDE.SobolevH10Vec`,
   `TauCeti.PDE.solenoidalH10Submodule`, and `TauCeti.PDE.discretelyDivFreeSubmodule`, establishes
   uniform domain-level Temam skew-symmetry and gradient boundedness across all velocity
   submodules, and proves the polarization identity and Young's inequality for general
   inner-product forms and Hilbert spaces.
2. **Steady Navier–Stokes preliminaries, Newton linearization, and Picard–Newton iteration**:
   formalizes the Newton step variational equation, proves coercivity and well-posedness of the
   Newton step operator $g_N$ on both finite-dimensional Galerkin spaces and the complete Hilbert
   solenoidal space `solenoidalH10Submodule Ω` via Lax–Milgram, and establishes global energy
   stability and global quadratic convergence of the two-step Picard–Newton method
   $g_{PN} = g_N \circ g_P$ under the small-data condition $\sigma = M \nu^{-2} \|f\|_{-1} < 1$.
3. **Anderson acceleration preliminaries and Pollock–Rebholz one-step residual estimate**:
   connects the windowed Anderson acceleration optimization problem, damping update, and gain
   factor $\theta_k$ to `IsAndersonMinimizer`, `andersonStep`, and `andersonGain`, and proves the
   one-step $C^{1,1}$ contraction residual bound both for general depth $m$ (under consecutive
   residual-difference conditioning / linear independence) and unconditionally at depth $m = 1$.

## Main declarations (in `Papers.«arxiv-2501.08855»`)

- **Function spaces & elementary Hilbert inequalities**: `discretelyDivFreeH10Submodule`,
  `discretelyDivFreeH10Submodule_top_eq_solenoidal`, `exists_temam_grad_bound`,
  `two_mul_apply_eq_formNorm_sq_sub`, `apply_le_young_formNorm`.
- **Newton step & well-posedness**: `IsNewtonNSStep`,
  `isNewtonNSStep_self_iff_isWeakSteadyNSSolution`, `eq_of_isNewtonNSStep`,
  `existsUnique_isNewtonNSStep`, `newtonNSMap`, `newtonContinuousBilin`,
  `isCoercive_newtonContinuousBilin`, `hilbertNewtonNSMap`, `solenoidalNewtonNSMap`,
  `galerkinNewtonNSMap`.
- **Picard–Newton method (`g_N ∘ g_P`)**: `IsPicardNewtonStep`, `IsPicardNewtonTrajectory`,
  `picardNewtonMap`, `solenoidalPicardNewtonMap`, `galerkinPicardNewtonMap`,
  `formNorm_le_of_isNewtonNSStep`, `formNorm_le_of_isPicardNewtonStep`,
  `formNorm_sub_le_sq_of_isNewtonNSStep`, `formNorm_sub_le_sq_of_isPicardNewtonStep`.
- **Anderson acceleration & Pollock–Rebholz one-step residual bound**: `andersonSuffixSum`,
  `andersonGain_pos_of_affineComb_ne_zero`, `pollockRebholz_residual_bound_on`,
  `pollockRebholz_residual_bound`, `pollockRebholz_residual_bound_of_linearIndependent`,
  `pollockRebholz_residual_bound_depth_one`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 2 (lines 233–386).
- Equations `\eqref{bsym}`, `\eqref{bstarbound}`, `\eqref{eqn:polar}`, `\eqref{eqn:youn}`:
  `discretelyDivFreeH10Submodule`, `discretelyDivFreeH10Submodule_top_eq_solenoidal`,
  `galerkinTemamForm_self_eq_zero_bridge`, `exists_temam_grad_bound`,
  `two_mul_apply_eq_formNorm_sq_sub`, `two_mul_real_inner_eq_norm_sq_sub`,
  `apply_le_young_formNorm`, `real_inner_le_young`.
- Equations `\eqref{weakNS}`, `\eqref{nsstab}`, `\eqref{wp}`, `\eqref{wn}`, `\eqref{pnstable}` and
  Algorithm `\label{alg:pn}`: `IsNewtonNSStep`, `newtonNSMap`, `hilbertNewtonNSMap`,
  `solenoidalNewtonNSMap`, `galerkinNewtonNSMap`, `IsPicardNewtonStep`,
  `IsPicardNewtonTrajectory`, `picardNewtonMap`, `solenoidalPicardNewtonMap`,
  `galerkinPicardNewtonMap`, `formNorm_le_of_isPicardNewtonStep`,
  `formNorm_sub_le_sq_of_isPicardNewtonStep`.
- Equations `\eqref{eqn:opt-v0}`, `\eqref{eqn:update-v0}`, `\eqref{thetadef}`, `\eqref{eqn:tgenm}`:
  `andersonGain_mem_Icc_of_isAndersonMinimizer`, `andersonGain_pos_of_affineComb_ne_zero`,
  `pollockRebholz_residual_bound_on`, `pollockRebholz_residual_bound`,
  `pollockRebholz_residual_bound_of_linearIndependent`, `pollockRebholz_residual_bound_depth_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 2: Function Spaces, Temam Form Bounds, Polarization, and Young's Inequality -/

section FunctionSpacesAndTemam

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_p1 :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_p1 :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_p1 :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_p1 :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_p1 :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Conforming discretely divergence-free velocity subspace embedded directly in
`SobolevH10Vec Ω`, consisting of all `u ∈ Xh` whose weak divergence is `L²`-orthogonal to every
discrete pressure `q ∈ Qh`. -/
def discretelyDivFreeH10Submodule (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) : Submodule ℝ (SobolevH10Vec Ω) :=
  (discretelyDivFreeSubmodule Xh Qh).map Xh.subtype
lemma discretelyDivFreeH10Submodule_def (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    discretelyDivFreeH10Submodule Xh Qh =
      (discretelyDivFreeSubmodule Xh Qh).map Xh.subtype := by rfl
@[simp, grind =]
lemma mem_discretelyDivFreeH10Submodule_iff {Xh : Submodule ℝ (SobolevH10Vec Ω)}
    {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)} {u : SobolevH10Vec Ω} :
    u ∈ discretelyDivFreeH10Submodule Xh Qh ↔
      u ∈ Xh ∧ ∀ q ∈ Qh, ⟪sobolevDivH10L u, q.1⟫_ℝ = 0 := by
  rw [discretelyDivFreeH10Submodule_def, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ ⟨v.2, (mem_discretelyDivFreeSubmodule_iff Xh Qh v).mp hv⟩,
    fun ⟨hu, hdiv⟩ ↦ ⟨⟨u, hu⟩, (mem_discretelyDivFreeSubmodule_iff Xh Qh ⟨u, hu⟩).mpr hdiv, rfl⟩⟩

/-- When `Xh` is finite-dimensional, `discretelyDivFreeH10Submodule Xh Qh` is finite-dimensional. -/
instance instFiniteDimensionalDiscretelyDivFreeH10Submodule
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Xh]
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    FiniteDimensional ℝ (discretelyDivFreeH10Submodule Xh Qh) := by
  rw [discretelyDivFreeH10Submodule_def]; infer_instance

/-- On a bounded open set `Ω ⊆ ℝ^d`, taking `Xh = ⊤` and `Qh = ⊤` in
`discretelyDivFreeH10Submodule` recovers `solenoidalH10Submodule Ω`. -/
theorem discretelyDivFreeH10Submodule_top_eq_solenoidal
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    discretelyDivFreeH10Submodule (⊤ : Submodule ℝ (SobolevH10Vec Ω))
      (⊤ : Submodule ℝ (l2ZeroMeanSubmodule Ω)) = solenoidalH10Submodule Ω := by
  ext u
  rw [mem_discretelyDivFreeH10Submodule_iff, mem_solenoidalH10Submodule_iff_inner_l2ZeroMean hb]
  simp

/-- Skew-symmetry $b^*(u, v, v) = 0$ of the restricted Temam trilinear form on any velocity
submodule `V ≤ SobolevH10Vec Ω`. -/
theorem galerkinTemamForm_self_eq_zero_bridge
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (V : Submodule ℝ (SobolevH10Vec Ω)) (u v : V) :
    galerkinTemamForm hb hd1 hd3 V u v v = 0 :=
  galerkinTemamForm_self_eq_zero hb hd1 hd3 V u v

/-- Uniform domain-level trilinear gradient bound on bounded open `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`): there
exists `M > 0` depending only on `Ω` such that
$|b^*(v, w, z)| \le M \|\nabla v\| \|\nabla w\| \|\nabla z\|$ holds on `SobolevH10Vec Ω` and on
every velocity submodule `V ≤ SobolevH10Vec Ω`. -/
theorem exists_temam_grad_bound (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ M > 0,
      (∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
        M * formNorm (velocityGradForm Ω) v * formNorm (velocityGradForm Ω) w *
          formNorm (velocityGradForm Ω) z) ∧
      (∀ (V : Submodule ℝ (SobolevH10Vec Ω)) (v w z : V), |galerkinTemamForm hb hd1 hd3 V v w z| ≤
        M * formNorm (galerkinGradForm V) v * formNorm (galerkinGradForm V) w *
          formNorm (galerkinGradForm V) z) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  obtain ⟨M, hM_pos, _, hM⟩ := exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp
  exact ⟨M, hM_pos, hM, fun V v w z ↦ by
    simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq] using hM v.1 w.1 z.1⟩

/-- One-sided trilinear gradient inequality
$b^*(v, w, z) \le M \|\nabla v\| \|\nabla w\| \|\nabla z\|$ on `V ≤ SobolevH10Vec Ω`. -/
theorem galerkinTemamForm_le_of_temam_bound
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {M : ℝ} (hM : ∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
      M * formNorm (velocityGradForm Ω) v * formNorm (velocityGradForm Ω) w *
        formNorm (velocityGradForm Ω) z)
    (V : Submodule ℝ (SobolevH10Vec Ω)) (v w z : V) :
    galerkinTemamForm hb hd1 hd3 V v w z ≤
      M * formNorm (galerkinGradForm V) v * formNorm (galerkinGradForm V) w *
        formNorm (galerkinGradForm V) z :=
  (le_abs_self _).trans (by
    simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq] using hM v.1 w.1 z.1)

end FunctionSpacesAndTemam

section PolarizationAndYoung

/-- Polarization identity $2 A(u, v) = \|u\|_A^2 + \|v\|_A^2 - \|u - v\|_A^2$ for any
inner-product form $A$ on a real vector space $E$. -/
theorem two_mul_apply_eq_formNorm_sq_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (u v : E) :
    2 * A u v = formNorm A u ^ 2 + formNorm A v ^ 2 - formNorm A (u - v) ^ 2 := by
  linarith [formNorm_sub_sq hA u v]

/-- Half-scaled polarization identity
$A(u, v) = \frac{1}{2} (\|u\|_A^2 + \|v\|_A^2 - \|u - v\|_A^2)$ for any inner-product form $A$. -/
private lemma apply_eq_half_formNorm_sq_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (u v : E) :
    A u v = (1 / 2 : ℝ) * (formNorm A u ^ 2 + formNorm A v ^ 2 - formNorm A (u - v) ^ 2) := by
  linarith [two_mul_apply_eq_formNorm_sq_sub hA u v]

/-- Polarization identity $2 \langle u, v \rangle_{\mathbb{R}} = \|u\|^2 + \|v\|^2 - \|u - v\|^2$
in any real inner-product space. -/
theorem two_mul_real_inner_eq_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  simpa [formNorm_innerₗ] using two_mul_apply_eq_formNorm_sq_sub (isInnerProductForm_innerₗ H) u v

/-- Scalar weighted Young inequality $a b \le \frac{\epsilon}{2} a^2 + \frac{1}{2 \epsilon} b^2$
for all $a, b \in \mathbb{R}$ and $\epsilon > 0$. -/
theorem mul_le_young {a b ε : ℝ} (hε : 0 < ε) : a * b ≤ ε / 2 * a ^ 2 + 1 / (2 * ε) * b ^ 2 := by
  have : (ε / 2 * a ^ 2 + 1 / (2 * ε) * b ^ 2) - a * b = (ε * a - b) ^ 2 / (2 * ε) := by
    field_simp [hε.ne']; ring
  linarith [div_nonneg (sq_nonneg (ε * a - b)) (by positivity : 0 ≤ 2 * ε)]

/-- Absolute Young inequality $|A(u, v)| \le \frac{\epsilon}{2} \|u\|_A^2 +
\frac{1}{2 \epsilon} \|v\|_A^2$ for any inner-product form $A$ and $\epsilon > 0$. -/
theorem abs_apply_le_young_formNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {ε : ℝ} (hε : 0 < ε) (u v : E) :
    |A u v| ≤ ε / 2 * formNorm A u ^ 2 + 1 / (2 * ε) * formNorm A v ^ 2 :=
  (abs_apply_le_formNorm_mul hA u v).trans (mul_le_young hε)

/-- Young's inequality $A(u, v) \le \frac{\epsilon}{2} \|u\|_A^2 + \frac{1}{2 \epsilon} \|v\|_A^2$
for any inner-product form $A$ and $\epsilon > 0$. -/
theorem apply_le_young_formNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {ε : ℝ} (hε : 0 < ε) (u v : E) :
    A u v ≤ ε / 2 * formNorm A u ^ 2 + 1 / (2 * ε) * formNorm A v ^ 2 :=
  (le_abs_self (A u v)).trans (abs_apply_le_young_formNorm hA hε u v)

/-- Young's inequality $\langle u, v \rangle_{\mathbb{R}} \le \frac{\epsilon}{2} \|u\|^2 +
\frac{1}{2 \epsilon} \|v\|^2$ in any real inner-product space for $\epsilon > 0$. -/
theorem real_inner_le_young {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ε : ℝ} (hε : 0 < ε) (u v : H) : ⟪u, v⟫_ℝ ≤ ε / 2 * ‖u‖ ^ 2 + 1 / (2 * ε) * ‖v‖ ^ 2 := by
  simpa [formNorm_innerₗ] using apply_le_young_formNorm (isInnerProductForm_innerₗ H) hε u v

/-- Polarization identity specialized to `velocityGradForm Ω` on bounded open sets. -/
theorem two_mul_velocityGradForm_eq_sub_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u v : SobolevH10Vec Ω) :
    2 * velocityGradForm Ω u v = formNorm (velocityGradForm Ω) u ^ 2 +
      formNorm (velocityGradForm Ω) v ^ 2 - formNorm (velocityGradForm Ω) (u - v) ^ 2 :=
  two_mul_apply_eq_formNorm_sq_sub (isInnerProductForm_velocityGradForm hb) u v

/-- Young's inequality specialized to `velocityGradForm Ω` on bounded open sets. -/
theorem velocityGradForm_le_young {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ε : ℝ} (hε : 0 < ε)
    (u v : SobolevH10Vec Ω) : velocityGradForm Ω u v ≤ ε / 2 * formNorm (velocityGradForm Ω) u ^ 2 +
      1 / (2 * ε) * formNorm (velocityGradForm Ω) v ^ 2 :=
  apply_le_young_formNorm (isInnerProductForm_velocityGradForm hb) hε u v

end PolarizationAndYoung

/-! ### Section 2.1: Steady NSE Stability, Newton Step Well-Posedness, and Operators -/

section SteadyNSBridges

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_p2 :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_p2 :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_p2 :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_p2 :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_p2 :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Unconditional energy stability $\|\nabla u\| \le \nu^{-1} \|f\|_{V'}$ for any weak steady
Navier–Stokes solution on `solenoidalH10Submodule Ω`. -/
theorem formNorm_le_of_solenoidalSteadyNS
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    {u : solenoidalH10Submodule Ω}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) u ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap := by
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  refine formNorm_le_dualFormNorm_of_isWeakSteadyNSSolution
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν
    ⟨‖f‖ * c⁻¹, fun v ↦ ?_⟩
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ u u) hsol
  calc
    |f.toLinearMap v| = ‖f v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
    _ ≤ ‖f‖ * (c⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)
      rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe, le_inv_mul_iff₀ hc_pos]
      exact hc_bd v.1
    _ = ‖f‖ * c⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v := by ring

/-- Unconditional energy stability $\|\nabla u_h\| \le \nu^{-1} \|f\|_{V_h'}$ for any finite-element
Galerkin weak steady Navier–Stokes solution on `Vh ≤ SobolevH10Vec Ω`. -/
theorem formNorm_le_of_galerkinSteadyNS
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u) :
    formNorm (galerkinGradForm Vh) u ≤ ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f :=
  formNorm_le_dualFormNorm_of_isWeakSteadyNSSolution
    (isInnerProductForm_galerkinGradForm hb Vh) hν
    (dualFormNorm_bddAbove_of_finiteDimensional (isInnerProductForm_galerkinGradForm hb Vh) f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u u) hsol

end SteadyNSBridges

section NewtonStep

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Variational Newton step predicate for the steady Navier–Stokes equations: `uNext` is a Newton
update linearized around `uHat` if for every test vector `v`,
$\nu A(u_{\mathrm{next}}, v) + b^*(\hat{u}, u_{\mathrm{next}}, v) +
b^*(u_{\mathrm{next}}, \hat{u}, v) - b^*(\hat{u}, \hat{u}, v) = f(v)$. -/
def IsNewtonNSStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat uNext : Vh) : Prop :=
  ∀ v : Vh, ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v
lemma isNewtonNSStep_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat uNext : Vh) :
    IsNewtonNSStep A bStar ν f uHat uNext = ∀ v : Vh,
      ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v := by rfl
@[simp, grind =]
lemma isNewtonNSStep_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uHat uNext : Vh} :
    IsNewtonNSStep A bStar ν f uHat uNext ↔ ∀ v : Vh,
      ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v := by rfl

/-- Fixed points of the Newton step relation coincide unconditionally with weak steady
Navier–Stokes solutions. -/
theorem isNewtonNSStep_self_iff_isWeakSteadyNSSolution {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {u : Vh} :
    IsNewtonNSStep A bStar ν f u u ↔ IsWeakSteadyNSSolution A bStar ν f u := by
  simp only [isNewtonNSStep_iff, isWeakSteadyNSSolution_iff]
  exact forall_congr' fun v ↦ by ring_nf

/-- Quadratic defect reformulation of `IsNewtonNSStep`:
$\nu A(u_{\mathrm{next}}, v) + b^*(u_{\mathrm{next}}, u_{\mathrm{next}}, v) -
b^*(u_{\mathrm{next}} - \hat{u}, u_{\mathrm{next}} - \hat{u}, v) = f(v)$. -/
theorem isNewtonNSStep_iff_sub_self_convective {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uHat uNext : Vh} :
    IsNewtonNSStep A bStar ν f uHat uNext ↔ ∀ v : Vh,
      ν * A uNext v + bStar uNext uNext v - bStar (uNext - uHat) (uNext - uHat) v = f v := by
  rw [isNewtonNSStep_iff]; refine forall_congr' fun v ↦ ?_
  have hb : bStar (uNext - uHat) (uNext - uHat) v =
      bStar uNext uNext v - bStar uNext uHat v - bStar uHat uNext v + bStar uHat uHat v := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hb]; constructor <;> intro h <;> linarith

/-- Positive non-vacuity witness for `IsNewtonNSStep` on $\mathbb{R}$. -/
lemma exists_isNewtonNSStep :
    ∃ uHat uNext : ℝ, IsNewtonNSStep (LinearMap.mul ℝ ℝ)
      (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 1 LinearMap.id uHat uNext := ⟨0, 1, fun v ↦ by simp⟩

/-- Negative non-tautology witness for `IsNewtonNSStep` on $\mathbb{R}$. -/
lemma exists_not_isNewtonNSStep :
    ∃ uHat uNext : ℝ, ¬ IsNewtonNSStep (LinearMap.mul ℝ ℝ)
      (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 1 LinearMap.id uHat uNext :=
  ⟨0, 0, fun h ↦ by have h1 := h 1; norm_num at h1⟩

/-- Coercivity lower bound in `formNorm A` for the linearized Newton bilinear operator: whenever
$b^*(\hat{u}, v, v) = 0$ and $|b^*(v, \hat{u}, v)| \le M \|v\|_A \|\hat{u}\|_A \|v\|_A$,
$\nu (1 - M \nu^{-1} \|\hat{u}\|_A) \|v\|_A^2 \le
\nu A(v, v) + b^*(\hat{u}, v, v) + b^*(v, \hat{u}, v)$ for $\nu > 0$. -/
theorem newton_bilin_coercive_formNorm {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) {uHat : Vh}
    (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (v : Vh) :
    ν * (1 - M * ν⁻¹ * formNorm A uHat) * formNorm A v ^ 2 ≤
      ν * A v v + bStar uHat v v + bStar v uHat v := by
  rw [hskew v, add_zero, ← formNorm_sq hA v]
  have hlow := neg_le_of_abs_le (hb v)
  have hident : ν * (1 - M * ν⁻¹ * formNorm A uHat) * formNorm A v ^ 2 =
      ν * formNorm A v ^ 2 - M * formNorm A v * formNorm A uHat * formNorm A v := by
    field_simp [hν.ne']
  linarith

/-- Sufficient condition for $M \nu^{-1} \|\hat{u}\|_A < 1$ under $\|\hat{u}\|_A \le C_A \nu^{-1} F$
and $C_A \sigma < 1$ ($\sigma = M \nu^{-2} F$). -/
theorem mul_inv_formNorm_lt_one_of_le_mul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {M ν F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) {uHat : Vh}
    (huHat : formNorm A uHat ≤ C_A * (ν⁻¹ * F)) (hσ : oseenKappa M ν F * C_A < 1) :
    M * ν⁻¹ * formNorm A uHat < 1 := by
  have h1 := mul_le_mul_of_nonneg_left huHat (mul_nonneg hM (inv_nonneg.mpr hν.le))
  have h2 : M * ν⁻¹ * (C_A * (ν⁻¹ * F)) = oseenKappa M ν F * C_A := by rw [oseenKappa_def]; ring
  linarith

/-- Specialization of `mul_inv_formNorm_lt_one_of_le_mul` to $C_A = 1$. -/
theorem mul_inv_formNorm_lt_one_of_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {M ν F : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) {uHat : Vh}
    (huHat : formNorm A uHat ≤ ν⁻¹ * F) (hσ : oseenKappa M ν F < 1) :
    M * ν⁻¹ * formNorm A uHat < 1 :=
  mul_inv_formNorm_lt_one_of_le_mul hν hM (C_A := 1) (by simpa using huHat) (by simpa using hσ)

/-- Uniqueness of the Newton step update `uNext` from `uHat` whenever
$M \nu^{-1} \|\hat{u}\|_A < 1$. -/
theorem eq_of_isNewtonNSStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} {uHat u₁ u₂ : Vh} (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (hsmall : M * ν⁻¹ * formNorm A uHat < 1)
    (h₁ : IsNewtonNSStep A bStar ν f uHat u₁) (h₂ : IsNewtonNSStep A bStar ν f uHat u₂) :
    u₁ = u₂ := by
  set e : Vh := u₁ - u₂
  have heq : ν * A e e + bStar uHat e e + bStar e uHat e = 0 := by
    have hsub : (ν * A u₁ e + bStar uHat u₁ e + bStar u₁ uHat e - bStar uHat uHat e) -
        (ν * A u₂ e + bStar uHat u₂ e + bStar u₂ uHat e - bStar uHat uHat e) = 0 := by
      rw [h₁ e, h₂ e, sub_self]
    simp only [e, map_sub, LinearMap.sub_apply] at hsub ⊢; linarith
  have hcoerc := newton_bilin_coercive_formNorm hA hν hskew hb e
  rw [heq] at hcoerc
  have h0 : formNorm A e ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hcoerc (mul_pos hν (sub_pos.mpr hsmall))) (sq_nonneg _)
  exact sub_eq_zero.mp ((formNorm_eq_zero_iff hA).mp (sq_eq_zero_iff.mp h0))

/-- Finite-dimensional existence and uniqueness of the Newton step update `uNext` from `uHat`
whenever $M \nu^{-1} \|\hat{u}\|_A < 1$. -/
theorem existsUnique_isNewtonNSStep [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν)
    {uHat : Vh} (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (hsmall : M * ν⁻¹ * formNorm A uHat < 1) (f : Vh →ₗ[ℝ] ℝ) :
    ∃! uNext : Vh, IsNewtonNSStep A bStar ν f uHat uNext := by
  let T : Vh →ₗ[ℝ] (Vh →ₗ[ℝ] ℝ) := ν • A + bStar uHat + bStar.flip uHat
  have hT_apply : ∀ u v : Vh, T u v = ν * A u v + bStar uHat u v + bStar u uHat v :=
    fun u v ↦ by simp [T, add_assoc]
  have hc_pos : 0 < ν * (1 - M * ν⁻¹ * formNorm A uHat) := mul_pos hν (sub_pos.mpr hsmall)
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have h0 : T u u = 0 := by rw [hu]; rfl
    have hcoerc := newton_bilin_coercive_formNorm hA hν hskew hb u
    rw [hT_apply] at h0; rw [h0] at hcoerc
    exact (formNorm_eq_zero_iff hA).mp
      (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hcoerc hc_pos) (sq_nonneg _)))
  have hfinrank := (Subspace.dual_finrank_eq (K := ℝ) (V := Vh)).symm
  obtain ⟨uNext, huNext⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hT_inj
      (f + bStar uHat uHat)
  have hsol : IsNewtonNSStep A bStar ν f uHat uNext := fun v ↦ by
    have hv := DFunLike.congr_fun huNext v; rw [hT_apply, LinearMap.add_apply] at hv; linarith
  exact ⟨uNext, hsol, fun u hu ↦ eq_of_isNewtonNSStep hA hν hskew hb hsmall hu hsol⟩

/-- Solution map $g_N : V_h \to V_h$ for the Newton Navier–Stokes step, returning the unique
solution of `IsNewtonNSStep` whenever one exists uniquely and defaulting to `0` otherwise. -/
def newtonNSMap (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat : Vh) : Vh :=
  @dite Vh (∃! uNext : Vh, IsNewtonNSStep A bStar ν f uHat uNext)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
lemma newtonNSMap_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat : Vh) : newtonNSMap A bStar ν f uHat =
      @dite Vh (∃! uNext : Vh, IsNewtonNSStep A bStar ν f uHat uNext)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- General specification of `newtonNSMap` whenever `IsNewtonNSStep` is uniquely solvable. -/
theorem newtonNSMap_spec_of_existsUnique {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uHat : Vh}
    (hex : ∃! uNext : Vh, IsNewtonNSStep A bStar ν f uHat uNext) :
    IsNewtonNSStep A bStar ν f uHat (newtonNSMap A bStar ν f uHat) := by
  rw [newtonNSMap_def]; split_ifs; exact hex.choose_spec.1

/-- General uniqueness characterization of `newtonNSMap` under unique solvability. -/
theorem eq_newtonNSMap_of_existsUnique {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uHat uNext : Vh}
    (hex : ∃! uNext : Vh, IsNewtonNSStep A bStar ν f uHat uNext)
    (hstep : IsNewtonNSStep A bStar ν f uHat uNext) : uNext = newtonNSMap A bStar ν f uHat := by
  rw [newtonNSMap_def]; split_ifs; exact hex.choose_spec.2 uNext hstep

/-- On finite-dimensional `Vh`, `newtonNSMap` satisfies `IsNewtonNSStep` whenever
$M \nu^{-1} \|\hat{u}\|_A < 1$. -/
theorem newtonNSMap_spec [FiniteDimensional ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν)
    {uHat : Vh} (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (hsmall : M * ν⁻¹ * formNorm A uHat < 1) (f : Vh →ₗ[ℝ] ℝ) :
    IsNewtonNSStep A bStar ν f uHat (newtonNSMap A bStar ν f uHat) :=
  newtonNSMap_spec_of_existsUnique (existsUnique_isNewtonNSStep hA hν hskew hb hsmall f)

/-- On finite-dimensional `Vh`, any solution of `IsNewtonNSStep` with
$M \nu^{-1} \|\hat{u}\|_A < 1$ equals `newtonNSMap A bStar ν f uHat`. -/
theorem eq_newtonNSMap_of_isNewtonNSStep [FiniteDimensional ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} {uHat uNext : Vh} (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (hsmall : M * ν⁻¹ * formNorm A uHat < 1) (hstep : IsNewtonNSStep A bStar ν f uHat uNext) :
    uNext = newtonNSMap A bStar ν f uHat :=
  eq_newtonNSMap_of_existsUnique (existsUnique_isNewtonNSStep hA hν hskew hb hsmall f) hstep

end NewtonStep

section HilbertNewtonStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linearized Newton bilinear form
$(u, v) \mapsto \nu A(u, v) + b^*(\hat{u}, u, v) + b^*(u, \hat{u}, v)$ on $H$. -/
def newtonContinuousBilin (A : H →L[ℝ] H →L[ℝ] ℝ) (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ)
    (ν : ℝ) (uHat : H) : H →L[ℝ] H →L[ℝ] ℝ :=
  ν • A + bStar uHat + bStar.flip uHat
lemma newtonContinuousBilin_def (A : H →L[ℝ] H →L[ℝ] ℝ) (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ)
    (ν : ℝ) (uHat : H) :
    newtonContinuousBilin A bStar ν uHat = ν • A + bStar uHat + bStar.flip uHat := by rfl
@[simp, grind =]
lemma newtonContinuousBilin_apply (A : H →L[ℝ] H →L[ℝ] ℝ) (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ)
    (ν : ℝ) (uHat u v : H) :
    newtonContinuousBilin A bStar ν uHat u v = ν * A u v + bStar uHat u v + bStar u uHat v := by
  simp [newtonContinuousBilin_def, add_assoc]

/-- Coercivity of `newtonContinuousBilin` on $H$: whenever $A$ agrees with an inner-product form
$A_0$, $c \|v\| \|v\| \le A(v, v)$ ($c > 0$), $\nu > 0$, $b^*(\hat{u}, v, v) = 0$,
$|b^*(v, \hat{u}, v)| \le M \|v\|_{A_0} \|\hat{u}\|_{A_0} \|v\|_{A_0}$, and
$M \nu^{-1} \|\hat{u}\|_{A_0} < 1$, `newtonContinuousBilin A bStar ν uHat` is coercive. -/
theorem isCoercive_newtonContinuousBilin {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {A₀ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hA₀ : IsInnerProductForm A₀) (hA_eq : ∀ u v : H, A u v = A₀ u v)
    {ν c M : ℝ} (hν : 0 < ν) (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ * ‖v‖ ≤ A v v)
    {uHat : H} (hskew : ∀ v : H, bStar uHat v v = 0)
    (hb : ∀ v : H, |bStar v uHat v| ≤ M * formNorm A₀ v * formNorm A₀ uHat * formNorm A₀ v)
    (hsmall : M * ν⁻¹ * formNorm A₀ uHat < 1) :
    IsCoercive (newtonContinuousBilin A bStar ν uHat) := by
  have hc_pos : 0 < ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) := mul_pos hν (sub_pos.mpr hsmall)
  refine ⟨ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) * c, mul_pos hc_pos hc, fun v ↦ ?_⟩
  have hsq : c * ‖v‖ * ‖v‖ ≤ formNorm A₀ v ^ 2 := by
    have h1 := hlo v; rwa [hA_eq v v, ← formNorm_sq hA₀ v] at h1
  have hlow := neg_le_of_abs_le (hb v)
  have hident : ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) * formNorm A₀ v ^ 2 =
      ν * formNorm A₀ v ^ 2 - M * formNorm A₀ v * formNorm A₀ uHat * formNorm A₀ v := by
    field_simp [hν.ne']
  rw [newtonContinuousBilin_apply, hA_eq v v, hskew v, add_zero, ← formNorm_sq hA₀ v]
  calc
    ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) * c * ‖v‖ * ‖v‖
      = ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) * (c * ‖v‖ * ‖v‖) := by ring
    _ ≤ ν * (1 - M * ν⁻¹ * formNorm A₀ uHat) * formNorm A₀ v ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hc_pos.le
    _ ≤ ν * formNorm A₀ v ^ 2 + bStar v uHat v := by linarith

variable [CompleteSpace H]

/-- Lax–Milgram existence and uniqueness of the Hilbert-space Newton step update whenever
`newtonContinuousBilin A bStar ν uHat` is coercive. -/
theorem existsUnique_hilbertNewtonNSStep_of_isCoercive {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {ν : ℝ} {uHat : H}
    (hcoerc : IsCoercive (newtonContinuousBilin A bStar ν uHat)) (f : StrongDual ℝ H) :
    ∃! uNext : H, ∀ v : H,
      ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v := by
  obtain ⟨uNext, huNext, huniq⟩ := hcoerc.existsUnique_forall_eq (f + bStar uHat uHat)
  refine ⟨uNext, fun v ↦ ?_, fun y hy ↦ huniq y fun v ↦ ?_⟩
  · have hv := huNext v; rw [newtonContinuousBilin_apply, add_apply] at hv; linarith
  · rw [newtonContinuousBilin_apply, add_apply]; linarith [hy v]

/-- Hilbert-space Newton solution operator $g_N : H \to H$ constructed via Lax–Milgram
(`IsCoercive.solutionOfFunctional`) when coercive and defaulting to `0` otherwise. -/
def hilbertNewtonNSMap (A : H →L[ℝ] H →L[ℝ] ℝ)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ) (f : StrongDual ℝ H) (uHat : H) : H :=
  @dite H (IsCoercive (newtonContinuousBilin A bStar ν uHat)) (Classical.propDecidable _)
    (fun h ↦ h.solutionOfFunctional (f + bStar uHat uHat)) (fun _ ↦ 0)
lemma hilbertNewtonNSMap_def (A : H →L[ℝ] H →L[ℝ] ℝ)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ) (f : StrongDual ℝ H) (uHat : H) :
    hilbertNewtonNSMap A bStar ν f uHat =
      @dite H (IsCoercive (newtonContinuousBilin A bStar ν uHat)) (Classical.propDecidable _)
        (fun h ↦ h.solutionOfFunctional (f + bStar uHat uHat)) (fun _ ↦ 0) := by rfl

attribute [irreducible] hilbertNewtonNSMap

/-- `hilbertNewtonNSMap` satisfies the Hilbert-space Newton variational identity when coercive. -/
theorem hilbertNewtonNSMap_spec_of_isCoercive {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {ν : ℝ} {uHat : H}
    (hcoerc : IsCoercive (newtonContinuousBilin A bStar ν uHat)) (f : StrongDual ℝ H) (v : H) :
    ν * A (hilbertNewtonNSMap A bStar ν f uHat) v +
      bStar uHat (hilbertNewtonNSMap A bStar ν f uHat) v +
      bStar (hilbertNewtonNSMap A bStar ν f uHat) uHat v - bStar uHat uHat v = f v := by
  have h1 : hilbertNewtonNSMap A bStar ν f uHat =
      hcoerc.solutionOfFunctional (f + bStar uHat uHat) := by
    rw [hilbertNewtonNSMap_def]; split_ifs; rfl
  rw [h1]
  have hv := hcoerc.apply_solutionOfFunctional_eq (f + bStar uHat uHat) v
  rw [newtonContinuousBilin_apply, add_apply] at hv; linarith

/-- Uniqueness characterization of `hilbertNewtonNSMap` when coercive. -/
theorem eq_hilbertNewtonNSMap_of_isCoercive {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {ν : ℝ} {f : StrongDual ℝ H} {uHat uNext : H}
    (hcoerc : IsCoercive (newtonContinuousBilin A bStar ν uHat))
    (hstep : ∀ v : H,
      ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v) :
    uNext = hilbertNewtonNSMap A bStar ν f uHat := by
  have h1 : hilbertNewtonNSMap A bStar ν f uHat =
      hcoerc.solutionOfFunctional (f + bStar uHat uHat) := by
    rw [hilbertNewtonNSMap_def]; split_ifs; rfl
  rw [h1]; refine hcoerc.eq_solutionOfFunctional fun v ↦ ?_
  rw [newtonContinuousBilin_apply, add_apply]; linarith [hstep v]

private theorem existsUnique_hilbertNewtonNSStep_lin {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {A₀ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {bStar₀ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA_eq : ∀ u v : H, A u v = A₀ u v)
    (hb_eq : ∀ u v w : H, bStar u v w = bStar₀ u v w) {ν : ℝ} {uHat : H}
    (hcoerc : IsCoercive (newtonContinuousBilin A bStar ν uHat)) (f : StrongDual ℝ H) :
    ∃! uNext : H, IsNewtonNSStep A₀ bStar₀ ν f.toLinearMap uHat uNext := by
  obtain ⟨uNext, huNext, huniq⟩ := existsUnique_hilbertNewtonNSStep_of_isCoercive hcoerc f
  refine ⟨uNext, fun v ↦ ?_, fun y hy ↦ huniq y fun v ↦ ?_⟩
  · have hv := huNext v; rwa [hA_eq, hb_eq, hb_eq, hb_eq] at hv
  · rw [hA_eq, hb_eq, hb_eq, hb_eq]; exact hy v

end HilbertNewtonStep

section ConcreteNewtonMaps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_p3 :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_p3 :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_p3 :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_p3 :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_p3 :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Continuous Hilbert-space Newton step operator $g_N : V \to V$ on `solenoidalH10Submodule Ω`. -/
def solenoidalNewtonNSMap (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (uHat : solenoidalH10Submodule Ω) : solenoidalH10Submodule Ω :=
  newtonNSMap (galerkinGradForm (solenoidalH10Submodule Ω))
    (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uHat

/-- Existence and uniqueness of the Hilbert-space Newton step on `solenoidalH10Submodule Ω`
whenever $M \nu^{-1} \|\nabla \hat{u}\| < 1$. -/
theorem existsUnique_solenoidalNewtonNSStep
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) {uHat : solenoidalH10Submodule Ω}
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) uHat < 1) :
    ∃! uNext : solenoidalH10Submodule Ω,
      IsNewtonNSStep (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uHat uNext :=
  let _ := completeSpace_solenoidalH10Submodule (Ω := Ω)
  (exists_coercive_solenoidalGradBilinL hb).elim fun _ hc_and ↦
    existsUnique_hilbertNewtonNSStep_lin (A := solenoidalGradBilinL Ω)
      (bStar := solenoidalTemamTrilinL hb hd1 hd3) solenoidalGradBilinL_apply
      (solenoidalTemamTrilinL_apply hb hd1 hd3)
      (isCoercive_newtonContinuousBilin
        (A := solenoidalGradBilinL Ω) (bStar := solenoidalTemamTrilinL hb hd1 hd3)
        (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω))
        solenoidalGradBilinL_apply hν hc_and.1 hc_and.2
        (solenoidalTemamTrilinL_self_eq_zero hb hd1 hd3 uHat)
        (fun v ↦ (congrArg abs (solenoidalTemamTrilinL_apply hb hd1 hd3 v uHat v)).trans_le
          (hbBound v uHat v))
        hsmall)
      f

/-- `solenoidalNewtonNSMap` satisfies the variational Newton equation on
`solenoidalH10Submodule Ω` whenever $M \nu^{-1} \|\nabla \hat{u}\| < 1$. -/
theorem solenoidalNewtonNSMap_spec (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν M : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) {uHat : solenoidalH10Submodule Ω}
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) uHat < 1) :
    IsNewtonNSStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uHat
      (solenoidalNewtonNSMap hb hd1 hd3 ν f uHat) :=
  newtonNSMap_spec_of_existsUnique
    (existsUnique_solenoidalNewtonNSStep hb hd1 hd3 hν hbBound f hsmall)

/-- Uniqueness characterization of `solenoidalNewtonNSMap` whenever
$M \nu^{-1} \|\nabla \hat{u}\| < 1$. -/
theorem eq_solenoidalNewtonNSMap_of_isNewtonNSStep
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) {uHat uNext : solenoidalH10Submodule Ω}
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) uHat < 1)
    (hstep : IsNewtonNSStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uHat uNext) :
    uNext = solenoidalNewtonNSMap hb hd1 hd3 ν f uHat :=
  eq_newtonNSMap_of_existsUnique
    (existsUnique_solenoidalNewtonNSStep hb hd1 hd3 hν hbBound f hsmall) hstep

/-- Finite-dimensional Galerkin Newton step operator $g_{N,h} : V_h \to V_h$. -/
def galerkinNewtonNSMap (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat : Vh) : Vh :=
  newtonNSMap (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uHat
lemma galerkinNewtonNSMap_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uHat : Vh) :
    galerkinNewtonNSMap hb hd1 hd3 Vh ν f uHat =
      newtonNSMap (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uHat := by rfl

/-- `galerkinNewtonNSMap` satisfies the Galerkin variational Newton step equation whenever
$M \nu^{-1} \|\nabla \hat{u}_h\| < 1$. -/
theorem galerkinNewtonNSMap_spec (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : Vh,
      |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
        M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
          formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) {uHat : Vh}
    (hsmall : M * ν⁻¹ * formNorm (galerkinGradForm Vh) uHat < 1) :
    IsNewtonNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uHat
      (galerkinNewtonNSMap hb hd1 hd3 Vh ν f uHat) :=
  newtonNSMap_spec (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uHat) (fun v ↦ hbBound v uHat v) hsmall f

end ConcreteNewtonMaps

/-! ### Picard–Newton Two-Step Method (`g_N ∘ g_P`), Global Stability, and Quadratic Convergence -/

section PicardNewton

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Two-step Picard–Newton update predicate: Step 1 solves Oseen–Picard for `uHat`, and Step 2
solves linearized Newton around `uHat` for `uNext`. -/
def IsPicardNewtonStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uPrev uHat uNext : Vh) : Prop :=
  IsOseenPicardStep A bStar ν f uPrev uHat ∧ IsNewtonNSStep A bStar ν f uHat uNext
lemma isPicardNewtonStep_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (uPrev uHat uNext : Vh) :
    IsPicardNewtonStep A bStar ν f uPrev uHat uNext =
      (IsOseenPicardStep A bStar ν f uPrev uHat ∧ IsNewtonNSStep A bStar ν f uHat uNext) := by rfl
@[simp, grind =]
lemma isPicardNewtonStep_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uPrev uHat uNext : Vh} :
    IsPicardNewtonStep A bStar ν f uPrev uHat uNext ↔
      IsOseenPicardStep A bStar ν f uPrev uHat ∧ IsNewtonNSStep A bStar ν f uHat uNext := by rfl

/-- Full Picard–Newton trajectory predicate for `u : ℕ → Vh` and intermediate `uHat : ℕ → Vh`. -/
def IsPicardNewtonTrajectory (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (u uHat : ℕ → Vh) : Prop :=
  ∀ k : ℕ, IsPicardNewtonStep A bStar ν f (u k) (uHat (k + 1)) (u (k + 1))
@[simp, grind =]
lemma isPicardNewtonTrajectory_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {u uHat : ℕ → Vh} :
    IsPicardNewtonTrajectory A bStar ν f u uHat ↔
      ∀ k : ℕ, IsPicardNewtonStep A bStar ν f (u k) (uHat (k + 1)) (u (k + 1)) := by rfl

/-- Positive non-vacuity witness for `IsPicardNewtonStep` on $\mathbb{R}$. -/
lemma exists_isPicardNewtonStep :
    ∃ uPrev uHat uNext : ℝ, IsPicardNewtonStep (LinearMap.mul ℝ ℝ)
      (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 1 LinearMap.id uPrev uHat uNext :=
  ⟨0, 1, 1, fun v ↦ by simp, fun v ↦ by simp⟩

/-- Negative non-tautology witness for `IsPicardNewtonStep` on $\mathbb{R}$. -/
lemma exists_not_isPicardNewtonStep :
    ∃ uPrev uHat uNext : ℝ, ¬ IsPicardNewtonStep (LinearMap.mul ℝ ℝ)
      (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 1 LinearMap.id uPrev uHat uNext :=
  ⟨0, 0, 0, fun h ↦ by have h1 := h.1 1; norm_num at h1⟩

/-- General energy stability bound for a Newton step from bounded `uHat`: whenever
$\|\hat{u}\|_A \le C_A \nu^{-1} F$ and $\sigma C_A < 1$ ($\sigma = M \nu^{-2} F$),
$\|u_{\mathrm{next}}\|_A \le \frac{1 + \sigma C_A^2}{1 - \sigma C_A} \nu^{-1} F$. -/
theorem formNorm_le_of_isNewtonNSStep_scaled {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F C_A : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) {uHat uNext : Vh}
    (hskew : bStar uHat uNext uNext = 0)
    (hb₁ : |bStar uNext uHat uNext| ≤ M * formNorm A uNext * formNorm A uHat * formNorm A uNext)
    (hb₂ : |bStar uHat uHat uNext| ≤ M * formNorm A uHat * formNorm A uHat * formNorm A uNext)
    (huHat : formNorm A uHat ≤ C_A * (ν⁻¹ * F)) (hσC : oseenKappa M ν F * C_A < 1)
    (hstep : IsNewtonNSStep A bStar ν f uHat uNext) :
    formNorm A uNext ≤
      (1 + oseenKappa M ν F * C_A ^ 2) / (1 - oseenKappa M ν F * C_A) * (ν⁻¹ * F) := by
  set σ := oseenKappa M ν F
  have hσ_nn : 0 ≤ σ := oseenKappa_nonneg hM hF
  have hden_pos : 0 < 1 - σ * C_A := sub_pos.mpr hσC
  by_cases h0 : formNorm A uNext = 0
  · rw [h0]; positivity
  · have hpos : 0 < formNorm A uNext := lt_of_le_of_ne (formNorm_nonneg A uNext) (Ne.symm h0)
    have htest := hstep uNext
    rw [hskew, add_zero, ← formNorm_sq hA uNext] at htest
    have hquad' : (ν * formNorm A uNext) * formNorm A uNext ≤
        (F + M * formNorm A uHat * formNorm A uNext + M * formNorm A uHat ^ 2) *
          formNorm A uNext := by
      have hfu := (le_abs_self (f uNext)).trans (hf uNext)
      have hb1' := (neg_le_abs (bStar uNext uHat uNext)).trans hb₁
      have hb2' := (le_abs_self (bStar uHat uHat uNext)).trans hb₂
      nlinarith [sq (formNorm A uNext)]
    have hlin := le_of_mul_le_mul_right hquad' hpos
    have hm1 : M * formNorm A uHat * formNorm A uNext ≤ ν * (σ * C_A) * formNorm A uNext := by
      have heq : M * (C_A * (ν⁻¹ * F)) = ν * (σ * C_A) := by
        dsimp only [σ]; rw [oseenKappa_def]; field_simp [hν.ne']
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left huHat hM).trans_eq heq) hpos.le
    have hm2 : M * formNorm A uHat ^ 2 ≤ σ * C_A ^ 2 * F := by
      have hsq := pow_le_pow_left₀ (formNorm_nonneg A uHat) huHat 2
      have heq : M * (C_A * (ν⁻¹ * F)) ^ 2 = σ * C_A ^ 2 * F := by
        dsimp only [σ]; rw [oseenKappa_def]; ring
      exact (mul_le_mul_of_nonneg_left hsq hM).trans_eq heq
    have hdiv : formNorm A uNext ≤ ((1 + σ * C_A ^ 2) * F) / (ν * (1 - σ * C_A)) :=
      (le_div_iff₀' (mul_pos hν hden_pos)).mpr (by linarith)
    exact hdiv.trans_eq (by field_simp [hν.ne', hden_pos.ne'])

/-- Newton step stability bound at $C_A = 1$: when $\|\hat{u}\|_A \le \nu^{-1} F$ and
$\sigma = M \nu^{-2} F < 1$, $\|u_{\mathrm{next}}\|_A \le \frac{1 + \sigma}{1 - \sigma} \nu^{-1} F$.
-/
theorem formNorm_le_of_isNewtonNSStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) {uHat uNext : Vh}
    (hskew : bStar uHat uNext uNext = 0)
    (hb₁ : |bStar uNext uHat uNext| ≤ M * formNorm A uNext * formNorm A uHat * formNorm A uNext)
    (hb₂ : |bStar uHat uHat uNext| ≤ M * formNorm A uHat * formNorm A uHat * formNorm A uNext)
    (huHat : formNorm A uHat ≤ ν⁻¹ * F) (hσ : oseenKappa M ν F < 1)
    (hstep : IsNewtonNSStep A bStar ν f uHat uNext) :
    formNorm A uNext ≤ (1 + oseenKappa M ν F) / (1 - oseenKappa M ν F) * (ν⁻¹ * F) := by
  simpa using formNorm_le_of_isNewtonNSStep_scaled hA hν hM hF hf hskew hb₁ hb₂
    (C_A := 1) (by simpa using huHat) (by simpa using hσ) hstep

/-- Global energy stability of a Picard–Newton step when $\sigma = M \nu^{-2} F < 1$. -/
theorem formNorm_le_of_isPicardNewtonStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hσ : oseenKappa M ν F < 1) {uPrev uHat uNext : Vh}
    (hpn : IsPicardNewtonStep A bStar ν f uPrev uHat uNext) :
    formNorm A uHat ≤ ν⁻¹ * F ∧
      formNorm A uNext ≤ (1 + oseenKappa M ν F) / (1 - oseenKappa M ν F) * (ν⁻¹ * F) := by
  have huHat := formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew uPrev uHat) hpn.1
  exact ⟨huHat, formNorm_le_of_isNewtonNSStep hA hν hM hF hf (hskew uHat uNext)
    (hbBound uNext uHat uNext) (hbBound uHat uHat uNext) huHat hσ hpn.2⟩

/-- Quadratic error estimate for one Newton step relative to any weak steady NSE solution `uStar`:
whenever $M \nu^{-1} \|\hat{u}\|_A < 1$,
$\|u_{\mathrm{next}} - u^*\|_A \le \frac{\nu^{-1} M}{1 - M \nu^{-1} \|\hat{u}\|_A}
\|\hat{u} - u^*\|_A^2$. -/
theorem formNorm_sub_le_sq_of_isNewtonNSStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {uStar uHat uNext : Vh} (hskew : ∀ v : Vh, bStar uHat v v = 0)
    (hb₁ : ∀ v : Vh, |bStar v uHat v| ≤ M * formNorm A v * formNorm A uHat * formNorm A v)
    (hb₂ : ∀ v : Vh, |bStar (uHat - uStar) (uHat - uStar) v| ≤
      M * formNorm A (uHat - uStar) * formNorm A (uHat - uStar) * formNorm A v)
    (hsmall : M * ν⁻¹ * formNorm A uHat < 1)
    (hsol : IsWeakSteadyNSSolution A bStar ν f uStar)
    (hstep : IsNewtonNSStep A bStar ν f uHat uNext) :
    formNorm A (uNext - uStar) ≤
      ν⁻¹ * M / (1 - M * ν⁻¹ * formNorm A uHat) * formNorm A (uHat - uStar) ^ 2 := by
  set e : Vh := uNext - uStar; set d : Vh := uHat - uStar
  have hden_pos : 0 < 1 - M * ν⁻¹ * formNorm A uHat := sub_pos.mpr hsmall
  by_cases he : formNorm A e = 0
  · rw [he]; positivity
  · have he_pos : 0 < formNorm A e := lt_of_le_of_ne (formNorm_nonneg A e) (Ne.symm he)
    have hdiff : ν * A e e + bStar uHat e e + bStar e uHat e = bStar d d e := by
      have h1 := hstep e; have h2 := hsol e
      have hrw : (ν * A uNext e + bStar uHat uNext e + bStar uNext uHat e - bStar uHat uHat e) -
          (ν * A uStar e + bStar uStar uStar e) =
          ν * A e e + bStar uHat e e + bStar e uHat e - bStar d d e := by
        simp only [e, d, map_sub, LinearMap.sub_apply]; ring
      linarith
    have hcoerc := newton_bilin_coercive_formNorm hA hν hskew hb₁ e
    have hup : bStar d d e ≤ M * formNorm A d ^ 2 * formNorm A e :=
      ((le_abs_self _).trans (hb₂ e)).trans_eq (by ring)
    have hquad : (ν * (1 - M * ν⁻¹ * formNorm A uHat) * formNorm A e) * formNorm A e ≤
        (M * formNorm A d ^ 2) * formNorm A e := by nlinarith [sq (formNorm A e)]
    have hdiv : formNorm A e ≤ (M * formNorm A d ^ 2) / (ν * (1 - M * ν⁻¹ * formNorm A uHat)) :=
      (le_div_iff₀' (mul_pos hν hden_pos)).mpr (le_of_mul_le_mul_right hquad he_pos)
    exact hdiv.trans_eq (by field_simp [hν.ne', hden_pos.ne'])

/-- Global quadratic convergence estimate for one step of the Picard–Newton method when
$\sigma = M \nu^{-2} F < 1$. -/
theorem formNorm_sub_le_sq_of_isPicardNewtonStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) {f : Vh →ₗ[ℝ] ℝ}
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hσ : oseenKappa M ν F < 1) {uStar uPrev uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution A bStar ν f uStar)
    (hpn : IsPicardNewtonStep A bStar ν f uPrev uHat uNext) :
    formNorm A (uHat - uStar) ≤ oseenKappa M ν F * formNorm A (uPrev - uStar) ∧
      formNorm A (uNext - uStar) ≤
        ν⁻¹ * M / (1 - oseenKappa M ν F) * formNorm A (uHat - uStar) ^ 2 ∧
      formNorm A (uNext - uStar) ≤
        ν⁻¹ * M * oseenKappa M ν F ^ 2 / (1 - oseenKappa M ν F) *
          formNorm A (uPrev - uStar) ^ 2 := by
  set σ := oseenKappa M ν F
  have huStar := formNorm_le_of_isWeakSteadyNSSolution hA hν hF hf (hskew uStar uStar) hsol
  have huHat := formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew uPrev uHat) hpn.1
  have hpic : formNorm A (uHat - uStar) ≤ σ * formNorm A (uPrev - uStar) :=
    formNorm_sub_le_of_isOseenPicardStep hA hν hM (hskew uPrev) hbBound huStar hpn.1
      (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)
  have hsmall := mul_inv_formNorm_lt_one_of_le hν hM huHat hσ
  have hnewt₀ := formNorm_sub_le_sq_of_isNewtonNSStep hA hν hM (hskew uHat)
    (fun v ↦ hbBound v uHat v) (fun v ↦ hbBound _ _ v) hsmall hsol hpn.2
  have hden_le : 1 - σ ≤ 1 - M * ν⁻¹ * formNorm A uHat := by
    have h1 := mul_le_mul_of_nonneg_left huHat (mul_nonneg hM (inv_nonneg.mpr hν.le))
    have h2 : M * ν⁻¹ * (ν⁻¹ * F) = σ := by dsimp only [σ]; rw [oseenKappa_def]; ring
    linarith
  have hfrac_le := div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hν.le) hM)
    (sub_pos.mpr hσ) hden_le
  have hnewt := hnewt₀.trans (mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _))
  have hcomp : formNorm A (uNext - uStar) ≤
      ν⁻¹ * M * σ ^ 2 / (1 - σ) * formNorm A (uPrev - uStar) ^ 2 :=
    hnewt.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (formNorm_nonneg A _) hpic 2)
      (div_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hM) (sub_pos.mpr hσ).le)).trans_eq (by ring))
  exact ⟨hpic, hnewt, hcomp⟩

/-- Finite-dimensional Picard–Newton composite operator $g_{PN} = g_N \circ g_P : V_h \to V_h$. -/
def picardNewtonMap [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) : Vh → Vh :=
  newtonNSMap A bStar ν f ∘ oseenPicardMap hA hν hskew f
lemma picardNewtonMap_def [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) :
    picardNewtonMap hA hν hskew f = newtonNSMap A bStar ν f ∘ oseenPicardMap hA hν hskew f := by
  rfl
@[simp, grind =]
lemma picardNewtonMap_apply [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    picardNewtonMap hA hν hskew f uPrev =
      newtonNSMap A bStar ν f (oseenPicardMap hA hν hskew f uPrev) := by rfl

/-- Global well-posedness of `picardNewtonMap` when $\sigma = M \nu^{-2} \|f\|_{A^{-1}} < 1$. -/
theorem picardNewtonMap_spec [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (f : Vh →ₗ[ℝ] ℝ) (hσ : oseenKappa M ν (dualFormNorm A f) < 1) (uPrev : Vh) :
    IsPicardNewtonStep A bStar ν f uPrev (oseenPicardMap hA hν hskew f uPrev)
      (picardNewtonMap hA hν hskew f uPrev) :=
  ⟨oseenPicardMap_spec hA hν hskew f uPrev,
    newtonNSMap_spec hA hν (hskew _) (fun v ↦ hbBound v _ v)
      (mul_inv_formNorm_lt_one_of_le hν hM (formNorm_oseenPicardMap_le hA hν hskew f uPrev) hσ) f⟩

end PicardNewton

section ConcretePicardNewton

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedAddCommGroupSobolevH10Vec_p4 :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instInnerProductSpaceSobolevH10Vec_p4 :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` instance on `SobolevH10Vec`. -/
local instance (priority := high) instNormedSpaceSobolevH10Vec_p4 :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` instance on `SobolevH10Vec`. -/
local instance (priority := high) instAddCommGroupSobolevH10Vec_p4 :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` instance on `SobolevH10Vec`. -/
local instance (priority := high) instModuleSobolevH10Vec_p4 :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Continuous Hilbert-space Picard–Newton composite operator $g_{PN} = g_N \circ g_P$ on
`solenoidalH10Submodule Ω`. -/
def solenoidalPicardNewtonMap (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) :
    solenoidalH10Submodule Ω → solenoidalH10Submodule Ω :=
  solenoidalNewtonNSMap hb hd1 hd3 ν f ∘ solenoidalOseenPicardMap hb hd1 hd3 hν f
lemma solenoidalPicardNewtonMap_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) :
    solenoidalPicardNewtonMap hb hd1 hd3 hν f =
      solenoidalNewtonNSMap hb hd1 hd3 ν f ∘ solenoidalOseenPicardMap hb hd1 hd3 hν f := by rfl
@[simp, grind =]
lemma solenoidalPicardNewtonMap_apply (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (uPrev : solenoidalH10Submodule Ω) :
    solenoidalPicardNewtonMap hb hd1 hd3 hν f uPrev =
      solenoidalNewtonNSMap hb hd1 hd3 ν f (solenoidalOseenPicardMap hb hd1 hd3 hν f uPrev) := by
  rfl

/-- Global well-posedness of `solenoidalPicardNewtonMap` on `solenoidalH10Submodule Ω` whenever
$\sigma = M \nu^{-2} \|f\|_{V'} < 1$. -/
theorem solenoidalPicardNewtonMap_spec (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hσ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (uPrev : solenoidalH10Submodule Ω) :
    IsPicardNewtonStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uPrev
      (solenoidalOseenPicardMap hb hd1 hd3 hν f uPrev)
      (solenoidalPicardNewtonMap hb hd1 hd3 hν f uPrev) :=
  ⟨solenoidalOseenPicardMap_spec hb hd1 hd3 hν f uPrev,
    solenoidalNewtonNSMap_spec hb hd1 hd3 hν hbBound f
      (mul_inv_formNorm_lt_one_of_le hν hM
        (formNorm_solenoidalOseenPicardMap_le hb hd1 hd3 hν f uPrev) hσ)⟩

/-- Finite-dimensional Galerkin Picard–Newton composite operator $g_{PN,h} = g_{N,h} \circ g_{P,h}$
on `Vh ≤ SobolevH10Vec Ω`. -/
def galerkinPicardNewtonMap (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) : Vh → Vh :=
  galerkinNewtonNSMap hb hd1 hd3 Vh ν f ∘ galerkinOseenPicardMap hb hd1 hd3 Vh hν f
lemma galerkinPicardNewtonMap_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) :
    galerkinPicardNewtonMap hb hd1 hd3 Vh hν f =
      galerkinNewtonNSMap hb hd1 hd3 Vh ν f ∘ galerkinOseenPicardMap hb hd1 hd3 Vh hν f := by rfl
@[simp, grind =]
lemma galerkinPicardNewtonMap_apply (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    galerkinPicardNewtonMap hb hd1 hd3 Vh hν f uPrev =
      galerkinNewtonNSMap hb hd1 hd3 Vh ν f (galerkinOseenPicardMap hb hd1 hd3 Vh hν f uPrev) := by
  rfl

/-- Global well-posedness of `galerkinPicardNewtonMap` on finite-dimensional `Vh ≤ SobolevH10Vec Ω`
whenever $\sigma_h = M \nu^{-2} \|f\|_{V_h'} < 1$. -/
theorem galerkinPicardNewtonMap_spec (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh,
      |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
        M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
          formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) (hσ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1)
    (uPrev : Vh) :
    IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uPrev
      (galerkinOseenPicardMap hb hd1 hd3 Vh hν f uPrev)
      (galerkinPicardNewtonMap hb hd1 hd3 Vh hν f uPrev) :=
  ⟨galerkinOseenPicardMap_spec hb hd1 hd3 Vh hν f uPrev,
    galerkinNewtonNSMap_spec hb hd1 hd3 Vh hν hbBound f
      (mul_inv_formNorm_lt_one_of_le hν hM
        (formNorm_galerkinOseenPicardMap_le hb hd1 hd3 Vh hν f uPrev) hσ)⟩

end ConcretePicardNewton

/-! ### Section 2.2: Anderson Acceleration Gain and Pollock–Rebholz One-Step Residual Bounds -/

section AndersonResidualBounds

/-- Every Anderson least-squares minimizer achieves gain factor $\theta \in [0, 1]$ (taking
$\theta = 0$ when $w_0 = 0$ by real division convention). -/
theorem andersonGain_mem_Icc_of_isAndersonMinimizer {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsAndersonMinimizer B w α) : andersonGain B w α ∈ Set.Icc 0 1 :=
  ⟨andersonGain_nonneg B w α, hα.andersonGain_le_one⟩

/-- When the optimal affine residual combination is nonzero under an inner-product form $B$, the
Anderson optimization gain satisfies $0 < \theta \le 1$. -/
theorem andersonGain_pos_of_affineComb_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) (hcomb : affineComb w α ≠ 0) :
    0 < andersonGain B w α ∧ andersonGain B w α ≤ 1 := by
  have hpos : 0 < formNorm B (affineComb w α) := (formNorm_pos_iff hB).mpr hcomb
  exact ⟨div_pos hpos (lt_of_lt_of_le hpos hα.formNorm_affineComb_le_zero), hα.andersonGain_le_one⟩

/-- Suffix-sum coordinate $\gamma_i = 1 - \sum_{r \le i} \alpha_r$ for $i \in \mathrm{Fin}\,m$,
satisfying $\gamma_i = \sum_{r > i} \alpha_r$ whenever $\sum_{r=0}^m \alpha_r = 1$. -/
def andersonSuffixSum {m : ℕ} (α : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  1 - andersonWeightToDiff α i
lemma andersonSuffixSum_def {m : ℕ} (α : Fin (m + 1) → ℝ) :
    andersonSuffixSum α = fun i : Fin m ↦ 1 - andersonWeightToDiff α i := by rfl
@[simp, grind =]
lemma andersonSuffixSum_apply {m : ℕ} (α : Fin (m + 1) → ℝ) (i : Fin m) :
    andersonSuffixSum α i = 1 - andersonWeightToDiff α i := by rfl

/-- Summation-by-parts telescoping identity from $v_0$: for any unit-sum weight $\alpha$,
$v_0 - \sum_{j=0}^m \alpha_j v_j = \sum_{i=0}^{m-1} \gamma_i (v_i - v_{i+1})$. -/
theorem sub_affineComb_eq_sum_andersonSuffixSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (v : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    v 0 - affineComb v α = ∑ i : Fin m, andersonSuffixSum α i • (v i.castSucc - v i.succ) := by
  have h1 := Fin.sum_univ_castSucc v; have h2 := Fin.sum_univ_succ v
  have htel : v 0 - v (Fin.last m) = ∑ i : Fin m, (v i.castSucc - v i.succ) := by
    calc v 0 - v (Fin.last m)
        = (v 0 + ∑ i : Fin m, v i.succ) - v (Fin.last m) - ∑ i : Fin m, v i.succ := by abel
      _ = (∑ i : Fin m, v i.castSucc + v (Fin.last m)) - v (Fin.last m) -
            ∑ i : Fin m, v i.succ := by rw [← h2, h1]
      _ = ∑ i : Fin m, (v i.castSucc - v i.succ) := by rw [Finset.sum_sub_distrib]; abel
  have hcomb : affineComb v α =
      v (Fin.last m) - ∑ i : Fin m, andersonWeightToDiff α i • (v i.succ - v i.castSucc) := by
    conv_lhs => rw [← andersonDiffToWeight_andersonWeightToDiff hα]
    exact affineComb_andersonDiffToWeight v (andersonWeightToDiff α)
  have hlhs : v 0 - affineComb v α = (v 0 - v (Fin.last m)) +
      ∑ i : Fin m, andersonWeightToDiff α i • (v i.succ - v i.castSucc) := by rw [hcomb]; abel
  rw [hlhs, htel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [andersonSuffixSum_apply, sub_smul, one_smul, smul_sub]; abel

private lemma formNorm_sub_affineComb_eq_sqrt_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) :
    formNorm B (w 0 - affineComb w α) =
      Real.sqrt (1 - andersonGain B w α ^ 2) * formNorm B (w 0) := by
  obtain ⟨hw, horth⟩ := (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mp hα
  have hdiff : w 0 - affineComb w α = ∑ i : Fin m, α i.succ • (w 0 - w i.succ) := by
    rw [affineComb_eq_sub_sum_sub w hw]; abel
  have horth_sub : B (affineComb w α) (w 0 - affineComb w α) = 0 := by
    rw [hdiff, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [horth i]
  have hpyth : formNorm B (w 0) ^ 2 =
      formNorm B (affineComb w α) ^ 2 + formNorm B (w 0 - affineComb w α) ^ 2 := by
    conv_lhs => rw [show w 0 = affineComb w α + (w 0 - affineComb w α) by abel]
    exact formNorm_add_sq_of_apply_eq_zero hB horth_sub
  have hsq : formNorm B (w 0 - affineComb w α) ^ 2 =
      (1 - andersonGain B w α ^ 2) * formNorm B (w 0) ^ 2 := by
    rw [hα.formNorm_affineComb_eq_andersonGain_mul] at hpyth
    linarith [show (andersonGain B w α * formNorm B (w 0)) ^ 2 =
      andersonGain B w α ^ 2 * formNorm B (w 0) ^ 2 by ring]
  have h1m : 0 ≤ 1 - andersonGain B w α ^ 2 := by
    nlinarith [andersonGain_nonneg B w α, hα.andersonGain_le_one]
  rw [← Real.sqrt_sq (formNorm_nonneg B (w 0 - affineComb w α)), hsq,
    Real.sqrt_mul h1m, Real.sqrt_sq (formNorm_nonneg B _)]

private lemma norm_sub_zero_le_sum_consec {X : Type*} [SeminormedAddCommGroup X]
    {m : ℕ} (u : Fin (m + 1) → X) (k : Fin (m + 1)) :
    ‖u k - u 0‖ ≤ ∑ r : Fin m, ‖u r.castSucc - u r.succ‖ := by
  suffices h : ‖u k - u 0‖ ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < k.1), ‖u r.castSucc - u r.succ‖ from
    h.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hfilt : Finset.univ.filter (fun r : Fin m ↦ r.1 < i.succ.1) =
        insert i (Finset.univ.filter (fun r : Fin m ↦ r.1 < i.1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    exact (norm_sub_le_norm_sub_add_norm_sub (u i.succ) (u i.castSucc) (u 0)).trans
      (by rw [norm_sub_rev (u i.succ) (u i.castSucc)]; linarith [Fin.val_castSucc i ▸ ih])

private lemma sum_norm_consec_le_two_mul_sum {X : Type*} [SeminormedAddCommGroup X]
    {m : ℕ} (w : Fin (m + 1) → X) :
    ∑ r : Fin m, ‖w r.castSucc - w r.succ‖ ≤ 2 * ∑ j : Fin (m + 1), ‖w j‖ := by
  refine (Finset.sum_le_sum fun r _ ↦ norm_sub_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 := Fin.sum_univ_castSucc (fun j ↦ ‖w j‖); have h2 := Fin.sum_univ_succ (fun j ↦ ‖w j‖)
  linarith [norm_nonneg (w (Fin.last m)), norm_nonneg (w 0)]

private lemma norm_sub_sub_fderiv_at_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → X} {U : Set X} (hU : Convex ℝ U) (hDiff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    {κHat : ℝ} (hκHat : 0 ≤ κHat)
    (hLipDeriv : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat * ‖x - y‖)
    {x y z : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    ‖g y - g x - fderiv ℝ g z (y - x)‖ ≤
      κHat * ((1 / 2 : ℝ) * ‖y - x‖ + ‖x - z‖) * ‖y - x‖ := by
  have heq : g y - g x - fderiv ℝ g z (y - x) =
      (g y - g x - fderiv ℝ g x (y - x)) + (fderiv ℝ g x - fderiv ℝ g z) (y - x) := by
    simp only [sub_apply]; abel
  rw [heq]
  have h1 := norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff hκHat hLipDeriv hx hy
  have h2 : ‖(fderiv ℝ g x - fderiv ℝ g z) (y - x)‖ ≤ κHat * ‖x - z‖ * ‖y - x‖ :=
    ((fderiv ℝ g x - fderiv ℝ g z).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hLipDeriv x hx z hz) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Pollock–Rebholz one-step Anderson acceleration residual bound** on a convex subset $U$ of a
Hilbert space $X$: for a $\kappa_g$-contraction $g : X \to X$ ($\kappa_g < 1$) on $U$ with
$\hat{\kappa}_g$-Lipschitz Fréchet derivative on $U$, damping $0 \le \beta_k \le 1$, Anderson
minimizer $\alpha$, and consecutive residual-difference conditioning
$\sum_i |\gamma_i| \|w(u_i) - w(u_{i+1})\| \le C_\gamma \|w(u_0)\|$, the next residual satisfies
$\|w(x_{\mathrm{next}})\| \le \|w(u_0)\| \bigl\{\theta ((1 - \beta_k) + \kappa_g \beta_k) +
\frac{C_\gamma (6 + 3 C_\gamma)}{2 (1 - \kappa_g)^2} \hat{\kappa}_g
\sum_{j=0}^{m'} \|w(u_j)\|\bigr\}$. -/
theorem pollockRebholz_residual_bound_on {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {g : X → X} {U : Set X} (hU : Convex ℝ U)
    {κ_g κHat_g : ℝ} (hκ1 : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hLipDeriv : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    {m' : ℕ} {u : Fin (m' + 1) → X} (hu : ∀ j, u j ∈ U) {α : Fin (m' + 1) → ℝ}
    (hα : IsAndersonMinimizer (innerₗ X) (fun j ↦ andersonResidual g (u j)) α)
    {β_k : ℝ} (hβ0 : 0 ≤ β_k) (hβ1 : β_k ≤ 1)
    (hxBar : affineComb u α ∈ U) (hxNext : andersonStep g u α β_k ∈ U) {C_γ : ℝ} (hCγ : 0 ≤ C_γ)
    (hγ : ∑ i : Fin m', |andersonSuffixSum α i| *
        ‖andersonResidual g (u i.castSucc) - andersonResidual g (u i.succ)‖ ≤
      C_γ * ‖andersonResidual g (u 0)‖) :
    ‖andersonResidual g (andersonStep g u α β_k)‖ ≤
      ‖andersonResidual g (u 0)‖ *
        (andersonGain (innerₗ X) (fun j ↦ andersonResidual g (u j)) α * ((1 - β_k) + κ_g * β_k) +
          C_γ * (6 + 3 * C_γ) / (2 * (1 - κ_g) ^ 2) * κHat_g *
            ∑ j : Fin (m' + 1), ‖andersonResidual g (u j)‖) := by
  let w : Fin (m' + 1) → X := fun j ↦ andersonResidual g (u j)
  set xBar := affineComb u α; set wComb := affineComb w α
  set xNext := andersonStep g u α β_k; set S := ∑ j : Fin (m' + 1), ‖w j‖
  have h1m_pos : 0 < 1 - κ_g := sub_pos.mpr hκ1
  have hw0_le_S : ‖w 0‖ ≤ S :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_univ 0)
  have hu_le_w : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ (1 - κ_g)⁻¹ * ‖andersonResidual g x -
      andersonResidual g y‖ := fun x hx y hy ↦ by
    have h := one_sub_mul_formNorm_sub_le_andersonResidual_sub (isInnerProductForm_innerₗ X)
      (G := g) (x := y) (y := x) (by simpa [formNorm_innerₗ] using hLip x hx y hy)
    simpa only [formNorm_innerₗ] using (le_inv_mul_iff₀ h1m_pos).mpr h
  have hγu : ∑ i : Fin m', |andersonSuffixSum α i| * ‖u i.castSucc - u i.succ‖ ≤
      C_γ / (1 - κ_g) * ‖w 0‖ := by
    have hsum_le : ∑ i : Fin m', |andersonSuffixSum α i| * ‖u i.castSucc - u i.succ‖ ≤
        (1 - κ_g)⁻¹ * ∑ i : Fin m', |andersonSuffixSum α i| * ‖w i.castSucc - w i.succ‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hu_le_w _ (hu _) _ (hu _)) (abs_nonneg _)).trans_eq
        (by ring)
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hγ (inv_nonneg.mpr h1m_pos.le)).trans_eq
      (by ring))
  have hxBar_dist : ‖u 0 - xBar‖ ≤ C_γ / (1 - κ_g) * ‖w 0‖ := by
    rw [sub_affineComb_eq_sum_andersonSuffixSum u hα.isAffineWeight]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]).trans hγu)
  have hlin_part : ‖g xNext - g xBar‖ + ‖(1 - β_k) • wComb‖ ≤
      ‖w 0‖ * (andersonGain (innerₗ X) w α * ((1 - β_k) + κ_g * β_k)) := by
    have hxNext_sub : xNext - xBar = β_k • wComb := by
      dsimp only [xNext, xBar, wComb, w]; rw [andersonStep_eq_add_smul_residual]; abel
    have hg_step : ‖g xNext - g xBar‖ ≤ κ_g * β_k * ‖wComb‖ := by
      refine (hLip xNext hxNext xBar hxBar).trans ?_
      rw [hxNext_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]; ring_nf; rfl
    have hw_damp : ‖(1 - β_k) • wComb‖ = (1 - β_k) * ‖wComb‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hβ1)]
    have hwComb_eq : ‖wComb‖ = andersonGain (innerₗ X) w α * ‖w 0‖ := by
      simpa only [formNorm_innerₗ] using hα.formNorm_affineComb_eq_andersonGain_mul
    rw [hwComb_eq] at hg_step hw_damp
    linarith [show κ_g * β_k * (andersonGain (innerₗ X) w α * ‖w 0‖) +
      (1 - β_k) * (andersonGain (innerₗ X) w α * ‖w 0‖) =
      ‖w 0‖ * (andersonGain (innerₗ X) w α * ((1 - β_k) + κ_g * β_k)) by ring]
  have hquad_part : ‖g xBar - affineComb (g ∘ u) α‖ ≤
      C_γ * (6 + 3 * C_γ) / (2 * (1 - κ_g) ^ 2) * κHat_g * ‖w 0‖ * S := by
    rw [norm_sub_rev]
    have hdef : affineComb (g ∘ u) α - g xBar =
        (g (u 0) - g xBar - fderiv ℝ g xBar (u 0 - xBar)) -
          ∑ i : Fin m', andersonSuffixSum α i •
            (g (u i.castSucc) - g (u i.succ) - fderiv ℝ g xBar (u i.castSucc - u i.succ)) := by
      have hg_eq : affineComb (g ∘ u) α =
          g (u 0) - ∑ i : Fin m', andersonSuffixSum α i • (g (u i.castSucc) - g (u i.succ)) := by
        have h := sub_affineComb_eq_sum_andersonSuffixSum (g ∘ u) hα.isAffineWeight
        exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm
      have hu_tel := sub_affineComb_eq_sum_andersonSuffixSum u hα.isAffineWeight
      have hfd : fderiv ℝ g xBar (u 0 - xBar) =
          ∑ i : Fin m', andersonSuffixSum α i • fderiv ℝ g xBar (u i.castSucc - u i.succ) := by
        dsimp only [xBar]; rw [hu_tel, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hg_eq, hfd]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
    rw [hdef]
    have ht1 : ‖g (u 0) - g xBar - fderiv ℝ g xBar (u 0 - xBar)‖ ≤
        κHat_g / 2 * (C_γ / (1 - κ_g)) ^ 2 * ‖w 0‖ * S := by
      have h0 := norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff hκHat hLipDeriv hxBar (hu 0)
      have h1 := hxBar_dist.trans (mul_le_mul_of_nonneg_left hw0_le_S (div_nonneg hCγ h1m_pos.le))
      have hxBar_S : ‖u 0 - xBar‖ ^ 2 ≤ (C_γ / (1 - κ_g)) ^ 2 * ‖w 0‖ * S := by
        rw [sq]
        exact (mul_le_mul hxBar_dist h1 (norm_nonneg _)
          (mul_nonneg (div_nonneg hCγ h1m_pos.le) (norm_nonneg _))).trans_eq (by ring)
      exact h0.trans ((mul_le_mul_of_nonneg_left hxBar_S (by positivity)).trans_eq (by ring))
    have hconsec_sum : ∑ r : Fin m', ‖u r.castSucc - u r.succ‖ ≤ 2 / (1 - κ_g) * S := by
      have h1 : ∑ r : Fin m', ‖u r.castSucc - u r.succ‖ ≤
          (1 - κ_g)⁻¹ * ∑ r : Fin m', ‖w r.castSucc - w r.succ‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ hu_le_w _ (hu _) _ (hu _)
      exact h1.trans ((mul_le_mul_of_nonneg_left (sum_norm_consec_le_two_mul_sum w)
        (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring))
    have ht2 : ‖∑ i : Fin m', andersonSuffixSum α i •
        (g (u i.castSucc) - g (u i.succ) - fderiv ℝ g xBar (u i.castSucc - u i.succ))‖ ≤
        κHat_g * ((3 + C_γ) / (1 - κ_g) * S) * (C_γ / (1 - κ_g) * ‖w 0‖) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin m',
          ‖andersonSuffixSum α i •
            (g (u i.castSucc) - g (u i.succ) - fderiv ℝ g xBar (u i.castSucc - u i.succ))‖ ≤
          (κHat_g * ((3 + C_γ) / (1 - κ_g) * S)) *
            (|andersonSuffixSum α i| * ‖u i.castSucc - u i.succ‖) := fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hmv := norm_sub_sub_fderiv_at_le hU hDiff hκHat hLipDeriv
          (hu i.succ) (hu i.castSucc) hxBar
        have hui := (Finset.single_le_sum (fun r _ ↦ norm_nonneg _)
          (Finset.mem_univ i)).trans hconsec_sum
        have hux : ‖u i.succ - xBar‖ ≤ (2 + C_γ) / (1 - κ_g) * S := by
          have htri := norm_sub_le_norm_sub_add_norm_sub (u i.succ) (u 0) xBar
          have hu0 := (norm_sub_zero_le_sum_consec u i.succ).trans hconsec_sum
          have hxS := hxBar_dist.trans
            (mul_le_mul_of_nonneg_left hw0_le_S (div_nonneg hCγ h1m_pos.le))
          exact htri.trans ((add_le_add hu0 hxS).trans_eq (by ring))
        have hmid : (1 / 2 : ℝ) * ‖u i.castSucc - u i.succ‖ + ‖u i.succ - xBar‖ ≤
            (3 + C_γ) / (1 - κ_g) * S := by
          linarith [show (1 / 2 : ℝ) * (2 / (1 - κ_g) * S) + (2 + C_γ) / (1 - κ_g) * S =
            (3 + C_γ) / (1 - κ_g) * S by ring]
        refine (mul_le_mul_of_nonneg_left hmv (abs_nonneg _)).trans ?_
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hκHat)
          (mul_nonneg (abs_nonneg (andersonSuffixSum α i)) (norm_nonneg (u i.castSucc - u i.succ)))
        nlinarith
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.mul_sum]
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      exact mul_le_mul_of_nonneg_left hγu (by positivity)
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq
      (by field_simp [h1m_pos.ne']; ring))
  have hsplit : andersonResidual g xNext =
      ((g xNext - g xBar) + (1 - β_k) • wComb) + (g xBar - affineComb (g ∘ u) α) := by
    have hxNext_eq : xNext = xBar + β_k • wComb := andersonStep_eq_add_smul_residual g u α β_k
    have hwComb_eq : wComb = affineComb (g ∘ u) α - xBar := by
      simp only [wComb, xBar, w, affineComb_def, Function.comp_apply, andersonResidual_apply,
        smul_sub, Finset.sum_sub_distrib]
    rw [andersonResidual_apply, hxNext_eq, sub_smul, one_smul, hwComb_eq]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans hlin_part)
    hquad_part).trans_eq (by ring))

/-- Global Hilbert-space trajectory specialization of `pollockRebholz_residual_bound_on` along an
`IsAndersonTrajectory` at step $k \ge 1$. -/
theorem pollockRebholz_residual_bound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {g : X → X} {κ_g κHat_g : ℝ} (hκ1 : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLip : ∀ x y : X, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hDiff : ∀ z : X, DifferentiableAt ℝ g z)
    (hLipDeriv : ∀ x y : X, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    {m : ℕ} {β : ℕ → ℝ} {x : ℕ → X} {α : ∀ n : ℕ, Fin (min n m + 1) → ℝ}
    (htraj : IsAndersonTrajectory (innerₗ X) g m β x α)
    {k : ℕ} (hk : 1 ≤ k) (hβ0 : 0 ≤ β k) (hβ1 : β k ≤ 1) {C_γ : ℝ} (hCγ : 0 ≤ C_γ)
    (hγ : ∑ i : Fin (min k m), |andersonSuffixSum (α k) i| *
        ‖andersonResidual g (andersonWindow x m k i.castSucc) -
          andersonResidual g (andersonWindow x m k i.succ)‖ ≤ C_γ * ‖andersonResidual g (x k)‖) :
    ‖andersonResidual g (x (k + 1))‖ ≤
      ‖andersonResidual g (x k)‖ *
        (andersonGain (innerₗ X) (fun j ↦ andersonResidual g (andersonWindow x m k j)) (α k) *
            ((1 - β k) + κ_g * β k) +
          C_γ * (6 + 3 * C_γ) / (2 * (1 - κ_g) ^ 2) * κHat_g *
            ∑ j : Fin (min k m + 1), ‖andersonResidual g (andersonWindow x m k j)‖) := by
  obtain ⟨hmin, hstep⟩ := htraj.2 k hk; rw [hstep]
  have hw0 : andersonWindow x m k 0 = x k := by simp [andersonWindow_apply]
  rw [← hw0] at hγ ⊢
  exact pollockRebholz_residual_bound_on convex_univ hκ1 hκHat
    (fun a _ b _ ↦ hLip a b) (fun z _ ↦ hDiff z) (fun a _ b _ ↦ hLipDeriv a b)
    (fun _ ↦ mem_univ _) hmin hβ0 hβ1 (mem_univ _) (mem_univ _) hCγ hγ

/-- When the consecutive residual differences $i \mapsto w(u_i) - w(u_{i+1})$ are linearly
independent over $\mathbb{R}$, column conditioning holds automatically and implies the
Pollock–Rebholz one-step residual bound with gain-dependent factor $\sqrt{1 - \theta^2}$. -/
theorem pollockRebholz_residual_bound_of_linearIndependent {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {g : X → X} {U : Set X} (hU : Convex ℝ U)
    {κ_g κHat_g : ℝ} (hκ1 : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hLipDeriv : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    {m' : ℕ} {u : Fin (m' + 1) → X} (hu : ∀ j, u j ∈ U) {α : Fin (m' + 1) → ℝ}
    (hα : IsAndersonMinimizer (innerₗ X) (fun j ↦ andersonResidual g (u j)) α)
    {β_k : ℝ} (hβ0 : 0 ≤ β_k) (hβ1 : β_k ≤ 1)
    (hxBar : affineComb u α ∈ U) (hxNext : andersonStep g u α β_k ∈ U)
    (hLI : LinearIndependent ℝ
      (fun i : Fin m' ↦ andersonResidual g (u i.castSucc) - andersonResidual g (u i.succ))) :
    ∃ C > 0, ‖andersonResidual g (andersonStep g u α β_k)‖ ≤
      ‖andersonResidual g (u 0)‖ *
        (andersonGain (innerₗ X) (fun j ↦ andersonResidual g (u j)) α * ((1 - β_k) + κ_g * β_k) +
          C * Real.sqrt (1 - andersonGain (innerₗ X)
              (fun j ↦ andersonResidual g (u j)) α ^ 2) *
            κHat_g * ∑ j : Fin (m' + 1), ‖andersonResidual g (u j)‖) := by
  let w : Fin (m' + 1) → X := fun j ↦ andersonResidual g (u j)
  let L : (Fin m' → ℝ) →ₗ[ℝ] X :=
    { toFun := fun γ ↦ ∑ i : Fin m', γ i • (w i.castSucc - w i.succ)
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro γ hγ0; ext i
    exact Fintype.linearIndependent_iff.mp hLI γ hγ0 i
  let bStd := Pi.basisFun ℝ (Fin m')
  obtain ⟨cS, hcS_pos, hcS⟩ := exists_formNorm_le_mul_of_finiteDimensional
    ((isInnerProductForm_innerₗ X).compl₁₂ hL_inj) (isInnerProductForm_euclidCoordForm bStd)
  let M_w : ℝ := ∑ i : Fin m', ‖w i.castSucc - w i.succ‖ + 1
  have hMw_pos : 0 < M_w :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  set s := Real.sqrt (1 - andersonGain (innerₗ X) w α ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_one : s ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (andersonGain (innerₗ X) w α)]
  let C_S : ℝ := M_w * cS; have hCS_pos : 0 < C_S := mul_pos hMw_pos hcS_pos
  have hγ_bd : ∑ i : Fin m', |andersonSuffixSum α i| * ‖w i.castSucc - w i.succ‖ ≤
      (C_S * s) * ‖w 0‖ := by
    let γ := andersonSuffixSum α
    have hcoord : ∀ i : Fin m', |γ i| ≤ formNorm (euclidCoordForm bStd) γ := fun i ↦ by
      have hsq : γ i ^ 2 ≤ formNorm (euclidCoordForm bStd) γ ^ 2 := by
        rw [formNorm_euclidCoordForm_sq]
        simpa [bStd] using Finset.single_le_sum (fun k _ ↦ sq_nonneg (γ k)) (Finset.mem_univ i)
      exact (Real.sqrt_sq_eq_abs (γ i)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (formNorm_nonneg _ _)))
    have hsum1 : ∑ i : Fin m', |γ i| * ‖w i.castSucc - w i.succ‖ ≤
        M_w * formNorm (euclidCoordForm bStd) γ := by
      refine (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)).trans ?_
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (formNorm_nonneg _ _)
    have hLγ : formNorm ((innerₗ X).compl₁₂ L L) γ = s * ‖w 0‖ := by
      rw [formNorm_compl₁₂, show L γ = w 0 - affineComb w α from
        (sub_affineComb_eq_sum_andersonSuffixSum w hα.isAffineWeight).symm,
        formNorm_sub_affineComb_eq_sqrt_mul (isInnerProductForm_innerₗ X) hα, formNorm_innerₗ]
    exact hsum1.trans ((mul_le_mul_of_nonneg_left (hcS γ) hMw_pos.le).trans_eq
      (by rw [hLγ]; dsimp only [C_S]; ring))
  have hmain := pollockRebholz_residual_bound_on hU hκ1 hκHat hLip hDiff hLipDeriv hu hα
    hβ0 hβ1 hxBar hxNext (mul_nonneg hCS_pos.le hs_nn) hγ_bd
  refine ⟨C_S * (6 + 3 * C_S) / (2 * (1 - κ_g) ^ 2),
    div_pos (mul_pos hCS_pos (by positivity)) (by positivity), hmain.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (norm_nonneg _)
  have hcoef : C_S * s * (6 + 3 * (C_S * s)) ≤ C_S * (6 + 3 * C_S) * s := by
    have : C_S * (6 + 3 * C_S) * s - C_S * s * (6 + 3 * (C_S * s)) =
        3 * C_S ^ 2 * s * (1 - s) := by ring
    linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * C_S ^ 2) hs_nn)
      (sub_nonneg.mpr hs_le_one)]
  have hdiv : C_S * s * (6 + 3 * (C_S * s)) / (2 * (1 - κ_g) ^ 2) ≤
      C_S * (6 + 3 * C_S) / (2 * (1 - κ_g) ^ 2) * s := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcoef (by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hκHat)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)

/-- **Unconditional depth-$1$ Pollock–Rebholz residual bound**: at depth $m = 1$, consecutive
residual conditioning holds automatically with $C_\gamma = \sqrt{1 - \theta^2} \le 1$ without any
linear-independence or weight-boundedness assumption. -/
theorem pollockRebholz_residual_bound_depth_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {g : X → X} {U : Set X} (hU : Convex ℝ U)
    {κ_g κHat_g : ℝ} (hκ1 : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hLipDeriv : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    {u : Fin 2 → X} (hu : ∀ j, u j ∈ U) {α : Fin 2 → ℝ}
    (hα : IsAndersonMinimizer (innerₗ X) (fun j ↦ andersonResidual g (u j)) α)
    {β_k : ℝ} (hβ0 : 0 ≤ β_k) (hβ1 : β_k ≤ 1)
    (hxBar : affineComb u α ∈ U) (hxNext : andersonStep g u α β_k ∈ U) :
    ‖andersonResidual g (andersonStep g u α β_k)‖ ≤
      ‖andersonResidual g (u 0)‖ *
        (andersonGain (innerₗ X) (fun j ↦ andersonResidual g (u j)) α * ((1 - β_k) + κ_g * β_k) +
          (9 / (2 * (1 - κ_g) ^ 2)) *
            Real.sqrt (1 - andersonGain (innerₗ X) (fun j ↦ andersonResidual g (u j)) α ^ 2) *
            κHat_g * (‖andersonResidual g (u 0)‖ + ‖andersonResidual g (u 1)‖)) := by
  let w : Fin 2 → X := fun j ↦ andersonResidual g (u j)
  set s := Real.sqrt (1 - andersonGain (innerₗ X) w α ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_one : s ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (andersonGain (innerₗ X) w α)]
  have hγ_eq : ∑ i : Fin 1, |andersonSuffixSum α i| * ‖w i.castSucc - w i.succ‖ = s * ‖w 0‖ := by
    have hnorm := formNorm_sub_affineComb_eq_sqrt_mul (isInnerProductForm_innerₗ X) hα
    rw [formNorm_innerₗ, formNorm_innerₗ] at hnorm
    change ‖w 0 - affineComb w α‖ = s * ‖w 0‖ at hnorm
    rw [sub_affineComb_eq_sum_andersonSuffixSum w hα.isAffineWeight] at hnorm
    simpa only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs] using hnorm
  have hmain := pollockRebholz_residual_bound_on hU hκ1 hκHat hLip hDiff hLipDeriv hu hα
    hβ0 hβ1 hxBar hxNext hs_nn hγ_eq.le
  refine hmain.trans ?_; rw [Fin.sum_univ_two]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (norm_nonneg _)
  have hdiv : s * (6 + 3 * s) / (2 * (1 - κ_g) ^ 2) ≤ 9 / (2 * (1 - κ_g) ^ 2) * s := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hκHat)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end AndersonResidualBounds

end Papers.arxiv_2501_08855
