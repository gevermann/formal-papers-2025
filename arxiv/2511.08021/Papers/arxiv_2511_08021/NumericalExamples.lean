module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.ControlVariateOptimization
public import PaperLib.Probability.BrownianMotion.Parabolic.Basic
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.MarkovianBSDEDiffusion.FeynmanKac
public import PaperLib.Probability.StochasticDifferentialEquation.DossSussmann.Flow
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Illustrations: Multiplicative Noise SDEs, Feynman–Kac PDE, and Double-Well Potential

Formalization of Sections 4.1.1 (`L991–1063`), 4.1.2 (`L1064–1119`), and 4.2 (`L1174–1239`) of
Garnier and Mertz (`arXiv:2511.08021v1`). Errata: None.

1. **Section 4.1.1 Example 1 (`eq:sde1`, `eq:empirical_quadratic_error`, `fig:BSIGMAGENERAL1`)**:
   driftless Stratonovich form, global Doss–Sussmann flow `ex1Flow`, pathwise controlled ODE,
   closed-form Brownian moments/variance (`ex1Solution`), `empiricalQuadraticError` unbiasedness
   and variance, and Figure 1 six-configuration slope optimality (`fig1Config`).
2. **Section 4.1.2 Example 2 (`eq:sde2`, `fig:BSIGMAGENERAL2`)**: Feynman–Kac PDE operator bridge
   `ex2PDEResidual_eq_spaceTimeItoGenerator`, conditional expectation representation
   `ex2_feynmanKac_condExp_ae_eq`, and explicit classical solution `ex2ExplicitPDE`.
3. **Section 4.2 Double-Well Potential (`eq:sde3`, `fig:RKBROWNIANPARTICLE3`)**: quartic potential
   `doubleWellPotential`, equilibria $\{-1, 0, 2\}$, strict local extrema, and Figure 3 SRA1 +
   parabola six-configuration slope optimality (`fig3Config`).
-/

public section

open MeasureTheory Finset Filter Set Function ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal

namespace Papers.arxiv_2511_08021

section Example1MultiplicativeSDE

/-- Drift coefficient $b(x) = \frac{1}{2} x$ of Example 1 (`eq:sde1`). -/
noncomputable def ex1Drift (x : ℝ) : ℝ := (1 / 2 : ℝ) * x
/-- Function-level expansion of `ex1Drift`. -/
lemma ex1Drift_def : ex1Drift = fun x ↦ (1 / 2 : ℝ) * x := by rfl
/-- Pointwise evaluation of `ex1Drift`. -/
@[simp, grind =] lemma ex1Drift_apply (x : ℝ) : ex1Drift x = (1 / 2 : ℝ) * x := by rfl
/-- Non-degenerate multiplicative volatility $\sigma(x) = \sqrt{1 + x^2}$ of Example 1. -/
noncomputable def ex1Vol (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
/-- Function-level expansion of `ex1Vol`. -/
lemma ex1Vol_def : ex1Vol = fun x ↦ Real.sqrt (1 + x ^ 2) := by rfl
/-- Pointwise evaluation of `ex1Vol`. -/
@[simp, grind =] lemma ex1Vol_apply (x : ℝ) : ex1Vol x = Real.sqrt (1 + x ^ 2) := by rfl
private lemma hasDerivAt_ex1Vol (x : ℝ) : HasDerivAt ex1Vol (x / Real.sqrt (1 + x ^ 2)) x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
  rw [ex1Vol_def]
  exact (hsq.sqrt hpos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
/-- In Stratonovich form, Example 1 (`eq:sde1`, `L1001`) is identically driftless. -/
theorem itoToStratonovichDrift_ex1 : itoToStratonovichDrift ex1Drift ex1Vol = 0 := by
  ext x
  rw [itoToStratonovichDrift_apply, Pi.zero_apply, ex1Drift_apply, ex1Vol_apply,
    (hasDerivAt_ex1Vol x).deriv]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + x ^ 2)).ne']; ring

/-- Global Doss–Sussmann dispersion flow $\Phi(z, y) = \sinh(\mathrm{arsinh}(y) + z)$. -/
noncomputable def ex1Flow (z y : ℝ) : ℝ := Real.sinh (Real.arsinh y + z)
/-- Function-level expansion of `ex1Flow`. -/
lemma ex1Flow_def : ex1Flow = fun z y ↦ Real.sinh (Real.arsinh y + z) := by rfl
/-- Pointwise evaluation of `ex1Flow`. -/
@[simp, grind =] lemma ex1Flow_apply (z y : ℝ) :
    ex1Flow z y = Real.sinh (Real.arsinh y + z) := by rfl
/-- Spatial variational derivative $J(z, y) = \cosh(\mathrm{arsinh}(y) + z) / \sqrt{1 + y^2}$. -/
noncomputable def ex1FlowVar (z y : ℝ) : ℝ :=
  Real.cosh (Real.arsinh y + z) / Real.sqrt (1 + y ^ 2)
/-- Function-level expansion of `ex1FlowVar`. -/
lemma ex1FlowVar_def :
    ex1FlowVar = fun z y ↦ Real.cosh (Real.arsinh y + z) / Real.sqrt (1 + y ^ 2) := by rfl
/-- Pointwise evaluation of `ex1FlowVar`. -/
@[simp, grind =] lemma ex1FlowVar_apply (z y : ℝ) :
    ex1FlowVar z y = Real.cosh (Real.arsinh y + z) / Real.sqrt (1 + y ^ 2) := by rfl
/-- `(ex1Flow, ex1FlowVar)` is a global Doss–Sussmann dispersion flow for `ex1Vol`. -/
theorem isGlobalDispersionFlow_ex1Flow : IsGlobalDispersionFlow ex1Vol ex1Flow ex1FlowVar := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ Real.arsinh p.2 + p.1) :=
    (Real.continuous_arsinh.comp continuous_snd).add continuous_fst
  refine ⟨Real.continuous_sinh.comp hc, (Real.continuous_cosh.comp hc).div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.pow 2)))
      (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'),
    fun y ↦ by simp [ex1Flow_apply], fun z y ↦ ?_,
    fun _ _ ↦ div_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr (by positivity)),
    fun z y ↦ ?_, fun z₁ z₂ y ↦ ?_⟩
  · rw [ex1Vol_apply, ex1Flow_apply, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
    exact ((Real.hasDerivAt_sinh (Real.arsinh y + z)).comp z
      ((hasDerivAt_id z).const_add (Real.arsinh y))).congr_deriv (mul_one _)
  · exact ((Real.hasDerivAt_sinh (Real.arsinh y + z)).comp y
      ((Real.hasDerivAt_arsinh y).add_const z)).congr_deriv
      (by rw [ex1FlowVar_apply, div_eq_mul_inv])
  · simp only [ex1Flow_apply, Real.arsinh_sinh]; congr 1; ring
/-- For any $C^1$ path $w : \mathbb{R} \to \mathbb{R}$ with $w(0) = 0$, $t \mapsto \Phi(w(t), x_0)$
solves the driftless Stratonovich controlled integral ODE for `ex1Vol`. -/
theorem solvesControlledIntegralODE_ex1Flow (x₀ : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hw0 : w 0 = 0) :
    SolvesControlledIntegralODE 0 ex1Vol x₀ w (fun t : ℝ≥0 ↦ ex1Flow (w t) x₀) := by
  have hΦ : ContDiff ℝ 1 (uncurry ex1Flow) :=
    Real.contDiff_sinh.comp ((Real.contDiff_arsinh.comp contDiff_snd).add contDiff_fst)
  have hred : SolvesDossSussmannReduced ex1Flow ex1FlowVar 0 x₀ (fun t : ℝ≥0 ↦ w t) (fun _ ↦ x₀) :=
    ⟨continuous_const, fun _ ↦ by simp [dossSussmannReducedField_apply]⟩
  have hode := (solvesDossSussmannReduced_iff_solvesControlledIntegralODE
    isGlobalDispersionFlow_ex1Flow hΦ continuous_const hw x₀ (fun _ ↦ x₀)).mp hred
  have hrec : dossSussmannReconstruct ex1Flow (fun t : ℝ≥0 ↦ w t) (fun _ ↦ x₀) =
      fun t : ℝ≥0 ↦ ex1Flow (w t) x₀ := by
    ext t; rw [dossSussmannReconstruct_apply, NNReal.coe_zero, hw0, sub_zero]
  rwa [hrec] at hode

/-- Closed-form Brownian solution $X_t(\omega) = \sinh(\mathrm{arsinh}(x_0) + W_t(\omega))$. -/
noncomputable def ex1Solution {Ω : Type*} (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sinh (Real.arsinh x₀ + W t ω)
/-- Function-level expansion of `ex1Solution`. -/
lemma ex1Solution_def {Ω : Type*} (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ex1Solution x₀ W = fun t ω ↦ Real.sinh (Real.arsinh x₀ + W t ω) := by rfl
/-- Pointwise evaluation of `ex1Solution`. -/
@[simp, grind =] lemma ex1Solution_apply {Ω : Type*} (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ex1Solution x₀ W t ω = Real.sinh (Real.arsinh x₀ + W t ω) := by rfl
/-- Addition-formula decomposition of `ex1Solution` (`L999`). -/
theorem ex1Solution_eq_cosh_add_sinh {Ω : Type*} (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ex1Solution x₀ W t ω =
      x₀ * Real.cosh (W t ω) + Real.sqrt (x₀ ^ 2 + 1) * Real.sinh (W t ω) := by
  rw [ex1Solution_apply, Real.sinh_add, Real.sinh_arsinh, Real.cosh_arsinh, add_comm 1 (x₀ ^ 2)]
/-- Representation of $\cosh(W_t)$ via `TauCeti.Probability.geometricBrownianMotion`. -/
theorem cosh_eq_geometricBrownianMotion {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.cosh (W t ω) = (geometricBrownianMotion 1 (1 / 2) 1 W t ω +
      geometricBrownianMotion 1 (1 / 2) (-1) W t ω) / 2 := by
  have hp : geometricBrownianMotion 1 (1 / 2) 1 W t ω = Real.exp (W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  have hm : geometricBrownianMotion 1 (1 / 2) (-1) W t ω = Real.exp (-W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  rw [hp, hm, Real.cosh_eq]
/-- Representation of $\sinh(W_t)$ via `TauCeti.Probability.geometricBrownianMotion`. -/
theorem sinh_eq_geometricBrownianMotion {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.sinh (W t ω) = (geometricBrownianMotion 1 (1 / 2) 1 W t ω -
      geometricBrownianMotion 1 (1 / 2) (-1) W t ω) / 2 := by
  have hp : geometricBrownianMotion 1 (1 / 2) 1 W t ω = Real.exp (W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  have hm : geometricBrownianMotion 1 (1 / 2) (-1) W t ω = Real.exp (-W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  rw [hp, hm, Real.sinh_eq]
/-- Square-integrability `MemLp (ex1Solution x₀ W t) 2 P` for any pre-Brownian motion `W`. -/
theorem memLp_ex1Solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x₀ : ℝ) (t : ℝ≥0) : MemLp (ex1Solution x₀ W t) 2 P := by
  have hp := hW.memLp_geometricBrownianMotion 1 (1 / 2) 1 t (p := 2) (by simp)
  have hm := hW.memLp_geometricBrownianMotion 1 (1 / 2) (-1) t (p := 2) (by simp)
  have hcosh : MemLp (fun ω ↦ Real.cosh (W t ω)) 2 P := by
    rw [show (fun ω ↦ Real.cosh (W t ω)) = fun ω ↦ (2 : ℝ)⁻¹ * (geometricBrownianMotion 1 (1 / 2)
      1 W t ω + geometricBrownianMotion 1 (1 / 2) (-1) W t ω) by
      ext ω; rw [cosh_eq_geometricBrownianMotion]; ring]
    exact (hp.add hm).const_mul (2 : ℝ)⁻¹
  have hsinh : MemLp (fun ω ↦ Real.sinh (W t ω)) 2 P := by
    rw [show (fun ω ↦ Real.sinh (W t ω)) = fun ω ↦ (2 : ℝ)⁻¹ * (geometricBrownianMotion 1 (1 / 2)
      1 W t ω - geometricBrownianMotion 1 (1 / 2) (-1) W t ω) by
      ext ω; rw [sinh_eq_geometricBrownianMotion]; ring]
    exact (hp.sub hm).const_mul (2 : ℝ)⁻¹
  rw [funext (ex1Solution_eq_cosh_add_sinh x₀ W t)]
  exact (hcosh.const_mul x₀).add (hsinh.const_mul (Real.sqrt (x₀ ^ 2 + 1)))
/-- Integrability of `ex1Solution x₀ W t` under `P` for any pre-Brownian motion `W`. -/
theorem integrable_ex1Solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x₀ : ℝ) (t : ℝ≥0) : Integrable (ex1Solution x₀ W t) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (memLp_ex1Solution hW x₀ t).integrable one_le_two
/-- Exact first moment $\mathbb{E}[X_t] = x_0 e^{t / 2}$ of Example 1. -/
theorem integral_ex1Solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, ex1Solution x₀ W t ω ∂P = x₀ * Real.exp ((t : ℝ) / 2) := by
  have hip := hW.integrable_geometricBrownianMotion 1 (1 / 2) 1 t
  have him := hW.integrable_geometricBrownianMotion 1 (1 / 2) (-1) t
  have hcosh_i : Integrable (fun ω ↦ Real.cosh (W t ω)) P := by
    rw [funext (cosh_eq_geometricBrownianMotion W t)]; exact (hip.add him).div_const 2
  have hsinh_i : Integrable (fun ω ↦ Real.sinh (W t ω)) P := by
    rw [funext (sinh_eq_geometricBrownianMotion W t)]; exact (hip.sub him).div_const 2
  have hcosh_int : ∫ ω, Real.cosh (W t ω) ∂P = Real.exp ((t : ℝ) / 2) := by
    simp_rw [cosh_eq_geometricBrownianMotion]
    rw [integral_div, integral_add hip him, hW.integral_geometricBrownianMotion 1 (1 / 2) 1 t,
      hW.integral_geometricBrownianMotion 1 (1 / 2) (-1) t]; ring_nf
  have hsinh_int : ∫ ω, Real.sinh (W t ω) ∂P = 0 := by
    simp_rw [sinh_eq_geometricBrownianMotion]
    rw [integral_div, integral_sub hip him, hW.integral_geometricBrownianMotion 1 (1 / 2) 1 t,
      hW.integral_geometricBrownianMotion 1 (1 / 2) (-1) t]; ring
  simp_rw [ex1Solution_eq_cosh_add_sinh]
  rw [integral_add (hcosh_i.const_mul x₀) (hsinh_i.const_mul _), integral_const_mul,
    integral_const_mul, hcosh_int, hsinh_int]; ring
/-- Closed-form terminal expectation $\mathbb{E}[X_1] = x_0 e^{1 / 2}$ at $t = 1$ (`L1002`). -/
theorem integral_ex1Solution_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (x₀ : ℝ) :
    ∫ ω, ex1Solution x₀ W 1 ω ∂P = x₀ * Real.exp (1 / 2) := by
  simpa using integral_ex1Solution hW x₀ 1

private lemma ex1Solution_sq_eq_gbm {Ω : Type*} (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (ex1Solution x₀ W t ω) ^ 2 =
      (Real.exp (2 * Real.arsinh x₀) * geometricBrownianMotion 1 2 2 W t ω +
        Real.exp (-2 * Real.arsinh x₀) * geometricBrownianMotion 1 2 (-2) W t ω - 2) / 4 := by
  have hg2 : geometricBrownianMotion 1 2 2 W t ω = Real.exp (2 * W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  have hgm2 : geometricBrownianMotion 1 2 (-2) W t ω = Real.exp (-2 * W t ω) := by
    rw [geometricBrownianMotion_def]; ring_nf
  have h1 : Real.exp (2 * Real.arsinh x₀) * Real.exp (2 * W t ω) =
      (Real.exp (Real.arsinh x₀ + W t ω)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-2 * Real.arsinh x₀) * Real.exp (-2 * W t ω) =
      (Real.exp (-(Real.arsinh x₀ + W t ω))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (Real.arsinh x₀ + W t ω) * Real.exp (-(Real.arsinh x₀ + W t ω)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [ex1Solution_apply, Real.sinh_eq, hg2, hgm2, h1, h2]; linear_combination -(h3 / 2)

/-- Closed-form variance $\mathrm{Var}(X_t) = x_0^2 e^t (e^t - 1) + \frac{1}{2}(e^{2t} - 1)$
of `ex1Solution x₀ W t` for any pre-Brownian motion `W`. -/
theorem variance_ex1Solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x₀ : ℝ) (t : ℝ≥0) :
    variance (ex1Solution x₀ W t) P =
      x₀ ^ 2 * Real.exp (t : ℝ) * (Real.exp (t : ℝ) - 1) + (Real.exp (2 * (t : ℝ)) - 1) / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hi2p := hW.integrable_geometricBrownianMotion 1 2 2 t
  have hi2m := hW.integrable_geometricBrownianMotion 1 2 (-2) t
  have hsum_i : Integrable (fun ω ↦
      Real.exp (2 * Real.arsinh x₀) * geometricBrownianMotion 1 2 2 W t ω +
        Real.exp (-2 * Real.arsinh x₀) * geometricBrownianMotion 1 2 (-2) W t ω) P :=
    (hi2p.const_mul _).add (hi2m.const_mul _)
  have ears : Real.exp (2 * Real.arsinh x₀) + Real.exp (-2 * Real.arsinh x₀) = 4 * x₀ ^ 2 + 2 := by
    rw [show 2 * Real.arsinh x₀ = (2 : ℕ) * Real.arsinh x₀ by norm_num,
      show -2 * Real.arsinh x₀ = (2 : ℕ) * Real.arsinh (-x₀) by rw [Real.arsinh_neg]; ring,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_arsinh, Real.exp_arsinh, neg_sq]
    linear_combination 2 * (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x₀ ^ 2))
  have hsq_int : ∫ ω, (ex1Solution x₀ W t ω) ^ 2 ∂P =
      (x₀ ^ 2 + 1 / 2) * Real.exp (2 * (t : ℝ)) - 1 / 2 := by
    simp_rw [ex1Solution_sq_eq_gbm]
    rw [integral_div, integral_sub hsum_i (integrable_const 2),
      integral_add (hi2p.const_mul _) (hi2m.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hW.integral_geometricBrownianMotion 1 2 2 t,
      hW.integral_geometricBrownianMotion 1 2 (-2) t]
    linear_combination (Real.exp (2 * (t : ℝ)) / 4) * ears
  have hmean_sq : (∫ ω, ex1Solution x₀ W t ω ∂P) ^ 2 = x₀ ^ 2 * Real.exp (t : ℝ) := by
    rw [integral_ex1Solution hW x₀ t, mul_pow, ← Real.exp_nat_mul]
    congr 1; rw [← Real.exp_eq_exp]; ring_nf
  have hexp2 : Real.exp (2 * (t : ℝ)) = Real.exp (t : ℝ) * Real.exp (t : ℝ) := by
    rw [← Real.exp_add]; ring_nf
  rw [variance_eq_sub (memLp_ex1Solution hW x₀ t), Pi.pow_def, hsq_int, hmean_sq]
  linear_combination x₀ ^ 2 * hexp2
/-- Strict positivity of `variance (ex1Solution x₀ W t) P` for $t > 0$. -/
theorem variance_ex1Solution_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (x₀ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    0 < variance (ex1Solution x₀ W t) P := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  rw [variance_ex1Solution hW x₀ t]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (sq_nonneg x₀) (Real.exp_nonneg _))
      (sub_nonneg.mpr (Real.one_le_exp htR.le)))
    (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))) zero_lt_two)
/-- Concrete non-vacuity witness: positive terminal variance on `stdWienerInfinitePi`. -/
theorem variance_ex1Solution_gluedWiener_pos (x₀ : ℝ) :
    0 < variance (ex1Solution x₀ gluedWienerProcess 1) stdWienerInfinitePi :=
  variance_ex1Solution_pos isPreBrownianReal_gluedWienerProcess x₀ one_pos

end Example1MultiplicativeSDE

section EmpiricalQuadraticErrorAndFig1

/-- Outer empirical quadratic error $\mathcal{E}_{M''}$ (`eq:empirical_quadratic_error`). -/
noncomputable def empiricalQuadraticError (M'' : ℕ) (Ihat : ℕ → ℝ) (I : ℝ) : ℝ :=
  mcSampleMean M'' (fun m'' ↦ (Ihat m'' - I) ^ 2)
/-- Definitional expansion of `empiricalQuadraticError` via `mcSampleMean`. -/
lemma empiricalQuadraticError_def (M'' : ℕ) (Ihat : ℕ → ℝ) (I : ℝ) :
    empiricalQuadraticError M'' Ihat I = mcSampleMean M'' (fun m'' ↦ (Ihat m'' - I) ^ 2) := by rfl
/-- Pointwise sum evaluation formula for `empiricalQuadraticError`. -/
@[simp, grind =] lemma empiricalQuadraticError_apply (M'' : ℕ) (Ihat : ℕ → ℝ) (I : ℝ) :
    empiricalQuadraticError M'' Ihat I =
      (M'' : ℝ)⁻¹ * ∑ m'' ∈ range M'', (Ihat m'' - I) ^ 2 := by rfl

/-- Unbiasedness $\mathbb{E}[\mathcal{E}_{M''}] = \mathrm{MSE}(\hat{I}_0, I; P)$. -/
theorem integral_empiricalQuadraticError_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M'' : ℕ} (hM'' : 1 ≤ M'') {Ihat : ℕ → Ω → ℝ} {I : ℝ}
    (hmem : MemLp (Ihat 0) 2 P) (hident : ∀ m'' < M'', IdentDistrib (Ihat m'') (Ihat 0) P P) :
    ∫ ω, empiricalQuadraticError M'' (fun m'' ↦ Ihat m'' ω) I ∂P =
      meanSquaredError (Ihat 0) I P := by
  have hg : Measurable (fun x : ℝ ↦ (x - I) ^ 2) := by fun_prop
  have hint0 : Integrable (fun ω ↦ (Ihat 0 ω - I) ^ 2) P :=
    (hmem.sub (memLp_const I)).integrable_sq
  have hid_sq := fun m'' hm'' ↦ (hident m'' hm'').comp hg
  rw [funext fun ω ↦ empiricalQuadraticError_def M'' (fun m'' ↦ Ihat m'' ω) I]
  exact integral_mcSampleMean_eq hM'' (fun m'' hm'' ↦ (hid_sq m'' hm'').symm.integrable_snd hint0)
    (fun m'' hm'' ↦ (hid_sq m'' hm'').integral_eq.trans (meanSquaredError_apply _ _ _).symm)
/-- Exact variance ($L^2$ concentration) of `empiricalQuadraticError` across $M'' \ge 1$
identically distributed, pairwise independent replications. -/
theorem variance_empiricalQuadraticError_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M'' : ℕ} (hM'' : 1 ≤ M'') {Ihat : ℕ → Ω → ℝ} {I : ℝ}
    (hmem4 : MemLp (fun ω ↦ (Ihat 0 ω - I) ^ 2) 2 P)
    (hident : ∀ m'' < M'', IdentDistrib (Ihat m'') (Ihat 0) P P)
    (hindep : Pairwise fun i j ↦ IndepFun (Ihat i) (Ihat j) P) :
    variance (fun ω ↦ empiricalQuadraticError M'' (fun m'' ↦ Ihat m'' ω) I) P =
      variance (fun ω ↦ (Ihat 0 ω - I) ^ 2) P / (M'' : ℝ) := by
  have hg : Measurable (fun x : ℝ ↦ (x - I) ^ 2) := by fun_prop
  have hid_sq := fun m'' hm'' ↦ (hident m'' hm'').comp hg
  have hmem := fun m'' hm'' ↦ (hid_sq m'' hm'').symm.memLp_snd hmem4
  rw [funext fun ω ↦ empiricalQuadraticError_def M'' (fun m'' ↦ Ihat m'' ω) I]
  exact variance_mcSampleMean_of_cov_eq_zero hM'' hmem
    (fun m'' hm'' ↦ (hid_sq m'' hm'').variance_eq)
    (fun i hi j hj hij ↦ ((hindep hij).comp hg hg).covariance_eq_zero (hmem i hi) (hmem j hj))

/-- Power-law budget identity: $(h, h', M, M') = (\mathcal{C}^{-x}, \mathcal{C}^{-y},
\mathcal{C}^{1 - x}, \mathcal{C}^{1 - y})$ achieves `cvCost = 2 * C` for $\mathcal{C} > 0$. -/
theorem cvCost_powerLaw_eq (x y : ℝ) {C : ℝ} (hC : 0 < C) :
    cvCost (C ^ (-x)) (C ^ (-y)) (C ^ (1 - x)) (C ^ (1 - y)) = 2 * C := by
  rw [cvCost_apply, ← Real.rpow_sub hC, ← Real.rpow_sub hC]
  rw [show 1 - x - -x = (1 : ℝ) by ring, show 1 - y - -y = (1 : ℝ) by ring, Real.rpow_one]; ring
private lemma cvErrorBound_powerLaw_eq (α β γ x y : ℝ) {C : ℝ} (hC : 0 < C) :
    cvErrorBound α β γ (C ^ (-x)) (C ^ (-y)) (C ^ (1 - x)) (C ^ (1 - y)) =
      C ^ (-2 * α * y) + C ^ (x - 1) + C ^ (-2 * γ * x + y - 1) + C ^ ((1 - 2 * β) * y - 1) := by
  have h1 : (C ^ (-y)) ^ (2 * α) = C ^ (-2 * α * y) := by
    rw [← Real.rpow_mul hC.le]; congr 1; ring
  have h2 : 1 / C ^ (1 - x) = C ^ (x - 1) := by rw [one_div, ← Real.rpow_neg hC.le]; congr 1; ring
  have h3 : (C ^ (-x)) ^ (2 * γ) / C ^ (1 - y) = C ^ (-2 * γ * x + y - 1) := by
    rw [← Real.rpow_mul hC.le, ← Real.rpow_sub hC]; congr 1; ring
  have h4 : (C ^ (-y)) ^ (2 * β) / C ^ (1 - y) = C ^ ((1 - 2 * β) * y - 1) := by
    rw [← Real.rpow_mul hC.le, ← Real.rpow_sub hC]; congr 1; ring
  rw [cvErrorBound_apply, add_div, h1, h2, h3, h4]; ring

/-- Six exponent pairs $(x, y)$ from Figures 1 and 2 (`fig:BSIGMAGENERAL1`, `L1058`). -/
noncomputable def fig1Config : Fin 6 → ℝ × ℝ
  | 0 => (1 / 7, 2 / 7)
  | 1 => (1 / 7, 3 / 7)
  | 2 => (1 / 7, 4 / 7)
  | 3 => (2 / 7, 3 / 7)
  | 4 => (2 / 7, 4 / 7)
  | 5 => (3 / 7, 4 / 7)
/-- Optimal configuration S2 $(1/7, 3/7)$ of Figure 1. -/
@[simp, grind =] lemma fig1Config_one : fig1Config 1 = (1 / 7, 3 / 7) := by rfl
/-- Configuration S2 (`idx = 1`) matches `(cvOptH 1 1 C, cvOptHp 1 1 C, cvOptM 1 1 C,
cvOptMp 1 1 C)`. -/
theorem fig1Config_one_eq_cvOpt (C : ℝ) :
    C ^ (-(fig1Config 1).1) = cvOptH 1 1 C ∧ C ^ (-(fig1Config 1).2) = cvOptHp 1 1 C ∧
      C ^ (1 - (fig1Config 1).1) = cvOptM 1 1 C ∧ C ^ (1 - (fig1Config 1).2) = cvOptMp 1 1 C := by
  simp only [fig1Config_one, cvOptH_apply, cvOptHp_apply, cvOptM_apply, cvOptMp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (congr 1; norm_num)
/-- Two-sided $\Theta(\mathcal{C}^{-6/7})$ error bound for configuration S2 (`idx = 1`) at
Euler + parabola orders ($\alpha = 1, \beta = 1/2, \gamma = 1$) for $\mathcal{C} \ge 1$. -/
theorem fig1_s2_cvErrorBound_bounds {C : ℝ} (hC : 1 ≤ C) :
    3 * C ^ (-(6 / 7 : ℝ)) ≤
        cvErrorBound 1 (1 / 2) 1 (C ^ (-(fig1Config 1).1)) (C ^ (-(fig1Config 1).2))
          (C ^ (1 - (fig1Config 1).1)) (C ^ (1 - (fig1Config 1).2)) ∧
      cvErrorBound 1 (1 / 2) 1 (C ^ (-(fig1Config 1).1)) (C ^ (-(fig1Config 1).2))
          (C ^ (1 - (fig1Config 1).1)) (C ^ (1 - (fig1Config 1).2)) ≤
        4 * C ^ (-(6 / 7 : ℝ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [fig1Config_one, cvErrorBound_powerLaw_eq 1 (1 / 2) 1 (1 / 7) (3 / 7) hC0,
    show (-2 : ℝ) * 1 * (3 / 7) = -(6 / 7 : ℝ) by norm_num,
    show (1 / 7 : ℝ) - 1 = -(6 / 7 : ℝ) by norm_num,
    show (-2 : ℝ) * 1 * (1 / 7) + 3 / 7 - 1 = -(6 / 7 : ℝ) by norm_num,
    show (1 - 2 * (1 / 2 : ℝ)) * (3 / 7) - 1 = -1 by norm_num]
  have hnn : 0 ≤ C ^ (-1 : ℝ) := Real.rpow_nonneg hC0.le _
  have hle := Real.rpow_le_rpow_of_exponent_le hC (by norm_num : (-1 : ℝ) ≤ -(6 / 7 : ℝ))
  constructor <;> linarith
private lemma rpow_le_four_sum {C r e₁ e₂ e₃ e₄ : ℝ} (hC : 1 ≤ C)
    (h : r ≤ e₁ ∨ r ≤ e₂ ∨ r ≤ e₃) : C ^ r ≤ C ^ e₁ + C ^ e₂ + C ^ e₃ + C ^ e₄ := by
  have hnn := fun e : ℝ ↦ Real.rpow_nonneg (zero_le_one.trans hC) e
  rcases h with h1 | h2 | h3
  · linarith [Real.rpow_le_rpow_of_exponent_le hC h1, hnn e₂, hnn e₃, hnn e₄]
  · linarith [Real.rpow_le_rpow_of_exponent_le hC h2, hnn e₁, hnn e₃, hnn e₄]
  · linarith [Real.rpow_le_rpow_of_exponent_le hC h3, hnn e₁, hnn e₂, hnn e₄]
/-- Suboptimality lower bound for Figure 1: every configuration `idx ≠ 1` incurs error at least
$\mathcal{C}^{-5/7}$ for all $\mathcal{C} \ge 1$. -/
theorem fig1_suboptimal_cvErrorBound_ge {idx : Fin 6} (hidx : idx ≠ 1) {C : ℝ} (hC : 1 ≤ C) :
    C ^ (-(5 / 7 : ℝ)) ≤
      cvErrorBound 1 (1 / 2) 1 (C ^ (-(fig1Config idx).1)) (C ^ (-(fig1Config idx).2))
        (C ^ (1 - (fig1Config idx).1)) (C ^ (1 - (fig1Config idx).2)) := by
  rw [cvErrorBound_powerLaw_eq 1 (1 / 2) 1 _ _ (lt_of_lt_of_le zero_lt_one hC)]
  fin_cases idx <;> first | exact absurd rfl hidx |
    (dsimp only [fig1Config]; exact rpow_le_four_sum hC (by norm_num))
/-- Strict theoretical slope hierarchy in Figures 1 and 2 (`-6/7 < -5/7 < -2/3`). -/
theorem fig1_slope_ordering :
    -(6 / 7 : ℝ) < -(5 / 7 : ℝ) ∧ -(5 / 7 : ℝ) < -(2 / 3 : ℝ) := by norm_num
end EmpiricalQuadraticErrorAndFig1

section Example2FeynmanKac
/-- Mean-reverting drift coefficient $b(x) = -x$ of Example 2 (`eq:sde2`). -/
def ex2Drift (x : ℝ) : ℝ := -x
/-- Function-level expansion of `ex2Drift`. -/
lemma ex2Drift_def : ex2Drift = fun x ↦ -x := by rfl
/-- Pointwise evaluation of `ex2Drift`. -/
@[simp, grind =] lemma ex2Drift_apply (x : ℝ) : ex2Drift x = -x := by rfl
/-- Non-degenerate multiplicative volatility $\sigma(x) = \sqrt{1 + x^2}$ of Example 2. -/
noncomputable def ex2Vol (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
/-- Function-level expansion of `ex2Vol`. -/
lemma ex2Vol_def : ex2Vol = fun x ↦ Real.sqrt (1 + x ^ 2) := by rfl
/-- Pointwise evaluation of `ex2Vol`. -/
@[simp, grind =] lemma ex2Vol_apply (x : ℝ) : ex2Vol x = Real.sqrt (1 + x ^ 2) := by rfl
/-- Backward Kolmogorov / Feynman–Kac PDE operator (`L1072`) for Example 2. -/
noncomputable def ex2PDEResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t - x * deriv (u t) x + ((1 + x ^ 2) / 2) * deriv (deriv (u t)) x
/-- Function-level expansion of `ex2PDEResidual`. -/
lemma ex2PDEResidual_def (u : ℝ → ℝ → ℝ) : ex2PDEResidual u = fun t x ↦
    deriv (fun s ↦ u s x) t - x * deriv (u t) x + ((1 + x ^ 2) / 2) * deriv (deriv (u t)) x := by
  rfl
/-- Pointwise evaluation of `ex2PDEResidual`. -/
@[simp, grind =] lemma ex2PDEResidual_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    ex2PDEResidual u t x =
      deriv (fun s ↦ u s x) t - x * deriv (u t) x + ((1 + x ^ 2) / 2) * deriv (deriv (u t)) x := by
  rfl
/-- Exact bridge identifying `ex2PDEResidual` with `ProbabilityTheory.spaceTimeItoGenerator`. -/
theorem ex2PDEResidual_eq_spaceTimeItoGenerator (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    ex2PDEResidual u t x =
      spaceTimeItoGenerator (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) u t x := by
  rw [ex2PDEResidual_apply, spaceTimeItoGenerator_apply, itoGenerator_apply, ex2Drift_apply,
    ex2Vol_apply, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]; ring
/-- Feynman–Kac conditional expectation representation (`L1075`):
$\mathbb{E}[X_1 \mid \mathcal{F}_t] = u(t, X_t)$ $P$-a.s. for all $t \le 1$. -/
theorem ex2_feynmanKac_condExp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℝ≥0 → Ω → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalBSDESolution (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) 0 id 1 u)
    (hX : SolvesSpaceTimeDynkinOn (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) ℱ P 1 X u)
    {t : ℝ≥0} (ht : t ≤ 1) : P[X 1 | ℱ t] =ᵐ[P] fun ω ↦ u (t : ℝ) (X t ω) := by
  have hu' : IsClassicalBSDESolution (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) 0 id
      ((1 : ℝ≥0) : ℝ) u := by simpa only [NNReal.coe_one] using hu
  have hcond := hX.condExp_bsde_ae_eq_of_isClassicalBSDESolution hu' ht
  simpa only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero, id_eq] using hcond.symm
/-- Deterministic initial-state Feynman–Kac expectation formula $\mathbb{E}[X_1] = u(0, x_0)$
(`L1076`) when $X_0 \equiv x_0$. -/
theorem ex2_feynmanKac_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {u : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hu : IsClassicalBSDESolution (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) 0 id 1 u)
    (hX : SolvesSpaceTimeDynkinOn (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) ℱ P 1 X u)
    (hX0 : X 0 = fun _ ↦ x₀) : ∫ ω, X 1 ω ∂P = u 0 x₀ := by
  have hdyn := hX.integral_eval_sub_eq (le_rfl : (1 : ℝ≥0) ≤ 1)
  have hterm : (fun ω ↦ u ((1 : ℝ≥0) : ℝ) (X 1 ω)) = X 1 := by
    ext ω; simpa using hu.terminal_eq (X 1 ω)
  have hinit : ∫ ω, u 0 (X 0 ω) ∂P = u 0 x₀ := by rw [hX0]; simp
  have hae_ioo : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with _ hs hm
      using hs.mpr hm
  have hgen0 : ∀ ω, (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      spaceTimeItoGenerator (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) u s
        (X (Real.toNNReal s) ω)) = 0 := fun ω ↦ by
    rw [NNReal.coe_one]
    refine (intervalIntegral.integral_congr_ae_restrict (hae_ioo.mono fun s hs ↦ ?_)).trans
      intervalIntegral.integral_zero
    have hr := hu.residual_eq_zero hs (X (Real.toNNReal s) ω)
    rw [bsdeSemilinearResidual_eq_spaceTimeItoGenerator_add] at hr; simpa using hr
  simp only [hterm, hinit, hgen0, integral_zero] at hdyn; linarith
/-- Explicit classical solution $u(t, x) = e^{t - 1} x$ of the Example 2 terminal-value PDE. -/
noncomputable def ex2ExplicitPDE (t x : ℝ) : ℝ := Real.exp (t - 1) * x
/-- Function-level expansion of `ex2ExplicitPDE`. -/
lemma ex2ExplicitPDE_def : ex2ExplicitPDE = fun t x ↦ Real.exp (t - 1) * x := by rfl
/-- Pointwise evaluation of `ex2ExplicitPDE`. -/
@[simp, grind =] lemma ex2ExplicitPDE_apply (t x : ℝ) :
    ex2ExplicitPDE t x = Real.exp (t - 1) * x := by rfl
/-- Terminal trace `ex2ExplicitPDE 1 x = x`. -/
theorem ex2ExplicitPDE_one (x : ℝ) : ex2ExplicitPDE 1 x = x := by
  simp [ex2ExplicitPDE_apply]
/-- Initial-time value `ex2ExplicitPDE 0 x₀ = e^{-1} x₀`. -/
theorem ex2ExplicitPDE_zero (x₀ : ℝ) : ex2ExplicitPDE 0 x₀ = Real.exp (-1) * x₀ := by
  simp [ex2ExplicitPDE_apply]
/-- Pointwise PDE satisfaction `ex2PDEResidual ex2ExplicitPDE t x = 0`. -/
theorem ex2PDEResidual_ex2ExplicitPDE (t x : ℝ) : ex2PDEResidual ex2ExplicitPDE t x = 0 := by
  have hdt : deriv (fun s : ℝ ↦ Real.exp (s - 1) * x) t = Real.exp (t - 1) * x := by
    have hd := (((hasDerivAt_id' t).sub_const 1).exp).mul_const x
    exact hd.deriv.trans (by ring)
  have hdx1 : deriv (ex2ExplicitPDE t) = fun _ ↦ Real.exp (t - 1) := by
    ext y; rw [ex2ExplicitPDE_def, ((hasDerivAt_id' y).const_mul (Real.exp (t - 1))).deriv, mul_one]
  rw [ex2PDEResidual_apply, ex2ExplicitPDE_def, hdt,
    show deriv (fun y ↦ Real.exp (t - 1) * y) = fun _ ↦ Real.exp (t - 1) from hdx1,
    deriv_const]; ring
/-- `ex2ExplicitPDE` is a classical Feynman–Kac PDE solution on $[0, 1] \times \mathbb{R}$. -/
theorem isClassicalBSDESolution_ex2ExplicitPDE :
    IsClassicalBSDESolution (fun _ ↦ ex2Drift) (fun _ ↦ ex2Vol) 0 id 1 ex2ExplicitPDE := by
  refine ⟨one_pos, ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_, ex2ExplicitPDE_one⟩
  · rw [ex2ExplicitPDE_def]
    exact ((Real.continuous_exp.comp (continuous_fst.sub continuous_const)).mul
      continuous_snd).continuousOn
  · rw [ex2ExplicitPDE_def]; exact (contDiff_const.mul contDiff_id).contDiffAt
  · rw [ex2ExplicitPDE_def]
    exact ((((hasDerivAt_id' t).sub_const 1).exp).mul_const x).differentiableAt
  · rw [bsdeSemilinearResidual_eq_spaceTimeItoGenerator_add,
      ← ex2PDEResidual_eq_spaceTimeItoGenerator, ex2PDEResidual_ex2ExplicitPDE]; simp

end Example2FeynmanKac

section DoubleWellAndFig3

/-- Asymmetric double-well potential $U(x) = \frac{1}{4} x^4 - \frac{1}{3} x^3 - x^2$ (`L1177`). -/
noncomputable def doubleWellPotential (x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 3 / 3 - x ^ 2
/-- Function-level expansion of `doubleWellPotential`. -/
lemma doubleWellPotential_def :
    doubleWellPotential = fun x ↦ x ^ 4 / 4 - x ^ 3 / 3 - x ^ 2 := by rfl
/-- Pointwise evaluation of `doubleWellPotential`. -/
@[simp, grind =] lemma doubleWellPotential_apply (x : ℝ) :
    doubleWellPotential x = x ^ 4 / 4 - x ^ 3 / 3 - x ^ 2 := by rfl
/-- Derivative $U'(x) = x(x + 1)(x - 2)$ of the double-well potential (`L1177`). -/
def doubleWellDeriv (x : ℝ) : ℝ := x * (x + 1) * (x - 2)
/-- Function-level expansion of `doubleWellDeriv`. -/
lemma doubleWellDeriv_def : doubleWellDeriv = fun x ↦ x * (x + 1) * (x - 2) := by rfl
/-- Pointwise evaluation of `doubleWellDeriv`. -/
@[simp, grind =] lemma doubleWellDeriv_apply (x : ℝ) :
    doubleWellDeriv x = x * (x + 1) * (x - 2) := by rfl
/-- Double-well SDE drift $b(x) = -U'(x) = -x(x + 1)(x - 2)$ (`eq:sde3`, `L1179`). -/
def doubleWellDrift (x : ℝ) : ℝ := -doubleWellDeriv x
/-- Function-level expansion of `doubleWellDrift`. -/
lemma doubleWellDrift_def : doubleWellDrift = fun x ↦ -doubleWellDeriv x := by rfl
/-- Pointwise evaluation of `doubleWellDrift`. -/
@[simp, grind =] lemma doubleWellDrift_apply (x : ℝ) :
    doubleWellDrift x = -(x * (x + 1) * (x - 2)) := by rfl

/-- Exact differentiation law $U'(x) = x(x + 1)(x - 2)$ for `doubleWellPotential`. -/
theorem hasDerivAt_doubleWellPotential (x : ℝ) :
    HasDerivAt doubleWellPotential (doubleWellDeriv x) x := by
  rw [doubleWellPotential_def, doubleWellDeriv_apply]
  exact ((((hasDerivAt_pow 4 x).div_const 4).sub
    ((hasDerivAt_pow 3 x).div_const 3)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
/-- Curvature values $U''(-1) = 3$, $U''(0) = -2$, $U''(2) = 6$ at the equilibria. -/
theorem deriv_doubleWellDeriv_at_equilibria :
    deriv doubleWellDeriv (-1) = 3 ∧ deriv doubleWellDeriv 0 = -2 ∧
      deriv doubleWellDeriv 2 = 6 := by
  have hd : ∀ x : ℝ, HasDerivAt doubleWellDeriv (3 * x ^ 2 - 2 * x - 2) x := fun x ↦ by
    rw [show doubleWellDeriv = fun y : ℝ ↦ y ^ 3 - y ^ 2 - 2 * y by
      ext y; rw [doubleWellDeriv_apply]; ring]
    exact (((hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)).sub
      ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
  rw [(hd (-1)).deriv, (hd 0).deriv, (hd 2).deriv]; norm_num
/-- Equilibrium set $\{x \in \mathbb{R} \mid b(x) = 0\} = \{-1, 0, 2\}$ of `doubleWellDrift`. -/
theorem setOf_doubleWellDrift_eq_zero : {x : ℝ | doubleWellDrift x = 0} = {-1, 0, 2} := by
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, doubleWellDrift_apply,
    neg_eq_zero, mul_eq_zero]
  refine ⟨?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
  rintro ((rfl | hx1) | hx2)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (by linarith))

/-- Strict local minimum of `doubleWellPotential` at the left well $x = -1$. -/
theorem isLocalMin_doubleWellPotential_neg_one :
    IsLocalMin doubleWellPotential (-1) ∧
      ∀ x ∈ Metric.ball (-1 : ℝ) 1, x ≠ -1 →
        doubleWellPotential (-1) < doubleWellPotential x := by
  have hstrict : ∀ x ∈ Metric.ball (-1 : ℝ) 1, x ≠ -1 →
      doubleWellPotential (-1) < doubleWellPotential x := fun x hx hne ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hlt := abs_lt.mp hx
    have hp1 : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hne (by linarith))
    have hp2 : 0 < (x + 1) ^ 2 / 4 - 4 / 3 * (x + 1) + 3 / 2 := by nlinarith [sq_nonneg (x + 1)]
    have hid : doubleWellPotential x - doubleWellPotential (-1) =
        (x + 1) ^ 2 * ((x + 1) ^ 2 / 4 - 4 / 3 * (x + 1) + 3 / 2) := by
      simp only [doubleWellPotential_apply]; ring
    linarith [mul_pos hp1 hp2]
  refine ⟨?_, hstrict⟩
  filter_upwards [Metric.ball_mem_nhds (-1 : ℝ) zero_lt_one] with x hx
  exact (eq_or_ne x (-1)).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict x hx h).le)
/-- Strict global (and hence local) minimum of `doubleWellPotential` at the right well $x = 2$. -/
theorem isLocalMin_doubleWellPotential_two :
    IsLocalMin doubleWellPotential 2 ∧
      ∀ x : ℝ, x ≠ 2 → doubleWellPotential 2 < doubleWellPotential x := by
  have hstrict : ∀ x : ℝ, x ≠ 2 → doubleWellPotential 2 < doubleWellPotential x := fun x hne ↦ by
    have hp1 : 0 < (x - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hp2 : 0 < ((x - 2) / 2 + 5 / 3) ^ 2 + 2 / 9 := by positivity
    have hid : doubleWellPotential x - doubleWellPotential 2 =
        (x - 2) ^ 2 * (((x - 2) / 2 + 5 / 3) ^ 2 + 2 / 9) := by
      simp only [doubleWellPotential_apply]; ring
    linarith [mul_pos hp1 hp2]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, hstrict⟩
  exact (eq_or_ne x 2).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict x h).le)
/-- Strict local maximum of `doubleWellPotential` at the saddle barrier $x = 0$. -/
theorem isLocalMax_doubleWellPotential_zero :
    IsLocalMax doubleWellPotential 0 ∧
      ∀ x ∈ Metric.ball (0 : ℝ) 1, x ≠ 0 →
        doubleWellPotential x < doubleWellPotential 0 := by
  have hstrict : ∀ x ∈ Metric.ball (0 : ℝ) 1, x ≠ 0 →
      doubleWellPotential x < doubleWellPotential 0 := fun x hx hne ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hlt := abs_lt.mp hx
    have hp1 : 0 < x ^ 2 := sq_pos_of_ne_zero hne
    have hn2 : x ^ 2 / 4 - x / 3 - 1 < 0 := by nlinarith
    have hid : doubleWellPotential x - doubleWellPotential 0 = x ^ 2 * (x ^ 2 / 4 - x / 3 - 1) := by
      simp only [doubleWellPotential_apply]; ring
    linarith [mul_neg_of_pos_of_neg hp1 hn2]
  refine ⟨?_, hstrict⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  exact (eq_or_ne x 0).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict x hx h).le)

/-- Six exponent pairs $(x, y)$ from Figure 3 (`fig:RKBROWNIANPARTICLE3`, `L1235`). -/
noncomputable def fig3Config : Fin 6 → ℝ × ℝ
  | 0 => (1 / 13, 2 / 13)
  | 1 => (1 / 13, 3 / 13)
  | 2 => (1 / 13, 4 / 13)
  | 3 => (2 / 13, 3 / 13)
  | 4 => (2 / 13, 4 / 13)
  | 5 => (3 / 13, 4 / 13)
/-- Optimal configuration S2 $(1/13, 3/13)$ of Figure 3. -/
@[simp, grind =] lemma fig3Config_one : fig3Config 1 = (1 / 13, 3 / 13) := by rfl
/-- Configuration S2 (`idx = 1`) matches `(cvOptH 2 1 C, cvOptHp 2 1 C, cvOptM 2 1 C,
cvOptMp 2 1 C)`. -/
theorem fig3Config_one_eq_cvOpt (C : ℝ) :
    C ^ (-(fig3Config 1).1) = cvOptH 2 1 C ∧ C ^ (-(fig3Config 1).2) = cvOptHp 2 1 C ∧
      C ^ (1 - (fig3Config 1).1) = cvOptM 2 1 C ∧ C ^ (1 - (fig3Config 1).2) = cvOptMp 2 1 C := by
  simp only [fig3Config_one, cvOptH_apply, cvOptHp_apply, cvOptM_apply, cvOptMp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (congr 1; norm_num)

/-- Two-sided $\Theta(\mathcal{C}^{-12/13})$ error bound for configuration S2 (`idx = 1`) at
SRA1 + parabola orders ($\alpha = 2, \beta = 3/2, \gamma = 1$) for $\mathcal{C} \ge 1$. -/
theorem fig3_s2_cvErrorBound_bounds {C : ℝ} (hC : 1 ≤ C) :
    3 * C ^ (-(12 / 13 : ℝ)) ≤
        cvErrorBound 2 (3 / 2) 1 (C ^ (-(fig3Config 1).1)) (C ^ (-(fig3Config 1).2))
          (C ^ (1 - (fig3Config 1).1)) (C ^ (1 - (fig3Config 1).2)) ∧
      cvErrorBound 2 (3 / 2) 1 (C ^ (-(fig3Config 1).1)) (C ^ (-(fig3Config 1).2))
          (C ^ (1 - (fig3Config 1).1)) (C ^ (1 - (fig3Config 1).2)) ≤
        4 * C ^ (-(12 / 13 : ℝ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [fig3Config_one, cvErrorBound_powerLaw_eq 2 (3 / 2) 1 (1 / 13) (3 / 13) hC0,
    show (-2 : ℝ) * 2 * (3 / 13) = -(12 / 13 : ℝ) by norm_num,
    show (1 / 13 : ℝ) - 1 = -(12 / 13 : ℝ) by norm_num,
    show (-2 : ℝ) * 1 * (1 / 13) + 3 / 13 - 1 = -(12 / 13 : ℝ) by norm_num,
    show (1 - 2 * (3 / 2 : ℝ)) * (3 / 13) - 1 = -(19 / 13 : ℝ) by norm_num]
  have hnn : 0 ≤ C ^ (-(19 / 13 : ℝ)) := Real.rpow_nonneg hC0.le _
  have hle := Real.rpow_le_rpow_of_exponent_le hC (by norm_num : -(19 / 13 : ℝ) ≤ -(12 / 13 : ℝ))
  constructor <;> linarith

/-- Suboptimality lower bound for Figure 3: every configuration `idx ≠ 1` incurs error at least
$\mathcal{C}^{-11/13}$ for all $\mathcal{C} \ge 1$. -/
theorem fig3_suboptimal_cvErrorBound_ge {idx : Fin 6} (hidx : idx ≠ 1) {C : ℝ} (hC : 1 ≤ C) :
    C ^ (-(11 / 13 : ℝ)) ≤
      cvErrorBound 2 (3 / 2) 1 (C ^ (-(fig3Config idx).1)) (C ^ (-(fig3Config idx).2))
        (C ^ (1 - (fig3Config idx).1)) (C ^ (1 - (fig3Config idx).2)) := by
  rw [cvErrorBound_powerLaw_eq 2 (3 / 2) 1 _ _ (lt_of_lt_of_le zero_lt_one hC)]
  fin_cases idx <;> first | exact absurd rfl hidx |
    (dsimp only [fig3Config]; exact rpow_le_four_sum hC (by norm_num))
/-- Strict theoretical slope hierarchy in Figure 3 (`-12/13 < -11/13 < -4/5`). -/
theorem fig3_slope_ordering :
    -(12 / 13 : ℝ) < -(11 / 13 : ℝ) ∧ -(11 / 13 : ℝ) < -(4 / 5 : ℝ) := by norm_num

end DoubleWellAndFig3

end Papers.arxiv_2511_08021
