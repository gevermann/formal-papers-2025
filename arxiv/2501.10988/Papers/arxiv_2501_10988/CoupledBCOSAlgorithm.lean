module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balint Negyesi, Cornelis W. Oosterlee, "A
   numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled
   FBSDEs", arXiv:2501.10988, https://arxiv.org/abs/2501.10988. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10988.CharacteristicMoments
public import Papers.arxiv_2501_10988.CosineTransform
public import Papers.arxiv_2501_10988.Discretization

/-!
# Coupled BCOS Algorithm with Higher-Order Itô–Taylor Schemes and Picard Convergence

Formalizes Sections 3.2 and 3.3 of Balint Negyesi and Cornelis W. Oosterlee, *"A numerical Fourier
cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs"*
(`arXiv:2501.10988v1`):

1. **COS-approximated backward $\theta$-scheme updates**: `bcosZStep`, `bcosYExplicitPart`, and
   `bcosYRhs`, together with exact bridges (`bcosZStep_eq_zhaoThetaZStep`,
   `bcosYRhs_eq_zhaoThetaYRhs`, `bcosZStep_gaussianReal_bridge`, `bcosYRhs_gaussianReal_bridge`)
   identifying them as the $K$-term Fourier cosine quadrature instantiations of `zhaoThetaZStep`
   and `zhaoThetaYRhs`.
2. **Explicit COS decoupling and exact analytical derivative substitution**:
   `milsteinDecoupledQuad_cosExpansion`, `weakTaylorOrderTwoDrift_cosExpansion`, and
   `weakTaylorOrderTwoDiff_cosExpansion`, proving that substituting the explicit finite cosine
   decoupling fields $\varphi = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Y}$ and
   $\zeta = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Z}$ into the Milstein and simplified order
   2.0 weak Taylor coefficients evaluates all first and second spatial derivatives analytically
   via `cosExpansionDeriv1` and `cosExpansionDeriv2` with zero spatial differentiation error.
3. **Spatial-grid Picard fixed-point iteration and exponential convergence**: `bcosPicardGridStep`
   on the sup-norm grid space `Fin K → ℝ`, proving strict contraction
   (`contractingWith_bcosPicardGridStep`) when $\theta_1 \Delta t L < 1$, geometric error decay
   (`dist_bcosPicardGridStep_iterate_le`), and explicit tolerance attainment
   (`bcosPicardGridStep_tolerance_reached`).
4. **Complete Coupled BCOS Algorithm and operation counts**: `ForwardTaylorScheme`,
   `bcosTransitionCoeffs`, `bcosSingleTimeStep`, `bcosBackwardSweep`, explicit-case exactness
   (`bcosSingleTimeStep_thetaOne_zero`), and per-step / total operation counts (`bcosPerStepOps`,
   `bcosTotalOps`).

## Main declarations

* `Papers.arxiv_2501_10988.bcosZStep`, `Papers.arxiv_2501_10988.bcosYExplicitPart`,
  `Papers.arxiv_2501_10988.bcosYRhs`,
  `Papers.arxiv_2501_10988.bcosZStep_eq_zhaoThetaZStep`,
  `Papers.arxiv_2501_10988.bcosYRhs_eq_zhaoThetaYRhs`,
  `Papers.arxiv_2501_10988.bcosZStep_gaussianReal_bridge`,
  `Papers.arxiv_2501_10988.bcosYRhs_gaussianReal_bridge`.
* `Papers.arxiv_2501_10988.milsteinDecoupledQuad_cosExpansion`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoDrift_cosExpansion`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoDiff_cosExpansion`.
* `Papers.arxiv_2501_10988.bcosPicardGridStep`,
  `Papers.arxiv_2501_10988.contractingWith_bcosPicardGridStep`,
  `Papers.arxiv_2501_10988.dist_bcosPicardGridStep_iterate_le`,
  `Papers.arxiv_2501_10988.bcosPicardGridStep_tolerance_reached`.
* `Papers.arxiv_2501_10988.ForwardTaylorScheme`,
  `Papers.arxiv_2501_10988.bcosTransitionCoeffs`,
  `Papers.arxiv_2501_10988.bcosSingleTimeStep`,
  `Papers.arxiv_2501_10988.bcosSingleTimeStep_thetaOne_zero`,
  `Papers.arxiv_2501_10988.bcosBackwardSweep`,
  `Papers.arxiv_2501_10988.bcosBackwardSweep_last`,
  `Papers.arxiv_2501_10988.bcosBackwardSweep_castSucc`,
  `Papers.arxiv_2501_10988.bcosPerStepOps`,
  `Papers.arxiv_2501_10988.bcosTotalOps`.

## Source correspondence

Corresponds to Sections 3.2 and 3.3 of `main.tex`
(`arXiv:2501.10988v1`):
* `\label{eq:abstract_bcos:z}` and `\label{eq:abstract_bcos:y}` (lines 412–423):
  `bcosZStep`, `bcosYExplicitPart`, `bcosYRhs`, `bcosZStep_eq_zhaoThetaZStep`,
  `bcosYRhs_eq_zhaoThetaYRhs`, `bcosZStep_gaussianReal_bridge`, `bcosYRhs_gaussianReal_bridge`.
* `\label{eq:derivative_approximations:0}`–`\eqref{eq:derivative_approximations:2}` and line 522
  (lines 430–453, 522): `milsteinDecoupledQuad_cosExpansion`,
  `weakTaylorOrderTwoDrift_cosExpansion`, `weakTaylorOrderTwoDiff_cosExpansion`.
* `\label{eq:abstract_bcos:explicit}`, and
  `\label{eq:abstract_bcos:tolerance_level}` (lines 465–476, 519): `bcosPicardGridStep`,
  `contractingWith_bcosPicardGridStep`, `dist_bcosPicardGridStep_iterate_le`,
  `bcosPicardGridStep_tolerance_reached`.
* `\label{algorithm}` (Algorithm 1, lines 482–507) and Section 3.3 (lines 524–538):
  `ForwardTaylorScheme`, `bcosTransitionCoeffs`, `bcosSingleTimeStep`,
  `bcosSingleTimeStep_thetaOne_zero`, `bcosBackwardSweep`, `bcosPerStepOps`, `bcosTotalOps`.

## Formalization Notes

Minor typographical notes in Sections 3.2 and 3.3 of `arXiv:2501.10988v1`:
* In `\label{eq:abstract_bcos:z}`, and
  `\label{eq:abstract_bcos:explicit}` (`main.tex`, lines 414, 421, 467), $\Phi_n^{\pi, \varphi,
  \zeta}(k / (b - a) \mid x)$ omits the factor $\pi$ in the Fourier frequency $k\pi / (b - a)$.
* In `\label{eq:abstract_bcos:picard_update}` (`main.tex`, line 471), the Picard update prints
  $y^{(p+1)}(t_n, x) = y^{(p)}(t_n, x) + h(t_n, x)$ omitting the implicit driver term
  $\theta_1 \Delta t_n f(t_n, x, y^{(p)}(t_n, x), z(t_n, x))$, and line 469 writes
  $y^{(0)}(t_{n+1}, x)$ for $y^{(0)}(t_n, x)$.
* In Algorithm 1 (`\label{algorithm}`, `main.tex`, line 489), the terminal $Z$-equation omits
  $\partial_x g(x_i)$ and writes $N - 1$ for $K - 1$.
* In Section 3.3 (`main.tex`, line 537), the total complexity is printed as
  $\mathcal{O}(N(N + N^2 + PN + N\log(N)))$ with $N$ in place of $K$ inside the parentheses.
-/

@[expose] public section

namespace Papers.arxiv_2501_10988

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

/-! ### 1. Coupled BCOS Backward Updates and Quadrature Bridges -/

section BCOSUpdates

/-- Coupled BCOS control update $z(t_n, x)$ (`\eqref{eq:abstract_bcos:z}`) approximating the
generalized $\theta$-scheme $Z$-step from $K$-term Fourier cosine coefficients
$(\mathcal{Y}, \mathcal{Z}, \bar{\mathcal{F}})$ at $t_{n+1}$ and transition coefficients
$(m, s, \kappa)$ at $(t_n, x)$. -/
noncomputable def bcosZStep (a b : ℝ) (K : ℕ) (θ₂ θ₃ θ₄ dt m s κ : ℝ)
    (yCoeff zCoeff fCoeff : ℕ → ℝ) (x : ℝ) : ℝ :=
  let D := secondOrderTransitionDenom κ dt
  let Φ := bcosShiftedCharFun a x m s κ dt
  (1 / (θ₃ * dt)) *
    (θ₄ * dt * halvedZeroSum K (fun k ↦
        zCoeff k * (Φ ((k : ℝ) * Real.pi / (b - a))).re) +
      halvedZeroSum K fun k ↦
        ((θ₃ - θ₄) * yCoeff k + (1 - θ₂) * dt * fCoeff k) *
          (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * dt) /
              D ((k : ℝ) * Real.pi / (b - a))) *
            Φ ((k : ℝ) * Real.pi / (b - a))).re)

lemma bcosZStep_def (a b : ℝ) (K : ℕ) (θ₂ θ₃ θ₄ dt m s κ : ℝ)
    (yCoeff zCoeff fCoeff : ℕ → ℝ) :
    bcosZStep a b K θ₂ θ₃ θ₄ dt m s κ yCoeff zCoeff fCoeff = fun x ↦
      let D := secondOrderTransitionDenom κ dt
      let Φ := bcosShiftedCharFun a x m s κ dt
      (1 / (θ₃ * dt)) *
        (θ₄ * dt * halvedZeroSum K (fun k ↦
            zCoeff k * (Φ ((k : ℝ) * Real.pi / (b - a))).re) +
          halvedZeroSum K fun k ↦
            ((θ₃ - θ₄) * yCoeff k + (1 - θ₂) * dt * fCoeff k) *
              (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * dt) /
                  D ((k : ℝ) * Real.pi / (b - a))) *
                Φ ((k : ℝ) * Real.pi / (b - a))).re) := rfl

@[simp, grind =]
theorem bcosZStep_apply (a b : ℝ) (K : ℕ) (θ₂ θ₃ θ₄ dt m s κ : ℝ)
    (yCoeff zCoeff fCoeff : ℕ → ℝ) (x : ℝ) :
    bcosZStep a b K θ₂ θ₃ θ₄ dt m s κ yCoeff zCoeff fCoeff x =
      (1 / (θ₃ * dt)) *
        (θ₄ * dt * halvedZeroSum K (fun k ↦
            zCoeff k *
              (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re) +
          halvedZeroSum K fun k ↦
            ((θ₃ - θ₄) * yCoeff k + (1 - θ₂) * dt * fCoeff k) *
              (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * dt) /
                  secondOrderTransitionDenom κ dt ((k : ℝ) * Real.pi / (b - a))) *
                bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re) := rfl

/-- Explicit COS expectation part
$\sideset{}{'}\sum_{k=0}^{K-1}(\mathcal{Y}_k + (1 - \theta_1)\Delta t\,\bar{\mathcal{F}}_k)\,
\Re\{\Phi_n(k\pi/(b-a) \mid x)\}$ of the BCOS $Y$-update (`\eqref{eq:abstract_bcos:y}`,
`\eqref{eq:abstract_bcos:explicit}`). -/
noncomputable def bcosYExplicitPart (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) (x : ℝ) : ℝ :=
  halvedZeroSum K fun k ↦
    (yCoeff k + (1 - θ₁) * dt * fCoeff k) *
      (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re

lemma bcosYExplicitPart_def (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) :
    bcosYExplicitPart a b K θ₁ dt m s κ yCoeff fCoeff = fun x ↦
      halvedZeroSum K fun k ↦
        (yCoeff k + (1 - θ₁) * dt * fCoeff k) *
          (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re := rfl

@[simp, grind =]
theorem bcosYExplicitPart_apply (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) (x : ℝ) :
    bcosYExplicitPart a b K θ₁ dt m s κ yCoeff fCoeff x =
      halvedZeroSum K fun k ↦
        (yCoeff k + (1 - θ₁) * dt * fCoeff k) *
          (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re := rfl

/-- Full coupled BCOS right-hand side for $y(t_n, x)$ (`\eqref{eq:abstract_bcos:y}`):
`bcosYExplicitPart + θ₁ * dt * fCurr`. -/
noncomputable def bcosYRhs (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) (fCurr x : ℝ) : ℝ :=
  bcosYExplicitPart a b K θ₁ dt m s κ yCoeff fCoeff x + θ₁ * dt * fCurr

lemma bcosYRhs_def (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ) (yCoeff fCoeff : ℕ → ℝ) :
    bcosYRhs a b K θ₁ dt m s κ yCoeff fCoeff = fun fCurr x ↦
      bcosYExplicitPart a b K θ₁ dt m s κ yCoeff fCoeff x + θ₁ * dt * fCurr := rfl

@[simp, grind =]
theorem bcosYRhs_apply (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) (fCurr x : ℝ) :
    bcosYRhs a b K θ₁ dt m s κ yCoeff fCoeff fCurr x =
      bcosYExplicitPart a b K θ₁ dt m s κ yCoeff fCoeff x + θ₁ * dt * fCurr := rfl

/-- Exact algebraic reduction of `bcosZStep` to `zhaoThetaZStep` applied to the three $K$-term COS
conditional expectation approximations. -/
theorem bcosZStep_eq_zhaoThetaZStep (a b : ℝ) (K : ℕ) (θ₂ θ₃ θ₄ dt m s κ : ℝ)
    (yCoeff zCoeff fCoeff : ℕ → ℝ) (x : ℝ) :
    bcosZStep a b K θ₂ θ₃ θ₄ dt m s κ yCoeff zCoeff fCoeff x =
      zhaoThetaZStep θ₂ θ₃ θ₄ dt
        (halvedZeroSum K fun k ↦
          zCoeff k * (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re)
        (halvedZeroSum K fun k ↦
          yCoeff k *
            (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * dt) /
                secondOrderTransitionDenom κ dt ((k : ℝ) * Real.pi / (b - a))) *
              bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re)
        (halvedZeroSum K fun k ↦
          fCoeff k *
            (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * dt) /
                secondOrderTransitionDenom κ dt ((k : ℝ) * Real.pi / (b - a))) *
              bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re) := by
  induction K with
  | zero =>
      simp [bcosZStep_apply, zhaoThetaZStep_apply]
  | succ K ih =>
      simp only [bcosZStep_apply, zhaoThetaZStep_apply, halvedZeroSum_def,
        Finset.sum_range_succ] at ih ⊢
      linear_combination ih

/-- Exact algebraic reduction of `bcosYRhs` to `zhaoThetaYRhs` applied to the two $K$-term COS
conditional expectation approximations. -/
theorem bcosYRhs_eq_zhaoThetaYRhs (a b : ℝ) (K : ℕ) (θ₁ dt m s κ : ℝ)
    (yCoeff fCoeff : ℕ → ℝ) (fCurr x : ℝ) :
    bcosYRhs a b K θ₁ dt m s κ yCoeff fCoeff fCurr x =
      zhaoThetaYRhs θ₁ dt
        (halvedZeroSum K fun k ↦
          yCoeff k * (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re)
        (halvedZeroSum K fun k ↦
          fCoeff k * (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re)
        fCurr := by
  rw [bcosYRhs_apply, bcosYExplicitPart_apply, zhaoThetaYRhs_apply]
  have hsplit :
      (halvedZeroSum K fun k ↦
        (yCoeff k + (1 - θ₁) * dt * fCoeff k) *
          (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re) =
      (halvedZeroSum K fun k ↦
        yCoeff k * (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re) +
        (1 - θ₁) * dt *
          halvedZeroSum K fun k ↦
            fCoeff k * (bcosShiftedCharFun a x m s κ dt ((k : ℝ) * Real.pi / (b - a))).re := by
    rw [← halvedZeroSum_const_mul, ← halvedZeroSum_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit]

private lemma integrable_cos_secondOrderTaylor_gaussianReal
    (a b m s κ x : ℝ) (dt : ℝ≥0) (k : ℕ) :
    Integrable
      (fun ξ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi *
        (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a)))
      (gaussianReal 0 dt) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · simp_rw [secondOrderTaylorStep_apply]
    exact (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

private lemma integrable_cos_mul_secondOrderTaylor_gaussianReal
    (a b m s κ x : ℝ) (dt : ℝ≥0) (k : ℕ) :
    Integrable
      (fun ξ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi *
        (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a)) * ξ)
      (gaussianReal 0 dt) := by
  have hid : Integrable (fun ξ : ℝ ↦ |ξ|) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal' (μ := 0) (v := dt) 2 ENNReal.ofNat_ne_top).integrable one_le_two
      |>.norm
  refine hid.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · simp_rw [secondOrderTaylorStep_apply]
    exact ((Real.continuous_cos.comp (by fun_prop)).mul continuous_id).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma integral_cosExpansion_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (K : ℕ) (m s κ x : ℝ) (dt : ℝ≥0) (c : ℕ → ℝ) :
    (∫ ξ : ℝ, cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ)
      ∂gaussianReal 0 dt) =
    halvedZeroSum K fun k ↦
      c k * (bcosShiftedCharFun a x m s κ (dt : ℝ) ((k : ℝ) * Real.pi / (b - a))).re := by
  induction K with
  | zero =>
      simp [cosExpansion_apply]
  | succ K ih =>
      have hfun : (fun ξ : ℝ ↦ cosExpansion a b (K + 1) c
          (secondOrderTaylorStep m s κ x (dt : ℝ) ξ)) =
          (fun ξ : ℝ ↦ cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) +
            (halvedZeroWeight K * c K) *
              Real.cos ((K : ℝ) * Real.pi *
                (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a))) := by
        ext ξ
        rw [cosExpansion_apply, cosExpansion_apply, halvedZeroSum_def, halvedZeroSum_def,
          Finset.sum_range_succ]
        ring
      have hint_prev : Integrable
          (fun ξ : ℝ ↦ cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ))
          (gaussianReal 0 dt) := by
        clear ih hfun
        induction K with
        | zero =>
            simp [cosExpansion_apply]
        | succ n ih_int =>
            have hstep : (fun ξ : ℝ ↦ cosExpansion a b (n + 1) c
                (secondOrderTaylorStep m s κ x (dt : ℝ) ξ)) =
                (fun ξ : ℝ ↦ cosExpansion a b n c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) +
                  (halvedZeroWeight n * c n) *
                    Real.cos ((n : ℝ) * Real.pi *
                      (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a))) := by
              ext ξ
              rw [cosExpansion_apply, cosExpansion_apply, halvedZeroSum_def, halvedZeroSum_def,
                Finset.sum_range_succ]
              ring
            rw [hstep]
            exact ih_int.add
              ((integrable_cos_secondOrderTaylor_gaussianReal a b m s κ x dt n).const_mul _)
      rw [hfun, integral_add hint_prev
        ((integrable_cos_secondOrderTaylor_gaussianReal a b m s κ x dt K).const_mul _),
        ih, integral_const_mul]
      simp_rw [secondOrderTaylorStep_apply]
      rw [integral_cos_secondOrderTaylor_gaussianReal hab K x m s κ dt,
        halvedZeroSum_def, halvedZeroSum_def, Finset.sum_range_succ]
      ring

private lemma integral_cosExpansion_mul_secondOrderTaylor_gaussianReal
    {a b : ℝ} (hab : a < b) (K : ℕ) (m s κ x : ℝ) (dt : ℝ≥0) (c : ℕ → ℝ) :
    (∫ ξ : ℝ, cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ
      ∂gaussianReal 0 dt) =
    halvedZeroSum K fun k ↦
      c k *
        (((Complex.I * ((k : ℝ) * Real.pi / (b - a)) * s * (dt : ℝ)) /
            secondOrderTransitionDenom κ (dt : ℝ) ((k : ℝ) * Real.pi / (b - a))) *
          bcosShiftedCharFun a x m s κ (dt : ℝ) ((k : ℝ) * Real.pi / (b - a))).re := by
  induction K with
  | zero =>
      simp [cosExpansion_apply]
  | succ K ih =>
      have hfun : (fun ξ : ℝ ↦ cosExpansion a b (K + 1) c
          (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ) =
          (fun ξ : ℝ ↦ cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ +
            (halvedZeroWeight K * c K) *
              (Real.cos ((K : ℝ) * Real.pi *
                (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a)) * ξ)) := by
        ext ξ
        rw [cosExpansion_apply, cosExpansion_apply, halvedZeroSum_def, halvedZeroSum_def,
          Finset.sum_range_succ]
        ring
      have hint_prev : Integrable
          (fun ξ : ℝ ↦ cosExpansion a b K c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ)
          (gaussianReal 0 dt) := by
        clear ih hfun
        induction K with
        | zero =>
            simp [cosExpansion_apply]
        | succ n ih_int =>
            have hstep : (fun ξ : ℝ ↦ cosExpansion a b (n + 1) c
                (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ) =
                (fun ξ : ℝ ↦ cosExpansion a b n c (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ +
                  (halvedZeroWeight n * c n) *
                    (Real.cos ((n : ℝ) * Real.pi *
                      (secondOrderTaylorStep m s κ x (dt : ℝ) ξ - a) / (b - a)) * ξ)) := by
              ext ξ
              rw [cosExpansion_apply, cosExpansion_apply, halvedZeroSum_def, halvedZeroSum_def,
                Finset.sum_range_succ]
              ring
            rw [hstep]
            exact ih_int.add
              ((integrable_cos_mul_secondOrderTaylor_gaussianReal a b m s κ x dt n).const_mul _)
      rw [hfun, integral_add hint_prev
        ((integrable_cos_mul_secondOrderTaylor_gaussianReal a b m s κ x dt K).const_mul _),
        ih, integral_const_mul]
      simp_rw [secondOrderTaylorStep_apply]
      rw [integral_cos_mul_secondOrderTaylor_gaussianReal hab K x m s κ dt,
        halvedZeroSum_def, halvedZeroSum_def, Finset.sum_range_succ]
      ring

/-- **Gaussian-expectation exactness of `bcosZStep` on $K$-term cosine expansions**: when
$y_{n+1}, z_{n+1}, f_{n+1}$ are $K$-term cosine expansions with coefficients
$\mathcal{Y}, \mathcal{Z}, \bar{\mathcal{F}}$ on $[a, b]$ ($a < b$), `bcosZStep` equals the
exact `zhaoThetaZStep` conditional expectation under $\Delta W \sim \mathcal{N}(0, \Delta t)$. -/
theorem bcosZStep_gaussianReal_bridge {a b : ℝ} (hab : a < b) (K : ℕ)
    (θ₂ θ₃ θ₄ m s κ x : ℝ) (dt : ℝ≥0) (yCoeff zCoeff fCoeff : ℕ → ℝ) :
    bcosZStep a b K θ₂ θ₃ θ₄ (dt : ℝ) m s κ yCoeff zCoeff fCoeff x =
      zhaoThetaZStep θ₂ θ₃ θ₄ (dt : ℝ)
        (∫ ξ : ℝ, cosExpansion a b K zCoeff
            (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) ∂gaussianReal 0 dt)
        (∫ ξ : ℝ, cosExpansion a b K yCoeff
            (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ ∂gaussianReal 0 dt)
        (∫ ξ : ℝ, cosExpansion a b K fCoeff
            (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * ξ ∂gaussianReal 0 dt) := by
  rw [bcosZStep_eq_zhaoThetaZStep,
    integral_cosExpansion_secondOrderTaylor_gaussianReal hab K m s κ x dt zCoeff,
    integral_cosExpansion_mul_secondOrderTaylor_gaussianReal hab K m s κ x dt yCoeff,
    integral_cosExpansion_mul_secondOrderTaylor_gaussianReal hab K m s κ x dt fCoeff]

/-- **Gaussian-expectation exactness of `bcosYRhs` on $K$-term cosine expansions**: when
$y_{n+1}, f_{n+1}$ are $K$-term cosine expansions with coefficients $\mathcal{Y}, \bar{\mathcal{F}}$
on $[a, b]$ ($a < b$), `bcosYRhs` equals `zhaoThetaYRhs` applied to their exact conditional
expectations under $\Delta W \sim \mathcal{N}(0, \Delta t)$. -/
theorem bcosYRhs_gaussianReal_bridge {a b : ℝ} (hab : a < b) (K : ℕ)
    (θ₁ m s κ fCurr x : ℝ) (dt : ℝ≥0) (yCoeff fCoeff : ℕ → ℝ) :
    bcosYRhs a b K θ₁ (dt : ℝ) m s κ yCoeff fCoeff fCurr x =
      zhaoThetaYRhs θ₁ (dt : ℝ)
        (∫ ξ : ℝ, cosExpansion a b K yCoeff
            (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) ∂gaussianReal 0 dt)
        (∫ ξ : ℝ, cosExpansion a b K fCoeff
            (secondOrderTaylorStep m s κ x (dt : ℝ) ξ) * 1 ∂gaussianReal 0 dt)
        fCurr := by
  simp only [mul_one]
  rw [bcosYRhs_eq_zhaoThetaYRhs,
    integral_cosExpansion_secondOrderTaylor_gaussianReal hab K m s κ x dt yCoeff,
    integral_cosExpansion_secondOrderTaylor_gaussianReal hab K m s κ x dt fCoeff]

end BCOSUpdates

/-! ### 2. Explicit COS Decoupling and Analytical Derivative Substitution -/

section ExplicitCosDecoupling

/-- **Exact Milstein quadratic coefficient under explicit COS decoupling**
(`\eqref{eq:coefficients:milstein}` with $\varphi = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Y}$,
$\zeta = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Z}$): replaces $\partial_x \varphi(x)$ and
$\partial_x \zeta(x)$ by the exact analytical series `cosExpansionDeriv1` with zero spatial
differentiation error. -/
theorem milsteinDecoupledQuad_cosExpansion {σ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a b t x : ℝ} {K : ℕ} {yCoeff zCoeff : ℕ → ℝ}
    (hσ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ t p.1 p.2.1 p.2.2)
      (x, cosExpansion a b K yCoeff x, cosExpansion a b K zCoeff x)) :
    let φ := cosExpansion a b K yCoeff
    let ζ := cosExpansion a b K zCoeff
    milsteinDecoupledQuad σ φ ζ t x =
      σ t x (φ x) (ζ x) *
        (deriv (fun x' ↦ σ t x' (φ x) (ζ x)) x +
          deriv (fun y' ↦ σ t x y' (ζ x)) (φ x) * cosExpansionDeriv1 a b K yCoeff x +
          deriv (fun z' ↦ σ t x (φ x) z') (ζ x) * cosExpansionDeriv1 a b K zCoeff x) / 2 := by
  dsimp only
  rw [milsteinDecoupledQuad_apply, decoupledCoeff_apply,
    deriv_decoupledCoeff hσ
      ((contDiff_cosExpansion a b K yCoeff).differentiable (by simp) x)
      ((contDiff_cosExpansion a b K zCoeff).differentiable (by simp) x),
    deriv_cosExpansion, deriv_cosExpansion]

/-- **Exact order-2.0 weak Taylor drift coefficient under explicit COS decoupling**
(`\eqref{eq:coefficients:2.0-weak-taylor}`): replaces both first-order derivatives
$(\partial_x \varphi, \partial_x \zeta)$ and second-order derivatives
$(\partial_{xx}^2 \varphi, \partial_{xx}^2 \zeta)$ by `cosExpansionDeriv1` and
`cosExpansionDeriv2` with zero spatial differentiation error. -/
theorem weakTaylorOrderTwoDrift_cosExpansion {μ σ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a b t x dt : ℝ} {K : ℕ} {yCoeff zCoeff : ℕ → ℝ}
    (hμ : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ μ t p.1 p.2.1 p.2.2))
    (hσ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ t p.1 p.2.1 p.2.2)
      (x, cosExpansion a b K yCoeff x, cosExpansion a b K zCoeff x)) :
    let φ := cosExpansion a b K yCoeff
    let ζ := cosExpansion a b K zCoeff
    let d1μ := deriv (fun x' ↦ μ t x' (φ x) (ζ x)) x +
      deriv (fun y' ↦ μ t x y' (ζ x)) (φ x) * cosExpansionDeriv1 a b K yCoeff x +
      deriv (fun z' ↦ μ t x (φ x) z') (ζ x) * cosExpansionDeriv1 a b K zCoeff x
    let d1σ := deriv (fun x' ↦ σ t x' (φ x) (ζ x)) x +
      deriv (fun y' ↦ σ t x y' (ζ x)) (φ x) * cosExpansionDeriv1 a b K yCoeff x +
      deriv (fun z' ↦ σ t x (φ x) z') (ζ x) * cosExpansionDeriv1 a b K zCoeff x
    let d2μ := deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun u ↦ μ s u y' z') x') φ ζ t) x +
      deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun v ↦ μ s x' v z') y') φ ζ t) x *
        cosExpansionDeriv1 a b K yCoeff x +
      deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun w ↦ μ s x' y' w) z') φ ζ t) x *
        cosExpansionDeriv1 a b K zCoeff x +
      deriv (fun y' ↦ μ t x y' (ζ x)) (φ x) * cosExpansionDeriv2 a b K yCoeff x +
      deriv (fun z' ↦ μ t x (φ x) z') (ζ x) * cosExpansionDeriv2 a b K zCoeff x
    weakTaylorOrderTwoDrift μ σ φ ζ t x dt =
      μ t x (φ x) (ζ x) - σ t x (φ x) (ζ x) * d1σ / 2 +
        (deriv (fun s ↦ μ s x (φ x) (ζ x)) t +
          μ t x (φ x) (ζ x) * d1μ +
          d2μ * (σ t x (φ x) (ζ x)) ^ 2 / 2) * dt / 2 := by
  dsimp only
  have hφ2 : ContDiff ℝ 2 (cosExpansion a b K yCoeff) :=
    (contDiff_cosExpansion a b K yCoeff).of_le (by norm_num)
  have hζ2 : ContDiff ℝ 2 (cosExpansion a b K zCoeff) :=
    (contDiff_cosExpansion a b K zCoeff).of_le (by norm_num)
  have hφ1 := hφ2.differentiable two_ne_zero x
  have hζ1 := hζ2.differentiable two_ne_zero x
  have hμ1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ μ t p.1 p.2.1 p.2.2)
      (x, cosExpansion a b K yCoeff x, cosExpansion a b K zCoeff x) :=
    (hμ.of_le one_le_two).contDiffAt
  rw [weakTaylorOrderTwoDrift_apply, deriv_time_decoupledCoeff,
    deriv_decoupledCoeff hμ1 hφ1 hζ1, deriv_decoupledCoeff hσ hφ1 hζ1,
    deriv_deriv_decoupledCoeff hμ hφ2 hζ2 x]
  simp only [decoupledCoeff_apply, deriv_cosExpansion, deriv_deriv_cosExpansion]

/-- **Exact order-2.0 weak Taylor diffusion coefficient under explicit COS decoupling**
(`\eqref{eq:coefficients:2.0-weak-taylor}`): replaces both first-order derivatives
$(\partial_x \varphi, \partial_x \zeta)$ and second-order derivatives
$(\partial_{xx}^2 \varphi, \partial_{xx}^2 \zeta)$ by `cosExpansionDeriv1` and
`cosExpansionDeriv2` with zero spatial differentiation error. -/
theorem weakTaylorOrderTwoDiff_cosExpansion {μ σ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a b t x dt : ℝ} {K : ℕ} {yCoeff zCoeff : ℕ → ℝ}
    (hμ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ μ t p.1 p.2.1 p.2.2)
      (x, cosExpansion a b K yCoeff x, cosExpansion a b K zCoeff x))
    (hσ : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ σ t p.1 p.2.1 p.2.2)) :
    let φ := cosExpansion a b K yCoeff
    let ζ := cosExpansion a b K zCoeff
    let d1μ := deriv (fun x' ↦ μ t x' (φ x) (ζ x)) x +
      deriv (fun y' ↦ μ t x y' (ζ x)) (φ x) * cosExpansionDeriv1 a b K yCoeff x +
      deriv (fun z' ↦ μ t x (φ x) z') (ζ x) * cosExpansionDeriv1 a b K zCoeff x
    let d1σ := deriv (fun x' ↦ σ t x' (φ x) (ζ x)) x +
      deriv (fun y' ↦ σ t x y' (ζ x)) (φ x) * cosExpansionDeriv1 a b K yCoeff x +
      deriv (fun z' ↦ σ t x (φ x) z') (ζ x) * cosExpansionDeriv1 a b K zCoeff x
    let d2σ := deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun u ↦ σ s u y' z') x') φ ζ t) x +
      deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun v ↦ σ s x' v z') y') φ ζ t) x *
        cosExpansionDeriv1 a b K yCoeff x +
      deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun w ↦ σ s x' y' w) z') φ ζ t) x *
        cosExpansionDeriv1 a b K zCoeff x +
      deriv (fun y' ↦ σ t x y' (ζ x)) (φ x) * cosExpansionDeriv2 a b K yCoeff x +
      deriv (fun z' ↦ σ t x (φ x) z') (ζ x) * cosExpansionDeriv2 a b K zCoeff x
    weakTaylorOrderTwoDiff μ σ φ ζ t x dt =
      σ t x (φ x) (ζ x) +
        (d1μ * σ t x (φ x) (ζ x) +
          deriv (fun s ↦ σ s x (φ x) (ζ x)) t +
          μ t x (φ x) (ζ x) * d1σ +
          d2σ * (σ t x (φ x) (ζ x)) ^ 2 / 2) * dt / 2 := by
  dsimp only
  have hφ2 : ContDiff ℝ 2 (cosExpansion a b K yCoeff) :=
    (contDiff_cosExpansion a b K yCoeff).of_le (by norm_num)
  have hζ2 : ContDiff ℝ 2 (cosExpansion a b K zCoeff) :=
    (contDiff_cosExpansion a b K zCoeff).of_le (by norm_num)
  have hφ1 := hφ2.differentiable two_ne_zero x
  have hζ1 := hζ2.differentiable two_ne_zero x
  have hσ1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ t p.1 p.2.1 p.2.2)
      (x, cosExpansion a b K yCoeff x, cosExpansion a b K zCoeff x) :=
    (hσ.of_le one_le_two).contDiffAt
  rw [weakTaylorOrderTwoDiff_apply, deriv_time_decoupledCoeff,
    deriv_decoupledCoeff hμ hφ1 hζ1, deriv_decoupledCoeff hσ1 hφ1 hζ1,
    deriv_deriv_decoupledCoeff hσ hφ2 hζ2 x]
  simp only [decoupledCoeff_apply, deriv_cosExpansion, deriv_deriv_cosExpansion]

end ExplicitCosDecoupling

/-! ### 3. Spatial-Grid Picard Iteration and Exponential Convergence -/

section PicardIteration

/-- Single Picard fixed-point update on the $K$-point DCT spatial grid `Fin K → ℝ` for the
implicit BCOS $Y$-equation (`\eqref{eq:abstract_bcos:y}`, `\eqref{eq:abstract_bcos:picard_update}`).
At each grid node $x_i = \mathrm{dctGridPoint}\ a\ b\ K\ i$, updates
$y^{(p+1)}(t_n, x_i) = \mathrm{bcosYExplicitPart}(x_i) + \theta_1 \Delta t_n f(t_n, x_i,
y^{(p)}(t_n, x_i), z_n^\pi(x_i))$. -/
noncomputable def bcosPicardGridStep (a b : ℝ) (K : ℕ) (θ₁ dt : ℝ)
    (mGrid sGrid κGrid : Fin K → ℝ) (yCoeff fCoeff : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t_n : ℝ) (zGrid yPrev : Fin K → ℝ) (i : Fin K) : ℝ :=
  let x_i := dctGridPoint a b K i.1
  bcosYRhs a b K θ₁ dt (mGrid i) (sGrid i) (κGrid i) yCoeff fCoeff
    (f t_n x_i (yPrev i) (zGrid i)) x_i

lemma bcosPicardGridStep_def (a b : ℝ) (K : ℕ) (θ₁ dt : ℝ)
    (mGrid sGrid κGrid : Fin K → ℝ) (yCoeff fCoeff : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t_n : ℝ) (zGrid : Fin K → ℝ) :
    bcosPicardGridStep a b K θ₁ dt mGrid sGrid κGrid yCoeff fCoeff f t_n zGrid =
      fun yPrev i ↦
        let x_i := dctGridPoint a b K i.1
        bcosYRhs a b K θ₁ dt (mGrid i) (sGrid i) (κGrid i) yCoeff fCoeff
          (f t_n x_i (yPrev i) (zGrid i)) x_i := rfl

@[simp, grind =]
theorem bcosPicardGridStep_apply (a b : ℝ) (K : ℕ) (θ₁ dt : ℝ)
    (mGrid sGrid κGrid : Fin K → ℝ) (yCoeff fCoeff : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t_n : ℝ) (zGrid yPrev : Fin K → ℝ) (i : Fin K) :
    bcosPicardGridStep a b K θ₁ dt mGrid sGrid κGrid yCoeff fCoeff f t_n zGrid yPrev i =
      bcosYRhs a b K θ₁ dt (mGrid i) (sGrid i) (κGrid i) yCoeff fCoeff
        (f t_n (dctGridPoint a b K i.1) (yPrev i) (zGrid i)) (dctGridPoint a b K i.1) := rfl

/-- **Sup-norm Picard contraction theorem** on `Fin K → ℝ`: whenever $0 \le \theta_1$,
$0 \le \Delta t$, $y \mapsto f(t_n, x_i, y, z_i)$ is $L$-Lipschitz at every grid node $x_i$, and
$\theta_1 \Delta t L < 1$, `bcosPicardGridStep` is a strict contraction (`ContractingWith`) in the
$\ell^\infty$ sup norm $\max_{x \in \Pi} |y^{(p+1)}(t_n, x) - y^{(p)}(t_n, x)|$. -/
theorem contractingWith_bcosPicardGridStep (a b : ℝ) (K : ℕ) {θ₁ dt : ℝ} {L : ℝ≥0}
    (mGrid sGrid κGrid : Fin K → ℝ) (yCoeff fCoeff : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t_n : ℝ) (zGrid : Fin K → ℝ)
    (hθ₁ : 0 ≤ θ₁) (hdt : 0 ≤ dt)
    (hf : ∀ i : Fin K, LipschitzWith L (fun y ↦ f t_n (dctGridPoint a b K i.1) y (zGrid i)))
    (hsmall : θ₁ * dt * (L : ℝ) < 1) :
    ∃ c : ℝ≥0, (c : ℝ) = θ₁ * dt * (L : ℝ) ∧
      ContractingWith c
        (bcosPicardGridStep a b K θ₁ dt mGrid sGrid κGrid yCoeff fCoeff f t_n zGrid) := by
  let c : ℝ≥0 := ⟨θ₁ * dt * (L : ℝ), by positivity⟩
  refine ⟨c, rfl, ⟨show c < 1 from mod_cast hsmall, ?_⟩⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [dist_pi_le_iff (mul_nonneg c.coe_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq, bcosPicardGridStep_apply, bcosPicardGridStep_apply,
    bcosYRhs_apply, bcosYRhs_apply,
    show bcosYExplicitPart a b K θ₁ dt (mGrid i) (sGrid i) (κGrid i) yCoeff fCoeff
          (dctGridPoint a b K i.1) +
        θ₁ * dt * f t_n (dctGridPoint a b K i.1) (y₁ i) (zGrid i) -
      (bcosYExplicitPart a b K θ₁ dt (mGrid i) (sGrid i) (κGrid i) yCoeff fCoeff
          (dctGridPoint a b K i.1) +
        θ₁ * dt * f t_n (dctGridPoint a b K i.1) (y₂ i) (zGrid i)) =
      (θ₁ * dt) * (f t_n (dctGridPoint a b K i.1) (y₁ i) (zGrid i) -
        f t_n (dctGridPoint a b K i.1) (y₂ i) (zGrid i)) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hθ₁ hdt)]
  have hlip := (hf i).dist_le_mul (y₁ i) (y₂ i)
  rw [Real.dist_eq, Real.dist_eq] at hlip
  have hcoord : |y₁ i - y₂ i| ≤ dist y₁ y₂ := by
    simpa only [Real.dist_eq] using dist_le_pi_dist y₁ y₂ i
  calc
    θ₁ * dt * |f t_n (dctGridPoint a b K i.1) (y₁ i) (zGrid i) -
        f t_n (dctGridPoint a b K i.1) (y₂ i) (zGrid i)|
      ≤ θ₁ * dt * ((L : ℝ) * |y₁ i - y₂ i|) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hθ₁ hdt)
    _ ≤ θ₁ * dt * ((L : ℝ) * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoord L.coe_nonneg)
            (mul_nonneg hθ₁ hdt)
    _ = (c : ℝ) * dist y₁ y₂ := by
          change _ = (θ₁ * dt * (L : ℝ)) * dist y₁ y₂
          ring

/-- **Exponential convergence of Picard iterations** (Section 3.3, line 519): for any
`ContractingWith c step` on `Fin K → ℝ` with unique fixed point `yStar`, the $p$-th iterate
satisfies `dist (step^[p] y₀) yStar ≤ (c : ℝ) ^ p * dist y₀ yStar`, and consecutive iterates
satisfy `dist (step^[p + 1] y₀) (step^[p] y₀) ≤ (c : ℝ) ^ p * dist (step y₀) y₀`. -/
theorem dist_bcosPicardGridStep_iterate_le {K : ℕ} {c : ℝ≥0}
    {step : (Fin K → ℝ) → (Fin K → ℝ)} (hcontr : ContractingWith c step)
    (y₀ : Fin K → ℝ) (p : ℕ) :
    dist (step^[p] y₀) (ContractingWith.fixedPoint step hcontr) ≤
      (c : ℝ) ^ p * dist y₀ (ContractingWith.fixedPoint step hcontr) ∧
    dist (step^[p + 1] y₀) (step^[p] y₀) ≤ (c : ℝ) ^ p * dist (step y₀) y₀ := by
  refine ⟨?_, ?_⟩
  · induction p with
    | zero => simp
    | succ p ih =>
        rw [Function.iterate_succ_apply']
        conv_lhs => rhs; rw [← hcontr.fixedPoint_isFixedPt.eq]
        calc
          dist (step (step^[p] y₀)) (step (ContractingWith.fixedPoint step hcontr))
            ≤ (c : ℝ) * dist (step^[p] y₀) (ContractingWith.fixedPoint step hcontr) :=
                hcontr.dist_le_mul _ _
          _ ≤ (c : ℝ) * ((c : ℝ) ^ p * dist y₀ (ContractingWith.fixedPoint step hcontr)) :=
                mul_le_mul_of_nonneg_left ih c.coe_nonneg
          _ = (c : ℝ) ^ (p + 1) * dist y₀ (ContractingWith.fixedPoint step hcontr) := by
                rw [pow_succ', mul_assoc]
  · rw [dist_comm (step^[p + 1] y₀) (step^[p] y₀), dist_comm (step y₀) y₀, mul_comm]
    exact hcontr.toLipschitzWith.dist_iterate_succ_le_geometric y₀ p

/-- **Picard stopping criterion attainment** (`\label{eq:abstract_bcos:tolerance_level}`, line 475):
for any `ContractingWith c step` on `Fin K → ℝ` and initial guess `y₀`, once the geometric bound
`(c : ℝ) ^ p * dist (step y₀) y₀ ≤ ε`, the consecutive-iterate sup-norm distance satisfies
`dist (step^[p + 1] y₀) (step^[p] y₀) ≤ ε`. -/
theorem bcosPicardGridStep_tolerance_reached {K : ℕ} {c : ℝ≥0}
    {step : (Fin K → ℝ) → (Fin K → ℝ)} (hcontr : ContractingWith c step)
    (y₀ : Fin K → ℝ) {ε : ℝ} {p : ℕ} (hp : (c : ℝ) ^ p * dist (step y₀) y₀ ≤ ε) :
    dist (step^[p + 1] y₀) (step^[p] y₀) ≤ ε :=
  (dist_bcosPicardGridStep_iterate_le hcontr y₀ p).2.trans hp

end PicardIteration

/-! ### 4. Complete Coupled BCOS Algorithm (Algorithm 1) and Complexity -/

section AlgorithmAndComplexity

/-- Choice of second-order Itô–Taylor forward discretization scheme in Algorithm 1
(`\label{algorithm}`, line 486): Euler–Maruyama (`\eqref{eq:coefficients:euler}`), Milstein
(`\eqref{eq:coefficients:milstein}`), or simplified order 2.0 weak Taylor
(`\eqref{eq:coefficients:2.0-weak-taylor}`). -/
inductive ForwardTaylorScheme
  | euler
  | milstein
  | weakTaylorOrderTwo
  deriving DecidableEq, Repr

/-- Evaluates the forward transition coefficient triple $(\bar{m}^{\varphi, \zeta}(t, x),
\bar{s}^{\varphi, \zeta}(t, x), \bar{\kappa}^{\varphi, \zeta}(t, x))$ for a given
`ForwardTaylorScheme` and decoupling pair $(\varphi, \zeta)$. -/
noncomputable def bcosTransitionCoeffs (scheme : ForwardTaylorScheme)
    (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x dt : ℝ) : ℝ × ℝ × ℝ :=
  match scheme with
  | .euler =>
      (eulerDecoupledDrift μ φ ζ t x, eulerDecoupledDiff σ φ ζ t x, eulerDecoupledQuad t x)
  | .milstein =>
      (milsteinDecoupledDrift μ σ φ ζ t x, milsteinDecoupledDiff σ φ ζ t x,
        milsteinDecoupledQuad σ φ ζ t x)
  | .weakTaylorOrderTwo =>
      (weakTaylorOrderTwoDrift μ σ φ ζ t x dt, weakTaylorOrderTwoDiff μ σ φ ζ t x dt,
        weakTaylorOrderTwoQuad σ φ ζ t x)

/-- Terminal implicit fixed-point relation $z_N(x) = \partial_x g(x)\,\sigma(T, x, g(x), z_N(x))$
at maturity $t_N = T$ (`\eqref{eq:zhao_scheme}`, line 189; Algorithm 1, line 489). -/
noncomputable def IsTerminalControlFixedPoint (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (T x z : ℝ) : Prop :=
  z = deriv g x * σ T x (g x) z

/-- When $\sigma$ is independent of $z$, `IsTerminalControlFixedPoint` is uniquely solved by
$z = \partial_x g(x)\,\sigma(T, x, g(x), 0)$. -/
@[simp]
theorem isTerminalControlFixedPoint_zIndep_iff (σ₁ : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (T x z : ℝ) :
    IsTerminalControlFixedPoint (fun t y u _ ↦ σ₁ t y u) g T x z ↔
      z = deriv g x * σ₁ T x (g x) := Iff.rfl

/-- Single backward time step $t_{n+1} \mapsto t_n$ of the coupled BCOS algorithm (Algorithm 1,
lines 493–504):
1. Reconstructs explicit decoupling fields
   $\varphi = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Y}_{n+1}$
   and $\zeta = \mathrm{cosExpansion}\ a\ b\ K\ \mathcal{Z}_{n+1}$.
2. Evaluates transition coefficients $(m_i, s_i, \kappa_i)$ at each grid node $x_i$.
3. Computes $z_n^\pi(x_i)$ via `bcosZStep`.
4. Initializes $y_n^{(0)}(x_i)$ via `bcosYExplicitPart a b K 0 ...`
   (`\eqref{eq:abstract_bcos:explicit}`) and executes $P$ Picard iterations
   `bcosPicardGridStep^[P]`.
5. Recovers updated Fourier cosine coefficients $(\mathcal{Y}_k(t_n), \mathcal{Z}_k(t_n),
   \bar{\mathcal{F}}_k(t_n))$ via `dctCoeff K`. -/
noncomputable def bcosSingleTimeStep (scheme : ForwardTaylorScheme)
    (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K P : ℕ)
    (θ₁ θ₂ θ₃ θ₄ t_n dt : ℝ) (yCoeffNext zCoeffNext fCoeffNext : ℕ → ℝ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  let φ := cosExpansion a b K yCoeffNext
  let ζ := cosExpansion a b K zCoeffNext
  let coeffs : Fin K → ℝ × ℝ × ℝ := fun i ↦
    bcosTransitionCoeffs scheme μ σ φ ζ t_n (dctGridPoint a b K i.1) dt
  let mGrid : Fin K → ℝ := fun i ↦ (coeffs i).1
  let sGrid : Fin K → ℝ := fun i ↦ (coeffs i).2.1
  let κGrid : Fin K → ℝ := fun i ↦ (coeffs i).2.2
  let zGrid : Fin K → ℝ := fun i ↦
    bcosZStep a b K θ₂ θ₃ θ₄ dt (mGrid i) (sGrid i) (κGrid i) yCoeffNext zCoeffNext fCoeffNext
      (dctGridPoint a b K i.1)
  let yInit : Fin K → ℝ := fun i ↦
    bcosYExplicitPart a b K 0 dt (mGrid i) (sGrid i) (κGrid i) yCoeffNext fCoeffNext
      (dctGridPoint a b K i.1)
  let yGrid : Fin K → ℝ :=
    (bcosPicardGridStep a b K θ₁ dt mGrid sGrid κGrid yCoeffNext fCoeffNext f t_n zGrid)^[P] yInit
  let yCoeff : ℕ → ℝ := dctCoeff K yGrid
  let zCoeff : ℕ → ℝ := dctCoeff K zGrid
  let fCoeff : ℕ → ℝ := dctCoeff K fun i ↦
    f t_n (dctGridPoint a b K i.1) (yGrid i) (zGrid i)
  (yGrid, zGrid, yCoeff, zCoeff, fCoeff)

/-- When $\theta_1 = 0$ (fully explicit $Y$-discretization), `bcosSingleTimeStep` reaches the
exact explicit update in a single step ($P \ge 1$) with zero Picard iteration error. -/
theorem bcosSingleTimeStep_thetaOne_zero (scheme : ForwardTaylorScheme)
    (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K : ℕ) {P : ℕ} (hP : 1 ≤ P)
    (θ₂ θ₃ θ₄ t_n dt : ℝ) (yCoeffNext zCoeffNext fCoeffNext : ℕ → ℝ) :
    (bcosSingleTimeStep scheme μ σ f a b K P 0 θ₂ θ₃ θ₄ t_n dt
      yCoeffNext zCoeffNext fCoeffNext).1 =
    (bcosSingleTimeStep scheme μ σ f a b K 1 0 θ₂ θ₃ θ₄ t_n dt
      yCoeffNext zCoeffNext fCoeffNext).1 := by
  have hconst : ∀ (mGrid sGrid κGrid : Fin K → ℝ) (zGrid yPrev : Fin K → ℝ),
      bcosPicardGridStep a b K 0 dt mGrid sGrid κGrid yCoeffNext fCoeffNext f t_n zGrid yPrev =
        fun i ↦ bcosYExplicitPart a b K 0 dt (mGrid i) (sGrid i) (κGrid i) yCoeffNext fCoeffNext
          (dctGridPoint a b K i.1) := by
    intro mGrid sGrid κGrid zGrid yPrev
    ext i
    simp [bcosPicardGridStep_apply, bcosYRhs_apply]
  dsimp only [bcosSingleTimeStep]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
  induction p with
  | zero => simp
  | succ p ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih (by omega), Function.iterate_one, hconst,
        hconst]

/-- Recursive worker advancing `m` backward time steps from maturity `t_N` in
`bcosBackwardSweep`. -/
noncomputable def bcosBackwardSweepGo {N : ℕ} (π : TimePartition N)
    (scheme : ForwardTaylorScheme) (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K P : ℕ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) (yTerm zTerm : Fin K → ℝ)
    (yCoeffTerm zCoeffTerm fCoeffTerm : ℕ → ℝ) :
    ∀ m : ℕ, m ≤ N →
      (Fin (N + 1) → Fin K → ℝ) × (Fin (N + 1) → Fin K → ℝ) ×
        (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)
  | 0, _ =>
      (fun _ ↦ yTerm, fun _ ↦ zTerm, yCoeffTerm, zCoeffTerm, fCoeffTerm)
  | m + 1, hm =>
      let prev := bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm m (Nat.le_of_succ_le hm)
      let idx : Fin N := ⟨N - (m + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm)
        (Nat.zero_lt_succ m)⟩
      let t_n : ℝ := (π.pts idx.castSucc : ℝ)
      let dt : ℝ := π.dt idx
      let step := bcosSingleTimeStep scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ t_n dt
        prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
      (Function.update prev.1 idx.castSucc step.1,
       Function.update prev.2.1 idx.castSucc step.2.1,
       step.2.2.1, step.2.2.2.1, step.2.2.2.2)

/-- Complete backward recursion of the coupled BCOS algorithm (Algorithm 1,
lines 492–505) over a `TimePartition N`, stepping backward from `n = N - 1` down to `0` from
terminal spatial-grid values `(yTerm, zTerm)` and terminal Fourier cosine coefficients
`(yCoeffTerm, zCoeffTerm, fCoeffTerm)`. -/
noncomputable def bcosBackwardSweep {N : ℕ} (π : TimePartition N) (scheme : ForwardTaylorScheme)
    (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K P : ℕ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) (yTerm zTerm : Fin K → ℝ)
    (yCoeffTerm zCoeffTerm fCoeffTerm : ℕ → ℝ) :
    (Fin (N + 1) → Fin K → ℝ) × (Fin (N + 1) → Fin K → ℝ) :=
  let res := bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
    yCoeffTerm zCoeffTerm fCoeffTerm N le_rfl
  (res.1, res.2.1)

/-- At the terminal index `Fin.last N`, `bcosBackwardSweep` preserves the terminal spatial grid
`(yTerm, zTerm)`. -/
theorem bcosBackwardSweep_last {N : ℕ} (π : TimePartition N) (scheme : ForwardTaylorScheme)
    (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K P : ℕ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) (yTerm zTerm : Fin K → ℝ)
    (yCoeffTerm zCoeffTerm fCoeffTerm : ℕ → ℝ) :
    (bcosBackwardSweep π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
      yCoeffTerm zCoeffTerm fCoeffTerm).1 (Fin.last N) = yTerm ∧
    (bcosBackwardSweep π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
      yCoeffTerm zCoeffTerm fCoeffTerm).2 (Fin.last N) = zTerm := by
  have hgo : ∀ m (hm : m ≤ N),
      (bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm m hm).1 (Fin.last N) = yTerm ∧
      (bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm m hm).2.1 (Fin.last N) = zTerm := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨rfl, rfl⟩
    | succ m ih =>
        intro hm
        have hlt : N - (m + 1) < N :=
          Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm) (Nat.zero_lt_succ m)
        have hne : (⟨N - (m + 1), hlt⟩ : Fin N).castSucc ≠ Fin.last N := by
          simp [Fin.ext_iff, hlt.ne]
        obtain ⟨ihy, ihz⟩ := ih (Nat.le_of_succ_le hm)
        refine ⟨?_, ?_⟩
        · dsimp only [bcosBackwardSweepGo]
          rw [Function.update_of_ne hne.symm, ihy]
        · dsimp only [bcosBackwardSweepGo]
          rw [Function.update_of_ne hne.symm, ihz]
  exact hgo N le_rfl

/-- At each interior time index `n.castSucc` ($n \in \{0, \dots, N - 1\}$), `bcosBackwardSweep`
records the output `(step.1, step.2.1)` produced by `bcosSingleTimeStep` at `(π.pts n.castSucc,
π.dt n)` from the `(N - 1 - n.1)`-step backward Fourier cosine coefficients. -/
theorem bcosBackwardSweep_castSucc {N : ℕ} (π : TimePartition N) (scheme : ForwardTaylorScheme)
    (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (K P : ℕ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) (yTerm zTerm : Fin K → ℝ)
    (yCoeffTerm zCoeffTerm fCoeffTerm : ℕ → ℝ) (n : Fin N) :
    let prev := bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
      yCoeffTerm zCoeffTerm fCoeffTerm (N - 1 - n.1) (by omega)
    let step := bcosSingleTimeStep scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄
      (π.pts n.castSucc : ℝ) (π.dt n) prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
    (bcosBackwardSweep π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
      yCoeffTerm zCoeffTerm fCoeffTerm).1 n.castSucc = step.1 ∧
    (bcosBackwardSweep π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
      yCoeffTerm zCoeffTerm fCoeffTerm).2 n.castSucc = step.2.1 := by
  have hgo : ∀ m (hm : m ≤ N) (hmn : N - m ≤ n.1),
      let prev := bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm (N - 1 - n.1) (by omega)
      let step := bcosSingleTimeStep scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄
        (π.pts n.castSucc : ℝ) (π.dt n) prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
      (bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm m hm).1 n.castSucc = step.1 ∧
      (bcosBackwardSweepGo π scheme μ σ f a b K P θ₁ θ₂ θ₃ θ₄ yTerm zTerm
        yCoeffTerm zCoeffTerm fCoeffTerm m hm).2.1 n.castSucc = step.2.1 := by
    intro m
    induction m with
    | zero =>
        intro _ hmn
        omega
    | succ m ih =>
        intro hm hmn
        have hlt : N - (m + 1) < N :=
          Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm) (Nat.zero_lt_succ m)
        set idx : Fin N := ⟨N - (m + 1), hlt⟩
        by_cases hidx : idx = n
        · have hm_eq : m = N - 1 - n.1 := by
            have h1 : idx.1 = n.1 := congrArg Fin.val hidx
            dsimp [idx] at h1
            omega
          have hcast : idx.castSucc = n.castSucc := congrArg Fin.castSucc hidx
          refine ⟨?_, ?_⟩
          · dsimp only [bcosBackwardSweepGo]
            change Function.update _ idx.castSucc _ n.castSucc = _
            rw [hcast, Function.update_self]
            subst hm_eq
            rw [show (⟨N - (N - 1 - n.1 + 1), hlt⟩ : Fin N) = n from hidx]
          · dsimp only [bcosBackwardSweepGo]
            change Function.update _ idx.castSucc _ n.castSucc = _
            rw [hcast, Function.update_self]
            subst hm_eq
            rw [show (⟨N - (N - 1 - n.1 + 1), hlt⟩ : Fin N) = n from hidx]
        · have hne : idx.castSucc ≠ n.castSucc := fun h ↦
            hidx (Fin.castSucc_inj.mp h)
          have hmn' : N - m ≤ n.1 := by
            have hne_val : N - (m + 1) ≠ n.1 := fun h ↦ hidx (Fin.ext h)
            omega
          obtain ⟨ihy, ihz⟩ := ih (Nat.le_of_succ_le hm) hmn'
          refine ⟨?_, ?_⟩
          · dsimp only [bcosBackwardSweepGo]
            rw [Function.update_of_ne hne.symm, ihy]
          · dsimp only [bcosBackwardSweepGo]
            rw [Function.update_of_ne hne.symm, ihz]
  exact hgo N le_rfl (by omega)

/-- Per-time-step operation count model (Section 3.3, lines 527–536) for `K` Fourier modes and
`P` Picard iterations:
- decoupling field evaluation (`K` for Euler, `2 K^2` for Milstein, `3 K^2` for 2.0 weak Taylor),
- characteristic function matrix evaluation `K^2`,
- Picard iterations `P * K`,
- BCOS grid evaluation and DCT recovery `2 * K * (Nat.log2 K + 1)`. -/
def bcosPerStepOps (scheme : ForwardTaylorScheme) (K P : ℕ) : ℕ :=
  let decOps := match scheme with
    | .euler => K
    | .milstein => 2 * K ^ 2
    | .weakTaylorOrderTwo => 3 * K ^ 2
  decOps + K ^ 2 + P * K + 2 * K * (Nat.log2 K + 1)

/-- Total operation count across `N` time steps (Section 3.3, line 537): `N * bcosPerStepOps`. -/
def bcosTotalOps (scheme : ForwardTaylorScheme) (N K P : ℕ) : ℕ :=
  N * bcosPerStepOps scheme K P

/-- Exact comparison of per-step operation counts between Euler, Milstein, and 2.0 weak Taylor
(Section 3.3, lines 528–538): Milstein and 2.0 weak Taylor add `2 K^2 - K` and `3 K^2 - K`
operations respectively over Euler. -/
theorem bcosPerStepOps_comparison (K P : ℕ) :
    bcosPerStepOps .milstein K P + K = bcosPerStepOps .euler K P + 2 * K ^ 2 ∧
    bcosPerStepOps .weakTaylorOrderTwo K P + K = bcosPerStepOps .euler K P + 3 * K ^ 2 := by
  dsimp only [bcosPerStepOps]
  constructor <;> ring

end AlgorithmAndComplexity

end Papers.arxiv_2501_10988

end
