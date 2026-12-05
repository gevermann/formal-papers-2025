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

public import Mathlib.Topology.MetricSpace.Contracting
public import PaperLib.Probability.MarkovianBSDEDiffusion.SemilinearPDE
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete-Time Taylor Schemes and Decoupling Calculus for Fully Coupled FBSDEs

Formalizes the mathematical infrastructure of Sections 1 and 2 of Balint Negyesi and
Cornelis W. Oosterlee, *"A numerical Fourier cosine expansion method with higher order Taylor
schemes for fully coupled FBSDEs"* (`arXiv:2501.10988v1`):

1. **Decoupled coefficient composition and total spatial derivatives**: the decoupled coefficient
   composition $\bar{f}^{\varphi, \zeta}(t, x) = f(t, x, \varphi(x), \zeta(x))$ together with its
   temporal derivative and first- and second-order spatial chain rules showing how
   $\partial_x \varphi, \partial_x \zeta$ and $\partial_{xx}^2 \varphi, \partial_{xx}^2 \zeta$
   enter $\partial_x \bar{f}^{\varphi, \zeta}$ and $\partial_{xx}^2 \bar{f}^{\varphi, \zeta}$.
2. **Quasi-linear terminal PDEs and Feynman–Kac decoupling**: the explicit $Z$-independent control
   field `feynmanKacControl`, the general implicit decoupling predicate `IsFeynmanKacDecoupling`,
   the coupled terminal parabolic residual `coupledPDEResidual` and classical solution predicate
   `SolvesCoupledFeynmanKacPDE`, exact reduction to `bsdeSemilinearResidual` in the decoupled
   Markovian regime, a concrete non-degenerate coupled smooth solution witness, and pathwise
   drift/diffusion decoupling coincidence.
3. **Deterministic time partitions**: strictly increasing grids `TimePartition` on $[0, T]$ with
   positive increments, telescoping horizon sum, non-totalized mesh norm, natural-index extension,
   and uniform partitions `equidistantTimePartition` of mesh $T / N$.
4. **General second-order Itô–Taylor forward discretizations**: `secondOrderTaylorStep` unifying
   the decoupled Euler–Maruyama (`eulerDecoupledStep`), Milstein (`milsteinDecoupledStep`), and
   simplified order 2.0 weak Taylor (`weakTaylorOrderTwoStep`) transitions, exact bridges to
   `eulerMaruyamaStep` and `milsteinStep`, Gaussian and filtered Brownian conditional first/second
   increment moments, exact first- and second-moment matching of `weakTaylorOrderTwoStep` with the
   continuous second-order Itô–Taylor expansion $(L^0 + \frac{\Delta t}{2}(L^0)^2)$ through
   $O(\Delta t^2)$, strong $L^2$ convergence implying convergence in probability
   (`TendstoInMeasure`), and deterministic initial-state weak error coincidence.
5. **One-step higher-order backward BSDE discretizations**: the Zhao–Li–Zhang generalized
   $\theta$-scheme parameter domain `IsZhaoThetaParam`, explicit control update `zhaoThetaZStep`,
   implicit value update `zhaoThetaYRhs` (with Lipschitz contraction on small step sizes), the
   Crisan–Manolarakis control update `crisanManolarakisZStep`, and algebraic reductions to the
   Bouchard–Touzi, Ruijter–Oosterlee, and Crisan–Manolarakis schemes.

## Main declarations

* `Papers.arxiv_2501_10988.decoupledCoeff`, `Papers.arxiv_2501_10988.hasDerivAt_decoupledCoeff`,
  `Papers.arxiv_2501_10988.deriv_decoupledCoeff`,
  `Papers.arxiv_2501_10988.deriv_time_decoupledCoeff`,
  `Papers.arxiv_2501_10988.deriv_deriv_decoupledCoeff`.
* `Papers.arxiv_2501_10988.feynmanKacControl`,
  `Papers.arxiv_2501_10988.IsFeynmanKacDecoupling`,
  `Papers.arxiv_2501_10988.coupledPDEResidual`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE`,
  `Papers.arxiv_2501_10988.coupledPDEResidual_decoupled_eq_bsdeSemilinearResidual`,
  `Papers.arxiv_2501_10988.coupledCoeff_eq_decoupledCoeff_of_decoupling`.
* `Papers.arxiv_2501_10988.TimePartition`, `Papers.arxiv_2501_10988.TimePartition.horizon`,
  `Papers.arxiv_2501_10988.TimePartition.dt`, `Papers.arxiv_2501_10988.TimePartition.mesh`,
  `Papers.arxiv_2501_10988.equidistantTimePartition`,
  `Papers.arxiv_2501_10988.equidistantTimePartition_dt`,
  `Papers.arxiv_2501_10988.equidistantTimePartition_mesh`.
* `Papers.arxiv_2501_10988.secondOrderTaylorStep`,
  `Papers.arxiv_2501_10988.eulerDecoupledStep`,
  `Papers.arxiv_2501_10988.eulerDecoupledStep_eq_eulerMaruyamaStep`,
  `Papers.arxiv_2501_10988.milsteinDecoupledStep`,
  `Papers.arxiv_2501_10988.milsteinDecoupledStep_eq_milsteinStep`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoDrift`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoDiff`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoQuad`,
  `Papers.arxiv_2501_10988.weakTaylorOrderTwoStep`,
  `Papers.arxiv_2501_10988.integral_sub_secondOrderTaylorStep_gaussianReal`,
  `Papers.arxiv_2501_10988.integral_sub_sq_secondOrderTaylorStep_gaussianReal`,
  `Papers.arxiv_2501_10988.condExp_sub_secondOrderTaylorStep`,
  `Papers.arxiv_2501_10988.condExp_sub_sq_secondOrderTaylorStep`,
  `Papers.arxiv_2501_10988.integral_sub_weakTaylorOrderTwoStep`,
  `Papers.arxiv_2501_10988.integral_sub_sq_weakTaylorOrderTwoStep_orderTwo`,
  `Papers.arxiv_2501_10988.tendstoInMeasure_of_tendsto_l2_error`,
  `Papers.arxiv_2501_10988.abs_integral_sub_eq_of_ae_const`.
* `Papers.arxiv_2501_10988.IsZhaoThetaParam`, `Papers.arxiv_2501_10988.zhaoThetaZStep`,
  `Papers.arxiv_2501_10988.zhaoThetaYRhs`, `Papers.arxiv_2501_10988.crisanManolarakisZStep`,
  `Papers.arxiv_2501_10988.zhaoThetaZStep_bouchardTouzi`,
  `Papers.arxiv_2501_10988.zhaoThetaZStep_ruijterOosterlee`,
  `Papers.arxiv_2501_10988.crisanManolarakisZStep_eq_zhaoThetaZStep`.

## Source correspondence

Corresponds to Sections 1 and 2 of `main.tex` (`arXiv:2501.10988v1`):
* `\label{eq:fbsde}`, `\label{eq:feynman-kac}` (lines 70–89):
  `feynmanKacControl`, `IsFeynmanKacDecoupling`, `coupledPDEResidual`,
  `SolvesCoupledFeynmanKacPDE`, `coupledPDEResidual_decoupled_eq_bsdeSemilinearResidual`.
* `\label{sec:discretization}`, `\label{eq:total_derivative_in_x}` (lines 104–117):
  `decoupledCoeff`, `hasDerivAt_decoupledCoeff`, `deriv_decoupledCoeff`,
  `deriv_time_decoupledCoeff`, `deriv_deriv_decoupledCoeff`, `TimePartition`,
  `equidistantTimePartition`.
* `\label{eq:sde:decoupled}`, `\label{tab:convergence-rates}` (lines 118–176):
  `coupledCoeff_eq_decoupledCoeff_of_decoupling`, `secondOrderTaylorStep`, `eulerDecoupledStep`,
  `milsteinDecoupledStep`, `weakTaylorOrderTwoStep`,
  `integral_sub_weakTaylorOrderTwoStep`, `integral_sub_sq_weakTaylorOrderTwoStep_orderTwo`,
  `tendstoInMeasure_of_tendsto_l2_error`, `abs_integral_sub_eq_of_ae_const`.
* `\label{eq:bsde:decoupled}`, `\label{eq:crisan_scheme}` (lines 178–219):
  `IsZhaoThetaParam`, `zhaoThetaZStep`, `zhaoThetaYRhs`, `crisanManolarakisZStep`,
  `zhaoThetaZStep_bouchardTouzi`, `zhaoThetaZStep_ruijterOosterlee`,
  `crisanManolarakisZStep_eq_zhaoThetaZStep`.

## Formalization Notes

Minor typographical notes in Sections 1 and 2 of `arXiv:2501.10988v1` (formalization notes only;
none affects the mathematical validity of the discretized schemes):
* In `\label{eq:sde:general_second_order_scheme}` (`main.tex`, line 129), the drift coefficient is
  printed as $\bar{m}^{\varphi, \zeta}(t, x)(t - t_n)$, whereas the discrete step
  `\label{eq:sde:discretization:decoupled}` (line 243) and second-order weak Taylor moment matching
  evaluate $\bar{m}^{\varphi, \zeta}$ at the left grid point $(t_n, x)$.
* In `\label{eq:zhao_scheme}` (`main.tex`, lines 189–197) and `\label{eq:crisan_scheme}`
  (lines 208–213), the spatial argument $x$ / $X_{n+1}^{\pi, \varphi, \zeta}$ is suppressed in
  $\sigma$ and $f$ in `\label{eq:zhao_scheme}`, and $y(t_{n+1}, x)$ appears in lines 208–209 where
  $y(t_{n+1}, X_{n+1}^{\pi, \varphi, \zeta})$ is intended; in line 201, the prose states
  $\theta_4 \le \theta_3$ where line 200 specifies $|\theta_4| \le \theta_3$.
-/

@[expose] public section

namespace Papers.arxiv_2501_10988

open MeasureTheory Filter Finset ProbabilityTheory PaperLib.ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Decoupled coefficient composition and total spatial derivatives -/

section DecoupledCoefficients

/-- Decoupled space-time coefficient
$\bar{f}^{\varphi, \zeta}(t, x) = f(t, x, \varphi(x), \zeta(x))$ obtained by substituting spatial
decoupling fields $\varphi, \zeta : \mathbb{R} \to \mathbb{R}$ for $(y, z)$. -/
def decoupledCoeff (f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f t x (φ x) (ζ x)
lemma decoupledCoeff_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    decoupledCoeff f φ ζ = fun t x ↦ f t x (φ x) (ζ x) := rfl
@[simp, grind =]
theorem decoupledCoeff_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    decoupledCoeff f φ ζ t x = f t x (φ x) (ζ x) := rfl

/-- When $f$ is independent of $(y, z)$, `decoupledCoeff` ignores the decoupling profiles. -/
@[simp]
theorem decoupledCoeff_stateOnly (f₀ : ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    decoupledCoeff (fun s x' _ _ ↦ f₀ s x') φ ζ t x = f₀ t x := rfl

/-- Temporal derivative of `decoupledCoeff` at fixed $x \in \mathbb{R}$, holding $\varphi(x)$ and
$\zeta(x)$ fixed. -/
theorem deriv_time_decoupledCoeff (f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    deriv (fun s ↦ decoupledCoeff f φ ζ s x) t = deriv (fun s ↦ f s x (φ x) (ζ x)) t := rfl

private lemma hasDerivAt_partial_fst {F : ℝ × ℝ × ℝ → ℝ} {x y z : ℝ}
    (hF : DifferentiableAt ℝ F (x, y, z)) :
    HasDerivAt (fun x' ↦ F (x', y, z)) (fderiv ℝ F (x, y, z) (1, 0, 0)) x :=
  hF.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z)))

private lemma hasDerivAt_partial_snd {F : ℝ × ℝ × ℝ → ℝ} {x y z : ℝ}
    (hF : DifferentiableAt ℝ F (x, y, z)) :
    HasDerivAt (fun y' ↦ F (x, y', z)) (fderiv ℝ F (x, y, z) (0, 1, 0)) y :=
  hF.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z)))

private lemma hasDerivAt_partial_trd {F : ℝ × ℝ × ℝ → ℝ} {x y z : ℝ}
    (hF : DifferentiableAt ℝ F (x, y, z)) :
    HasDerivAt (fun z' ↦ F (x, y, z')) (fderiv ℝ F (x, y, z) (0, 0, 1)) z :=
  hF.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))

/-- Total spatial `HasDerivAt` chain rule for `decoupledCoeff f φ ζ t` at $x$ when
$(x', y', z') \mapsto f(t, x', y', z')$ is $C^1$ at $(x, \varphi(x), \zeta(x))$ and $\varphi, \zeta$
are differentiable at $x$. -/
theorem hasDerivAt_decoupledCoeff {f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ ζ : ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2) (x, φ x, ζ x))
    (hφ : DifferentiableAt ℝ φ x) (hζ : DifferentiableAt ℝ ζ x) :
    HasDerivAt (decoupledCoeff f φ ζ t)
      (deriv (fun x' ↦ f t x' (φ x) (ζ x)) x +
        deriv (fun y' ↦ f t x y' (ζ x)) (φ x) * deriv φ x +
        deriv (fun z' ↦ f t x (φ x) z') (ζ x) * deriv ζ x) x := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f t p.1 p.2.1 p.2.2
  have hFd : DifferentiableAt ℝ F (x, φ x, ζ x) := hf.differentiableAt one_ne_zero
  have hγ : HasDerivAt (fun x' : ℝ ↦ (x', φ x', ζ x')) (1, (deriv φ x, deriv ζ x)) x :=
    (hasDerivAt_id x).prodMk (hφ.hasDerivAt.prodMk hζ.hasDerivAt)
  have hcomp : HasDerivAt (F ∘ fun x' : ℝ ↦ (x', φ x', ζ x'))
      (fderiv ℝ F (x, φ x, ζ x) (1, deriv φ x, deriv ζ x)) x :=
    hFd.hasFDerivAt.comp_hasDerivAt x hγ
  have hdecomp : ((1 : ℝ), (deriv φ x, deriv ζ x)) =
      ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + deriv φ x • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        deriv ζ x • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
  have hlin : fderiv ℝ F (x, φ x, ζ x) (1, deriv φ x, deriv ζ x) =
      deriv (fun x' ↦ f t x' (φ x) (ζ x)) x +
        deriv (fun y' ↦ f t x y' (ζ x)) (φ x) * deriv φ x +
        deriv (fun z' ↦ f t x (φ x) z') (ζ x) * deriv ζ x := by
    rw [hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (hasDerivAt_partial_fst hFd).deriv, (hasDerivAt_partial_snd hFd).deriv,
      (hasDerivAt_partial_trd hFd).deriv]
    ring
  rw [hlin] at hcomp
  exact hcomp

/-- Total spatial derivative formula for `decoupledCoeff f φ ζ t` at $x$:
$\partial_x \bar{f}^{\varphi, \zeta}(t, x) = \partial_x f + \partial_y f\,\partial_x \varphi +
\partial_z f\,\partial_x \zeta$. -/
theorem deriv_decoupledCoeff {f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ ζ : ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2) (x, φ x, ζ x))
    (hφ : DifferentiableAt ℝ φ x) (hζ : DifferentiableAt ℝ ζ x) :
    deriv (decoupledCoeff f φ ζ t) x =
      deriv (fun x' ↦ f t x' (φ x) (ζ x)) x +
        deriv (fun y' ↦ f t x y' (ζ x)) (φ x) * deriv φ x +
        deriv (fun z' ↦ f t x (φ x) z') (ζ x) * deriv ζ x :=
  (hasDerivAt_decoupledCoeff hf hφ hζ).deriv

private lemma contDiff_one_fderiv_dir {F : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 F)
    (v : ℝ × ℝ × ℝ) : ContDiff ℝ 1 (fun p ↦ fderiv ℝ F p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num))

/-- Second-order total spatial derivative chain rule for `decoupledCoeff f φ ζ t` when
$(x', y', z') \mapsto f(t, x', y', z')$, $\varphi$, and $\zeta$ are $C^2$, explicitly separating the
quadratic first-derivative terms from the second-derivative decoupling terms
$\partial_y f\,\partial_{xx}^2 \varphi$ and $\partial_z f\,\partial_{xx}^2 \zeta$. -/
theorem deriv_deriv_decoupledCoeff {f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ ζ : ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f t p.1 p.2.1 p.2.2))
    (hφ : ContDiff ℝ 2 φ) (hζ : ContDiff ℝ 2 ζ) (x : ℝ) :
    deriv (deriv (decoupledCoeff f φ ζ t)) x =
      deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun u ↦ f s u y' z') x') φ ζ t) x +
        deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun v ↦ f s x' v z') y') φ ζ t) x *
          deriv φ x +
        deriv (decoupledCoeff (fun s x' y' z' ↦ deriv (fun w ↦ f s x' y' w) z') φ ζ t) x *
          deriv ζ x +
        deriv (fun y' ↦ f t x y' (ζ x)) (φ x) * deriv (deriv φ) x +
        deriv (fun z' ↦ f t x (φ x) z') (ζ x) * deriv (deriv ζ) x := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f t p.1 p.2.1 p.2.2
  let fx : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x' y' z' ↦ deriv (fun u ↦ f s u y' z') x'
  let fy : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x' y' z' ↦ deriv (fun v ↦ f s x' v z') y'
  let fz : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x' y' z' ↦ deriv (fun w ↦ f s x' y' w) z'
  have hFd : ∀ p, DifferentiableAt ℝ F p :=
    fun p ↦ (hf.contDiffAt (x := p)).differentiableAt two_ne_zero
  have hfx_eq : (fun p : ℝ × ℝ × ℝ ↦ fx t p.1 p.2.1 p.2.2) = fun p ↦ fderiv ℝ F p (1, 0, 0) :=
    funext fun p ↦ (hasDerivAt_partial_fst (hFd p)).deriv
  have hfy_eq : (fun p : ℝ × ℝ × ℝ ↦ fy t p.1 p.2.1 p.2.2) = fun p ↦ fderiv ℝ F p (0, 1, 0) :=
    funext fun p ↦ (hasDerivAt_partial_snd (hFd p)).deriv
  have hfz_eq : (fun p : ℝ × ℝ × ℝ ↦ fz t p.1 p.2.1 p.2.2) = fun p ↦ fderiv ℝ F p (0, 0, 1) :=
    funext fun p ↦ (hasDerivAt_partial_trd (hFd p)).deriv
  have hfx_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ fx t p.1 p.2.1 p.2.2) :=
    hfx_eq ▸ contDiff_one_fderiv_dir hf (1, 0, 0)
  have hfy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ fy t p.1 p.2.1 p.2.2) :=
    hfy_eq ▸ contDiff_one_fderiv_dir hf (0, 1, 0)
  have hfz_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ fz t p.1 p.2.1 p.2.2) :=
    hfz_eq ▸ contDiff_one_fderiv_dir hf (0, 0, 1)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hζ1 : Differentiable ℝ ζ := hζ.differentiable two_ne_zero
  have hd1 : deriv (decoupledCoeff f φ ζ t) = fun z ↦
      decoupledCoeff fx φ ζ t z + decoupledCoeff fy φ ζ t z * deriv φ z +
        decoupledCoeff fz φ ζ t z * deriv ζ z :=
    funext fun z ↦ deriv_decoupledCoeff ((hf.of_le (by norm_num)).contDiffAt) (hφ1 z) (hζ1 z)
  have hdx := (hasDerivAt_decoupledCoeff hfx_cd.contDiffAt (hφ1 x) (hζ1 x)).differentiableAt
  have hdy := (hasDerivAt_decoupledCoeff hfy_cd.contDiffAt (hφ1 x) (hζ1 x)).differentiableAt
  have hdz := (hasDerivAt_decoupledCoeff hfz_cd.contDiffAt (hφ1 x) (hζ1 x)).differentiableAt
  have hcomb := (hdx.hasDerivAt.fun_add
      (hdy.hasDerivAt.fun_mul (hφ.differentiable_deriv_two x).hasDerivAt)).fun_add
    (hdz.hasDerivAt.fun_mul (hζ.differentiable_deriv_two x).hasDerivAt)
  rw [hd1, hcomb.deriv]
  simp only [decoupledCoeff_apply, fy, fz]
  ring

end DecoupledCoefficients

/-! ### 2. Coupled FBSDE, quasi-linear terminal PDE, and Feynman–Kac decoupling -/

section FeynmanKacDecoupling

/-- Explicit Feynman–Kac control field $v(t, x) = \partial_x u(t, x)\,\sigma(t, x, u(t, x))$ for a
$Z$-independent coupled diffusion coefficient $\sigma$. -/
noncomputable def feynmanKacControl (σ : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (u t) x * σ t x (u t x)
lemma feynmanKacControl_def (σ : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    feynmanKacControl σ u = fun t x ↦ deriv (u t) x * σ t x (u t x) := rfl
@[simp, grind =]
theorem feynmanKacControl_apply (σ : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    feynmanKacControl σ u t x = deriv (u t) x * σ t x (u t x) := rfl

/-- When $\sigma$ depends only on $(t, x)$, `feynmanKacControl` agrees with `bsdeVolGrad`. -/
theorem feynmanKacControl_decoupled_eq_bsdeVolGrad (σ₀ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    feynmanKacControl (fun s y _ ↦ σ₀ s y) u t x = bsdeVolGrad σ₀ u t x := by
  rw [feynmanKacControl_apply, bsdeVolGrad_apply, mul_comm]

/-- Implicit Feynman–Kac decoupling relation
$v(t, x) = \partial_x u(t, x)\,\sigma(t, x, u(t, x), v(t, x))$ for all $(t, x) \in \mathbb{R}^2$. -/
def IsFeynmanKacDecoupling (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, v t x = deriv (u t) x * σ t x (u t x) (v t x)
lemma isFeynmanKacDecoupling_def (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsFeynmanKacDecoupling σ u v = (∀ t x, v t x = deriv (u t) x * σ t x (u t x) (v t x)) := rfl
@[simp, grind =]
theorem isFeynmanKacDecoupling_iff {σ : ℝ → ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ → ℝ} :
    IsFeynmanKacDecoupling σ u v ↔ ∀ t x, v t x = deriv (u t) x * σ t x (u t x) (v t x) :=
  Iff.rfl

/-- For a $Z$-independent volatility $\sigma$, `IsFeynmanKacDecoupling` holds if and only if
$v = \mathrm{feynmanKacControl}\ \sigma\ u$. -/
theorem isFeynmanKacDecoupling_zIndep_iff (σ₁ : ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsFeynmanKacDecoupling (fun t x y _ ↦ σ₁ t x y) u v ↔ v = feynmanKacControl σ₁ u := by
  rw [isFeynmanKacDecoupling_iff, funext_iff]
  simp_rw [funext_iff, feynmanKacControl_apply]

/-- Coupled quasi-linear backward parabolic residual associated with coupled FBSDE coefficients
$(\mu, \sigma, f)$ and decoupling pair $(u, v)$:
$\partial_t u + \frac{1}{2}\sigma(t, x, u, v)^2\,\partial_{xx}^2 u + \mu(t, x, u, v)\,\partial_x u +
f(t, x, u, v)$. -/
noncomputable def coupledPDEResidual (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t +
    (1 / 2 : ℝ) * (σ t x (u t x) (v t x)) ^ 2 * deriv (deriv (u t)) x +
    μ t x (u t x) (v t x) * deriv (u t) x +
    f t x (u t x) (v t x)
lemma coupledPDEResidual_def (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    coupledPDEResidual μ σ f u v = fun t x ↦
      deriv (fun s ↦ u s x) t +
        (1 / 2 : ℝ) * (σ t x (u t x) (v t x)) ^ 2 * deriv (deriv (u t)) x +
        μ t x (u t x) (v t x) * deriv (u t) x +
        f t x (u t x) (v t x) := rfl
@[simp, grind =]
theorem coupledPDEResidual_apply (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    coupledPDEResidual μ σ f u v t x =
      deriv (fun s ↦ u s x) t +
        (1 / 2 : ℝ) * (σ t x (u t x) (v t x)) ^ 2 * deriv (deriv (u t)) x +
        μ t x (u t x) (v t x) * deriv (u t) x +
        f t x (u t x) (v t x) := rfl

/-- Expresses `coupledPDEResidual` in terms of `itoGenerator` with decoupled drift and diffusion
coefficients. -/
theorem coupledPDEResidual_eq_itoGenerator_decoupledCoeff (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    coupledPDEResidual μ σ f u v t x =
      deriv (fun s ↦ u s x) t +
        itoGenerator (decoupledCoeff μ (u t) (v t) t) (decoupledCoeff σ (u t) (v t) t) (u t) x +
        decoupledCoeff f (u t) (v t) t x := by
  rw [coupledPDEResidual_apply, itoGenerator_apply, decoupledCoeff_apply, decoupledCoeff_apply,
    decoupledCoeff_apply]
  ring

/-- In the decoupled Markovian regime where $\mu(t, x, y, z) = b_0(t, x)$,
$\sigma(t, x, y, z) = \sigma_0(t, x)$, and $v(t, x) = \mathrm{bsdeVolGrad}\ \sigma_0\ u\ t\ x$,
`coupledPDEResidual` coincides with `bsdeSemilinearResidual`. -/
theorem coupledPDEResidual_decoupled_eq_bsdeSemilinearResidual (b₀ σ₀ : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) {t x : ℝ} (hv : v t x = bsdeVolGrad σ₀ u t x) :
    coupledPDEResidual (fun s x' _ _ ↦ b₀ s x') (fun s x' _ _ ↦ σ₀ s x') f u v t x =
      bsdeSemilinearResidual b₀ σ₀ (fun s x' y z ↦ f s x' y z) u t x := by
  rw [coupledPDEResidual_apply, bsdeSemilinearResidual_apply, itoGenerator_apply, hv]
  ring

/-- Classical terminal-value solution predicate on $[0, T] \times \mathbb{R}$ ($0 < T$) for the
coupled quasi-linear Feynman–Kac PDE system with terminal payoff $g$: requires spatial $C^2$
regularity on $[0, T] \times \mathbb{R}$, temporal differentiability on $[0, T) \times \mathbb{R}$,
terminal condition $u(T, \cdot) = g$, the Feynman–Kac decoupling relation on
$[0, T] \times \mathbb{R}$, and vanishing parabolic residual on $[0, T) \times \mathbb{R}$. -/
def SolvesCoupledFeynmanKacPDE (T : ℝ) (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ x, u T x = g x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, v t x = deriv (u t) x * σ t x (u t x) (v t x)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x, coupledPDEResidual μ σ f u v t x = 0)
lemma solvesCoupledFeynmanKacPDE_def (T : ℝ) (μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) :
    SolvesCoupledFeynmanKacPDE T μ σ f g u v =
      (0 < T ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ x, u T x = g x) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, v t x = deriv (u t) x * σ t x (u t x) (v t x)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, coupledPDEResidual μ σ f u v t x = 0)) := rfl
@[simp, grind =]
theorem solvesCoupledFeynmanKacPDE_iff {T : ℝ} {μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} :
    SolvesCoupledFeynmanKacPDE T μ σ f g u v ↔
      0 < T ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ x, u T x = g x) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, v t x = deriv (u t) x * σ t x (u t x) (v t x)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, coupledPDEResidual μ σ f u v t x = 0) := Iff.rfl

namespace SolvesCoupledFeynmanKacPDE

variable {T : ℝ} {μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- Strictly positive maturity horizon $0 < T$. -/
theorem horizon_pos (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) : 0 < T := h.1

/-- Spatial $C^2$ regularity of $u(t, \cdot)$ for $t \in [0, T]$. -/
theorem contDiffAt_space (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) : ContDiffAt ℝ 2 (u t) x := h.2.1 t ht x

/-- Temporal differentiability of $s \mapsto u(s, x)$ for $t \in [0, T)$. -/
theorem differentiableAt_time (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) (x : ℝ) : DifferentiableAt ℝ (fun s ↦ u s x) t := h.2.2.1 t ht x

/-- Terminal condition $u(T, x) = g(x)$. -/
theorem terminal_eq (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) (x : ℝ) : u T x = g x :=
  h.2.2.2.1 x

/-- Implicit Feynman–Kac decoupling identity on $[0, T] \times \mathbb{R}$. -/
theorem decoupling_eq (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) : v t x = deriv (u t) x * σ t x (u t x) (v t x) :=
  h.2.2.2.2.1 t ht x

/-- Vanishing of `coupledPDEResidual` on $[0, T) \times \mathbb{R}$. -/
theorem residual_eq_zero (h : SolvesCoupledFeynmanKacPDE T μ σ f g u v) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) (x : ℝ) : coupledPDEResidual μ σ f u v t x = 0 := h.2.2.2.2.2 t ht x

end SolvesCoupledFeynmanKacPDE

/-- Non-vacuity witness for `SolvesCoupledFeynmanKacPDE`: for any $0 < T$, the affine-in-time
quadratic profile $u(t, x) = (T - t) + x^2$ and $Z$-coupled control $v(t, x) = 2x(1 + x^2)$ solve
the genuinely $(Y, Z)$-coupled PDE with $\mu(t, x, y, z) = z$,
$\sigma(t, x, y, z) = 1 + y - (T - t)$, $g(x) = x^2$, and
$f(t, x, y, z) = 1 - (1 + x^2)^2 - 2xz$. -/
theorem solvesCoupledFeynmanKacPDE_quadratic_witness {T : ℝ} (hT : 0 < T) :
    SolvesCoupledFeynmanKacPDE T
      (fun _ _ _ z ↦ z)
      (fun t _ y _ ↦ 1 + y - (T - t))
      (fun _ x _ z ↦ 1 - (1 + x ^ 2) ^ 2 - 2 * x * z)
      (fun x ↦ x ^ 2)
      (fun t x ↦ (T - t) + x ^ 2)
      (fun _ x ↦ 2 * x * (1 + x ^ 2)) := by
  have hd_space : ∀ t, deriv (fun y : ℝ ↦ (T - t) + y ^ 2) = fun y ↦ 2 * y := by
    intro t; ext y
    have h := (hasDerivAt_const y (T - t)).fun_add (hasDerivAt_pow 2 y)
    rw [h.deriv]; ring
  have hd2_space : ∀ x : ℝ, deriv (fun y : ℝ ↦ 2 * y) x = 2 := by
    intro x
    have h := (hasDerivAt_id' x).const_mul (2 : ℝ)
    rw [h.deriv]; ring
  have hd_time : ∀ t x, HasDerivAt (fun s : ℝ ↦ (T - s) + x ^ 2) (-1) t := by
    intro t x
    have h := ((hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)).fun_add
      (hasDerivAt_const t (x ^ 2))
    convert h using 1; ring
  refine ⟨hT, ?_, fun t _ x ↦ (hd_time t x).differentiableAt, fun x ↦ by ring, ?_, ?_⟩
  · intro t _ x
    exact (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  · intro t _ x
    rw [hd_space t]; ring
  · intro t _ x
    rw [coupledPDEResidual_apply, (hd_time t x).deriv, hd_space t, hd2_space x]
    ring

/-- Pathwise decoupling coincidence for any coupled FBSDE coefficient: whenever
$Y_s(\omega) = u(s, X_s(\omega))$ and $Z_s(\omega) = v(s, X_s(\omega))$, evaluating a coupled
coefficient $c(s, X_s(\omega), Y_s(\omega), Z_s(\omega))$ (such as $\mu$ or $\sigma$) coincides
pathwise with `decoupledCoeff c (u s) (v s) s (X s ω)`. -/
theorem coupledCoeff_eq_decoupledCoeff_of_decoupling {Ω : Type*}
    (c : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (X Y Z : ℝ → Ω → ℝ) {s : ℝ} {ω : Ω}
    (hY : Y s ω = u s (X s ω)) (hZ : Z s ω = v s (X s ω)) :
    c s (X s ω) (Y s ω) (Z s ω) = decoupledCoeff c (u s) (v s) s (X s ω) := by
  rw [hY, hZ, decoupledCoeff_apply]

/-- Pathwise drift and diffusion coincidence between the coupled forward SDE coefficients
$(\mu, \sigma)$ evaluated along $(X, Y, Z)$ and their decoupled counterparts
$(\bar{\mu}^{u_s, v_s}, \bar{\sigma}^{u_s, v_s})$ whenever $Y_s(\omega) = u(s, X_s(\omega))$ and
$Z_s(\omega) = v(s, X_s(\omega))$. -/
theorem coupledDriftDiff_eq_decoupledCoeff {Ω : Type*} (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (X Y Z : ℝ → Ω → ℝ) {s : ℝ} {ω : Ω}
    (hY : Y s ω = u s (X s ω)) (hZ : Z s ω = v s (X s ω)) :
    μ s (X s ω) (Y s ω) (Z s ω) = decoupledCoeff μ (u s) (v s) s (X s ω) ∧
      σ s (X s ω) (Y s ω) (Z s ω) = decoupledCoeff σ (u s) (v s) s (X s ω) :=
  ⟨coupledCoeff_eq_decoupledCoeff_of_decoupling μ u v X Y Z hY hZ,
    coupledCoeff_eq_decoupledCoeff_of_decoupling σ u v X Y Z hY hZ⟩

end FeynmanKacDecoupling

/-! ### 3. Deterministic time partitions and equidistant grids -/

section TimePartitions

/-- Strictly increasing deterministic time partition $0 = t_0 < t_1 < \dots < t_N = T$ with
$N + 1$ grid points in $\mathbb{R}_{\ge 0}$. -/
@[ext]
structure TimePartition (N : ℕ) where
  /-- Grid points $t_0, \dots, t_N \in \mathbb{R}_{\ge 0}$. -/
  pts : Fin (N + 1) → ℝ≥0
  /-- Strict monotonicity $i < j \implies t_i < t_j$ of the grid points. -/
  strictMono : StrictMono pts
  /-- Initial grid point anchored at $t_0 = 0$. -/
  pts_zero : pts 0 = 0

namespace TimePartition

variable {N : ℕ}

/-- Terminal time horizon $T = t_N$ of a `TimePartition`. -/
def horizon (π : TimePartition N) : ℝ≥0 := π.pts (Fin.last N)
lemma horizon_def (π : TimePartition N) : π.horizon = π.pts (Fin.last N) := rfl
@[simp, grind =]
theorem horizon_apply (π : TimePartition N) : π.horizon = π.pts (Fin.last N) := rfl

/-- When $0 < N$, the terminal horizon $T = t_N$ of any `TimePartition N` is strictly positive. -/
theorem horizon_pos (hN : 0 < N) (π : TimePartition N) : 0 < π.horizon := by
  rw [horizon_apply, ← π.pts_zero]
  exact π.strictMono (Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff, hN.ne']))

/-- Real time-step increment $\Delta t_n = t_{n+1} - t_n$ at index $n \in \{0, \dots, N - 1\}$. -/
def dt (π : TimePartition N) (n : Fin N) : ℝ :=
  (π.pts n.succ : ℝ) - π.pts n.castSucc
lemma dt_def (π : TimePartition N) :
    π.dt = fun n ↦ (π.pts n.succ : ℝ) - π.pts n.castSucc := rfl
@[simp, grind =]
theorem dt_apply (π : TimePartition N) (n : Fin N) :
    π.dt n = (π.pts n.succ : ℝ) - π.pts n.castSucc := rfl

/-- Nonnegative time-step increment $\Delta t_n \in \mathbb{R}_{\ge 0}$. -/
def toNNRealDt (π : TimePartition N) (n : Fin N) : ℝ≥0 :=
  π.pts n.succ - π.pts n.castSucc
lemma toNNRealDt_def (π : TimePartition N) :
    π.toNNRealDt = fun n ↦ π.pts n.succ - π.pts n.castSucc := rfl
@[simp, grind =]
theorem toNNRealDt_apply (π : TimePartition N) (n : Fin N) :
    π.toNNRealDt n = π.pts n.succ - π.pts n.castSucc := rfl

/-- Coercing `TimePartition.toNNRealDt` to $\mathbb{R}$ recovers `TimePartition.dt`. -/
@[grind =]
theorem coe_toNNRealDt (π : TimePartition N) (n : Fin N) :
    (π.toNNRealDt n : ℝ) = π.dt n := by
  rw [toNNRealDt_apply, dt_apply,
    NNReal.coe_sub (π.strictMono.monotone (Fin.castSucc_le_succ n))]

/-- Every step size $\Delta t_n$ of a `TimePartition` is strictly positive. -/
theorem dt_pos (π : TimePartition N) (n : Fin N) : 0 < π.dt n := by
  rw [dt_apply, sub_pos, NNReal.coe_lt_coe]
  exact π.strictMono Fin.castSucc_lt_succ

/-- Every step size $\Delta t_n$ of a `TimePartition` is nonnegative. -/
theorem dt_nonneg (π : TimePartition N) (n : Fin N) : 0 ≤ π.dt n := (π.dt_pos n).le

/-- Every step size $\Delta t_n$ of a `TimePartition` is nonzero. -/
theorem dt_ne_zero (π : TimePartition N) (n : Fin N) : π.dt n ≠ 0 := (π.dt_pos n).ne'

private lemma sum_fin_sub_telescope :
    ∀ {m : ℕ} (g : Fin (m + 1) → ℝ), ∑ n : Fin m, (g n.succ - g n.castSucc) = g (Fin.last m) - g 0
  | 0, g => by simp
  | k + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_sub_telescope (fun i : Fin (k + 1) ↦ g i.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih
      rw [ih]
      simp only [Fin.succ_last]
      ring

/-- Telescoping sum of step sizes: $\sum_{n=0}^{N-1} \Delta t_n = T$. -/
theorem sum_dt (π : TimePartition N) : ∑ n : Fin N, π.dt n = (π.horizon : ℝ) := by
  simp_rw [dt_apply]
  rw [sum_fin_sub_telescope (fun i : Fin (N + 1) ↦ (π.pts i : ℝ)), π.pts_zero, NNReal.coe_zero,
    sub_zero, horizon_apply]

/-- Mesh norm $|\pi| = \max_{0 \le n < N} \Delta t_n$ of a nonempty `TimePartition N` ($0 < N$). -/
def mesh (hN : 0 < N) (π : TimePartition N) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) π.dt
lemma mesh_def (hN : 0 < N) (π : TimePartition N) :
    π.mesh hN = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) π.dt := rfl

/-- Every step size $\Delta t_n$ is bounded above by `π.mesh hN`. -/
theorem dt_le_mesh (hN : 0 < N) (π : TimePartition N) (n : Fin N) :
    π.dt n ≤ π.mesh hN :=
  Finset.le_sup' π.dt (Finset.mem_univ n)

/-- Upper-bound characterization of `TimePartition.mesh`. -/
@[simp, grind =]
theorem mesh_le_iff (hN : 0 < N) (π : TimePartition N) {c : ℝ} :
    π.mesh hN ≤ c ↔ ∀ n : Fin N, π.dt n ≤ c := by
  rw [mesh_def, Finset.sup'_le_iff]
  exact ⟨fun h n ↦ h n (Finset.mem_univ n), fun h n _ ↦ h n⟩

/-- Strict positivity $0 < |\pi|$ of the mesh of a nonempty `TimePartition`. -/
theorem mesh_pos (hN : 0 < N) (π : TimePartition N) : 0 < π.mesh hN :=
  (π.dt_pos ⟨0, hN⟩).trans_le (π.dt_le_mesh hN ⟨0, hN⟩)

/-- Natural-number extension $\tau : \mathbb{N} \to \mathbb{R}_{\ge 0}$ clamping indices beyond $N$
to $t_N$, compatible with `eulerMaruyamaGrid` and `milsteinGrid`. -/
def extendNat (π : TimePartition N) (k : ℕ) : ℝ≥0 :=
  if hk : k ≤ N then π.pts ⟨k, Nat.lt_succ_of_le hk⟩ else π.horizon
lemma extendNat_def (π : TimePartition N) :
    π.extendNat = fun k ↦ if hk : k ≤ N then π.pts ⟨k, Nat.lt_succ_of_le hk⟩ else π.horizon := rfl
@[simp, grind =]
theorem extendNat_val (π : TimePartition N) (i : Fin (N + 1)) :
    π.extendNat i.1 = π.pts i := by
  simp [extendNat_def, Nat.le_of_lt_succ i.2]

/-- Monotonicity of `TimePartition.extendNat` on $\{0, \dots, N\}$. -/
theorem monotoneOn_extendNat (π : TimePartition N) : MonotoneOn π.extendNat (Set.Iic N) := by
  intro i hi j hj hij
  have hi' : i ≤ N := hi
  have hj' : j ≤ N := hj
  simp only [extendNat_def, hi', hj', ↓reduceDIte]
  exact π.strictMono.monotone (Fin.mk_le_mk.mpr hij)

end TimePartition

/-- Equidistant time partition $t_i = i T / N$ on $[0, T]$ with $0 < T$ and $0 < N$. -/
noncomputable def equidistantTimePartition (T : ℝ≥0) (N : ℕ) (hT : 0 < T) (hN : 0 < N) :
    TimePartition N where
  pts i := ((i.1 : ℝ≥0) * T) / (N : ℝ≥0)
  strictMono := by
    intro i j hij
    have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
    have hij_cast : (i.1 : ℝ≥0) < (j.1 : ℝ≥0) := Nat.cast_lt.mpr hij
    simpa only [div_eq_mul_inv] using
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hij_cast hT) (inv_pos.mpr hN_pos)
  pts_zero := by simp

@[simp, grind =]
theorem equidistantTimePartition_pts (T : ℝ≥0) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (i : Fin (N + 1)) :
    (equidistantTimePartition T N hT hN).pts i = ((i.1 : ℝ≥0) * T) / (N : ℝ≥0) := rfl

/-- Terminal horizon of `equidistantTimePartition` equals $T$. -/
@[grind =]
theorem equidistantTimePartition_horizon (T : ℝ≥0) (N : ℕ) (hT : 0 < T) (hN : 0 < N) :
    (equidistantTimePartition T N hT hN).horizon = T := by
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [TimePartition.horizon_apply, equidistantTimePartition_pts, Fin.val_last,
    mul_div_cancel_left₀ T hN0]

/-- Every step size of `equidistantTimePartition` equals $T / N$. -/
@[grind =]
theorem equidistantTimePartition_dt (T : ℝ≥0) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (n : Fin N) :
    (equidistantTimePartition T N hT hN).dt n = (T : ℝ) / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [TimePartition.dt_apply, equidistantTimePartition_pts, equidistantTimePartition_pts]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Fin.val_succ, Fin.val_castSucc]
  push_cast
  field_simp [hN0]
  ring

/-- The mesh norm of `equidistantTimePartition` equals $T / N$. -/
@[simp, grind =]
theorem equidistantTimePartition_mesh (T : ℝ≥0) (N : ℕ) (hT : 0 < T) (hN : 0 < N) :
    (equidistantTimePartition T N hT hN).mesh hN = (T : ℝ) / N := by
  apply le_antisymm
  · rw [TimePartition.mesh_le_iff]
    intro n
    rw [equidistantTimePartition_dt]
  · have h := (equidistantTimePartition T N hT hN).dt_le_mesh hN ⟨0, hN⟩
    rwa [equidistantTimePartition_dt] at h

end TimePartitions

/-! ### 4. General second-order Itô–Taylor forward discretizations -/

section ForwardDiscretizations

/-- General second-order Itô–Taylor forward transition map
$x + m\,\Delta t + s\,\Delta w + \kappa\,(\Delta w)^2$. -/
def secondOrderTaylorStep (m s κ x dt dw : ℝ) : ℝ :=
  x + m * dt + s * dw + κ * dw ^ 2
lemma secondOrderTaylorStep_def :
    secondOrderTaylorStep = fun m s κ x dt dw ↦ x + m * dt + s * dw + κ * dw ^ 2 := rfl
@[simp, grind =]
theorem secondOrderTaylorStep_apply (m s κ x dt dw : ℝ) :
    secondOrderTaylorStep m s κ x dt dw = x + m * dt + s * dw + κ * dw ^ 2 := rfl

/-- Decoupled Euler–Maruyama drift coefficient
$\bar{m}^{\varphi, \zeta}(t, x) = \bar{\mu}^{\varphi, \zeta}(t, x)$. -/
def eulerDecoupledDrift (μ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  decoupledCoeff μ φ ζ t x
lemma eulerDecoupledDrift_def (μ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    eulerDecoupledDrift μ φ ζ = decoupledCoeff μ φ ζ := rfl
@[simp, grind =]
theorem eulerDecoupledDrift_apply (μ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    eulerDecoupledDrift μ φ ζ t x = decoupledCoeff μ φ ζ t x := rfl

/-- Decoupled Euler–Maruyama diffusion coefficient
$\bar{s}^{\varphi, \zeta}(t, x) = \bar{\sigma}^{\varphi, \zeta}(t, x)$. -/
def eulerDecoupledDiff (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  decoupledCoeff σ φ ζ t x
lemma eulerDecoupledDiff_def (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    eulerDecoupledDiff σ φ ζ = decoupledCoeff σ φ ζ := rfl
@[simp, grind =]
theorem eulerDecoupledDiff_apply (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    eulerDecoupledDiff σ φ ζ t x = decoupledCoeff σ φ ζ t x := rfl

/-- Decoupled Euler–Maruyama quadratic coefficient $\bar{\kappa}^{\varphi, \zeta}(t, x) = 0$. -/
def eulerDecoupledQuad : ℝ → ℝ → ℝ := fun _ _ ↦ 0
lemma eulerDecoupledQuad_def : eulerDecoupledQuad = fun _ _ ↦ 0 := rfl
@[simp, grind =]
theorem eulerDecoupledQuad_apply (t x : ℝ) : eulerDecoupledQuad t x = 0 := rfl

/-- One-step decoupled Euler–Maruyama forward transition instantiated via
`secondOrderTaylorStep`. -/
def eulerDecoupledStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x dt dw : ℝ) : ℝ :=
  secondOrderTaylorStep (eulerDecoupledDrift μ φ ζ t x) (eulerDecoupledDiff σ φ ζ t x)
    (eulerDecoupledQuad t x) x dt dw
lemma eulerDecoupledStep_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    eulerDecoupledStep μ σ φ ζ = fun t x dt dw ↦
      secondOrderTaylorStep (eulerDecoupledDrift μ φ ζ t x) (eulerDecoupledDiff σ φ ζ t x)
        (eulerDecoupledQuad t x) x dt dw := rfl
@[simp, grind =]
theorem eulerDecoupledStep_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) :
    eulerDecoupledStep μ σ φ ζ t x dt dw =
      secondOrderTaylorStep (eulerDecoupledDrift μ φ ζ t x) (eulerDecoupledDiff σ φ ζ t x)
        (eulerDecoupledQuad t x) x dt dw := rfl

/-- Exact bridge from `eulerDecoupledStep` to `ProbabilityTheory.eulerMaruyamaStep`. -/
theorem eulerDecoupledStep_eq_eulerMaruyamaStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) :
    eulerDecoupledStep μ σ φ ζ t x dt dw =
      eulerMaruyamaStep (decoupledCoeff μ φ ζ t) (decoupledCoeff σ φ ζ t) x dt dw := by
  rw [eulerDecoupledStep_apply, secondOrderTaylorStep_apply, eulerDecoupledDrift_apply,
    eulerDecoupledDiff_apply, eulerDecoupledQuad_apply, eulerMaruyamaStep_apply]
  ring

/-- Decoupled Milstein quadratic coefficient
$\bar{\kappa}^{\varphi, \zeta}(t, x) = \frac{1}{2}\bar{\sigma}^{\varphi, \zeta}(t, x)\,
\partial_x \bar{\sigma}^{\varphi, \zeta}(t, x)$. -/
noncomputable def milsteinDecoupledQuad (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2
lemma milsteinDecoupledQuad_def (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    milsteinDecoupledQuad σ φ ζ =
      fun t x ↦ decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 := rfl
@[simp, grind =]
theorem milsteinDecoupledQuad_apply (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    milsteinDecoupledQuad σ φ ζ t x =
      decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 := rfl

/-- Decoupled Milstein drift coefficient
$\bar{m}^{\varphi, \zeta}(t, x) = \bar{\mu}^{\varphi, \zeta}(t, x) -
\bar{\kappa}^{\varphi, \zeta}(t, x)$. -/
noncomputable def milsteinDecoupledDrift (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  decoupledCoeff μ φ ζ t x - milsteinDecoupledQuad σ φ ζ t x
lemma milsteinDecoupledDrift_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    milsteinDecoupledDrift μ σ φ ζ =
      fun t x ↦ decoupledCoeff μ φ ζ t x - milsteinDecoupledQuad σ φ ζ t x := rfl
@[simp, grind =]
theorem milsteinDecoupledDrift_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    milsteinDecoupledDrift μ σ φ ζ t x =
      decoupledCoeff μ φ ζ t x - milsteinDecoupledQuad σ φ ζ t x := rfl

/-- Decoupled Milstein linear diffusion coefficient
$\bar{s}^{\varphi, \zeta}(t, x) = \bar{\sigma}^{\varphi, \zeta}(t, x)$. -/
def milsteinDecoupledDiff (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  decoupledCoeff σ φ ζ t x
lemma milsteinDecoupledDiff_def (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    milsteinDecoupledDiff σ φ ζ = decoupledCoeff σ φ ζ := rfl
@[simp, grind =]
theorem milsteinDecoupledDiff_apply (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    milsteinDecoupledDiff σ φ ζ t x = decoupledCoeff σ φ ζ t x := rfl

/-- One-step decoupled Milstein forward transition instantiated via `secondOrderTaylorStep`. -/
noncomputable def milsteinDecoupledStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) : ℝ :=
  secondOrderTaylorStep (milsteinDecoupledDrift μ σ φ ζ t x) (milsteinDecoupledDiff σ φ ζ t x)
    (milsteinDecoupledQuad σ φ ζ t x) x dt dw
lemma milsteinDecoupledStep_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    milsteinDecoupledStep μ σ φ ζ = fun t x dt dw ↦
      secondOrderTaylorStep (milsteinDecoupledDrift μ σ φ ζ t x) (milsteinDecoupledDiff σ φ ζ t x)
        (milsteinDecoupledQuad σ φ ζ t x) x dt dw := rfl
@[simp, grind =]
theorem milsteinDecoupledStep_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) :
    milsteinDecoupledStep μ σ φ ζ t x dt dw =
      secondOrderTaylorStep (milsteinDecoupledDrift μ σ φ ζ t x) (milsteinDecoupledDiff σ φ ζ t x)
        (milsteinDecoupledQuad σ φ ζ t x) x dt dw := rfl

/-- Exact bridge from `milsteinDecoupledStep` to `ProbabilityTheory.milsteinStep` (splitting
$\kappa\,(\Delta w)^2 - \kappa\,\Delta t$ into `doubleItoIncrement`). -/
theorem milsteinDecoupledStep_eq_milsteinStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) :
    milsteinDecoupledStep μ σ φ ζ t x dt dw =
      milsteinStep (decoupledCoeff μ φ ζ t) (decoupledCoeff σ φ ζ t)
        (deriv (decoupledCoeff σ φ ζ t)) x dt dw := by
  rw [milsteinDecoupledStep_apply, secondOrderTaylorStep_apply, milsteinDecoupledDrift_apply,
    milsteinDecoupledDiff_apply, milsteinDecoupledQuad_apply, milsteinStep_apply,
    eulerMaruyamaStep_apply, doubleItoIncrement_apply]
  ring

/-- Chain-rule expansion of `milsteinDecoupledQuad` exhibiting the explicit dependence on
$\partial_x \varphi(x)$ and $\partial_x \zeta(x)$. -/
theorem milsteinDecoupledQuad_eq_chain_rule {σ : ℝ → ℝ → ℝ → ℝ → ℝ} {φ ζ : ℝ → ℝ} {t x : ℝ}
    (hσ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ t p.1 p.2.1 p.2.2) (x, φ x, ζ x))
    (hφ : DifferentiableAt ℝ φ x) (hζ : DifferentiableAt ℝ ζ x) :
    milsteinDecoupledQuad σ φ ζ t x =
      σ t x (φ x) (ζ x) *
        (deriv (fun x' ↦ σ t x' (φ x) (ζ x)) x +
          deriv (fun y' ↦ σ t x y' (ζ x)) (φ x) * deriv φ x +
          deriv (fun z' ↦ σ t x (φ x) z') (ζ x) * deriv ζ x) / 2 := by
  rw [milsteinDecoupledQuad_apply, decoupledCoeff_apply, deriv_decoupledCoeff hσ hφ hζ]

/-- Simplified order 2.0 weak Taylor drift coefficient $\bar{m}^{\varphi, \zeta}(t, x)$ over step
size $\Delta t$. -/
noncomputable def weakTaylorOrderTwoDrift (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt : ℝ) : ℝ :=
  decoupledCoeff μ φ ζ t x - decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 +
    (deriv (fun s ↦ decoupledCoeff μ φ ζ s x) t +
      decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff μ φ ζ t) x +
      deriv (deriv (decoupledCoeff μ φ ζ t)) x * (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2
lemma weakTaylorOrderTwoDrift_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    weakTaylorOrderTwoDrift μ σ φ ζ = fun t x dt ↦
      decoupledCoeff μ φ ζ t x -
        decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 +
        (deriv (fun s ↦ decoupledCoeff μ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff μ φ ζ t) x +
          deriv (deriv (decoupledCoeff μ φ ζ t)) x *
            (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2 := rfl
@[simp, grind =]
theorem weakTaylorOrderTwoDrift_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt : ℝ) :
    weakTaylorOrderTwoDrift μ σ φ ζ t x dt =
      decoupledCoeff μ φ ζ t x -
        decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 +
        (deriv (fun s ↦ decoupledCoeff μ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff μ φ ζ t) x +
          deriv (deriv (decoupledCoeff μ φ ζ t)) x *
            (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2 := rfl

/-- Simplified order 2.0 weak Taylor linear diffusion coefficient $\bar{s}^{\varphi, \zeta}(t, x)$
over step size $\Delta t$. -/
noncomputable def weakTaylorOrderTwoDiff (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt : ℝ) : ℝ :=
  decoupledCoeff σ φ ζ t x +
    (deriv (decoupledCoeff μ φ ζ t) x * decoupledCoeff σ φ ζ t x +
      deriv (fun s ↦ decoupledCoeff σ φ ζ s x) t +
      decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x +
      deriv (deriv (decoupledCoeff σ φ ζ t)) x * (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2
lemma weakTaylorOrderTwoDiff_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    weakTaylorOrderTwoDiff μ σ φ ζ = fun t x dt ↦
      decoupledCoeff σ φ ζ t x +
        (deriv (decoupledCoeff μ φ ζ t) x * decoupledCoeff σ φ ζ t x +
          deriv (fun s ↦ decoupledCoeff σ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x +
          deriv (deriv (decoupledCoeff σ φ ζ t)) x *
            (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2 := rfl
@[simp, grind =]
theorem weakTaylorOrderTwoDiff_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt : ℝ) :
    weakTaylorOrderTwoDiff μ σ φ ζ t x dt =
      decoupledCoeff σ φ ζ t x +
        (deriv (decoupledCoeff μ φ ζ t) x * decoupledCoeff σ φ ζ t x +
          deriv (fun s ↦ decoupledCoeff σ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x +
          deriv (deriv (decoupledCoeff σ φ ζ t)) x *
            (decoupledCoeff σ φ ζ t x) ^ 2 / 2) * dt / 2 := rfl

/-- Simplified order 2.0 weak Taylor quadratic diffusion coefficient
$\bar{\kappa}^{\varphi, \zeta}(t, x) = \frac{1}{2}\bar{\sigma}^{\varphi, \zeta}(t, x)\,
\partial_x \bar{\sigma}^{\varphi, \zeta}(t, x)$. -/
noncomputable def weakTaylorOrderTwoQuad (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2
lemma weakTaylorOrderTwoQuad_def (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    weakTaylorOrderTwoQuad σ φ ζ =
      fun t x ↦ decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 := rfl
@[simp, grind =]
theorem weakTaylorOrderTwoQuad_apply (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) (t x : ℝ) :
    weakTaylorOrderTwoQuad σ φ ζ t x =
      decoupledCoeff σ φ ζ t x * deriv (decoupledCoeff σ φ ζ t) x / 2 := rfl

/-- The quadratic diffusion coefficient of the simplified order 2.0 weak Taylor scheme coincides
with `milsteinDecoupledQuad`. -/
theorem weakTaylorOrderTwoQuad_eq_milsteinDecoupledQuad (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x : ℝ) :
    weakTaylorOrderTwoQuad σ φ ζ t x = milsteinDecoupledQuad σ φ ζ t x := rfl

/-- One-step simplified order 2.0 weak Taylor forward transition map instantiated via
`secondOrderTaylorStep`. -/
noncomputable def weakTaylorOrderTwoStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) : ℝ :=
  secondOrderTaylorStep (weakTaylorOrderTwoDrift μ σ φ ζ t x dt)
    (weakTaylorOrderTwoDiff μ σ φ ζ t x dt) (weakTaylorOrderTwoQuad σ φ ζ t x) x dt dw
lemma weakTaylorOrderTwoStep_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ) :
    weakTaylorOrderTwoStep μ σ φ ζ = fun t x dt dw ↦
      secondOrderTaylorStep (weakTaylorOrderTwoDrift μ σ φ ζ t x dt)
        (weakTaylorOrderTwoDiff μ σ φ ζ t x dt) (weakTaylorOrderTwoQuad σ φ ζ t x) x dt dw := rfl
@[simp, grind =]
theorem weakTaylorOrderTwoStep_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x dt dw : ℝ) :
    weakTaylorOrderTwoStep μ σ φ ζ t x dt dw =
      secondOrderTaylorStep (weakTaylorOrderTwoDrift μ σ φ ζ t x dt)
        (weakTaylorOrderTwoDiff μ σ φ ζ t x dt) (weakTaylorOrderTwoQuad σ φ ζ t x) x dt dw := rfl

private lemma memLp_sq_gaussianReal_zero (v : ℝ≥0) :
    MemLp (fun w : ℝ ↦ w ^ 2) 2 (gaussianReal 0 v) := by
  have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top
  have hm := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v) 4 ENNReal.ofNat_ne_top
  simpa [hdiv, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm.norm_rpow_div 2

private lemma integral_cube_gaussianReal_zero (v : ℝ≥0) :
    ∫ w, w ^ 3 ∂gaussianReal 0 v = 0 := by
  have hsym : ∫ w, w ^ 3 ∂gaussianReal 0 v = -∫ w, w ^ 3 ∂gaussianReal 0 v := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [show ∀ w : ℝ, (-w) ^ 3 = -(w ^ 3) from fun w ↦ by ring, integral_neg]
  linarith

private lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ w, w ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa using integral_sub_pow_four_gaussianReal 0 v

/-- Exact Gaussian first moment of the increment
`secondOrderTaylorStep m s κ x dt ΔW - x` under $\Delta W \sim \mathcal{N}(0, \Delta t)$:
$\mathbb{E}[\Delta X] = (m + \kappa)\,\Delta t$. -/
theorem integral_sub_secondOrderTaylorStep_gaussianReal (m s κ x : ℝ) (dt : ℝ≥0) :
    ∫ w, (secondOrderTaylorStep m s κ x (dt : ℝ) w - x) ∂gaussianReal 0 dt =
      (m + κ) * (dt : ℝ) := by
  have h1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := dt) 2 ENNReal.ofNat_ne_top).integrable one_le_two
  have h2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 dt) :=
    (memLp_sq_gaussianReal_zero dt).integrable one_le_two
  simp_rw [show ∀ w : ℝ, secondOrderTaylorStep m s κ x (dt : ℝ) w - x =
      (m * (dt : ℝ) + s * w) + κ * w ^ 2 from fun w ↦ by
    rw [secondOrderTaylorStep_apply]; ring]
  rw [integral_add (f := fun w ↦ m * (dt : ℝ) + s * w) (g := fun w ↦ κ * w ^ 2)
      ((integrable_const _).add (h1.const_mul s)) (h2.const_mul κ),
    integral_add (f := fun _ ↦ m * (dt : ℝ)) (g := fun w ↦ s * w)
      (integrable_const _) (h1.const_mul s),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
    integral_const_mul, integral_sq_gaussianReal]
  ring

/-- Exact Gaussian expectation of `secondOrderTaylorStep m s κ x dt ΔW` under
$\Delta W \sim \mathcal{N}(0, \Delta t)$. -/
theorem integral_secondOrderTaylorStep_gaussianReal (m s κ x : ℝ) (dt : ℝ≥0) :
    ∫ w, secondOrderTaylorStep m s κ x (dt : ℝ) w ∂gaussianReal 0 dt =
      x + (m + κ) * (dt : ℝ) := by
  have h1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := dt) 2 ENNReal.ofNat_ne_top).integrable one_le_two
  have hsub : Integrable (fun w : ℝ ↦ secondOrderTaylorStep m s κ x (dt : ℝ) w - x)
      (gaussianReal 0 dt) := by
    simp_rw [show ∀ w : ℝ, secondOrderTaylorStep m s κ x (dt : ℝ) w - x =
        (m * (dt : ℝ) + s * w) + κ * w ^ 2 from fun w ↦ by
      rw [secondOrderTaylorStep_apply]; ring]
    exact ((integrable_const _).add (h1.const_mul s)).add
      (((memLp_sq_gaussianReal_zero dt).integrable one_le_two).const_mul κ)
  calc
    ∫ w, secondOrderTaylorStep m s κ x (dt : ℝ) w ∂gaussianReal 0 dt
        = ∫ w, (x + (secondOrderTaylorStep m s κ x (dt : ℝ) w - x)) ∂gaussianReal 0 dt := by
          congr with w; ring
    _ = x + (m + κ) * (dt : ℝ) := by
          rw [integral_add (f := fun _ ↦ x) (integrable_const x) hsub, integral_const,
            probReal_univ, one_smul, integral_sub_secondOrderTaylorStep_gaussianReal]

/-- Exact Gaussian second moment of the increment
`secondOrderTaylorStep m s κ x dt ΔW - x` under $\Delta W \sim \mathcal{N}(0, \Delta t)$:
$\mathbb{E}[(\Delta X)^2] = s^2\,\Delta t + ((m + \kappa)^2 + 2\kappa^2)\,(\Delta t)^2$. -/
theorem integral_sub_sq_secondOrderTaylorStep_gaussianReal (m s κ x : ℝ) (dt : ℝ≥0) :
    ∫ w, (secondOrderTaylorStep m s κ x (dt : ℝ) w - x) ^ 2 ∂gaussianReal 0 dt =
      s ^ 2 * (dt : ℝ) + ((m + κ) ^ 2 + 2 * κ ^ 2) * (dt : ℝ) ^ 2 := by
  have hlp1 : MemLp (fun w : ℝ ↦ w) 2 (gaussianReal 0 dt) :=
    memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := dt) 2 ENNReal.ofNat_ne_top
  have hlp2 := memLp_sq_gaussianReal_zero dt
  have h1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 dt) := hlp1.integrable one_le_two
  have h2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 dt) := hlp2.integrable one_le_two
  have h3 : Integrable (fun w : ℝ ↦ w ^ 3) (gaussianReal 0 dt) :=
    (hlp1.integrable_mul hlp2).congr (Eventually.of_forall fun w ↦ by dsimp; ring)
  have h4 : Integrable (fun w : ℝ ↦ w ^ 4) (gaussianReal 0 dt) :=
    hlp2.integrable_sq.congr (Eventually.of_forall fun w ↦ by dsimp; ring)
  let c₀ : ℝ := m ^ 2 * (dt : ℝ) ^ 2
  let c₁ : ℝ := 2 * m * s * (dt : ℝ)
  let c₂ : ℝ := s ^ 2 + 2 * m * κ * (dt : ℝ)
  let c₃ : ℝ := 2 * s * κ
  let c₄ : ℝ := κ ^ 2
  simp_rw [show ∀ w : ℝ, (secondOrderTaylorStep m s κ x (dt : ℝ) w - x) ^ 2 =
      (((c₀ + c₁ * w) + c₂ * w ^ 2) + c₃ * w ^ 3) + c₄ * w ^ 4 from fun w ↦ by
    rw [secondOrderTaylorStep_apply]; dsimp [c₀, c₁, c₂, c₃, c₄]; ring]
  have hi01 : Integrable (fun w : ℝ ↦ c₀ + c₁ * w) (gaussianReal 0 dt) :=
    (integrable_const c₀).add (h1.const_mul c₁)
  have hi02 : Integrable (fun w : ℝ ↦ (c₀ + c₁ * w) + c₂ * w ^ 2) (gaussianReal 0 dt) :=
    hi01.add (h2.const_mul c₂)
  have hi03 : Integrable (fun w : ℝ ↦ ((c₀ + c₁ * w) + c₂ * w ^ 2) + c₃ * w ^ 3)
      (gaussianReal 0 dt) := hi02.add (h3.const_mul c₃)
  rw [integral_add (f := fun w ↦ ((c₀ + c₁ * w) + c₂ * w ^ 2) + c₃ * w ^ 3)
      (g := fun w ↦ c₄ * w ^ 4) hi03 (h4.const_mul c₄),
    integral_add (f := fun w ↦ (c₀ + c₁ * w) + c₂ * w ^ 2) (g := fun w ↦ c₃ * w ^ 3)
      hi02 (h3.const_mul c₃),
    integral_add (f := fun w ↦ c₀ + c₁ * w) (g := fun w ↦ c₂ * w ^ 2) hi01 (h2.const_mul c₂),
    integral_add (f := fun _ ↦ c₀) (g := fun w ↦ c₁ * w) (integrable_const c₀) (h1.const_mul c₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
    integral_const_mul, integral_sq_gaussianReal, integral_const_mul,
    integral_cube_gaussianReal_zero, integral_const_mul, integral_pow_four_gaussianReal_zero]
  dsimp [c₀, c₁, c₂, c₃, c₄]
  ring

/-- Conditional first moment of `secondOrderTaylorStep` given $\mathcal{F}_{t_1}$ over a filtered
real pre-Brownian motion (`IsFilteredPreBrownianReal`) for $t_1 \le t_2$. -/
theorem condExp_sub_secondOrderTaylorStep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {t₁ t₂ : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (ht : t₁ ≤ t₂) (m s κ x : ℝ) :
    P[fun ω ↦ secondOrderTaylorStep m s κ x ((t₂ : ℝ) - t₁) (W t₂ ω - W t₁ ω) - x | ℱ t₁]
      =ᵐ[P] fun _ ↦ (m + κ) * ((t₂ : ℝ) - t₁) := by
  let dt : ℝ≥0 := t₂ - t₁
  have hdt : (dt : ℝ) = (t₂ : ℝ) - t₁ := NNReal.coe_sub ht
  let g : ℝ → ℝ := fun w ↦ secondOrderTaylorStep m s κ x (dt : ℝ) w - x
  have hsm : StronglyMeasurable g := by
    dsimp [g, secondOrderTaylorStep]; fun_prop
  have hcond := hW.condExp_comp_sub_eq_integral ht hsm
  have hint : ∫ ω, g (W t₂ ω - W t₁ ω) ∂P = (m + κ) * (dt : ℝ) := by
    calc
      ∫ ω, g (W t₂ ω - W t₁ ω) ∂P = ∫ w, g w ∂gaussianReal 0 dt := by
        simpa only [Function.comp_apply, Pi.sub_apply, dt] using
          (hW.hasLaw_sub_of_le ht).integral_comp (f := g) hsm.aestronglyMeasurable
      _ = (m + κ) * (dt : ℝ) := integral_sub_secondOrderTaylorStep_gaussianReal m s κ x dt
  simpa only [g, hdt] using hcond.trans (Eventually.of_forall fun _ ↦ hint)

/-- Conditional second moment of `secondOrderTaylorStep` given $\mathcal{F}_{t_1}$ over a filtered
real pre-Brownian motion (`IsFilteredPreBrownianReal`) for $t_1 \le t_2$. -/
theorem condExp_sub_sq_secondOrderTaylorStep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {t₁ t₂ : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (ht : t₁ ≤ t₂) (m s κ x : ℝ) :
    P[fun ω ↦ (secondOrderTaylorStep m s κ x ((t₂ : ℝ) - t₁) (W t₂ ω - W t₁ ω) - x) ^ 2 | ℱ t₁]
      =ᵐ[P] fun _ ↦
        s ^ 2 * ((t₂ : ℝ) - t₁) + ((m + κ) ^ 2 + 2 * κ ^ 2) * ((t₂ : ℝ) - t₁) ^ 2 := by
  let dt : ℝ≥0 := t₂ - t₁
  have hdt : (dt : ℝ) = (t₂ : ℝ) - t₁ := NNReal.coe_sub ht
  let g : ℝ → ℝ := fun w ↦ (secondOrderTaylorStep m s κ x (dt : ℝ) w - x) ^ 2
  have hsm : StronglyMeasurable g := by
    dsimp [g, secondOrderTaylorStep]; fun_prop
  have hcond := hW.condExp_comp_sub_eq_integral ht hsm
  have hint : ∫ ω, g (W t₂ ω - W t₁ ω) ∂P =
      s ^ 2 * (dt : ℝ) + ((m + κ) ^ 2 + 2 * κ ^ 2) * (dt : ℝ) ^ 2 := by
    calc
      ∫ ω, g (W t₂ ω - W t₁ ω) ∂P = ∫ w, g w ∂gaussianReal 0 dt := by
        simpa only [Function.comp_apply, Pi.sub_apply, dt] using
          (hW.hasLaw_sub_of_le ht).integral_comp (f := g) hsm.aestronglyMeasurable
      _ = s ^ 2 * (dt : ℝ) + ((m + κ) ^ 2 + 2 * κ ^ 2) * (dt : ℝ) ^ 2 :=
        integral_sub_sq_secondOrderTaylorStep_gaussianReal m s κ x dt
  simpa only [g, hdt] using hcond.trans (Eventually.of_forall fun _ ↦ hint)

/-- Space-time Itô–Kolmogorov operator
$(L^0_{\mu, \sigma, \varphi, \zeta} p)(t, y) = \partial_t p(t, y) +
\bar{\mu}^{\varphi, \zeta}(t, y)\,\partial_y p(t, y) +
\frac{1}{2}(\bar{\sigma}^{\varphi, \zeta}(t, y))^2\,\partial_{yy}^2 p(t, y)$ governing the
continuous Itô–Taylor weak expansion. -/
noncomputable def decoupledItoSpaceTimeOp (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  deriv (fun s ↦ p s y) t +
    itoGenerator (decoupledCoeff μ φ ζ t) (decoupledCoeff σ φ ζ t) (p t) y
lemma decoupledItoSpaceTimeOp_def (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) :
    decoupledItoSpaceTimeOp μ σ φ ζ p = fun t y ↦
      deriv (fun s ↦ p s y) t +
        itoGenerator (decoupledCoeff μ φ ζ t) (decoupledCoeff σ φ ζ t) (p t) y := rfl
@[simp, grind =]
theorem decoupledItoSpaceTimeOp_apply (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (t y : ℝ) :
    decoupledItoSpaceTimeOp μ σ φ ζ p t y =
      deriv (fun s ↦ p s y) t +
        itoGenerator (decoupledCoeff μ φ ζ t) (decoupledCoeff σ φ ζ t) (p t) y := rfl

/-- Exact local order-2.0 first-moment matching for `weakTaylorOrderTwoStep`: under
$\Delta W \sim \mathcal{N}(0, \Delta t)$, the first moment of
`weakTaylorOrderTwoStep μ σ φ ζ t x dt ΔW - x` matches the second-order continuous Itô–Taylor
expansion $(L^0 p_1)(t, x)\,\Delta t + \frac{(\Delta t)^2}{2}((L^0)^2 p_1)(t, x)$ of
$p_1(s, y) = y - x$ identically (with zero $O((\Delta t)^3)$ remainder). -/
theorem integral_sub_weakTaylorOrderTwoStep (μ σ : ℝ → ℝ → ℝ → ℝ → ℝ) (φ ζ : ℝ → ℝ)
    (t x : ℝ) (dt : ℝ≥0) :
    (∫ w, (weakTaylorOrderTwoStep μ σ φ ζ t x (dt : ℝ) w - x) ∂gaussianReal 0 dt =
      decoupledCoeff μ φ ζ t x * (dt : ℝ) +
        (deriv (fun s ↦ decoupledCoeff μ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff μ φ ζ t) x +
          deriv (deriv (decoupledCoeff μ φ ζ t)) x * (decoupledCoeff σ φ ζ t x) ^ 2 / 2) *
          (dt : ℝ) ^ 2 / 2) ∧
    (∫ w, (weakTaylorOrderTwoStep μ σ φ ζ t x (dt : ℝ) w - x) ∂gaussianReal 0 dt =
      decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ y - x) t x * (dt : ℝ) +
        decoupledItoSpaceTimeOp μ σ φ ζ
          (decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ y - x)) t x * (dt : ℝ) ^ 2 / 2) := by
  have hd1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ z - x) y = 1 := fun y ↦ by
    have h := (hasDerivAt_id' y).fun_sub (hasDerivAt_const y x)
    rw [h.deriv]; ring
  have hd2 : ∀ y : ℝ, deriv (deriv (fun z : ℝ ↦ z - x)) y = 0 := fun y ↦ by
    rw [funext hd1, deriv_const]
  have hL0 : decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ y - x) = decoupledCoeff μ φ ζ := by
    ext s y
    rw [decoupledItoSpaceTimeOp_apply, itoGenerator_apply, deriv_const, hd1, hd2]
    ring
  have hm : ∫ w, (weakTaylorOrderTwoStep μ σ φ ζ t x (dt : ℝ) w - x) ∂gaussianReal 0 dt =
      decoupledCoeff μ φ ζ t x * (dt : ℝ) +
        (deriv (fun s ↦ decoupledCoeff μ φ ζ s x) t +
          decoupledCoeff μ φ ζ t x * deriv (decoupledCoeff μ φ ζ t) x +
          deriv (deriv (decoupledCoeff μ φ ζ t)) x * (decoupledCoeff σ φ ζ t x) ^ 2 / 2) *
          (dt : ℝ) ^ 2 / 2 := by
    rw [weakTaylorOrderTwoStep_def, integral_sub_secondOrderTaylorStep_gaussianReal,
      weakTaylorOrderTwoDrift_apply, weakTaylorOrderTwoQuad_apply]
    ring
  refine ⟨hm, ?_⟩
  rw [hm, hL0, decoupledItoSpaceTimeOp_apply, itoGenerator_apply]
  ring

/-- Exact local order-2.0 second-moment matching for `weakTaylorOrderTwoStep`: when the decoupled
drift and diffusion are spatially $C^2$ at time $t$ and $\bar{\sigma}$ is temporally differentiable
at $(t, x)$, the $\Delta t$ and $(\Delta t)^2$ coefficients of
$\mathbb{E}[(\mathrm{weakTaylorOrderTwoStep} - x)^2]$ match the continuous second-order Itô–Taylor
expansion $(L^0 p_2)(t, x)\,\Delta t + \frac{(\Delta t)^2}{2}((L^0)^2 p_2)(t, x)$ of
$p_2(s, y) = (y - x)^2$ identically, leaving an explicit polynomial remainder in $(\Delta t)^3$
and $(\Delta t)^4$. -/
theorem integral_sub_sq_weakTaylorOrderTwoStep_orderTwo {μ σ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {φ ζ : ℝ → ℝ} {t x : ℝ}
    (hμ_space : ContDiff ℝ 2 (decoupledCoeff μ φ ζ t))
    (hσ_space : ContDiff ℝ 2 (decoupledCoeff σ φ ζ t))
    (hσ_time : DifferentiableAt ℝ (fun s ↦ decoupledCoeff σ φ ζ s x) t) (dt : ℝ≥0) :
    let μBar := decoupledCoeff μ φ ζ
    let σBar := decoupledCoeff σ φ ζ
    let L0μ := deriv (fun s ↦ μBar s x) t + μBar t x * deriv (μBar t) x +
      deriv (deriv (μBar t)) x * (σBar t x) ^ 2 / 2
    let L1μ_L0σ := deriv (μBar t) x * σBar t x + deriv (fun s ↦ σBar s x) t +
      μBar t x * deriv (σBar t) x + deriv (deriv (σBar t)) x * (σBar t x) ^ 2 / 2
    ∫ w, (weakTaylorOrderTwoStep μ σ φ ζ t x (dt : ℝ) w - x) ^ 2 ∂gaussianReal 0 dt =
      decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ (y - x) ^ 2) t x * (dt : ℝ) +
        decoupledItoSpaceTimeOp μ σ φ ζ
          (decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ (y - x) ^ 2)) t x * (dt : ℝ) ^ 2 / 2 +
        ((1 / 4 : ℝ) * L1μ_L0σ ^ 2 + μBar t x * L0μ) * (dt : ℝ) ^ 3 +
        (1 / 4 : ℝ) * L0μ ^ 2 * (dt : ℝ) ^ 4 := by
  let μBar := decoupledCoeff μ φ ζ
  let σBar := decoupledCoeff σ φ ζ
  have hsq1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ (z - x) ^ 2) y = 2 * (y - x) := fun y ↦ by
    have h := ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y x)).fun_pow 2
    rw [h.deriv]; ring
  have hsq2 : ∀ y : ℝ, deriv (deriv (fun z : ℝ ↦ (z - x) ^ 2)) y = 2 := fun y ↦ by
    rw [funext hsq1]
    have h := ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y x)).const_mul (2 : ℝ)
    rw [h.deriv]; ring
  have hg_eq : decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ (y - x) ^ 2) =
      fun s y ↦ 2 * μBar s y * (y - x) + (σBar s y) ^ 2 := by
    ext s y
    rw [decoupledItoSpaceTimeOp_apply, itoGenerator_apply, deriv_const, hsq1, hsq2]
    dsimp [μBar, σBar]; ring
  have hg_at_x : decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ (y - x) ^ 2) t x = (σBar t x) ^ 2 := by
    rw [hg_eq]; ring
  have hg_time : deriv (fun s ↦ 2 * μBar s x * (x - x) + (σBar s x) ^ 2) t =
      2 * σBar t x * deriv (fun s ↦ σBar s x) t := by
    have h : (fun s ↦ 2 * μBar s x * (x - x) + (σBar s x) ^ 2) = fun s ↦ (σBar s x) ^ 2 := by
      ext s; ring
    have hp : HasDerivAt (fun s ↦ (σBar s x) ^ 2)
        (2 * (σBar t x) ^ (2 - 1) * deriv (fun s ↦ σBar s x) t) t :=
      (hσ_time : DifferentiableAt ℝ (fun s ↦ σBar s x) t).hasDerivAt.fun_pow 2
    rw [h, hp.deriv]; ring
  have hμ1 : Differentiable ℝ (μBar t) := hμ_space.differentiable two_ne_zero
  have hσ1 : Differentiable ℝ (σBar t) := hσ_space.differentiable two_ne_zero
  have hμ2 : DifferentiableAt ℝ (deriv (μBar t)) x := hμ_space.differentiable_deriv_two x
  have hσ2 : DifferentiableAt ℝ (deriv (σBar t)) x := hσ_space.differentiable_deriv_two x
  have hg_d1 : ∀ y, deriv (fun z ↦ 2 * μBar t z * (z - x) + (σBar t z) ^ 2) y =
      2 * deriv (μBar t) y * (y - x) + 2 * μBar t y + 2 * σBar t y * deriv (σBar t) y := by
    intro y
    have hterm1 := ((hμ1 y).hasDerivAt.const_mul (2 : ℝ)).fun_mul
      ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y x))
    have hterm2 := (hσ1 y).hasDerivAt.fun_pow 2
    rw [(hterm1.fun_add hterm2).deriv]; ring
  have hg_d2 : deriv (deriv (fun z ↦ 2 * μBar t z * (z - x) + (σBar t z) ^ 2)) x =
      4 * deriv (μBar t) x + 2 * (deriv (σBar t) x) ^ 2 +
        2 * σBar t x * deriv (deriv (σBar t)) x := by
    rw [funext hg_d1]
    have ht1 := (hμ2.hasDerivAt.const_mul (2 : ℝ)).fun_mul
      ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x x))
    have ht2 := (hμ1 x).hasDerivAt.const_mul (2 : ℝ)
    have ht3 := ((hσ1 x).hasDerivAt.const_mul (2 : ℝ)).fun_mul hσ2.hasDerivAt
    rw [((ht1.fun_add ht2).fun_add ht3).deriv]; ring
  have hL02 : decoupledItoSpaceTimeOp μ σ φ ζ
      (decoupledItoSpaceTimeOp μ σ φ ζ (fun _ y ↦ (y - x) ^ 2)) t x =
      2 * σBar t x * deriv (fun s ↦ σBar s x) t +
        μBar t x * (2 * μBar t x + 2 * σBar t x * deriv (σBar t) x) +
        (1 / 2 : ℝ) * (σBar t x) ^ 2 *
          (4 * deriv (μBar t) x + 2 * (deriv (σBar t) x) ^ 2 +
            2 * σBar t x * deriv (deriv (σBar t)) x) := by
    rw [hg_eq, decoupledItoSpaceTimeOp_apply, itoGenerator_apply, hg_time, hg_d1 x, hg_d2]
    dsimp [μBar, σBar]; ring
  dsimp only
  rw [weakTaylorOrderTwoStep_def, integral_sub_sq_secondOrderTaylorStep_gaussianReal,
    weakTaylorOrderTwoDrift_apply, weakTaylorOrderTwoDiff_apply, weakTaylorOrderTwoQuad_apply,
    hg_at_x, hL02]
  dsimp [μBar, σBar]
  ring

/-- Strong $L^2$ convergence implies convergence in probability (`TendstoInMeasure`): if
$X_i - X \in L^2(P)$ with $\int (X_i - X)^2\,dP \to 0$ along $l$, then $X_i \to X$ in measure. -/
theorem tendstoInMeasure_of_tendsto_l2_error {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l : Filter ι} {X_approx : ι → Ω → ℝ} {X : Ω → ℝ}
    (hL2 : ∀ i, MemLp (fun ω ↦ X_approx i ω - X ω) 2 P)
    (htend : Tendsto (fun i ↦ ∫ ω, (X_approx i ω - X ω) ^ 2 ∂P) l (𝓝 0)) :
    TendstoInMeasure P X_approx l X := by
  have heLp_eq : ∀ i, eLpNorm (X_approx i - X) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, (X_approx i ω - X ω) ^ 2 ∂P)) := by
    intro i
    have hsq : ‖(hL2 i).toLp _‖ ^ 2 = ∫ ω, (X_approx i ω - X ω) ^ 2 ∂P := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hL2 i).coeFn_toLp] with ω hω
      rw [hω, Real.norm_eq_abs, sq_abs]
    have hsqrt : Real.sqrt (∫ ω, (X_approx i ω - X ω) ^ 2 ∂P) = ‖(hL2 i).toLp _‖ := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt, Lp.norm_toLp, ENNReal.ofReal_toReal (hL2 i).eLpNorm_ne_top]
    rfl
  have hsqrt_tend : Tendsto (fun i ↦ Real.sqrt (∫ ω, (X_approx i ω - X ω) ^ 2 ∂P)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  have heLp_tend : Tendsto (fun i ↦ eLpNorm (X_approx i - X) 2 P) l (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt_tend
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ← heLp_eq] using h
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp_tend

/-- Quantitative strong convergence rate $(\mathbb{E}[|X - X^\pi|^2])^{1/2} \le C |\pi|^{\gamma_s}$
with $\gamma_s > 0$ implies convergence in probability (`TendstoInMeasure`) as $|\pi| \to 0$. -/
theorem tendstoInMeasure_of_strong_rate {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l : Filter ι} {X_approx : ι → Ω → ℝ} {X : Ω → ℝ} {mesh : ι → ℝ}
    {C γ_s : ℝ} (hγ : 0 < γ_s)
    (hL2 : ∀ i, MemLp (fun ω ↦ X_approx i ω - X ω) 2 P)
    (hmesh_tend : Tendsto mesh l (𝓝 0))
    (hrate : ∀ i, Real.sqrt (∫ ω, (X_approx i ω - X ω) ^ 2 ∂P) ≤ C * mesh i ^ γ_s) :
    TendstoInMeasure P X_approx l X := by
  refine tendstoInMeasure_of_tendsto_l2_error hL2 ?_
  have hrpow : Tendsto (fun i ↦ C * mesh i ^ γ_s) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ mesh i ^ γ_s) l (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hγ.ne'] using
        ((Real.continuousAt_rpow_const 0 γ_s (Or.inr hγ.le)).tendsto).comp hmesh_tend
    simpa only [mul_zero] using h0.const_mul C
  have hsq_upper : Tendsto (fun i ↦ (C * mesh i ^ γ_s) ^ 2) l (𝓝 0) := by
    simpa using hrpow.pow 2
  refine squeeze_zero (fun i ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun i ↦ ?_) hsq_upper
  have hnn : 0 ≤ ∫ ω, (X_approx i ω - X ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  calc
    ∫ ω, (X_approx i ω - X ω) ^ 2 ∂P
        = (Real.sqrt (∫ ω, (X_approx i ω - X ω) ^ 2 ∂P)) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ (C * mesh i ^ γ_s) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrate i) 2

/-- Deterministic initial-state weak error coincidence: on any probability space, if $U$ and $V$
are almost surely equal to deterministic constants $u_0$ and $v_0$ (for example at $t = 0$ under a
deterministic forward initial state $x_0$), then the weak error $|\mathbb{E}[p(U)] -
\mathbb{E}[p(V)]|$ coincides with the deterministic error $|p(u_0) - p(v_0)|$ for every test
observable $p : \mathbb{R} \to \mathbb{R}$. -/
theorem abs_integral_sub_eq_of_ae_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℝ → ℝ) {U V : Ω → ℝ} {u₀ v₀ : ℝ}
    (hU : U =ᵐ[P] fun _ ↦ u₀) (hV : V =ᵐ[P] fun _ ↦ v₀) :
    |(∫ ω, p (U ω) ∂P) - ∫ ω, p (V ω) ∂P| = |p u₀ - p v₀| := by
  have hUp : (fun ω ↦ p (U ω)) =ᵐ[P] fun _ ↦ p u₀ := hU.mono fun _ h ↦ congrArg p h
  have hVp : (fun ω ↦ p (V ω)) =ᵐ[P] fun _ ↦ v₀ |> p := hV.mono fun _ h ↦ congrArg p h
  rw [integral_congr_ae hUp, integral_congr_ae hVp, integral_const, integral_const, probReal_univ,
    one_smul, one_smul]

end ForwardDiscretizations

/-! ### 5. Higher-order one-step backward BSDE discretizations -/

section BackwardDiscretizations

/-- Admissibility condition $\theta_1, \theta_2 \in [0, 1]$, $\theta_3 \in (0, 1]$, and
$|\theta_4| \le \theta_3$ for the generalized $\theta$-scheme parameters. -/
def IsZhaoThetaParam (θ₁ θ₂ θ₃ θ₄ : ℝ) : Prop :=
  θ₁ ∈ Set.Icc 0 1 ∧ θ₂ ∈ Set.Icc 0 1 ∧ θ₃ ∈ Set.Ioc 0 1 ∧ |θ₄| ≤ θ₃
lemma isZhaoThetaParam_def (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    IsZhaoThetaParam θ₁ θ₂ θ₃ θ₄ =
      (θ₁ ∈ Set.Icc 0 1 ∧ θ₂ ∈ Set.Icc 0 1 ∧ θ₃ ∈ Set.Ioc 0 1 ∧ |θ₄| ≤ θ₃) := rfl
@[simp, grind =]
theorem isZhaoThetaParam_iff {θ₁ θ₂ θ₃ θ₄ : ℝ} :
    IsZhaoThetaParam θ₁ θ₂ θ₃ θ₄ ↔
      θ₁ ∈ Set.Icc 0 1 ∧ θ₂ ∈ Set.Icc 0 1 ∧ θ₃ ∈ Set.Ioc 0 1 ∧ |θ₄| ≤ θ₃ := Iff.rfl

/-- Under `IsZhaoThetaParam`, the denominator parameter $\theta_3$ is strictly positive. -/
theorem IsZhaoThetaParam.theta_three_pos {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h : IsZhaoThetaParam θ₁ θ₂ θ₃ θ₄) : 0 < θ₃ := h.2.2.1.1

/-- Bouchard–Touzi implicit backward Euler parameter tuple $(1, 1, 1, 0)$ satisfies
`IsZhaoThetaParam`. -/
theorem isZhaoThetaParam_bouchardTouzi : IsZhaoThetaParam 1 1 1 0 := by
  rw [isZhaoThetaParam_iff]
  norm_num

/-- Crank–Nicolson / Crisan–Manolarakis second-order parameter tuple $(1/2, 1/2, 1/2, 0)$ satisfies
`IsZhaoThetaParam`. -/
theorem isZhaoThetaParam_crisanManolarakis :
    IsZhaoThetaParam (1 / 2) (1 / 2) (1 / 2) 0 := by
  rw [isZhaoThetaParam_iff]
  norm_num

/-- Second-order parameter tuple $(1/2, 1/2, 1/2, -1/2)$ used in the numerical experiments
satisfies `IsZhaoThetaParam`. -/
theorem isZhaoThetaParam_secondOrderNegHalf :
    IsZhaoThetaParam (1 / 2) (1 / 2) (1 / 2) (-1 / 2) := by
  rw [isZhaoThetaParam_iff]
  norm_num

/-- Ruijter–Oosterlee parameter family $(\theta_1, \theta_3, \theta_3, \theta_3 - 1)$ satisfies
`IsZhaoThetaParam` whenever $\theta_1 \in [0, 1]$ and $\theta_3 \in [1/2, 1]$. -/
theorem isZhaoThetaParam_ruijterOosterlee {θ₁ θ₃ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc 0 1)
    (hθ₃ : θ₃ ∈ Set.Icc (1 / 2) 1) : IsZhaoThetaParam θ₁ θ₃ θ₃ (θ₃ - 1) := by
  rw [isZhaoThetaParam_iff]
  refine ⟨hθ₁, ⟨by linarith [hθ₃.1], hθ₃.2⟩, ⟨by linarith [hθ₃.1], hθ₃.2⟩, ?_⟩
  rw [abs_of_nonpos (by linarith [hθ₃.2])]
  linarith [hθ₃.1]

/-- Degenerate $\theta_3 = 0$ is excluded by `IsZhaoThetaParam`. -/
theorem not_isZhaoThetaParam_zero_theta_three (θ₁ θ₂ θ₄ : ℝ) :
    ¬ IsZhaoThetaParam θ₁ θ₂ 0 θ₄ := by
  rw [isZhaoThetaParam_iff]
  rintro ⟨_, _, ⟨hpos, _⟩, _⟩
  exact lt_irrefl 0 hpos

/-- Generalized $\theta$-scheme control update for $z(t_n, x)$ from the conditional expectations
$\mathrm{expZ} = \mathbb{E}_n^x[z(t_{n+1}, X_{n+1})]$,
$\mathrm{expY\_dW} = \mathbb{E}_n^x[y(t_{n+1}, X_{n+1})\,\Delta W_n]$, and
$\mathrm{expF\_dW} = \mathbb{E}_n^x[f_{n+1}\,\Delta W_n]$. -/
noncomputable def zhaoThetaZStep (θ₂ θ₃ θ₄ dt expZ expY_dW expF_dW : ℝ) : ℝ :=
  (1 / (θ₃ * dt)) * (θ₄ * dt * expZ + (θ₃ - θ₄) * expY_dW + (1 - θ₂) * dt * expF_dW)
lemma zhaoThetaZStep_def :
    zhaoThetaZStep = fun θ₂ θ₃ θ₄ dt expZ expY_dW expF_dW ↦
      (1 / (θ₃ * dt)) * (θ₄ * dt * expZ + (θ₃ - θ₄) * expY_dW + (1 - θ₂) * dt * expF_dW) := rfl
@[simp, grind =]
theorem zhaoThetaZStep_apply (θ₂ θ₃ θ₄ dt expZ expY_dW expF_dW : ℝ) :
    zhaoThetaZStep θ₂ θ₃ θ₄ dt expZ expY_dW expF_dW =
      (1 / (θ₃ * dt)) * (θ₄ * dt * expZ + (θ₃ - θ₄) * expY_dW + (1 - θ₂) * dt * expF_dW) := rfl

/-- Right-hand side of the generalized $\theta$-scheme value update for $y(t_n, x)$:
$\mathbb{E}_n^x[y_{n+1}] + (1 - \theta_1)\,\Delta t_n\,\mathbb{E}_n^x[f_{n+1}] +
\theta_1\,\Delta t_n\,f(t_n, x, y_n, z_n)$. -/
def zhaoThetaYRhs (θ₁ dt expY expF_next f_curr : ℝ) : ℝ :=
  expY + (1 - θ₁) * dt * expF_next + θ₁ * dt * f_curr
lemma zhaoThetaYRhs_def :
    zhaoThetaYRhs = fun θ₁ dt expY expF_next f_curr ↦
      expY + (1 - θ₁) * dt * expF_next + θ₁ * dt * f_curr := rfl
@[simp, grind =]
theorem zhaoThetaYRhs_apply (θ₁ dt expY expF_next f_curr : ℝ) :
    zhaoThetaYRhs θ₁ dt expY expF_next f_curr =
      expY + (1 - θ₁) * dt * expF_next + θ₁ * dt * f_curr := rfl

/-- At $\theta_1 = 0$, `zhaoThetaYRhs` is purely explicit (independent of `f_curr`). -/
theorem zhaoThetaYRhs_zero (dt expY expF_next f_curr : ℝ) :
    zhaoThetaYRhs 0 dt expY expF_next f_curr = expY + dt * expF_next := by
  rw [zhaoThetaYRhs_apply]
  ring

/-- Picard fixed-point map $y \mapsto \mathrm{zhaoThetaYRhs}\ \theta_1\ \Delta t\ \mathrm{expY}\
\mathrm{expF\_next}\ (g(y))$ is a strict contraction (`ContractingWith`) whenever $g$ is
$L$-Lipschitz and $\theta_1\,\Delta t\,L < 1$. -/
theorem contractingWith_zhaoThetaYRhs {θ₁ dt expY expF_next : ℝ} {L : ℝ≥0} {g : ℝ → ℝ}
    (hθ₁ : 0 ≤ θ₁) (hdt : 0 ≤ dt) (hg : LipschitzWith L g)
    (hsmall : θ₁ * dt * (L : ℝ) < 1) :
    ∃ K : ℝ≥0, (K : ℝ) = θ₁ * dt * (L : ℝ) ∧
      ContractingWith K (fun y ↦ zhaoThetaYRhs θ₁ dt expY expF_next (g y)) := by
  let K : ℝ≥0 := ⟨θ₁ * dt * (L : ℝ), by positivity⟩
  refine ⟨K, rfl, ⟨show K < 1 from mod_cast hsmall, ?_⟩⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [Real.dist_eq, Real.dist_eq, zhaoThetaYRhs_apply, zhaoThetaYRhs_apply,
    show expY + (1 - θ₁) * dt * expF_next + θ₁ * dt * g y₁ -
        (expY + (1 - θ₁) * dt * expF_next + θ₁ * dt * g y₂) =
        (θ₁ * dt) * (g y₁ - g y₂) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hθ₁ hdt)]
  have hlip := hg.dist_le_mul y₁ y₂
  rw [Real.dist_eq, Real.dist_eq] at hlip
  calc
    θ₁ * dt * |g y₁ - g y₂| ≤ θ₁ * dt * ((L : ℝ) * |y₁ - y₂|) :=
      mul_le_mul_of_nonneg_left hlip (mul_nonneg hθ₁ hdt)
    _ = (K : ℝ) * |y₁ - y₂| := by
      change _ = (θ₁ * dt * (L : ℝ)) * |y₁ - y₂|
      ring

/-- Crisan–Manolarakis second-order control update for $z(t_n, x)$ from
$\mathrm{expV\_dW} = \mathbb{E}_n^x[V_{n+1}\,\Delta W_n]$ and
$\mathrm{expV\_intSdW} = \mathbb{E}_n^x[(\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s)\,V_{n+1}]$. -/
noncomputable def crisanManolarakisZStep (t_n dt expV_dW expV_intSdW : ℝ) : ℝ :=
  ((4 * dt + 6 * t_n) / dt ^ 2) * expV_dW - (6 / dt ^ 2) * expV_intSdW
lemma crisanManolarakisZStep_def :
    crisanManolarakisZStep = fun t_n dt expV_dW expV_intSdW ↦
      ((4 * dt + 6 * t_n) / dt ^ 2) * expV_dW - (6 / dt ^ 2) * expV_intSdW := rfl
@[simp, grind =]
theorem crisanManolarakisZStep_apply (t_n dt expV_dW expV_intSdW : ℝ) :
    crisanManolarakisZStep t_n dt expV_dW expV_intSdW =
      ((4 * dt + 6 * t_n) / dt ^ 2) * expV_dW - (6 / dt ^ 2) * expV_intSdW := rfl

/-- Bouchard–Touzi $(\theta_2, \theta_3, \theta_4) = (1, 1, 0)$ reduction of `zhaoThetaZStep` to
$\frac{1}{\Delta t}\,\mathbb{E}_n^x[y_{n+1}\,\Delta W_n]$. -/
theorem zhaoThetaZStep_bouchardTouzi (dt expZ expY_dW expF_dW : ℝ) :
    zhaoThetaZStep 1 1 0 dt expZ expY_dW expF_dW = (1 / dt) * expY_dW := by
  rw [zhaoThetaZStep_apply]
  ring

/-- Ruijter–Oosterlee $(\theta_2 = \theta_3,\ \theta_4 = \theta_3 - 1)$ reduction of
`zhaoThetaZStep` for $\theta_3 > 0$ and $\Delta t > 0$. -/
theorem zhaoThetaZStep_ruijterOosterlee {θ₃ dt : ℝ} (hθ₃ : 0 < θ₃) (hdt : 0 < dt)
    (expZ expY_dW expF_dW : ℝ) :
    zhaoThetaZStep θ₃ θ₃ (θ₃ - 1) dt expZ expY_dW expF_dW =
      -((1 - θ₃) / θ₃) * expZ + (1 / (θ₃ * dt)) * expY_dW + ((1 - θ₃) / θ₃) * expF_dW := by
  have hθ₃0 : θ₃ ≠ 0 := hθ₃.ne'
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [zhaoThetaZStep_apply]
  field_simp [hθ₃0, hdt0]
  ring

/-- Crisan–Manolarakis inclusion in `zhaoThetaZStep` at $(\theta_3 = 1 - \theta_2,\ \theta_4 = 0)$:
when $\Delta t > 0$, $1 - \theta_2 > 0$, $V_{n+1} = y_{n+1} + \Delta t_n\,f_{n+1}$ gives
$\mathrm{expV\_dW} = \mathrm{expY\_dW} + \Delta t\,\mathrm{expF\_dW}$, and the Gaussian
integration-by-parts relation yields
$\mathrm{expV\_intSdW} = (\Delta t / 2 + t_n)\,\mathrm{expV\_dW}$, `crisanManolarakisZStep` equals
`zhaoThetaZStep θ₂ (1 - θ₂) 0 dt expZ expY_dW expF_dW`. -/
theorem crisanManolarakisZStep_eq_zhaoThetaZStep {θ₂ t_n dt expZ expY_dW expF_dW expV_dW
    expV_intSdW : ℝ} (hθ₂ : 0 < 1 - θ₂) (hdt : 0 < dt)
    (hV : expV_dW = expY_dW + dt * expF_dW)
    (hint : expV_intSdW = (dt / 2 + t_n) * expV_dW) :
    crisanManolarakisZStep t_n dt expV_dW expV_intSdW =
      zhaoThetaZStep θ₂ (1 - θ₂) 0 dt expZ expY_dW expF_dW := by
  have hθ0 : 1 - θ₂ ≠ 0 := hθ₂.ne'
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [crisanManolarakisZStep_apply, zhaoThetaZStep_apply, hint, hV]
  field_simp [hθ0, hdt0]
  ring

end BackwardDiscretizations

end Papers.arxiv_2501_10988

end
