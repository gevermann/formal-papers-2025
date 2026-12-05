module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Susanto, N. Karjanto, "Discrete
   equations and auto-traveling kinks of the $ϕ^6$ model", arXiv:2512.22276 (v1),
   https://arxiv.org/abs/2512.22276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_22276.ExceptionalModels
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Special Exceptional Discretizations and Continuum Kink Stability

Formalization of Section III (`\label{numerics}`, lines 177–223) of H. Susanto and N. Karjanto,
*Discrete equations and auto-traveling kinks of the $\phi^6$ model*, `arXiv:2512.22276v1`.

## Main declarations

- Rakhmatullina momentum-conserving model (`\eqref{ex1}`): `rakhmatullinaMomentumParams`,
  `rakhmatullinaMomentumParams_admissible`, `rakhmatullinaMomentumNonlinearity`,
  `hexicNonlinearity_rakhmatullinaMomentum`, `rakhmatullinaMomentumNonlinearity_consistent`.
- Rakhmatullina energy-conserving approximation and symmetry obstruction (`\eqref{miss}`):
  `rakhmatullinaEnergyApproxParams`, `rakhmatullinaMissingTerms`,
  `rakhmatullinaMissingTerms_not_symmetric_hexic`.
- Cubic example model (`\eqref{ex2}`): `cubicExampleNonlinearity`,
  `cubicNonlinearity_example2`, `cubicExampleNonlinearity_consistent`.
- Continuum $\phi^6$ kink (`\eqref{kink}`) and higher derivatives: `continuumKink`,
  `continuumKink_sq`, `continuumKink_pos`, `continuumKink_lt_one`, `continuumKink_tendsto_atBot`,
  `continuumKink_tendsto_atTop`, `hasDerivAt_continuumKink`, `continuumKink_deriv_pos`,
  `continuumKink_first_integral`, `hasDerivAt_continuumKink_deriv`,
  `continuumKink_solves_static_ode`, `contDiff_continuumKink`, and exponential decay /
  integrability estimates for derivatives up to order four.
- Linearized kink operator and Goldstone translational mode: `phi6PotentialSecondDeriv`,
  `linearizedKinkOperator`, `linearizedKinkOperator_goldstone`,
  `linearizedKinkOperator_symmetric_of_tendsto`, `linearizedKinkOperator_symmetric`,
  `linearizedKinkOperator_orthogonal_goldstone`.

## Source correspondence

- `25Christmas-arXiv.tex`:
  - Section III (`\label{numerics}`, `\eqref{ex1}`–`\eqref{kink}`, lines 177–223):
    all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_22276

/-! ### Rakhmatullina Momentum-Conserving and Energy-Approximating Models -/

/-- Hexic parameter specialization $\beta_6 = \beta_{10} = 1$ (with $\beta_j = 0$ otherwise)
recovering the momentum-conserving model of Rakhmatullina et al. (Section `\ref{numerics}`). -/
def rakhmatullinaMomentumParams : HexicParams :=
  ⟨0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩

/-- The Rakhmatullina momentum-conserving parameters satisfy all four admissibility constraints. -/
theorem rakhmatullinaMomentumParams_admissible :
    rakhmatullinaMomentumParams.IsAdmissible := by
  refine ⟨by norm_num [rakhmatullinaMomentumParams],
    by norm_num [rakhmatullinaMomentumParams],
    by norm_num [rakhmatullinaMomentumParams],
    by norm_num [rakhmatullinaMomentumParams]⟩

/-- Nonlinearity of the momentum-conserving discrete $\phi^6$ model (Eq. `\eqref{ex1}`). -/
def rakhmatullinaMomentumNonlinearity (φm φ0 φp : ℝ) : ℝ :=
  -φ0 + 4 * φ0 ^ 2 * siteAverage 1 φm φp -
    φ0 ^ 3 * (2 * siteAverage 2 φm φp + φp * φm)

lemma rakhmatullinaMomentumNonlinearity_def (φm φ0 φp : ℝ) :
    rakhmatullinaMomentumNonlinearity φm φ0 φp =
      -φ0 + 4 * φ0 ^ 2 * siteAverage 1 φm φp -
        φ0 ^ 3 * (2 * siteAverage 2 φm φp + φp * φm) := rfl

/-- Setting $\beta_6 = \beta_{10} = 1$ and $\beta_j = 0$ otherwise in Eq. `\eqref{H6quintic}`
yields Eq. `\eqref{ex1}`. -/
theorem hexicNonlinearity_rakhmatullinaMomentum (φm φ0 φp : ℝ) :
    hexicNonlinearity rakhmatullinaMomentumParams φm φ0 φp =
      rakhmatullinaMomentumNonlinearity φm φ0 φp := by
  rw [hexicNonlinearity_def, rakhmatullinaMomentumNonlinearity_def]
  dsimp [rakhmatullinaMomentumParams]
  ring

/-- The Rakhmatullina momentum-conserving nonlinearity is consistent with the continuum $\phi^6$
equation. -/
theorem rakhmatullinaMomentumNonlinearity_consistent :
    IsConsistentNonlinearity rakhmatullinaMomentumNonlinearity := by
  intro φ
  rw [← hexicNonlinearity_rakhmatullinaMomentum]
  exact hexicNonlinearity_consistent rakhmatullinaMomentumParams_admissible φ

/-- Closest hexic parameter approximation to Rakhmatullina et al.'s energy-conserving model,
parameterized by $\beta_8 \in \{2/9, 1/6\}$ (Section `\ref{numerics}`). -/
def rakhmatullinaEnergyApproxParams (β₈ : ℝ) : HexicParams :=
  ⟨0, 0, 1 / 3, 3 / 8, 0, β₈, 5 / 36, 4 / 9, -1 / 6, 1 / 2, 0, 0, 0⟩

/-- Additional terms in Eq. (15) of Rakhmatullina et al. omitted from the symmetric hexic
family (Eq. `\eqref{miss}`). -/
def rakhmatullinaMissingTerms (φm φ0 φp : ℝ) : ℝ :=
  (-16 / 144) * siteAverage 5 φm φp +
    (8 / 144) * siteAverage 3 φm φp * (9 - 15 * φ0 ^ 2)

lemma rakhmatullinaMissingTerms_def (φm φ0 φp : ℝ) :
    rakhmatullinaMissingTerms φm φ0 φp =
      (-16 / 144) * siteAverage 5 φm φp +
        (8 / 144) * siteAverage 3 φm φp * (9 - 15 * φ0 ^ 2) := rfl

/-- No symmetric bivariate polynomial $P(\phi, \varphi)$ can generate `rakhmatullinaMissingTerms`
through the first-integral quotient $-\frac{P(\phi_{n+1}, \phi_n) - P(\phi_n, \phi_{n-1})}
{\phi_{n+1} - \phi_{n-1}}$. -/
theorem rakhmatullinaMissingTerms_not_symmetric_hexic (P : MvPolynomial (Fin 2) ℝ)
    (hsymm : ∀ φ ψ : ℝ, MvPolynomial.eval ![φ, ψ] P = MvPolynomial.eval ![ψ, φ] P) :
    ¬ ∀ φm φ0 φp : ℝ, φp ≠ φm →
      -(MvPolynomial.eval ![φp, φ0] P - MvPolynomial.eval ![φ0, φm] P) / (φp - φm) =
        rakhmatullinaMissingTerms φm φ0 φp := by
  intro hgen
  have h01 := hgen 0 0 1 (by norm_num)
  have h12 := hgen 1 0 2 (by norm_num)
  have h02 := hgen 0 0 2 (by norm_num)
  have hs01 : MvPolynomial.eval ![0, (1 : ℝ)] P = MvPolynomial.eval ![1, (0 : ℝ)] P := hsymm 0 1
  rw [rakhmatullinaMissingTerms_def, siteAverage_def, siteAverage_def] at h01 h12 h02
  rw [hs01] at h12
  linarith

/-! ### Cubic Example Model (`\eqref{ex2}`) -/

/-- Quintic lattice nonlinearity obtained from the cubic family Eq. `\eqref{H3quintic}` at
$\alpha_1 = \alpha_2 = 0$, $\alpha_3 = 1$ (Eq. `\eqref{ex2}`). -/
def cubicExampleNonlinearity (γ φm φ0 φp : ℝ) : ℝ :=
  let av1 := siteAverage 1 φm φp;
  let av2 := siteAverage 2 φm φp;
  av1 * (-(1 / 2) + φ0 ^ 2 * (2 - (1 / 2) * φ0 ^ 2 - av2))
    + (1 / 2) * (φ0 - φ0 ^ 3) * (-1 + 2 * av2 + φp * φm)
    - γ * (φ0 ^ 2 - φp * φm - av1 * φ0 ^ 3 - av2 * φ0 ^ 2 + (av1 + φ0) * φp * φ0 * φm)

lemma cubicExampleNonlinearity_def (γ φm φ0 φp : ℝ) :
    cubicExampleNonlinearity γ φm φ0 φp =
      let av1 := siteAverage 1 φm φp;
      let av2 := siteAverage 2 φm φp;
      av1 * (-(1 / 2) + φ0 ^ 2 * (2 - (1 / 2) * φ0 ^ 2 - av2))
        + (1 / 2) * (φ0 - φ0 ^ 3) * (-1 + 2 * av2 + φp * φm)
        - γ * (φ0 ^ 2 - φp * φm - av1 * φ0 ^ 3 - av2 * φ0 ^ 2 +
            (av1 + φ0) * φp * φ0 * φm) := rfl

/-- Specializing Eq. `\eqref{H3quintic}` to $\alpha_1 = \alpha_2 = 0$ and $\alpha_3 = 1$ gives
Eq. `\eqref{ex2}`. -/
theorem cubicNonlinearity_example2 (γ φm φ0 φp : ℝ) :
    cubicNonlinearity 0 0 1 γ φm φ0 φp = cubicExampleNonlinearity γ φm φ0 φp := by
  rw [cubicNonlinearity_def, cubicExampleNonlinearity_def]
  dsimp only
  rw [siteAverage_def, siteAverage_def, siteAverage_def, siteAverage_def]
  ring

/-- The cubic example nonlinearity Eq. `\eqref{ex2}` is consistent with the continuum $\phi^6$
equation for every $\gamma \in \mathbb{R}$. -/
theorem cubicExampleNonlinearity_consistent (γ : ℝ) :
    IsConsistentNonlinearity (cubicExampleNonlinearity γ) := by
  intro φ
  rw [← cubicNonlinearity_example2]
  exact cubicNonlinearity_consistent (by norm_num : (0 : ℝ) + 1 = 1) γ φ

/-! ### Continuum $\phi^6$ Kink Profile and Derivatives (`\eqref{kink}`) -/

/-- Exact static kink solution $\Phi_K(x) = \sqrt{\frac{1 + \tanh x}{2}}$ connecting
$\phi = 0$ at $x = -\infty$ to $\phi = 1$ at $x = +\infty$ (Eq. `\eqref{kink}`). -/
def continuumKink (x : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.tanh x) / 2)

lemma continuumKink_def (x : ℝ) :
    continuumKink x = Real.sqrt ((1 + Real.tanh x) / 2) := rfl

private lemma half_one_add_tanh_pos (x : ℝ) : 0 < (1 + Real.tanh x) / 2 := by
  have h1 : 0 < 1 + Real.tanh x := by
    rw [Real.one_add_tanh]
    exact div_pos (Real.exp_pos x) (Real.cosh_pos x)
  linarith

private lemma half_one_add_tanh_lt_one (x : ℝ) : (1 + Real.tanh x) / 2 < 1 := by
  have h1 : 0 < 1 - Real.tanh x := by
    rw [Real.one_sub_tanh]
    exact div_pos (Real.exp_pos (-x)) (Real.cosh_pos x)
  linarith

/-- Square identity $\Phi_K(x)^2 = \frac{1 + \tanh x}{2}$. -/
theorem continuumKink_sq (x : ℝ) :
    continuumKink x ^ 2 = (1 + Real.tanh x) / 2 :=
  Real.sq_sqrt (le_of_lt (half_one_add_tanh_pos x))

/-- Strict positivity $0 < \Phi_K(x)$ for all $x \in \mathbb{R}$. -/
theorem continuumKink_pos (x : ℝ) : 0 < continuumKink x :=
  Real.sqrt_pos.mpr (half_one_add_tanh_pos x)

/-- Upper bound $\Phi_K(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem continuumKink_lt_one (x : ℝ) : continuumKink x < 1 := by
  have h := Real.sqrt_lt_sqrt (le_of_lt (half_one_add_tanh_pos x)) (half_one_add_tanh_lt_one x)
  rwa [Real.sqrt_one] at h

/-- Left vacuum asymptotic $\lim_{x \to -\infty} \Phi_K(x) = 0$. -/
theorem continuumKink_tendsto_atBot :
    Filter.Tendsto continuumKink Filter.atBot (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ (1 + Real.tanh x) / 2) Filter.atBot (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_tanh_atBot).div_const (2 : ℝ)
  have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
  rwa [Real.sqrt_zero] at h2

/-- Right vacuum asymptotic $\lim_{x \to +\infty} \Phi_K(x) = 1$. -/
theorem continuumKink_tendsto_atTop :
    Filter.Tendsto continuumKink Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ (1 + Real.tanh x) / 2) Filter.atTop (nhds 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_tanh_atTop).div_const (2 : ℝ)
      using 2
    norm_num
  have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
  rwa [Real.sqrt_one] at h2

/-- First derivative $\Phi_K'(x) = \Phi_K(x)(1 - \Phi_K(x)^2)$. -/
theorem hasDerivAt_continuumKink (x : ℝ) :
    HasDerivAt continuumKink (continuumKink x * (1 - continuumKink x ^ 2)) x := by
  have hrad : HasDerivAt (fun y : ℝ ↦ (1 + Real.tanh y) / 2)
      ((0 + 1 / Real.cosh x ^ 2) / 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_tanh x)).div_const (2 : ℝ)
  have hsqrt := hrad.sqrt (ne_of_gt (half_one_add_tanh_pos x))
  have hsq : Real.sqrt ((1 + Real.tanh x) / 2) ^ 2 = (1 + Real.tanh x) / 2 := continuumKink_sq x
  have hsech : 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := (Real.one_sub_tanh_sq x).symm
  have hne : Real.sqrt ((1 + Real.tanh x) / 2) ≠ 0 := ne_of_gt (continuumKink_pos x)
  convert hsqrt using 1
  · rfl
  · rw [continuumKink_def, hsech]
    field_simp [hne]
    rw [hsq]
    ring

/-- Pointwise formula $\Phi_K'(x) = \Phi_K(x)(1 - \Phi_K(x)^2)$. -/
theorem deriv_continuumKink (x : ℝ) :
    deriv continuumKink x = continuumKink x * (1 - continuumKink x ^ 2) :=
  (hasDerivAt_continuumKink x).deriv

/-- Strict monotonicity $0 < \Phi_K'(x)$ for all $x \in \mathbb{R}$. -/
theorem continuumKink_deriv_pos (x : ℝ) : 0 < deriv continuumKink x := by
  rw [deriv_continuumKink]
  have hpos := continuumKink_pos x
  have hlt := continuumKink_lt_one x
  exact mul_pos hpos (by nlinarith)

/-- First integral identity $(\Phi_K'(x))^2 = 2 U(\Phi_K(x))$. -/
theorem continuumKink_first_integral (x : ℝ) :
    deriv continuumKink x ^ 2 = 2 * phi6Potential (continuumKink x) := by
  rw [deriv_continuumKink, phi6Potential_def]
  ring

private lemma hasDerivAt_poly_of_continuumKink (P P' : ℝ → ℝ)
    (hP : ∀ φ : ℝ, HasDerivAt P (P' φ) φ) (x : ℝ) :
    HasDerivAt (fun y ↦ P (continuumKink y))
      (P' (continuumKink x) * (continuumKink x * (1 - continuumKink x ^ 2))) x :=
  (hP (continuumKink x)).comp x (hasDerivAt_continuumKink x)

/-- Second derivative $\Phi_K''(x) = U'(\Phi_K(x))$. -/
theorem hasDerivAt_continuumKink_deriv (x : ℝ) :
    HasDerivAt (deriv continuumKink) (phi6PotentialDeriv (continuumKink x)) x := by
  have heq : deriv continuumKink = fun y ↦ continuumKink y - continuumKink y ^ 3 := by
    ext y; rw [deriv_continuumKink]; ring
  rw [heq]
  have hpoly : ∀ φ : ℝ, HasDerivAt (fun u : ℝ ↦ u - u ^ 3) (1 - 3 * φ ^ 2) φ := by
    intro φ; convert (hasDerivAt_id' φ).sub (hasDerivAt_pow 3 φ) using 1
  convert hasDerivAt_poly_of_continuumKink _ _ hpoly x using 1
  rw [phi6PotentialDeriv_def]
  ring

/-- Second iterated derivative $\Phi_K''(x) = U'(\Phi_K(x))$. -/
theorem iteratedDeriv_two_continuumKink (x : ℝ) :
    iteratedDeriv 2 continuumKink x = phi6PotentialDeriv (continuumKink x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_continuumKink_deriv x).deriv

/-- The continuum kink solves the static $\phi^6$ ODE $\Phi_K''(x) - U'(\Phi_K(x)) = 0$. -/
theorem continuumKink_solves_static_ode (x : ℝ) :
    iteratedDeriv 2 continuumKink x - phi6PotentialDeriv (continuumKink x) = 0 := by
  rw [iteratedDeriv_two_continuumKink, sub_self]

/-- Viewed as a stationary field $\phi(x, t) = \Phi_K(x)$, the continuum kink solves the
$(1+1)$-dimensional $\phi^6$ PDE Eq. `\eqref{continuumlimit}`. -/
theorem continuumKink_isContinuumPhi6Solution :
    IsContinuumPhi6Solution (fun x _ ↦ continuumKink x) := by
  intro x t
  have ht : iteratedDeriv 2 (fun _ : ℝ ↦ continuumKink x) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  rw [ht, continuumKink_solves_static_ode]

/-- Smoothness $\Phi_K \in C^\infty(\mathbb{R})$. -/
theorem contDiff_continuumKink : ContDiff ℝ ⊤ continuumKink :=
  ((contDiff_const.add Real.contDiff_tanh).div_const 2).sqrt
    (fun x ↦ ne_of_gt (half_one_add_tanh_pos x))

/-- Continuity of $\Phi_K$. -/
theorem continuous_continuumKink : Continuous continuumKink :=
  contDiff_continuumKink.continuous

/-- Explicit polynomial formula for $\Phi_K'''(x)$ in terms of $\Phi_K(x)$. -/
theorem iteratedDeriv_three_continuumKink (x : ℝ) :
    iteratedDeriv 3 continuumKink x =
      continuumKink x * (1 - continuumKink x ^ 2) *
        (1 - 12 * continuumKink x ^ 2 + 15 * continuumKink x ^ 4) := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 2 continuumKink =
      fun y ↦ continuumKink y - 4 * continuumKink y ^ 3 + 3 * continuumKink y ^ 5 := by
    ext y; rw [iteratedDeriv_two_continuumKink, phi6PotentialDeriv_def]; ring
  rw [heq]
  have hpoly : ∀ φ : ℝ,
      HasDerivAt (fun u : ℝ ↦ u - 4 * u ^ 3 + 3 * u ^ 5) (1 - 12 * φ ^ 2 + 15 * φ ^ 4) φ := by
    intro φ
    convert ((hasDerivAt_id' φ).sub ((hasDerivAt_pow 3 φ).const_mul 4)).add
      ((hasDerivAt_pow 5 φ).const_mul 3) using 1
    ring
  rw [(hasDerivAt_poly_of_continuumKink _ _ hpoly x).deriv]
  ring

/-- Explicit polynomial formula for $\Phi_K^{(4)}(x)$ in terms of $\Phi_K(x)$. -/
theorem iteratedDeriv_four_continuumKink (x : ℝ) :
    iteratedDeriv 4 continuumKink x =
      continuumKink x * (1 - continuumKink x ^ 2) *
        (1 - 39 * continuumKink x ^ 2 + 135 * continuumKink x ^ 4 - 105 * continuumKink x ^ 6) := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 3 continuumKink =
      fun y ↦ continuumKink y - 13 * continuumKink y ^ 3 +
        27 * continuumKink y ^ 5 - 15 * continuumKink y ^ 7 := by
    ext y; rw [iteratedDeriv_three_continuumKink]; ring
  rw [heq]
  have hpoly : ∀ φ : ℝ,
      HasDerivAt (fun u : ℝ ↦ u - 13 * u ^ 3 + 27 * u ^ 5 - 15 * u ^ 7)
        (1 - 39 * φ ^ 2 + 135 * φ ^ 4 - 105 * φ ^ 6) φ := by
    intro φ
    have h1 := (hasDerivAt_id' φ).sub ((hasDerivAt_pow 3 φ).const_mul 13)
    convert (h1.add ((hasDerivAt_pow 5 φ).const_mul 27)).sub
      ((hasDerivAt_pow 7 φ).const_mul 15) using 1
    ring
  rw [(hasDerivAt_poly_of_continuumKink _ _ hpoly x).deriv]
  ring

/-- Exponential tail bound $\Phi_K(x)(1 - \Phi_K(x)^2) \le e^{-|x|}$ for all $x \in \mathbb{R}$. -/
theorem continuumKink_mul_one_sub_sq_le_exp_neg_abs (x : ℝ) :
    continuumKink x * (1 - continuumKink x ^ 2) ≤ Real.exp (-|x|) := by
  have hpos := continuumKink_pos x
  have hlt := continuumKink_lt_one x
  have hfac_pos : 0 < 1 - continuumKink x ^ 2 := by nlinarith
  rcases le_or_gt x 0 with hx | hx
  · rw [abs_of_nonpos hx, neg_neg]
    have hsq : continuumKink x ^ 2 ≤ Real.exp x ^ 2 := by
      rw [continuumKink_sq, sq, ← Real.exp_add, ← two_mul]
      linarith [Real.one_add_tanh_le x]
    have hkx : continuumKink x ≤ Real.exp x := by nlinarith [Real.exp_pos x]
    nlinarith
  · rw [abs_of_pos hx]
    have hsub : 1 - continuumKink x ^ 2 ≤ Real.exp (-x) := by
      have h1 : 1 - continuumKink x ^ 2 = (1 - Real.tanh x) / 2 := by rw [continuumKink_sq]; ring
      have h2 : Real.exp (-(2 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.one_sub_tanh_le x]
    nlinarith

private lemma abs_kink_factor_mul_le (x : ℝ) {w M : ℝ} (hw : |w| ≤ M) :
    |continuumKink x * (1 - continuumKink x ^ 2) * w| ≤ M * Real.exp (-|x|) := by
  have hpos := continuumKink_pos x
  have hlt := continuumKink_lt_one x
  have h1 : 0 ≤ continuumKink x * (1 - continuumKink x ^ 2) := by nlinarith
  rw [abs_mul, abs_of_nonneg h1]
  have hmul := mul_le_mul (continuumKink_mul_one_sub_sq_le_exp_neg_abs x) hw
    (abs_nonneg _) (le_of_lt (Real.exp_pos _))
  linarith

/-- Exponential decay bound $|\Phi_K'(x)| \le e^{-|x|}$. -/
theorem abs_deriv_continuumKink_le (x : ℝ) :
    |deriv continuumKink x| ≤ Real.exp (-|x|) := by
  rw [abs_of_pos (continuumKink_deriv_pos x), deriv_continuumKink]
  exact continuumKink_mul_one_sub_sq_le_exp_neg_abs x

/-- Exponential decay bound $|\Phi_K''(x)| \le 2 e^{-|x|}$. -/
theorem abs_iteratedDeriv_two_continuumKink_le (x : ℝ) :
    |iteratedDeriv 2 continuumKink x| ≤ 2 * Real.exp (-|x|) := by
  rw [iteratedDeriv_two_continuumKink, phi6PotentialDeriv_def]
  have hpos := continuumKink_pos x
  have hlt := continuumKink_lt_one x
  refine abs_kink_factor_mul_le x ?_
  rw [abs_le]; constructor <;> nlinarith

/-- Exponential decay bound $|\Phi_K'''(x)| \le 16 e^{-|x|}$. -/
theorem abs_iteratedDeriv_three_continuumKink_le (x : ℝ) :
    |iteratedDeriv 3 continuumKink x| ≤ 16 * Real.exp (-|x|) := by
  rw [iteratedDeriv_three_continuumKink]
  have hlt := continuumKink_lt_one x
  have hpos := continuumKink_pos x
  have hu2 : 0 ≤ continuumKink x ^ 2 ∧ continuumKink x ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
  have hu4 : 0 ≤ continuumKink x ^ 4 ∧ continuumKink x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
  refine abs_kink_factor_mul_le x ?_
  rw [abs_le]; constructor <;> linarith

/-- Exponential decay bound $|\Phi_K^{(4)}(x)| \le 145 e^{-|x|}$. -/
theorem abs_iteratedDeriv_four_continuumKink_le (x : ℝ) :
    |iteratedDeriv 4 continuumKink x| ≤ 145 * Real.exp (-|x|) := by
  rw [iteratedDeriv_four_continuumKink]
  have hlt := continuumKink_lt_one x
  have hpos := continuumKink_pos x
  have hu2 : 0 ≤ continuumKink x ^ 2 ∧ continuumKink x ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
  have hu4 : 0 ≤ continuumKink x ^ 4 ∧ continuumKink x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hu6 : 0 ≤ continuumKink x ^ 6 ∧ continuumKink x ^ 6 ≤ 1 := ⟨by positivity, by nlinarith⟩
  refine abs_kink_factor_mul_le x ?_
  rw [abs_le]; constructor <;> linarith

/-- Integrability of $x \mapsto e^{-|x|}$ on $\mathbb{R}$. -/
theorem integrable_exp_neg_abs :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    simp [abs_of_nonpos hx]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos hx]

private lemma integrable_of_abs_le_const_mul_exp_neg_abs {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    MeasureTheory.Integrable f := by
  refine (integrable_exp_neg_abs.const_mul C).mono' hf.aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using hC x

/-- Integrability of $\Phi_K'$ on $\mathbb{R}$. -/
theorem integrable_deriv_continuumKink :
    MeasureTheory.Integrable (deriv continuumKink) := by
  refine integrable_of_abs_le_const_mul_exp_neg_abs (C := 1) ?_ (fun x ↦ ?_)
  · exact (contDiff_continuumKink.of_le le_top).differentiable_deriv_two.continuous
  · simpa using abs_deriv_continuumKink_le x

/-- Integrability of $\Phi_K''$ on $\mathbb{R}$. -/
theorem integrable_iteratedDeriv_two_continuumKink :
    MeasureTheory.Integrable (iteratedDeriv 2 continuumKink) := by
  refine integrable_of_abs_le_const_mul_exp_neg_abs ?_ abs_iteratedDeriv_two_continuumKink_le
  exact (contDiff_continuumKink.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _)).continuous

/-- Integrability of $\Phi_K'''$ on $\mathbb{R}$. -/
theorem integrable_iteratedDeriv_three_continuumKink :
    MeasureTheory.Integrable (iteratedDeriv 3 continuumKink) := by
  refine integrable_of_abs_le_const_mul_exp_neg_abs ?_ abs_iteratedDeriv_three_continuumKink_le
  exact (contDiff_continuumKink.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top _)).continuous

/-! ### Linearized Kink Operator $\mathcal{L}$, Goldstone Mode, and Symmetry -/

/-- Second derivative $U''(\phi) = 1 - 12\phi^2 + 15\phi^4$ of the continuum $\phi^6$
potential. -/
def phi6PotentialSecondDeriv (φ : ℝ) : ℝ :=
  1 - 12 * φ ^ 2 + 15 * φ ^ 4

lemma phi6PotentialSecondDeriv_def (φ : ℝ) :
    phi6PotentialSecondDeriv φ = 1 - 12 * φ ^ 2 + 15 * φ ^ 4 := rfl

/-- Derivative of $U'(\phi) = \phi(1 - \phi^2)(1 - 3\phi^2)$. -/
theorem hasDerivAt_phi6PotentialDeriv (φ : ℝ) :
    HasDerivAt phi6PotentialDeriv (phi6PotentialSecondDeriv φ) φ := by
  have heq : phi6PotentialDeriv = fun u : ℝ ↦ u - 4 * u ^ 3 + 3 * u ^ 5 := by
    ext u; rw [phi6PotentialDeriv_def]; ring
  rw [heq]
  have h1 := (hasDerivAt_id' φ).sub ((hasDerivAt_pow 3 φ).const_mul 4)
  convert h1.add ((hasDerivAt_pow 5 φ).const_mul 3) using 1
  rw [phi6PotentialSecondDeriv_def]
  ring

/-- Linearized operator $\mathcal{L} v = v'' - U''(\Phi_K) v$ about the continuum kink
$\Phi_K$ (Section `\ref{numerics}` and Eq. `\eqref{corr}`). -/
def linearizedKinkOperator (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 v x - phi6PotentialSecondDeriv (continuumKink x) * v x

@[simp]
theorem linearizedKinkOperator_apply (v : ℝ → ℝ) (x : ℝ) :
    linearizedKinkOperator v x =
      iteratedDeriv 2 v x - phi6PotentialSecondDeriv (continuumKink x) * v x := rfl

/-- The translational Goldstone mode $\Phi_K'$ lies in the kernel of $\mathcal{L}$:
$\mathcal{L}(\Phi_K') = 0$. -/
theorem linearizedKinkOperator_goldstone (x : ℝ) :
    linearizedKinkOperator (deriv continuumKink) x = 0 := by
  have h3 : iteratedDeriv 2 (deriv continuumKink) x = iteratedDeriv 3 continuumKink x := by
    simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  rw [linearizedKinkOperator_apply, h3, iteratedDeriv_three_continuumKink,
    deriv_continuumKink, phi6PotentialSecondDeriv_def]
  ring

private lemma hasDerivAt_deriv_of_contDiff_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  have hderiv : deriv (deriv u) x = iteratedDeriv 2 u x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← hderiv]
  exact ((hu.differentiable_deriv_two) x).hasDerivAt

private lemma continuous_iteratedDeriv_two_of_contDiff_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (iteratedDeriv 2 u) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have heq : iteratedDeriv 2 u = deriv (deriv u) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous

/-- Formal symmetry $\int_{-\infty}^\infty (\mathcal{L} u) v \, dx =
\int_{-\infty}^\infty u (\mathcal{L} v) \, dx$ for $C^2$ functions with integrable products
and vanishing boundary Wronskian $u' v - u v'$ at $\pm \infty$. -/
theorem linearizedKinkOperator_symmetric_of_tendsto {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hint1 : MeasureTheory.Integrable (fun x ↦ linearizedKinkOperator u x * v x))
    (hint2 : MeasureTheory.Integrable (fun x ↦ u x * linearizedKinkOperator v x))
    (hbot : Filter.Tendsto (fun x ↦ deriv u x * v x - u x * deriv v x) Filter.atBot (nhds 0))
    (htop : Filter.Tendsto (fun x ↦ deriv u x * v x - u x * deriv v x) Filter.atTop (nhds 0)) :
    ∫ x : ℝ, linearizedKinkOperator u x * v x = ∫ x : ℝ, u x * linearizedKinkOperator v x := by
  have hw_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ deriv u y * v y - u y * deriv v y)
      (linearizedKinkOperator u x * v x - u x * linearizedKinkOperator v x) x := fun x ↦ by
    have hu1 := (hu.differentiable (by decide) x).hasDerivAt
    have hv1 := (hv.differentiable (by decide) x).hasDerivAt
    convert ((hasDerivAt_deriv_of_contDiff_two hu x).mul hv1).sub
      (hu1.mul (hasDerivAt_deriv_of_contDiff_two hv x)) using 1
    simp only [linearizedKinkOperator_apply]; ring
  have hsub := MeasureTheory.integral_of_hasDerivAt_of_tendsto hw_deriv (hint1.sub hint2) hbot htop
  rw [MeasureTheory.integral_sub hint1 hint2, sub_self] at hsub
  exact sub_eq_zero.mp hsub

private lemma tendsto_exp_neg_abs_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) Filter.atTop (nhds 0) :=
  (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).congr' <| by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; simp [abs_of_pos hx]

private lemma tendsto_exp_neg_abs_atBot :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) Filter.atBot (nhds 0) :=
  Real.tendsto_exp_atBot.congr' <| by
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with x hx; simp [abs_of_neg hx]

private lemma tendsto_zero_of_abs_le_const_mul_exp_neg_abs {f : ℝ → ℝ} {l : Filter ℝ}
    (hl : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) l (nhds 0))
    {C : ℝ} (hC : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    Filter.Tendsto f l (nhds 0) :=
  squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    (by simpa using hl.const_mul C)

/-- Symmetry $\int_{-\infty}^\infty (\mathcal{L} u) v \, dx =
\int_{-\infty}^\infty u (\mathcal{L} v) \, dx$ when $u \in C^2$ has bounded value and first/second
derivatives while $v \in C^2$ and its first/second derivatives decay like $e^{-|x|}$. -/
theorem linearizedKinkOperator_symmetric {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hbu : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C ∧ |deriv u x| ≤ C ∧ |iteratedDeriv 2 u x| ≤ C)
    (hv : ContDiff ℝ 2 v)
    (hbv : ∃ D : ℝ, ∀ x : ℝ,
      |v x| ≤ D * Real.exp (-|x|) ∧
      |deriv v x| ≤ D * Real.exp (-|x|) ∧
      |iteratedDeriv 2 v x| ≤ D * Real.exp (-|x|)) :
    ∫ x : ℝ, linearizedKinkOperator u x * v x = ∫ x : ℝ, u x * linearizedKinkOperator v x := by
  rcases hbu with ⟨C, hC⟩
  rcases hbv with ⟨D, hD⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0).1
  have hpot : ∀ x : ℝ, |phi6PotentialSecondDeriv (continuumKink x)| ≤ 28 := fun x ↦ by
    have hpos := continuumKink_pos x; have hlt := continuumKink_lt_one x
    have hu2 : 0 ≤ continuumKink x ^ 2 ∧ continuumKink x ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
    have hu4 : 0 ≤ continuumKink x ^ 4 ∧ continuumKink x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    rw [phi6PotentialSecondDeriv_def, abs_le]; constructor <;> linarith
  have hpot_cont : Continuous (fun x ↦ phi6PotentialSecondDeriv (continuumKink x)) := by
    rw [show (fun x ↦ phi6PotentialSecondDeriv (continuumKink x)) =
        fun x ↦ 1 - 12 * continuumKink x ^ 2 + 15 * continuumKink x ^ 4 from
      funext fun x ↦ phi6PotentialSecondDeriv_def (continuumKink x)]
    exact (continuous_const.sub (continuous_const.mul (continuous_continuumKink.pow 2))).add
      (continuous_const.mul (continuous_continuumKink.pow 4))
  have hcont_u :=
    (continuous_iteratedDeriv_two_of_contDiff_two hu).sub (hpot_cont.mul hu.continuous)
  have hcont_v :=
    (continuous_iteratedDeriv_two_of_contDiff_two hv).sub (hpot_cont.mul hv.continuous)
  have hwr : ∀ x : ℝ, |deriv u x * v x - u x * deriv v x| ≤ 2 * (C * D) * Real.exp (-|x|) :=
    fun x ↦ by
      have h1 := mul_le_mul (hC x).2.1 (hD x).1 (abs_nonneg _) hC0
      have h2 := mul_le_mul (hC x).1 (hD x).2.1 (abs_nonneg _) hC0
      have htri := abs_sub (deriv u x * v x) (u x * deriv v x)
      rw [abs_mul, abs_mul] at htri; linarith
  refine linearizedKinkOperator_symmetric_of_tendsto hu hv ?_ ?_
    (tendsto_zero_of_abs_le_const_mul_exp_neg_abs tendsto_exp_neg_abs_atBot hwr)
    (tendsto_zero_of_abs_le_const_mul_exp_neg_abs tendsto_exp_neg_abs_atTop hwr)
  · refine integrable_of_abs_le_const_mul_exp_neg_abs (hcont_u.mul hv.continuous)
      (C := (29 * C) * D) (fun x ↦ ?_)
    have hLu : |linearizedKinkOperator u x| ≤ 29 * C := by
      rw [linearizedKinkOperator_apply]
      have hmul := mul_le_mul (hpot x) (hC x).1 (abs_nonneg _) (by positivity)
      have htri := abs_sub (iteratedDeriv 2 u x) (phi6PotentialSecondDeriv (continuumKink x) * u x)
      rw [abs_mul] at htri; linarith [(hC x).2.2]
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hLu (hD x).1 (abs_nonneg _) (by positivity)
  · refine integrable_of_abs_le_const_mul_exp_neg_abs (hu.continuous.mul hcont_v)
      (C := C * (29 * D)) (fun x ↦ ?_)
    have hLv : |linearizedKinkOperator v x| ≤ (29 * D) * Real.exp (-|x|) := by
      rw [linearizedKinkOperator_apply]
      have hmul := mul_le_mul (hpot x) (hD x).1 (abs_nonneg _) (by positivity)
      have htri := abs_sub (iteratedDeriv 2 v x) (phi6PotentialSecondDeriv (continuumKink x) * v x)
      rw [abs_mul] at htri; linarith [(hD x).2.2]
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hC x).1 hLv (abs_nonneg _) hC0

/-- Fredholm orthogonality $\int_{-\infty}^\infty (\mathcal{L} u)(x) \Phi_K'(x) \, dx = 0$
for any $u \in C^2(\mathbb{R})$ with bounded value, first derivative, and second derivative. -/
theorem linearizedKinkOperator_orthogonal_goldstone {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hbu : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C ∧ |deriv u x| ≤ C ∧ |iteratedDeriv 2 u x| ≤ C) :
    ∫ x : ℝ, linearizedKinkOperator u x * deriv continuumKink x = 0 := by
  have hv : ContDiff ℝ 2 (deriv continuumKink) :=
    (contDiff_succ_iff_deriv.mp (contDiff_continuumKink.of_le le_top : ContDiff ℝ (2 + 1) _)).2.2
  have hbv : ∃ D : ℝ, ∀ x : ℝ,
      |deriv continuumKink x| ≤ D * Real.exp (-|x|) ∧
      |deriv (deriv continuumKink) x| ≤ D * Real.exp (-|x|) ∧
      |iteratedDeriv 2 (deriv continuumKink) x| ≤ D * Real.exp (-|x|) := by
    refine ⟨16, fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · linarith [abs_deriv_continuumKink_le x, Real.exp_pos (-|x|)]
    · rw [show deriv (deriv continuumKink) x = iteratedDeriv 2 continuumKink x by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      linarith [abs_iteratedDeriv_two_continuumKink_le x, Real.exp_pos (-|x|)]
    · rw [show iteratedDeriv 2 (deriv continuumKink) x = iteratedDeriv 3 continuumKink x by
        simp only [iteratedDeriv_succ', iteratedDeriv_zero]]
      exact abs_iteratedDeriv_three_continuumKink_le x
  rw [linearizedKinkOperator_symmetric hu hbu hv hbv]
  simp only [linearizedKinkOperator_goldstone, mul_zero, MeasureTheory.integral_zero]

end Papers.arxiv_2512_22276
