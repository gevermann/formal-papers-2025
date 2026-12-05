module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Traveling antiferromagnetic domain walls in a magnetic field", arXiv:2503.12426 (v1),
   https://arxiv.org/abs/2503.12426v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12426.SigmaModel
public import Papers.arxiv_2503_12426.TravelingDomainWall
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Traveling Chiral Domain Walls with Dzyaloshinskii--Moriya Interaction

This module formalizes Section II.B of Theodorou and Komineas (`arXiv:2503.12426v1`), analyzing
traveling antiferromagnetic domain walls in the presence of Dzyaloshinskii--Moriya (DM)
interaction ($\lambda \neq 0$) and an easy-axis magnetic field $\mathbf{h} = (0, 0, h)$,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_12426.deriv_phiAngularMomentum_dm`: Integrated chiral azimuthal equation
  $[\sin^2\Theta\,((1-v^2)\Phi' + hv)]' = 2\lambda\sin^2\Theta\,\Theta'\,\sin\Phi$.
- `Papers.arxiv_2503_12426.chiralPhiAnsatz`, `deriv_chiralPhiMomentum`: Chiral azimuthal
  perturbation ansatz $\Phi(\xi) = k(\xi - x_1) + \phi(\xi)$ and reduced azimuthal momentum
  balance
  $(1 - v^2)(\sin^2\Theta\,\phi')' = 2\lambda\sin^2\Theta\,\Theta'\,\sin(k(\xi - x_1) + \phi)$.
- `Papers.arxiv_2503_12426.sphericalFirstIntegral_chiralAnsatz`: Exact first integral under
  $\Phi(\xi) = k(\xi - x_1) + \phi(\xi)$, correcting a sign error in
  Eq. (`eq:Theta_integrated_phi`) (documented with an explicit on-shell counterexample in
  `erratum_theta_integrated_phi_sign_counterexample`).
- `Papers.arxiv_2503_12426.sin_travelingWallTheta_le_two_exp`,
  `abs_deriv_travelingWallTheta_le`: Global exponential tail bounds for $\sin\Theta_0$ and
  $|\Theta_0'|$.
- `Papers.arxiv_2503_12426.chiralForcingIntegrand`, `integrable_chiralForcingIntegrand`,
  `integral_chiralForcingIntegrand_eq_zero_of_shift`: Integrability of the first-order $O(\lambda)$
  chiral forcing integrand and exact vanishing of its total integral whenever
  $x_1 = x_0 + m\pi/k$ ($m \in \mathbb{Z}$), in particular for $x_1 = x_0$ and
  $x_1 = x_0 \pm \pi/k$.
- `Papers.arxiv_2503_12426.chiralFirstOrderPhiDeriv`,
  `hasDerivAt_chiralFirstOrderPhiMomentum`, `tendsto_chiralFirstOrderPhiDeriv_of_shift`,
  `integral_chiralForcingIntegrand_eq_zero_of_decay`: Explicit running-integral formula for
  $\phi_1'(\xi)$ solving Eq. (`eq:phi-small_integral`), exponential decay $\phi_1'(\xi) \to 0$ as
  $\xi \to \pm\infty$ for $x_1 = x_0 + m\pi/k$, and necessity of total integral vanishing.

## Source correspondence

- `main.tex` (`arXiv:2503.12426v1`), Section II.B:
  - Eq. (`eq:ThetaPhi_traveling_dm`), lines 240--245;
  - Eq. (`eq:Phi_integrated_dm`), line 248;
  - Eq. (`eq:phi`), line 252;
  - Eq. (`eq:Phi-small_integrated_dm`), line 256;
  - Eq. (`eq:Theta_integrated_phi`), line 261;
  - Eq. (`eq:phi-small_integral`), line 286;
  - Asymptotic bounds, boundary decay $\phi_1' \to 0$ as $\xi \to \pm\infty$, and center-locking
    condition $x_1 = x_0$ or $x_1 = x_0 \pm \pi/k$, lines 289--295.

## Formalization Notes

- In `main.tex`, line 261, Eq. (`eq:Theta_integrated_phi`) prints a minus sign in front of
  $\phi'\left(\frac{2hv}{1-v^2} - \phi'\right)$; expanding
  $\frac{1-h^2}{1-v^2} - (k + \phi')^2$ with $k = -\frac{hv}{1-v^2}$ yields a plus sign,
  proved in `sphericalFirstIntegral_chiralAnsatz` and witnessed on-shell (satisfying
  `sphericalFirstIntegral = 0`) in `erratum_theta_integrated_phi_sign_counterexample`.
-/

namespace Papers.arxiv_2503_12426

open Real MeasureTheory Set

public section

/-- Integrated chiral azimuthal equation (Eq. `eq:Phi_integrated_dm`, line 248): for any $C^2$
solution $(\Theta, \Phi)$ of the spherical traveling-wave system with DM parameter $\lambda$,
$\frac{d}{d\xi}[\sin^2\Theta\,((1-v^2)\Phi' + hv)] = 2\lambda\sin^2\Theta\,\Theta'\,\sin\Phi$. -/
theorem deriv_phiAngularMomentum_dm (h lam v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h lam v Theta Phi) (xi : ℝ) :
    deriv (phiAngularMomentum h v Theta Phi) xi =
      2 * lam * Real.sin (Theta xi) ^ 2 * deriv Theta xi * Real.sin (Phi xi) := by
  have h1 : HasDerivAt (fun s ↦ Real.sin (Theta s) ^ 2)
      (2 * Real.sin (Theta xi) * Real.cos (Theta xi) * deriv Theta xi) xi := by
    have hs : HasDerivAt (fun s ↦ Real.sin (Theta s)) (Real.cos (Theta xi) * deriv Theta xi) xi :=
      (Real.hasDerivAt_sin (Theta xi)).comp xi (hTh1 xi).hasDerivAt
    exact ((hs.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp; ring)
  have h2 : HasDerivAt (fun s ↦ (1 - v ^ 2) * deriv Phi s + h * v)
      ((1 - v ^ 2) * iteratedDeriv 2 Phi xi) xi := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hPh2 xi).hasDerivAt.const_mul (1 - v ^ 2)).add_const (h * v)
  have hprod := (h1.mul h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ phiAngularMomentum_def h v Theta Phi s)
  rw [hprod.deriv]
  have hphiEq := ((satisfiesSphericalTravelingSystem_def h lam v Theta Phi).mp hsys xi).2
  linear_combination Real.sin (Theta xi) * hphiEq

/-- Chiral azimuthal perturbation ansatz $\Phi(\xi) = k(\xi - x_1) + \phi(\xi)$ from
Eq. (`eq:phi`), line 252. -/
noncomputable def chiralPhiAnsatz (h v x₁ : ℝ) (phi : ℝ → ℝ) (xi : ℝ) : ℝ :=
  travelingWallPhi h v x₁ xi + phi xi

lemma chiralPhiAnsatz_def (h v x₁ : ℝ) (phi : ℝ → ℝ) (xi : ℝ) :
    chiralPhiAnsatz h v x₁ phi xi = travelingWallPhi h v x₁ xi + phi xi := by
  unfold chiralPhiAnsatz; rfl

private lemma differentiable_chiralPhiAnsatz (h v x₁ : ℝ) (phi : ℝ → ℝ)
    (hPh1 : Differentiable ℝ phi) :
    Differentiable ℝ (chiralPhiAnsatz h v x₁ phi) := by
  have hfn : chiralPhiAnsatz h v x₁ phi =
      fun xi ↦ wallWavenumber h v * (xi - x₁) + phi xi := by
    funext xi
    rw [chiralPhiAnsatz_def, travelingWallPhi_def]
  rw [hfn]
  exact ((differentiable_id.sub_const x₁).const_mul (wallWavenumber h v)).add hPh1

lemma deriv_chiralPhiAnsatz (h v x₁ : ℝ) (phi : ℝ → ℝ)
    (hPh1 : Differentiable ℝ phi) (xi : ℝ) :
    deriv (chiralPhiAnsatz h v x₁ phi) xi = wallWavenumber h v + deriv phi xi := by
  have hlin : HasDerivAt (fun s ↦ wallWavenumber h v * (s - x₁)) (wallWavenumber h v) xi := by
    simpa using ((hasDerivAt_id xi).sub_const x₁).const_mul (wallWavenumber h v)
  have hd : HasDerivAt (chiralPhiAnsatz h v x₁ phi) (wallWavenumber h v + deriv phi xi) xi :=
    (hlin.add (hPh1 xi).hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        rw [chiralPhiAnsatz_def, travelingWallPhi_def]; rfl)
  exact hd.deriv

private lemma differentiable_deriv_chiralPhiAnsatz (h v x₁ : ℝ) (phi : ℝ → ℝ)
    (hPh1 : Differentiable ℝ phi) (hPh2 : Differentiable ℝ (deriv phi)) :
    Differentiable ℝ (deriv (chiralPhiAnsatz h v x₁ phi)) := by
  have hfn : deriv (chiralPhiAnsatz h v x₁ phi) = fun xi ↦ wallWavenumber h v + deriv phi xi :=
    funext (deriv_chiralPhiAnsatz h v x₁ phi hPh1)
  rw [hfn]
  exact (differentiable_const _).add hPh2

/-- Reduced azimuthal momentum balance (Eq. `eq:Phi-small_integrated_dm`, line 256): when
$1 - v^2 \neq 0$ and $(\Theta, k(\xi - x_1) + \phi(\xi))$ solves the spherical traveling-wave
system, $(1 - v^2)\frac{d}{d\xi}[\sin^2\Theta\,\phi'] =
2\lambda\sin^2\Theta\,\Theta'\,\sin(k(\xi - x_1) + \phi)$. -/
theorem deriv_chiralPhiMomentum (h lam v x₁ : ℝ) (hv : 1 - v ^ 2 ≠ 0)
    (Theta phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta)
    (hPh1 : Differentiable ℝ phi) (hPh2 : Differentiable ℝ (deriv phi))
    (hsys : SatisfiesSphericalTravelingSystem h lam v Theta (chiralPhiAnsatz h v x₁ phi))
    (xi : ℝ) :
    (1 - v ^ 2) * deriv (fun s ↦ Real.sin (Theta s) ^ 2 * deriv phi s) xi =
      2 * lam * Real.sin (Theta xi) ^ 2 * deriv Theta xi *
        Real.sin (wallWavenumber h v * (xi - x₁) + phi xi) := by
  have hmomEq : ∀ s : ℝ,
      phiAngularMomentum h v Theta (chiralPhiAnsatz h v x₁ phi) s =
        (1 - v ^ 2) * (Real.sin (Theta s) ^ 2 * deriv phi s) := by
    intro s
    rw [phiAngularMomentum_def, deriv_chiralPhiAnsatz h v x₁ phi hPh1 s, wallWavenumber_def]
    have hcancel : (1 - v ^ 2) * (-(h * v) / (1 - v ^ 2) + deriv phi s) + h * v =
        (1 - v ^ 2) * deriv phi s := by
      field_simp [hv]
      ring
    rw [hcancel]
    ring
  have hdiffProd : DifferentiableAt ℝ (fun s ↦ Real.sin (Theta s) ^ 2 * deriv phi s) xi :=
    (((Real.differentiable_sin.comp hTh1).pow 2).mul hPh2) xi
  have hderivEq : deriv (phiAngularMomentum h v Theta (chiralPhiAnsatz h v x₁ phi)) xi =
      (1 - v ^ 2) * deriv (fun s ↦ Real.sin (Theta s) ^ 2 * deriv phi s) xi := by
    have hd := (hdiffProd.hasDerivAt.const_mul (1 - v ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ hmomEq s)
    exact hd.deriv
  rw [← hderivEq,
    deriv_phiAngularMomentum_dm h lam v Theta (chiralPhiAnsatz h v x₁ phi)
      hTh1 (differentiable_deriv_chiralPhiAnsatz h v x₁ phi hPh1 hPh2) hsys xi,
    chiralPhiAnsatz_def, travelingWallPhi_def]

/-- Exact first integral under the chiral azimuthal ansatz $\Phi(\xi) = k(\xi - x_1) + \phi(\xi)$
(corrected form of Eq. `eq:Theta_integrated_phi`, line 261):
$\Theta'^2 - \left[\frac{1 - v^2 - h^2}{(1 - v^2)^2} +
\phi'\left(\frac{2hv}{1 - v^2} - \phi'\right)\right]\sin^2\Theta$. -/
theorem sphericalFirstIntegral_chiralAnsatz (h v x₁ : ℝ) (hv : 1 - v ^ 2 ≠ 0)
    (Theta phi : ℝ → ℝ) (hPh1 : Differentiable ℝ phi) (xi : ℝ) :
    sphericalFirstIntegral h v Theta (chiralPhiAnsatz h v x₁ phi) xi =
      deriv Theta xi ^ 2 -
        ((1 - v ^ 2 - h ^ 2) / (1 - v ^ 2) ^ 2 +
          deriv phi xi * (2 * h * v / (1 - v ^ 2) - deriv phi xi)) *
        Real.sin (Theta xi) ^ 2 := by
  rw [sphericalFirstIntegral_def, deriv_chiralPhiAnsatz h v x₁ phi hPh1 xi, wallWavenumber_def]
  congr 1
  congr 1
  field_simp [hv]
  ring

/-- Counterexample satisfying the input first-integral equation `sphericalFirstIntegral = 0`
at $\xi = 0$ while refuting the printed minus sign in Eq. (`eq:Theta_integrated_phi`), line 261:
for $h = 1/2$, $v = 1/2$, $x_1 = 0$, $\Theta(\xi) = \pi/2 + \frac{4}{5}\xi$, and
$\phi(\xi) = \frac{14}{15}\xi$, we have $h^2 + v^2 = 1/2 < 1$,
$\Phi'(0) = k + \phi'(0) = -\frac{1}{3} + \frac{14}{15} = \frac{3}{5}$,
`sphericalFirstIntegral h v Theta (chiralPhiAnsatz h v x₁ phi) 0 = 0`, and the true
Eq. (`eq:Theta_integrated_phi`) residual equals $0$, whereas the printed formula with a minus sign
in front of $\phi'\left(\frac{2hv}{1 - v^2} - \phi'\right)$ evaluates to $-112/225 \neq 0$. -/
theorem erratum_theta_integrated_phi_sign_counterexample :
    let h : ℝ := 1 / 2
    let v : ℝ := 1 / 2
    let x₁ : ℝ := 0
    let Theta : ℝ → ℝ := fun xi ↦ Real.pi / 2 + (4 / 5) * xi
    let phi : ℝ → ℝ := fun xi ↦ (14 / 15) * xi
    h ^ 2 + v ^ 2 < 1 ∧
    sphericalFirstIntegral h v Theta (chiralPhiAnsatz h v x₁ phi) 0 = 0 ∧
    deriv Theta 0 ^ 2 -
      ((1 - v ^ 2 - h ^ 2) / (1 - v ^ 2) ^ 2 +
        deriv phi 0 * (2 * h * v / (1 - v ^ 2) - deriv phi 0)) *
      Real.sin (Theta 0) ^ 2 = 0 ∧
    deriv Theta 0 ^ 2 -
      ((1 - v ^ 2 - h ^ 2) / (1 - v ^ 2) ^ 2 -
        deriv phi 0 * (2 * h * v / (1 - v ^ 2) - deriv phi 0)) *
      Real.sin (Theta 0) ^ 2 = -112 / 225 ∧
    (-112 / 225 : ℝ) ≠ 0 := by
  dsimp only
  have hv : (1 : ℝ) - (1 / 2) ^ 2 ≠ 0 := by norm_num
  have hPh1 : Differentiable ℝ (fun xi : ℝ ↦ (14 / 15 : ℝ) * xi) :=
    differentiable_id.const_mul _
  have hdTheta : deriv (fun xi : ℝ ↦ Real.pi / 2 + (4 / 5) * xi) 0 = 4 / 5 := by
    have hd : HasDerivAt (fun xi : ℝ ↦ Real.pi / 2 + (4 / 5) * xi) (4 / 5) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 / 5 : ℝ)).const_add (Real.pi / 2)
    exact hd.deriv
  have hdPhi : deriv (fun xi : ℝ ↦ (14 / 15 : ℝ) * xi) 0 = 14 / 15 := by
    have hd : HasDerivAt (fun xi : ℝ ↦ (14 / 15 : ℝ) * xi) (14 / 15) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (14 / 15 : ℝ)
    exact hd.deriv
  have hth0 : Real.sin ((fun xi : ℝ ↦ Real.pi / 2 + (4 / 5) * xi) 0) = 1 := by
    have h0 : Real.pi / 2 + (4 / 5 : ℝ) * (0 : ℝ) = Real.pi / 2 := by ring
    dsimp only
    rw [h0, Real.sin_pi_div_two]
  rw [sphericalFirstIntegral_chiralAnsatz (1 / 2) (1 / 2) 0 hv _ _ hPh1 0,
    hdTheta, hdPhi]
  have hsin0 : Real.sin (Real.pi / 2 + (4 / 5 : ℝ) * 0) = 1 := hth0
  rw [hsin0]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma two_exp_div_one_add_exp_sq_le (z : ℝ) :
    2 * Real.exp z / (1 + Real.exp z ^ 2) ≤ 2 * Real.exp (-|z|) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have hexp2 : 0 < Real.exp z ^ 2 := sq_pos_of_pos (Real.exp_pos z)
    have hden : Real.exp z ^ 2 ≤ 1 + Real.exp z ^ 2 := by linarith
    calc
      2 * Real.exp z / (1 + Real.exp z ^ 2)
        ≤ 2 * Real.exp z / Real.exp z ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hexp2 hden
      _ = 2 * Real.exp (-z) := by
          rw [sq, Real.exp_neg]
          field_simp [(Real.exp_pos z).ne']
  · rw [abs_of_nonpos hz, neg_neg]
    have hden : (1 : ℝ) ≤ 1 + Real.exp z ^ 2 := by
      have : 0 ≤ Real.exp z ^ 2 := sq_nonneg _
      linarith
    calc
      2 * Real.exp z / (1 + Real.exp z ^ 2)
        ≤ 2 * Real.exp z / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = 2 * Real.exp z := div_one _

private lemma abs_eq_one_of_sq_eq_one {sgn : ℝ} (hsgn : sgn ^ 2 = 1) : |sgn| = 1 := by
  have hsq : |sgn| ^ 2 = 1 := by
    rw [sq_abs]
    exact hsgn
  exact (sq_eq_one_iff.mp hsq).resolve_right (by have := abs_nonneg sgn; linarith)

/-- Global exponential tail bound $\sin\Theta_\pm(\xi) \le 2 e^{-|\xi - x_0|/\ell_w}$ for the
unperturbed traveling domain wall ($\sigma^2 = 1$, $h^2 + v^2 < 1$), sharpening the asymptotic
estimate in `main.tex`, lines 289--291. -/
theorem sin_travelingWallTheta_le_two_exp {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ xi : ℝ) :
    Real.sin (travelingWallTheta sgn h v x₀ xi) ≤
      2 * Real.exp (-|xi - x₀| / wallWidth h v) := by
  rw [sin_travelingWallTheta]
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have habs_sgn : |sgn| = 1 := abs_eq_one_of_sq_eq_one hsgn
  have habs_arg : |sgn * (xi - x₀) / wallWidth h v| = |xi - x₀| / wallWidth h v := by
    rw [abs_div, abs_mul, habs_sgn, one_mul, abs_of_pos hlw]
  calc
    2 * Real.exp (sgn * (xi - x₀) / wallWidth h v) /
        (1 + Real.exp (sgn * (xi - x₀) / wallWidth h v) ^ 2)
      ≤ 2 * Real.exp (-|sgn * (xi - x₀) / wallWidth h v|) :=
        two_exp_div_one_add_exp_sq_le _
    _ = 2 * Real.exp (-|xi - x₀| / wallWidth h v) := by
        rw [habs_arg, neg_div]

/-- Global exponential tail bound $|\Theta_\pm'(\xi)| \le \frac{2}{\ell_w} e^{-|\xi - x_0|/\ell_w}$
for the derivative of the unperturbed traveling domain wall (`main.tex`, lines 289--291). -/
theorem abs_deriv_travelingWallTheta_le {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ xi : ℝ) :
    |deriv (travelingWallTheta sgn h v x₀) xi| ≤
      (2 / wallWidth h v) * Real.exp (-|xi - x₀| / wallWidth h v) := by
  rw [deriv_travelingWallTheta, abs_mul, abs_div]
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have habs_sgn : |sgn| = 1 := abs_eq_one_of_sq_eq_one hsgn
  have hsin_pos : 0 < Real.sin (travelingWallTheta sgn h v x₀ xi) :=
    sin_travelingWallTheta_pos sgn h v x₀ xi
  rw [habs_sgn, abs_of_pos hlw, abs_of_pos hsin_pos]
  calc
    1 / wallWidth h v * Real.sin (travelingWallTheta sgn h v x₀ xi)
      ≤ 1 / wallWidth h v * (2 * Real.exp (-|xi - x₀| / wallWidth h v)) :=
        mul_le_mul_of_nonneg_left (sin_travelingWallTheta_le_two_exp hsgn hhv x₀ xi) (by positivity)
    _ = (2 / wallWidth h v) * Real.exp (-|xi - x₀| / wallWidth h v) := by ring

/-- First-order $O(\lambda)$ chiral forcing integrand
$\sin^2\Theta_0(\xi)\,\Theta_0'(\xi)\,\sin(k(\xi - x_1))$ appearing in
Eq. (`eq:phi-small_integral`), line 286. -/
noncomputable def chiralForcingIntegrand (sgn h v x₀ x₁ xi : ℝ) : ℝ :=
  Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 *
    deriv (travelingWallTheta sgn h v x₀) xi *
    Real.sin (wallWavenumber h v * (xi - x₁))

lemma chiralForcingIntegrand_def (sgn h v x₀ x₁ xi : ℝ) :
    chiralForcingIntegrand sgn h v x₀ x₁ xi =
      Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 *
        deriv (travelingWallTheta sgn h v x₀) xi *
        Real.sin (wallWavenumber h v * (xi - x₁)) := by
  unfold chiralForcingIntegrand; rfl

/-- Reflection symmetry $\sin\Theta_\pm(2x_0 - \xi) = \sin\Theta_\pm(\xi)$ of the unperturbed
domain wall around its center $x_0$. -/
theorem sin_travelingWallTheta_reflect (sgn h v x₀ xi : ℝ) :
    Real.sin (travelingWallTheta sgn h v x₀ (2 * x₀ - xi)) =
      Real.sin (travelingWallTheta sgn h v x₀ xi) := by
  rw [sin_travelingWallTheta, sin_travelingWallTheta]
  have harg : sgn * (2 * x₀ - xi - x₀) / wallWidth h v =
      -(sgn * (xi - x₀) / wallWidth h v) := by ring
  rw [harg, Real.exp_neg]
  set u := Real.exp (sgn * (xi - x₀) / wallWidth h v)
  have hu : u ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hu]
  ring

/-- Evenness $\Theta_\pm'(2x_0 - \xi) = \Theta_\pm'(\xi)$ of the unperturbed domain-wall slope
around its center $x_0$. -/
theorem deriv_travelingWallTheta_reflect (sgn h v x₀ xi : ℝ) :
    deriv (travelingWallTheta sgn h v x₀) (2 * x₀ - xi) =
      deriv (travelingWallTheta sgn h v x₀) xi := by
  rw [deriv_travelingWallTheta, deriv_travelingWallTheta,
    sin_travelingWallTheta_reflect]

/-- Pointwise exponential domination
$|\sin^2\Theta_0(\xi)\,\Theta_0'(\xi)\,\sin(k(\xi - x_1))| \le
\frac{8}{\ell_w} e^{-3|\xi - x_0|/\ell_w}$. -/
theorem abs_chiralForcingIntegrand_le {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ xi : ℝ) :
    |chiralForcingIntegrand sgn h v x₀ x₁ xi| ≤
      (8 / wallWidth h v) * Real.exp (-3 * |xi - x₀| / wallWidth h v) := by
  rw [chiralForcingIntegrand_def, abs_mul, abs_mul, abs_pow]
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hsin_nonneg : 0 ≤ Real.sin (travelingWallTheta sgn h v x₀ xi) :=
    (sin_travelingWallTheta_pos sgn h v x₀ xi).le
  have hsin_le : |Real.sin (travelingWallTheta sgn h v x₀ xi)| ≤
      2 * Real.exp (-|xi - x₀| / wallWidth h v) := by
    rw [abs_of_nonneg hsin_nonneg]
    exact sin_travelingWallTheta_le_two_exp hsgn hhv x₀ xi
  have hsin_sq : |Real.sin (travelingWallTheta sgn h v x₀ xi)| ^ 2 ≤
      4 * Real.exp (-2 * |xi - x₀| / wallWidth h v) := by
    calc
      |Real.sin (travelingWallTheta sgn h v x₀ xi)| ^ 2
        ≤ (2 * Real.exp (-|xi - x₀| / wallWidth h v)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      _ = 4 * (Real.exp (-|xi - x₀| / wallWidth h v) * Real.exp (-|xi - x₀| / wallWidth h v)) := by
          ring
      _ = 4 * Real.exp (-2 * |xi - x₀| / wallWidth h v) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hd_le := abs_deriv_travelingWallTheta_le hsgn hhv x₀ xi
  have hphi_le : |Real.sin (wallWavenumber h v * (xi - x₁))| ≤ 1 :=
    Real.abs_sin_le_one _
  calc
    |Real.sin (travelingWallTheta sgn h v x₀ xi)| ^ 2 *
        |deriv (travelingWallTheta sgn h v x₀) xi| *
        |Real.sin (wallWavenumber h v * (xi - x₁))|
      ≤ (4 * Real.exp (-2 * |xi - x₀| / wallWidth h v)) *
          ((2 / wallWidth h v) * Real.exp (-|xi - x₀| / wallWidth h v)) * 1 := by
        refine mul_le_mul (mul_le_mul hsin_sq hd_le (abs_nonneg _) (by positivity))
          hphi_le (abs_nonneg _) (by positivity)
    _ = (8 / wallWidth h v) *
          (Real.exp (-2 * |xi - x₀| / wallWidth h v) *
            Real.exp (-|xi - x₀| / wallWidth h v)) := by
        ring
    _ = (8 / wallWidth h v) * Real.exp (-3 * |xi - x₀| / wallWidth h v) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) := by
  have hIic : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hy]
    ring_nf
  have hIoi : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hy]
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

private lemma continuous_chiralForcingIntegrand (sgn h v x₀ x₁ : ℝ) :
    Continuous (chiralForcingIntegrand sgn h v x₀ x₁) := by
  have hfn : chiralForcingIntegrand sgn h v x₀ x₁ = fun xi ↦
      Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 *
        ((sgn / wallWidth h v) * Real.sin (travelingWallTheta sgn h v x₀ xi)) *
        Real.sin (wallWavenumber h v * (xi - x₁)) := by
    funext xi
    rw [chiralForcingIntegrand_def, deriv_travelingWallTheta]
  rw [hfn]
  have hth : Continuous (travelingWallTheta sgn h v x₀) := by
    have hthFn : travelingWallTheta sgn h v x₀ =
        fun xi ↦ 2 * Real.arctan (Real.exp (sgn * (xi - x₀) / wallWidth h v)) :=
      funext (travelingWallTheta_def sgn h v x₀)
    rw [hthFn]
    fun_prop
  have hsinTh : Continuous (fun xi ↦ Real.sin (travelingWallTheta sgn h v x₀ xi)) :=
    Real.continuous_sin.comp hth
  have hsinPh : Continuous (fun xi ↦ Real.sin (wallWavenumber h v * (xi - x₁))) := by
    fun_prop
  exact ((hsinTh.pow 2).mul (continuous_const.mul hsinTh)).mul hsinPh

/-- Lebesgue integrability on $\mathbb{R}$ of the first-order $O(\lambda)$ chiral forcing
integrand (Eq. `eq:phi-small_integral`, line 286) for $\sigma^2 = 1$ and $h^2 + v^2 < 1$. -/
theorem integrable_chiralForcingIntegrand {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ) :
    Integrable (chiralForcingIntegrand sgn h v x₀ x₁) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hc : 0 < 3 / wallWidth h v := div_pos (by norm_num) hlw
  have hdom0 : Integrable (fun xi : ℝ ↦
      (8 / wallWidth h v) * Real.exp (-3 * |xi - x₀| / wallWidth h v)) := by
    have hshift : Integrable (fun xi : ℝ ↦
        Real.exp (-(3 / wallWidth h v) * |xi - x₀|)) :=
      (integrable_exp_neg_mul_abs hc).comp_sub_right x₀
    have hrewrite : (fun xi : ℝ ↦
        (8 / wallWidth h v) * Real.exp (-3 * |xi - x₀| / wallWidth h v)) =
        fun xi ↦ (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * |xi - x₀|) := by
      funext xi
      congr 2
      ring
    rw [hrewrite]
    exact hshift.const_mul (8 / wallWidth h v)
  refine hdom0.mono' (continuous_chiralForcingIntegrand sgn h v x₀ x₁).aestronglyMeasurable
    (Filter.Eventually.of_forall fun xi ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_chiralForcingIntegrand_le hsgn hhv x₀ x₁ xi

/-- Oddness around the domain-wall center $x_0$ of the first-order $O(\lambda)$ chiral forcing
integrand whenever $x_1 = x_0 + m\pi/k$ for $m \in \mathbb{Z}$ and $k \neq 0$ (line 294). -/
theorem chiralForcingIntegrand_reflect_of_shift (sgn h v x₀ : ℝ)
    (hk : wallWavenumber h v ≠ 0) (m : ℤ) (xi : ℝ) :
    chiralForcingIntegrand sgn h v x₀ (x₀ + (m : ℝ) * (Real.pi / wallWavenumber h v))
        (2 * x₀ - xi) =
      -chiralForcingIntegrand sgn h v x₀ (x₀ + (m : ℝ) * (Real.pi / wallWavenumber h v)) xi := by
  rw [chiralForcingIntegrand_def, chiralForcingIntegrand_def,
    sin_travelingWallTheta_reflect, deriv_travelingWallTheta_reflect]
  set k := wallWavenumber h v
  have harg : k * (2 * x₀ - xi - (x₀ + (m : ℝ) * (Real.pi / k))) =
      -(k * (xi - (x₀ + (m : ℝ) * (Real.pi / k)))) + ((-2 * m : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hk]
    ring
  have hsin : Real.sin (k * (2 * x₀ - xi - (x₀ + (m : ℝ) * (Real.pi / k)))) =
      -Real.sin (k * (xi - (x₀ + (m : ℝ) * (Real.pi / k)))) := by
    rw [harg, Real.sin_add_int_mul_pi, Real.sin_neg]
    have heven : (-1 : ℝ) ^ (-2 * m) = 1 := by
      have hmul : (-2 * m : ℤ) = 2 * (-m) := by ring
      rw [hmul, zpow_mul]
      norm_num
    rw [heven, one_mul]
  rw [hsin]
  ring

private lemma integral_comp_sub_left_real (c : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, f (c - x)) = ∫ x : ℝ, f x := by
  have hsub : (fun x : ℝ ↦ f (c - x)) = fun x : ℝ ↦ f (c + (-x)) := by
    funext x
    rw [sub_eq_add_neg]
  rw [hsub]
  have hneg : (∫ x : ℝ, f (c + (-x))) = ∫ x : ℝ, f (c + x) := by
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hmap := hemb.integral_map (μ := volume) (fun x : ℝ ↦ f (c + x))
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    exact hmap.symm
  rw [hneg, integral_add_left_eq_self]

/-- Exact vanishing of the total $O(\lambda)$ chiral forcing integral
$\int_{-\infty}^{\infty} \sin^2\Theta_0(\xi)\,\Theta_0'(\xi)\,\sin(k(\xi - x_1))\,d\xi = 0$
whenever $x_1 = x_0 + m\pi/k$ for $m \in \mathbb{Z}$ and $k \neq 0$ (Eq. `eq:phi-small_integral`
and line 294). -/
theorem integral_chiralForcingIntegrand_eq_zero_of_shift (sgn h v x₀ : ℝ)
    (hk : wallWavenumber h v ≠ 0) (m : ℤ) :
    ∫ xi : ℝ,
      chiralForcingIntegrand sgn h v x₀ (x₀ + (m : ℝ) * (Real.pi / wallWavenumber h v)) xi = 0 := by
  set f := chiralForcingIntegrand sgn h v x₀ (x₀ + (m : ℝ) * (Real.pi / wallWavenumber h v))
  have hrefl : ∫ xi : ℝ, f xi = ∫ xi : ℝ, f (2 * x₀ - xi) :=
    (integral_comp_sub_left_real (2 * x₀) f).symm
  have hodd : ∫ xi : ℝ, f (2 * x₀ - xi) = -∫ xi : ℝ, f xi := by
    have hfun : (fun xi : ℝ ↦ f (2 * x₀ - xi)) = fun xi : ℝ ↦ -f xi :=
      funext (chiralForcingIntegrand_reflect_of_shift sgn h v x₀ hk m)
    rw [hfun, MeasureTheory.integral_neg]
  linarith

/-- Center-aligned case $x_1 = x_0$ ($m = 0$) of the vanishing $O(\lambda)$ chiral forcing
integral (line 294), holding for all $h, v \in \mathbb{R}$. -/
theorem integral_chiralForcingIntegrand_eq_zero_self (sgn h v x₀ : ℝ) :
    ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ x₀ xi = 0 := by
  set f := chiralForcingIntegrand sgn h v x₀ x₀
  have hoddFun : ∀ xi : ℝ, f (2 * x₀ - xi) = -f xi := by
    intro xi
    dsimp only [f]
    rw [chiralForcingIntegrand_def, chiralForcingIntegrand_def,
      sin_travelingWallTheta_reflect, deriv_travelingWallTheta_reflect]
    have harg : wallWavenumber h v * (2 * x₀ - xi - x₀) =
        -(wallWavenumber h v * (xi - x₀)) := by ring
    rw [harg, Real.sin_neg]
    ring
  have hrefl : ∫ xi : ℝ, f xi = ∫ xi : ℝ, f (2 * x₀ - xi) :=
    (integral_comp_sub_left_real (2 * x₀) f).symm
  have hodd : ∫ xi : ℝ, f (2 * x₀ - xi) = -∫ xi : ℝ, f xi := by
    have hfun : (fun xi : ℝ ↦ f (2 * x₀ - xi)) = fun xi : ℝ ↦ -f xi := funext hoddFun
    rw [hfun, MeasureTheory.integral_neg]
  linarith

/-- Half-wavelength shifted case $x_1 = x_0 + \pi/k$ ($m = 1$) of the vanishing $O(\lambda)$
chiral forcing integral (line 294). -/
theorem integral_chiralForcingIntegrand_eq_zero_add_pi_div (sgn h v x₀ : ℝ)
    (hk : wallWavenumber h v ≠ 0) :
    ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ (x₀ + Real.pi / wallWavenumber h v) xi = 0 := by
  have h1 : x₀ + Real.pi / wallWavenumber h v =
      x₀ + ((1 : ℤ) : ℝ) * (Real.pi / wallWavenumber h v) := by
    simp
  rw [h1]
  exact integral_chiralForcingIntegrand_eq_zero_of_shift sgn h v x₀ hk 1

/-- Negative half-wavelength shifted case $x_1 = x_0 - \pi/k$ ($m = -1$) of the vanishing
$O(\lambda)$ chiral forcing integral (line 294). -/
theorem integral_chiralForcingIntegrand_eq_zero_sub_pi_div (sgn h v x₀ : ℝ)
    (hk : wallWavenumber h v ≠ 0) :
    ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ (x₀ - Real.pi / wallWavenumber h v) xi = 0 := by
  have hm1 : x₀ - Real.pi / wallWavenumber h v =
      x₀ + ((-1 : ℤ) : ℝ) * (Real.pi / wallWavenumber h v) := by
    simp [sub_eq_add_neg]
  rw [hm1]
  exact integral_chiralForcingIntegrand_eq_zero_of_shift sgn h v x₀ hk (-1)

/-! ### First-order phase correction $\phi_1'$ (Eq. `eq:phi-small_integral`) and boundary decay -/

/-- First-order $O(\lambda)$ azimuthal slope correction
$$
  \phi_1'(\xi)
  = \frac{2}{(1 - v^2)\sin^2\Theta_0(\xi)}
    \int_{-\infty}^{\xi} \sin^2\Theta_0(\eta)\,\Theta_0'(\eta)\,\sin(k(\eta - x_1))\,d\eta
$$
solving the linearized chiral azimuthal equation (`eq:phi-small_integral`, line 286) with
$\sin^2\Theta_0(\xi)\,\phi_1'(\xi) \to 0$ as $\xi \to -\infty$. -/
noncomputable def chiralFirstOrderPhiDeriv (sgn h v x₀ x₁ xi : ℝ) : ℝ :=
  (2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)) *
    ∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta

lemma chiralFirstOrderPhiDeriv_def (sgn h v x₀ x₁ xi : ℝ) :
    chiralFirstOrderPhiDeriv sgn h v x₀ x₁ xi =
      (2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)) *
        ∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta := by
  unfold chiralFirstOrderPhiDeriv; rfl

/-- The running-integral solution `chiralFirstOrderPhiDeriv` satisfies the integral balance
Eq. (`eq:phi-small_integral`):
$\sin^2\Theta_0(\xi)\,\phi_1'(\xi) = \frac{2}{1 - v^2}\int_{-\infty}^\xi
\sin^2\Theta_0(\eta)\,\Theta_0'(\eta)\,\sin(k(\eta - x_1))\,d\eta$,
and differentiates to the linearized chiral equation
$(1 - v^2)\frac{d}{d\xi}[\sin^2\Theta_0(\xi)\,\phi_1'(\xi)] =
2\sin^2\Theta_0(\xi)\,\Theta_0'(\xi)\,\sin(k(\xi - x_1))$. -/
theorem hasDerivAt_chiralFirstOrderPhiMomentum {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ xi : ℝ) :
    (Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 *
        chiralFirstOrderPhiDeriv sgn h v x₀ x₁ xi =
      (2 / (1 - v ^ 2)) * ∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta) ∧
    HasDerivAt
      (fun s ↦ (1 - v ^ 2) *
        (Real.sin (travelingWallTheta sgn h v x₀ s) ^ 2 *
          chiralFirstOrderPhiDeriv sgn h v x₀ x₁ s))
      (2 * chiralForcingIntegrand sgn h v x₀ x₁ xi) xi := by
  have hv_pos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_add_sq_lt_one hhv
  have hsin_ne : ∀ s : ℝ, Real.sin (travelingWallTheta sgn h v x₀ s) ≠ 0 := fun s ↦
    (sin_travelingWallTheta_pos sgn h v x₀ s).ne'
  have hbal : ∀ s : ℝ,
      (1 - v ^ 2) * (Real.sin (travelingWallTheta sgn h v x₀ s) ^ 2 *
          chiralFirstOrderPhiDeriv sgn h v x₀ x₁ s) =
        2 * ∫ eta in Iic s, chiralForcingIntegrand sgn h v x₀ x₁ eta := fun s ↦ by
    rw [chiralFirstOrderPhiDeriv_def]
    have hsin_ne_s : Real.sin (travelingWallTheta sgn h v x₀ s) ≠ 0 := hsin_ne s
    have hsin2 : Real.sin (travelingWallTheta sgn h v x₀ s) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne_s
    have h1v2 : 1 - v ^ 2 ≠ 0 := hv_pos.ne'
    field_simp [h1v2, hsin2]
  have hbal1 :
      Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 *
          chiralFirstOrderPhiDeriv sgn h v x₀ x₁ xi =
        (2 / (1 - v ^ 2)) * ∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta := by
    rw [chiralFirstOrderPhiDeriv_def]
    have hsin_ne_xi : Real.sin (travelingWallTheta sgn h v x₀ xi) ≠ 0 := hsin_ne xi
    have hsin2 : Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne_xi
    have h1v2 : 1 - v ^ 2 ≠ 0 := hv_pos.ne'
    field_simp [h1v2, hsin2]
  have hint : Integrable (chiralForcingIntegrand sgn h v x₀ x₁) :=
    integrable_chiralForcingIntegrand hsgn hhv x₀ x₁
  have hcont : Continuous (chiralForcingIntegrand sgn h v x₀ x₁) :=
    continuous_chiralForcingIntegrand sgn h v x₀ x₁
  have hderivI :
      HasDerivAt (fun s ↦ ∫ eta in Iic s, chiralForcingIntegrand sgn h v x₀ x₁ eta)
        (chiralForcingIntegrand sgn h v x₀ x₁ xi) xi := by
    have hfixed : ∀ s : ℝ,
        (∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta) +
            ∫ eta in xi..s, chiralForcingIntegrand sgn h v x₀ x₁ eta =
          ∫ eta in Iic s, chiralForcingIntegrand sgn h v x₀ x₁ eta := fun s ↦ by
      rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
      ring
    have hvar :
        HasDerivAt (fun s ↦ (∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta) +
            ∫ eta in xi..s, chiralForcingIntegrand sgn h v x₀ x₁ eta)
          (chiralForcingIntegrand sgn h v x₀ x₁ xi) xi := by
      have hint_xx : IntervalIntegrable (chiralForcingIntegrand sgn h v x₀ x₁) volume xi xi :=
        hint.intervalIntegrable
      have hsub := intervalIntegral.integral_hasDerivAt_right
        hint_xx (hcont.stronglyMeasurableAtFilter volume (nhds xi)) hcont.continuousAt
      exact hsub.const_add _
    have hfixed' : ∀ s : ℝ,
        (∫ eta in Iic s, chiralForcingIntegrand sgn h v x₀ x₁ eta) =
          (∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta) +
            ∫ eta in xi..s, chiralForcingIntegrand sgn h v x₀ x₁ eta := fun s ↦
      (hfixed s).symm
    exact hvar.congr_of_eventuallyEq (Filter.Eventually.of_forall hfixed')
  exact ⟨hbal1, (hderivI.const_mul 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ hbal s)⟩

private lemma exp_abs_le_sin_travelingWallTheta {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ xi : ℝ) :
    Real.exp (-|xi - x₀| / wallWidth h v) ≤
      Real.sin (travelingWallTheta sgn h v x₀ xi) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have habs_sgn : |sgn| = 1 := abs_eq_one_of_sq_eq_one hsgn
  have habs_z : |sgn * (xi - x₀) / wallWidth h v| = |xi - x₀| / wallWidth h v := by
    rw [abs_div, abs_mul, habs_sgn, one_mul, abs_of_pos hlw]
  rw [sin_travelingWallTheta, neg_div, ← habs_z]
  set z := sgn * (xi - x₀) / wallWidth h v
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have h1le : 1 ≤ Real.exp z ^ 2 := one_le_pow₀ (Real.one_le_exp hz)
    have hden : 1 + Real.exp z ^ 2 ≤ 2 * Real.exp z ^ 2 := by linarith
    have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    calc
      Real.exp (-z) = (2 * Real.exp z) / (2 * Real.exp z ^ 2) := by
        rw [Real.exp_neg]; field_simp [hexp_pos.ne']
      _ ≤ (2 * Real.exp z) / (1 + Real.exp z ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · rw [abs_of_nonpos hz, neg_neg]
    have hexp_le : Real.exp z ^ 2 ≤ 1 := by
      have h1 : Real.exp z ≤ 1 := Real.exp_le_one_iff.mpr hz
      have h0 : 0 ≤ Real.exp z := (Real.exp_pos z).le
      nlinarith
    have hden : 1 + Real.exp z ^ 2 ≤ 2 := by linarith
    calc
      Real.exp z = (2 * Real.exp z) / 2 := by ring
      _ ≤ (2 * Real.exp z) / (1 + Real.exp z ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma norm_integral_Iic_chiralForcing_le {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ xi : ℝ) (hxi : xi ≤ x₀) :
    ‖∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
      (8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hc : 0 < 3 / wallWidth h v := div_pos (by norm_num) hlw
  have hint : Integrable (chiralForcingIntegrand sgn h v x₀ x₁) :=
    integrable_chiralForcingIntegrand hsgn hhv x₀ x₁
  have hbound_dom : IntegrableOn (fun eta : ℝ ↦
      (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀))) (Iic xi) := by
    have heq : (fun eta : ℝ ↦ (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀))) =
        fun eta ↦ (8 / wallWidth h v * Real.exp (-(3 / wallWidth h v) * x₀)) *
          Real.exp ((3 / wallWidth h v) * eta) := by
      funext eta
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact (integrableOn_exp_mul_Iic hc xi).const_mul _
  have hle : ∀ eta ∈ Iic xi,
      ‖chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
        (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀)) := by
    intro eta heta
    rw [Real.norm_eq_abs]
    have heta_neg : eta - x₀ ≤ 0 := by linarith [mem_Iic.mp heta]
    calc
      |chiralForcingIntegrand sgn h v x₀ x₁ eta|
        ≤ (8 / wallWidth h v) * Real.exp (-3 * |eta - x₀| / wallWidth h v) :=
          abs_chiralForcingIntegrand_le hsgn hhv x₀ x₁ eta
      _ = (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀)) := by
          rw [abs_of_nonpos heta_neg]; congr 2; ring
  have heval : (∫ eta in Iic xi,
      (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀))) =
      (8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v) := by
    have heq : (fun eta : ℝ ↦ (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀))) =
        fun eta ↦ (8 / wallWidth h v * Real.exp (-(3 / wallWidth h v) * x₀)) *
          Real.exp ((3 / wallWidth h v) * eta) := by
      funext eta; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq, integral_const_mul, integral_exp_mul_Iic hc xi]
    calc
      8 / wallWidth h v * Real.exp (-(3 / wallWidth h v) * x₀) *
          (Real.exp (3 / wallWidth h v * xi) / (3 / wallWidth h v))
        = (8 / wallWidth h v / (3 / wallWidth h v)) *
            (Real.exp (-(3 / wallWidth h v) * x₀) * Real.exp (3 / wallWidth h v * xi)) := by ring
      _ = (8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v) := by
          rw [← Real.exp_add, show -(3 / wallWidth h v) * x₀ + 3 / wallWidth h v * xi =
            3 * (xi - x₀) / wallWidth h v by ring]
          have h83 : 8 / wallWidth h v / (3 / wallWidth h v) = (8 / 3 : ℝ) := by
            field_simp [hlw.ne']
          rw [h83]
  have hle_eval :
      ‖∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
        ∫ eta in Iic xi, (8 / wallWidth h v) * Real.exp ((3 / wallWidth h v) * (eta - x₀)) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    exact setIntegral_mono_on (hint.norm.integrableOn) hbound_dom measurableSet_Iic hle
  linarith

private lemma norm_integral_Ioi_chiralForcing_le {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ xi : ℝ) (hxi : x₀ ≤ xi) :
    ‖∫ eta in Ioi xi, chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
      (8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hc_neg : -(3 / wallWidth h v) < 0 := neg_lt_zero.mpr (div_pos (by norm_num) hlw)
  have hint : Integrable (chiralForcingIntegrand sgn h v x₀ x₁) :=
    integrable_chiralForcingIntegrand hsgn hhv x₀ x₁
  have hbound_dom : IntegrableOn (fun eta : ℝ ↦
      (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀))) (Ioi xi) := by
    have heq : (fun eta : ℝ ↦ (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀))) =
        fun eta ↦ (8 / wallWidth h v * Real.exp ((3 / wallWidth h v) * x₀)) *
          Real.exp (-(3 / wallWidth h v) * eta) := by
      funext eta; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact (integrableOn_exp_mul_Ioi hc_neg xi).const_mul _
  have hle : ∀ eta ∈ Ioi xi,
      ‖chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
        (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀)) := by
    intro eta heta
    rw [Real.norm_eq_abs]
    have heta_pos : 0 ≤ eta - x₀ := by linarith [mem_Ioi.mp heta]
    calc
      |chiralForcingIntegrand sgn h v x₀ x₁ eta|
        ≤ (8 / wallWidth h v) * Real.exp (-3 * |eta - x₀| / wallWidth h v) :=
          abs_chiralForcingIntegrand_le hsgn hhv x₀ x₁ eta
      _ = (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀)) := by
          rw [abs_of_nonneg heta_pos]; congr 2; ring
  have heval : (∫ eta in Ioi xi,
      (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀))) =
      (8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v) := by
    have heq : (fun eta : ℝ ↦ (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀))) =
        fun eta ↦ (8 / wallWidth h v * Real.exp ((3 / wallWidth h v) * x₀)) *
          Real.exp (-(3 / wallWidth h v) * eta) := by
      funext eta; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq, integral_const_mul, integral_exp_mul_Ioi hc_neg xi]
    calc
      8 / wallWidth h v * Real.exp (3 / wallWidth h v * x₀) *
          (-Real.exp (-(3 / wallWidth h v) * xi) / -(3 / wallWidth h v))
        = (8 / wallWidth h v / (3 / wallWidth h v)) *
            (Real.exp (3 / wallWidth h v * x₀) * Real.exp (-(3 / wallWidth h v) * xi)) := by ring
      _ = (8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v) := by
          rw [← Real.exp_add, show 3 / wallWidth h v * x₀ + -(3 / wallWidth h v) * xi =
            -3 * (xi - x₀) / wallWidth h v by ring]
          have h83 : 8 / wallWidth h v / (3 / wallWidth h v) = (8 / 3 : ℝ) := by
            field_simp [hlw.ne']
          rw [h83]
  have hle_eval :
      ‖∫ eta in Ioi xi, chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
        ∫ eta in Ioi xi, (8 / wallWidth h v) * Real.exp (-(3 / wallWidth h v) * (eta - x₀)) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    exact setIntegral_mono_on (hint.norm.integrableOn) hbound_dom measurableSet_Ioi hle
  linarith

/-- As $\xi \to -\infty$, the first-order phase correction slope `chiralFirstOrderPhiDeriv`
decays exponentially to $0$ (for all $x_1$, since the tail integral behaves as
$O(e^{3(\xi - x_0)/\ell_w})$ while $\sin^2\Theta_0(\xi) \ge e^{2(\xi - x_0)/\ell_w}$). -/
theorem tendsto_chiralFirstOrderPhiDeriv_atBot {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ) :
    Filter.Tendsto (chiralFirstOrderPhiDeriv sgn h v x₀ x₁) Filter.atBot (nhds 0) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hv_pos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_add_sq_lt_one hhv
  have hbound : ∀ᶠ xi in Filter.atBot,
      ‖chiralFirstOrderPhiDeriv sgn h v x₀ x₁ xi‖ ≤
        (16 / (3 * (1 - v ^ 2))) * Real.exp ((xi - x₀) / wallWidth h v) := by
    refine Filter.eventually_atBot.mpr ⟨x₀, fun xi hxi ↦ ?_⟩
    have hxi_neg : xi - x₀ ≤ 0 := sub_nonpos.mpr hxi
    have hsin_lb : Real.exp ((xi - x₀) / wallWidth h v) ≤
        Real.sin (travelingWallTheta sgn h v x₀ xi) := by
      have h1 := exp_abs_le_sin_travelingWallTheta hsgn hhv x₀ xi
      rwa [abs_of_nonpos hxi_neg, neg_neg] at h1
    have hsin2_lb : Real.exp (2 * (xi - x₀) / wallWidth h v) ≤
        Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 := by
      calc
        Real.exp (2 * (xi - x₀) / wallWidth h v)
          = Real.exp ((xi - x₀) / wallWidth h v) * Real.exp ((xi - x₀) / wallWidth h v) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp ((xi - x₀) / wallWidth h v) ^ 2 := by ring
        _ ≤ Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hsin_lb 2
    have hint_le := norm_integral_Iic_chiralForcing_le hsgn hhv x₀ x₁ xi hxi
    rw [chiralFirstOrderPhiDeriv_def, Real.norm_eq_abs, abs_mul]
    have hpref :
        |2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)| ≤
          (2 / (1 - v ^ 2)) * Real.exp (-2 * (xi - x₀) / wallWidth h v) := by
      rw [abs_of_nonneg (by positivity)]
      calc
        2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)
          ≤ 2 / ((1 - v ^ 2) * Real.exp (2 * (xi - x₀) / wallWidth h v)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hsin2_lb hv_pos.le)
        _ = (2 / (1 - v ^ 2)) * Real.exp (-2 * (xi - x₀) / wallWidth h v) := by
            rw [show -2 * (xi - x₀) / wallWidth h v = -(2 * (xi - x₀) / wallWidth h v) by ring,
              Real.exp_neg]
            field_simp [hv_pos.ne']
    have hexp_comb :
        (2 / (1 - v ^ 2)) * Real.exp (-2 * (xi - x₀) / wallWidth h v) *
            ((8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v)) =
          (16 / (3 * (1 - v ^ 2))) * Real.exp ((xi - x₀) / wallWidth h v) := by
      have hmul : Real.exp (-2 * (xi - x₀) / wallWidth h v) *
            Real.exp (3 * (xi - x₀) / wallWidth h v) =
          Real.exp ((xi - x₀) / wallWidth h v) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (2 / (1 - v ^ 2)) * Real.exp (-2 * (xi - x₀) / wallWidth h v) *
            ((8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v))
          = (16 / (3 * (1 - v ^ 2))) *
              (Real.exp (-2 * (xi - x₀) / wallWidth h v) *
                Real.exp (3 * (xi - x₀) / wallWidth h v)) := by
            field_simp [hv_pos.ne']; ring
        _ = (16 / (3 * (1 - v ^ 2))) * Real.exp ((xi - x₀) / wallWidth h v) := by rw [hmul]
    calc
      |2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)| *
          |∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta|
        ≤ ((2 / (1 - v ^ 2)) * Real.exp (-2 * (xi - x₀) / wallWidth h v)) *
            ((8 / 3) * Real.exp (3 * (xi - x₀) / wallWidth h v)) :=
          mul_le_mul hpref hint_le (abs_nonneg _) (by positivity)
      _ = (16 / (3 * (1 - v ^ 2))) * Real.exp ((xi - x₀) / wallWidth h v) := hexp_comb
  have hargBot : Filter.Tendsto (fun xi ↦ (xi - x₀) / wallWidth h v) Filter.atBot Filter.atBot :=
    ((Filter.tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀))).congr
      (fun xi ↦ by simp [sub_eq_add_neg])).atBot_div_const hlw
  have hlim : Filter.Tendsto
      (fun xi ↦ (16 / (3 * (1 - v ^ 2))) * Real.exp ((xi - x₀) / wallWidth h v))
      Filter.atBot (nhds 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp hargBot).const_mul (16 / (3 * (1 - v ^ 2)))
    simpa using h1
  exact squeeze_zero_norm' hbound hlim

/-- As $\xi \to +\infty$, whenever the total $O(\lambda)$ forcing integral vanishes (e.g.
$x_1 = x_0 + m\pi/k$ with $m \in \mathbb{Z}$, line 294), the first-order phase correction slope
`chiralFirstOrderPhiDeriv` decays exponentially to $0$ (combining
$\int_{-\infty}^\xi = -\int_\xi^\infty$ of order $O(e^{-3(\xi - x_0)/\ell_w})$ with
$\sin^2\Theta_0(\xi) \ge e^{-2(\xi - x_0)/\ell_w}$). -/
theorem tendsto_chiralFirstOrderPhiDeriv_atTop_of_integral_zero {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ)
    (htot : ∫ eta : ℝ, chiralForcingIntegrand sgn h v x₀ x₁ eta = 0) :
    Filter.Tendsto (chiralFirstOrderPhiDeriv sgn h v x₀ x₁) Filter.atTop (nhds 0) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hv_pos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_add_sq_lt_one hhv
  have hint : Integrable (chiralForcingIntegrand sgn h v x₀ x₁) :=
    integrable_chiralForcingIntegrand hsgn hhv x₀ x₁
  have htail_eq : ∀ xi : ℝ,
      ∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta =
        -(∫ eta in Ioi xi, chiralForcingIntegrand sgn h v x₀ x₁ eta) := fun xi ↦ by
    have hsplit := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn
      (b := xi)
    linarith [htot]
  have hbound : ∀ᶠ xi in Filter.atTop,
      ‖chiralFirstOrderPhiDeriv sgn h v x₀ x₁ xi‖ ≤
        (16 / (3 * (1 - v ^ 2))) * Real.exp (-(xi - x₀) / wallWidth h v) := by
    refine Filter.eventually_atTop.mpr ⟨x₀, fun xi hxi ↦ ?_⟩
    have hxi_pos : 0 ≤ xi - x₀ := sub_nonneg.mpr hxi
    have hsin_lb : Real.exp (-(xi - x₀) / wallWidth h v) ≤
        Real.sin (travelingWallTheta sgn h v x₀ xi) := by
      have h1 := exp_abs_le_sin_travelingWallTheta hsgn hhv x₀ xi
      rwa [abs_of_nonneg hxi_pos] at h1
    have hsin2_lb : Real.exp (-2 * (xi - x₀) / wallWidth h v) ≤
        Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 := by
      calc
        Real.exp (-2 * (xi - x₀) / wallWidth h v)
          = Real.exp (-(xi - x₀) / wallWidth h v) * Real.exp (-(xi - x₀) / wallWidth h v) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (-(xi - x₀) / wallWidth h v) ^ 2 := by ring
        _ ≤ Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hsin_lb 2
    have hint_le : ‖∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta‖ ≤
        (8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v) := by
      rw [htail_eq xi, norm_neg]
      exact norm_integral_Ioi_chiralForcing_le hsgn hhv x₀ x₁ xi hxi
    rw [chiralFirstOrderPhiDeriv_def, Real.norm_eq_abs, abs_mul]
    have hpref :
        |2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)| ≤
          (2 / (1 - v ^ 2)) * Real.exp (2 * (xi - x₀) / wallWidth h v) := by
      rw [abs_of_nonneg (by positivity)]
      calc
        2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)
          ≤ 2 / ((1 - v ^ 2) * Real.exp (-2 * (xi - x₀) / wallWidth h v)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hsin2_lb hv_pos.le)
        _ = (2 / (1 - v ^ 2)) * Real.exp (2 * (xi - x₀) / wallWidth h v) := by
            rw [show -2 * (xi - x₀) / wallWidth h v = -(2 * (xi - x₀) / wallWidth h v) by ring,
              Real.exp_neg]
            field_simp [hv_pos.ne']
    have hexp_comb :
        (2 / (1 - v ^ 2)) * Real.exp (2 * (xi - x₀) / wallWidth h v) *
            ((8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v)) =
          (16 / (3 * (1 - v ^ 2))) * Real.exp (-(xi - x₀) / wallWidth h v) := by
      have hmul : Real.exp (2 * (xi - x₀) / wallWidth h v) *
            Real.exp (-3 * (xi - x₀) / wallWidth h v) =
          Real.exp (-(xi - x₀) / wallWidth h v) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (2 / (1 - v ^ 2)) * Real.exp (2 * (xi - x₀) / wallWidth h v) *
            ((8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v))
          = (16 / (3 * (1 - v ^ 2))) *
              (Real.exp (2 * (xi - x₀) / wallWidth h v) *
                Real.exp (-3 * (xi - x₀) / wallWidth h v)) := by
            field_simp [hv_pos.ne']; ring
        _ = (16 / (3 * (1 - v ^ 2))) * Real.exp (-(xi - x₀) / wallWidth h v) := by rw [hmul]
    calc
      |2 / ((1 - v ^ 2) * Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2)| *
          |∫ eta in Iic xi, chiralForcingIntegrand sgn h v x₀ x₁ eta|
        ≤ ((2 / (1 - v ^ 2)) * Real.exp (2 * (xi - x₀) / wallWidth h v)) *
            ((8 / 3) * Real.exp (-3 * (xi - x₀) / wallWidth h v)) :=
          mul_le_mul hpref hint_le (abs_nonneg _) (by positivity)
      _ = (16 / (3 * (1 - v ^ 2))) * Real.exp (-(xi - x₀) / wallWidth h v) := hexp_comb
  have hargTop :
      Filter.Tendsto (fun xi ↦ -(xi - x₀) / wallWidth h v) Filter.atTop Filter.atBot := by
    have hpos : Filter.Tendsto (fun xi ↦ (xi - x₀) / wallWidth h v) Filter.atTop Filter.atTop :=
      ((Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).congr
        (fun xi ↦ by simp [sub_eq_add_neg])).atTop_div_const hlw
    exact (Filter.tendsto_neg_atTop_atBot.comp hpos).congr fun xi ↦ by
      dsimp only [Function.comp_def]; ring
  have hlim : Filter.Tendsto
      (fun xi ↦ (16 / (3 * (1 - v ^ 2))) * Real.exp (-(xi - x₀) / wallWidth h v))
      Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp hargTop).const_mul (16 / (3 * (1 - v ^ 2)))
    simpa using h1
  exact squeeze_zero_norm' hbound hlim

/-- Combined boundary decay at both $\xi \to \pm\infty$ for $x_1 = x_0 + m\pi/k$
($m \in \mathbb{Z}$, line 294): `chiralFirstOrderPhiDeriv` tends to $0$ at both `atTop` and
`atBot`. -/
theorem tendsto_chiralFirstOrderPhiDeriv_of_shift {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ : ℝ)
    (hk : wallWavenumber h v ≠ 0) (m : ℤ) :
    let x₁ := x₀ + (m : ℝ) * (Real.pi / wallWavenumber h v)
    Filter.Tendsto (chiralFirstOrderPhiDeriv sgn h v x₀ x₁) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (chiralFirstOrderPhiDeriv sgn h v x₀ x₁) Filter.atBot (nhds 0) :=
  ⟨tendsto_chiralFirstOrderPhiDeriv_atTop_of_integral_zero hsgn hhv x₀ _
      (integral_chiralForcingIntegrand_eq_zero_of_shift sgn h v x₀ hk m),
    tendsto_chiralFirstOrderPhiDeriv_atBot hsgn hhv x₀ _⟩

/-- Necessity converse for Eq. (`eq:phi-small_integral`): any differentiable first-order slope
correction $\psi$ solving $(1 - v^2)(\sin^2\Theta_0\,\psi)' = 2\,\mathrm{integrand}$ whose
weighted momentum $\sin^2\Theta_0\,\psi$ (in particular, bounded $\psi$ since $\sin\Theta_0 \to 0$)
vanishes as $\xi \to \pm\infty$ forces the total $O(\lambda)$ chiral forcing integral to be $0$. -/
theorem integral_chiralForcingIntegrand_eq_zero_of_decay {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ) (psi : ℝ → ℝ)
    (hode : ∀ xi : ℝ,
      HasDerivAt (fun s ↦ (1 - v ^ 2) * (Real.sin (travelingWallTheta sgn h v x₀ s) ^ 2 * psi s))
        (2 * chiralForcingIntegrand sgn h v x₀ x₁ xi) xi)
    (hTop : Filter.Tendsto (fun xi ↦ Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 * psi xi)
      Filter.atTop (nhds 0))
    (hBot : Filter.Tendsto (fun xi ↦ Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 * psi xi)
      Filter.atBot (nhds 0)) :
    ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ x₁ xi = 0 := by
  have hint : Integrable (chiralForcingIntegrand sgn h v x₀ x₁) :=
    integrable_chiralForcingIntegrand hsgn hhv x₀ x₁
  have hcont : Continuous (chiralForcingIntegrand sgn h v x₀ x₁) :=
    continuous_chiralForcingIntegrand sgn h v x₀ x₁
  let F : ℝ → ℝ := fun s ↦ (1 - v ^ 2) * (Real.sin (travelingWallTheta sgn h v x₀ s) ^ 2 * psi s)
  have hFT : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using hTop.const_mul (1 - v ^ 2)
  have hFB : Filter.Tendsto F Filter.atBot (nhds 0) := by
    simpa [F] using hBot.const_mul (1 - v ^ 2)
  have hpair : ∀ a b : ℝ,
      2 * ∫ xi in a..b, chiralForcingIntegrand sgn h v x₀ x₁ xi = F b - F a := fun a b ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun xi _ ↦ hode xi)
      ((hcont.const_mul 2).intervalIntegrable a b)
    simpa [intervalIntegral.integral_const_mul] using hftc
  have hlimInt :
      Filter.Tendsto (fun n : ℕ ↦ 2 * ∫ xi in (-n : ℝ)..(n : ℝ),
          chiralForcingIntegrand sgn h v x₀ x₁ xi)
        Filter.atTop (nhds (2 * ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ x₁ xi)) :=
    (intervalIntegral_tendsto_integral hint
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop).const_mul 2
  have hlimF :
      Filter.Tendsto (fun n : ℕ ↦ F (n : ℝ) - F (-n : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := (hFT.comp tendsto_natCast_atTop_atTop).sub
      (hFB.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simpa using h1
  have hlimF' :
      Filter.Tendsto (fun n : ℕ ↦ 2 * ∫ xi in (-n : ℝ)..(n : ℝ),
          chiralForcingIntegrand sgn h v x₀ x₁ xi)
        Filter.atTop (nhds 0) :=
    hlimF.congr fun n ↦ (hpair (-n : ℝ) (n : ℝ)).symm
  have heq0 : 2 * ∫ xi : ℝ, chiralForcingIntegrand sgn h v x₀ x₁ xi = 0 :=
    tendsto_nhds_unique hlimInt hlimF'
  linarith

end

end Papers.arxiv_2503_12426
