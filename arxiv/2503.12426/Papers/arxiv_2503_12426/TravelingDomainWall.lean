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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Traveling Antiferromagnetic Domain Walls in an Easy-Axis Magnetic Field

This module formalizes Section II.A of Theodorou and Komineas (`arXiv:2503.12426v1`), deriving the
exact traveling domain wall solution of the one-dimensional easy-axis antiferromagnetic nonlinear
$\sigma$-model in a longitudinal magnetic field $\mathbf{h} = (0, 0, h)$ without
Dzyaloshinskii--Moriya interaction ($\lambda = 0$).

## Main declarations

- `Papers.arxiv_2503_12426.phiAngularMomentum`, `deriv_phiAngularMomentum_eq_zero`: First
  integral $\sin^2\Theta\,[(1-v^2)\Phi' + hv] = \text{const}$ of the azimuthal equation.
- `Papers.arxiv_2503_12426.wallWavenumber`, `travelingWallPhi`: In-plane precession wavenumber
  $k = -hv/(1-v^2)$ and linear azimuthal profile $\Phi(\xi) = k(\xi - x_1)$.
- `Papers.arxiv_2503_12426.sphericalFirstIntegral`, `deriv_sphericalFirstIntegral_eq_zero`:
  First integral $\Theta'^2 - (\frac{1-h^2}{1-v^2} - \Phi'^2)\sin^2\Theta = \text{const}$ (valid for
  arbitrary DM parameter $\lambda$).
- `Papers.arxiv_2503_12426.criticalVelocity`, `abs_lt_criticalVelocity_iff`: Maximum domain-wall
  speed $v_c = \sqrt{1 - h^2}$ and equivalence $|v| < v_c \iff h^2 + v^2 < 1$.
- `Papers.arxiv_2503_12426.wallWidth`, `travelingWallTheta`: Domain-wall width
  $\ell_w = (1 - v^2)/\sqrt{1 - h^2 - v^2}$ and polar profile
  $\Theta_\pm(\xi) = 2\arctan(\exp(\pm(\xi - x_0)/\ell_w))$ satisfying
  $\tan(\Theta_\pm/2) = e^{\pm(\xi - x_0)/\ell_w}$.
- `Papers.arxiv_2503_12426.travelingDomainWall_satisfiesSigmaModel`: Full verification that the
  resulting N\'eel field solves the $(1+1)$D nonlinear $\sigma$-model PDE.

## Source correspondence

- `main.tex` (`arXiv:2503.12426v1`), Section II.A:
  - Eq. (`eq:Phi_integrated`), line 164;
  - Eq. (`eq:PhiSol`), line 170;
  - Eq. (`eq:Theta_integrated`), line 178;
  - Unnumbered first integral, line 183;
  - Eq. (`eq:ThetaSol`), line 187;
  - Eq. (`eq:vc`), line 193.

## Formalization Notes

None (errata in the width inequality at line 230 appear in `WallWidthAnalysis.lean`).
-/

namespace Papers.arxiv_2503_12426

open Real Filter Topology

public section

/-- Conserved azimuthal momentum quantity $\sin^2\Theta\,[(1 - v^2)\Phi' + hv]$ appearing in
Eq. (`eq:Phi_integrated`). -/
noncomputable def phiAngularMomentum (h v : ℝ) (Theta Phi : ℝ → ℝ) (xi : ℝ) : ℝ :=
  Real.sin (Theta xi) ^ 2 * ((1 - v ^ 2) * deriv Phi xi + h * v)

lemma phiAngularMomentum_def (h v : ℝ) (Theta Phi : ℝ → ℝ) (xi : ℝ) :
    phiAngularMomentum h v Theta Phi xi =
      Real.sin (Theta xi) ^ 2 * ((1 - v ^ 2) * deriv Phi xi + h * v) := by
  unfold phiAngularMomentum; rfl

/-- When $\lambda = 0$, any $C^2$ solution $(\Theta, \Phi)$ of the spherical traveling-wave system
satisfies $\frac{d}{d\xi}[\sin^2\Theta\,((1-v^2)\Phi' + hv)] = 0$. -/
theorem deriv_phiAngularMomentum_eq_zero (h v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h 0 v Theta Phi) (xi : ℝ) :
    deriv (phiAngularMomentum h v Theta Phi) xi = 0 := by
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
  have hphiEq := ((satisfiesSphericalTravelingSystem_def h 0 v Theta Phi).mp hsys xi).2
  simp only [mul_zero, zero_mul, sub_zero] at hphiEq
  linear_combination Real.sin (Theta xi) * hphiEq

/-- Consequence of `deriv_phiAngularMomentum_eq_zero`: $\sin^2\Theta\,[(1-v^2)\Phi' + hv]$ is
constant along $\xi$. -/
theorem phiAngularMomentum_const (h v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h 0 v Theta Phi) (xi₁ xi₂ : ℝ) :
    phiAngularMomentum h v Theta Phi xi₁ = phiAngularMomentum h v Theta Phi xi₂ :=
  is_const_of_deriv_eq_zero
    ((Real.differentiable_sin.comp hTh1).pow 2 |>.mul
      (((hPh2.const_mul (1 - v ^ 2)).add_const (h * v))))
    (deriv_phiAngularMomentum_eq_zero h v Theta Phi hTh1 hPh2 hsys) xi₁ xi₂

/-- Under domain-wall boundary conditions $\sin\Theta(\xi) \to 0$ as $\xi \to +\infty$ with
bounded/convergent $\Phi'(\xi)$, the integration constant vanishes and
$(1 - v^2)\Phi'(\xi) + hv = 0$ wherever $\sin\Theta(\xi) \neq 0$. -/
theorem linear_phi_eq_zero_of_tendsto_sin_zero (h v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h 0 v Theta Phi)
    (hsin : Tendsto (fun xi ↦ Real.sin (Theta xi)) atTop (nhds 0))
    {L : ℝ} (hdphi : Tendsto (deriv Phi) atTop (nhds L))
    {xi : ℝ} (hne : Real.sin (Theta xi) ≠ 0) :
    (1 - v ^ 2) * deriv Phi xi + h * v = 0 := by
  have hlim : Tendsto (phiAngularMomentum h v Theta Phi) atTop (nhds 0) := by
    have hsin2 : Tendsto (fun s ↦ Real.sin (Theta s) ^ 2) atTop (nhds 0) := by
      simpa using hsin.pow 2
    have hlin : Tendsto (fun s ↦ (1 - v ^ 2) * deriv Phi s + h * v) atTop
        (nhds ((1 - v ^ 2) * L + h * v)) :=
      (hdphi.const_mul (1 - v ^ 2)).add_const (h * v)
    have hmul : Tendsto (fun s ↦ Real.sin (Theta s) ^ 2 * ((1 - v ^ 2) * deriv Phi s + h * v))
        atTop (nhds (0 * ((1 - v ^ 2) * L + h * v))) :=
      hsin2.mul hlin
    rw [zero_mul] at hmul
    exact hmul.congr fun s ↦ (phiAngularMomentum_def h v Theta Phi s).symm
  have hconst : Tendsto (fun _ : ℝ ↦ phiAngularMomentum h v Theta Phi xi) atTop (nhds 0) :=
    hlim.congr fun s ↦ phiAngularMomentum_const h v Theta Phi hTh1 hPh2 hsys s xi
  have hzero : phiAngularMomentum h v Theta Phi xi = 0 := tendsto_const_nhds_iff.mp hconst
  rw [phiAngularMomentum_def, mul_eq_zero] at hzero
  exact hzero.resolve_left (pow_ne_zero 2 hne)

/-- Azimuthal precession wavenumber $k = -\frac{hv}{1 - v^2}$ from Eq. (`eq:PhiSol`). -/
noncomputable def wallWavenumber (h v : ℝ) : ℝ :=
  -(h * v) / (1 - v ^ 2)

lemma wallWavenumber_def (h v : ℝ) :
    wallWavenumber h v = -(h * v) / (1 - v ^ 2) := by
  unfold wallWavenumber; rfl

/-- Linear azimuthal angle profile $\Phi(\xi) = k(\xi - x_1)$ from Eq. (`eq:PhiSol`). -/
noncomputable def travelingWallPhi (h v x₁ xi : ℝ) : ℝ :=
  wallWavenumber h v * (xi - x₁)

lemma travelingWallPhi_def (h v x₁ xi : ℝ) :
    travelingWallPhi h v x₁ xi = wallWavenumber h v * (xi - x₁) := by
  unfold travelingWallPhi; rfl

@[simp] lemma travelingWallPhi_self (h v x₁ : ℝ) :
    travelingWallPhi h v x₁ x₁ = 0 := by
  simp [travelingWallPhi]

lemma differentiable_travelingWallPhi (h v x₁ : ℝ) :
    Differentiable ℝ (travelingWallPhi h v x₁) := by
  have hfn : travelingWallPhi h v x₁ = fun xi ↦ wallWavenumber h v * (xi - x₁) :=
    funext (travelingWallPhi_def h v x₁)
  rw [hfn]
  exact (differentiable_id.sub_const x₁).const_mul (wallWavenumber h v)

lemma deriv_travelingWallPhi (h v x₁ xi : ℝ) :
    deriv (travelingWallPhi h v x₁) xi = wallWavenumber h v := by
  have hd : HasDerivAt (travelingWallPhi h v x₁) (wallWavenumber h v) xi := by
    have h1 : HasDerivAt (fun s ↦ wallWavenumber h v * (s - x₁)) (wallWavenumber h v) xi := by
      simpa using ((hasDerivAt_id xi).sub_const x₁).const_mul (wallWavenumber h v)
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (travelingWallPhi_def h v x₁ s).symm)
  exact hd.deriv

lemma differentiable_deriv_travelingWallPhi (h v x₁ : ℝ) :
    Differentiable ℝ (deriv (travelingWallPhi h v x₁)) := by
  have hfn : deriv (travelingWallPhi h v x₁) = fun _ ↦ wallWavenumber h v :=
    funext (deriv_travelingWallPhi h v x₁)
  rw [hfn]
  exact differentiable_const _

lemma iteratedDeriv2_travelingWallPhi (h v x₁ xi : ℝ) :
    iteratedDeriv 2 (travelingWallPhi h v x₁) xi = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (travelingWallPhi h v x₁) = fun _ ↦ wallWavenumber h v :=
    funext (deriv_travelingWallPhi h v x₁)
  rw [hfn]
  exact deriv_const xi _

theorem one_sub_sq_mul_deriv_travelingWallPhi_add (h v x₁ xi : ℝ) (hv : 1 - v ^ 2 ≠ 0) :
    (1 - v ^ 2) * deriv (travelingWallPhi h v x₁) xi + h * v = 0 := by
  rw [deriv_travelingWallPhi, wallWavenumber_def]
  field_simp [hv]
  ring

/-- Any differentiable function $\Phi$ satisfying $(1 - v^2)\Phi' + hv = 0$ on $\mathbb{R}$
with $1 - v^2 \neq 0$ and $\Phi(x_1) = 0$ equals `travelingWallPhi h v x₁`. -/
theorem eq_travelingWallPhi_of_deriv (h v x₁ : ℝ) (hv : 1 - v ^ 2 ≠ 0) (Phi : ℝ → ℝ)
    (hPh : Differentiable ℝ Phi) (hx₁ : Phi x₁ = 0)
    (hode : ∀ xi : ℝ, (1 - v ^ 2) * deriv Phi xi + h * v = 0) (xi : ℝ) :
    Phi xi = travelingWallPhi h v x₁ xi := by
  have hdiff : Differentiable ℝ (fun s ↦ Phi s - travelingWallPhi h v x₁ s) :=
    hPh.sub (differentiable_travelingWallPhi h v x₁)
  have hderiv : ∀ s : ℝ, deriv (fun u ↦ Phi u - travelingWallPhi h v x₁ u) s = 0 := by
    intro s
    have hd : HasDerivAt (fun u ↦ Phi u - travelingWallPhi h v x₁ u)
        (deriv Phi s - deriv (travelingWallPhi h v x₁) s) s :=
      (hPh s).hasDerivAt.sub ((differentiable_travelingWallPhi h v x₁ s).hasDerivAt)
    rw [hd.deriv, deriv_travelingWallPhi, wallWavenumber_def]
    have hs := hode s
    have hdPhi : deriv Phi s = -(h * v) / (1 - v ^ 2) := by
      rw [eq_div_iff hv]
      linarith
    linarith
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv xi x₁
  simp only [hx₁, travelingWallPhi_self, sub_zero] at hconst
  linarith

/-- First integral $\Theta'^2 - \left(\frac{1 - h^2}{1 - v^2} - \Phi'^2\right)\sin^2\Theta$
from Eq. (`eq:Theta_integrated`). -/
noncomputable def sphericalFirstIntegral (h v : ℝ) (Theta Phi : ℝ → ℝ) (xi : ℝ) : ℝ :=
  deriv Theta xi ^ 2 -
    ((1 - h ^ 2) / (1 - v ^ 2) - deriv Phi xi ^ 2) * Real.sin (Theta xi) ^ 2

lemma sphericalFirstIntegral_def (h v : ℝ) (Theta Phi : ℝ → ℝ) (xi : ℝ) :
    sphericalFirstIntegral h v Theta Phi xi =
      deriv Theta xi ^ 2 -
        ((1 - h ^ 2) / (1 - v ^ 2) - deriv Phi xi ^ 2) * Real.sin (Theta xi) ^ 2 := by
  unfold sphericalFirstIntegral; rfl

/-- Multiplying Eq. (`eq:ThetaPhi_traveling_Theta_dm`) by $\Theta'$ and
Eq. (`eq:ThetaPhi_traveling_Phi_dm`) by $\sin\Theta\,\Phi'$ cancels the Dzyaloshinskii--Moriya
terms identically, so `sphericalFirstIntegral` has zero derivative for every
$\lambda \in \mathbb{R}$ whenever $1 - v^2 \neq 0$. -/
theorem deriv_sphericalFirstIntegral_eq_zero (h lam v : ℝ) (hv : 1 - v ^ 2 ≠ 0)
    (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h lam v Theta Phi) (xi : ℝ) :
    deriv (sphericalFirstIntegral h v Theta Phi) xi = 0 := by
  have hdTh2 : HasDerivAt (fun s ↦ deriv Theta s ^ 2)
      (2 * deriv Theta xi * iteratedDeriv 2 Theta xi) xi := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h0 : HasDerivAt (deriv Theta) (deriv (deriv Theta) xi) xi := (hTh2 xi).hasDerivAt
    exact ((h0.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp)
  have hdPhiBracket : HasDerivAt (fun s ↦ (1 - h ^ 2) / (1 - v ^ 2) - deriv Phi s ^ 2)
      (-2 * deriv Phi xi * iteratedDeriv 2 Phi xi) xi := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h0 : HasDerivAt (deriv Phi) (deriv (deriv Phi) xi) xi := (hPh2 xi).hasDerivAt
    have hp : HasDerivAt (fun s ↦ deriv Phi s ^ 2) (2 * deriv Phi xi * deriv (deriv Phi) xi) xi :=
      ((h0.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp)
    exact (hp.const_sub ((1 - h ^ 2) / (1 - v ^ 2))).congr_deriv (by ring)
  have hdSin2 : HasDerivAt (fun s ↦ Real.sin (Theta s) ^ 2)
      (2 * Real.sin (Theta xi) * Real.cos (Theta xi) * deriv Theta xi) xi := by
    have hs : HasDerivAt (fun s ↦ Real.sin (Theta s)) (Real.cos (Theta xi) * deriv Theta xi) xi :=
      (Real.hasDerivAt_sin (Theta xi)).comp xi (hTh1 xi).hasDerivAt
    exact ((hs.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp; ring)
  have hdProd := hdPhiBracket.mul hdSin2
  have hdTotal := (hdTh2.sub hdProd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sphericalFirstIntegral_def h v Theta Phi s)
  rw [hdTotal.deriv]
  obtain ⟨hThEq, hPhEq⟩ :=
    (satisfiesSphericalTravelingSystem_def h lam v Theta Phi).mp hsys xi
  set th := Theta xi
  set ph := Phi xi
  set th' := deriv Theta xi
  set th'' := iteratedDeriv 2 Theta xi
  set ph' := deriv Phi xi
  set ph'' := iteratedDeriv 2 Phi xi
  have hcomb :
      th' * ((1 - v ^ 2) * th'' -
        (2 * h * v * ph' + (1 - v ^ 2) * ph' ^ 2 + 1 - h ^ 2) * Real.sin th * Real.cos th +
        2 * lam * Real.sin th ^ 2 * Real.sin ph * ph') +
      (Real.sin th * ph') * (Real.sin th * (1 - v ^ 2) * ph'' +
        2 * Real.cos th * th' * ((1 - v ^ 2) * ph' + h * v) -
        2 * lam * Real.sin th * th' * Real.sin ph) = 0 := by
    rw [hThEq, hPhEq]
    ring
  have halg :
      (1 - v ^ 2) * (2 * deriv Theta xi * iteratedDeriv 2 Theta xi -
        (-2 * deriv Phi xi * iteratedDeriv 2 Phi xi * Real.sin (Theta xi) ^ 2 +
          ((1 - h ^ 2) / (1 - v ^ 2) - deriv Phi xi ^ 2) *
            (2 * Real.sin (Theta xi) * Real.cos (Theta xi) * deriv Theta xi))) =
      2 * (th' * ((1 - v ^ 2) * th'' -
        (2 * h * v * ph' + (1 - v ^ 2) * ph' ^ 2 + 1 - h ^ 2) * Real.sin th * Real.cos th +
        2 * lam * Real.sin th ^ 2 * Real.sin ph * ph') +
      (Real.sin th * ph') * (Real.sin th * (1 - v ^ 2) * ph'' +
        2 * Real.cos th * th' * ((1 - v ^ 2) * ph' + h * v) -
        2 * lam * Real.sin th * th' * Real.sin ph)) := by
    have hdiv : (1 - v ^ 2) * ((1 - h ^ 2) / (1 - v ^ 2)) = 1 - h ^ 2 :=
      mul_div_cancel₀ _ hv
    calc
      (1 - v ^ 2) * (2 * th' * th'' -
          (-2 * ph' * ph'' * Real.sin th ^ 2 +
            ((1 - h ^ 2) / (1 - v ^ 2) - ph' ^ 2) *
              (2 * Real.sin th * Real.cos th * th')))
        = 2 * (1 - v ^ 2) * th' * th'' + 2 * (1 - v ^ 2) * ph' * ph'' * Real.sin th ^ 2 -
            2 * ((1 - v ^ 2) * ((1 - h ^ 2) / (1 - v ^ 2)) - (1 - v ^ 2) * ph' ^ 2) *
              Real.sin th * Real.cos th * th' := by ring
      _ = 2 * (1 - v ^ 2) * th' * th'' + 2 * (1 - v ^ 2) * ph' * ph'' * Real.sin th ^ 2 -
            2 * ((1 - h ^ 2) - (1 - v ^ 2) * ph' ^ 2) *
              Real.sin th * Real.cos th * th' := by rw [hdiv]
      _ = 2 * (th' * ((1 - v ^ 2) * th'' -
              (2 * h * v * ph' + (1 - v ^ 2) * ph' ^ 2 + 1 - h ^ 2) * Real.sin th * Real.cos th +
              2 * lam * Real.sin th ^ 2 * Real.sin ph * ph') +
            (Real.sin th * ph') * (Real.sin th * (1 - v ^ 2) * ph'' +
              2 * Real.cos th * th' * ((1 - v ^ 2) * ph' + h * v) -
              2 * lam * Real.sin th * th' * Real.sin ph)) := by ring
  rw [hcomb, mul_zero, mul_eq_zero] at halg
  exact halg.resolve_left hv

/-- Under domain-wall asymptotic conditions $\Theta'(\xi) \to 0$, $\sin\Theta(\xi) \to 0$, and
convergent $\Phi'(\xi)$ as $\xi \to +\infty$, the first integral vanishes identically. -/
theorem sphericalFirstIntegral_eq_zero_of_tendsto (h lam v : ℝ) (hv : 1 - v ^ 2 ≠ 0)
    (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh2 : Differentiable ℝ (deriv Phi))
    (hsys : SatisfiesSphericalTravelingSystem h lam v Theta Phi)
    (hdth : Tendsto (deriv Theta) atTop (nhds 0))
    (hsin : Tendsto (fun xi ↦ Real.sin (Theta xi)) atTop (nhds 0))
    {L : ℝ} (hdphi : Tendsto (deriv Phi) atTop (nhds L)) (xi : ℝ) :
    sphericalFirstIntegral h v Theta Phi xi = 0 := by
  have hdiff : Differentiable ℝ (sphericalFirstIntegral h v Theta Phi) := by
    have hfn : sphericalFirstIntegral h v Theta Phi = fun s ↦
        deriv Theta s ^ 2 -
          ((1 - h ^ 2) / (1 - v ^ 2) - deriv Phi s ^ 2) * Real.sin (Theta s) ^ 2 :=
      funext (sphericalFirstIntegral_def h v Theta Phi)
    rw [hfn]
    exact (hTh2.pow 2).sub
      (((differentiable_const ((1 - h ^ 2) / (1 - v ^ 2))).sub (hPh2.pow 2)).mul
        ((Real.differentiable_sin.comp hTh1).pow 2))
  have hconst : ∀ s : ℝ, sphericalFirstIntegral h v Theta Phi s =
      sphericalFirstIntegral h v Theta Phi xi := fun s ↦
    is_const_of_deriv_eq_zero hdiff
      (deriv_sphericalFirstIntegral_eq_zero h lam v hv Theta Phi hTh1 hTh2 hPh2 hsys) s xi
  have hlim : Tendsto (sphericalFirstIntegral h v Theta Phi) atTop (nhds 0) := by
    have h1 : Tendsto (fun s ↦ deriv Theta s ^ 2) atTop (nhds 0) := by simpa using hdth.pow 2
    have h2 : Tendsto (fun s ↦ (1 - h ^ 2) / (1 - v ^ 2) - deriv Phi s ^ 2) atTop
        (nhds ((1 - h ^ 2) / (1 - v ^ 2) - L ^ 2)) :=
      tendsto_const_nhds.sub (hdphi.pow 2)
    have h3 : Tendsto (fun s ↦ Real.sin (Theta s) ^ 2) atTop (nhds 0) := by simpa using hsin.pow 2
    have h4 : Tendsto (fun s ↦ deriv Theta s ^ 2 -
          ((1 - h ^ 2) / (1 - v ^ 2) - deriv Phi s ^ 2) * Real.sin (Theta s) ^ 2)
        atTop (nhds (0 - ((1 - h ^ 2) / (1 - v ^ 2) - L ^ 2) * 0)) :=
      h1.sub (h2.mul h3)
    rw [mul_zero, sub_zero] at h4
    exact h4.congr fun s ↦ (sphericalFirstIntegral_def h v Theta Phi s).symm
  have hlim' : Tendsto (fun _ : ℝ ↦ sphericalFirstIntegral h v Theta Phi xi) atTop (nhds 0) :=
    hlim.congr hconst
  exact tendsto_const_nhds_iff.mp hlim'

/-- Substituting $(1 - v^2)\Phi' + hv = 0$ into `sphericalFirstIntegral` yields the unnumbered
reduced first integral $\Theta'^2 - \frac{1 - h^2 - v^2}{(1 - v^2)^2}\sin^2\Theta$ (line 183). -/
theorem sphericalFirstIntegral_of_linear_phi (h v : ℝ) (hv : 1 - v ^ 2 ≠ 0)
    (Theta Phi : ℝ → ℝ) (xi : ℝ)
    (hphi : (1 - v ^ 2) * deriv Phi xi + h * v = 0) :
    sphericalFirstIntegral h v Theta Phi xi =
      deriv Theta xi ^ 2 - (1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) ^ 2 * Real.sin (Theta xi) ^ 2 := by
  have hdPhi : deriv Phi xi = -(h * v) / (1 - v ^ 2) := by
    rw [eq_div_iff hv]
    linarith
  rw [sphericalFirstIntegral_def, hdPhi]
  congr 1
  congr 1
  field_simp [hv]
  ring

/-- Critical domain-wall velocity $v_c = \sqrt{1 - h^2}$ from Eq. (`eq:vc`). -/
noncomputable def criticalVelocity (h : ℝ) : ℝ :=
  Real.sqrt (1 - h ^ 2)

lemma criticalVelocity_def (h : ℝ) :
    criticalVelocity h = Real.sqrt (1 - h ^ 2) := by
  unfold criticalVelocity; rfl

lemma criticalVelocity_nonneg (h : ℝ) :
    0 ≤ criticalVelocity h :=
  Real.sqrt_nonneg _

lemma criticalVelocity_pos {h : ℝ} (hh : h ^ 2 < 1) :
    0 < criticalVelocity h :=
  Real.sqrt_pos.mpr (by linarith)

lemma sq_criticalVelocity {h : ℝ} (hh : h ^ 2 ≤ 1) :
    criticalVelocity h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (by linarith)

lemma criticalVelocity_le_one (h : ℝ) :
    criticalVelocity h ≤ 1 := by
  rw [criticalVelocity_def, Real.sqrt_le_left (by norm_num)]
  have : 0 ≤ h ^ 2 := sq_nonneg h
  linarith

/-- Equivalence $h^2 + v^2 < 1 \iff |v| < v_c$ from Eq. (`eq:vc`). -/
theorem abs_lt_criticalVelocity_iff (h v : ℝ) :
    |v| < criticalVelocity h ↔ h ^ 2 + v ^ 2 < 1 := by
  rw [criticalVelocity_def, Real.lt_sqrt (abs_nonneg v), sq_abs]
  constructor <;> intro hlt <;> linarith

lemma sq_lt_one_of_add_sq_lt_one {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    v ^ 2 < 1 := by
  have : 0 ≤ h ^ 2 := sq_nonneg h
  linarith

lemma one_sub_sq_pos_of_add_sq_lt_one {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    0 < 1 - v ^ 2 := by
  have := sq_lt_one_of_add_sq_lt_one hhv
  linarith

/-- Domain-wall width $\ell_w = \frac{1 - v^2}{\sqrt{1 - h^2 - v^2}}$ from Eq. (`eq:ThetaSol`). -/
noncomputable def wallWidth (h v : ℝ) : ℝ :=
  (1 - v ^ 2) / Real.sqrt (1 - h ^ 2 - v ^ 2)

lemma wallWidth_def (h v : ℝ) :
    wallWidth h v = (1 - v ^ 2) / Real.sqrt (1 - h ^ 2 - v ^ 2) := by
  unfold wallWidth; rfl

lemma wallWidth_pos {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    0 < wallWidth h v :=
  div_pos (one_sub_sq_pos_of_add_sq_lt_one hhv) (Real.sqrt_pos.mpr (by linarith))

lemma sq_wallWidth {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    wallWidth h v ^ 2 = (1 - v ^ 2) ^ 2 / (1 - h ^ 2 - v ^ 2) := by
  rw [wallWidth_def, div_pow, Real.sq_sqrt (by linarith)]

lemma inv_sq_wallWidth {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    1 / wallWidth h v ^ 2 = (1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) ^ 2 := by
  rw [sq_wallWidth hhv, one_div_div]

/-- Polar domain-wall profile $\Theta_\pm(\xi) = 2\arctan(\exp(\pm(\xi - x_0)/\ell_w))$
corresponding to Eq. (`eq:ThetaSol`), parameterized by sign $\sigma \in \{+1, -1\}$. -/
noncomputable def travelingWallTheta (sgn h v x₀ xi : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (sgn * (xi - x₀) / wallWidth h v))

lemma travelingWallTheta_def (sgn h v x₀ xi : ℝ) :
    travelingWallTheta sgn h v x₀ xi =
      2 * Real.arctan (Real.exp (sgn * (xi - x₀) / wallWidth h v)) := by
  unfold travelingWallTheta; rfl

@[simp] lemma travelingWallTheta_self (sgn h v x₀ : ℝ) :
    travelingWallTheta sgn h v x₀ x₀ = Real.pi / 2 := by
  simp only [travelingWallTheta_def, sub_self, mul_zero, zero_div, Real.exp_zero, Real.arctan_one]
  ring

/-- Verification of Eq. (`eq:ThetaSol`): $\tan(\Theta_\pm(\xi)/2) = e^{\pm(\xi - x_0)/\ell_w}$. -/
theorem tan_half_travelingWallTheta (sgn h v x₀ xi : ℝ) :
    Real.tan (travelingWallTheta sgn h v x₀ xi / 2) =
      Real.exp (sgn * (xi - x₀) / wallWidth h v) := by
  rw [travelingWallTheta_def, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.tan_arctan _

lemma sin_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2))
      = 2 * u / (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by ring
    _ = 2 * u / (1 + u ^ 2) := by rw [Real.mul_self_sqrt hpos.le]

lemma cos_two_mul_arctan (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

theorem sin_travelingWallTheta (sgn h v x₀ xi : ℝ) :
    Real.sin (travelingWallTheta sgn h v x₀ xi) =
      2 * Real.exp (sgn * (xi - x₀) / wallWidth h v) /
        (1 + Real.exp (sgn * (xi - x₀) / wallWidth h v) ^ 2) :=
  sin_two_mul_arctan _

theorem cos_travelingWallTheta (sgn h v x₀ xi : ℝ) :
    Real.cos (travelingWallTheta sgn h v x₀ xi) =
      (1 - Real.exp (sgn * (xi - x₀) / wallWidth h v) ^ 2) /
        (1 + Real.exp (sgn * (xi - x₀) / wallWidth h v) ^ 2) :=
  cos_two_mul_arctan _

theorem sin_travelingWallTheta_pos (sgn h v x₀ xi : ℝ) :
    0 < Real.sin (travelingWallTheta sgn h v x₀ xi) := by
  rw [sin_travelingWallTheta]
  positivity

lemma differentiable_travelingWallTheta (sgn h v x₀ : ℝ) :
    Differentiable ℝ (travelingWallTheta sgn h v x₀) := by
  have hfn : travelingWallTheta sgn h v x₀ =
      fun xi ↦ 2 * Real.arctan (Real.exp (sgn * (xi - x₀) / wallWidth h v)) :=
    funext (travelingWallTheta_def sgn h v x₀)
  rw [hfn]
  have harg : Differentiable ℝ (fun xi ↦ sgn * (xi - x₀) / wallWidth h v) :=
    ((differentiable_id.sub_const x₀).const_mul sgn).div_const (wallWidth h v)
  exact ((Real.differentiable_exp.comp harg).arctan).const_mul 2

theorem deriv_travelingWallTheta (sgn h v x₀ xi : ℝ) :
    deriv (travelingWallTheta sgn h v x₀) xi =
      (sgn / wallWidth h v) * Real.sin (travelingWallTheta sgn h v x₀ xi) := by
  set u := Real.exp (sgn * (xi - x₀) / wallWidth h v)
  have harg : HasDerivAt (fun s ↦ sgn * (s - x₀) / wallWidth h v) (sgn / wallWidth h v) xi := by
    have h1 := (((hasDerivAt_id xi).sub_const x₀).const_mul sgn).div_const (wallWidth h v)
    simpa [mul_div_assoc] using h1
  have hexp : HasDerivAt (fun s ↦ Real.exp (sgn * (s - x₀) / wallWidth h v))
      (u * (sgn / wallWidth h v)) xi :=
    (Real.hasDerivAt_exp _).comp xi harg
  have hatan : HasDerivAt (travelingWallTheta sgn h v x₀)
      (2 * (1 / (1 + u ^ 2) * (u * (sgn / wallWidth h v)))) xi :=
    ((hexp.arctan).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (travelingWallTheta_def sgn h v x₀ s).symm)
  rw [hatan.deriv, sin_travelingWallTheta]
  dsimp only [u]
  ring

lemma differentiable_deriv_travelingWallTheta (sgn h v x₀ : ℝ) :
    Differentiable ℝ (deriv (travelingWallTheta sgn h v x₀)) := by
  have hfn : deriv (travelingWallTheta sgn h v x₀) =
      fun xi ↦ (sgn / wallWidth h v) * Real.sin (travelingWallTheta sgn h v x₀ xi) :=
    funext (deriv_travelingWallTheta sgn h v x₀)
  rw [hfn]
  exact (Real.differentiable_sin.comp (differentiable_travelingWallTheta sgn h v x₀)).const_mul _

theorem iteratedDeriv2_travelingWallTheta (sgn h v x₀ xi : ℝ) :
    iteratedDeriv 2 (travelingWallTheta sgn h v x₀) xi =
      (sgn / wallWidth h v) ^ 2 *
        Real.sin (travelingWallTheta sgn h v x₀ xi) *
        Real.cos (travelingWallTheta sgn h v x₀ xi) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (travelingWallTheta sgn h v x₀) =
      fun s ↦ (sgn / wallWidth h v) * Real.sin (travelingWallTheta sgn h v x₀ s) :=
    funext (deriv_travelingWallTheta sgn h v x₀)
  rw [hfn]
  have hd : HasDerivAt
      (fun s ↦ (sgn / wallWidth h v) * Real.sin (travelingWallTheta sgn h v x₀ s))
      ((sgn / wallWidth h v) *
        (Real.cos (travelingWallTheta sgn h v x₀ xi) *
          deriv (travelingWallTheta sgn h v x₀) xi)) xi :=
    (((Real.hasDerivAt_sin _).comp xi
      ((differentiable_travelingWallTheta sgn h v x₀ xi).hasDerivAt)).const_mul _)
  rw [hd.deriv, deriv_travelingWallTheta]
  ring

/-- The explicit profile `(travelingWallTheta sgn h v x₀, travelingWallPhi h v x₁)` solves the
reduced first-integral ODE $\Theta'^2 - \frac{1 - h^2 - v^2}{(1 - v^2)^2}\sin^2\Theta = 0$ for
$\sigma \in \{+1, -1\}$ and $h^2 + v^2 < 1$. -/
theorem travelingWallTheta_satisfies_reduced_firstIntegral {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ xi : ℝ) :
    deriv (travelingWallTheta sgn h v x₀) xi ^ 2 -
      (1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) ^ 2 *
        Real.sin (travelingWallTheta sgn h v x₀ xi) ^ 2 = 0 := by
  rw [deriv_travelingWallTheta, mul_pow, div_pow, hsgn, inv_sq_wallWidth hhv]
  ring

/-- The explicit traveling domain wall `(travelingWallTheta sgn h v x₀, travelingWallPhi h v x₁)`
solves the coupled spherical traveling-wave ODE system `SatisfiesSphericalTravelingSystem h 0 v`
for any $\sigma \in \{+1, -1\}$, $h^2 + v^2 < 1$, and arbitrary shifts $x_0, x_1 \in \mathbb{R}$. -/
theorem travelingWall_satisfiesSphericalSystem {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ) :
    SatisfiesSphericalTravelingSystem h 0 v
      (travelingWallTheta sgn h v x₀) (travelingWallPhi h v x₁) := by
  have hv : 1 - v ^ 2 ≠ 0 := (one_sub_sq_pos_of_add_sq_lt_one hhv).ne'
  rw [satisfiesSphericalTravelingSystem_def]
  intro xi
  rw [iteratedDeriv2_travelingWallTheta, deriv_travelingWallPhi,
    iteratedDeriv2_travelingWallPhi, div_pow, hsgn, inv_sq_wallWidth hhv, wallWavenumber_def]
  constructor
  · have hbr :
        2 * h * v * (-(h * v) / (1 - v ^ 2)) + (1 - v ^ 2) * (-(h * v) / (1 - v ^ 2)) ^ 2 +
            1 - h ^ 2 =
          (1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) := by
      field_simp [hv]
      ring
    rw [hbr]
    have hmain : (1 - v ^ 2) * ((1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) ^ 2) =
        (1 - h ^ 2 - v ^ 2) / (1 - v ^ 2) := by
      field_simp [hv]
    set s := Real.sin (travelingWallTheta sgn h v x₀ xi)
    set c := Real.cos (travelingWallTheta sgn h v x₀ xi)
    linear_combination s * c * hmain
  · have hlin : (1 - v ^ 2) * (-(h * v) / (1 - v ^ 2)) + h * v = 0 := by
      field_simp [hv]
      ring
    rw [hlin]
    ring

/-- Full traveling domain wall N\'eel vector field
$\mathbf{n}(x, t) = \mathbf{n}(\Theta_\pm(x - vt), \Phi(x - vt))$. -/
noncomputable def travelingDomainWallNeel (sgn h v x₀ x₁ : ℝ) (xt : ℝ × ℝ) : Fin 3 → ℝ :=
  travelingWave v
    (fun xi ↦ sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi)) xt

lemma travelingDomainWallNeel_apply (sgn h v x₀ x₁ x t : ℝ) :
    travelingDomainWallNeel sgn h v x₀ x₁ (x, t) =
      sphericalNeel (travelingWallTheta sgn h v x₀ (x - v * t))
        (travelingWallPhi h v x₁ (x - v * t)) := by
  unfold travelingDomainWallNeel
  exact travelingWave_apply v _ x t

/-- For $\sigma^2 = 1$ and $|v| < v_c$ ($h^2 + v^2 < 1$), `travelingDomainWallNeel` lies on the
unit sphere everywhere and solves both the easy-axis and general $(1+1)$D antiferromagnetic
nonlinear $\sigma$-model PDEs with external field $\mathbf{h} = (0, 0, h)$ and $\lambda = 0$. -/
theorem travelingDomainWall_satisfiesSigmaModel {sgn h v : ℝ}
    (hsgn : sgn ^ 2 = 1) (hhv : h ^ 2 + v ^ 2 < 1) (x₀ x₁ : ℝ) :
    (∀ x t : ℝ, IsUnitNeelVector (travelingDomainWallNeel sgn h v x₀ x₁ (x, t))) ∧
    SatisfiesSigmaModelEasyAxis h 0 (travelingDomainWallNeel sgn h v x₀ x₁) ∧
    SatisfiesSigmaModel1D (h • e₃) 0 (travelingDomainWallNeel sgn h v x₀ x₁) := by
  have hTh1 := differentiable_travelingWallTheta sgn h v x₀
  have hTh2 := differentiable_deriv_travelingWallTheta sgn h v x₀
  have hPh1 := differentiable_travelingWallPhi h v x₁
  have hPh2 := differentiable_deriv_travelingWallPhi h v x₁
  have hsph := travelingWall_satisfiesSphericalSystem hsgn hhv x₀ x₁
  have hode : SatisfiesTravelingWaveODE h 0 v
      (fun xi ↦ sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi)) :=
    (satisfiesTravelingWaveODE_sphericalNeel_iff h 0 v _ _ hTh1 hTh2 hPh1 hPh2).mpr hsph
  have hpde : SatisfiesSigmaModelEasyAxis h 0 (travelingDomainWallNeel sgn h v x₀ x₁) :=
    (satisfiesSigmaModelEasyAxis_travelingWave_iff h 0 v _
      (differentiable_sphericalNeel_wall sgn h v x₀ x₁)
      (differentiable_deriv_sphericalNeel_wall sgn h v x₀ x₁)).mpr hode
  exact ⟨fun x t ↦ by
      rw [travelingDomainWallNeel_apply]
      exact isUnitNeelVector_sphericalNeel _ _,
    hpde, (satisfiesSigmaModel1D_smul_e3_iff h 0 _).mpr hpde⟩
where
  differentiable_sphericalNeel_wall (sgn h v x₀ x₁ : ℝ) :
      Differentiable ℝ (fun xi ↦
        sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi)) := by
    have hfn : (fun xi ↦
          sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi)) =
        fun xi ↦ ![Real.sin (travelingWallTheta sgn h v x₀ xi) *
            Real.cos (travelingWallPhi h v x₁ xi),
          Real.sin (travelingWallTheta sgn h v x₀ xi) *
            Real.sin (travelingWallPhi h v x₁ xi),
          Real.cos (travelingWallTheta sgn h v x₀ xi)] :=
      funext fun xi ↦ sphericalNeel_def _ _
    rw [hfn, differentiable_pi]
    intro i
    fin_cases i
    · exact (Real.differentiable_sin.comp (differentiable_travelingWallTheta sgn h v x₀)).mul
        (Real.differentiable_cos.comp (differentiable_travelingWallPhi h v x₁))
    · exact (Real.differentiable_sin.comp (differentiable_travelingWallTheta sgn h v x₀)).mul
        (Real.differentiable_sin.comp (differentiable_travelingWallPhi h v x₁))
    · exact Real.differentiable_cos.comp (differentiable_travelingWallTheta sgn h v x₀)
  differentiable_deriv_sphericalNeel_wall (sgn h v x₀ x₁ : ℝ) :
      Differentiable ℝ
        (deriv (fun xi ↦
          sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi))) := by
    have hTh1 := differentiable_travelingWallTheta sgn h v x₀
    have hPh1 := differentiable_travelingWallPhi h v x₁
    have hfn : deriv (fun xi ↦
          sphericalNeel (travelingWallTheta sgn h v x₀ xi) (travelingWallPhi h v x₁ xi)) =
        fun xi ↦
          ![Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
              Real.cos (travelingWallPhi h v x₁ xi) -
            Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.sin (travelingWallPhi h v x₁ xi) *
              deriv (travelingWallPhi h v x₁) xi,
            Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
              Real.sin (travelingWallPhi h v x₁ xi) +
            Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.cos (travelingWallPhi h v x₁ xi) *
              deriv (travelingWallPhi h v x₁) xi,
            -Real.sin (travelingWallTheta sgn h v x₀ xi) *
              deriv (travelingWallTheta sgn h v x₀) xi] := by
      funext xi
      have hThAt := (hTh1 xi).hasDerivAt
      have hPhAt := (hPh1 xi).hasDerivAt
      have h0 : HasDerivAt (fun s ↦
            sphericalNeel (travelingWallTheta sgn h v x₀ s) (travelingWallPhi h v x₁ s) 0)
          (Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
              Real.cos (travelingWallPhi h v x₁ xi) -
            Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.sin (travelingWallPhi h v x₁ xi) *
              deriv (travelingWallPhi h v x₁) xi) xi :=
        (((Real.hasDerivAt_sin _ |>.comp xi hThAt).mul
          (Real.hasDerivAt_cos _ |>.comp xi hPhAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_zero])).congr_deriv
          (by simp; ring)
      have h1 : HasDerivAt (fun s ↦
            sphericalNeel (travelingWallTheta sgn h v x₀ s) (travelingWallPhi h v x₁ s) 1)
          (Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
              Real.sin (travelingWallPhi h v x₁ xi) +
            Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.cos (travelingWallPhi h v x₁ xi) *
              deriv (travelingWallPhi h v x₁) xi) xi :=
        (((Real.hasDerivAt_sin _ |>.comp xi hThAt).mul
          (Real.hasDerivAt_sin _ |>.comp xi hPhAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_one])).congr_deriv
          (by simp; ring)
      have h2 : HasDerivAt (fun s ↦
            sphericalNeel (travelingWallTheta sgn h v x₀ s) (travelingWallPhi h v x₁ s) 2)
          (-Real.sin (travelingWallTheta sgn h v x₀ xi) *
              deriv (travelingWallTheta sgn h v x₀) xi) xi :=
        (((Real.hasDerivAt_cos _).comp xi hThAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_two])).congr_deriv
          (by simp)
      set v' : Fin 3 → ℝ :=
        ![Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
            Real.cos (travelingWallPhi h v x₁ xi) -
          Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.sin (travelingWallPhi h v x₁ xi) *
            deriv (travelingWallPhi h v x₁) xi,
          Real.cos (travelingWallTheta sgn h v x₀ xi) * deriv (travelingWallTheta sgn h v x₀) xi *
            Real.sin (travelingWallPhi h v x₁ xi) +
          Real.sin (travelingWallTheta sgn h v x₀ xi) * Real.cos (travelingWallPhi h v x₁ xi) *
            deriv (travelingWallPhi h v x₁) xi,
          -Real.sin (travelingWallTheta sgn h v x₀ xi) *
            deriv (travelingWallTheta sgn h v x₀) xi]
      have hvec : HasDerivAt (fun s ↦
            sphericalNeel (travelingWallTheta sgn h v x₀ s) (travelingWallPhi h v x₁ s))
          v' xi := by
        have hpi : ContinuousLinearMap.toSpanSingleton ℝ v' =
            ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i) := by
          ext c; simp
        rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
        intro i
        fin_cases i
        · simpa [hasDerivAt_iff_hasFDerivAt, v'] using h0
        · simpa [hasDerivAt_iff_hasFDerivAt, v'] using h1
        · simpa [hasDerivAt_iff_hasFDerivAt, v'] using h2
      exact hvec.deriv
    rw [hfn, differentiable_pi]
    have hTh2 := differentiable_deriv_travelingWallTheta sgn h v x₀
    have hPh2 := differentiable_deriv_travelingWallPhi h v x₁
    intro i
    fin_cases i
    · exact (((Real.differentiable_cos.comp hTh1).mul hTh2).mul
          (Real.differentiable_cos.comp hPh1)).sub
        (((Real.differentiable_sin.comp hTh1).mul (Real.differentiable_sin.comp hPh1)).mul hPh2)
    · exact (((Real.differentiable_cos.comp hTh1).mul hTh2).mul
          (Real.differentiable_sin.comp hPh1)).add
        (((Real.differentiable_sin.comp hTh1).mul (Real.differentiable_cos.comp hPh1)).mul hPh2)
    · exact (Real.differentiable_sin.comp hTh1).neg.mul hTh2

/-- Asymptotic domain boundaries: for $\sigma = 1$, $\Theta_+(\xi) \to \pi$ as $\xi \to +\infty$
and $\Theta_+(\xi) \to 0$ as $\xi \to -\infty$; for $\sigma = -1$, $\Theta_-(\xi) \to 0$ as
$\xi \to +\infty$ and $\Theta_-(\xi) \to \pi$ as $\xi \to -\infty$. -/
theorem tendsto_travelingWallTheta_pos_one {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) (x₀ : ℝ) :
    Tendsto (travelingWallTheta 1 h v x₀) atTop (nhds Real.pi) ∧
    Tendsto (travelingWallTheta 1 h v x₀) atBot (nhds 0) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hargTop : Tendsto (fun xi ↦ 1 * (xi - x₀) / wallWidth h v) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).congr
      (fun xi ↦ by simp [sub_eq_add_neg])).atTop_div_const hlw
  have hargBot : Tendsto (fun xi ↦ 1 * (xi - x₀) / wallWidth h v) atBot atBot :=
    ((tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀))).congr
      (fun xi ↦ by simp [sub_eq_add_neg])).atBot_div_const hlw
  have harcTop : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harcZero : Tendsto Real.arctan (nhds 0) (nhds 0) := by
    simpa [Real.arctan_zero] using Real.continuous_arctan.tendsto 0
  constructor
  · have h1 := (harcTop.comp (Real.tendsto_exp_atTop.comp hargTop)).const_mul 2
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1.congr fun xi ↦ (travelingWallTheta_def 1 h v x₀ xi).symm
  · have h1 := (harcZero.comp (Real.tendsto_exp_atBot.comp hargBot)).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun xi ↦ (travelingWallTheta_def 1 h v x₀ xi).symm

/-- Asymptotic domain boundaries for the decreasing branch $\sigma = -1$:
$\Theta_-(\xi) \to 0$ as $\xi \to +\infty$ and $\Theta_-(\xi) \to \pi$ as $\xi \to -\infty$. -/
theorem tendsto_travelingWallTheta_neg_one {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) (x₀ : ℝ) :
    Tendsto (travelingWallTheta (-1) h v x₀) atTop (nhds 0) ∧
    Tendsto (travelingWallTheta (-1) h v x₀) atBot (nhds Real.pi) := by
  have hlw : 0 < wallWidth h v := wallWidth_pos hhv
  have hargTop : Tendsto (fun xi ↦ (-1) * (xi - x₀) / wallWidth h v) atTop atBot := by
    have hpos : Tendsto (fun xi ↦ (xi - x₀) / wallWidth h v) atTop atTop :=
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).congr
        (fun xi ↦ by simp [sub_eq_add_neg])).atTop_div_const hlw
    exact (tendsto_neg_atTop_atBot.comp hpos).congr fun xi ↦ by
      dsimp only [Function.comp_def]
      ring
  have hargBot : Tendsto (fun xi ↦ (-1) * (xi - x₀) / wallWidth h v) atBot atTop := by
    have hneg : Tendsto (fun xi ↦ (xi - x₀) / wallWidth h v) atBot atBot :=
      ((tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀))).congr
        (fun xi ↦ by simp [sub_eq_add_neg])).atBot_div_const hlw
    exact (tendsto_neg_atBot_atTop.comp hneg).congr fun xi ↦ by
      dsimp only [Function.comp_def]
      ring
  have harcTop : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harcZero : Tendsto Real.arctan (nhds 0) (nhds 0) := by
    simpa [Real.arctan_zero] using Real.continuous_arctan.tendsto 0
  constructor
  · have h1 := (harcZero.comp (Real.tendsto_exp_atBot.comp hargTop)).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun xi ↦ (travelingWallTheta_def (-1) h v x₀ xi).symm
  · have h1 := (harcTop.comp (Real.tendsto_exp_atTop.comp hargBot)).const_mul 2
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1.congr fun xi ↦ (travelingWallTheta_def (-1) h v x₀ xi).symm

end

end Papers.arxiv_2503_12426
