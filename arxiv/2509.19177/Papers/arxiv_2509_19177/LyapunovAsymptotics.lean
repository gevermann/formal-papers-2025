module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_19177.RadialBallAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.LiminfLimsup

/-!
# Lyapunov Asymptotics and Foster–Lyapunov Ergodicity Criteria

Intermediate-jump and large-jump generator bounds, combined generator asymptotics, local
boundedness on closed balls, and continuous-time Foster–Lyapunov drift conditions for radial
power Lyapunov functions $V(x) = 1 + \varphi(x)^p$ ($0 < p < 1$).

## Main declarations

- **Big-jump, large-jump, and combined generator bounds**: `bigGen_le_phiBig`,
  `largeGen_le_phiLarge`, `levyTypeOp_radialPowerLyapunov_le`,
  `eventually_levyTypeOp_radialPowerLyapunov_le_add_eps`, and
  `levyTypeOp_radialPowerLyapunov_sub_le_isLittleO`.
- **Local boundedness and Foster–Lyapunov drift criteria**: `bddAbove_levyTypeOp_closedBall`,
  `exists_isGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow`, `isGeneratorLyapunov_drift`,
  `isGeneratorLyapunov_drift_min`, `isGeneratorLyapunov_ball_case2a`,
  `isGeneratorLyapunov_ball_case2a_paper`, `isGeneratorLyapunov_ball_case2a_min`,
  `isGeneratorLyapunov_ball_case2b`, `isGeneratorLyapunov_ball_case2b_paper`, and
  `isGeneratorLyapunov_ball_case2b_min`.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Sections 2–3,
  Lemma 2.1 and Theorem 2.1.

## Formalization notes

- In Lemma 2.1 and Theorem 2.1 Case 1 of the source manuscript, the second-order Taylor integral
  remainder $g(1) - g(0) - g'(0) = \int_0^1 (1 - \theta) g''(\theta)\,\mathrm{d}\theta$ was
  written with an extraneous factor $\frac{1}{2}$ in front of the integral, leading to a
  $\frac{p}{4}$ factor instead of the true $\frac{p}{2}$ factor on the small-jump ball term.
  In Theorem 2.1 Case 2a and Case 2b, the paper's $\frac{p}{4}$ condition is strictly stronger
  than the sharp $\frac{p}{2}$ condition because $C^{\mathrm{ball}} + p - 2 < 0$, so both the
  sharp $\frac{p}{2}$ versions and the paper's $\frac{p}{4}$ versions hold.
- In Theorem 2.1, for $f(u) = K u^{\gamma / p}$ to define a concave Lyapunov rate function on
  $[0, \infty)$, the polynomial lower-bound exponent must satisfy $\gamma \le p$; for
  unrestricted $\gamma > 0$, replacing $\gamma$ by $\min(\gamma, p)$ restores concavity.
- Passing from the exterior asymptotic bound $\mathcal{L} V(x) \le -K V(x)^{\gamma / p}$
  ($\|x\| \ge R_1$) to a global Foster–Lyapunov inequality on $\mathbb{R}^d$ requires local upper
  boundedness of $\mathcal{L} V$ on closed balls (`hloc`), which is not implied by `(A1')`,
  `(A1'')`, `IsLevyMeasure`, and pointwise $V \in \mathcal{D}_0$ alone when large-jump $p$-moments
  blow up on compact sets; see `erratum_local_boundedness_counterexample` in
  `ErrataTaylorRate.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric Asymptotics
open scoped ENNReal RealInnerProductSpace Interval

namespace Papers.arxiv_2509_19177

/-! ### 2. Big-Jump and Large-Jump Bounds and Combined Generator Estimate -/

section BigLargeCombinedBounds

variable {d : ℕ}

/-- Pointwise intermediate-jump annulus bound
$\mathcal{L}^{\mathrm{big}} V(x) \le \phi^{\mathrm{big}}(x) =
\frac{p}{2} \|x\|^{p - 1} \int_{\mathcal{A}(\|x\|^\lambda, \|x\|)} \|u\|\,\nu(x, \mathrm{d}u)$
for $V(x) = 1 + \varphi(x)^p$ ($0 < p < 1$) when $\|x\| > 1$. -/
theorem bigGen_le_phiBig
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p : ℝ} (lam : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖)
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν) :
    bigGen ν lam (radialPowerLyapunov p φ) x ≤ phiBig ν p lam x := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hint_lhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - ⟪eucGrad V x, u⟫) (annulus0 (‖x‖ ^ lam) ‖x‖) (ν x) :=
    integrableOn_bigGen_integrand hV hν hx
  have hint_norm : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖)
      (annulus0 (‖x‖ ^ lam) ‖x‖) (ν x) :=
    integrableOn_annulus_norm hν (Real.rpow_pos_of_pos hx_pos lam) ‖x‖
  have hint_rhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      (p / 2) * ‖x‖ ^ (p - 1) * ‖u‖) (annulus0 (‖x‖ ^ lam) ‖x‖) (ν x) :=
    hint_norm.const_mul ((p / 2) * ‖x‖ ^ (p - 1))
  have hpt : ∀ u ∈ annulus0 (‖x‖ ^ lam) ‖x‖,
      V (x + u) - V x - ⟪eucGrad V x, u⟫ ≤ (p / 2) * ‖x‖ ^ (p - 1) * ‖u‖ := by
    intro u hu
    rw [mem_annulus0_iff] at hu
    have hVx : V x = 1 + ‖x‖ ^ p := radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hx
    have hVxu : V (x + u) ≤ 1 + ‖x + u‖ ^ p :=
      radialPowerLyapunov_le_one_add_norm_rpow hp0.le hφ (x + u)
    have hgrad : ⟪eucGrad V x, u⟫ = p * ‖x‖ ^ (p - 1) * ‖u‖ * angleCos x u := by
      rw [eucGrad_radialPowerLyapunov hx hφ.2.2.1, inner_smul_left, RCLike.conj_to_real,
        inner_eq_norm_mul_norm_mul_angleCos]
      have hp_split : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      calc
        p * ‖x‖ ^ (p - 2) * (‖x‖ * ‖u‖ * angleCos x u)
            = p * (‖x‖ ^ (p - 2) * ‖x‖) * ‖u‖ * angleCos x u := by ring
        _ = p * ‖x‖ ^ (p - 1) * ‖u‖ * angleCos x u := by rw [hp_split]
    have hnorm_sq : ‖x + u‖ ^ 2 / ‖x‖ ^ 2 =
        1 + 2 * (‖u‖ / ‖x‖) * angleCos x u + (‖u‖ / ‖x‖) ^ 2 := by
      have hin_sq : ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ‖x‖ * ‖u‖ * angleCos x u + ‖u‖ ^ 2 := by
        have hcomm : angleCos u x = angleCos x u := by
          rw [angleCos_apply, angleCos_apply, real_inner_comm]
        rw [← real_inner_self_eq_norm_sq (x + u), inner_add_left, inner_add_right,
          inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          inner_eq_norm_mul_norm_mul_angleCos u x, hcomm,
          inner_eq_norm_mul_norm_mul_angleCos x u]
        ring
      rw [hin_sq]
      field_simp [hx_pos.ne']
    have hratio_nn : 0 ≤ ‖u‖ / ‖x‖ := div_nonneg (norm_nonneg u) hx_pos.le
    have hratio_le : ‖u‖ / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hu.2.le
    have hsq_le : (‖u‖ / ‖x‖) ^ 2 ≤ ‖u‖ / ‖x‖ := by nlinarith
    set s : ℝ := (1 + 2 * angleCos x u) * (‖u‖ / ‖x‖)
    have hnorm_le_s : ‖x + u‖ ^ 2 / ‖x‖ ^ 2 ≤ 1 + s := by
      dsimp only [s]; linarith
    have hs_ge : -1 ≤ s := by
      have hcos_ge : -1 ≤ angleCos x u := (abs_le.mp (abs_angleCos_le_one x u)).1
      have h12 : -1 ≤ 1 + 2 * angleCos x u := by linarith
      dsimp only [s]
      nlinarith
    have hp2_nn : 0 ≤ p / 2 := div_nonneg hp0.le zero_le_two
    have hp2_le : p / 2 ≤ 1 := by linarith
    have hrpow_le : (‖x + u‖ ^ 2 / ‖x‖ ^ 2) ^ (p / 2) ≤ 1 + (p / 2) * s := by
      have h1 : (‖x + u‖ ^ 2 / ‖x‖ ^ 2) ^ (p / 2) ≤ (1 + s) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) hnorm_le_s hp2_nn
      exact h1.trans (rpow_one_add_le_one_add_mul_self hs_ge hp2_nn hp2_le)
    have hdiv_rpow : (‖x + u‖ ^ 2 / ‖x‖ ^ 2) ^ (p / 2) = ‖x + u‖ ^ p / ‖x‖ ^ p := by
      have hsq : ‖x + u‖ ^ 2 / ‖x‖ ^ 2 = (‖x + u‖ / ‖x‖) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast (‖x + u‖ / ‖x‖) 2,
        ← Real.rpow_mul (div_nonneg (norm_nonneg _) hx_pos.le), Nat.cast_ofNat,
        show (2 : ℝ) * (p / 2) = p by ring, Real.div_rpow (norm_nonneg _) hx_pos.le]
    rw [hdiv_rpow] at hrpow_le
    have hxp_pos : 0 < ‖x‖ ^ p := Real.rpow_pos_of_pos hx_pos p
    have hxu_p : ‖x + u‖ ^ p ≤ ‖x‖ ^ p + (p / 2) * ‖x‖ ^ p * s := by
      have h1 := (div_le_iff₀ hxp_pos).mp hrpow_le
      linarith
    have hxp_div : ‖x‖ ^ p * (‖u‖ / ‖x‖) = ‖x‖ ^ (p - 1) * ‖u‖ := by
      have hp1_eq : ‖x‖ ^ p = ‖x‖ ^ (p - 1) * ‖x‖ := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      rw [hp1_eq]
      field_simp [hx_pos.ne']
    have hps_eq : (p / 2) * ‖x‖ ^ p * s =
        (p / 2) * ‖x‖ ^ (p - 1) * ‖u‖ + p * ‖x‖ ^ (p - 1) * ‖u‖ * angleCos x u := by
      dsimp only [s]
      calc
        (p / 2) * ‖x‖ ^ p * ((1 + 2 * angleCos x u) * (‖u‖ / ‖x‖))
            = (p / 2) * (1 + 2 * angleCos x u) * (‖x‖ ^ p * (‖u‖ / ‖x‖)) := by ring
        _ = (p / 2) * (1 + 2 * angleCos x u) * (‖x‖ ^ (p - 1) * ‖u‖) := by rw [hxp_div]
        _ = (p / 2) * ‖x‖ ^ (p - 1) * ‖u‖ + p * ‖x‖ ^ (p - 1) * ‖u‖ * angleCos x u := by ring
    linarith [hVx, hVxu, hgrad, hxu_p, hps_eq]
  have hmono : bigGen ν lam V x ≤
      ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, (p / 2) * ‖x‖ ^ (p - 1) * ‖u‖ ∂(ν x) := by
    rw [bigGen_apply]
    exact setIntegral_mono_on hint_lhs hint_rhs (measurableSet_annulus0 _ _) hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans_eq (phiBig_apply ν p lam x).symm

/-- Pointwise large-jump tail bound
$\mathcal{L}^{\mathrm{large}} V(x) \le \phi^{\mathrm{large}}(x) =
\int_{\mathcal{B}^c(\|x\|)} \|u\|^p\,\nu(x, \mathrm{d}u)$
for $V(x) = 1 + \varphi(x)^p$ ($0 < p < 1$) when $\|x\| > 1$. -/
theorem largeGen_le_phiLarge
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖)
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν) :
    largeGen ν (radialPowerLyapunov p φ) x ≤ phiLarge ν p x := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  have hint_lhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ V (x + u) - V x)
      (complBall0 ‖x‖) (ν x) :=
    integrableOn_largeGen_integrand hV hν hx
  have hint_rhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
      (complBall0 ‖x‖) (ν x) :=
    integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain hp0 hν hφ hV hx.le
  have hpt : ∀ u ∈ complBall0 ‖x‖, V (x + u) - V x ≤ ‖u‖ ^ p := fun u _ ↦ by
    have hVx : V x = 1 + ‖x‖ ^ p := radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hx
    have hVxu : V (x + u) ≤ 1 + ‖x + u‖ ^ p :=
      radialPowerLyapunov_le_one_add_norm_rpow hp0.le hφ (x + u)
    have htri : ‖x + u‖ ^ p ≤ (‖x‖ + ‖u‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x u) hp0.le
    have hsub : (‖x‖ + ‖u‖) ^ p ≤ ‖x‖ ^ p + ‖u‖ ^ p :=
      Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg u) hp0.le hp1.le
    linarith
  rw [largeGen_apply, phiLarge_apply]
  exact setIntegral_mono_on hint_lhs hint_rhs (measurableSet_complBall0 _) hpt

/-- Combined non-asymptotic generator upper bound for $V(x) = 1 + \varphi(x)^p$ when
$1 < \|x\| - \|x\|^\lambda$. -/
theorem levyTypeOp_radialPowerLyapunov_le
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hx : 1 < ‖x‖ - ‖x‖ ^ lam) :
    levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤
      driftGen ℓ ν (radialPowerLyapunov p φ) x +
        (p / 2) * (ballPrefactorPos p lam x * phiBallPos ν p lam x +
          (p - 2) * ballPrefactorNeg p lam x * phiBallNeg ν p lam x) +
        phiBig ν p lam x + phiLarge ν p x := by
  have hx1 : 1 < ‖x‖ := by linarith [Real.rpow_nonneg (norm_nonneg x) lam]
  rw [levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen ℓ hlam1 hV hν hx1]
  have hball := ballGen_le ν hp0 hp1 hφ hν hx
  have hbig := bigGen_le_phiBig ν lam hp0 hp1 hφ hν hx1 hV
  have hlarge := largeGen_le_phiLarge ν hp0 hp1 hφ hν hx1 hV
  linarith

/-- Combined asymptotic $\varepsilon$-bound for $\mathcal{L} V(x)$ as $\|x\| \to \infty$ when
$\mathcal{L}^{\mathrm{drift}} V(x) \le -p \zeta \phi^{\mathrm{drift}}(x)$ eventually. -/
theorem eventually_levyTypeOp_radialPowerLyapunov_le_add_eps
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤
        -p * ζ * phiDrift ℓ ν p x +
          (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
            (p - 2) * (1 - ε) * phiBallNeg ν p lam x) +
          phiBig ν p lam x + phiLarge ν p x := by
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      1 < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  have hball := eventually_ballGen_le_add_eps ν hp0 hp1 hlam1 hφ hν hε
  filter_upwards [h1, hdrift, hball] with x hx1 hdx hbx
  rw [levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen ℓ hlam1 hV (hν x) hx1]
  have hbig := bigGen_le_phiBig ν lam hp0 hp1 hφ (hν x) hx1 hV
  have hlarge := largeGen_le_phiLarge ν hp0 hp1 hφ (hν x) hx1 hV
  linarith

/-- Combined asymptotic $o(\phi^{\mathrm{ball}}_+(x))$ bound for $\mathcal{L} V(x)$ as
$\|x\| \to \infty$ when $\mathcal{L}^{\mathrm{drift}} V(x) \le -p \zeta \phi^{\mathrm{drift}}(x)$
eventually. -/
theorem levyTypeOp_radialPowerLyapunov_sub_le_isLittleO
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x) :
    ∃ err : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
        levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤
          -p * ζ * phiDrift ℓ ν p x +
            (p / 2) * (phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x) +
            err x + phiBig ν p lam x + phiLarge ν p x) ∧
      err =o[cobounded (EuclideanSpace ℝ (Fin d))] (phiBallPos ν p lam) := by
  obtain ⟨err, herr_le, herr_o⟩ :=
    ballGen_sub_le_isLittleO_phiBallPos ν hp0 hp1 hlam1 hφ hν
  refine ⟨err, ?_, herr_o⟩
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      1 < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  filter_upwards [h1, hdrift, herr_le] with x hx1 hdx hbx
  rw [levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen ℓ hlam1 hV (hν x) hx1]
  have hbig := bigGen_le_phiBig ν lam hp0 hp1 hφ (hν x) hx1 hV
  have hlarge := largeGen_le_phiLarge ν hp0 hp1 hφ (hν x) hx1 hV
  linarith

end BigLargeCombinedBounds

/-! ### 3. Local Boundedness and Continuous-Time Foster–Lyapunov Drift Conditions -/

section FosterLyapunovDrift

variable {d : ℕ}

private lemma rpow_gamma_div_p_le_two_mul {p γ r : ℝ}
    (hp0 : 0 < p) (hγ0 : 0 < γ) (hγp : γ ≤ p) (hr1 : 1 < r) :
    (1 + r ^ p) ^ (γ / p) ≤ 2 * r ^ γ := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h1p : 1 ≤ r ^ p := Real.one_le_rpow hr1.le hp0.le
  have hqp_pos : 0 < γ / p := div_pos hγ0 hp0
  have hqp_le : γ / p ≤ 1 := (div_le_one hp0).mpr hγp
  calc
    (1 + r ^ p) ^ (γ / p) ≤ (2 * r ^ p) ^ (γ / p) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hqp_pos.le
    _ = 2 ^ (γ / p) * (r ^ p) ^ (γ / p) :=
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hr0.le p)
    _ = 2 ^ (γ / p) * r ^ γ := by
      rw [← Real.rpow_mul hr0.le, mul_div_cancel₀ _ hp0.ne']
    _ ≤ 2 ^ (1 : ℝ) * r ^ γ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two hqp_le) (Real.rpow_nonneg hr0.le γ)
    _ = 2 * r ^ γ := by rw [Real.rpow_one]

private lemma exists_uniform_taylor_bound_closedBall
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
        ‖f (x + u) - f x - ⟪eucGrad f x, u⟫‖ ≤ C * ‖u‖ ^ 2 := by
  let F := fderiv ℝ f
  have hF1 : ContDiff ℝ 1 F := hf.fderiv_right (by norm_num)
  have hF_diff : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hF'_cont : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
  obtain ⟨y₀, _, hy₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hF'_cont.norm.continuousOn
  refine ⟨‖fderiv ℝ F y₀‖, norm_nonneg _, fun x hx u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hsub_ball :
      Metric.closedBall x 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    calc
      ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hy hx
      _ = R + 1 := add_comm 1 R
  have hF_lip : ∀ y ∈ Metric.closedBall x 1, ‖F y - F x‖ ≤ ‖fderiv ℝ F y₀‖ * ‖y - x‖ :=
    fun y hy ↦ (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hF_diff z) (fun z hz ↦ hy₀ (hsub_ball hz))
      (Metric.mem_closedBall_self zero_le_one) hy
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y - f x - F x (y - x)
  have hh_deriv : ∀ y, HasFDerivAt h (F y - F x) y := fun y ↦ by
    have h1 := ((hf.differentiable (by norm_num)) y).hasFDerivAt.sub_const (f x)
    have h2 : HasFDerivAt (fun z ↦ F x (z - x)) (F x) y := by
      have heq : (fun z ↦ F x (z - x)) = fun z ↦ F x z - F x x :=
        funext fun z ↦ (F x).map_sub z x
      rw [heq]; exact (F x).hasFDerivAt.sub_const (F x x)
    exact h1.sub h2
  have hseg_sub : segment ℝ x (x + u) ⊆ Metric.closedBall x 1 :=
    (convex_closedBall x 1).segment_subset (Metric.mem_closedBall_self zero_le_one)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
  have hh_bound : ∀ y ∈ segment ℝ x (x + u), ‖fderiv ℝ h y‖ ≤ ‖fderiv ℝ F y₀‖ * ‖u‖ := by
    intro y hy
    rw [(hh_deriv y).fderiv]
    have hyx : ‖y - x‖ ≤ ‖u‖ := by
      rcases hy with ⟨a, b, _, hb, hab, rfl⟩
      have hdiff : a • x + b • (x + u) - x = b • u := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg u) (by linarith)
    exact (hF_lip y (hseg_sub hy)).trans (mul_le_mul_of_nonneg_left hyx (norm_nonneg _))
  have hmvi := (convex_segment x (x + u)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hh_deriv z).differentiableAt) hh_bound
    (left_mem_segment ℝ x (x + u)) (right_mem_segment ℝ x (x + u))
  have hhx : h x = 0 := by simp [h]
  have hhxu : h (x + u) = f (x + u) - f x - ⟪eucGrad f x, u⟫ := by simp [h, F, inner_eucGrad]
  rw [hhxu, hhx, sub_zero, add_sub_cancel_left] at hmvi
  exact hmvi.trans_eq (by ring)

/-- Local upper boundedness of $\mathcal{L} V(x)$ on closed balls $\overline{B}(0, R)$ when
$\|\ell(x)\|$, $\int_{\mathcal{B}(1)} \|u\|^2\,\nu(x, \mathrm{d}u)$, and
$\int_{\mathcal{B}^c(1)} \|u\|^p\,\nu(x, \mathrm{d}u)$ are bounded on closed balls. -/
theorem bddAbove_levyTypeOp_closedBall
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hℓ_loc : ∀ R : ℝ, BddAbove ((fun x ↦ ‖ℓ x‖) '' Metric.closedBall 0 R))
    (hball_loc : ∀ R : ℝ,
      BddAbove ((fun x ↦ ∫ u in openBall0 1, ‖u‖ ^ 2 ∂(ν x)) '' Metric.closedBall 0 R))
    (hlarge_loc : ∀ R : ℝ,
      BddAbove ((fun x ↦ ∫ u in complBall0 1, ‖u‖ ^ p ∂(ν x)) '' Metric.closedBall 0 R))
    (R : ℝ) :
    BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R) := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  set R₁ : ℝ := max R 0
  have hR₁ : 0 ≤ R₁ := le_max_right R 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R₁ :=
    Metric.mem_closedBall_self hR₁
  obtain ⟨Mℓ, hMℓ⟩ := hℓ_loc R₁
  obtain ⟨Mball, hMball⟩ := hball_loc R₁
  obtain ⟨Mlarge, hMlarge⟩ := hlarge_loc R₁
  have hMℓ_nn : 0 ≤ Mℓ := (norm_nonneg (ℓ 0)).trans (hMℓ ⟨0, h0_mem, rfl⟩)
  have hMball_nn : 0 ≤ Mball :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hMball ⟨0, h0_mem, rfl⟩)
  have hMlarge_nn : 0 ≤ Mlarge :=
    (integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg u) p).trans (hMlarge ⟨0, h0_mem, rfl⟩)
  have hV2 : ContDiff ℝ 2 V := contDiff_radialPowerLyapunov hφ
  obtain ⟨y₁, _, hy₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).exists_isMaxOn
    ⟨0, h0_mem⟩ (hV2.continuous_fderiv (by norm_num)).norm.continuousOn
  set Mg : ℝ := ‖fderiv ℝ V y₁‖
  have hMg_nn : 0 ≤ Mg := norm_nonneg _
  obtain ⟨Ctay, hCtay_nn, hCtay⟩ := exists_uniform_taylor_bound_closedBall hV2 hR₁
  refine ⟨Mℓ * Mg + Ctay * Mball + (R₁ ^ p + 1) * Mlarge, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : x ∈ Metric.closedBall 0 R₁ :=
    Metric.closedBall_subset_closedBall (le_max_left R 0) hx
  have hx_norm : ‖x‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1
  have hgrad_le : ‖eucGrad V x‖ ≤ Mg := by
    by_cases hg : eucGrad V x = 0
    · simp [hg, hMg_nn]
    · have hpos : 0 < ‖eucGrad V x‖ := norm_pos_iff.mpr hg
      have h1 : ‖eucGrad V x‖ * ‖eucGrad V x‖ = fderiv ℝ V x (eucGrad V x) := by
        rw [← sq, ← real_inner_self_eq_norm_sq, inner_eucGrad]
      have h2 : fderiv ℝ V x (eucGrad V x) ≤ ‖fderiv ℝ V x‖ * ‖eucGrad V x‖ :=
        (le_abs_self _).trans ((fderiv ℝ V x).le_opNorm (eucGrad V x))
      exact (le_of_mul_le_mul_right (h1.trans_le h2) hpos).trans (hy₁ hx1)
  have hdrift_le : ⟪ℓ x, eucGrad V x⟫ ≤ Mℓ * Mg :=
    (abs_real_inner_le_norm (ℓ x) (eucGrad V x) |>.trans' (le_abs_self _)).trans
      (mul_le_mul (hMℓ ⟨x, hx1, rfl⟩) hgrad_le (norm_nonneg _) hMℓ_nn)
  have hsplit : ∫ u, levyTypeIntegrand V x u ∂(ν x) =
      (∫ u in openBall0 1, levyTypeIntegrand V x u ∂(ν x)) +
        (∫ u in complBall0 1, levyTypeIntegrand V x u ∂(ν x)) := by
    have hcompl : (openBall0 (d := d) 1)ᶜ = complBall0 1 := by ext u; simp
    rw [← hcompl]
    exact (integral_add_compl (measurableSet_openBall0 1)
      (integrable_levyTypeIntegrand hV (hν x))).symm
  have hball_int : ∫ u in openBall0 1, levyTypeIntegrand V x u ∂(ν x) ≤ Ctay * Mball := by
    have hset : (openBall0 (d := d) 1) = {u | ‖u‖ < 1} := by ext u; simp
    have hint1 : IntegrableOn (levyTypeIntegrand V x) (openBall0 1) (ν x) := by
      rw [hset]; exact integrableOn_levyTypeIntegrand_ball hV2 (hν x)
    have hint2 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ Ctay * ‖u‖ ^ 2)
        (openBall0 1) (ν x) :=
      (integrableOn_openBall_norm_sq (hν x) 1).const_mul Ctay
    have hmono : ∫ u in openBall0 1, levyTypeIntegrand V x u ∂(ν x) ≤
        ∫ u in openBall0 1, Ctay * ‖u‖ ^ 2 ∂(ν x) := by
      refine setIntegral_mono_on hint1 hint2 (measurableSet_openBall0 1) fun u hu ↦ ?_
      rw [mem_openBall0_iff] at hu
      rw [levyTypeIntegrand_apply]
      split_ifs
      exact (Real.le_norm_self _).trans (hCtay x hx1 u hu.le)
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hMball ⟨x, hx1, rfl⟩) hCtay_nn)
  have hlarge_int :
      ∫ u in complBall0 1, levyTypeIntegrand V x u ∂(ν x) ≤ (R₁ ^ p + 1) * Mlarge := by
    have hsub : IntegrableOn (fun u ↦ V (x + u) - V x) (complBall0 1) (ν x) :=
      (hV.2 x).mono_set fun u hu ↦ by rw [mem_complBall0_iff] at hu; exact hu
    have hint1 : IntegrableOn (levyTypeIntegrand V x) (complBall0 1) (ν x) := by
      refine hsub.congr_fun (fun u hu ↦ ?_) (measurableSet_complBall0 1)
      rw [mem_complBall0_iff] at hu
      rw [levyTypeIntegrand_apply]
      split_ifs with h
      · exact absurd h (not_lt.mpr hu)
      · simp
    have hint2 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ (R₁ ^ p + 1) * ‖u‖ ^ p)
        (complBall0 1) (ν x) :=
      (integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain
        hp0 (hν x) hφ hV le_rfl).const_mul _
    have hmono : ∫ u in complBall0 1, levyTypeIntegrand V x u ∂(ν x) ≤
        ∫ u in complBall0 1, (R₁ ^ p + 1) * ‖u‖ ^ p ∂(ν x) := by
      refine setIntegral_mono_on hint1 hint2 (measurableSet_complBall0 1) fun u hu ↦ ?_
      rw [mem_complBall0_iff] at hu
      rw [levyTypeIntegrand_apply]
      split_ifs with h
      · exact absurd h (not_lt.mpr hu)
      · have hVx1 : 1 ≤ V x := one_le_radialPowerLyapunov hφ.1 x
        have hVxu : V (x + u) ≤ 1 + ‖x + u‖ ^ p :=
          radialPowerLyapunov_le_one_add_norm_rpow hp0.le hφ (x + u)
        have htri : ‖x + u‖ ^ p ≤ ‖x‖ ^ p + ‖u‖ ^ p :=
          (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x u) hp0.le).trans
            (Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg u) hp0.le hp1.le)
        have hxp : ‖x‖ ^ p ≤ R₁ ^ p * ‖u‖ ^ p := by
          have h1 : 1 ≤ ‖u‖ ^ p := Real.one_le_rpow hu hp0.le
          calc
            ‖x‖ ^ p ≤ R₁ ^ p := Real.rpow_le_rpow (norm_nonneg x) hx_norm hp0.le
            _ = R₁ ^ p * 1 := (mul_one _).symm
            _ ≤ R₁ ^ p * ‖u‖ ^ p :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR₁ p)
        linarith
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hMlarge ⟨x, hx1, rfl⟩) (by positivity))
  rw [levyTypeOp_apply, hsplit]
  linarith

/-- Bridge from an asymptotic power-law generator bound $L V(x) \le -K_0 \|x\|^\gamma$
($K_0 > 0$, $0 < \gamma \le p$) and local boundedness on closed balls to the continuous-time
Foster–Lyapunov condition `IsGeneratorLyapunov` with rate $f(u) = (K_0 / 2) u^{\gamma / p}$. -/
theorem exists_isGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    {p : ℝ} (hp0 : 0 < p) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hloc : ∀ R : ℝ, BddAbove ((L (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    {K₀ γ : ℝ} (hK₀ : 0 < K₀) (hγ0 : 0 < γ) (hγp : γ ≤ p)
    (hle : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      L (radialPowerLyapunov p φ) x ≤ -K₀ * ‖x‖ ^ γ) :
    ∃ (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      IsGeneratorLyapunov L (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ (K₀ / 2) * u ^ (γ / p)) K_set C := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hle
  obtain ⟨R₀, _, hR₀⟩ := hle
  set R₁ : ℝ := max R₀ 2
  have hR₁_gt : 1 < R₁ := by linarith [le_max_right R₀ (2 : ℝ)]
  have hR₁_nn : 0 ≤ R₁ := by linarith
  set K_rate : ℝ := K₀ / 2
  have hK_rate : 0 < K_rate := half_pos hK₀
  have hev_V : ∀ x : EuclideanSpace ℝ (Fin d), R₁ ≤ ‖x‖ →
      L V x ≤ -K_rate * V x ^ (γ / p) := fun x hx ↦ by
    have hx0 : R₀ ≤ ‖x‖ := (le_max_left R₀ 2).trans hx
    have hx1 : 1 < ‖x‖ := hR₁_gt.trans_le hx
    have hVx : V x = 1 + ‖x‖ ^ p := radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hx1
    have hrp : V x ^ (γ / p) ≤ 2 * ‖x‖ ^ γ := by
      rw [hVx]; exact rpow_gamma_div_p_le_two_mul hp0 hγ0 hγp hx1
    have h1 := hR₀ (Set.mem_ofPred_eq.mpr hx0)
    have h2 := mul_le_mul_of_nonpos_left hrp (neg_nonpos.mpr hK_rate.le)
    dsimp only [K_rate] at h2 ⊢
    linarith
  obtain ⟨M, hM⟩ := hloc R₁
  set C : ℝ := max M 0 + K_rate * (1 + R₁ ^ p) ^ (γ / p) + 1
  have hC_pos : 0 < C := by positivity
  have hglobal : ∀ x : EuclideanSpace ℝ (Fin d), L V x ≤ -(K_rate * V x ^ (γ / p)) + C := by
    intro x
    by_cases hx : ‖x‖ ≤ R₁
    · have hLx : L V x ≤ max M 0 :=
        (hM ⟨x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx), rfl⟩).trans
          (le_max_left M 0)
      have hVx1 : 1 ≤ V x := one_le_radialPowerLyapunov hφ.1 x
      have hVx_le : V x ≤ 1 + R₁ ^ p :=
        (radialPowerLyapunov_le_one_add_norm_rpow hp0.le hφ x).trans
          (add_le_add_right (Real.rpow_le_rpow (norm_nonneg x) hx hp0.le) 1)
      have hpow_le : K_rate * V x ^ (γ / p) ≤ K_rate * (1 + R₁ ^ p) ^ (γ / p) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hVx_le (div_pos hγ0 hp0).le) hK_rate.le
      dsimp only [C]
      linarith
    · have hLx : L V x ≤ -K_rate * V x ^ (γ / p) := hev_V x (le_of_not_ge hx)
      linarith
  set T : ℝ := (2 * C / K_rate) ^ (1 / γ)
  have hT_nn : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  set R₂ : ℝ := max R₁ (T + 1)
  have hR₂_gt1 : 1 < R₂ := hR₁_gt.trans_le (le_max_left R₁ (T + 1))
  have hT_lt_R₂ : T < R₂ := (lt_add_one T).trans_le (le_max_right R₁ (T + 1))
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  set x₀ : EuclideanSpace ℝ (Fin d) := (R₂ + 1) • e
  have hx₀_mem : x₀ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by linarith), he_norm, mul_one]
    linarith
  have hV_cont : Continuous V := (contDiff_radialPowerLyapunov hφ).continuous
  have hf_rate : IsLyapunovRateFun (fun u : ℝ ↦ K_rate * u ^ (γ / p)) :=
    isLyapunovRateFun_const_mul_rpow hK_rate ⟨div_pos hγ0 hp0, (div_le_one hp0).mpr hγp⟩
  refine ⟨Metric.closedBall 0 R₂, C, hV_cont.measurable,
    one_le_radialPowerLyapunov hφ.1,
    tendsto_radialPowerLyapunov_cobounded hp0 hφ.2.2.1,
    isCompact_closedBall 0 R₂, ⟨x₀, hx₀_mem⟩,
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).bddAbove_image hV_cont.continuousOn,
    hf_rate, hC_pos, hglobal, ?_⟩
  have hsInf : 1 + R₂ ^ p ≤ sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ) := by
    refine le_csInf ⟨V x₀, x₀, hx₀_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
    have hx_gt : R₂ < ‖x‖ := lt_of_not_ge hx
    change 1 + R₂ ^ p ≤ radialPowerLyapunov p φ x
    rw [radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 (hR₂_gt1.trans hx_gt)]
    exact add_le_add_right (Real.rpow_le_rpow (by linarith) hx_gt.le hp0.le) 1
  have hTp_lt : T ^ p < 1 + sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ) :=
    (Real.rpow_lt_rpow hT_nn hT_lt_R₂ hp0).trans_le (by linarith)
  have hT_eq : (T ^ p) ^ (γ / p) = 2 * C / K_rate := by
    calc
      (T ^ p) ^ (γ / p) = T ^ (p * (γ / p)) := (Real.rpow_mul hT_nn p (γ / p)).symm
      _ = T ^ γ := by rw [mul_div_cancel₀ _ hp0.ne']
      _ = (2 * C / K_rate) ^ ((1 / γ) * γ) := (Real.rpow_mul (by positivity) (1 / γ) γ).symm
      _ = 2 * C / K_rate := by rw [one_div_mul_cancel hγ0.ne', Real.rpow_one]
  have hrpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg hT_nn p) hTp_lt (div_pos hγ0 hp0)
  rw [hT_eq] at hrpow_lt
  calc
    2 * C = K_rate * (2 * C / K_rate) := by field_simp [hK_rate.ne']
    _ < K_rate * (1 + sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ)) ^
          (γ / p) :=
      mul_lt_mul_of_pos_left hrpow_lt hK_rate

private lemma eventually_le_of_limsup_ofReal_div
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < g x)
    (htop : Filter.limsup
      (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
      (cobounded (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      f x ≤ ((Filter.limsup
        (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
        (cobounded (EuclideanSpace ℝ (Fin d)))).toReal + δ) * g x := by
  set L := Filter.limsup
    (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
    (cobounded (EuclideanSpace ℝ (Fin d)))
  have hlt : L < ENNReal.ofReal (L.toReal + δ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right L.toReal hδ)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, hg] with x hdiv hgx
  have hle_enn : ENNReal.ofReal (f x) ≤ ENNReal.ofReal ((L.toReal + δ) * g x) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr hgx).ne')
      (Or.inr (ENNReal.ofReal_pos.mpr (by positivity)).ne')).mp hdiv.le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hgx.le)).mp hle_enn

private lemma eventually_ge_of_lt_liminf_ofReal_div
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (htop : Filter.liminf
      (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
      (cobounded (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      ((Filter.liminf
        (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
        (cobounded (EuclideanSpace ℝ (Fin d)))).toReal - δ) * g x ≤ f x := by
  set L := Filter.liminf
    (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
    (cobounded (EuclideanSpace ℝ (Fin d)))
  by_cases hL : L.toReal ≤ δ
  · exact Eventually.of_forall fun x ↦
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hL) (hg x)).trans (hf x)
  · push Not at hL
    have hlt : ENNReal.ofReal (L.toReal - δ) < L := by
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hδ hL.le)).mpr (sub_lt_self L.toReal hδ)
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with x hdiv
    rcases eq_or_lt_of_le (hg x) with hgx0 | hgx
    · rw [← hgx0, mul_zero]; exact hf x
    · have hle_enn : ENNReal.ofReal ((L.toReal - δ) * g x) ≤ ENNReal.ofReal (f x) := by
        rw [ENNReal.ofReal_mul (sub_nonneg.mpr hL.le)]
        exact (ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hgx).ne') (Or.inr ENNReal.ofReal_ne_top)).mp hdiv.le
      exact (ENNReal.ofReal_le_ofReal_iff (hf x)).mp hle_enn

private lemma eventually_phiBallNeg_pos_of_lowerBound
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {p lam K γ : ℝ} (hlow : HasBallNegLowerBound ν p lam K γ) :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < phiBallNeg ν p lam x := by
  filter_upwards [hlow.2.2, tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with x hx hx0
  exact (mul_pos hlow.1 (Real.rpow_pos_of_pos hx0 γ)).trans_le hx

private lemma eventually_levyTypeOp_le_neg_mul_phiBallNeg
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hpos_ball : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < phiBallNeg ν p lam x)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hdrift_ratio : ∀ δ > (0 : ℝ), ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      -p * ζ * phiDrift ℓ ν p x ≤ (α + δ) * phiBallNeg ν p lam x)
    (hineq : α + (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ η > (0 : ℝ), ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤ -η * phiBallNeg ν p lam x := by
  set B : ℝ := (cBall ν p lam).toReal
  set T : ℝ := (cTail ν p lam).toReal
  set Δ : ℝ := -(α + (p / 2) * (B + p - 2) + 2 * T)
  have hΔ : 0 < Δ := neg_pos.mpr hineq
  have hp2_nn : 0 ≤ p / 2 := div_nonneg hp0.le zero_le_two
  have hB2p_nn : 0 ≤ (p / 2) * (B + 2 - p) :=
    mul_nonneg hp2_nn (by linarith [ENNReal.toReal_nonneg (a := cBall ν p lam)])
  set S : ℝ := (p / 2) * (B + 2 - p) + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos hB2p_nn zero_lt_one
  set ε : ℝ := min (1 / 2) (Δ / (4 * S))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hΔ (mul_pos (by norm_num) hS))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set δ : ℝ := Δ / 16
  have hδ0 : 0 < δ := div_pos hΔ (by norm_num)
  have hBall_ev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiBallPos ν p lam x ≤ (B + δ) * phiBallNeg ν p lam x :=
    eventually_le_of_limsup_ofReal_div (phiBallPos ν p lam) (phiBallNeg ν p lam)
      hpos_ball hcBall_top hδ0
  have hTail_ev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiBig ν p lam x + phiLarge ν p x ≤ 2 * (T + δ) * phiBallNeg ν p lam x := by
    have hmax := eventually_le_of_limsup_ofReal_div
      (fun x ↦ max (phiBig ν p lam x) (phiLarge ν p x)) (phiBallNeg ν p lam)
      hpos_ball hcTail_top hδ0
    filter_upwards [hmax] with x hx
    change max (phiBig ν p lam x) (phiLarge ν p x) ≤ (T + δ) * phiBallNeg ν p lam x at hx
    linarith [le_max_left (phiBig ν p lam x) (phiLarge ν p x),
      le_max_right (phiBig ν p lam x) (phiLarge ν p x)]
  have hcomb := eventually_levyTypeOp_radialPowerLyapunov_le_add_eps ℓ ν hp0 hp1 hlam1
    hφ hν hV hdrift hε0
  refine ⟨Δ / 4, div_pos hΔ (by norm_num), ?_⟩
  filter_upwards [hcomb, hdrift_ratio δ hδ0, hBall_ev, hTail_ev, hpos_ball]
    with x hx_op hx_dr hx_ba hx_ta hx_pos
  have h1ε_nn : 0 ≤ 1 + ε := by linarith
  have hε_S : (p / 2) * ε * (B + 2 - p) ≤ Δ / 4 := by
    have h1 : ε ≤ Δ / (4 * S) := min_le_right _ _
    have h2 : (p / 2) * (B + 2 - p) ≤ S := by dsimp only [S]; linarith
    calc
      (p / 2) * ε * (B + 2 - p) = ε * ((p / 2) * (B + 2 - p)) := by ring
      _ ≤ (Δ / (4 * S)) * S :=
          mul_le_mul h1 h2 hB2p_nn (div_pos hΔ (mul_pos (by norm_num) hS)).le
      _ = Δ / 4 := by field_simp [hS.ne']
  have hδ_bd : δ * (3 + (p / 2) * (1 + ε)) ≤ Δ / 4 := by
    have hmul1 : (p / 2) * (1 + ε) ≤ (1 / 2 : ℝ) * 2 :=
      mul_le_mul (by linarith) (by linarith) h1ε_nn (by norm_num)
    have hmul2 : δ * (3 + (p / 2) * (1 + ε)) ≤ δ * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    dsimp only [δ] at hmul2 ⊢
    linarith
  have hcoeff : (α + δ) + (p / 2) * ((1 + ε) * (B + δ) + (p - 2) * (1 - ε)) +
      2 * (T + δ) ≤ -(Δ / 4) := by
    have hid : (α + δ) + (p / 2) * ((1 + ε) * (B + δ) + (p - 2) * (1 - ε)) + 2 * (T + δ) =
        -Δ + (p / 2) * ε * (B + 2 - p) + δ * (3 + (p / 2) * (1 + ε)) := by
      dsimp only [Δ]; ring
    linarith
  have hba_mul : (1 + ε) * phiBallPos ν p lam x ≤
      (1 + ε) * ((B + δ) * phiBallNeg ν p lam x) :=
    mul_le_mul_of_nonneg_left hx_ba h1ε_nn
  have hball_comb : (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
      (p - 2) * (1 - ε) * phiBallNeg ν p lam x) ≤
      (p / 2) * ((1 + ε) * ((B + δ) * phiBallNeg ν p lam x) +
        (p - 2) * (1 - ε) * phiBallNeg ν p lam x) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hba_mul _) hp2_nn
  calc
    levyTypeOp ℓ ν (radialPowerLyapunov p φ) x
        ≤ -p * ζ * phiDrift ℓ ν p x +
            (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
              (p - 2) * (1 - ε) * phiBallNeg ν p lam x) +
            phiBig ν p lam x + phiLarge ν p x := hx_op
    _ ≤ (α + δ) * phiBallNeg ν p lam x +
          (p / 2) * ((1 + ε) * ((B + δ) * phiBallNeg ν p lam x) +
            (p - 2) * (1 - ε) * phiBallNeg ν p lam x) +
          2 * (T + δ) * phiBallNeg ν p lam x :=
        by linarith [hx_dr, hball_comb, hx_ta]
    _ = ((α + δ) + (p / 2) * ((1 + ε) * (B + δ) + (p - 2) * (1 - ε)) + 2 * (T + δ)) *
          phiBallNeg ν p lam x := by ring
    _ ≤ -(Δ / 4) * phiBallNeg ν p lam x :=
        mul_le_mul_of_nonneg_right hcoeff hx_pos.le

/-- **Drift-induced Foster–Lyapunov ergodicity (sharp $p/2$ Taylor factor)**:
Under the drift lower bound
$\phi^{\mathrm{drift}}(x) \ge K_{\mathrm{drift}} \|x\|^{\gamma_{\mathrm{drift}}}$
with $0 < \gamma_{\mathrm{drift}} \le p$, local upper boundedness of $\mathcal{L} V$ on closed
balls, finite asymptotic ratios $\tilde{C}^{\mathrm{drift}}_+$, $\tilde{C}^{\mathrm{drift}}_-$,
$C^{\mathrm{big}}$, $C^{\mathrm{large}}$, and the strict drift inequality
$-p\zeta + \frac{p}{2}\bigl(\tilde{C}^{\mathrm{drift}}_+ +
(p - 2)\tilde{C}^{\mathrm{drift}}_-\bigr) + C^{\mathrm{big}} + C^{\mathrm{large}} < 0$,
$V(x) = 1 + \varphi(x)^p$ satisfies `IsGeneratorLyapunov` with rate
$f(u) = K u^{\gamma_{\mathrm{drift}} / p}$ for some $K > 0$. -/
theorem isGeneratorLyapunov_drift (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_drift γ_drift : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasDriftLowerBound ℓ ν p K_drift γ_drift)
    (hγp : γ_drift ≤ p)
    (hcPos_top : cTildeDriftPos ℓ ν p lam ≠ ⊤)
    (hcNeg_top : cTildeDriftNeg ℓ ν p lam ≠ ⊤)
    (hcBig_top : cBig ℓ ν p lam ≠ ⊤)
    (hcLarge_top : cLarge ℓ ν p ≠ ⊤)
    (hineq : -p * ζ + (p / 2) * ((cTildeDriftPos ℓ ν p lam).toReal +
        (p - 2) * (cTildeDriftNeg ℓ ν p lam).toReal) +
        (cBig ℓ ν p lam).toReal + (cLarge ℓ ν p).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (γ_drift / p)) K_set C := by
  set c₁ : ℝ := (cTildeDriftPos ℓ ν p lam).toReal
  set c₂ : ℝ := (cTildeDriftNeg ℓ ν p lam).toReal
  set c₃ : ℝ := (cBig ℓ ν p lam).toReal
  set c₄ : ℝ := (cLarge ℓ ν p).toReal
  set Δ : ℝ := -(-p * ζ + (p / 2) * (c₁ + (p - 2) * c₂) + c₃ + c₄)
  have hΔ : 0 < Δ := neg_pos.mpr hineq
  have hp2_nn : 0 ≤ p / 2 := div_nonneg hp0.le zero_le_two
  have hc_nn : 0 ≤ (p / 2) * (c₁ + (2 - p) * c₂) :=
    mul_nonneg hp2_nn (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg))
  set S : ℝ := (p / 2) * (c₁ + (2 - p) * c₂) + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos hc_nn zero_lt_one
  set ε : ℝ := min (1 / 2) (Δ / (4 * S))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hΔ (mul_pos (by norm_num) hS))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set δ : ℝ := Δ / 16
  have hδ0 : 0 < δ := div_pos hΔ (by norm_num)
  have hpos_dr : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < phiDrift ℓ ν p x := by
    filter_upwards [hlow.2.2,
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hx0
    exact (mul_pos hlow.1 (Real.rpow_pos_of_pos hx0 γ_drift)).trans_le hx
  have h1 := eventually_le_of_limsup_ofReal_div (phiBallPos ν p lam) (phiDrift ℓ ν p)
    hpos_dr hcPos_top hδ0
  have h2 := eventually_ge_of_lt_liminf_ofReal_div (phiBallNeg ν p lam) (phiDrift ℓ ν p)
    (phiBallNeg_nonneg ν p lam) (phiDrift_nonneg ℓ ν p) hcNeg_top hδ0
  have h3 := eventually_le_of_limsup_ofReal_div (phiBig ν p lam) (phiDrift ℓ ν p)
    hpos_dr hcBig_top hδ0
  have h4 := eventually_le_of_limsup_ofReal_div (phiLarge ν p) (phiDrift ℓ ν p)
    hpos_dr hcLarge_top hδ0
  have hcomb := eventually_levyTypeOp_radialPowerLyapunov_le_add_eps ℓ ν hp0 hp1 hlam1
    hφ hν hV hdrift hε0
  have hle_rpow : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤ -((Δ / 4) * K_drift) * ‖x‖ ^ γ_drift := by
    filter_upwards [hcomb, h1, h2, h3, h4, hpos_dr, hlow.2.2]
      with x hx_op hx1 hx2 hx3 hx4 hx_pos hx_low
    change phiBallPos ν p lam x ≤ (c₁ + δ) * phiDrift ℓ ν p x at hx1
    change (c₂ - δ) * phiDrift ℓ ν p x ≤ phiBallNeg ν p lam x at hx2
    change phiBig ν p lam x ≤ (c₃ + δ) * phiDrift ℓ ν p x at hx3
    change phiLarge ν p x ≤ (c₄ + δ) * phiDrift ℓ ν p x at hx4
    have hneg_mul : (p - 2) * (1 - ε) * phiBallNeg ν p lam x ≤
        (p - 2) * (1 - ε) * ((c₂ - δ) * phiDrift ℓ ν p x) :=
      mul_le_mul_of_nonpos_left hx2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hε_S : (p / 2) * ε * (c₁ + (2 - p) * c₂) ≤ Δ / 4 := by
      have h1' : ε ≤ Δ / (4 * S) := min_le_right _ _
      have h2' : (p / 2) * (c₁ + (2 - p) * c₂) ≤ S := by dsimp only [S]; linarith
      calc
        (p / 2) * ε * (c₁ + (2 - p) * c₂) = ε * ((p / 2) * (c₁ + (2 - p) * c₂)) := by ring
        _ ≤ (Δ / (4 * S)) * S :=
            mul_le_mul h1' h2' hc_nn (div_pos hΔ (mul_pos (by norm_num) hS)).le
        _ = Δ / 4 := by field_simp [hS.ne']
    have hδ_bd : δ * ((p / 2) * ((1 + ε) + (2 - p) * (1 - ε)) + 2) ≤ Δ / 4 := by
      have hmul0 : (2 - p) * (1 - ε) ≤ 2 * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have hmul1 : (p / 2) * ((1 + ε) + (2 - p) * (1 - ε)) ≤ (1 / 2 : ℝ) * 4 :=
        mul_le_mul (by linarith) (by linarith)
          (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (by norm_num)
      have hmul2 : δ * ((p / 2) * ((1 + ε) + (2 - p) * (1 - ε)) + 2) ≤ δ * 4 :=
        mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      dsimp only [δ] at hmul2 ⊢
      linarith
    have hcoeff : -p * ζ + (p / 2) * ((1 + ε) * (c₁ + δ) + (p - 2) * (1 - ε) * (c₂ - δ)) +
        (c₃ + δ) + (c₄ + δ) ≤ -(Δ / 4) := by
      have hid : -p * ζ + (p / 2) * ((1 + ε) * (c₁ + δ) + (p - 2) * (1 - ε) * (c₂ - δ)) +
          (c₃ + δ) + (c₄ + δ) = -Δ + (p / 2) * ε * (c₁ + (2 - p) * c₂) +
          δ * ((p / 2) * ((1 + ε) + (2 - p) * (1 - ε)) + 2) := by
        dsimp only [Δ]; ring
      linarith
    have hball_comb : (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
        (p - 2) * (1 - ε) * phiBallNeg ν p lam x) ≤
        (p / 2) * ((1 + ε) * ((c₁ + δ) * phiDrift ℓ ν p x) +
          (p - 2) * (1 - ε) * ((c₂ - δ) * phiDrift ℓ ν p x)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hx1 (by linarith)) hneg_mul) hp2_nn
    have hop_dr : levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤ -(Δ / 4) * phiDrift ℓ ν p x :=
      calc
        levyTypeOp ℓ ν (radialPowerLyapunov p φ) x
            ≤ -p * ζ * phiDrift ℓ ν p x +
                (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
                  (p - 2) * (1 - ε) * phiBallNeg ν p lam x) +
                phiBig ν p lam x + phiLarge ν p x := hx_op
        _ ≤ -p * ζ * phiDrift ℓ ν p x +
              (p / 2) * ((1 + ε) * ((c₁ + δ) * phiDrift ℓ ν p x) +
                (p - 2) * (1 - ε) * ((c₂ - δ) * phiDrift ℓ ν p x)) +
              (c₃ + δ) * phiDrift ℓ ν p x + (c₄ + δ) * phiDrift ℓ ν p x :=
            by linarith [hball_comb, hx3, hx4]
        _ = (-p * ζ + (p / 2) * ((1 + ε) * (c₁ + δ) + (p - 2) * (1 - ε) * (c₂ - δ)) +
              (c₃ + δ) + (c₄ + δ)) * phiDrift ℓ ν p x := by ring
        _ ≤ -(Δ / 4) * phiDrift ℓ ν p x := mul_le_mul_of_nonneg_right hcoeff hx_pos.le
    calc
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x
          ≤ -(Δ / 4) * phiDrift ℓ ν p x := hop_dr
      _ ≤ -(Δ / 4) * (K_drift * ‖x‖ ^ γ_drift) :=
          mul_le_mul_of_nonpos_left hx_low (by linarith)
      _ = -((Δ / 4) * K_drift) * ‖x‖ ^ γ_drift := by ring
  obtain ⟨K_set, C, hgen⟩ := exists_isGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hd
    (levyTypeOp ℓ ν) hp0 hφ hloc (mul_pos (div_pos hΔ (by norm_num)) hlow.1)
    hlow.2.1 hγp hle_rpow
  exact ⟨((Δ / 4) * K_drift) / 2, K_set, C,
    half_pos (mul_pos (div_pos hΔ (by norm_num)) hlow.1), hgen⟩

private lemma eventually_const_mul_rpow_min_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K γ p : ℝ} (hK : 0 < K)
    (hf : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ f x) :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ min γ p ≤ f x := by
  filter_upwards [hf,
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hx1
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)) hK.le).trans hx

/-- **Drift-induced Foster–Lyapunov ergodicity (`min(γ_drift, p)` exponent variant)**:
When `HasDriftLowerBound ℓ ν p K_drift γ_drift` holds with any $\gamma_{\mathrm{drift}} > 0$
(not necessarily $\le p$), `IsGeneratorLyapunov` holds with concave rate exponent
$\min(\gamma_{\mathrm{drift}}, p) / p$. -/
theorem isGeneratorLyapunov_drift_min (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_drift γ_drift : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasDriftLowerBound ℓ ν p K_drift γ_drift)
    (hcPos_top : cTildeDriftPos ℓ ν p lam ≠ ⊤)
    (hcNeg_top : cTildeDriftNeg ℓ ν p lam ≠ ⊤)
    (hcBig_top : cBig ℓ ν p lam ≠ ⊤)
    (hcLarge_top : cLarge ℓ ν p ≠ ⊤)
    (hineq : -p * ζ + (p / 2) * ((cTildeDriftPos ℓ ν p lam).toReal +
        (p - 2) * (cTildeDriftNeg ℓ ν p lam).toReal) +
        (cBig ℓ ν p lam).toReal + (cLarge ℓ ν p).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (min γ_drift p / p)) K_set C :=
  isGeneratorLyapunov_drift hd ℓ ν hp0 hp1 hlam1 hφ hν hV hloc hdrift
    ⟨hlow.1, lt_min hlow.2.1 hp0, eventually_const_mul_rpow_min_le hlow.1 hlow.2.2⟩
    (min_le_right _ _) hcPos_top hcNeg_top hcBig_top hcLarge_top hineq

/-- **Small-ball-induced Foster–Lyapunov ergodicity ($\tilde{C}^{\mathrm{drift}}_- = \infty$,
sharp $p/2$ Taylor factor)**:
When $\tilde{C}^{\mathrm{drift}}_- = \infty$, $C^{\mathrm{ball}}, C^{\mathrm{tail}} < \infty$,
$\phi^{\mathrm{ball}}_-(x) \ge K_{\mathrm{ball}} \|x\|^{\gamma_{\mathrm{ball}}}$ ($0 <
\gamma_{\mathrm{ball}} \le p$), and $\frac{p}{2}(C^{\mathrm{ball}} + p - 2) + 2 C^{\mathrm{tail}}
< 0$, $V(x) = 1 + \varphi(x)^p$ satisfies `IsGeneratorLyapunov` with rate
$f(u) = K u^{\gamma_{\mathrm{ball}} / p}$ for some $K > 0$. -/
theorem isGeneratorLyapunov_ball_case2a (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hγp : γ_ball ≤ p)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_inf : cTildeDriftNeg ℓ ν p lam = ⊤)
    (hineq : (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (γ_ball / p)) K_set C := by
  have hdrift_ratio : ∀ δ > (0 : ℝ), ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      -p * ζ * phiDrift ℓ ν p x ≤ (0 + δ) * phiBallNeg ν p lam x := by
    intro δ hδ
    set M : ℝ := max ((-p * ζ) / δ) 1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlt : ENNReal.ofReal M < cTildeDriftNeg ℓ ν p lam := by
      rw [hcDrift_inf]; exact ENNReal.ofReal_lt_top
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with x hx
    rw [zero_add]
    rcases eq_or_lt_of_le (phiDrift_nonneg ℓ ν p x) with hdr0 | hdr_pos
    · rw [← hdr0, mul_zero]; exact mul_nonneg hδ.le (phiBallNeg_nonneg ν p lam x)
    · have hmul_enn :
          ENNReal.ofReal (M * phiDrift ℓ ν p x) ≤ ENNReal.ofReal (phiBallNeg ν p lam x) := by
        rw [ENNReal.ofReal_mul hM0.le]
        exact (ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hdr_pos).ne') (Or.inr ENNReal.ofReal_ne_top)).mp hx.le
      have hmul : M * phiDrift ℓ ν p x ≤ phiBallNeg ν p lam x :=
        (ENNReal.ofReal_le_ofReal_iff (phiBallNeg_nonneg ν p lam x)).mp hmul_enn
      have hpζ : -p * ζ ≤ δ * M := (div_le_iff₀' hδ).mp (le_max_left _ _)
      calc
        -p * ζ * phiDrift ℓ ν p x ≤ (δ * M) * phiDrift ℓ ν p x :=
            mul_le_mul_of_nonneg_right hpζ hdr_pos.le
        _ = δ * (M * phiDrift ℓ ν p x) := by ring
        _ ≤ δ * phiBallNeg ν p lam x := mul_le_mul_of_nonneg_left hmul hδ.le
  obtain ⟨η, hη, hle_ball⟩ := eventually_levyTypeOp_le_neg_mul_phiBallNeg ℓ ν hp0 hp1
    hlam1 hφ hν hV hdrift (eventually_phiBallNeg_pos_of_lowerBound hlow) hcBall_top hcTail_top
    hdrift_ratio (by simpa only [zero_add] using hineq)
  have hle_rpow : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤ -(η * K_ball) * ‖x‖ ^ γ_ball := by
    filter_upwards [hle_ball, hlow.2.2] with x hx1 hx2
    linarith [mul_le_mul_of_nonpos_left hx2 (neg_nonpos.mpr hη.le)]
  obtain ⟨K_set, C, hgen⟩ := exists_isGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hd
    (levyTypeOp ℓ ν) hp0 hφ hloc (mul_pos hη hlow.1) hlow.2.1 hγp hle_rpow
  exact ⟨(η * K_ball) / 2, K_set, C, half_pos (mul_pos hη hlow.1), hgen⟩

/-- **Small-ball-induced Foster–Lyapunov ergodicity ($p/4$ inequality variant)**:
The stronger condition $\frac{p}{4}(C^{\mathrm{ball}} + p - 2) + 2 C^{\mathrm{tail}} < 0$
implies $C^{\mathrm{ball}} + p - 2 < 0$ and hence the sharp $p/2$ inequality, yielding
`IsGeneratorLyapunov`. -/
theorem isGeneratorLyapunov_ball_case2a_paper (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hγp : γ_ball ≤ p)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_inf : cTildeDriftNeg ℓ ν p lam = ⊤)
    (hineq : (p / 4) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (γ_ball / p)) K_set C := by
  have hT_nn : 0 ≤ (cTail ν p lam).toReal := ENNReal.toReal_nonneg
  have hneg_factor : (cBall ν p lam).toReal + p - 2 < 0 := by nlinarith
  have hineq_sharp : (p / 2) * ((cBall ν p lam).toReal + p - 2) +
      2 * (cTail ν p lam).toReal < 0 := by nlinarith
  exact isGeneratorLyapunov_ball_case2a hd ℓ ν hp0 hp1 hlam1 hφ hν hV hloc hdrift hlow
    hγp hcBall_top hcTail_top hcDrift_inf hineq_sharp

/-- **Small-ball-induced Foster–Lyapunov ergodicity (`min(γ_ball, p)` exponent variant)**:
When `HasBallNegLowerBound ν p lam K_ball γ_ball` holds with any $\gamma_{\mathrm{ball}} > 0$,
`IsGeneratorLyapunov` holds with concave rate exponent $\min(\gamma_{\mathrm{ball}}, p) / p$. -/
theorem isGeneratorLyapunov_ball_case2a_min (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_inf : cTildeDriftNeg ℓ ν p lam = ⊤)
    (hineq : (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (min γ_ball p / p)) K_set C :=
  isGeneratorLyapunov_ball_case2a hd ℓ ν hp0 hp1 hlam1 hφ hν hV hloc hdrift
    ⟨hlow.1, lt_min hlow.2.1 hp0, eventually_const_mul_rpow_min_le hlow.1 hlow.2.2⟩
    (min_le_right _ _) hcBall_top hcTail_top hcDrift_inf hineq

/-- **Small-ball-induced Foster–Lyapunov ergodicity against opposing drift
($\tilde{C}^{\mathrm{drift}}_- \in (0, \infty)$, $\zeta \le 0$, sharp $p/2$ Taylor factor)**:
When $\tilde{C}^{\mathrm{drift}}_- \in (0, \infty)$, $\zeta \le 0$, $C^{\mathrm{ball}},
C^{\mathrm{tail}} < \infty$, $\phi^{\mathrm{ball}}_-(x) \ge K_{\mathrm{ball}}
\|x\|^{\gamma_{\mathrm{ball}}}$ ($0 < \gamma_{\mathrm{ball}} \le p$), and
$-\frac{p\zeta}{\tilde{C}^{\mathrm{drift}}_-} + \frac{p}{2}(C^{\mathrm{ball}} + p - 2) +
2 C^{\mathrm{tail}} < 0$, $V(x) = 1 + \varphi(x)^p$ satisfies `IsGeneratorLyapunov` with rate
$f(u) = K u^{\gamma_{\mathrm{ball}} / p}$ for some $K > 0$. -/
theorem isGeneratorLyapunov_ball_case2b (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hζ : ζ ≤ 0)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hγp : γ_ball ≤ p)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_pos : 0 < cTildeDriftNeg ℓ ν p lam)
    (hcDrift_top : cTildeDriftNeg ℓ ν p lam ≠ ⊤)
    (hineq : -p * ζ / (cTildeDriftNeg ℓ ν p lam).toReal +
        (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (γ_ball / p)) K_set C := by
  set c_neg : ℝ := (cTildeDriftNeg ℓ ν p lam).toReal
  have hc_pos : 0 < c_neg := ENNReal.toReal_pos hcDrift_pos.ne' hcDrift_top
  have hpζ_nn : 0 ≤ -p * ζ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp0.le) hζ
  have hdrift_ratio : ∀ δ > (0 : ℝ), ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      -p * ζ * phiDrift ℓ ν p x ≤ (-p * ζ / c_neg + δ) * phiBallNeg ν p lam x := by
    intro δ hδ
    have hcont : ContinuousAt (fun t : ℝ ↦ (-p * ζ) / (c_neg - t)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using hc_pos.ne')
    obtain ⟨r, hr0, hr⟩ :=
      Metric.nhds_basis_ball.eventually_iff.mp (Metric.tendsto_nhds.mp hcont.tendsto δ hδ)
    set δ₁ : ℝ := min (r / 2) (c_neg / 2)
    have hδ₁0 : 0 < δ₁ := lt_min (half_pos hr0) (half_pos hc_pos)
    have hδ₁_lt : δ₁ < c_neg := (min_le_right _ _).trans_lt (half_lt_self hc_pos)
    have hsub_pos : 0 < c_neg - δ₁ := sub_pos.mpr hδ₁_lt
    have hdiv_le : (-p * ζ) / (c_neg - δ₁) ≤ -p * ζ / c_neg + δ := by
      have hdist := hr (show δ₁ ∈ Metric.ball 0 r by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₁0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr0))
      rw [Real.dist_eq, sub_zero] at hdist
      linarith [(abs_lt.mp hdist).2]
    have hlt : ENNReal.ofReal (c_neg - δ₁) < cTildeDriftNeg ℓ ν p lam := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hcDrift_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (sub_lt_self c_neg hδ₁0)
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with x hx
    rcases eq_or_lt_of_le (phiDrift_nonneg ℓ ν p x) with hdr0 | hdr_pos
    · rw [← hdr0, mul_zero]
      exact mul_nonneg (add_nonneg (div_nonneg hpζ_nn hc_pos.le) hδ.le)
        (phiBallNeg_nonneg ν p lam x)
    · have hmul_enn : ENNReal.ofReal ((c_neg - δ₁) * phiDrift ℓ ν p x) ≤
          ENNReal.ofReal (phiBallNeg ν p lam x) := by
        rw [ENNReal.ofReal_mul hsub_pos.le]
        exact (ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hdr_pos).ne') (Or.inr ENNReal.ofReal_ne_top)).mp hx.le
      have hmul : (c_neg - δ₁) * phiDrift ℓ ν p x ≤ phiBallNeg ν p lam x :=
        (ENNReal.ofReal_le_ofReal_iff (phiBallNeg_nonneg ν p lam x)).mp hmul_enn
      have hdr_le : phiDrift ℓ ν p x ≤ phiBallNeg ν p lam x / (c_neg - δ₁) :=
        (le_div_iff₀' hsub_pos).mpr hmul
      calc
        -p * ζ * phiDrift ℓ ν p x
            ≤ (-p * ζ) * (phiBallNeg ν p lam x / (c_neg - δ₁)) :=
              mul_le_mul_of_nonneg_left hdr_le hpζ_nn
        _ = ((-p * ζ) / (c_neg - δ₁)) * phiBallNeg ν p lam x := by ring
        _ ≤ (-p * ζ / c_neg + δ) * phiBallNeg ν p lam x :=
              mul_le_mul_of_nonneg_right hdiv_le (phiBallNeg_nonneg ν p lam x)
  obtain ⟨η, hη, hle_ball⟩ := eventually_levyTypeOp_le_neg_mul_phiBallNeg ℓ ν hp0 hp1
    hlam1 hφ hν hV hdrift (eventually_phiBallNeg_pos_of_lowerBound hlow) hcBall_top hcTail_top
    hdrift_ratio hineq
  have hle_rpow : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν (radialPowerLyapunov p φ) x ≤ -(η * K_ball) * ‖x‖ ^ γ_ball := by
    filter_upwards [hle_ball, hlow.2.2] with x hx1 hx2
    linarith [mul_le_mul_of_nonpos_left hx2 (neg_nonpos.mpr hη.le)]
  obtain ⟨K_set, C, hgen⟩ := exists_isGeneratorLyapunov_of_eventually_le_neg_mul_norm_rpow hd
    (levyTypeOp ℓ ν) hp0 hφ hloc (mul_pos hη hlow.1) hlow.2.1 hγp hle_rpow
  exact ⟨(η * K_ball) / 2, K_set, C, half_pos (mul_pos hη hlow.1), hgen⟩

/-- **Small-ball-induced Foster–Lyapunov ergodicity against opposing drift
($p/4$ inequality variant)**:
The stronger condition $-\frac{p\zeta}{\tilde{C}^{\mathrm{drift}}_-} +
\frac{p}{4}(C^{\mathrm{ball}} + p - 2) + 2 C^{\mathrm{tail}} < 0$ implies
$C^{\mathrm{ball}} + p - 2 < 0$ and hence the sharp $p/2$ inequality, yielding
`IsGeneratorLyapunov`. -/
theorem isGeneratorLyapunov_ball_case2b_paper (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hζ : ζ ≤ 0)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hγp : γ_ball ≤ p)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_pos : 0 < cTildeDriftNeg ℓ ν p lam)
    (hcDrift_top : cTildeDriftNeg ℓ ν p lam ≠ ⊤)
    (hineq : -p * ζ / (cTildeDriftNeg ℓ ν p lam).toReal +
        (p / 4) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (γ_ball / p)) K_set C := by
  have hc_nn : 0 ≤ (cTildeDriftNeg ℓ ν p lam).toReal := ENNReal.toReal_nonneg
  have hT_nn : 0 ≤ (cTail ν p lam).toReal := ENNReal.toReal_nonneg
  have h1_nn : 0 ≤ -p * ζ / (cTildeDriftNeg ℓ ν p lam).toReal :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp0.le) hζ) hc_nn
  have hneg_factor : (cBall ν p lam).toReal + p - 2 < 0 := by nlinarith
  have hineq_sharp : -p * ζ / (cTildeDriftNeg ℓ ν p lam).toReal +
      (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0 := by
    nlinarith
  exact isGeneratorLyapunov_ball_case2b hd ℓ ν hp0 hp1 hlam1 hφ hν hV hloc hζ hdrift hlow
    hγp hcBall_top hcTail_top hcDrift_pos hcDrift_top hineq_sharp

/-- **Small-ball-induced Foster–Lyapunov ergodicity against opposing drift
(`min(γ_ball, p)` exponent variant)**:
When `HasBallNegLowerBound ν p lam K_ball γ_ball` holds with any $\gamma_{\mathrm{ball}} > 0$,
`IsGeneratorLyapunov` holds with concave rate exponent $\min(\gamma_{\mathrm{ball}}, p) / p$. -/
theorem isGeneratorLyapunov_ball_case2b_min (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam ζ K_ball γ_ball : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hV : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    (hloc : ∀ R : ℝ,
      BddAbove ((levyTypeOp ℓ ν (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    (hζ : ζ ≤ 0)
    (hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x)
    (hlow : HasBallNegLowerBound ν p lam K_ball γ_ball)
    (hcBall_top : cBall ν p lam ≠ ⊤)
    (hcTail_top : cTail ν p lam ≠ ⊤)
    (hcDrift_pos : 0 < cTildeDriftNeg ℓ ν p lam)
    (hcDrift_top : cTildeDriftNeg ℓ ν p lam ≠ ⊤)
    (hineq : -p * ζ / (cTildeDriftNeg ℓ ν p lam).toReal +
        (p / 2) * ((cBall ν p lam).toReal + p - 2) + 2 * (cTail ν p lam).toReal < 0) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp ℓ ν) (radialPowerLyapunov p φ)
        (fun u : ℝ ↦ K * u ^ (min γ_ball p / p)) K_set C :=
  isGeneratorLyapunov_ball_case2b hd ℓ ν hp0 hp1 hlam1 hφ hν hV hloc hζ hdrift
    ⟨hlow.1, lt_min hlow.2.1 hp0, eventually_const_mul_rpow_min_le hlow.1 hlow.2.2⟩
    (min_le_right _ _) hcBall_top hcTail_top hcDrift_pos hcDrift_top hineq

end FosterLyapunovDrift

end Papers.arxiv_2509_19177
