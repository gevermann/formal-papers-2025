module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HessianScalarCurvature
public import Papers.arxiv_2511_02546.ThermodynamicMomentIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thermodynamic Geometry of $\alpha$-Statistics

Formalizes the Fisher–Rao thermodynamic potential, metric tensor components, third-order
derivatives, Janyszek–Mrugała scalar curvature formula, $\beta$- and $\gamma$-differentiation
identities, and integration-by-parts derivations in Section 6 of M. H. Naghizadeh Ardabili, Omid
Yahyayi Monem, M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics*
(`arXiv:2511.02546v1`, `BPT.tex:270-448`).

## Main declarations

* `logPartitionW`, `logPartitionW_eq_wIntegral`: grand canonical log-partition function
  $\ln \mathcal{Z}(\beta, \gamma)$ in $(\beta, \gamma)$-coordinates ($\beta = 1 / (k_B T)$,
  $\gamma = -\mu / (k_B T)$, $z = e^{-\gamma}$).
* `metricBB`, `metricBG`, `metricGG`, `metricBBB`, `metricBBG`, `metricBGG`, `metricGGG`:
  Fisher–Rao thermodynamic metric components and third partial derivatives (`BPT.tex:342-383`).
* `alphaThermodynamicCurvature`, `alphaThermodynamicCurvature_eq_det3`,
  `alphaThermodynamicCurvature_beta_scaling`: Janyszek–Mrugała scalar curvature
  $R(\alpha, \beta, z)$ via `RiemannianGeometry.janyszekMrugalaFormula`, its $3 \times 3$
  determinant form, and isothermal $\beta^{D/\sigma}$ scaling.
* `hasDerivAt_logPartitionW_beta`, `hasDerivAt_logPartitionW_gamma`,
  `hasDerivAt_internalEnergyW_beta`, `hasDerivAt_internalEnergyW_gamma`,
  `hasDerivAt_particleNumberW_beta`, `hasDerivAt_particleNumberW_gamma`,
  `hasDerivAt_metricBB_beta`, `hasDerivAt_metricBB_gamma`, `hasDerivAt_metricBG_beta`,
  `hasDerivAt_metricBG_gamma`, `hasDerivAt_metricGG_beta`, `hasDerivAt_metricGG_gamma`:
  all twelve first-order $(\beta, \gamma)$-partial derivative identities (`BPT.tex:342-383`).
* `ibp_particleNumber_gamma`, `ibp_metricGG_gamma`, `hasDerivAt_logBracket_rpow`,
  `hasDerivAt_eq45_rational`, `paperEq45Integrand`, `paperEq45Integrand_eq`:
  unconditional $w$-space integration-by-parts identities and `BPT.tex:378-383` rational
  factorization.

## Source notes

* In Eq. (36) (`BPT.tex:314`), the 2D Ricci scalar is printed $R = R_{1212} / (2 \det g)$ instead
  of $R = 2 R_{1212} / \det g$; Eq. (37) (`BPT.tex:323-334`) uses the exact prefactor
  $-1 / (2 (\det g)^2)$ matching `RiemannianGeometry.janyszekMrugalaFormula`.
* In Section 6 (`BPT.tex:276`), $\gamma = -\mu / (k_B T)$ gives $z = e^{-\gamma}$, so
  $\partial_\beta \ln \mathcal{Z} = -U$, $\partial_\gamma \ln \mathcal{Z} = -N$,
  $\partial_\gamma N = -g_{\gamma\gamma}$, and $\partial_\gamma g_{\gamma\gamma} =
  g_{\gamma\gamma,\gamma}$
  match Eqs. (38)–(45) including the negative sign in Eq. (45) (`BPT.tex:378-383`).
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology

/-! ### Log-partition function, metric components, and third derivatives -/

/-- Grand canonical log-partition function
$\ln \mathcal{Z}(\beta, \gamma) = \frac{A^D}{\Gamma(D/\sigma + 1)} \beta^{-D/\sigma}
M_{D/\sigma}(\alpha, \gamma)$ in $(\beta, \gamma)$ coordinates (`BPT.tex:276-282`). -/
@[expose] noncomputable def logPartitionW (D sigma A alpha beta gamma : ℝ) : ℝ :=
  A ^ D / Real.Gamma (D / sigma + 1) * beta ^ (-(D / sigma)) *
    momentIntegral alpha (D / sigma) gamma

theorem logPartitionW_def (D sigma A alpha beta gamma : ℝ) :
    logPartitionW D sigma A alpha beta gamma =
      A ^ D / Real.Gamma (D / sigma + 1) * beta ^ (-(D / sigma)) *
        momentIntegral alpha (D / sigma) gamma :=
  rfl

/-- $w$-space integral representation of `logPartitionW` on `(wOfPhi alpha gamma, ∞)`
(`BPT.tex:251-282`). -/
theorem logPartitionW_eq_wIntegral {D sigma A alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    logPartitionW D sigma A alpha beta gamma =
      A ^ D / Real.Gamma (D / sigma + 1) * beta ^ (-(D / sigma)) *
        ∫ w in Ioi (wOfPhi alpha gamma),
          w⁻¹ *
            (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-gamma))) ^
              (D / sigma) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) := by
  rw [logPartitionW_def, momentIntegral_eq_wIntegral hgamma]

/-- Thermodynamic metric component $g_{\beta\beta} = -(\partial U / \partial \beta)_\gamma$
(`BPT.tex:342-346`). -/
@[expose] noncomputable def metricBB (D sigma alpha beta z w0 : ℝ) : ℝ :=
  (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem metricBB_def (D sigma alpha beta z w0 : ℝ) :
    metricBB D sigma alpha beta z w0 =
      (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Off-diagonal thermodynamic metric component $g_{\beta\gamma} = g_{\gamma\beta} =
-(\partial N / \partial \beta)_\gamma$ (`BPT.tex:347-351`). -/
@[expose] noncomputable def metricBG (D sigma alpha beta z w0 : ℝ) : ℝ :=
  (D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem metricBG_def (D sigma alpha beta z w0 : ℝ) :
    metricBG D sigma alpha beta z w0 =
      (D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Thermodynamic metric component $g_{\gamma\gamma} = -(\partial N / \partial \gamma)_\beta$
(`BPT.tex:352-356`). -/
@[expose] noncomputable def metricGG (D sigma alpha beta z w0 : ℝ) : ℝ :=
  1 / (Real.Gamma (D / sigma) * beta ^ (D / sigma)) *
    ∫ w in Ioi w0,
      (1 / w ^ 2) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1)

theorem metricGG_def (D sigma alpha beta z w0 : ℝ) :
    metricGG D sigma alpha beta z w0 =
      1 / (Real.Gamma (D / sigma) * beta ^ (D / sigma)) *
        ∫ w in Ioi w0,
          (1 / w ^ 2) *
            (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) :=
  rfl

/-- Third derivative $g_{\beta\beta,\beta} = \partial_\beta g_{\beta\beta}$ (`BPT.tex:367-370`). -/
@[expose] noncomputable def metricBBB (D sigma alpha beta z w0 : ℝ) : ℝ :=
  -(D / sigma + 1) * (D / sigma + 2) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 3)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem metricBBB_def (D sigma alpha beta z w0 : ℝ) :
    metricBBB D sigma alpha beta z w0 =
      -(D / sigma + 1) * (D / sigma + 2) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 3)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Mixed third derivative $g_{\beta\beta,\gamma} = g_{\beta\gamma,\beta}$ (`BPT.tex:371-374`). -/
@[expose] noncomputable def metricBBG (D sigma alpha beta z w0 : ℝ) : ℝ :=
  -(D / sigma) * (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem metricBBG_def (D sigma alpha beta z w0 : ℝ) :
    metricBBG D sigma alpha beta z w0 =
      -(D / sigma) * (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Mixed third derivative $g_{\beta\gamma,\gamma} = g_{\gamma\gamma,\beta}$ (`BPT.tex:375-377`). -/
@[expose] noncomputable def metricBGG (D sigma alpha beta z w0 : ℝ) : ℝ :=
  -(D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
    ∫ w in Ioi w0,
      (1 / w ^ 2) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1)

theorem metricBGG_def (D sigma alpha beta z w0 : ℝ) :
    metricBGG D sigma alpha beta z w0 =
      -(D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
        ∫ w in Ioi w0,
          (1 / w ^ 2) *
            (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) :=
  rfl

/-- Third derivative $g_{\gamma\gamma,\gamma} = \partial_\gamma g_{\gamma\gamma}$
(`BPT.tex:378-383`). -/
@[expose] noncomputable def metricGGG (D sigma alpha beta z w0 : ℝ) : ℝ :=
  -(1 : ℝ) / (Real.Gamma (D / sigma) * beta ^ (D / sigma)) *
    ∫ w in Ioi w0,
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1)

theorem metricGGG_def (D sigma alpha beta z w0 : ℝ) :
    metricGGG D sigma alpha beta z w0 =
      -(1 : ℝ) / (Real.Gamma (D / sigma) * beta ^ (D / sigma)) *
        ∫ w in Ioi w0,
          ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
            (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) :=
  rfl

/-- Thermodynamic scalar curvature $R(\alpha, \beta, z)$ of an ideal gas obeying
$\alpha$-statistics (`BPT.tex:323-334,413`). -/
@[expose] noncomputable def alphaThermodynamicCurvature (D sigma alpha beta z w0 : ℝ) : ℝ :=
  RiemannianGeometry.janyszekMrugalaFormula
    (metricBB D sigma alpha beta z w0)
    (metricBG D sigma alpha beta z w0)
    (metricGG D sigma alpha beta z w0)
    (metricBBB D sigma alpha beta z w0)
    (metricBBG D sigma alpha beta z w0)
    (metricBGG D sigma alpha beta z w0)
    (metricBBG D sigma alpha beta z w0)
    (metricBGG D sigma alpha beta z w0)
    (metricGGG D sigma alpha beta z w0)

theorem alphaThermodynamicCurvature_def (D sigma alpha beta z w0 : ℝ) :
    alphaThermodynamicCurvature D sigma alpha beta z w0 =
      RiemannianGeometry.janyszekMrugalaFormula
        (metricBB D sigma alpha beta z w0)
        (metricBG D sigma alpha beta z w0)
        (metricGG D sigma alpha beta z w0)
        (metricBBB D sigma alpha beta z w0)
        (metricBBG D sigma alpha beta z w0)
        (metricBGG D sigma alpha beta z w0)
        (metricBBG D sigma alpha beta z w0)
        (metricBGG D sigma alpha beta z w0)
        (metricGGG D sigma alpha beta z w0) :=
  rfl

/-- $3 \times 3$ determinant representation of `alphaThermodynamicCurvature`
(`BPT.tex:323-334`). -/
theorem alphaThermodynamicCurvature_eq_det3 (D sigma alpha beta z w0 : ℝ) :
    alphaThermodynamicCurvature D sigma alpha beta z w0 =
      -(Matrix.of ![![metricBB D sigma alpha beta z w0, metricBG D sigma alpha beta z w0,
            metricGG D sigma alpha beta z w0],
          ![metricBBB D sigma alpha beta z w0, metricBBG D sigma alpha beta z w0,
            metricBGG D sigma alpha beta z w0],
          ![metricBBG D sigma alpha beta z w0, metricBGG D sigma alpha beta z w0,
            metricGGG D sigma alpha beta z w0]]).det /
        (2 * (Matrix.of ![![metricBB D sigma alpha beta z w0, metricBG D sigma alpha beta z w0],
            ![metricBG D sigma alpha beta z w0, metricGG D sigma alpha beta z w0]]).det ^ 2) :=
  RiemannianGeometry.janyszekMrugalaFormula_eq_det3 _ _ _ _ _ _ _ _ _

/-- Isothermal $\beta$-scaling of thermodynamic scalar curvature:
$R(\alpha, \beta, z) = \beta^{D/\sigma} R(\alpha, 1, z)$ for $\beta > 0$ (`BPT.tex:342-383,413`). -/
theorem alphaThermodynamicCurvature_beta_scaling {D sigma alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) :
    alphaThermodynamicCurvature D sigma alpha beta z w0 =
      beta ^ (D / sigma) * alphaThermodynamicCurvature D sigma alpha 1 z w0 := by
  set s : ℝ := D / sigma
  rw [alphaThermodynamicCurvature_def, alphaThermodynamicCurvature_def,
    RiemannianGeometry.janyszekMrugalaFormula_def,
    RiemannianGeometry.janyszekMrugalaFormula_def]
  have hpow_mul (a b : ℝ) : beta ^ a * beta ^ b = beta ^ (a + b) := (Real.rpow_add hbeta a b).symm
  have hpow_sq (a : ℝ) : (beta ^ a) ^ 2 = beta ^ (2 * a) := by
    rw [← Real.rpow_natCast (beta ^ a) 2, ← Real.rpow_mul hbeta.le]; ring_nf
  have hbb : metricBB D sigma alpha beta z w0 =
      beta ^ (-(s + 2)) * metricBB D sigma alpha 1 z w0 := by
    simp only [metricBB_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hbg : metricBG D sigma alpha beta z w0 =
      beta ^ (-(s + 1)) * metricBG D sigma alpha 1 z w0 := by
    simp only [metricBG_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hgg : metricGG D sigma alpha beta z w0 =
      beta ^ (-s) * metricGG D sigma alpha 1 z w0 := by
    simp only [metricGG_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hbbb : metricBBB D sigma alpha beta z w0 =
      beta ^ (-(s + 3)) * metricBBB D sigma alpha 1 z w0 := by
    simp only [metricBBB_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hbbg : metricBBG D sigma alpha beta z w0 =
      beta ^ (-(s + 2)) * metricBBG D sigma alpha 1 z w0 := by
    simp only [metricBBG_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hbgg : metricBGG D sigma alpha beta z w0 =
      beta ^ (-(s + 1)) * metricBGG D sigma alpha 1 z w0 := by
    simp only [metricBGG_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  have hggg : metricGGG D sigma alpha beta z w0 =
      beta ^ (-s) * metricGGG D sigma alpha 1 z w0 := by
    simp only [metricGGG_def, Real.one_rpow, mul_one, Real.rpow_neg hbeta.le]; ring
  rw [hbb, hbg, hgg, hbbb, hbbg, hbgg, hggg]
  set bb := metricBB D sigma alpha 1 z w0
  set bg := metricBG D sigma alpha 1 z w0
  set gg := metricGG D sigma alpha 1 z w0
  set bbb := metricBBB D sigma alpha 1 z w0
  set bbg := metricBBG D sigma alpha 1 z w0
  set bgg := metricBGG D sigma alpha 1 z w0
  set ggg := metricGGG D sigma alpha 1 z w0
  have hnum :
      -(beta ^ (-(s + 2)) * bb *
            (beta ^ (-(s + 2)) * bbg * (beta ^ (-s) * ggg) -
              beta ^ (-(s + 1)) * bgg * (beta ^ (-(s + 1)) * bgg)) -
          beta ^ (-(s + 1)) * bg *
            (beta ^ (-(s + 3)) * bbb * (beta ^ (-s) * ggg) -
              beta ^ (-(s + 1)) * bgg * (beta ^ (-(s + 2)) * bbg)) +
          beta ^ (-s) * gg *
            (beta ^ (-(s + 3)) * bbb * (beta ^ (-(s + 1)) * bgg) -
              beta ^ (-(s + 2)) * bbg * (beta ^ (-(s + 2)) * bbg))) =
        beta ^ (-(3 * s + 4)) *
          -(bb * (bbg * ggg - bgg * bgg) - bg * (bbb * ggg - bgg * bbg) +
            gg * (bbb * bgg - bbg * bbg)) := by
    calc
      _ = -(beta ^ (-(s + 2)) * beta ^ (-(s + 2)) * beta ^ (-s) * (bb * bbg * ggg) -
            beta ^ (-(s + 2)) * beta ^ (-(s + 1)) * beta ^ (-(s + 1)) * (bb * bgg * bgg) -
            (beta ^ (-(s + 1)) * beta ^ (-(s + 3)) * beta ^ (-s) * (bg * bbb * ggg) -
              beta ^ (-(s + 1)) * beta ^ (-(s + 1)) * beta ^ (-(s + 2)) * (bg * bgg * bbg)) +
            (beta ^ (-s) * beta ^ (-(s + 3)) * beta ^ (-(s + 1)) * (gg * bbb * bgg) -
              beta ^ (-s) * beta ^ (-(s + 2)) * beta ^ (-(s + 2)) * (gg * bbg * bbg))) := by ring
      _ = _ := by
        simp only [hpow_mul, show -(s + 2) + -(s + 2) + -s = -(3 * s + 4) by ring,
          show -(s + 2) + -(s + 1) + -(s + 1) = -(3 * s + 4) by ring,
          show -(s + 1) + -(s + 3) + -s = -(3 * s + 4) by ring,
          show -(s + 1) + -(s + 1) + -(s + 2) = -(3 * s + 4) by ring,
          show -s + -(s + 3) + -(s + 1) = -(3 * s + 4) by ring,
          show -s + -(s + 2) + -(s + 2) = -(3 * s + 4) by ring]
        ring
  have hden :
      2 * (beta ^ (-(s + 2)) * bb * (beta ^ (-s) * gg) - (beta ^ (-(s + 1)) * bg) ^ 2) ^ 2 =
        beta ^ (-(4 * s + 4)) * (2 * (bb * gg - bg ^ 2) ^ 2) := by
    calc
      _ = 2 * (beta ^ (-(s + 2)) * beta ^ (-s) * (bb * gg) -
            (beta ^ (-(s + 1))) ^ 2 * bg ^ 2) ^ 2 := by ring
      _ = 2 * (beta ^ (-(2 * s + 2)) * (bb * gg - bg ^ 2)) ^ 2 := by
          rw [hpow_mul, hpow_sq]; ring_nf
      _ = (beta ^ (-(2 * s + 2))) ^ 2 * (2 * (bb * gg - bg ^ 2) ^ 2) := by ring
      _ = beta ^ (-(4 * s + 4)) * (2 * (bb * gg - bg ^ 2) ^ 2) := by rw [hpow_sq]; ring_nf
  rw [hnum, hden, ← div_mul_div_comm, ← Real.rpow_sub hbeta]
  congr 2; ring

/-! ### Exact connections with energy-space moment integrals -/

/-- Exact connection between `internalEnergyW` (at $A = 1$, $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem internalEnergyW_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    internalEnergyW D sigma 1 alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (Real.Gamma (D / sigma))⁻¹ * beta ^ (-(D / sigma + 1)) *
        momentIntegral alpha (D / sigma) gamma := by
  rw [internalEnergyW_def, ← momentIntegral_eq_wIntegral hgamma, Real.one_rpow, one_div]

/-- Exact connection between `particleNumberW` (at $A = 1$, $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem particleNumberW_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    particleNumberW D sigma 1 alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (Real.Gamma (D / sigma))⁻¹ * beta ^ (-(D / sigma)) *
        momentIntegral alpha (D / sigma - 1) gamma := by
  rw [particleNumberW_def, ← momentIntegral_eq_wIntegral hgamma, Real.one_rpow, one_div]

/-- Exact connection between `metricBB` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem metricBB_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricBB D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
        momentIntegral alpha (D / sigma) gamma := by
  rw [metricBB_def, ← momentIntegral_eq_wIntegral hgamma]

/-- Exact connection between `metricBG` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem metricBG_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricBG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
        momentIntegral alpha (D / sigma - 1) gamma := by
  rw [metricBG_def, ← momentIntegral_eq_wIntegral hgamma]

/-- Exact connection between `metricGG` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `negDerivMomentIntegral`. -/
theorem metricGG_eq_negDerivMomentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (Real.Gamma (D / sigma) * beta ^ (D / sigma))⁻¹ *
        negDerivMomentIntegral alpha (D / sigma - 1) gamma := by
  rw [metricGG_def, ← negDerivMomentIntegral_eq_wIntegral hgamma, one_div]

/-- Exact connection between `metricBBB` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem metricBBB_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricBBB D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      -(D / sigma + 1) * (D / sigma + 2) /
          (Real.Gamma (D / sigma) * beta ^ (D / sigma + 3)) *
        momentIntegral alpha (D / sigma) gamma := by
  rw [metricBBB_def, ← momentIntegral_eq_wIntegral hgamma]

/-- Exact connection between `metricBBG` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `momentIntegral`. -/
theorem metricBBG_eq_momentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricBBG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      -(D / sigma) * (D / sigma + 1) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 2)) *
        momentIntegral alpha (D / sigma - 1) gamma := by
  rw [metricBBG_def, ← momentIntegral_eq_wIntegral hgamma]

/-- Exact connection between `metricBGG` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `negDerivMomentIntegral`. -/
theorem metricBGG_eq_negDerivMomentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricBGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      -(D / sigma) / (Real.Gamma (D / sigma) * beta ^ (D / sigma + 1)) *
        negDerivMomentIntegral alpha (D / sigma - 1) gamma := by
  rw [metricBGG_def, ← negDerivMomentIntegral_eq_wIntegral hgamma]

/-- Exact connection between `metricGGG` (at $z = e^{-\gamma}$,
$w_0 = \mathrm{wOfPhi}\ \alpha\ \gamma$) and `secondDerivMomentIntegral`
(`BPT.tex:378-383`). -/
theorem metricGGG_eq_secondDerivMomentIntegral {D sigma alpha beta gamma : ℝ}
    (hgamma : inPhiDomain alpha gamma) :
    metricGGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma) =
      (Real.Gamma (D / sigma) * beta ^ (D / sigma))⁻¹ *
        secondDerivMomentIntegral alpha (D / sigma - 1) gamma := by
  rw [metricGGG_def, secondDerivMomentIntegral_eq_wIntegral hgamma]
  ring

/-! ### Exact $\beta$- and $\gamma$-partial derivatives (Eqs. 38–44) -/

/-- Differentiation of $\ln \mathcal{Z}$ with respect to $\beta$ at fixed $\gamma$ (with $A = 1$)
yields $-U$ (`BPT.tex:276-282,342`). -/
theorem hasDerivAt_logPartitionW_beta {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun b ↦ logPartitionW D sigma 1 alpha b gamma)
      (-internalEnergyW D sigma 1 alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) beta := by
  set s : ℝ := D / sigma
  have hs_ne : s ≠ 0 := hDs.ne'
  have hfun : (fun b ↦ logPartitionW D sigma 1 alpha b gamma) =
      fun b ↦ (1 : ℝ) ^ D / Real.Gamma (s + 1) * b ^ (-s) * momentIntegral alpha s gamma :=
    funext fun b ↦ logPartitionW_def D sigma 1 alpha b gamma
  rw [hfun]
  have hd : HasDerivAt (fun b : ℝ ↦ b ^ (-s)) (-s * beta ^ (-s - 1)) beta :=
    ((hasDerivAt_id beta).rpow_const (Or.inl hbeta.ne')).congr_deriv (by dsimp; ring)
  refine ((hd.const_mul ((1 : ℝ) ^ D / Real.Gamma (s + 1))).mul_const
    (momentIntegral alpha s gamma)).congr_deriv ?_
  have ⟨hD, hsig⟩ := div_ne_zero_iff.mp hs_ne
  rw [internalEnergyW_eq_momentIntegral hgamma, Real.one_rpow, Real.Gamma_add_one hs_ne,
    show -s - 1 = -(s + 1) by ring]
  dsimp only [s]
  field_simp [hD, hsig]

/-- Differentiation of $\ln \mathcal{Z}$ with respect to $\gamma$ at fixed $\beta$ (with $A = 1$)
yields $-N$ (`BPT.tex:276-282,347,352`). -/
theorem hasDerivAt_logPartitionW_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ logPartitionW D sigma 1 alpha beta g)
      (-particleNumberW D sigma 1 alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hs_ne : s ≠ 0 := hDs.ne'
  have ⟨hD, hsig⟩ := div_ne_zero_iff.mp hs_ne
  have hfun : (fun g ↦ logPartitionW D sigma 1 alpha beta g) =
      fun g ↦ (1 : ℝ) ^ D / Real.Gamma (s + 1) * beta ^ (-s) * momentIntegral alpha s g :=
    funext fun g ↦ logPartitionW_def D sigma 1 alpha beta g
  rw [hfun]
  refine ((hasDerivAt_momentIntegral_of_pos hDs hgamma).const_mul
    ((1 : ℝ) ^ D / Real.Gamma (s + 1) * beta ^ (-s))).congr_deriv ?_
  rw [particleNumberW_eq_momentIntegral hgamma, Real.one_rpow, Real.Gamma_add_one hs_ne]
  dsimp only [s]
  field_simp [hD, hsig]

/-- Differentiation of internal energy $U$ with respect to $\beta$ at fixed $\gamma$ (with $A = 1$)
yields $-g_{\beta\beta}$ (`BPT.tex:342-346`). -/
theorem hasDerivAt_internalEnergyW_beta {D sigma alpha beta z w0 : ℝ} (hbeta : 0 < beta) :
    HasDerivAt (fun b ↦ internalEnergyW D sigma 1 alpha b z w0)
      (-metricBB D sigma alpha beta z w0) beta := by
  set s : ℝ := D / sigma
  set I : ℝ := ∫ w in Ioi w0,
    w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ s *
      ((w + 2 * alpha - 1) / (w ^ 2 - 1))
  have hfun : (fun b ↦ internalEnergyW D sigma 1 alpha b z w0) =
      fun b ↦ (1 : ℝ) ^ D / Real.Gamma s * b ^ (-(s + 1)) * I :=
    funext fun b ↦ internalEnergyW_def D sigma 1 alpha b z w0
  rw [hfun, metricBB_def]
  have hd : HasDerivAt (fun b : ℝ ↦ b ^ (-(s + 1))) (-(s + 1) * beta ^ (-(s + 1) - 1)) beta :=
    ((hasDerivAt_id beta).rpow_const (Or.inl hbeta.ne')).congr_deriv (by dsimp; ring)
  refine ((hd.const_mul ((1 : ℝ) ^ D / Real.Gamma s)).mul_const I).congr_deriv ?_
  have hpow : beta ^ (-(s + 1) - 1) = (beta ^ (s + 2))⁻¹ := by
    rw [← Real.rpow_neg hbeta.le]; congr 1; ring
  rw [Real.one_rpow, hpow]
  dsimp only [s, I]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Differentiation of internal energy $U$ with respect to $\gamma$ at fixed $\beta$ (with $A = 1$)
yields $-g_{\beta\gamma}$ (`BPT.tex:347-351`). -/
theorem hasDerivAt_internalEnergyW_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ internalEnergyW D sigma 1 alpha beta (Real.exp (-g)) (wOfPhi alpha g))
      (-metricBG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hev : (fun g ↦ internalEnergyW D sigma 1 alpha beta (Real.exp (-g)) (wOfPhi alpha g)) =ᶠ[
      𝓝 gamma] fun g ↦ (Real.Gamma s)⁻¹ * beta ^ (-(s + 1)) * momentIntegral alpha s g := by
    filter_upwards [(isOpen_inPhiDomain alpha).mem_nhds hgamma] with g hg
    exact internalEnergyW_eq_momentIntegral hg
  refine (((hasDerivAt_momentIntegral_of_pos hDs hgamma).const_mul
    ((Real.Gamma s)⁻¹ * beta ^ (-(s + 1)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [metricBG_eq_momentIntegral hgamma, Real.rpow_neg hbeta.le]
  dsimp only [s]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Differentiation of particle number $N$ with respect to $\beta$ at fixed $\gamma$ (with $A = 1$)
yields $-g_{\beta\gamma}$ (`BPT.tex:347-351`). -/
theorem hasDerivAt_particleNumberW_beta {D sigma alpha beta z w0 : ℝ} (hbeta : 0 < beta) :
    HasDerivAt (fun b ↦ particleNumberW D sigma 1 alpha b z w0)
      (-metricBG D sigma alpha beta z w0) beta := by
  set s : ℝ := D / sigma
  set I : ℝ := ∫ w in Ioi w0,
    w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1) *
      ((w + 2 * alpha - 1) / (w ^ 2 - 1))
  have hfun : (fun b ↦ particleNumberW D sigma 1 alpha b z w0) =
      fun b ↦ (1 : ℝ) ^ D / Real.Gamma s * b ^ (-s) * I :=
    funext fun b ↦ particleNumberW_def D sigma 1 alpha b z w0
  rw [hfun, metricBG_def]
  have hd : HasDerivAt (fun b : ℝ ↦ b ^ (-s)) (-s * beta ^ (-s - 1)) beta :=
    ((hasDerivAt_id beta).rpow_const (Or.inl hbeta.ne')).congr_deriv (by dsimp; ring)
  refine ((hd.const_mul ((1 : ℝ) ^ D / Real.Gamma s)).mul_const I).congr_deriv ?_
  have hpow : beta ^ (-s - 1) = (beta ^ (s + 1))⁻¹ := by
    rw [← Real.rpow_neg hbeta.le]; congr 1; ring
  rw [Real.one_rpow, hpow]
  dsimp only [s, I]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Differentiation of particle number $N$ with respect to $\gamma$ at fixed $\beta$ (with $A = 1$)
yields $-g_{\gamma\gamma}$ (`BPT.tex:352-356`). -/
theorem hasDerivAt_particleNumberW_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ particleNumberW D sigma 1 alpha beta (Real.exp (-g)) (wOfPhi alpha g))
      (-metricGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hev : (fun g ↦ particleNumberW D sigma 1 alpha beta (Real.exp (-g)) (wOfPhi alpha g)) =ᶠ[
      𝓝 gamma] fun g ↦ (Real.Gamma s)⁻¹ * beta ^ (-s) * momentIntegral alpha (s - 1) g := by
    filter_upwards [(isOpen_inPhiDomain alpha).mem_nhds hgamma] with g hg
    exact particleNumberW_eq_momentIntegral hg
  refine (((hasDerivAt_momentIntegral (by linarith : -1 < s - 1) hgamma).const_mul
    ((Real.Gamma s)⁻¹ * beta ^ (-s))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [metricGG_eq_negDerivMomentIntegral hgamma, Real.rpow_neg hbeta.le]
  simp only [mul_inv]
  ring

private theorem hasDerivAt_const_div_gamma_rpow {c g k beta I : ℝ}
    (hg : g ≠ 0) (hbeta : 0 < beta) :
    HasDerivAt (fun b : ℝ ↦ c / (g * b ^ k) * I)
      (-c * k / (g * beta ^ (k + 1)) * I) beta := by
  have hev : (fun b : ℝ ↦ c / (g * b ^ k) * I) =ᶠ[𝓝 beta]
      fun b ↦ (c / g * I) * b ^ (-k) := by
    filter_upwards [isOpen_Ioi.mem_nhds hbeta] with b hb
    rw [Real.rpow_neg (mem_Ioi.mp hb).le]; ring
  refine ((((hasDerivAt_id beta).rpow_const (Or.inl hbeta.ne')).const_mul
    (c / g * I)).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [id_eq]
  rw [show -k - 1 = -(k + 1) by ring, Real.rpow_neg hbeta.le]
  field_simp [hg, (Real.rpow_pos_of_pos hbeta (k + 1)).ne']

/-- Differentiation of $g_{\beta\beta}$ with respect to $\beta$ at fixed $\gamma$ yields
$g_{\beta\beta,\beta}$ (`BPT.tex:367-370`). -/
theorem hasDerivAt_metricBB_beta {D sigma alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hGamma : Real.Gamma (D / sigma) ≠ 0) :
    HasDerivAt (fun b ↦ metricBB D sigma alpha b z w0)
      (metricBBB D sigma alpha beta z w0) beta := by
  refine (hasDerivAt_const_div_gamma_rpow hGamma hbeta).congr_deriv ?_
  rw [metricBBB_def, show (D / sigma + 2) + 1 = D / sigma + 3 by ring]

/-- Differentiation of $g_{\beta\beta}$ with respect to $\gamma$ at fixed $\beta$ yields
$g_{\beta\beta,\gamma}$ (`BPT.tex:371-374`). -/
theorem hasDerivAt_metricBB_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ metricBB D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g))
      (metricBBG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hev : (fun g ↦ metricBB D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g)) =ᶠ[𝓝 gamma]
      fun g ↦ (s + 1) / (Real.Gamma s * beta ^ (s + 2)) * momentIntegral alpha s g := by
    filter_upwards [(isOpen_inPhiDomain alpha).mem_nhds hgamma] with g hg
    exact metricBB_eq_momentIntegral hg
  refine (((hasDerivAt_momentIntegral_of_pos hDs hgamma).const_mul
    ((s + 1) / (Real.Gamma s * beta ^ (s + 2)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [metricBBG_eq_momentIntegral hgamma]
  ring

/-- Differentiation of $g_{\beta\gamma}$ with respect to $\beta$ at fixed $\gamma$ yields
$g_{\beta\gamma,\beta} = g_{\beta\beta,\gamma}$ (`BPT.tex:371-374`). -/
theorem hasDerivAt_metricBG_beta {D sigma alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hGamma : Real.Gamma (D / sigma) ≠ 0) :
    HasDerivAt (fun b ↦ metricBG D sigma alpha b z w0)
      (metricBBG D sigma alpha beta z w0) beta := by
  refine (hasDerivAt_const_div_gamma_rpow hGamma hbeta).congr_deriv ?_
  rw [metricBBG_def, show (D / sigma + 1) + 1 = D / sigma + 2 by ring]

/-- Differentiation of $g_{\beta\gamma}$ with respect to $\gamma$ at fixed $\beta$ yields
$g_{\beta\gamma,\gamma}$ (`BPT.tex:375-377`). -/
theorem hasDerivAt_metricBG_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ metricBG D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g))
      (metricBGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hev : (fun g ↦ metricBG D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g)) =ᶠ[𝓝 gamma]
      fun g ↦ s / (Real.Gamma s * beta ^ (s + 1)) * momentIntegral alpha (s - 1) g := by
    filter_upwards [(isOpen_inPhiDomain alpha).mem_nhds hgamma] with g hg
    exact metricBG_eq_momentIntegral hg
  refine (((hasDerivAt_momentIntegral (by linarith : -1 < s - 1) hgamma).const_mul
    (s / (Real.Gamma s * beta ^ (s + 1)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [metricBGG_eq_negDerivMomentIntegral hgamma]
  ring

/-- Differentiation of $g_{\gamma\gamma}$ with respect to $\beta$ at fixed $\gamma$ yields
$g_{\gamma\gamma,\beta} = g_{\beta\gamma,\gamma}$ (`BPT.tex:375-377`). -/
theorem hasDerivAt_metricGG_beta {D sigma alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hGamma : Real.Gamma (D / sigma) ≠ 0) :
    HasDerivAt (fun b ↦ metricGG D sigma alpha b z w0)
      (metricBGG D sigma alpha beta z w0) beta := by
  refine (hasDerivAt_const_div_gamma_rpow hGamma hbeta).congr_deriv ?_
  rw [metricBGG_def]; ring

/-- Differentiation of $g_{\gamma\gamma}$ with respect to $\gamma$ at fixed $\beta$ yields
$g_{\gamma\gamma,\gamma}$ (`BPT.tex:378-383`). -/
theorem hasDerivAt_metricGG_gamma {D sigma alpha beta gamma : ℝ}
    (hDs : 0 < D / sigma) (hgamma : inPhiDomain alpha gamma) :
    HasDerivAt (fun g ↦ metricGG D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g))
      (metricGGG D sigma alpha beta (Real.exp (-gamma)) (wOfPhi alpha gamma)) gamma := by
  set s : ℝ := D / sigma
  have hev : (fun g ↦ metricGG D sigma alpha beta (Real.exp (-g)) (wOfPhi alpha g)) =ᶠ[𝓝 gamma]
      fun g ↦ (Real.Gamma s * beta ^ s)⁻¹ * negDerivMomentIntegral alpha (s - 1) g := by
    filter_upwards [(isOpen_inPhiDomain alpha).mem_nhds hgamma] with g hg
    exact metricGG_eq_negDerivMomentIntegral hg
  refine (((hasDerivAt_negDerivMomentIntegral (by linarith : -1 < s - 1) hgamma).const_mul
    (Real.Gamma s * beta ^ s)⁻¹).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [metricGGG_eq_secondDerivMomentIntegral hgamma]

/-! ### Integration-by-parts identities and `BPT.tex:378-383` rational factorization -/

/-- Exact $w$-derivative of the logarithmic bracket power
$L(w)^{s - 1} = \bigl[\ln\bigl((w + 1)^{1 - \alpha} (w - 1)^\alpha z\bigr)\bigr]^{s - 1}$
for $w > 1$ and $L(w) > 0$. -/
theorem hasDerivAt_logBracket_rpow {alpha z s w : ℝ}
    (hw : 1 < w) (hz : 0 < z)
    (hL : 0 < Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) :
    HasDerivAt
      (fun x ↦ (Real.log ((x + 1) ^ (1 - alpha) * (x - 1) ^ alpha * z)) ^ (s - 1))
      ((s - 1) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 2) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))) w := by
  have hd_eps : HasDerivAt (fun x ↦ Real.log ((x + 1) ^ (1 - alpha) * (x - 1) ^ alpha * z))
      ((w + 2 * alpha - 1) / (w ^ 2 - 1)) w := by
    have hfun : (fun x ↦ Real.log ((x + 1) ^ (1 - alpha) * (x - 1) ^ alpha * z)) =
        epsOfW alpha 1 z := funext fun x ↦ by rw [epsOfW_def, inv_one, one_mul]
    rw [hfun]
    simpa [dEpsDw_def] using hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := z) hw hz
  refine (hd_eps.rpow_const (p := s - 1) (Or.inl hL.ne')).congr_deriv ?_
  rw [show s - 1 - 1 = s - 2 by ring]
  ring

/-- Unconditional $w$-space integration-by-parts identity deriving the $g_{\gamma\gamma}$ and
$g_{\beta\gamma,\gamma}$ integrals from $\partial N / \partial \gamma$
(`BPT.tex:352-360,375-377`). -/
theorem ibp_particleNumber_gamma {alpha z s w0 : ℝ}
    (hs : 1 < s) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) :
    (∫ w in Ioi w0,
      w⁻¹ * ((s - 1) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 2) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)))) =
    ∫ w in Ioi w0,
      (1 / w ^ 2) * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1) :=
  ibp_particleNumber_gamma_uncond hs hz hw0 hpole heps0

/-- Exact rational derivative identity underlying `g_{\gamma\gamma,\gamma}` (`BPT.tex:378-383`):
$$\frac{d}{dw}\left(\frac{w^2 - 1}{w^2 (w + 2\alpha - 1)}\right) =
-\frac{w^3 - 3w - 4\alpha + 2}{w^3 (w + 2\alpha - 1)^2}.$$ -/
theorem hasDerivAt_eq45_rational {alpha w : ℝ} (hw : w ≠ 0) (hpole : w + 2 * alpha - 1 ≠ 0) :
    HasDerivAt (fun x ↦ (x ^ 2 - 1) / (x ^ 2 * (x + 2 * alpha - 1)))
      (-((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2))) w := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * w) w :=
    (((hasDerivAt_id w).pow 2).sub_const 1).congr_deriv (by dsimp; ring)
  have hden1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w :=
    ((hasDerivAt_id w).pow 2).congr_deriv (by dsimp; ring)
  have hden2 : HasDerivAt (fun x : ℝ ↦ x + 2 * alpha - 1) 1 w :=
    (((hasDerivAt_id w).add_const (2 * alpha)).sub_const 1).congr_deriv (by norm_num)
  have hden_ne : w ^ 2 * (w + 2 * alpha - 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hw) hpole
  refine (hnum.div (hden1.mul hden2) hden_ne).congr_deriv ?_
  simp only [Pi.mul_apply]
  have hpole' : -1 + alpha * 2 + w ≠ 0 := by intro h; exact hpole (by linear_combination h)
  field_simp [hw, hpole, hpole']
  ring

/-- Unconditional $w$-space integration-by-parts identity deriving the $g_{\gamma\gamma,\gamma}$
integral (`BPT.tex:378-383`). -/
theorem ibp_metricGG_gamma {alpha z s w0 : ℝ}
    (hs : 1 < s) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha < w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) :
    (∫ w in Ioi w0,
      (1 / w ^ 2) * ((s - 1) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 2))) =
    ∫ w in Ioi w0,
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (s - 1) :=
  ibp_metricGG_gamma_uncond hs hz hw0 hpole heps0

/-- The rational factor printed inside $g_{\gamma\gamma,\gamma}$ of `BPT.tex:380`. -/
@[expose] noncomputable def paperEq45Integrand (alpha w : ℝ) : ℝ :=
  (w ^ 5 - 4 * w ^ 3 + (-4 * alpha + 2) * w ^ 2 + 3 * w + 4 * alpha - 2) /
    ((2 * alpha + w - 1) ^ 2 * w ^ 3 * (w ^ 2 - 1))

theorem paperEq45Integrand_def (alpha w : ℝ) :
    paperEq45Integrand alpha w =
      (w ^ 5 - 4 * w ^ 3 + (-4 * alpha + 2) * w ^ 2 + 3 * w + 4 * alpha - 2) /
        ((2 * alpha + w - 1) ^ 2 * w ^ 3 * (w ^ 2 - 1)) :=
  rfl

/-- Algebraic polynomial factorization simplifying `paperEq45Integrand` to the rational factor
`(w^3 - 3w - 4α + 2) / (w^3 (w + 2α - 1)^2)` (`BPT.tex:378-383`). -/
theorem paperEq45Integrand_eq {alpha w : ℝ} (hw2 : w ^ 2 - 1 ≠ 0) :
    paperEq45Integrand alpha w =
      (w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2) := by
  rw [paperEq45Integrand_def]
  have hnum :
      w ^ 5 - 4 * w ^ 3 + (-4 * alpha + 2) * w ^ 2 + 3 * w + 4 * alpha - 2 =
        (w ^ 2 - 1) * (w ^ 3 - 3 * w - 4 * alpha + 2) := by ring
  have hden :
      (2 * alpha + w - 1) ^ 2 * w ^ 3 * (w ^ 2 - 1) =
        (w ^ 2 - 1) * (w ^ 3 * (w + 2 * alpha - 1) ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hw2]

end Papers.arxiv_2511_02546
