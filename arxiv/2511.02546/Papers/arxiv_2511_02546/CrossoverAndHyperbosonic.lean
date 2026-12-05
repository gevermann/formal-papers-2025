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

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import PaperLib.Geometry.Riemannian.HessianScalarCurvature
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2511_02546.ThermodynamicAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Crossover Temperatures, BEC Limit, and Hyperbosonic Regime ($\alpha < 0$)

Formalizes Sections 6–8 of M. H. Naghizadeh Ardabili, Omid Yahyayi Monem,
M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics*
(`arXiv:2511.02546v1`, `BPT.tex:335,450-551`).

## Main declarations

* `fAlpha`, `fAlpha_pos_of_inPhiDomain`, `fAlpha_zero_eq_boseEinsteinIntegral`,
  `fAlpha_zero_eq_zeta`, `fAlpha_zero_three_halves_one_eq_zeta`: integral $f_\alpha(z)$, positivity
  on `inPhiDomain`, $\alpha = 0$ bridge to `Real.boseEinsteinIntegral`, and
  $f_0(1) = \zeta(D/\sigma)$ ($\zeta(3/2)$ for $D = 3, \sigma = 2$) (`BPT.tex:459-470`).
* `particleNumberW_eq_thermal_fAlpha`, `crossoverTemp`, `becCriticalTemp`,
  `riemannZeta_three_halves_pos`, `crossoverTempRatio_eq`,
  `crossoverTempRatio_of_crossoverFugacity`: 3D particle number, $T^*$, $T_c$, positivity of
  $\zeta(3/2)$, and $T^* / T_c = [\zeta(3/2)/f_\alpha(z^*)]^{2/3}$ (including at crossover roots
  $z^*$) (`BPT.tex:452-471`).
* `condensate_oneDimRiemannianMetric_scalarCurvature_eq_zero`, `metricBB_bose_one_pos`,
  `becCondensate_oneDimRiemannianMetric_scalarCurvature_eq_zero`: 1D Riemannian flatness on the
  constant-fugacity manifold and at the literal BEC critical point $z = 1, w_0 = 0$
  (`BPT.tex:483,557`).
* `bose_curvature_tendsto_atTop_gamma`, `bose_curvature_tendsto_atTop_z`: ideal Bose gas
  ($\alpha = 0$, $1 < D/\sigma \le 3/2$, $\beta > 0$) curvature divergence $R \to +\infty$ as
  $\gamma \to 0^+$ ($z \to 1^-$) (`BPT.tex:335,547`).
* `hyperbosonicCriticalFugacity`, `hyperbosonicCriticalFugacity_pos`,
  `hyperbosonicCriticalFugacity_lt_one`, `hyperbosonic_pole_at_criticalFugacity`,
  `positive_alpha_no_interior_pole`, `crossoverAndHyperbosonic_nonvacuity_witness`: critical
  fugacity $z_c(\alpha) \in (0, 1)$ for $\alpha < 0$ vs. pole-free $\alpha > 0$ (`BPT.tex:537-551`).

## Source correspondence

* Section 7 (`BPT.tex:335,450-484`): `fAlpha`, `fAlpha_pos_of_inPhiDomain`,
  `fAlpha_zero_eq_boseEinsteinIntegral`, `fAlpha_zero_eq_zeta`,
  `fAlpha_zero_three_halves_one_eq_zeta`, `particleNumberW_eq_thermal_fAlpha`, `crossoverTemp`,
  `becCriticalTemp`, `riemannZeta_three_halves_pos`, `crossoverTempRatio_eq`,
  `crossoverTempRatio_of_crossoverFugacity`,
  `condensate_oneDimRiemannianMetric_scalarCurvature_eq_zero`, `metricBB_bose_one_pos`,
  `becCondensate_oneDimRiemannianMetric_scalarCurvature_eq_zero`,
  `bose_curvature_tendsto_atTop_gamma`, `bose_curvature_tendsto_atTop_z`.
* Section 8 (`BPT.tex:537-551`): `hyperbosonicCriticalFugacity`,
  `hyperbosonicCriticalFugacity_pos`, `hyperbosonicCriticalFugacity_lt_one`,
  `hyperbosonic_pole_at_criticalFugacity`, `positive_alpha_no_interior_pole`,
  `crossoverAndHyperbosonic_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2511_02546

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

/-! ### Section 7: Crossover temperatures and universal $T^* / T_c$ ratio -/

/-- Generalized statistical integral $f_\alpha(z)$ (`BPT.tex:459-461`):
$$f_\alpha(z) = \frac{1}{\Gamma(D/\sigma)} \int_{w_0}^{\infty} \frac{1}{w}
\left[\ln\bigl((w + 1)^{1 - \alpha}(w - 1)^\alpha z\bigr)\right]^{D/\sigma - 1}
\frac{w + 2\alpha - 1}{w^2 - 1} \, dw.$$ -/
@[expose] noncomputable def fAlpha (D sigma alpha z w0 : ℝ) : ℝ :=
  (Real.Gamma (D / sigma))⁻¹ *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem fAlpha_def (D sigma alpha z w0 : ℝ) :
    fAlpha D sigma alpha z w0 =
      (Real.Gamma (D / sigma))⁻¹ *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- In $D = 3$ dimensions for non-relativistic particles ($\sigma = 2$, $a = 1/(2m)$, $V = L^3$,
$\beta = (k_B T)^{-1}$), the particle number Eq. (29) equals
$N = V \left(\frac{2\pi m k_B T}{h^2}\right)^{3/2} f_\alpha(z)$ (`BPT.tex:452-461`). -/
theorem particleNumberW_eq_thermal_fAlpha {L m h kBT alpha z w0 : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hkBT : 0 < kBT) :
    particleNumberW 3 2 (dosConstant L (1 / (2 * m)) 2 h) alpha kBT⁻¹ z w0 =
      L ^ 3 * (2 * Real.pi * m * kBT / h ^ 2) ^ ((3 : ℝ) / 2) * fAlpha 3 2 alpha z w0 := by
  rw [particleNumberW_def, fAlpha_def, dosConstant_def]
  have hA :
      L * Real.sqrt Real.pi / ((1 / (2 * m)) ^ (1 / (2 : ℝ)) * h) =
        L * Real.sqrt (2 * Real.pi * m) / h := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, div_mul_eq_div_div,
      div_inv_eq_mul, mul_assoc L (Real.sqrt Real.pi) _, ← Real.sqrt_mul Real.pi_nonneg (2 * m)]
    congr 3; ring
  have hA3 : (L * Real.sqrt (2 * Real.pi * m) / h) ^ (3 : ℝ) =
      L ^ 3 * (Real.sqrt (2 * Real.pi * m)) ^ 3 / h ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, mul_pow]
  have hbeta3 : (kBT⁻¹) ^ (-((3 : ℝ) / 2)) = kBT ^ ((3 : ℝ) / 2) := by
    rw [Real.inv_rpow hkBT.le, Real.rpow_neg hkBT.le, inv_inv]
  have hsqrt3 : (Real.sqrt (2 * Real.pi * m)) ^ 3 = (2 * Real.pi * m) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcombine : (2 * Real.pi * m) ^ ((3 : ℝ) / 2) / h ^ 3 * kBT ^ ((3 : ℝ) / 2) =
      (2 * Real.pi * m * kBT / h ^ 2) ^ ((3 : ℝ) / 2) := by
    have hh3 : h ^ 3 = (h ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]; norm_num
    rw [hh3, ← Real.div_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) hkBT.le]
    congr 1; ring
  rw [hA, hA3, hbeta3, hsqrt3]
  set I : ℝ := ∫ w in Ioi w0,
    w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ ((3 : ℝ) / 2 - 1) *
      ((w + 2 * alpha - 1) / (w ^ 2 - 1))
  rw [← hcombine]; simp only [div_eq_mul_inv]; ring

/-- Thermal crossover temperature
$k_B T^* = \frac{h^2}{2 m \pi} \left[\frac{N}{V f_\alpha(z^*)}\right]^{2/3}$
(`BPT.tex:454`). -/
@[expose] noncomputable def crossoverTemp (N V m h fStar : ℝ) : ℝ :=
  h ^ 2 / (2 * m * Real.pi) * (N / (V * fStar)) ^ ((2 : ℝ) / 3)

/-- Bose-Einstein condensation temperature
$k_B T_c = \frac{h^2}{2 m \pi} \left[\frac{N}{V \zeta(3/2)}\right]^{2/3}$ (`BPT.tex:466`). -/
@[expose] noncomputable def becCriticalTemp (N V m h : ℝ) : ℝ :=
  h ^ 2 / (2 * m * Real.pi) * (N / (V * (riemannZeta (3 / 2)).re)) ^ ((2 : ℝ) / 3)

/-- Positivity of $\zeta(3/2)$ (`BPT.tex:466-470`), deduced from its Dirichlet series expansion. -/
theorem riemannZeta_three_halves_pos : 0 < (riemannZeta (3 / 2)).re := by
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ ((3 / 2 : ℝ) : ℂ) =
      ((((n : ℝ) + 1) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
      one_div, Real.rpow_neg hn.le]
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-((3 : ℝ) / 2))) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).congr fun n ↦ by
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hcsum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ ((3 / 2 : ℝ) : ℂ)) := by
    rw [← summable_norm_iff]
    refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hterm n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Complex.re_tsum hcsum]; simp_rw [hterm, Complex.ofReal_re]
  exact hsum.tsum_pos (fun n ↦ Real.rpow_nonneg (by positivity) _) 0
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Universal dimensionless crossover temperature ratio
$\frac{T^*}{T_c} = \left[\frac{\zeta(3/2)}{f_\alpha(z^*)}\right]^{2/3}$ (`BPT.tex:470`). -/
theorem crossoverTempRatio_eq {N V m h fStar : ℝ}
    (hN : 0 < N) (hV : 0 < V) (hm : 0 < m) (hh : 0 < h) (hf : 0 < fStar) :
    crossoverTemp N V m h fStar / becCriticalTemp N V m h =
      ((riemannZeta (3 / 2)).re / fStar) ^ ((2 : ℝ) / 3) := by
  rw [crossoverTemp, becCriticalTemp]
  have hzeta := riemannZeta_three_halves_pos
  rw [mul_div_mul_left _ _ (by positivity : h ^ 2 / (2 * m * Real.pi) ≠ 0),
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 1; field_simp [hN.ne', hV.ne', hf.ne', hzeta.ne']

/-- Positivity of $f_\alpha(e^{-\gamma})$ for every $D / \sigma > 0$ and physical
$\gamma \in \mathrm{inPhiDomain}(\alpha)$ (`BPT.tex:459-461`). -/
theorem fAlpha_pos_of_inPhiDomain {D sigma alpha gamma : ℝ}
    (hDs : 0 < D / sigma) (hgamma : inPhiDomain alpha gamma) :
    0 < fAlpha D sigma alpha (Real.exp (-gamma)) (wOfPhi alpha gamma) := by
  rw [fAlpha_def, ← momentIntegral_eq_wIntegral hgamma]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hDs))
    (momentIntegral_pos (by linarith) hgamma)

/-- For every $0 < \alpha < 1/2$ and positive parameters $(N, V, m, h, \beta)$, there exists a
crossover fugacity $z^* > 0$ where the 3D non-relativistic thermodynamic scalar curvature
vanishes, the statistical integral $f_\alpha(z^*)$ is strictly positive, and the crossover
temperature ratio satisfies $T^* / T_c = [\zeta(3/2) / f_\alpha(z^*)]^{2/3}$
(`BPT.tex:452-471`). -/
theorem crossoverTempRatio_of_crossoverFugacity {N V m h beta alpha : ℝ}
    (hN : 0 < N) (hV : 0 < V) (hm : 0 < m) (hh : 0 < h) (hbeta : 0 < beta)
    (ha0 : 0 < alpha) (ha1 : alpha < 1 / 2) :
    ∃ zStar > 0,
      alphaThermodynamicCurvature 3 2 alpha beta zStar
        (wOfPhi alpha (-Real.log zStar)) = 0 ∧
      0 < fAlpha 3 2 alpha zStar (wOfPhi alpha (-Real.log zStar)) ∧
      crossoverTemp N V m h (fAlpha 3 2 alpha zStar (wOfPhi alpha (-Real.log zStar))) /
        becCriticalTemp N V m h =
        ((riemannZeta (3 / 2)).re /
          fAlpha 3 2 alpha zStar (wOfPhi alpha (-Real.log zStar))) ^ ((2 : ℝ) / 3) := by
  obtain ⟨zStar, hzStar, hcurv⟩ :=
    exists_crossoverFugacity_of_pos_lt_half (D := 3) (sigma := 2) ha0 ha1 (by norm_num) hbeta
  have hdom : inPhiDomain alpha (-Real.log zStar) := Or.inl ⟨ha0, by linarith⟩
  have hf_pos := fAlpha_pos_of_inPhiDomain (D := 3) (sigma := 2) (by norm_num) hdom
  rw [neg_neg, Real.exp_log hzStar] at hf_pos
  exact ⟨zStar, hzStar, hcurv, hf_pos, crossoverTempRatio_eq hN hV hm hh hf_pos⟩

/-- For ideal bosons ($\alpha = 0$), $D / \sigma > 0$, and $0 < z < 1$, `fAlpha` agrees with
PaperLib's canonical real Bose--Einstein integral `Real.boseEinsteinIntegral (D / sigma) z`
(`BPT.tex:459-470`). -/
theorem fAlpha_zero_eq_boseEinsteinIntegral {D sigma z : ℝ}
    (hDs : 0 < D / sigma) (hz0 : 0 < z) (hz1 : z < 1) :
    fAlpha D sigma 0 z (z⁻¹ - 1) = Real.boseEinsteinIntegral (D / sigma) z := by
  set γ : ℝ := -Real.log z
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hz0 hz1)
  have hgamma : inPhiDomain 0 γ := Or.inr (Or.inl ⟨rfl, hγ_pos⟩)
  have hexp_neg : Real.exp (-γ) = z := by dsimp [γ]; rw [neg_neg, Real.exp_log hz0]
  have hw0 : wOfPhi 0 γ = z⁻¹ - 1 := by
    rw [wOfPhi_zero hγ_pos]; dsimp [γ]; rw [Real.exp_neg, Real.exp_log hz0]
  rw [← sub_eq_zero, ← hw0, ← hexp_neg, fAlpha_def, ← momentIntegral_eq_wIntegral hgamma,
    Real.boseEinsteinIntegral_def, momentIntegral_def, hexp_neg, ← mul_sub,
    ← integral_sub (integrableOn_momentIntegral (by linarith) hgamma)
      (Real.integrableOn_boseEinsteinKernel hDs hz1)]
  suffices hzero : ∫ E in Ioi (0 : ℝ),
      (nOfPhi 0 (E + γ) * E ^ (D / sigma - 1) - E ^ (D / sigma - 1) * z / (Real.exp E - z)) = 0 by
    rw [hzero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_, integral_zero]
  have hE_pos : 0 < E := mem_Ioi.mp hE
  rw [nOfPhi_zero (by linarith), show Real.exp (E + γ) = Real.exp E / z by
    rw [Real.exp_add]; dsimp [γ]; rw [Real.exp_neg, Real.exp_log hz0, div_eq_mul_inv],
    sub_eq_zero, inv_eq_one_div, div_mul_eq_mul_div, one_mul, div_eq_div_iff
      (by linarith [(one_lt_div hz0).mpr (hz1.trans (Real.one_lt_exp_iff.mpr hE_pos))])
      (by linarith [hz1.trans (Real.one_lt_exp_iff.mpr hE_pos)])]
  field_simp [hz0.ne']

private theorem re_boseKernel_one {q E : ℝ} (hE : 0 ≤ E) :
    ((E : ℂ) ^ (q : ℂ) * 1 / (Complex.exp (E : ℂ) - 1)).re = E ^ q / (Real.exp E - 1) := by
  rw [← Complex.ofReal_cpow hE, mul_one,
    show Complex.exp (E : ℂ) - 1 = ((Real.exp E - 1 : ℝ) : ℂ) by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one],
    ← Complex.ofReal_div, Complex.ofReal_re]

private theorem integrableOn_boseKernel_one_real {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun E : ℝ ↦ E ^ p / (Real.exp E - 1)) (Ioi 0) := by
  have hre : IntegrableOn
      (fun E : ℝ ↦ ((E : ℂ) ^ (((p + 1 : ℝ) : ℂ) - 1) * 1 / (Complex.exp (E : ℂ) - 1)).re)
      (Ioi 0) := Complex.reCLM.integrable_comp
    (Complex.integrableOn_boseEinsteinKernel_one (α := ((p + 1 : ℝ) : ℂ)) (by simpa using hp))
  refine hre.congr_fun (fun E hE ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (((p + 1 : ℝ) : ℂ) - 1) = (p : ℂ) by push_cast; ring,
    re_boseKernel_one (mem_Ioi.mp hE).le]

private theorem wIntegral_bose_one_eq_exp {p : ℝ} :
    (∫ w in Ioi (0 : ℝ),
      w⁻¹ * (Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * 1)) ^ p *
        ((w + 2 * 0 - 1) / (w ^ 2 - 1))) =
      ∫ E in Ioi (0 : ℝ), E ^ p / (Real.exp E - 1) := by
  let φ : ℝ → ℝ := fun w ↦ Real.log (w + 1)
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext E; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ Real.log_pos (by linarith),
      fun hE ↦ ⟨Real.exp E - 1, by linarith [Real.one_lt_exp_iff.mpr hE], by simp [Real.log_exp]⟩⟩
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (w + 1)⁻¹ (Ioi 0) w := fun w hw ↦ by
    simpa [φ] using
      (((hasDerivAt_id' w).add_const 1).log (by linarith [mem_Ioi.mp hw])).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun x₁ hx₁ x₂ hx₂ h ↦ add_right_cancel (Real.log_injOn_pos
    (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx₁])) (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx₂])) h)
  have hcov : (∫ E in Ioi (0 : ℝ), E ^ p / (Real.exp E - 1)) =
      ∫ w in Ioi (0 : ℝ), (w + 1)⁻¹ * (Real.log (w + 1) ^ p / w) := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw1 : 0 < w + 1 := by linarith [mem_Ioi.mp hw]
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hw1)]
    dsimp [φ]; rw [Real.exp_log hw1, add_sub_cancel_right]
  rw [hcov]; refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_iff.mpr (by simp : volume {w : ℝ | ¬w ≠ 1} = 0)] with w hw_ne hw
  have hw0 : 0 < w := mem_Ioi.mp hw
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, mul_zero, add_zero]
  rw [show (w - 1) / (w ^ 2 - 1) = (w + 1)⁻¹ by
    rw [div_eq_iff (fun h ↦ hw_ne (by nlinarith)), inv_mul_eq_div, eq_div_iff (by linarith)]; ring]
  ring

/-- At the Bose--Einstein condensation critical fugacity $z = 1$ ($w_0 = 0$) and $D / \sigma > 1$,
`fAlpha` evaluates to $\zeta(D / \sigma)$ (`BPT.tex:466-470`). -/
theorem fAlpha_zero_eq_zeta {D sigma : ℝ} (hDs : 1 < D / sigma) :
    fAlpha D sigma 0 1 0 = (riemannZeta (D / sigma : ℂ)).re := by
  set s : ℝ := D / sigma
  have hzeta := Complex.boseEinsteinIntegral_one_eq_riemannZeta (α := (s : ℂ)) (by simpa using hDs)
  have hcomm := Complex.reCLM.integral_comp_comm
    (Complex.integrableOn_boseEinsteinKernel_one (α := (s : ℂ)) (by simpa using hDs))
  have hre_int :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) - 1) * 1 / (Complex.exp (t : ℂ) - 1)).re =
        ∫ E in Ioi (0 : ℝ), E ^ (s - 1) / (Real.exp E - 1) := by
    change Complex.reCLM _ = _; rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
      re_boseKernel_one (mem_Ioi.mp hE).le]
  rw [show (D / sigma : ℂ) = (s : ℂ) by dsimp [s]; push_cast; rfl, ← hzeta,
    Complex.boseEinsteinIntegral_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, hre_int, fAlpha_def, wIntegral_bose_one_eq_exp]

/-- Specialization of `fAlpha_zero_eq_zeta` to non-relativistic 3D ideal bosons
($D = 3$, $\sigma = 2$, $z = 1$): $f_0(1) = \zeta(3/2)$ (`BPT.tex:466-470`). -/
theorem fAlpha_zero_three_halves_one_eq_zeta :
    fAlpha 3 2 0 1 0 = (riemannZeta (3 / 2)).re := by
  simpa using fAlpha_zero_eq_zeta (D := 3) (sigma := 2) (by norm_num)

/-- On the constant-fugacity ($\gamma = \gamma_0 > 0$) one-dimensional bosonic submanifold
$\beta \in (0, \infty)$ at $\alpha = 0$, the smooth Riemannian metric
$g_{\beta\beta}(\beta)\,d\beta^2$ constructed via `RiemannianGeometry.oneDimRiemannianMetric`
has strictly positive metric component and identically zero Riemannian scalar curvature
(`BPT.tex:483,557`). -/
theorem condensate_oneDimRiemannianMetric_scalarCurvature_eq_zero
    {D sigma gamma0 : ℝ} (hDs : 0 < D / sigma) (hgamma0 : 0 < gamma0) :
    let U : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let g11 : ℝ → ℝ := fun b ↦ metricBB D sigma 0 b (Real.exp (-gamma0)) (wOfPhi 0 gamma0)
    have hg : ContDiffOn ℝ ∞ g11 U :=
      (contDiffOn_const.mul
        (contDiffOn_id.rpow_const_of_ne fun b hb ↦ (mem_Ioi.mp hb).ne')).congr
        (show EqOn g11 (fun b : ℝ ↦
            ((D / sigma + 1) / Real.Gamma (D / sigma) * momentIntegral 0 (D / sigma) gamma0) *
              b ^ (-(D / sigma + 2))) U from fun b hb ↦ by
          dsimp [g11]
          rw [metricBB_eq_momentIntegral (Or.inr (Or.inl ⟨rfl, hgamma0⟩)),
            Real.rpow_neg (mem_Ioi.mp hb).le]
          simp only [div_eq_mul_inv, mul_inv]; ring)
    have hpos : ∀ b ∈ U, 0 < g11 b := fun b hb ↦ by
      dsimp [g11]; rw [metricBB_eq_momentIntegral (Or.inr (Or.inl ⟨rfl, hgamma0⟩))]
      exact mul_pos (div_pos (by linarith) (mul_pos (Real.Gamma_pos_of_pos hDs)
        (Real.rpow_pos_of_pos (mem_Ioi.mp hb) _)))
        (momentIntegral_pos (by linarith) (Or.inr (Or.inl ⟨rfl, hgamma0⟩)))
    ∀ beta : U, (RiemannianGeometry.oneDimRiemannianMetric U g11 hg hpos).scalarCurvature beta =
      0 := by
  intro U g11 hg hpos beta
  exact RiemannianGeometry.oneDimRiemannianMetric_scalarCurvature_eq_zero U g11 hg hpos beta

private theorem integral_boseKernel_one_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫ E in Ioi (0 : ℝ), E ^ p / (Real.exp E - 1) := by
  have hnonneg : ∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ E ^ p / (Real.exp E - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact div_nonneg (Real.rpow_nonneg (mem_Ioi.mp hE).le p)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mem_Ioi.mp hE))).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (integrableOn_boseKernel_one_real hp),
    show Function.support (fun E : ℝ ↦ E ^ p / (Real.exp E - 1)) ∩ Ioi 0 = Ioi 0 from
      inter_eq_right.mpr fun E hE ↦ (div_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hE) p)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mem_Ioi.mp hE)))).ne',
    Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Positivity of the $\beta\beta$-metric component $g_{\beta\beta} > 0$ at the literal BEC
condensate critical point $\alpha = 0$, $z = 1$, $w_0 = 0$ for every $D / \sigma > 0$ and
$\beta > 0$ (`BPT.tex:483`). -/
theorem metricBB_bose_one_pos {D sigma b : ℝ} (hDs : 0 < D / sigma) (hb : 0 < b) :
    0 < metricBB D sigma 0 b 1 0 := by
  rw [metricBB_def, wIntegral_bose_one_eq_exp]
  exact mul_pos (div_pos (by linarith) (mul_pos (Real.Gamma_pos_of_pos hDs)
    (Real.rpow_pos_of_pos hb _))) (integral_boseKernel_one_pos hDs)

/-- On the Bose--Einstein condensate manifold at the literal critical fugacity $z = 1$ ($w_0 = 0$),
parameterized by inverse temperature $\beta \in (0, \infty)$ for $\alpha = 0$ and $D / \sigma > 0$,
the smooth 1D Riemannian metric $g_{\beta\beta}(\beta)\,d\beta^2$ has strictly positive metric
component and identically zero Riemannian scalar curvature (`BPT.tex:483,557`). -/
theorem becCondensate_oneDimRiemannianMetric_scalarCurvature_eq_zero
    {D sigma : ℝ} (hDs : 0 < D / sigma) :
    let U : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let g11 : ℝ → ℝ := fun b ↦ metricBB D sigma 0 b 1 0
    have hg : ContDiffOn ℝ ∞ g11 U :=
      (contDiffOn_const.mul
        (contDiffOn_id.rpow_const_of_ne fun b hb ↦ (mem_Ioi.mp hb).ne')).congr
        (show EqOn g11 (fun b : ℝ ↦ metricBB D sigma 0 1 1 0 * b ^ (-(D / sigma + 2))) U from
          fun b hb ↦ by
            dsimp [g11]
            rw [metricBB_def, metricBB_def, Real.one_rpow, mul_one,
              Real.rpow_neg (mem_Ioi.mp hb).le]
            simp only [div_eq_mul_inv, mul_inv]; ring)
    have hpos : ∀ b ∈ U, 0 < g11 b := fun b hb ↦ metricBB_bose_one_pos hDs (mem_Ioi.mp hb)
    ∀ beta : U, (RiemannianGeometry.oneDimRiemannianMetric U g11 hg hpos).scalarCurvature beta =
      0 := by
  intro U g11 hg hpos beta
  exact RiemannianGeometry.oneDimRiemannianMetric_scalarCurvature_eq_zero U g11 hg hpos beta

/-! ### Ideal Bose gas ($\alpha = 0$) curvature singularity at $z = 1$ -/

private theorem neg_deriv_nOfPhi_zero {y : ℝ} (hy : 0 < y) :
    -deriv (nOfPhi 0) y = Real.exp y / (Real.exp y - 1) ^ 2 := by
  rw [(hasDerivAt_nOfPhi (Or.inr (Or.inl ⟨rfl, hy⟩))).deriv, nDerivRhs_zero, nOfPhi_zero hy]
  field_simp [(sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne']; ring

private theorem iteratedDeriv_two_nOfPhi_zero {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (nOfPhi 0) y = Real.exp y * (Real.exp y + 1) / (Real.exp y - 1) ^ 3 := by
  have hev : deriv (nOfPhi 0) =ᶠ[𝓝 y] fun t : ℝ ↦ -Real.exp t / (Real.exp t - 1) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    rw [← neg_neg (deriv (nOfPhi 0) t), neg_deriv_nOfPhi_zero (mem_Ioi.mp ht), neg_div]
  have hden : Real.exp y - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp t / (Real.exp t - 1) ^ 2)
      (Real.exp y * (Real.exp y + 1) / (Real.exp y - 1) ^ 3) y := by
    refine ((Real.hasDerivAt_exp y).neg.div (((Real.hasDerivAt_exp y).sub_const 1).pow 2)
      (pow_ne_zero 2 hden)).congr_deriv ?_
    dsimp only [Pi.pow_apply, Pi.neg_apply]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one,
      div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hden)) (pow_ne_zero 3 hden)]
    push_cast; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]

private theorem tendsto_momentIntegral_zero_nhdsGT {p : ℝ} (hp : 0 < p) :
    Tendsto (momentIntegral 0 p) (𝓝[>] 0)
      (𝓝 (∫ E in Ioi (0 : ℝ), E ^ p / (Real.exp E - 1))) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun E ↦ E ^ p / (Real.exp E - 1)) ?_ ?_ (integrableOn_boseKernel_one_real hp) ?_
  · exact eventually_nhdsWithin_of_forall fun γ hγ ↦
      (integrableOn_momentIntegral (by linarith) (Or.inr (Or.inl ⟨rfl, mem_Ioi.mp hγ⟩))).1
  · refine eventually_nhdsWithin_of_forall fun γ hγ ↦ ?_
    have hγ0 : 0 < γ := mem_Ioi.mp hγ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hE0 : 0 < E := mem_Ioi.mp hE
    have hden1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE0)
    have hden2 : Real.exp E - 1 ≤ Real.exp (E + γ) - 1 := by gcongr; linarith
    rw [nOfPhi_zero (by linarith), Real.norm_of_nonneg (mul_nonneg
      (inv_nonneg.mpr (hden1.le.trans hden2)) (Real.rpow_nonneg hE0.le p)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hE0.le p) hden1 hden2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hE0 : 0 < E := mem_Ioi.mp hE
    have hden : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE0)).ne'
    have hev : (fun γ : ℝ ↦ nOfPhi 0 (E + γ) * E ^ p) =ᶠ[𝓝[>] 0]
        fun γ : ℝ ↦ E ^ p / (Real.exp (E + γ) - 1) := by
      filter_upwards [eventually_mem_nhdsWithin] with γ hγ
      rw [nOfPhi_zero (by linarith [mem_Ioi.mp hγ]), inv_mul_eq_div]
    refine Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt (fun γ : ℝ ↦ E ^ p / (Real.exp (E + γ) - 1)) 0 :=
      continuousAt_const.div (((Real.continuous_exp.comp
        (continuous_const.add continuous_id)).sub continuous_const).continuousAt)
        (by simpa using hden)
    simpa using hcont.continuousWithinAt.tendsto

private theorem negDerivMomentIntegral_zero_le {s : ℝ} (hs : 1 < s) (hs_lt : s < 2) :
    ∃ C > 0, ∀ γ ∈ Ioo (0 : ℝ) 1, negDerivMomentIntegral 0 (s - 1) γ ≤ C * γ ^ (s - 2) := by
  have htail_int : IntegrableOn (fun E : ℝ ↦ E ^ (s - 1) * Real.exp (-E)) (Ioi 0) := by
    simpa [one_mul] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < s) zero_lt_one
  have hc1_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let Ctail : ℝ := ((1 - Real.exp (-1)) ^ 2)⁻¹ * ∫ E in Ioi (0 : ℝ), E ^ (s - 1) * Real.exp (-E)
  have hCtail_nn : 0 ≤ Ctail := mul_nonneg (by positivity) (integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hE).le _) (Real.exp_pos _).le))
  refine ⟨Real.exp 2 / (2 - s) + Ctail,
    add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos 2) (by linarith)) hCtail_nn,
    fun γ ⟨hγ0, hγ1⟩ ↦ ?_⟩
  have hint := integrableOn_negDerivMomentIntegral (alpha := 0) (p := s - 1) (gamma := γ)
    (by linarith) (Or.inr (Or.inl ⟨rfl, hγ0⟩))
  rw [negDerivMomentIntegral_def, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h_head : ∫ E in Ioc (0 : ℝ) 1, (-deriv (nOfPhi 0) (E + γ)) * E ^ (s - 1) ≤
      (Real.exp 2 / (2 - s)) * γ ^ (s - 2) := by
    have hpow_int : IntegrableOn (fun E : ℝ ↦ Real.exp 2 * (E + γ) ^ (s - 3)) (Ioc 0 1) :=
      (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).rpow_const
        fun E hE ↦ Or.inl (by dsimp; linarith [hE.1]))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hpow_int
      measurableSet_Ioc fun E ⟨hE0, hE1⟩ ↦ by
      rw [neg_deriv_nOfPhi_zero (by linarith)]
      have hsq : (E + γ) ^ 2 ≤ (Real.exp (E + γ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (E + γ)]) 2
      have hpow_eq : (E + γ) ^ (s - 1) / (E + γ) ^ 2 = (E + γ) ^ (s - 3) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (E + γ) 2,
          ← Real.rpow_neg (by linarith : 0 ≤ E + γ), ← Real.rpow_add (by linarith)]; congr 1; ring
      exact (mul_le_mul (div_le_div₀ (Real.exp_pos 2).le
          (Real.exp_le_exp.mpr (by linarith : E + γ ≤ 2)) (by positivity) hsq)
        (Real.rpow_le_rpow hE0.le (by linarith : E ≤ E + γ) (by linarith : 0 ≤ s - 1))
        (Real.rpow_nonneg hE0.le _) (by positivity)).trans_eq (by rw [← hpow_eq]; ring)
    have heval : ∫ E in Ioc (0 : ℝ) 1, Real.exp 2 * (E + γ) ^ (s - 3) =
        Real.exp 2 / (2 - s) * (γ ^ (s - 2) - (1 + γ) ^ (s - 2)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (s - 3)) γ, zero_add,
        integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hmem; linarith [hmem.1]⟩),
        show s - 3 + 1 = s - 2 by ring]
      field_simp [(by linarith : s - 2 ≠ 0)]; ring
    exact hmono.trans (heval ▸ mul_le_mul_of_nonneg_left (by
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + γ) (s - 2)]) (by positivity))
  have h_tail : ∫ E in Ioi (1 : ℝ), (-deriv (nOfPhi 0) (E + γ)) * E ^ (s - 1) ≤
      Ctail * γ ^ (s - 2) := by
    have hle_tail := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one))
      ((htail_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul ((1 - Real.exp (-1)) ^ 2)⁻¹)
      measurableSet_Ioi fun E hE ↦ by
      have hE1 : 1 < E := mem_Ioi.mp hE; rw [neg_deriv_nOfPhi_zero (by linarith)]
      have h_ex : Real.exp (-(E + γ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hmul1 : Real.exp (-(E + γ)) * Real.exp (E + γ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hlow_sq : ((1 - Real.exp (-1)) * Real.exp (E + γ)) ^ 2 ≤ (Real.exp (E + γ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_pos (E + γ)]) 2
      have h2 : Real.exp (E + γ) / ((1 - Real.exp (-1)) * Real.exp (E + γ)) ^ 2 =
          ((1 - Real.exp (-1)) ^ 2)⁻¹ * Real.exp (-(E + γ)) := by
        rw [Real.exp_neg (E + γ)]; field_simp [hc1_pos.ne', (Real.exp_pos (E + γ)).ne']
      have h12 : Real.exp (E + γ) / (Real.exp (E + γ) - 1) ^ 2 ≤
          ((1 - Real.exp (-1)) ^ 2)⁻¹ * Real.exp (-E) :=
        ((div_le_div₀ (Real.exp_pos (E + γ)).le le_rfl (by positivity) hlow_sq).trans_eq
          h2).trans (by gcongr; linarith)
      exact (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (by linarith) _)).trans_eq (by ring)
    have hmono_set : ∫ E in Ioi (1 : ℝ), ((1 - Real.exp (-1)) ^ 2)⁻¹ *
          (E ^ (s - 1) * Real.exp (-E)) ≤ Ctail := by
      dsimp [Ctail]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set htail_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦
          mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hE).le _) (Real.exp_pos _).le)
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))) (by positivity)
    exact (hle_tail.trans hmono_set).trans (le_mul_of_one_le_right hCtail_nn (by
      simpa using Real.rpow_le_rpow_of_nonpos hγ0 hγ1.le (by linarith : s - 2 ≤ 0)))
  linarith [h_head, h_tail]

private theorem exp_sub_one_le_four_mul {E γ : ℝ} (hγ0 : 0 < γ) (hE : E ∈ Ioc γ (1 / 2)) :
    0 < Real.exp (E + γ) - 1 ∧ Real.exp (E + γ) - 1 ≤ 4 * E := by
  have hexp_pos : 0 < Real.exp (E + γ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hE.1]))
  have hx1 : |E + γ| ≤ 1 := by rw [abs_of_pos (by linarith [hE.1])]; linarith [hE.1, hE.2]
  have hb := Real.abs_exp_sub_one_le hx1
  rw [abs_of_pos hexp_pos, abs_of_pos (by linarith [hE.1])] at hb
  exact ⟨hexp_pos, by linarith [hE.1, hb]⟩

private theorem bose_Ioc_half_rpow_lb {f : ℝ → ℝ} {γ s c0 : ℝ} {k : ℕ}
    (hk : s < k) (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hint : IntegrableOn (fun E : ℝ ↦ f (E + γ) * E ^ (s - 1)) (Ioi 0))
    (hnonneg : ∀ y > 0, 0 ≤ f y) (hlb : ∀ E ∈ Ioc γ (1 / 2), c0 / (4 * E) ^ k ≤ f (E + γ)) :
    (c0 / 4 ^ k / (k - s)) * (γ ^ (s - k) - (1 / 2 : ℝ) ^ (s - k)) ≤
      ∫ E in Ioi (0 : ℝ), f (E + γ) * E ^ (s - 1) := by
  have hsub : Ioc γ (1 / 2 : ℝ) ⊆ Ioi 0 := fun _ hE ↦ hγ0.trans hE.1
  have hmono_set := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi
    fun E hE ↦ mul_nonneg (hnonneg _ (by linarith [mem_Ioi.mp hE]))
      (Real.rpow_nonneg (mem_Ioi.mp hE).le _)) (Eventually.of_forall hsub)
  have hnot : (0 : ℝ) ∉ Set.uIcc γ (1 / 2) := fun hmem ↦ by
    rw [Set.uIcc_of_le hγ_half.le] at hmem; linarith [hmem.1]
  have hrpow_int : IntegrableOn (fun E : ℝ ↦ (c0 / 4 ^ k) * E ^ (s - k - 1)) (Ioc γ (1 / 2)) :=
    ((intervalIntegral.intervalIntegrable_rpow (Or.inr hnot)).1).const_mul _
  have hmono_fun := setIntegral_mono_on hrpow_int (hint.mono_set hsub) measurableSet_Ioc
    fun E hE ↦ by
    have hE0 : 0 < E := hγ0.trans hE.1
    have hpow : (c0 / 4 ^ k) * E ^ (s - k - 1) = c0 / (4 * E) ^ k * E ^ (s - 1) := by
      rw [show s - (k : ℝ) - 1 = (-(k : ℝ)) + (s - 1) by ring, Real.rpow_add hE0,
        Real.rpow_neg hE0.le, Real.rpow_natCast]; ring
    exact hpow ▸ mul_le_mul_of_nonneg_right (hlb E hE) (Real.rpow_nonneg hE0.le _)
  have heval : ∫ E in Ioc γ (1 / 2 : ℝ), (c0 / 4 ^ k) * E ^ (s - k - 1) =
      (c0 / 4 ^ k / (k - s)) * (γ ^ (s - k) - (1 / 2 : ℝ) ^ (s - k)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hγ_half.le,
      integral_rpow (Or.inr ⟨by linarith, hnot⟩), show s - (k : ℝ) - 1 + 1 = s - k by ring]
    field_simp [(by linarith : s - (k : ℝ) ≠ 0)]; ring
  linarith [hmono_set, hmono_fun, heval]

private theorem tendsto_negDerivMomentIntegral_zero_atTop {s : ℝ} (hs : 1 < s) (hs_lt : s < 2) :
    Tendsto (negDerivMomentIntegral 0 (s - 1)) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun _ : ℝ ↦ -((1 / 2 : ℝ) ^ (s - 2))) (𝓝[>] 0)
      (𝓝 (-((1 / 2 : ℝ) ^ (s - 2)))) := tendsto_const_nhds
  have hlim : Tendsto (fun γ : ℝ ↦ (1 / 16 / (2 - s)) * (γ ^ (s - 2) - (1 / 2 : ℝ) ^ (s - 2)))
      (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      ((tendsto_rpow_neg_nhdsGT_zero (by linarith : s - 2 < 0)).atTop_add hc).const_mul_atTop
        (by positivity : 0 < (1 / 16 : ℝ) / (2 - s))
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with γ hγ0 hγ_half
  have hγ_pos : 0 < γ := mem_Ioi.mp hγ0
  have hlb := bose_Ioc_half_rpow_lb (f := fun y ↦ -deriv (nOfPhi 0) y) (s := s) (k := 2)
    (c0 := 1) (by norm_num; linarith) hγ_pos hγ_half
    (integrableOn_negDerivMomentIntegral (by linarith) (Or.inr (Or.inl ⟨rfl, hγ_pos⟩)))
    (fun y hy ↦ by rw [neg_deriv_nOfPhi_zero hy]; positivity) fun E hE ↦ by
      obtain ⟨hexp_pos, hexp_le⟩ := exp_sub_one_le_four_mul hγ_pos hE
      rw [neg_deriv_nOfPhi_zero (by linarith)]
      exact div_le_div₀ (Real.exp_pos _).le (Real.one_le_exp (by linarith [hE.1]))
        (pow_pos hexp_pos 2) (pow_le_pow_left₀ hexp_pos.le hexp_le 2)
  norm_num at hlb; rw [negDerivMomentIntegral_def]; simpa [neg_mul] using hlb

private theorem neg_secondDerivMomentIntegral_zero_lb {s : ℝ} (hs : 1 < s) (hs_lt : s < 3) :
    ∃ c > 0, ∀ γ ∈ Ioo (0 : ℝ) (1 / 2),
      c * (γ ^ (s - 3) - (1 / 2 : ℝ) ^ (s - 3)) ≤ -secondDerivMomentIntegral 0 (s - 1) γ := by
  refine ⟨1 / 32 / (3 - s), by positivity, fun γ ⟨hγ0, hγ_half⟩ ↦ ?_⟩
  have hint : IntegrableOn (fun E : ℝ ↦ iteratedDeriv 2 (nOfPhi 0) (E + γ) * E ^ (s - 1))
      (Ioi 0) :=
    (integrableOn_secondDerivMomentIntegral (alpha := 0) (p := s - 1) (gamma := γ)
      (by linarith) (Or.inr (Or.inl ⟨rfl, hγ0⟩))).neg.congr_fun
      (fun E _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hlb := bose_Ioc_half_rpow_lb (k := 3) (c0 := 2) (by norm_num; linarith) hγ0 hγ_half hint
    (fun y hy ↦ by
      rw [iteratedDeriv_two_nOfPhi_zero hy]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
        (pow_nonneg (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).le 3)) fun E hE ↦ by
      obtain ⟨hexp_pos, hexp_le⟩ := exp_sub_one_le_four_mul hγ0 hE
      rw [iteratedDeriv_two_nOfPhi_zero (by linarith)]
      exact div_le_div₀ (by positivity)
        (by nlinarith [Real.one_le_exp (by linarith [hE.1] : 0 ≤ E + γ)])
        (pow_pos hexp_pos 3) (pow_le_pow_left₀ hexp_pos.le hexp_le 3)
  norm_num at hlb
  rwa [show -secondDerivMomentIntegral 0 (s - 1) γ =
      ∫ E in Ioi (0 : ℝ), iteratedDeriv 2 (nOfPhi 0) (E + γ) * E ^ (s - 1) by
    rw [secondDerivMomentIntegral_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]

private theorem tendsto_neg_secondDeriv_div_negDeriv_sq_atTop {s : ℝ}
    (hs : 1 < s) (hs_le : s ≤ 3 / 2) :
    Tendsto (fun γ : ℝ ↦
        -secondDerivMomentIntegral 0 (s - 1) γ / negDerivMomentIntegral 0 (s - 1) γ ^ 2)
      (𝓝[>] 0) atTop := by
  obtain ⟨CJ, hCJ_pos, hJ_le⟩ := negDerivMomentIntegral_zero_le hs (by linarith)
  obtain ⟨cK, hcK_pos, hK_lb⟩ := neg_secondDerivMomentIntegral_zero_lb hs (by linarith)
  have hlim_pow2 :
      Tendsto (fun γ : ℝ ↦ (1 / 2 : ℝ) ^ (s - 3) * γ ^ (4 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 (4 - 2 * s) (Or.inr (by linarith))
    rw [ContinuousAt, Real.zero_rpow (by linarith)] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul ((1 / 2 : ℝ) ^ (s - 3))
  refine tendsto_atTop_mono' _ ?_ (((tendsto_rpow_neg_nhdsGT_zero (by linarith :
    1 - s < 0)).atTop_add hlim_pow2.neg).const_mul_atTop (by positivity : 0 < cK / CJ ^ 2))
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with γ hγ0 hγ_half
  have hγ_pos : 0 < γ := mem_Ioi.mp hγ0
  have hJ_pos : 0 < negDerivMomentIntegral 0 (s - 1) γ :=
    negDerivMomentIntegral_pos (by linarith) (Or.inr (Or.inl ⟨rfl, hγ_pos⟩))
  have hsub_nn : 0 ≤ cK * (γ ^ (s - 3) - (1 / 2 : ℝ) ^ (s - 3)) := mul_nonneg hcK_pos.le
    (by linarith [Real.rpow_le_rpow_of_nonpos hγ_pos hγ_half.le (by linarith : s - 3 ≤ 0)])
  have hK := hK_lb γ ⟨hγ_pos, hγ_half⟩
  have hdiv := div_le_div₀ (hsub_nn.trans hK) hK (sq_pos_of_pos hJ_pos)
    (pow_le_pow_left₀ hJ_pos.le (hJ_le γ ⟨hγ_pos, by linarith⟩) 2)
  have hp1 : γ ^ (s - 3) / (γ ^ (s - 2)) ^ 2 = γ ^ (1 - s) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ_pos.le, ← Real.rpow_sub hγ_pos]; congr 1; ring
  have hp2 : ((γ ^ (s - 2)) ^ 2)⁻¹ = γ ^ (4 - 2 * s) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ_pos.le, ← Real.rpow_neg hγ_pos.le]
    congr 1; ring
  exact (show cK * (γ ^ (s - 3) - (1 / 2 : ℝ) ^ (s - 3)) / (CJ * γ ^ (s - 2)) ^ 2 =
    (cK / CJ ^ 2) * (γ ^ (1 - s) - (1 / 2 : ℝ) ^ (s - 3) * γ ^ (4 - 2 * s)) by
      rw [← hp1, ← hp2, mul_pow]
      field_simp [hCJ_pos.ne', (Real.rpow_pos_of_pos hγ_pos _).ne']) ▸ hdiv

/-- For the ideal Bose gas ($\alpha = 0$, $1 < D/\sigma \le 3/2$, $\beta > 0$), the thermodynamic
scalar curvature diverges to $+\infty$ as $\gamma \to 0^+$ (`BPT.tex:335,547`). -/
theorem bose_curvature_tendsto_atTop_gamma {D sigma beta : ℝ}
    (hDs : 1 < D / sigma) (hDs_le : D / sigma ≤ 3 / 2) (hbeta : 0 < beta) :
    Tendsto (fun γ : ℝ ↦
        alphaThermodynamicCurvature D sigma 0 beta (Real.exp (-γ)) (wOfPhi 0 γ))
      (𝓝[>] 0) atTop := by
  set s : ℝ := D / sigma
  have hs_pos : 0 < s := zero_lt_one.trans hDs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  let Ls : ℝ := ∫ E in Ioi (0 : ℝ), E ^ s / (Real.exp E - 1)
  let Lsm1 : ℝ := ∫ E in Ioi (0 : ℝ), E ^ (s - 1) / (Real.exp E - 1)
  have hLs_pos : 0 < Ls := integral_boseKernel_one_pos hs_pos
  have hLsm1_pos : 0 < Lsm1 := integral_boseKernel_one_pos (by linarith)
  let g11 : ℝ → ℝ := fun γ ↦ (s + 1) / Real.Gamma s * momentIntegral 0 s γ
  let g12 : ℝ → ℝ := fun γ ↦ s / Real.Gamma s * momentIntegral 0 (s - 1) γ
  let g22 : ℝ → ℝ := fun γ ↦ (Real.Gamma s)⁻¹ * negDerivMomentIntegral 0 (s - 1) γ
  let g111 : ℝ → ℝ := fun γ ↦ -(s + 1) * (s + 2) / Real.Gamma s * momentIntegral 0 s γ
  let g112 : ℝ → ℝ := fun γ ↦ -s * (s + 1) / Real.Gamma s * momentIntegral 0 (s - 1) γ
  let g222 : ℝ → ℝ := fun γ ↦ (Real.Gamma s)⁻¹ * secondDerivMomentIntegral 0 (s - 1) γ
  let L11 : ℝ := (s + 1) / Real.Gamma s * Ls
  let L12 : ℝ := s / Real.Gamma s * Lsm1
  let L111 : ℝ := -(s + 1) * (s + 2) / Real.Gamma s * Ls
  let L112 : ℝ := -s * (s + 1) / Real.Gamma s * Lsm1
  have hL11_pos : 0 < L11 := by dsimp [L11]; positivity
  have ht_Ms := tendsto_momentIntegral_zero_nhdsGT hs_pos
  have ht_Msm1 := tendsto_momentIntegral_zero_nhdsGT (by linarith : 0 < s - 1)
  have ht_11 : Tendsto g11 (𝓝[>] 0) (𝓝 L11) := ht_Ms.const_mul _
  have ht_12 : Tendsto g12 (𝓝[>] 0) (𝓝 L12) := ht_Msm1.const_mul _
  have ht_111 : Tendsto g111 (𝓝[>] 0) (𝓝 L111) := ht_Ms.const_mul _
  have ht_112 : Tendsto g112 (𝓝[>] 0) (𝓝 L112) := ht_Msm1.const_mul _
  have ht_inv22 : Tendsto (fun γ ↦ (g22 γ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_negDerivMomentIntegral_zero_atTop hDs
      (by linarith)).const_mul_atTop (inv_pos.mpr hG_pos))
  have ht_ggg_ratio : Tendsto (fun γ ↦ -g222 γ / g22 γ ^ 2) (𝓝[>] 0) atTop :=
    (show (fun γ ↦ -g222 γ / g22 γ ^ 2) = fun γ ↦ Real.Gamma s *
      (-secondDerivMomentIntegral 0 (s - 1) γ / negDerivMomentIntegral 0 (s - 1) γ ^ 2) by
        ext γ; dsimp [g222, g22]; rw [mul_pow, ← neg_mul]; field_simp [hG_pos.ne']) ▸
      (tendsto_neg_secondDeriv_div_negDeriv_sq_atTop hDs hDs_le).const_mul_atTop hG_pos
  let denTerm : ℝ → ℝ := fun γ ↦ 2 * (g11 γ - g12 γ ^ 2 * (g22 γ)⁻¹) ^ 2
  have ht_den : Tendsto denTerm (𝓝[>] 0) (𝓝 (2 * L11 ^ 2)) :=
    ((by simpa using ht_11.sub ((ht_12.pow 2).mul ht_inv22) :
      Tendsto (fun γ ↦ g11 γ - g12 γ ^ 2 * (g22 γ)⁻¹) (𝓝[>] 0) (𝓝 L11)).pow 2).const_mul 2
  let coef : ℝ → ℝ := fun γ ↦ (g11 γ * g112 γ - g12 γ * g111 γ) / denTerm γ
  let Lcof : ℝ := L11 * L112 - L12 * L111
  have hLcof_pos : 0 < Lcof := by
    rw [show Lcof = s * (s + 1) * Ls * Lsm1 / Real.Gamma s ^ 2 by
      dsimp [Lcof, L11, L112, L12, L111]; ring]; positivity
  have ht_coef : Tendsto coef (𝓝[>] 0) (𝓝 (Lcof / (2 * L11 ^ 2))) :=
    ((ht_11.mul ht_112).sub (ht_12.mul ht_111)).div ht_den (by positivity)
  let rem : ℝ → ℝ := fun γ ↦
    (g11 γ * s ^ 2 + s * g111 γ + (g12 γ * s * g112 γ + g112 γ ^ 2) * (g22 γ)⁻¹) / denTerm γ
  have ht_rem : Tendsto rem (𝓝[>] 0) (𝓝 ((L11 * s ^ 2 + s * L111 + 0) / (2 * L11 ^ 2))) := by
    have hcs : Tendsto (fun _ : ℝ ↦ s) (𝓝[>] 0) (𝓝 s) := tendsto_const_nhds
    have hnum2 : Tendsto (fun γ ↦ (g12 γ * s * g112 γ + g112 γ ^ 2) * (g22 γ)⁻¹) (𝓝[>] 0)
        (𝓝 0) := by simpa using (((ht_12.mul hcs).mul ht_112).add (ht_112.pow 2)).mul ht_inv22
    exact (((ht_11.mul (tendsto_const_nhds : Tendsto (fun _ ↦ s ^ 2) _ _)).add
      (hcs.mul ht_111)).add hnum2).div ht_den (by positivity)
  have ht_R1 : Tendsto (fun γ ↦
      alphaThermodynamicCurvature D sigma 0 1 (Real.exp (-γ)) (wOfPhi 0 γ)) (𝓝[>] 0) atTop := by
    refine ((ht_ggg_ratio.atTop_mul_pos (div_pos hLcof_pos (by positivity)) ht_coef).atTop_add
      ht_rem).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with γ hγ
    have hdom : inPhiDomain 0 γ := Or.inr (Or.inl ⟨rfl, mem_Ioi.mp hγ⟩)
    have hg22_ne : g22 γ ≠ 0 :=
      (mul_pos (inv_pos.mpr hG_pos) (negDerivMomentIntegral_pos (by linarith) hdom)).ne'
    rw [alphaThermodynamicCurvature_def, RiemannianGeometry.janyszekMrugalaFormula_def,
      metricBB_eq_momentIntegral hdom, metricBG_eq_momentIntegral hdom,
      metricGG_eq_negDerivMomentIntegral hdom, metricBBB_eq_momentIntegral hdom,
      metricBBG_eq_momentIntegral hdom, metricBGG_eq_negDerivMomentIntegral hdom,
      metricGGG_eq_secondDerivMomentIntegral hdom]
    simp only [Real.one_rpow, mul_one]
    rw [show -(D / sigma) / Real.Gamma (D / sigma) *
        negDerivMomentIntegral 0 (D / sigma - 1) γ = -s * g22 γ by dsimp [g22, s]; ring]
    change _ = (-(g11 γ * (g112 γ * g222 γ - (-s * g22 γ) * (-s * g22 γ)) -
        g12 γ * (g111 γ * g222 γ - (-s * g22 γ) * g112 γ) +
        g22 γ * (g111 γ * (-s * g22 γ) - g112 γ * g112 γ))) /
      (2 * (g11 γ * g22 γ - g12 γ ^ 2) ^ 2)
    dsimp only [coef, rem, denTerm]; field_simp [hg22_ne]; ring
  exact (ht_R1.const_mul_atTop (Real.rpow_pos_of_pos hbeta s)).congr
    fun γ ↦ (alphaThermodynamicCurvature_beta_scaling hbeta).symm

/-- For the ideal Bose gas ($\alpha = 0$, $1 < D/\sigma \le 3/2$, $\beta > 0$), the thermodynamic
scalar curvature diverges to $+\infty$ as the fugacity approaches the BEC critical point from
below: $z \to 1^-$ (`BPT.tex:335,547`). -/
theorem bose_curvature_tendsto_atTop_z {D sigma beta : ℝ}
    (hDs : 1 < D / sigma) (hDs_le : D / sigma ≤ 3 / 2) (hbeta : 0 < beta) :
    Tendsto (fun z : ℝ ↦
        alphaThermodynamicCurvature D sigma 0 beta z (wOfPhi 0 (-Real.log z)))
      (𝓝[<] 1) atTop := by
  have hc : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.neg
  refine ((bose_curvature_tendsto_atTop_gamma (D := D) (sigma := sigma) hDs hDs_le hbeta).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [eventually_mem_nhdsWithin,
            nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with z hz_lt hz_pos
          rw [mem_Ioi, neg_pos]; exact Real.log_neg hz_pos (mem_Iio.mp hz_lt)))).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with z hz_pos
  dsimp [Function.comp_def]; rw [neg_neg, Real.exp_log hz_pos]

/-! ### Section 8: Negative $\alpha$ (hyperbosonic regime) and critical fugacity $z_c < 1$ -/

/-- Exact critical fugacity $z_c(\alpha) = (2 - 2\alpha)^{\alpha - 1} (-2\alpha)^{-\alpha}$
for hyperbosonic statistics ($\alpha < 0$), at which the lower integration limit $w_0(z)$
reaches the double pole $w = 1 - 2\alpha$ of $g_{\gamma\gamma,\gamma}$ (`BPT.tex:547`). -/
@[expose] noncomputable def hyperbosonicCriticalFugacity (alpha : ℝ) : ℝ :=
  (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)

theorem hyperbosonicCriticalFugacity_def (alpha : ℝ) :
    hyperbosonicCriticalFugacity alpha =
      (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha) :=
  rfl

/-- Positivity of $z_c(\alpha)$ for every $\alpha < 0$. -/
theorem hyperbosonicCriticalFugacity_pos {alpha : ℝ} (halpha : alpha < 0) :
    0 < hyperbosonicCriticalFugacity alpha := by
  rw [hyperbosonicCriticalFugacity_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

/-- Every hyperbosonic system ($\alpha < 0$) exhibits its curvature singularity at a critical
fugacity strictly below the ideal Bose condensation point: $z_c(\alpha) < 1$ (`BPT.tex:547`). -/
theorem hyperbosonicCriticalFugacity_lt_one {alpha : ℝ} (halpha : alpha < 0) :
    hyperbosonicCriticalFugacity alpha < 1 := by
  rw [← Real.log_lt_log_iff (hyperbosonicCriticalFugacity_pos halpha) zero_lt_one, Real.log_one,
    hyperbosonicCriticalFugacity_def]
  have h1 : 0 < 2 - 2 * alpha := by linarith
  have h2 : 0 < -2 * alpha := by linarith
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2]
  set t : ℝ := -alpha
  have ht : 0 < t := by linarith
  rw [show 2 - 2 * alpha = 2 * (1 + t) by dsimp [t]; ring,
    show -2 * alpha = 2 * t by dsimp [t]; ring, show alpha - 1 = -(1 + t) by dsimp [t]; ring,
    Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) ht.ne']
  have hmul_pos := mul_pos ht (sub_pos.mpr (Real.log_lt_log ht (by linarith : t < 1 + t)))
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.log_pos (by linarith : 1 < 1 + t)]

/-- At $z = z_c(\alpha)$ ($\alpha < 0$), the lower integration limit $w_0 = 1 - 2\alpha > 1$
satisfies `isLowerLimitW0` and hits the double pole $(w + 2\alpha - 1)^{-2}$ of
$g_{\gamma\gamma,\gamma}$ (`BPT.tex:380,547`). -/
theorem hyperbosonic_pole_at_criticalFugacity {alpha beta : ℝ}
    (halpha : alpha < 0) (hbeta : 0 < beta) :
    let w0 : ℝ := 1 - 2 * alpha
    let mu : ℝ := beta⁻¹ * Real.log (hyperbosonicCriticalFugacity alpha)
    1 < w0 ∧
      isLowerLimitW0 alpha beta mu w0 ∧
      w0 + 2 * alpha - 1 = 0 := by
  dsimp only; refine ⟨by linarith, ?_, by ring⟩
  rw [isLowerLimitW0_def, hyperbosonicCriticalFugacity_def]
  have h1 : 0 < 2 - 2 * alpha := by linarith
  have h2 : 0 < -2 * alpha := by linarith
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2,
    show 1 - 2 * alpha + 1 = 2 - 2 * alpha by ring, show 1 - 2 * alpha - 1 = -2 * alpha by ring]
  field_simp [hbeta.ne']; ring

/-- Conversely, for every $\alpha > 0$ and any $\gamma \in \mathrm{inPhiDomain}(\alpha)$,
the denominator factor $w + 2\alpha - 1$ stays strictly positive throughout the entire
integration interval $[w(\alpha, \gamma), \infty)$, explaining why no analogous curvature
singularity occurs for $\alpha > 0$ (`BPT.tex:547`). -/
theorem positive_alpha_no_interior_pole {alpha gamma : ℝ}
    (halpha : 0 < alpha) (hgamma : inPhiDomain alpha gamma) :
    ∀ w : ℝ, wOfPhi alpha gamma ≤ w → 0 < w + 2 * alpha - 1 := fun w hw ↦ by
  linarith [wOfPhi_one_lt halpha.ne' hgamma]

/-- Unconditional non-degenerate joint witness instantiating Sections 7 and 8 at a genuine
crossover root $z^*$ (`R = 0`): `crossoverTempRatio_of_crossoverFugacity`,
`particleNumberW_eq_thermal_fAlpha`, `hyperbosonicCriticalFugacity_pos`,
`hyperbosonicCriticalFugacity_lt_one`, `hyperbosonic_pole_at_criticalFugacity`, and
`positive_alpha_no_interior_pole`. -/
theorem crossoverAndHyperbosonic_nonvacuity_witness :
    ∃ (L m h kBT N V zStar fStar alphaPos gammaPos alphaNeg beta : ℝ),
      0 < L ∧ 0 < m ∧ 0 < h ∧ 0 < kBT ∧ 0 < N ∧ 0 < V ∧ 0 < zStar ∧ 0 < fStar ∧
      0 < alphaPos ∧ alphaPos < 1 / 2 ∧ inPhiDomain alphaPos gammaPos ∧
      alphaNeg < 0 ∧ 0 < beta ∧
      alphaThermodynamicCurvature 3 2 alphaPos kBT⁻¹ zStar (wOfPhi alphaPos (-Real.log zStar)) = 0 ∧
      fStar = fAlpha 3 2 alphaPos zStar (wOfPhi alphaPos (-Real.log zStar)) ∧
      particleNumberW 3 2 (dosConstant L (1 / (2 * m)) 2 h) alphaPos kBT⁻¹ zStar
          (wOfPhi alphaPos (-Real.log zStar)) =
        L ^ 3 * (2 * Real.pi * m * kBT / h ^ 2) ^ ((3 : ℝ) / 2) * fStar ∧
      crossoverTemp N V m h fStar / becCriticalTemp N V m h =
        ((riemannZeta (3 / 2)).re / fStar) ^ ((2 : ℝ) / 3) ∧
      0 < hyperbosonicCriticalFugacity alphaNeg ∧
      hyperbosonicCriticalFugacity alphaNeg < 1 ∧
      isLowerLimitW0 alphaNeg beta
        (beta⁻¹ * Real.log (hyperbosonicCriticalFugacity alphaNeg)) (1 - 2 * alphaNeg) ∧
      0 < wOfPhi alphaPos gammaPos + 2 * alphaPos - 1 := by
  obtain ⟨zStar, hzStar, hcurv, hf_pos, hratio⟩ :=
    crossoverTempRatio_of_crossoverFugacity (N := 10) (V := 8) (m := 1 / 2) (h := 1)
      (beta := (1 : ℝ)⁻¹) (alpha := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hdom : inPhiDomain (1 / 4) (-Real.log zStar) := Or.inl ⟨by norm_num, by norm_num⟩
  refine ⟨2, 1 / 2, 1, 1, 10, 8, zStar,
    fAlpha 3 2 (1 / 4) zStar (wOfPhi (1 / 4) (-Real.log zStar)),
    1 / 4, -Real.log zStar, -1 / 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hzStar, hf_pos,
    by norm_num, by norm_num, hdom, by norm_num, by norm_num,
    hcurv, rfl,
    particleNumberW_eq_thermal_fAlpha (by norm_num) (by norm_num) (by norm_num),
    hratio,
    hyperbosonicCriticalFugacity_pos (by norm_num),
    hyperbosonicCriticalFugacity_lt_one (by norm_num),
    (hyperbosonic_pole_at_criticalFugacity (by norm_num) (by norm_num)).2.1,
    positive_alpha_no_interior_pole (by norm_num) hdom
      (wOfPhi (1 / 4) (-Real.log zStar)) le_rfl⟩

end Papers.arxiv_2511_02546
