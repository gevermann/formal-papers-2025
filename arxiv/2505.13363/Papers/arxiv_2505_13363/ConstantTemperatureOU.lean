module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13363.PiecewiseConstantOU

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Heterogeneous Ornstein–Uhlenbeck Process with Constant Temperature

Formalizes Section 5 (`adrian_ou.tex`, lines 500–628,
Eqs. (26)–(34)) and Appendix A(ii) (lines 789–803) of `arXiv:2505.13363v1`.

## Main declarations

- `constTempCorrelationTime`: position-dependent correlation time $\tau(x) = k_B T / (k D(x))$
  enforcing the fluctuation–dissipation relation at constant temperature $T$ (Eq. (26)).
- `constTempFokkerPlanckFlux`, `constTempGeneralStationaryPdf`,
  `constTempGeneralStationaryPdf_zero_flux`: constant-temperature $\alpha$-Fokker–Planck flux
  (with corrected prefactor $D^\alpha(x)$ in Eq. (28)) and exact zero-flux verification for the
  general stationary density $p^{\mathrm{T}}_{\mathrm{st}}(x) = \mathcal{M} D(x)^{\alpha - 1}
  \exp(-k x^2 / (2 k_B T))$ (Eq. (29)).
- `negHalfLineProbConstTemp`, `constTempPiecewiseStationaryPdf`,
  `constTempPiecewiseStationaryPdf_hanggiKlimontovich`: stationary negative half-line weight
  $\eta(\alpha) = [1 + (D_- / D_+)^{1 - \alpha}]^{-1}$ (Eq. (31)), two-piece stationary PDF
  (Eq. (30)), and collapse to the homogeneous Boltzmann–Gaussian distribution at $\alpha = 1$
  (Eq. (32)).
- `constTempTimeScale`, `constTempTimeWeight`, `constTempTimePdf`: time-dependent half-line
  weight $\eta(\alpha, t)$ (Eq. (34)) and two-piece Gaussian distribution
  $p^{\mathrm{T}}_{x_0=0}(x,t)$ (Eq. (33)), with interface jump condition (Appendix A(ii),
  Eq. (A.15)), short-time limit $\lim_{t \to 0^+} \eta(\alpha, t) = \beta(\alpha)$, long-time
  convergence to $p^{\mathrm{T}}_{\mathrm{st}}(x)$, and exact Fokker–Planck PDE residual analysis.

## Source correspondence

- `adrian_ou.tex` Section 5 (lines 500–628), Eqs. (26)–(34).
- `adrian_ou.tex` Appendix A(ii) (lines 789–803), Eq. (A.15).

## Formalization notes

- Eq. (28) (line 519) prints $D(x)$ instead of $D^\alpha(x)$ before
  $\partial_x[D^{1-\alpha}(x) p(x,t)]$; `constTempFokkerPlanckFlux` uses $D^\alpha(x)$ so that
  Eq. (29) has zero stationary flux.
- Eq. (33) (lines 585–602) claims $p^{\mathrm{T}}_{x_0=0}(x,t)$ solves
  the constant-temperature Fokker–Planck PDE for all $t > 0$;
  `constTempTimePdf_fokkerPlanck_residual_neg` and `constTempTimePdf_fokkerPlanck_residual_pos`
  prove the exact non-zero PDE residual proportional to $\dot{\eta}(\alpha, t) \ne 0$ whenever
  $D_- \ne D_+$.
- Appendix A(ii) (lines 792 and 796) prints $\beta(\alpha)$ instead of $\eta(\alpha, t)$ in
  $p(0_\pm, t)$; `constTempTimePdf_interface_jump` uses $\eta(\alpha, t)$ from Eq. (33).
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory ProbabilityTheory Real Set Filter Topology

/-- Position-dependent correlation time $\tau(x) = k_B T / (k D(x))$ enforcing the
fluctuation–dissipation relation at constant temperature $T$ (Eq. (26)). -/
noncomputable def constTempCorrelationTime (D : ℝ → ℝ) (k kBT x : ℝ) : ℝ :=
  kBT / (k * D x)

lemma constTempCorrelationTime_def (D : ℝ → ℝ) (k kBT : ℝ) :
    constTempCorrelationTime D k kBT = fun x ↦ kBT / (k * D x) := rfl

lemma constTempCorrelationTime_apply (D : ℝ → ℝ) (k kBT x : ℝ) :
    constTempCorrelationTime D k kBT x = kBT / (k * D x) := rfl

/-- Constant-temperature $\alpha$-Fokker–Planck flux (repaired Eq. (28)):
$$\mathcal{J}^{\mathrm{T}}(x) = -\frac{k x D(x)}{k_B T} p(x) -
D(x)^\alpha \frac{d}{dx}\left[D(x)^{1-\alpha} p(x)\right].$$ -/
noncomputable def constTempFokkerPlanckFlux (D : ℝ → ℝ) (k kBT α : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(k * x * D x / kBT) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x

lemma constTempFokkerPlanckFlux_def (D : ℝ → ℝ) (k kBT α : ℝ) (p : ℝ → ℝ) :
    constTempFokkerPlanckFlux D k kBT α p = fun x ↦
      -(k * x * D x / kBT) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x := rfl

lemma constTempFokkerPlanckFlux_apply (D : ℝ → ℝ) (k kBT α : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    constTempFokkerPlanckFlux D k kBT α p x =
      -(k * x * D x / kBT) * p x - (D x) ^ α * deriv (fun y ↦ (D y) ^ (1 - α) * p y) x := rfl

/-- General stationary PDF $p^{\mathrm{T}}_{\mathrm{st}}(x) = \mathcal{M} D(x)^{\alpha - 1}
\exp(-k x^2 / (2 k_B T))$ for the constant-temperature heterogeneous OU process (Eq. (29)). -/
noncomputable def constTempGeneralStationaryPdf (D : ℝ → ℝ) (k kBT α M x : ℝ) : ℝ :=
  M * (D x) ^ (α - 1) * Real.exp (-(k * x ^ 2) / (2 * kBT))

lemma constTempGeneralStationaryPdf_def (D : ℝ → ℝ) (k kBT α M : ℝ) :
    constTempGeneralStationaryPdf D k kBT α M = fun x ↦
      M * (D x) ^ (α - 1) * Real.exp (-(k * x ^ 2) / (2 * kBT)) := rfl

lemma constTempGeneralStationaryPdf_apply (D : ℝ → ℝ) (k kBT α M x : ℝ) :
    constTempGeneralStationaryPdf D k kBT α M x =
      M * (D x) ^ (α - 1) * Real.exp (-(k * x ^ 2) / (2 * kBT)) := rfl

/-- Zero-flux stationarity of `constTempGeneralStationaryPdf` under the constant-temperature
$\alpha$-Fokker–Planck operator for any positive diffusivity landscape $D$ (Eqs. (28)–(29)). -/
theorem constTempGeneralStationaryPdf_zero_flux {D : ℝ → ℝ} (hD : ∀ y, 0 < D y)
    (k : ℝ) {kBT : ℝ} (hkBT : kBT ≠ 0) (α M x : ℝ) :
    constTempFokkerPlanckFlux D k kBT α (constTempGeneralStationaryPdf D k kBT α M) x = 0 := by
  have hprod_eq : (fun y ↦ (D y) ^ (1 - α) * constTempGeneralStationaryPdf D k kBT α M y) =
      fun y ↦ M * Real.exp (-(k * y ^ 2) / (2 * kBT)) := by
    ext y
    rw [constTempGeneralStationaryPdf_apply]
    have hpow : (D y) ^ (1 - α) * (D y) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add (hD y)]
      have hexp : (1 - α) + (α - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc
      (D y) ^ (1 - α) * (M * (D y) ^ (α - 1) * Real.exp (-(k * y ^ 2) / (2 * kBT)))
        = M * ((D y) ^ (1 - α) * (D y) ^ (α - 1)) * Real.exp (-(k * y ^ 2) / (2 * kBT)) := by ring
      _ = M * Real.exp (-(k * y ^ 2) / (2 * kBT)) := by rw [hpow, mul_one]
  have hd_arg : HasDerivAt (fun y ↦ -(k * y ^ 2) / (2 * kBT)) (-(k * x / kBT)) x := by
    have hd := ((hasDerivAt_pow 2 x).const_mul (-k)).div_const (2 * kBT)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring) |>.congr_deriv ?_
    norm_num
    field_simp [hkBT]
  have hd_prod : HasDerivAt (fun y ↦ M * Real.exp (-(k * y ^ 2) / (2 * kBT)))
      (M * (Real.exp (-(k * x ^ 2) / (2 * kBT)) * (-(k * x / kBT)))) x :=
    hd_arg.exp.const_mul M
  rw [constTempFokkerPlanckFlux_apply, hprod_eq, hd_prod.deriv,
    constTempGeneralStationaryPdf_apply]
  have hDx_pow : D x * (D x) ^ (α - 1) = (D x) ^ α := by
    nth_rw 1 [← Real.rpow_one (D x)]
    rw [← Real.rpow_add (hD x)]
    congr 1
    ring
  calc
    -(k * x * D x / kBT) * (M * (D x) ^ (α - 1) * Real.exp (-(k * x ^ 2) / (2 * kBT))) -
        (D x) ^ α * (M * (Real.exp (-(k * x ^ 2) / (2 * kBT)) * (-(k * x / kBT))))
      = -(k * x / kBT) * (D x * (D x) ^ (α - 1)) * M * Real.exp (-(k * x ^ 2) / (2 * kBT)) +
          (k * x / kBT) * (D x) ^ α * M * Real.exp (-(k * x ^ 2) / (2 * kBT)) := by ring
    _ = 0 := by
        rw [hDx_pow]
        ring

/-- Stationary negative half-line probability $\eta(\alpha) = [1 + (D_- / D_+)^{1 - \alpha}]^{-1}$
for the constant-temperature piecewise-constant heterogeneous OU process (Eq. (31)). -/
noncomputable def negHalfLineProbConstTemp (DMinus DPlus α : ℝ) : ℝ :=
  (1 + (DMinus / DPlus) ^ (1 - α))⁻¹

lemma negHalfLineProbConstTemp_def (DMinus DPlus : ℝ) :
    negHalfLineProbConstTemp DMinus DPlus =
      fun α ↦ (1 + (DMinus / DPlus) ^ (1 - α))⁻¹ := rfl

lemma negHalfLineProbConstTemp_apply (DMinus DPlus α : ℝ) :
    negHalfLineProbConstTemp DMinus DPlus α =
      (1 + (DMinus / DPlus) ^ (1 - α))⁻¹ := rfl

/-- Bounds $0 < \eta(\alpha) < 1$ for $D_- > 0$ and $D_+ > 0$. -/
theorem negHalfLineProbConstTemp_mem_Ioo {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (α : ℝ) :
    negHalfLineProbConstTemp DMinus DPlus α ∈ Ioo (0 : ℝ) 1 := by
  have hr : 0 < (DMinus / DPlus) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  rw [mem_Ioo, negHalfLineProbConstTemp_apply]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Complementary stationary probability $1 - \eta(\alpha)$ on $x \ge 0$. -/
theorem one_sub_negHalfLineProbConstTemp {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (α : ℝ) :
    1 - negHalfLineProbConstTemp DMinus DPlus α =
      (DMinus / DPlus) ^ (1 - α) * negHalfLineProbConstTemp DMinus DPlus α := by
  have hr : 0 < (DMinus / DPlus) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hne : 1 + (DMinus / DPlus) ^ (1 - α) ≠ 0 := by linarith
  rw [negHalfLineProbConstTemp_apply]
  field_simp [hne]
  ring

/-- In the Hänggi–Klimontovich interpretation ($\alpha = 1$), $\eta(1) = 1 / 2$ (Section 5). -/
@[simp]
theorem negHalfLineProbConstTemp_hanggiKlimontovich (DMinus DPlus : ℝ) :
    negHalfLineProbConstTemp DMinus DPlus 1 = 1 / 2 := by
  rw [negHalfLineProbConstTemp_apply, sub_self, Real.rpow_zero]
  norm_num

/-- Stationary PDF $p^{\mathrm{T}}_{\mathrm{st}}(x)$ for the constant-temperature piecewise
heterogeneous OU process (Eq. (30)). -/
noncomputable def constTempPiecewiseStationaryPdf (DMinus DPlus k kBT α x : ℝ) : ℝ :=
  if x < 0 then
    (2 * negHalfLineProbConstTemp DMinus DPlus α / Real.sqrt (2 * Real.pi * (kBT / k))) *
      Real.exp (-(k * x ^ 2) / (2 * kBT))
  else
    (2 * (1 - negHalfLineProbConstTemp DMinus DPlus α) / Real.sqrt (2 * Real.pi * (kBT / k))) *
      Real.exp (-(k * x ^ 2) / (2 * kBT))

lemma constTempPiecewiseStationaryPdf_def (DMinus DPlus k kBT α : ℝ) :
    constTempPiecewiseStationaryPdf DMinus DPlus k kBT α = fun x ↦
      if x < 0 then
        (2 * negHalfLineProbConstTemp DMinus DPlus α / Real.sqrt (2 * Real.pi * (kBT / k))) *
          Real.exp (-(k * x ^ 2) / (2 * kBT))
      else
        (2 * (1 - negHalfLineProbConstTemp DMinus DPlus α) /
            Real.sqrt (2 * Real.pi * (kBT / k))) *
          Real.exp (-(k * x ^ 2) / (2 * kBT)) := rfl

@[simp]
lemma constTempPiecewiseStationaryPdf_of_neg {DMinus DPlus k kBT α x : ℝ} (hx : x < 0) :
    constTempPiecewiseStationaryPdf DMinus DPlus k kBT α x =
      (2 * negHalfLineProbConstTemp DMinus DPlus α / Real.sqrt (2 * Real.pi * (kBT / k))) *
        Real.exp (-(k * x ^ 2) / (2 * kBT)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma constTempPiecewiseStationaryPdf_of_nonneg {DMinus DPlus k kBT α x : ℝ} (hx : 0 ≤ x) :
    constTempPiecewiseStationaryPdf DMinus DPlus k kBT α x =
      (2 * (1 - negHalfLineProbConstTemp DMinus DPlus α) / Real.sqrt (2 * Real.pi * (kBT / k))) *
        Real.exp (-(k * x ^ 2) / (2 * kBT)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Boltzmann Gaussian collapse in the Hänggi–Klimontovich interpretation ($\alpha = 1$,
Eq. (32)): despite the piecewise discontinuity in $D(x)$,
$p^{\mathrm{T}}_{\mathrm{st}}(x)$ coincides everywhere with the homogeneous equilibrium Boltzmann
distribution $\sqrt{k / (2\pi k_B T)} \exp(-k x^2 / (2 k_B T))$. -/
theorem constTempPiecewiseStationaryPdf_hanggiKlimontovich {DMinus DPlus k kBT : ℝ}
    (hk : 0 < k) (hkBT : 0 < kBT) (x : ℝ) :
    constTempPiecewiseStationaryPdf DMinus DPlus k kBT 1 x =
      Real.sqrt (k / (2 * Real.pi * kBT)) * Real.exp (-(k * x ^ 2) / (2 * kBT)) := by
  have hsqrt1 : Real.sqrt (2 * Real.pi * (kBT / k)) =
      Real.sqrt (2 * Real.pi * kBT) / Real.sqrt k := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  have hsqrt_eq : 1 / Real.sqrt (2 * Real.pi * (kBT / k)) =
      Real.sqrt (k / (2 * Real.pi * kBT)) := by
    rw [hsqrt1, Real.sqrt_div hk.le (2 * Real.pi * kBT)]
    have hk_ne : Real.sqrt k ≠ 0 := Real.sqrt_ne_zero'.mpr hk
    have hden_ne : Real.sqrt (2 * Real.pi * kBT) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hk_ne, hden_ne]
  by_cases hx : x < 0
  · rw [constTempPiecewiseStationaryPdf_of_neg hx, negHalfLineProbConstTemp_hanggiKlimontovich]
    have h2 : 2 * ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi * (kBT / k)) =
        Real.sqrt (k / (2 * Real.pi * kBT)) := by
      calc
        2 * ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi * (kBT / k))
          = 1 / Real.sqrt (2 * Real.pi * (kBT / k)) := by ring
        _ = Real.sqrt (k / (2 * Real.pi * kBT)) := hsqrt_eq
    rw [h2]
  · rw [constTempPiecewiseStationaryPdf_of_nonneg (not_lt.mp hx),
      negHalfLineProbConstTemp_hanggiKlimontovich]
    have h2 : 2 * (1 - (1 : ℝ) / 2) / Real.sqrt (2 * Real.pi * (kBT / k)) =
        Real.sqrt (k / (2 * Real.pi * kBT)) := by
      calc
        2 * (1 - (1 : ℝ) / 2) / Real.sqrt (2 * Real.pi * (kBT / k))
          = 1 / Real.sqrt (2 * Real.pi * (kBT / k)) := by ring
        _ = Real.sqrt (k / (2 * Real.pi * kBT)) := hsqrt_eq
    rw [h2]

/-- Dimensionless relaxation factors $S_\pm(t) = 1 - \exp(-2 D_\pm t / (D^* \tau^*))$ for the
constant-temperature heterogeneous OU process (Section 5, line 602). -/
noncomputable def constTempTimeScale (D DStarTauStar t : ℝ) : ℝ :=
  1 - Real.exp (-2 * D * t / DStarTauStar)

lemma constTempTimeScale_def (D DStarTauStar : ℝ) :
    constTempTimeScale D DStarTauStar = fun t ↦ 1 - Real.exp (-2 * D * t / DStarTauStar) := rfl

lemma constTempTimeScale_apply (D DStarTauStar t : ℝ) :
    constTempTimeScale D DStarTauStar t = 1 - Real.exp (-2 * D * t / DStarTauStar) := rfl

/-- Positivity of $S_\pm(t)$ when $D > 0$, $D^*\tau^* > 0$, and $t > 0$. -/
theorem constTempTimeScale_pos {D DStarTauStar t : ℝ} (hD : 0 < D) (hDT : 0 < DStarTauStar)
    (ht : 0 < t) :
    0 < constTempTimeScale D DStarTauStar t := by
  rw [constTempTimeScale_apply, sub_pos, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by nlinarith) hDT

/-- Derivative of $S_\pm(t)$ with respect to $t$. -/
theorem hasDerivAt_constTempTimeScale (D DStarTauStar t : ℝ) :
    HasDerivAt (constTempTimeScale D DStarTauStar)
      ((2 * D / DStarTauStar) * Real.exp (-2 * D * t / DStarTauStar)) t := by
  have h1 : HasDerivAt (fun s ↦ -2 * D * s / DStarTauStar) (-2 * D / DStarTauStar) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (-2 * D / DStarTauStar) * s) (-2 * D / DStarTauStar) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * D / DStarTauStar)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    ring
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub h1.exp
  refine hsub.congr_deriv ?_
  ring

/-- Long-time convergence $S_\pm(t) \to 1$ as $t \to \infty$ for $D > 0$ and $D^*\tau^* > 0$. -/
theorem tendsto_constTempTimeScale_atTop {D DStarTauStar : ℝ} (hD : 0 < D)
    (hDT : 0 < DStarTauStar) :
    Tendsto (constTempTimeScale D DStarTauStar) atTop (𝓝 1) := by
  have hlin : Tendsto (fun t ↦ (-2 * D / DStarTauStar) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by linarith) hDT) tendsto_id
  have hexp : Tendsto (fun t ↦ Real.exp (-2 * D * t / DStarTauStar)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp hlin
    refine h.congr fun t ↦ ?_
    dsimp [Function.comp]
    ring_nf
  rw [constTempTimeScale_def]
  simpa using tendsto_const_nhds.sub hexp

/-- Time-dependent negative half-line weight $\eta(\alpha, t)$ (Eq. (34)):
$$\eta(\alpha, t) = \left\{ 1 + \left(\frac{D_-}{D_+}\right)^{1-\alpha}
\left[\frac{S_-(t)}{S_+(t)}\right]^{-1/2} \right\}^{-1}.$$ -/
noncomputable def constTempTimeWeight (DMinus DPlus DStarTauStar α t : ℝ) : ℝ :=
  (1 + (DMinus / DPlus) ^ (1 - α) *
    (constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)))⁻¹

lemma constTempTimeWeight_def (DMinus DPlus DStarTauStar α : ℝ) :
    constTempTimeWeight DMinus DPlus DStarTauStar α = fun t ↦
      (1 + (DMinus / DPlus) ^ (1 - α) *
        (constTempTimeScale DMinus DStarTauStar t /
          constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)))⁻¹ := rfl

lemma constTempTimeWeight_apply (DMinus DPlus DStarTauStar α t : ℝ) :
    constTempTimeWeight DMinus DPlus DStarTauStar α t =
      (1 + (DMinus / DPlus) ^ (1 - α) *
        (constTempTimeScale DMinus DStarTauStar t /
          constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)))⁻¹ := rfl

/-- Bounds $0 < \eta(\alpha, t) < 1$ for $D_\pm > 0, D^*\tau^* > 0, t > 0$. -/
theorem constTempTimeWeight_mem_Ioo {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    constTempTimeWeight DMinus DPlus DStarTauStar α t ∈ Ioo (0 : ℝ) 1 := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  have hr1 : 0 < (DMinus / DPlus) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hr2 : 0 < (constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hSm hSp) _
  have hprod : 0 < (DMinus / DPlus) ^ (1 - α) *
      (constTempTimeScale DMinus DStarTauStar t /
        constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) := mul_pos hr1 hr2
  rw [mem_Ioo, constTempTimeWeight_apply]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Complementary time-dependent weight $1 - \eta(\alpha, t)$ on $x \ge 0$. -/
theorem one_sub_constTempTimeWeight {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    1 - constTempTimeWeight DMinus DPlus DStarTauStar α t =
      (DMinus / DPlus) ^ (1 - α) *
        (constTempTimeScale DMinus DStarTauStar t /
          constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) *
        constTempTimeWeight DMinus DPlus DStarTauStar α t := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  have hr1 : 0 < (DMinus / DPlus) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hr2 : 0 < (constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hSm hSp) _
  have hne : 1 + (DMinus / DPlus) ^ (1 - α) *
      (constTempTimeScale DMinus DStarTauStar t /
        constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  rw [constTempTimeWeight_apply]
  field_simp [hne]
  ring

/-- Time-dependent two-piece Gaussian distribution $p^{\mathrm{T}}_{x_0=0}(x,t)$ for the
constant-temperature piecewise-constant heterogeneous OU process
(Eq. (33)). -/
noncomputable def constTempTimePdf (DMinus DPlus DStarTauStar α t x : ℝ) : ℝ :=
  if x < 0 then
    (2 * constTempTimeWeight DMinus DPlus DStarTauStar α t /
        Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DMinus DStarTauStar t)) *
      Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DMinus DStarTauStar t))
  else
    (2 * (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t) /
        Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) *
      Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DPlus DStarTauStar t))

lemma constTempTimePdf_def (DMinus DPlus DStarTauStar α t : ℝ) :
    constTempTimePdf DMinus DPlus DStarTauStar α t = fun x ↦
      if x < 0 then
        (2 * constTempTimeWeight DMinus DPlus DStarTauStar α t /
            Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DMinus DStarTauStar t)) *
          Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DMinus DStarTauStar t))
      else
        (2 * (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t) /
            Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) *
          Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) := rfl

@[simp]
lemma constTempTimePdf_of_neg {DMinus DPlus DStarTauStar α t x : ℝ} (hx : x < 0) :
    constTempTimePdf DMinus DPlus DStarTauStar α t x =
      (2 * constTempTimeWeight DMinus DPlus DStarTauStar α t /
          Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DMinus DStarTauStar t)) *
        Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DMinus DStarTauStar t)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma constTempTimePdf_of_nonneg {DMinus DPlus DStarTauStar α t x : ℝ} (hx : 0 ≤ x) :
    constTempTimePdf DMinus DPlus DStarTauStar α t x =
      (2 * (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t) /
          Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) *
        Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Interface jump condition $D_+^{1-\alpha} p^{\mathrm{T}}_{x_0=0}(0_+, t) =
D_-^{1-\alpha} p^{\mathrm{T}}_{x_0=0}(0_-, t)$ for all $t > 0$ (Appendix A(ii), Eq. (A.15)). -/
theorem constTempTimePdf_interface_jump {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    DPlus ^ (1 - α) * (2 * (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t) /
        Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DPlus DStarTauStar t)) =
      DMinus ^ (1 - α) * (2 * constTempTimeWeight DMinus DPlus DStarTauStar α t /
        Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DMinus DStarTauStar t)) := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  rw [one_sub_constTempTimeWeight hDm hDp hDT ht α, Real.div_rpow hDm.le hDp.le,
    Real.rpow_neg (div_nonneg hSm.le hSp.le), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hSm.le, inv_div]
  have hsqrt_p : Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DPlus DStarTauStar t) =
      Real.sqrt (2 * Real.pi * DStarTauStar) *
        Real.sqrt (constTempTimeScale DPlus DStarTauStar t) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt_m : Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale DMinus DStarTauStar t) =
      Real.sqrt (2 * Real.pi * DStarTauStar) *
        Real.sqrt (constTempTimeScale DMinus DStarTauStar t) :=
    Real.sqrt_mul (by positivity) _
  rw [hsqrt_p, hsqrt_m]
  have hDp_pow_ne : DPlus ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hDp _).ne'
  have hSp_s_ne : Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hSp
  have hSm_s_ne : Real.sqrt (constTempTimeScale DMinus DStarTauStar t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hSm
  have hDT_s_ne : Real.sqrt (2 * Real.pi * DStarTauStar) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hDp_pow_ne, hSp_s_ne, hSm_s_ne, hDT_s_ne]

/-- Long-time convergence $\lim_{t \to \infty} \eta(\alpha, t) = \eta(\alpha)$ (Eqs. (31), (34)). -/
theorem tendsto_constTempTimeWeight_atTop {DMinus DPlus DStarTauStar : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (α : ℝ) :
    Tendsto (constTempTimeWeight DMinus DPlus DStarTauStar α) atTop
      (𝓝 (negHalfLineProbConstTemp DMinus DPlus α)) := by
  have hSm := tendsto_constTempTimeScale_atTop hDm hDT
  have hSp := tendsto_constTempTimeScale_atTop hDp hDT
  have hdiv : Tendsto (fun t ↦ constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) atTop (𝓝 (1 / 1)) :=
    hSm.div hSp one_ne_zero
  rw [div_one] at hdiv
  have hrpow : Tendsto (fun t ↦ (constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 ((1 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    hdiv.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  have hmul : Tendsto (fun t ↦ 1 + (DMinus / DPlus) ^ (1 - α) *
      (constTempTimeScale DMinus DStarTauStar t /
        constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 (1 + (DMinus / DPlus) ^ (1 - α) * 1)) :=
    tendsto_const_nhds.add (hrpow.const_mul _)
  rw [mul_one] at hmul
  have hr_pos : 0 < (DMinus / DPlus) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  rw [constTempTimeWeight_def, negHalfLineProbConstTemp_apply]
  exact hmul.inv₀ (by linarith)

/-- Short-time limit $\lim_{t \to 0^+} \eta(\alpha, t) = \beta(\alpha)$, connecting the short-time
constant-temperature distribution to the zero-potential Brownian distribution Eq. (19)
(Section 5, line 579). -/
theorem tendsto_constTempTimeWeight_zero {DMinus DPlus DStarTauStar : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (α : ℝ) :
    Tendsto (constTempTimeWeight DMinus DPlus DStarTauStar α) (𝓝[>] 0)
      (𝓝 (negHalfLineProbConstTau DMinus DPlus α)) := by
  have hderiv : ∀ {D : ℝ}, 0 < D →
      HasDerivAt (constTempTimeScale D DStarTauStar) (2 * D / DStarTauStar) 0 := by
    intro D _
    have h1 : HasDerivAt (fun t ↦ -2 * D * t / DStarTauStar) (-2 * D / DStarTauStar) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (-2 * D / DStarTauStar) * t) (-2 * D / DStarTauStar) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * D / DStarTauStar)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
    refine hsub.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hsub_set : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ) := fun _ h ↦ ne_of_gt h
  have hm_slope := (hasDerivAt_iff_tendsto_slope.mp (hderiv hDm)).mono_left
    (nhdsWithin_mono _ hsub_set)
  have hp_slope := (hasDerivAt_iff_tendsto_slope.mp (hderiv hDp)).mono_left
    (nhdsWithin_mono _ hsub_set)
  have hdiv_slope := hm_slope.div hp_slope (div_ne_zero (by positivity) hDT.ne')
  have hratio : Tendsto (fun t ↦ constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) (𝓝[>] 0)
      (𝓝 ((2 * DMinus / DStarTauStar) / (2 * DPlus / DStarTauStar))) := by
    refine hdiv_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.div_apply, slope_def_field, constTempTimeScale_apply, mul_zero, zero_div,
      Real.exp_zero, sub_self, sub_zero]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  have hratio_simp : (2 * DMinus / DStarTauStar) / (2 * DPlus / DStarTauStar) = DMinus / DPlus := by
    field_simp [hDT.ne']
  rw [hratio_simp] at hratio
  have hrpow : Tendsto (fun t ↦ (constTempTimeScale DMinus DStarTauStar t /
      constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 ((DMinus / DPlus) ^ (-(1 / 2 : ℝ)))) :=
    hratio.rpow_const (Or.inl (div_pos hDm hDp).ne')
  have hmul : Tendsto (fun t ↦ 1 + (DMinus / DPlus) ^ (1 - α) *
      (constTempTimeScale DMinus DStarTauStar t /
        constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (1 + (DMinus / DPlus) ^ (1 - α) * (DMinus / DPlus) ^ (-(1 / 2 : ℝ)))) :=
    tendsto_const_nhds.add (hrpow.const_mul _)
  have hpow_comb : (DMinus / DPlus) ^ (1 - α) * (DMinus / DPlus) ^ (-(1 / 2 : ℝ)) =
      (DMinus / DPlus) ^ (1 / 2 - α) := by
    rw [← Real.rpow_add (div_pos hDm hDp)]
    congr 1
    ring
  rw [hpow_comb] at hmul
  have hr_pos : 0 < (DMinus / DPlus) ^ (1 / 2 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  rw [constTempTimeWeight_def, negHalfLineProbConstTau_apply]
  exact hmul.inv₀ (by linarith)

/-! ### Exact Fokker–Planck PDE Residual of `constTempTimePdf` (Eqs. (28), (32)–(33)) -/

private lemma constTempBranch_eq_homogeneousOUPdf {D DStarTauStar t x : ℝ} (hD : 0 < D) :
    (1 / Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale D DStarTauStar t)) *
        Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale D DStarTauStar t)) =
      homogeneousOUPdf D (DStarTauStar / D) t x := by
  have hD0 : D ≠ 0 := hD.ne'
  have h2pi : 2 * Real.pi * D * (DStarTauStar / D) = 2 * Real.pi * DStarTauStar := by
    field_simp [hD0]
  have h2D : 2 * D * (DStarTauStar / D) = 2 * DStarTauStar := by
    field_simp [hD0]
  have hS_eq : ouTimeScale (DStarTauStar / D) t = constTempTimeScale D DStarTauStar t := by
    rw [ouTimeScale_apply, constTempTimeScale_apply]
    congr 2
    field_simp [hD0]
  rw [homogeneousOUPdf_apply, h2pi, h2D, hS_eq]

/-- Differentiability of $t \mapsto \eta(\alpha, t)$ at every $t > 0$. -/
theorem differentiableAt_constTempTimeWeight {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    DifferentiableAt ℝ (constTempTimeWeight DMinus DPlus DStarTauStar α) t := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  have hSm_diff : DifferentiableAt ℝ (constTempTimeScale DMinus DStarTauStar) t :=
    (hasDerivAt_constTempTimeScale DMinus DStarTauStar t).differentiableAt
  have hSp_diff : DifferentiableAt ℝ (constTempTimeScale DPlus DStarTauStar) t :=
    (hasDerivAt_constTempTimeScale DPlus DStarTauStar t).differentiableAt
  have hdiv_diff : DifferentiableAt ℝ
      (fun s ↦ constTempTimeScale DMinus DStarTauStar s / constTempTimeScale DPlus DStarTauStar s)
      t :=
    hSm_diff.div hSp_diff hSp.ne'
  have hrpow_diff : DifferentiableAt ℝ
      (fun s ↦ (constTempTimeScale DMinus DStarTauStar s /
        constTempTimeScale DPlus DStarTauStar s) ^ (-(1 / 2 : ℝ))) t :=
    hdiv_diff.rpow_const (Or.inl (div_pos hSm hSp).ne')
  have hden_diff : DifferentiableAt ℝ
      (fun s ↦ 1 + (DMinus / DPlus) ^ (1 - α) *
        (constTempTimeScale DMinus DStarTauStar s /
          constTempTimeScale DPlus DStarTauStar s) ^ (-(1 / 2 : ℝ))) t :=
    (differentiableAt_const _).add (hrpow_diff.const_mul _)
  have hden_ne : 1 + (DMinus / DPlus) ^ (1 - α) *
      (constTempTimeScale DMinus DStarTauStar t /
        constTempTimeScale DPlus DStarTauStar t) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  rw [constTempTimeWeight_def]
  exact hden_diff.inv hden_ne

/-- Exact Fokker–Planck PDE residual of `constTempTimePdf` on $x < 0$ (Eqs. (28), (33)):
$$\partial_t p^{\mathrm{T}}_{x_0=0}(x,t) -
\left\{\frac{D_-}{D^*\tau^*}\partial_x[x p^{\mathrm{T}}_{x_0=0}(x,t)] +
D_-\partial_{xx} p^{\mathrm{T}}_{x_0=0}(x,t)\right\} =
\frac{\dot{\eta}(\alpha, t)}{\eta(\alpha, t)} p^{\mathrm{T}}_{x_0=0}(x,t).$$ -/
theorem constTempTimePdf_fokkerPlanck_residual_neg {DMinus DPlus DStarTauStar t x : ℝ}
    (hDm : 0 < DMinus) (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (hx : x < 0)
    (α : ℝ) :
    deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) t -
      ((DMinus / DStarTauStar) *
          deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) x +
        DMinus * deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) x) =
      (deriv (constTempTimeWeight DMinus DPlus DStarTauStar α) t /
        constTempTimeWeight DMinus DPlus DStarTauStar α t) *
        constTempTimePdf DMinus DPlus DStarTauStar α t x := by
  set τm : ℝ := DStarTauStar / DMinus
  have hτm : 0 < τm := div_pos hDT hDm
  have hinv_τm : 1 / τm = DMinus / DStarTauStar := one_div_div DStarTauStar DMinus
  set η := constTempTimeWeight DMinus DPlus DStarTauStar α
  have hη_pos : 0 < η t := (constTempTimeWeight_mem_Ioo hDm hDp hDT ht α).1
  have hη_diff : DifferentiableAt ℝ η t := differentiableAt_constTempTimeWeight hDm hDp hDT ht α
  have hg_diff : DifferentiableAt ℝ (fun s ↦ homogeneousOUPdf DMinus τm s x) t :=
    (hasDerivAt_homogeneousOUPdf_t hDm hτm ht x).differentiableAt
  have hev_t : (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) =
      fun s ↦ (2 * η s) * homogeneousOUPdf DMinus τm s x := by
    ext s
    rw [constTempTimePdf_of_neg hx, ← constTempBranch_eq_homogeneousOUPdf hDm]
    ring
  have hdt : deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) t =
      2 * deriv η t * homogeneousOUPdf DMinus τm t x +
        (2 * η t) * deriv (fun s ↦ homogeneousOUPdf DMinus τm s x) t := by
    rw [hev_t]
    exact ((hη_diff.hasDerivAt.const_mul 2).mul hg_diff.hasDerivAt).deriv
  have hdx_eq : deriv (constTempTimePdf DMinus DPlus DStarTauStar α t) =ᶠ[𝓝 x]
      fun y ↦ (2 * η t) * deriv (homogeneousOUPdf DMinus τm t) y := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    have hloc : constTempTimePdf DMinus DPlus DStarTauStar α t =ᶠ[𝓝 y]
        fun z ↦ (2 * η t) * homogeneousOUPdf DMinus τm t z := by
      filter_upwards [eventually_lt_nhds hy] with z hz
      rw [constTempTimePdf_of_neg hz, ← constTempBranch_eq_homogeneousOUPdf hDm]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * η t)
  have hdxx : deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) x =
      (2 * η t) * deriv (deriv (homogeneousOUPdf DMinus τm t)) x := by
    rw [hdx_eq.deriv_eq]
    exact deriv_const_mul_field (2 * η t)
  have hdrift : deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) x =
      (2 * η t) * deriv (fun y ↦ y * homogeneousOUPdf DMinus τm t y) x := by
    have hloc : (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) =ᶠ[𝓝 x]
        fun y ↦ (2 * η t) * (y * homogeneousOUPdf DMinus τm t y) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      rw [constTempTimePdf_of_neg hy, ← constTempBranch_eq_homogeneousOUPdf hDm]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * η t)
  rw [hdt, hdrift, hdxx, homogeneousOUPdf_solves_fokkerPlanck hDm hτm ht x, hinv_τm,
    constTempTimePdf_of_neg hx, ← constTempBranch_eq_homogeneousOUPdf hDm]
  have hη0 : η t ≠ 0 := hη_pos.ne'
  field_simp [hη0]
  ring

/-- Exact Fokker–Planck PDE residual of `constTempTimePdf` on $x > 0$ (Eqs. (28), (33)):
$$\partial_t p^{\mathrm{T}}_{x_0=0}(x,t) -
\left\{\frac{D_+}{D^*\tau^*}\partial_x[x p^{\mathrm{T}}_{x_0=0}(x,t)] +
D_+\partial_{xx} p^{\mathrm{T}}_{x_0=0}(x,t)\right\} =
-\frac{\dot{\eta}(\alpha, t)}{1 - \eta(\alpha, t)} p^{\mathrm{T}}_{x_0=0}(x,t).$$ -/
theorem constTempTimePdf_fokkerPlanck_residual_pos {DMinus DPlus DStarTauStar t x : ℝ}
    (hDm : 0 < DMinus) (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (hx : 0 < x)
    (α : ℝ) :
    deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) t -
      ((DPlus / DStarTauStar) *
          deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) x +
        DPlus * deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) x) =
      -(deriv (constTempTimeWeight DMinus DPlus DStarTauStar α) t /
        (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t)) *
        constTempTimePdf DMinus DPlus DStarTauStar α t x := by
  set τp : ℝ := DStarTauStar / DPlus
  have hτp : 0 < τp := div_pos hDT hDp
  have hinv_τp : 1 / τp = DPlus / DStarTauStar := one_div_div DStarTauStar DPlus
  set η := constTempTimeWeight DMinus DPlus DStarTauStar α
  have hη_mem := constTempTimeWeight_mem_Ioo hDm hDp hDT ht α
  have h1η_pos : 0 < 1 - η t := by linarith [hη_mem.2]
  have hη_diff : DifferentiableAt ℝ η t := differentiableAt_constTempTimeWeight hDm hDp hDT ht α
  have hg_diff : DifferentiableAt ℝ (fun s ↦ homogeneousOUPdf DPlus τp s x) t :=
    (hasDerivAt_homogeneousOUPdf_t hDp hτp ht x).differentiableAt
  have hev_t : (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) =
      fun s ↦ (2 * (1 - η s)) * homogeneousOUPdf DPlus τp s x := by
    ext s
    rw [constTempTimePdf_of_nonneg hx.le, ← constTempBranch_eq_homogeneousOUPdf hDp]
    ring
  have h1η_deriv : HasDerivAt (fun s ↦ 2 * (1 - η s)) (-2 * deriv η t) t := by
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub hη_diff.hasDerivAt).const_mul 2
    refine hd.congr_deriv ?_
    ring
  have hdt : deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s x) t =
      (-2 * deriv η t) * homogeneousOUPdf DPlus τp t x +
        (2 * (1 - η t)) * deriv (fun s ↦ homogeneousOUPdf DPlus τp s x) t := by
    rw [hev_t]
    exact (h1η_deriv.mul hg_diff.hasDerivAt).deriv
  have hdx_eq : deriv (constTempTimePdf DMinus DPlus DStarTauStar α t) =ᶠ[𝓝 x]
      fun y ↦ (2 * (1 - η t)) * deriv (homogeneousOUPdf DPlus τp t) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hloc : constTempTimePdf DMinus DPlus DStarTauStar α t =ᶠ[𝓝 y]
        fun z ↦ (2 * (1 - η t)) * homogeneousOUPdf DPlus τp t z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      rw [constTempTimePdf_of_nonneg hz.le, ← constTempBranch_eq_homogeneousOUPdf hDp]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * (1 - η t))
  have hdxx : deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) x =
      (2 * (1 - η t)) * deriv (deriv (homogeneousOUPdf DPlus τp t)) x := by
    rw [hdx_eq.deriv_eq]
    exact deriv_const_mul_field (2 * (1 - η t))
  have hdrift : deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) x =
      (2 * (1 - η t)) * deriv (fun y ↦ y * homogeneousOUPdf DPlus τp t y) x := by
    have hloc : (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) =ᶠ[𝓝 x]
        fun y ↦ (2 * (1 - η t)) * (y * homogeneousOUPdf DPlus τp t y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [constTempTimePdf_of_nonneg hy.le, ← constTempBranch_eq_homogeneousOUPdf hDp]
      ring
    rw [hloc.deriv_eq]
    exact deriv_const_mul_field (2 * (1 - η t))
  rw [hdt, hdrift, hdxx, homogeneousOUPdf_solves_fokkerPlanck hDp hτp ht x, hinv_τp,
    constTempTimePdf_of_nonneg hx.le, ← constTempBranch_eq_homogeneousOUPdf hDp]
  have h1η0 : 1 - η t ≠ 0 := h1η_pos.ne'
  field_simp [h1η0]
  ring

end Papers.arxiv_2505_13363
