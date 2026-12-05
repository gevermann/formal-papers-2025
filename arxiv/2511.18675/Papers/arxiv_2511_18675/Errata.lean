module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio, "Exploring Spatial Flexibility
   and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
   Perspective", arXiv:2511.18675 (v1), https://arxiv.org/abs/2511.18675. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18675/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2511_18675.NakagamiMLE
public import Papers.arxiv_2511_18675.SystemModel

import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Repaired Statements and Counterexamples for `arXiv:2511.18675v1`

This module formalizes, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), compiling counterexamples on genuine carriers and repaired statements for two
compiled-source mathematical discrepancies in Vega-Sánchez et al. (`arXiv:2511.18675v1`,
`main.tex`).

## Main declarations

- `printedEveSnrPDF`, `printedEveSnrPDF_def`, `printedEveSnrPDF_of_pos`,
  `printedEveSnrPDF_of_nonpos`: the eavesdropper received-SNR PDF expression as printed in
  Proposition 1 (`\label{eqEveBob}`), omitting the exponent $k_{\mathrm{E}}$ on
  $\overline{\gamma}_{\mathrm{E}}$ in the denominator.
- `printedEveSnrPDF_eq_mul_snrGammaPDF`, `integral_printedEveSnrPDF_eq`,
  `integral_Ioi_printedEveSnrPDF_eq`, `integral_printedEveSnrPDF_eq_one_iff`: exact scaling
  factor $\overline{\gamma}_{\mathrm{E}}^{k_{\mathrm{E}} - 1}$ relative to the normalized Gamma
  density `snrGammaPDF`, exact total integral over $\mathbb{R}$ and $(0, \infty)$, and exact
  unit-integral characterization $k_{\mathrm{E}} = 1 \vee \overline{\gamma}_{\mathrm{E}} = 1$.
- `erratum1NakagamiParams`, `erratum1AvgSnrE`, `erratum1_counterexample_integral`,
  `erratum1_counterexample_nakagami_integral`, `erratum1_counterexample_pointwise`,
  `erratum1_counterexample_nakagami_pointwise`: concrete counterexamples on a genuine
  `NakagamiParams` instance ($m = 2$, $\Omega = 2$, $k_{\mathrm{E}} = 2$, $\theta_{\mathrm{E}} = 1$)
  with average transmit SNR $\overline{\gamma}_{\mathrm{E}} = 2$, yielding total integral $2 \ne 1$
  and pointwise discrepancy $(1 / 2) e^{-1/2} \ne (1 / 4) e^{-1/2}$ at $\gamma_{\mathrm{E}} = 1$.
- `erratum1_repaired_unit_integral`, `erratum1_repaired_ae_eq_gammaPDFReal`,
  `erratum1_repaired_eq_gammaPDFReal`: unit-integral normalization of `snrGammaPDF` for all
  positive parameters and exact agreement with `ProbabilityTheory.gammaPDFReal`.
- `printedActiveGrid3D`, `printedActiveGrid3D_def`, `printedActiveGrid3D_apply_zero`,
  `printedActiveGrid3D_apply_one`, `printedActiveGrid3D_apply_two`: the 3D active-grid coordinate
  map as printed in Section II (`\label{eq4}`), dividing $\zeta - 1$ by $M_v$ instead of $M_h$ in
  the vertical coordinate.
- `erratum2GeomTall`, `erratum2TallIdx1`, `erratum2TallIdx3`, `erratum2_counterexample_collision`,
  `erratum2_not_injective_printedActiveGrid3D`: concrete collision counterexample on a genuine
  $6 \times 4$ candidate / $3 \times 2$ active `FrisGeometry` carrier where distinct indices
  $\zeta = 1$ and $\zeta = 3$ map to the same 3D coordinate and have Jakes correlation $1$.
- `erratum2GeomWide`, `erratum2WideIdx6`, `erratum2_counterexample_out_of_bounds`: concrete
  out-of-range counterexample on a genuine $4 \times 6$ candidate / $2 \times 3$ active
  `FrisGeometry` carrier where $\zeta = 6$ produces vertical coordinate
  $2 > (M_v - 1) d_{\mathrm{V}} = 1$.
- `erratum2_repaired_injective_and_bounded`: injectivity and physical $M_v \times M_h$ aperture
  coordinate bounds for `FrisGeometry.activeGrid3D` across all `FrisGeometry` instances.

## Source correspondence

- `main.tex` (`arXiv:2511.18675v1`):
  - Section IV.A, Proposition 1 (`\label{Propos1}`, `\label{eqEveBob}`, line 375):
    `printedEveSnrPDF`, `printedEveSnrPDF_eq_mul_snrGammaPDF`, `integral_printedEveSnrPDF_eq`,
    `integral_printedEveSnrPDF_eq_one_iff`, `erratum1_counterexample_integral`,
    `erratum1_counterexample_pointwise`, `erratum1_repaired_unit_integral`,
    `erratum1_repaired_eq_gammaPDFReal`.
  - Section II (`\label{eq4}`, line 244):
    `printedActiveGrid3D`, `erratum2_counterexample_collision`,
    `erratum2_counterexample_out_of_bounds`, `erratum2_repaired_injective_and_bounded`.

## Formalization notes

1. **Eavesdropper received-SNR PDF normalization (`arXiv:2511.18675v1`, Section IV.A,
   Proposition 1, `\label{Propos1}`, `\label{eqEveBob}`, `main.tex` line 375)**:
   The eavesdropper received-SNR PDF is printed as
   $$f_{\gamma_{\mathrm{E},(\mathcal{P}^\star)}}(\gamma_{\mathrm{E}}) =
     \frac{\gamma_{\mathrm{E}}^{k_{\mathrm{E}} - 1}}
       {\Gamma(k_{\mathrm{E}})\,\overline{\gamma}_{\mathrm{E}}\,
         \theta_{\mathrm{E}}^{k_{\mathrm{E}}}}
     \exp\!\left(-\frac{\gamma_{\mathrm{E}}}
       {\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}}}\right),$$
   which omits the exponent $k_{\mathrm{E}}$ on $\overline{\gamma}_{\mathrm{E}}$ in the
   denominator. Because $\gamma_{\mathrm{E},(\mathcal{P}^\star)} = \overline{\gamma}_{\mathrm{E}}
   |H_{\mathrm{E}}|^2$ where $|H_{\mathrm{E}}|^2$ follows a Gamma distribution with shape
   $k_{\mathrm{E}}$ and scale $\theta_{\mathrm{E}} = \Omega_{\mathrm{E}} / m_{\mathrm{E}}$, scaling
   by $\overline{\gamma}_{\mathrm{E}} > 0$ yields a Gamma distribution with shape $k_{\mathrm{E}}$
   and scale $\overline{\gamma}_{\mathrm{E}} \theta_{\mathrm{E}}$, whose normalizing denominator is
   $\Gamma(k_{\mathrm{E}})\,(\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}})^{k_{\mathrm{E}}}$.
   Consequently, the printed expression integrates to
   $\overline{\gamma}_{\mathrm{E}}^{k_{\mathrm{E}} - 1}$ instead of $1$ whenever
   $k_{\mathrm{E}} \ne 1$ and $\overline{\gamma}_{\mathrm{E}} \ne 1$. The repaired density
   `snrGammaPDF` uses
   $\Gamma(k_{\mathrm{E}})\,(\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}})^{k_{\mathrm{E}}}$.
2. **Active-grid vertical coordinate index divisor (`arXiv:2511.18675v1`, Section II, `\label{eq4}`,
   `main.tex` line 244)**:
   For $\zeta \in \{1, \dots, M\}$ ($M = M_h M_v$), the 3D active-grid coordinate vector is printed
   as
   $$\mathbf{u}_\zeta = \left[0,\, \mathrm{mod}(\zeta - 1, M_h) d_{\mathrm{H}},\,
     \lfloor (\zeta - 1) / M_v \rfloor d_{\mathrm{V}}\right]^{\mathrm{T}},$$
   dividing $\zeta - 1$ by $M_v$ rather than $M_h$ in the vertical component. Whenever
   $M_h \ne M_v$, dividing by $M_v$ causes distinct grid indices to collide (forcing the Jakes
   correlation between distinct elements to collapse to $1$) when $M_v > M_h$, and produces
   vertical coordinates exceeding $(M_v - 1) d_{\mathrm{V}}$ when $M_v < M_h$. Replacing the
   divisor $M_v$ by $M_h$ in `FrisGeometry.activeGrid3D` restores injectivity and keeps all
   coordinates within $[0, (M_h - 1) d_{\mathrm{H}}] \times [0, (M_v - 1) d_{\mathrm{V}}]$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_18675

/-! ### 1. Eavesdropper Received-SNR PDF Normalization -/

/-- Eavesdropper received-SNR PDF expression as printed in the source preprint, omitting the
exponent `kE` on `avgSnrE` in the denominator. -/
def printedEveSnrPDF (kE θE avgSnrE γE : ℝ) : ℝ :=
  if 0 < γE then
    γE ^ (kE - 1) / (Real.Gamma kE * avgSnrE * θE ^ kE) * Real.exp (-γE / (avgSnrE * θE))
  else 0

/-- Definitional unfolding of `printedEveSnrPDF`. -/
theorem printedEveSnrPDF_def (kE θE avgSnrE γE : ℝ) :
    printedEveSnrPDF kE θE avgSnrE γE =
      if 0 < γE then
        γE ^ (kE - 1) / (Real.Gamma kE * avgSnrE * θE ^ kE) * Real.exp (-γE / (avgSnrE * θE))
      else 0 :=
  rfl

/-- Evaluation of `printedEveSnrPDF` on the positive half-line `0 < γE`. -/
@[simp]
theorem printedEveSnrPDF_of_pos (kE θE avgSnrE : ℝ) {γE : ℝ} (hγ : 0 < γE) :
    printedEveSnrPDF kE θE avgSnrE γE =
      γE ^ (kE - 1) / (Real.Gamma kE * avgSnrE * θE ^ kE) * Real.exp (-γE / (avgSnrE * θE)) :=
  ite_eq_left hγ

/-- Evaluation of `printedEveSnrPDF` on the nonpositive half-line `γE ≤ 0`. -/
@[simp]
theorem printedEveSnrPDF_of_nonpos (kE θE avgSnrE : ℝ) {γE : ℝ} (hγ : γE ≤ 0) :
    printedEveSnrPDF kE θE avgSnrE γE = 0 :=
  ite_eq_right (not_lt.mpr hγ)

/-- Exact scaling relation between `printedEveSnrPDF` and the normalized Gamma SNR density
`snrGammaPDF`: omitting the exponent `kE` on `avgSnrE` multiplies the density by
`avgSnrE ^ (kE - 1)`. -/
theorem printedEveSnrPDF_eq_mul_snrGammaPDF {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) (γE : ℝ) :
    printedEveSnrPDF kE θE avgSnrE γE =
      avgSnrE ^ (kE - 1) * snrGammaPDF kE θE avgSnrE γE := by
  by_cases hγ : 0 < γE
  · rw [printedEveSnrPDF_of_pos kE θE avgSnrE hγ, snrGammaPDF_of_pos kE θE avgSnrE hγ,
      Real.mul_rpow hSNR.le hθ.le]
    have hpow : avgSnrE ^ (kE - 1) * avgSnrE = avgSnrE ^ kE := by
      calc
        avgSnrE ^ (kE - 1) * avgSnrE = avgSnrE ^ (kE - 1) * avgSnrE ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = avgSnrE ^ (kE - 1 + 1) := (Real.rpow_add hSNR (kE - 1) 1).symm
        _ = avgSnrE ^ kE := by ring_nf
    have hΓ : Real.Gamma kE ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    have hSNR0 : avgSnrE ≠ 0 := hSNR.ne'
    have hSNR_pow1 : avgSnrE ^ (kE - 1) ≠ 0 := (Real.rpow_pos_of_pos hSNR (kE - 1)).ne'
    have hθ_pow : θE ^ kE ≠ 0 := (Real.rpow_pos_of_pos hθ kE).ne'
    rw [← mul_assoc (avgSnrE ^ (kE - 1)), ← hpow]
    congr 1
    field_simp [hΓ, hSNR_pow1, hSNR0, hθ_pow]
  · have hle : γE ≤ 0 := le_of_not_gt hγ
    rw [printedEveSnrPDF_of_nonpos kE θE avgSnrE hle, snrGammaPDF_of_nonpos kE θE avgSnrE hle,
      mul_zero]

private lemma snrGammaPDF_eq_gammaPDFReal_of_ne_zero' {kE θE avgSnrE γE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) (hγ : γE ≠ 0) :
    snrGammaPDF kE θE avgSnrE γE =
      ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE)) γE := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · rw [snrGammaPDF_of_nonpos kE θE avgSnrE hneg.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · rw [snrGammaPDF_of_pos kE θE avgSnrE hpos, ProbabilityTheory.gammaPDFReal,
      ite_eq_left hpos.le]
    have hscale : 0 < avgSnrE * θE := mul_pos hSNR hθ
    have hpow : (1 / (avgSnrE * θE)) ^ kE = 1 / (avgSnrE * θE) ^ kE := by
      rw [Real.div_rpow zero_le_one hscale.le kE, Real.one_rpow]
    have hexp : -γE / (avgSnrE * θE) = -(1 / (avgSnrE * θE) * γE) := by ring
    have hΓ : Real.Gamma kE ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    have hspow : (avgSnrE * θE) ^ kE ≠ 0 := (Real.rpow_pos_of_pos hscale kE).ne'
    rw [hpow, hexp]
    congr 1
    field_simp [hΓ, hspow]

/-- For all positive shape `kE`, scale `θE`, and average SNR `avgSnrE`, the repaired density
`snrGammaPDF kE θE avgSnrE` coincides almost everywhere with Mathlib's
`ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE))`. -/
theorem erratum1_repaired_ae_eq_gammaPDFReal {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) :
    snrGammaPDF kE θE avgSnrE =ᵐ[volume]
      ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with γE hγ
  exact snrGammaPDF_eq_gammaPDFReal_of_ne_zero' hk hθ hSNR hγ

/-- When `kE ≠ 1`, the repaired density `snrGammaPDF kE θE avgSnrE` coincides pointwise everywhere
on `ℝ` (including at `γE = 0`) with `ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE))`. -/
theorem erratum1_repaired_eq_gammaPDFReal {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hk1 : kE ≠ 1) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) (γE : ℝ) :
    snrGammaPDF kE θE avgSnrE γE =
      ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE)) γE := by
  rcases eq_or_ne γE 0 with rfl | hγ
  · rw [snrGammaPDF_of_nonpos kE θE avgSnrE le_rfl, ProbabilityTheory.gammaPDFReal,
      ite_eq_left le_rfl, Real.zero_rpow (sub_ne_zero.mpr hk1), mul_zero, zero_mul]
  · exact snrGammaPDF_eq_gammaPDFReal_of_ne_zero' hk hθ hSNR hγ

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x : ℝ, ProbabilityTheory.gammaPDFReal a r x = 1 := by
  have h0 := TauCeti.Probability.integral_pow_gammaMeasure ha hr 0
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha hr] at h0
  simp only [pow_zero, smul_eq_mul, mul_one, Nat.cast_zero, add_zero] at h0
  rwa [div_self (Real.Gamma_pos_of_pos ha).ne'] at h0

/-- For all `0 < kE`, `0 < θE`, and `0 < avgSnrE`, the repaired density `snrGammaPDF kE θE avgSnrE`
has total integral `1` over `ℝ`. -/
theorem erratum1_repaired_unit_integral {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) :
    ∫ γE : ℝ, snrGammaPDF kE θE avgSnrE γE = 1 := by
  rw [integral_congr_ae (erratum1_repaired_ae_eq_gammaPDFReal hk hθ hSNR)]
  exact integral_gammaPDFReal_eq_one hk (one_div_pos.mpr (mul_pos hSNR hθ))

/-- Exact total integral of `printedEveSnrPDF kE θE avgSnrE` over `ℝ`: it equals
`avgSnrE ^ (kE - 1)` rather than `1`. -/
theorem integral_printedEveSnrPDF_eq {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) :
    ∫ γE : ℝ, printedEveSnrPDF kE θE avgSnrE γE = avgSnrE ^ (kE - 1) := by
  have hfun : printedEveSnrPDF kE θE avgSnrE =
      fun γE ↦ avgSnrE ^ (kE - 1) * snrGammaPDF kE θE avgSnrE γE :=
    funext (printedEveSnrPDF_eq_mul_snrGammaPDF hk hθ hSNR)
  rw [hfun, integral_const_mul, erratum1_repaired_unit_integral hk hθ hSNR, mul_one]

/-- Exact total integral of `printedEveSnrPDF kE θE avgSnrE` over the positive half-line
`Set.Ioi (0 : ℝ)`. -/
theorem integral_Ioi_printedEveSnrPDF_eq {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) :
    ∫ γE in Set.Ioi (0 : ℝ), printedEveSnrPDF kE θE avgSnrE γE = avgSnrE ^ (kE - 1) := by
  have hcompl : ∀ γE ∉ Set.Ioi (0 : ℝ), printedEveSnrPDF kE θE avgSnrE γE = 0 := by
    intro γE hγ
    exact printedEveSnrPDF_of_nonpos kE θE avgSnrE (not_lt.mp hγ)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_printedEveSnrPDF_eq hk hθ hSNR]

/-- `printedEveSnrPDF kE θE avgSnrE` integrates to `1` over `ℝ` if and only if `kE = 1` or
`avgSnrE = 1`. -/
theorem integral_printedEveSnrPDF_eq_one_iff {kE θE avgSnrE : ℝ}
    (hk : 0 < kE) (hθ : 0 < θE) (hSNR : 0 < avgSnrE) :
    (∫ γE : ℝ, printedEveSnrPDF kE θE avgSnrE γE = 1) ↔ kE = 1 ∨ avgSnrE = 1 := by
  rw [integral_printedEveSnrPDF_eq hk hθ hSNR, Real.rpow_def_of_pos hSNR, Real.exp_eq_one_iff,
    mul_eq_zero, Real.log_eq_zero]
  constructor
  · rintro ((rfl | rfl | rfl) | hsub)
    · exact absurd hSNR (lt_irrefl 0)
    · exact Or.inr rfl
    · linarith
    · exact Or.inl (sub_eq_zero.mp hsub)
  · rintro (hk1 | rfl)
    · exact Or.inr (sub_eq_zero.mpr hk1)
    · exact Or.inl (Or.inr (Or.inl rfl))

/-- Concrete Nakagami-`m` parameters `(m, Ω) = (2, 2)` in the intended positive domain, yielding
shape `kE = m = 2` and scale `θE = Ω / m = 1`. -/
def erratum1NakagamiParams : NakagamiParams where
  m := 2
  Ω := 2
  m_pos := by norm_num
  omega_pos := by norm_num

/-- Definitional unfolding of `erratum1NakagamiParams`. -/
theorem erratum1NakagamiParams_def :
    erratum1NakagamiParams =
      { m := 2, Ω := 2, m_pos := by norm_num, omega_pos := by norm_num } := by
  rw [erratum1NakagamiParams]

/-- Shape parameter `m = 2` of `erratum1NakagamiParams`. -/
@[simp]
theorem erratum1NakagamiParams_m : erratum1NakagamiParams.m = 2 := by
  rw [erratum1NakagamiParams]

/-- Spread parameter `Ω = 2` of `erratum1NakagamiParams`. -/
@[simp]
theorem erratum1NakagamiParams_omega : erratum1NakagamiParams.Ω = 2 := by
  rw [erratum1NakagamiParams]

/-- Gamma scale parameter `θE = Ω / m = 1` of `erratum1NakagamiParams`. -/
theorem erratum1NakagamiParams_scale :
    erratum1NakagamiParams.Ω / erratum1NakagamiParams.m = 1 := by
  norm_num

/-- Concrete positive average transmit SNR `avgSnrE = 2` for the normalization counterexample. -/
def erratum1AvgSnrE : ℝ := 2

/-- Definitional unfolding of `erratum1AvgSnrE`. -/
theorem erratum1AvgSnrE_def : erratum1AvgSnrE = 2 := rfl

/-- Positivity of `erratum1AvgSnrE`. -/
@[simp]
theorem erratum1AvgSnrE_pos : 0 < erratum1AvgSnrE := by
  rw [erratum1AvgSnrE_def]; norm_num

/-- Concrete integral counterexample on `kE = 2`, `θE = 1`, `avgSnrE = 2`: `printedEveSnrPDF 2 1 2`
has total integral `2` rather than `1`. -/
theorem erratum1_counterexample_integral :
    (∫ γE : ℝ, printedEveSnrPDF 2 1 2 γE = 2) ∧
    (∫ γE : ℝ, printedEveSnrPDF 2 1 2 γE) ≠ 1 := by
  have hint : ∫ γE : ℝ, printedEveSnrPDF 2 1 2 γE = 2 := by
    rw [integral_printedEveSnrPDF_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hint, by rw [hint]; norm_num⟩

/-- Concrete integral counterexample expressed directly via `erratum1NakagamiParams` and
`erratum1AvgSnrE`. -/
theorem erratum1_counterexample_nakagami_integral :
    (∫ γE : ℝ, printedEveSnrPDF erratum1NakagamiParams.m
      (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE γE = 2) ∧
    (∫ γE : ℝ, printedEveSnrPDF erratum1NakagamiParams.m
      (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE γE) ≠ 1 := by
  rw [erratum1NakagamiParams_scale, erratum1NakagamiParams_m, erratum1AvgSnrE_def]
  exact erratum1_counterexample_integral

/-- Concrete pointwise counterexample at `γE = 1 > 0` for `kE = 2`, `θE = 1`, `avgSnrE = 2`:
`printedEveSnrPDF 2 1 2 1 = (1 / 2) * Real.exp (-1 / 2)` whereas
`snrGammaPDF 2 1 2 1 = (1 / 4) * Real.exp (-1 / 2)`. -/
theorem erratum1_counterexample_pointwise :
    printedEveSnrPDF 2 1 2 1 = (1 / 2) * Real.exp (-1 / 2) ∧
    snrGammaPDF 2 1 2 1 = (1 / 4) * Real.exp (-1 / 2) ∧
    printedEveSnrPDF 2 1 2 1 ≠ snrGammaPDF 2 1 2 1 := by
  have hΓ2 : Real.Gamma (2 : ℝ) = 1 := by
    have hfac := Real.Gamma_nat_eq_factorial 1
    simpa only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one] using hfac
  have hp : printedEveSnrPDF 2 1 2 1 = (1 / 2) * Real.exp (-1 / 2) := by
    rw [printedEveSnrPDF_of_pos 2 1 2 zero_lt_one, hΓ2, Real.one_rpow, Real.one_rpow]
    norm_num
  have hs : snrGammaPDF 2 1 2 1 = (1 / 4) * Real.exp (-1 / 2) := by
    rw [snrGammaPDF_of_pos 2 1 2 zero_lt_one, hΓ2, Real.one_rpow]
    norm_num
  have hne : printedEveSnrPDF 2 1 2 1 ≠ snrGammaPDF 2 1 2 1 := by
    rw [hp, hs]
    intro heq
    have hhalf : (1 / 2 : ℝ) = 1 / 4 := mul_right_cancel₀ (Real.exp_pos (-1 / 2)).ne' heq
    norm_num at hhalf
  exact ⟨hp, hs, hne⟩

/-- Concrete pointwise counterexample expressed directly via `erratum1NakagamiParams` and
`erratum1AvgSnrE`. -/
theorem erratum1_counterexample_nakagami_pointwise :
    printedEveSnrPDF erratum1NakagamiParams.m
      (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE 1 =
        (1 / 2) * Real.exp (-1 / 2) ∧
    snrGammaPDF erratum1NakagamiParams.m
      (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE 1 =
        (1 / 4) * Real.exp (-1 / 2) ∧
    printedEveSnrPDF erratum1NakagamiParams.m
      (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE 1 ≠
      snrGammaPDF erratum1NakagamiParams.m
        (erratum1NakagamiParams.Ω / erratum1NakagamiParams.m) erratum1AvgSnrE 1 := by
  rw [erratum1NakagamiParams_scale, erratum1NakagamiParams_m, erratum1AvgSnrE_def]
  exact erratum1_counterexample_pointwise

/-! ### 2. Active-Grid Vertical Coordinate Index Divisor -/

/-- Three-dimensional active-grid coordinate vector as printed in the source preprint, dividing the
zero-based element index `ζ.1` by `g.mv` instead of `g.mh` in the vertical coordinate. -/
def printedActiveGrid3D (g : FrisGeometry) (ζ : Fin g.activeElements) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mv : ℕ) : ℝ) * g.dv]

/-- Definitional unfolding of `printedActiveGrid3D`. -/
theorem printedActiveGrid3D_def (g : FrisGeometry) (ζ : Fin g.activeElements) :
    printedActiveGrid3D g ζ =
      WithLp.toLp 2 ![0, ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mv : ℕ) : ℝ) * g.dv] :=
  rfl

/-- Normal (`x`) coordinate of `printedActiveGrid3D`. -/
@[simp]
theorem printedActiveGrid3D_apply_zero (g : FrisGeometry) (ζ : Fin g.activeElements) :
    printedActiveGrid3D g ζ 0 = 0 := by
  rw [printedActiveGrid3D_def]; rfl

/-- Horizontal (`y`) coordinate of `printedActiveGrid3D`. -/
@[simp]
theorem printedActiveGrid3D_apply_one (g : FrisGeometry) (ζ : Fin g.activeElements) :
    printedActiveGrid3D g ζ 1 = ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh := by
  rw [printedActiveGrid3D_def]; rfl

/-- Vertical (`z`) coordinate of `printedActiveGrid3D`. -/
@[simp]
theorem printedActiveGrid3D_apply_two (g : FrisGeometry) (ζ : Fin g.activeElements) :
    printedActiveGrid3D g ζ 2 = ((ζ.1 / g.mv : ℕ) : ℝ) * g.dv := by
  rw [printedActiveGrid3D_def]; simp

/-- Concrete `FrisGeometry` instance with `Mv = 3 > Mh = 2` (`Nv = 6`, `Nh = 4`, `M = 6`). -/
def erratum2GeomTall : FrisGeometry where
  nv := 6
  nh := 4
  mv := 3
  mh := 2
  antCount := 2
  dh := 1
  dv := 1
  wavelength := 1
  nv_pos := by norm_num
  nh_pos := by norm_num
  mv_pos := by norm_num
  mh_pos := by norm_num
  antCount_pos := by norm_num
  dh_pos := by norm_num
  dv_pos := by norm_num
  wavelength_pos := by norm_num
  mv_dvd := by norm_num
  mh_dvd := by norm_num

/-- Definitional unfolding of `erratum2GeomTall`. -/
theorem erratum2GeomTall_def :
    erratum2GeomTall =
      { nv := 6, nh := 4, mv := 3, mh := 2, antCount := 2, dh := 1, dv := 1, wavelength := 1,
        nv_pos := by norm_num, nh_pos := by norm_num, mv_pos := by norm_num, mh_pos := by norm_num,
        antCount_pos := by norm_num, dh_pos := by norm_num, dv_pos := by norm_num,
        wavelength_pos := by norm_num, mv_dvd := by norm_num, mh_dvd := by norm_num } := by
  rw [erratum2GeomTall]

/-- Vertical preset count `Nv = 6` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_nv : erratum2GeomTall.nv = 6 := by rw [erratum2GeomTall]
/-- Horizontal preset count `Nh = 4` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_nh : erratum2GeomTall.nh = 4 := by rw [erratum2GeomTall]
/-- Vertical active count `Mv = 3` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_mv : erratum2GeomTall.mv = 3 := by rw [erratum2GeomTall]
/-- Horizontal active count `Mh = 2` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_mh : erratum2GeomTall.mh = 2 := by rw [erratum2GeomTall]
/-- Transmit antenna count `L = 2` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_antCount : erratum2GeomTall.antCount = 2 := by
  rw [erratum2GeomTall]
/-- Horizontal unit width `dH = 1` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_dh : erratum2GeomTall.dh = 1 := by rw [erratum2GeomTall]
/-- Vertical unit height `dV = 1` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_dv : erratum2GeomTall.dv = 1 := by rw [erratum2GeomTall]
/-- Carrier wavelength `λ = 1` of `erratum2GeomTall`. -/
@[simp] theorem erratum2GeomTall_wavelength : erratum2GeomTall.wavelength = 1 := by
  rw [erratum2GeomTall]

/-- Total active element count `M = 6` for `erratum2GeomTall`. -/
@[simp]
theorem erratum2GeomTall_activeElements : erratum2GeomTall.activeElements = 6 := by
  rw [FrisGeometry.activeElements_def, erratum2GeomTall_mv, erratum2GeomTall_mh]

/-- First active element index (`0`, corresponding to 1-based `ζ = 1`) in `erratum2GeomTall`. -/
def erratum2TallIdx1 : Fin erratum2GeomTall.activeElements :=
  ⟨0, by rw [erratum2GeomTall_activeElements]; norm_num⟩

/-- Definitional unfolding of `erratum2TallIdx1`. -/
theorem erratum2TallIdx1_def :
    erratum2TallIdx1 = ⟨0, by rw [erratum2GeomTall_activeElements]; norm_num⟩ :=
  rfl

/-- Underlying natural index of `erratum2TallIdx1`. -/
@[simp]
theorem erratum2TallIdx1_val : erratum2TallIdx1.1 = 0 := rfl

/-- Third active element index (`2`, corresponding to 1-based `ζ = 3`) in `erratum2GeomTall`. -/
def erratum2TallIdx3 : Fin erratum2GeomTall.activeElements :=
  ⟨2, by rw [erratum2GeomTall_activeElements]; norm_num⟩

/-- Definitional unfolding of `erratum2TallIdx3`. -/
theorem erratum2TallIdx3_def :
    erratum2TallIdx3 = ⟨2, by rw [erratum2GeomTall_activeElements]; norm_num⟩ :=
  rfl

/-- Underlying natural index of `erratum2TallIdx3`. -/
@[simp]
theorem erratum2TallIdx3_val : erratum2TallIdx3.1 = 2 := rfl

/-- Concrete collision counterexample on `erratum2GeomTall`: distinct indices `ζ₁ = ⟨0, _⟩`
(1-based `ζ = 1`) and `ζ₂ = ⟨2, _⟩` (1-based `ζ = 3`) map to the same 3D coordinate under
`printedActiveGrid3D`, destroying injectivity and collapsing their Jakes correlation to `1`. -/
theorem erratum2_counterexample_collision :
    erratum2TallIdx1 ≠ erratum2TallIdx3 ∧
    printedActiveGrid3D erratum2GeomTall erratum2TallIdx1 =
      printedActiveGrid3D erratum2GeomTall erratum2TallIdx3 ∧
    ¬ Function.Injective (printedActiveGrid3D erratum2GeomTall) ∧
    Real.besselJ 0
      (2 * dist (printedActiveGrid3D erratum2GeomTall erratum2TallIdx1)
        (printedActiveGrid3D erratum2GeomTall erratum2TallIdx3) /
        erratum2GeomTall.wavelength) = 1 := by
  have hne : erratum2TallIdx1 ≠ erratum2TallIdx3 := by
    intro h
    have hv : erratum2TallIdx1.1 = erratum2TallIdx3.1 := congrArg Fin.val h
    simp at hv
  have heq : printedActiveGrid3D erratum2GeomTall erratum2TallIdx1 =
      printedActiveGrid3D erratum2GeomTall erratum2TallIdx3 := by
    simp [printedActiveGrid3D_def]
  have hnotinj : ¬ Function.Injective (printedActiveGrid3D erratum2GeomTall) :=
    fun hinj ↦ hne (hinj heq)
  have hbessel : Real.besselJ 0
      (2 * dist (printedActiveGrid3D erratum2GeomTall erratum2TallIdx1)
        (printedActiveGrid3D erratum2GeomTall erratum2TallIdx3) /
        erratum2GeomTall.wavelength) = 1 := by
    rw [heq, dist_self]
    simp
  exact ⟨hne, heq, hnotinj, hbessel⟩

/-- `printedActiveGrid3D` fails to be injective on `erratum2GeomTall`. -/
theorem erratum2_not_injective_printedActiveGrid3D :
    ¬ Function.Injective (printedActiveGrid3D erratum2GeomTall) :=
  erratum2_counterexample_collision.2.2.1

/-- Concrete `FrisGeometry` instance with `Mv = 2 < Mh = 3` (`Nv = 4`, `Nh = 6`, `M = 6`). -/
def erratum2GeomWide : FrisGeometry where
  nv := 4
  nh := 6
  mv := 2
  mh := 3
  antCount := 2
  dh := 1
  dv := 1
  wavelength := 1
  nv_pos := by norm_num
  nh_pos := by norm_num
  mv_pos := by norm_num
  mh_pos := by norm_num
  antCount_pos := by norm_num
  dh_pos := by norm_num
  dv_pos := by norm_num
  wavelength_pos := by norm_num
  mv_dvd := by norm_num
  mh_dvd := by norm_num

/-- Definitional unfolding of `erratum2GeomWide`. -/
theorem erratum2GeomWide_def :
    erratum2GeomWide =
      { nv := 4, nh := 6, mv := 2, mh := 3, antCount := 2, dh := 1, dv := 1, wavelength := 1,
        nv_pos := by norm_num, nh_pos := by norm_num, mv_pos := by norm_num, mh_pos := by norm_num,
        antCount_pos := by norm_num, dh_pos := by norm_num, dv_pos := by norm_num,
        wavelength_pos := by norm_num, mv_dvd := by norm_num, mh_dvd := by norm_num } := by
  rw [erratum2GeomWide]

/-- Vertical preset count `Nv = 4` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_nv : erratum2GeomWide.nv = 4 := by rw [erratum2GeomWide]
/-- Horizontal preset count `Nh = 6` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_nh : erratum2GeomWide.nh = 6 := by rw [erratum2GeomWide]
/-- Vertical active count `Mv = 2` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_mv : erratum2GeomWide.mv = 2 := by rw [erratum2GeomWide]
/-- Horizontal active count `Mh = 3` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_mh : erratum2GeomWide.mh = 3 := by rw [erratum2GeomWide]
/-- Transmit antenna count `L = 2` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_antCount : erratum2GeomWide.antCount = 2 := by
  rw [erratum2GeomWide]
/-- Horizontal unit width `dH = 1` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_dh : erratum2GeomWide.dh = 1 := by rw [erratum2GeomWide]
/-- Vertical unit height `dV = 1` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_dv : erratum2GeomWide.dv = 1 := by rw [erratum2GeomWide]
/-- Carrier wavelength `λ = 1` of `erratum2GeomWide`. -/
@[simp] theorem erratum2GeomWide_wavelength : erratum2GeomWide.wavelength = 1 := by
  rw [erratum2GeomWide]

/-- Total active element count `M = 6` for `erratum2GeomWide`. -/
@[simp]
theorem erratum2GeomWide_activeElements : erratum2GeomWide.activeElements = 6 := by
  rw [FrisGeometry.activeElements_def, erratum2GeomWide_mv, erratum2GeomWide_mh]

/-- Sixth active element index (`5`, corresponding to 1-based `ζ = 6`) in `erratum2GeomWide`. -/
def erratum2WideIdx6 : Fin erratum2GeomWide.activeElements :=
  ⟨5, by rw [erratum2GeomWide_activeElements]; norm_num⟩

/-- Definitional unfolding of `erratum2WideIdx6`. -/
theorem erratum2WideIdx6_def :
    erratum2WideIdx6 = ⟨5, by rw [erratum2GeomWide_activeElements]; norm_num⟩ :=
  rfl

/-- Underlying natural index of `erratum2WideIdx6`. -/
@[simp]
theorem erratum2WideIdx6_val : erratum2WideIdx6.1 = 5 := rfl

/-- Concrete out-of-bounds counterexample on `erratum2GeomWide`: at `ζ = ⟨5, _⟩` (1-based
`ζ = 6`), `printedActiveGrid3D` yields vertical coordinate `2`, exceeding the maximum physical
vertical grid coordinate `(Mv - 1) * dV = 1`. -/
theorem erratum2_counterexample_out_of_bounds :
    printedActiveGrid3D erratum2GeomWide erratum2WideIdx6 2 = 2 ∧
    ((erratum2GeomWide.mv - 1 : ℕ) : ℝ) * erratum2GeomWide.dv = 1 ∧
    ((erratum2GeomWide.mv - 1 : ℕ) : ℝ) * erratum2GeomWide.dv <
      printedActiveGrid3D erratum2GeomWide erratum2WideIdx6 2 := by
  have hz : printedActiveGrid3D erratum2GeomWide erratum2WideIdx6 2 = 2 := by
    simp
  have hmax : ((erratum2GeomWide.mv - 1 : ℕ) : ℝ) * erratum2GeomWide.dv = 1 := by
    simp
  exact ⟨hz, hmax, by linarith⟩

/-- Repaired coordinate theorem: for every `g : FrisGeometry`, the repaired coordinate map
`g.activeGrid3D` (dividing by `g.mh` rather than `g.mv`) is injective and places every element
`ζ : Fin g.activeElements` inside the physical `Mv × Mh` aperture bounds. -/
theorem erratum2_repaired_injective_and_bounded (g : FrisGeometry) :
    Function.Injective g.activeGrid3D ∧
    ∀ ζ : Fin g.activeElements,
      (0 ≤ g.activeGrid3D ζ 1 ∧ g.activeGrid3D ζ 1 ≤ ((g.mh - 1 : ℕ) : ℝ) * g.dh) ∧
      (0 ≤ g.activeGrid3D ζ 2 ∧ g.activeGrid3D ζ 2 ≤ ((g.mv - 1 : ℕ) : ℝ) * g.dv) := by
  refine ⟨g.activeGrid3D_injective, fun ζ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [FrisGeometry.activeGrid3D_apply_one]
    exact mul_nonneg (Nat.cast_nonneg _) g.dh_pos.le
  · rw [FrisGeometry.activeGrid3D_apply_one]
    have hmod : ζ.1 % g.mh ≤ g.mh - 1 := by
      have hlt : ζ.1 % g.mh < g.mh := Nat.mod_lt ζ.1 g.mh_pos
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmod) g.dh_pos.le
  · rw [FrisGeometry.activeGrid3D_apply_two]
    exact mul_nonneg (Nat.cast_nonneg _) g.dv_pos.le
  · rw [FrisGeometry.activeGrid3D_apply_two]
    have hdiv : ζ.1 / g.mh ≤ g.mv - 1 := by
      have hlt_prod : ζ.1 < g.mh * g.mv := by
        rw [mul_comm]
        simpa only [FrisGeometry.activeElements_def] using ζ.2
      have hlt : ζ.1 / g.mh < g.mv := Nat.div_lt_of_lt_mul hlt_prod
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiv) g.dv_pos.le

end Papers.arxiv_2511_18675
