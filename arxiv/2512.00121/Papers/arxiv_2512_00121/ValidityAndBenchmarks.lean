module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2512_00121.TubeSectionGeometry

/-!
# Asymptotic Validity Domain, Scaling Laws, Benchmarks, and Source Discrepancies

Formalization of the asymptotic validity domain $\tau_{\mathrm{rupt}} < \tau_*$ (Subsection 2.2),
the sampling spacing ratio $\pi/\tau_{\mathrm{rupt}}$ (Section 2(3)), $\varepsilon^{-2}$ scaling
and $(|\varepsilon|, z_0)$ monotonicity (Subsection 2.3), quantitative parameter benchmarks from
Figure 1, Table 1, Section 3, and Section 4, and compiling Lean counterexamples for the
discrepancies in Johannes Hagel, *Tube Rupture in Aperiodic Nonlinear Oscillators: Theory and
Simulation* (`arXiv:2512.00121v1`).

## Main declarations

* `validityDomainTauStar` and `IsAdmissibleRuptureParams`: asymptotic perturbation validity scale
  $\tau_* = 96 y_0^6 / (5 \varepsilon^2)$ and the admissibility predicate
  $y_0(y_0 - C^{1/3}) < 1$.
* `ruptureTime_lt_validityDomainTauStar_iff`, `isAdmissibleRuptureParams_of_le_one`, and
  `isAdmissibleRuptureParams_iff_of_one_lt`: equivalence $\tau_{\mathrm{rupt}} < \tau_* \iff
  y_0(y_0 - C^{1/3}) < 1$, automatic admissibility for $0 < y_0 \le 1$, and sharp threshold
  $(y_0 - 1/y_0)^3 < C$ for $y_0 > 1$.
* `samplingSpacingRatio`, `samplingSpacingRatio_eq_inv_criticalRuptureIndex`,
  `ruptureTime_scale_eps`, `ruptureTime_strictAnti_abs_eps`, `ruptureParamC_strictMono_nonneg`,
  and `ruptureTime_strictAnti_nonneg_z₀`: discrete sampling density, exact $\varepsilon^{-2}$
  scaling, and strict anti-monotonicity in $|\varepsilon|$ and $z_0 \ge 0$.
* `benchmark_fig1_validity`, `benchmark_table1_eps0025`..`benchmark_table1_eps0200`, and
  `benchmark_sec3_strong_nonlinearity`: verified rigorous rational intervals for every benchmark
  parameter set in the paper.
* `erratum_eq3_intro_formula_counterexample`, `erratum_eq3_intro_formula_eq_iff`,
  `erratum_line284_exponent_counterexample`, `erratum_eq25_unbounded_below`,
  `erratum_criterion2_positive_z0_counterexample`, and
  `erratum_negative_z0_symmetry_counterexample`: compiling counterexamples for the confirmed
  discrepancies in `paper3.tex` (`arXiv:2512.00121v1`).

## Source correspondence

* Section 2 (`paper3.tex`, lines 257–270): relative sampling spacing $\pi/\tau_{\mathrm{rupt}}$.
* Subsection 2.2 (`paper3.tex`, lines 610–644, Fig. 1): validity domain $\tau_*$ and
  $(y_0, z_0) = (1, 0.25)$.
* Subsection 2.3, Section 3, and Section 4 (`paper3.tex`, lines 645–753, 782–883, Table 1):
  scaling, monotonicity, Table 1 for $(1, \varepsilon, 0.20)$, and $(1, 0.08, 0.25)$.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Asymptotic Perturbation Validity Domain (Subsection 2.2) -/

/-- Second-order perturbative time validity horizon
$$\tau_* = \frac{96 y_0^6}{5 \varepsilon^2}$$
from Subsection 2.2 (`paper3.tex`, line 622). -/
noncomputable def validityDomainTauStar (y₀ ε : ℝ) : ℝ :=
  96 * y₀ ^ 6 / (5 * ε ^ 2)

/-- Definitional unfolding of `validityDomainTauStar`. -/
theorem validityDomainTauStar_def (y₀ ε : ℝ) :
    validityDomainTauStar y₀ ε = 96 * y₀ ^ 6 / (5 * ε ^ 2) :=
  rfl

/-- Admissibility condition $y_0 (y_0 - C^{1/3}) < 1$ defining the validity region in the
$(y_0, z_0)$-plane (`paper3.tex`, line 618). -/
def IsAdmissibleRuptureParams (y₀ z₀ : ℝ) : Prop :=
  y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) < 1

/-- Definitional unfolding of `IsAdmissibleRuptureParams`. -/
theorem isAdmissibleRuptureParams_def (y₀ z₀ : ℝ) :
    IsAdmissibleRuptureParams y₀ z₀ ↔
      y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) < 1 :=
  Iff.rfl

/-- Factorization $\tau_{\mathrm{rupt}} = \tau_* \sqrt{y_0(y_0 - C^{1/3})}$. -/
theorem ruptureTime_eq_validityDomainTauStar_mul_sqrt (y₀ ε z₀ : ℝ) :
    ruptureTime y₀ ε z₀ =
      validityDomainTauStar y₀ ε *
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) :=
  rfl

/-- Necessary and sufficient asymptotic validity equivalence (`paper3.tex`, lines 612–624): for
$y_0 > 0$, $\varepsilon \ne 0$, and $C < y_0^3$, $\tau_{\mathrm{rupt}} < \tau_*$ holds if and
only if $y_0(y_0 - C^{1/3}) < 1$. -/
theorem ruptureTime_lt_validityDomainTauStar_iff {y₀ ε z₀ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureTime y₀ ε z₀ < validityDomainTauStar y₀ ε ↔ IsAdmissibleRuptureParams y₀ z₀ := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
    calc
      Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
        Real.strictMono_signedCbrt hCy
      _ = y₀ := Real.signedCbrt_cube y₀
  have hnonneg : 0 ≤ y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) :=
    mul_nonneg hy₀.le (by linarith)
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have htau : 0 < validityDomainTauStar y₀ ε := by
    rw [validityDomainTauStar_def]
    positivity
  rw [ruptureTime_eq_validityDomainTauStar_mul_sqrt, mul_lt_iff_lt_one_right htau,
    Real.sqrt_lt' (by norm_num), one_pow]
  rfl

/-- Whenever $0 < y_0 \le 1$ and $C > 0$, the validity condition $y_0(y_0 - C^{1/3}) < 1$ holds
automatically (`paper3.tex`, Fig. 1). -/
theorem isAdmissibleRuptureParams_of_le_one {y₀ z₀ : ℝ}
    (hy₀ : 0 < y₀) (hy1 : y₀ ≤ 1) (hC0 : 0 < ruptureParamC y₀ z₀) :
    IsAdmissibleRuptureParams y₀ z₀ := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hsub : y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by linarith
  have h1 : y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) < y₀ * y₀ :=
    mul_lt_mul_of_pos_left hsub hy₀
  have h2 : y₀ * y₀ ≤ 1 := by nlinarith
  rw [isAdmissibleRuptureParams_def]
  linarith

/-- For any $y_0 > 0$ (and in particular $y_0 > 1$), the validity condition
$y_0(y_0 - C^{1/3}) < 1$ is equivalent to $(y_0 - 1/y_0)^3 < C$. -/
theorem isAdmissibleRuptureParams_iff_of_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) :
    IsAdmissibleRuptureParams y₀ z₀ ↔
      (y₀ - 1 / y₀) ^ 3 < ruptureParamC y₀ z₀ := by
  rw [isAdmissibleRuptureParams_def]
  have h1 : y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) < 1 ↔
      y₀ - 1 / y₀ < Real.signedCbrt (ruptureParamC y₀ z₀) := by
    constructor <;> intro h
    · have hdiv : y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) < 1 / y₀ :=
        (lt_div_iff₀' hy₀).mpr h
      linarith
    · have hdiv : y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) < 1 / y₀ := by linarith
      exact (lt_div_iff₀' hy₀).mp hdiv
  rw [h1]
  calc
    y₀ - 1 / y₀ < Real.signedCbrt (ruptureParamC y₀ z₀)
        ↔ Real.signedCbrt ((y₀ - 1 / y₀) ^ 3) < Real.signedCbrt (ruptureParamC y₀ z₀) := by
          rw [Real.signedCbrt_cube]
    _ ↔ (y₀ - 1 / y₀) ^ 3 < ruptureParamC y₀ z₀ := Real.strictMono_signedCbrt.lt_iff_lt

/-! ### Discrete Sampling Spacing, $\varepsilon^{-2}$ Scaling, and Monotonicity -/

/-- Relative discrete sampling spacing $\pi / \tau_{\mathrm{rupt}}$ from Section 2(3)
(`paper3.tex`, line 267). -/
noncomputable def samplingSpacingRatio (y₀ ε z₀ : ℝ) : ℝ :=
  Real.pi / ruptureTime y₀ ε z₀

/-- Definitional unfolding of `samplingSpacingRatio`. -/
theorem samplingSpacingRatio_def (y₀ ε z₀ : ℝ) :
    samplingSpacingRatio y₀ ε z₀ = Real.pi / ruptureTime y₀ ε z₀ :=
  rfl

/-- Exact identity $\pi / \tau_{\mathrm{rupt}} = n_{\mathrm{crit}}^{-1}$. -/
theorem samplingSpacingRatio_eq_inv_criticalRuptureIndex (y₀ ε z₀ : ℝ) :
    samplingSpacingRatio y₀ ε z₀ = (criticalRuptureIndex y₀ ε z₀)⁻¹ := by
  rw [samplingSpacingRatio_def, ruptureTime_eq_pi_mul_criticalRuptureIndex]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact inverse-quadratic scaling $\tau_{\mathrm{rupt}}(y_0, c\varepsilon, z_0) =
c^{-2} \tau_{\mathrm{rupt}}(y_0, \varepsilon, z_0)$ for $c \ne 0$. -/
theorem ruptureTime_scale_eps (y₀ ε z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ruptureTime y₀ (c * ε) z₀ = (c ^ 2)⁻¹ * ruptureTime y₀ ε z₀ := by
  rw [ruptureTime_def, ruptureTime_def]
  field_simp

/-- Strict anti-monotonicity of $\tau_{\mathrm{rupt}}$ in $|\varepsilon|$: larger forcing
amplitude produces strictly earlier tube rupture. -/
theorem ruptureTime_strictAnti_abs_eps {y₀ ε₁ ε₂ z₀ : ℝ}
    (hy₀ : 0 < y₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (h1 : 0 < |ε₁|) (h12 : |ε₁| < |ε₂|) :
    ruptureTime y₀ ε₂ z₀ < ruptureTime y₀ ε₁ z₀ := by
  have he1 : ε₁ ≠ 0 := abs_pos.mp h1
  have he2 : ε₂ ≠ 0 := abs_pos.mp (lt_trans h1 h12)
  have hsq : ε₁ ^ 2 < ε₂ ^ 2 := by
    rw [← sq_abs ε₁, ← sq_abs ε₂]
    exact sq_lt_sq' (by linarith) h12
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
    calc
      Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
        Real.strictMono_signedCbrt hCy
      _ = y₀ := Real.signedCbrt_cube y₀
  have hsqrt_pos : 0 < Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) :=
    Real.sqrt_pos.mpr (mul_pos hy₀ (by linarith))
  have hpref : 96 * y₀ ^ 6 / (5 * ε₂ ^ 2) < 96 * y₀ ^ 6 / (5 * ε₁ ^ 2) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    linarith
  rw [ruptureTime_def, ruptureTime_def]
  exact mul_lt_mul_of_pos_right hpref hsqrt_pos

/-- Strict monotonicity of the rupture parameter $C(y_0, z_0)$ for $z_0 \ge 0$ (`y₀ > 0`). -/
theorem ruptureParamC_strictMono_nonneg {y₀ z₁ z₂ : ℝ} (hy₀ : 0 < y₀)
    (hz₁ : 0 ≤ z₁) (h12 : z₁ < z₂) :
    ruptureParamC y₀ z₁ < ruptureParamC y₀ z₂ := by
  have hy52 : 0 < y₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  have hy92 : 0 < y₀ ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  have hnum : z₁ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₁) <
      z₂ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₂) := by
    have hz12_sq : z₁ ^ 2 < z₂ ^ 2 := by nlinarith
    have hz12_cube : z₁ ^ 3 < z₂ ^ 3 := by nlinarith
    have hdiff :
        z₂ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₂) -
          z₁ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₁) =
          3 * y₀ ^ ((5 : ℝ) / 2) * (z₂ ^ 2 - z₁ ^ 2) + 2 * (z₂ ^ 3 - z₁ ^ 3) := by ring
    have hpos : 0 < 3 * y₀ ^ ((5 : ℝ) / 2) * (z₂ ^ 2 - z₁ ^ 2) + 2 * (z₂ ^ 3 - z₁ ^ 3) := by
      nlinarith
    linarith
  rw [ruptureParamC_def, ruptureParamC_def]
  exact div_lt_div_of_pos_right hnum hy92

/-- Strict anti-monotonicity of $\tau_{\mathrm{rupt}}$ in $z_0 \in [0, \frac{1}{2} y_0^{5/2})$:
larger positive initial displacement produces strictly earlier tube rupture. -/
theorem ruptureTime_strictAnti_nonneg_z₀ {y₀ ε z₁ z₂ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₁ : 0 ≤ z₁) (h12 : z₁ < z₂)
    (hsub : z₂ < y₀ ^ ((5 : ℝ) / 2) / 2) :
    ruptureTime y₀ ε z₂ < ruptureTime y₀ ε z₁ := by
  have hz₂ : 0 < z₂ := by linarith
  have hC12 : ruptureParamC y₀ z₁ < ruptureParamC y₀ z₂ :=
    ruptureParamC_strictMono_nonneg hy₀ hz₁ h12
  have hc12 :
      Real.signedCbrt (ruptureParamC y₀ z₁) < Real.signedCbrt (ruptureParamC y₀ z₂) :=
    Real.strictMono_signedCbrt hC12
  have hC2_lt : ruptureParamC y₀ z₂ < y₀ ^ 3 :=
    (ruptureParamC_lt_pow_three_iff_of_pos hy₀ hz₂).mpr hsub
  have hc2_lt : Real.signedCbrt (ruptureParamC y₀ z₂) < y₀ := by
    calc
      Real.signedCbrt (ruptureParamC y₀ z₂) < Real.signedCbrt (y₀ ^ 3) :=
        Real.strictMono_signedCbrt hC2_lt
      _ = y₀ := Real.signedCbrt_cube y₀
  have hprod :
      y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₂)) <
        y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₁)) :=
    mul_lt_mul_of_pos_left (by linarith) hy₀
  have hsqrt :
      Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₂))) <
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₁))) :=
    Real.sqrt_lt_sqrt (mul_nonneg hy₀.le (by linarith)) hprod
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hpref : 0 < 96 * y₀ ^ 6 / (5 * ε ^ 2) := by positivity
  rw [ruptureTime_def, ruptureTime_def]
  exact mul_lt_mul_of_pos_left hsqrt hpref

/-! ### Quantitative Parameter Benchmarks (Figure 1, Table 1, Sections 3–4) -/

private lemma signedCbrt_lt_of_lt_cube {x b : ℝ} (h : x < b ^ 3) :
    Real.signedCbrt x < b := by
  calc
    Real.signedCbrt x < Real.signedCbrt (b ^ 3) := Real.strictMono_signedCbrt h
    _ = b := Real.signedCbrt_cube b

private lemma lt_signedCbrt_of_cube_lt {x a : ℝ} (h : a ^ 3 < x) :
    a < Real.signedCbrt x := by
  calc
    a = Real.signedCbrt (a ^ 3) := (Real.signedCbrt_cube a).symm
    _ < Real.signedCbrt x := Real.strictMono_signedCbrt h

private lemma lt_sqrt_of_sq_lt_pos {x a : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) :
    a < Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) h

/-- Figure 1 validity benchmark (`paper3.tex`, line 628): $(y_0, z_0) = (1, 0.25)$ satisfies
$0 < C = 7/32 < 1$ and lies strictly inside the asymptotic validity domain. -/
theorem benchmark_fig1_validity :
    ruptureParamC 1 (1 / 4) = 7 / 32 ∧
      0 < ruptureParamC 1 (1 / 4) ∧
      ruptureParamC 1 (1 / 4) < 1 ^ 3 ∧
      IsAdmissibleRuptureParams 1 (1 / 4) := by
  have hC : ruptureParamC 1 (1 / 4) = 7 / 32 := by
    rw [ruptureParamC_def]
    norm_num
  have hC0 : 0 < ruptureParamC 1 (1 / 4) := by rw [hC]; norm_num
  have hC1 : ruptureParamC 1 (1 / 4) < 1 ^ 3 := by rw [hC]; norm_num
  exact ⟨hC, hC0, hC1, isAdmissibleRuptureParams_of_le_one (by norm_num) (by norm_num) hC0⟩

private lemma sqrt_one_sub_cbrt_table1_bounds :
    6969 / 10000 < Real.sqrt (1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5)))) ∧
      Real.sqrt (1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5)))) < 6970 / 10000 := by
  have hC : ruptureParamC 1 (1 / 5) = 17 / 125 := by
    rw [ruptureParamC_def]
    norm_num
  have hc_lo : (5142 / 10000 : ℝ) < Real.signedCbrt (ruptureParamC 1 (1 / 5)) :=
    lt_signedCbrt_of_cube_lt (by rw [hC]; norm_num)
  have hc_hi : Real.signedCbrt (ruptureParamC 1 (1 / 5)) < (5143 / 10000 : ℝ) :=
    signedCbrt_lt_of_lt_cube (by rw [hC]; norm_num)
  have hrad_lo : (4857 / 10000 : ℝ) < 1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5))) := by
    linarith
  have hrad_hi : 1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5))) < (4858 / 10000 : ℝ) := by
    linarith
  have hsq1 : (6969 / 10000 : ℝ) ^ 2 < 4857 / 10000 := by norm_num
  have hsq2 : (4858 / 10000 : ℝ) < (6970 / 10000 : ℝ) ^ 2 := by norm_num
  exact ⟨lt_sqrt_of_sq_lt_pos (by norm_num) (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-- Table 1, row 1 (`paper3.tex`, line 711): at $(y_0, \varepsilon, z_0) = (1, 0.025, 0.20)$,
$21408 < \tau_{\mathrm{rupt}} < 21412$ (Table 1 prints `21411.0`, exact value $\approx 21410.4$). -/
theorem benchmark_table1_eps0025 :
    21408 < ruptureTime 1 (1 / 40) (1 / 5) ∧ ruptureTime 1 (1 / 40) (1 / 5) < 21412 := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_sub_cbrt_table1_bounds
  rw [ruptureTime_def]
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (1 / 40 : ℝ) ^ 2) = 30720 := by norm_num
  rw [hpref]
  constructor <;> linarith

/-- Table 1, row 2 (`paper3.tex`, line 712) and Section 2(3) spacing density: at
$(y_0, \varepsilon, z_0) = (1, 0.050, 0.20)$, $5352 < \tau_{\mathrm{rupt}} < 5353$
(Table 1 prints `5353.7`, exact value $\approx 5352.6$) and
$\pi / \tau_{\mathrm{rupt}} < 10^{-3}$. -/
theorem benchmark_table1_eps0050 :
    5352 < ruptureTime 1 (1 / 20) (1 / 5) ∧
      ruptureTime 1 (1 / 20) (1 / 5) < 5353 ∧
      samplingSpacingRatio 1 (1 / 20) (1 / 5) < 1 / 1000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_sub_cbrt_table1_bounds
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (1 / 20 : ℝ) ^ 2) = 7680 := by norm_num
  have h1 : 5352 < ruptureTime 1 (1 / 20) (1 / 5) := by rw [ruptureTime_def, hpref]; linarith
  have h2 : ruptureTime 1 (1 / 20) (1 / 5) < 5353 := by rw [ruptureTime_def, hpref]; linarith
  have h3 : samplingSpacingRatio 1 (1 / 20) (1 / 5) < 1 / 1000 := by
    rw [samplingSpacingRatio_def, div_lt_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  exact ⟨h1, h2, h3⟩

/-- Table 1, row 3 (`paper3.tex`, line 713): at $(y_0, \varepsilon, z_0) = (1, 0.100, 0.20)$,
$1338 < \tau_{\mathrm{rupt}} < 1338.3$ (Table 1 prints `1338.2`). -/
theorem benchmark_table1_eps0100 :
    1338 < ruptureTime 1 (1 / 10) (1 / 5) ∧
      ruptureTime 1 (1 / 10) (1 / 5) < 13383 / 10 := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_sub_cbrt_table1_bounds
  rw [ruptureTime_def]
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (1 / 10 : ℝ) ^ 2) = 1920 := by norm_num
  rw [hpref]
  constructor <;> linarith

/-- Table 1, row 4 (`paper3.tex`, line 714): at $(y_0, \varepsilon, z_0) = (1, 0.150, 0.20)$,
$594.6 < \tau_{\mathrm{rupt}} < 594.9$ (Table 1 prints `594.8`). -/
theorem benchmark_table1_eps0150 :
    5946 / 10 < ruptureTime 1 (3 / 20) (1 / 5) ∧
      ruptureTime 1 (3 / 20) (1 / 5) < 5949 / 10 := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_sub_cbrt_table1_bounds
  rw [ruptureTime_def]
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (3 / 20 : ℝ) ^ 2) = 2560 / 3 := by norm_num
  rw [hpref]
  constructor <;> linarith

/-- Table 1, row 5 (`paper3.tex`, line 715): at $(y_0, \varepsilon, z_0) = (1, 0.200, 0.20)$,
$334.5 < \tau_{\mathrm{rupt}} < 334.6$ (Table 1 prints `334.5`). -/
theorem benchmark_table1_eps0200 :
    3345 / 10 < ruptureTime 1 (1 / 5) (1 / 5) ∧
      ruptureTime 1 (1 / 5) (1 / 5) < 3346 / 10 := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_sub_cbrt_table1_bounds
  rw [ruptureTime_def]
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (1 / 5 : ℝ) ^ 2) = 480 := by norm_num
  rw [hpref]
  constructor <;> linarith

/-- Section 3 and Section 4 benchmark (`paper3.tex`, lines 791, 871–874): at
$(y_0, \varepsilon, z_0) = (1, 0.08, 0.25)$, $1890 < \tau_{\mathrm{rupt}} < 1893$ and
$601 < n_{\mathrm{crit}} < 603$ (compared with the printed estimates $610$ and $650$ and the
numerical blow-up $\tau_{\mathrm{num}} \approx 668\pi$). -/
theorem benchmark_sec3_strong_nonlinearity :
    1890 < ruptureTime 1 (2 / 25) (1 / 4) ∧
      ruptureTime 1 (2 / 25) (1 / 4) < 1893 ∧
      601 < criticalRuptureIndex 1 (2 / 25) (1 / 4) ∧
      criticalRuptureIndex 1 (2 / 25) (1 / 4) < 603 := by
  have hC : ruptureParamC 1 (1 / 4) = 7 / 32 := benchmark_fig1_validity.1
  have hc_lo : (602 / 1000 : ℝ) < Real.signedCbrt (ruptureParamC 1 (1 / 4)) :=
    lt_signedCbrt_of_cube_lt (by rw [hC]; norm_num)
  have hc_hi : Real.signedCbrt (ruptureParamC 1 (1 / 4)) < (603 / 1000 : ℝ) :=
    signedCbrt_lt_of_lt_cube (by rw [hC]; norm_num)
  have hrad_lo : (397 / 1000 : ℝ) < 1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 4))) := by
    linarith
  have hrad_hi : 1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 4))) < (398 / 1000 : ℝ) := by
    linarith
  have hsq1 : (630 / 1000 : ℝ) ^ 2 < 397 / 1000 := by norm_num
  have hsq2 : (398 / 1000 : ℝ) < (631 / 1000 : ℝ) ^ 2 := by norm_num
  have hs_lo : (630 / 1000 : ℝ) <
      Real.sqrt (1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 4)))) :=
    lt_sqrt_of_sq_lt_pos (by norm_num) (by linarith)
  have hs_hi : Real.sqrt (1 * (1 - Real.signedCbrt (ruptureParamC 1 (1 / 4)))) <
      (631 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (2 / 25 : ℝ) ^ 2) = 3000 := by norm_num
  have ht_lo : 1890 < ruptureTime 1 (2 / 25) (1 / 4) := by rw [ruptureTime_def, hpref]; linarith
  have ht_hi : ruptureTime 1 (2 / 25) (1 / 4) < 1893 := by rw [ruptureTime_def, hpref]; linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hn_lo : 601 < criticalRuptureIndex 1 (2 / 25) (1 / 4) := by
    have hmul : Real.pi * 601 < Real.pi * criticalRuptureIndex 1 (2 / 25) (1 / 4) := by
      rw [← ruptureTime_eq_pi_mul_criticalRuptureIndex]
      linarith
    exact (mul_lt_mul_iff_right₀ Real.pi_pos).mp hmul
  have hn_hi : criticalRuptureIndex 1 (2 / 25) (1 / 4) < 603 := by
    have hmul : Real.pi * criticalRuptureIndex 1 (2 / 25) (1 / 4) < Real.pi * 603 := by
      rw [← ruptureTime_eq_pi_mul_criticalRuptureIndex]
      linarith
    exact (mul_lt_mul_iff_right₀ Real.pi_pos).mp hmul
  exact ⟨ht_lo, ht_hi, hn_lo, hn_hi⟩

/-! ### Compiling Counterexamples for Confirmed Source Discrepancies (`arXiv:2512.00121v1`) -/

/-- Erratum 1 equivalence (`paper3.tex`, line 89, Eq. (3)): the inverted square-root expression
$\frac{96 y_0^6}{5 \varepsilon^2}\sqrt{\frac{y_0}{y_0 - C^{1/3}}}$ agrees with Eq. (31)
`ruptureTime` (for $y_0 > 0$, $\varepsilon \ne 0$, $C < y_0^3$) if and only if
$y_0 - C^{1/3} = 1$. -/
theorem erratum_eq3_intro_formula_eq_iff {y₀ ε z₀ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    96 * y₀ ^ 6 / (5 * ε ^ 2) *
        Real.sqrt (y₀ / (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) =
      ruptureTime y₀ ε z₀ ↔ y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) = 1 := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
    calc
      Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
        Real.strictMono_signedCbrt hCy
      _ = y₀ := Real.signedCbrt_cube y₀
  have hdiff_pos : 0 < y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) := by linarith
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hpref : 96 * y₀ ^ 6 / (5 * ε ^ 2) ≠ 0 := by positivity
  rw [ruptureTime_def, mul_right_inj' hpref]
  have h1_nonneg : 0 ≤ y₀ / (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) := by positivity
  have h2_nonneg : 0 ≤ y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) := by positivity
  rw [Real.sqrt_inj h1_nonneg h2_nonneg]
  constructor <;> intro h
  · have hsq : (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) ^ 2 = 1 := by
      have hdiv : y₀ = y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) ^ 2 := by
        have h' := (div_eq_iff hdiff_pos.ne').mp h
        linarith
      nlinarith
    nlinarith
  · rw [h]
    ring

/-- Erratum 1 concrete counterexample (`paper3.tex`, line 89, Eq. (3)): at the benchmark
$(y_0, \varepsilon, z_0) = (1, 0.05, 0.20)$, the printed Eq. (3) formula exceeds the asymptotic
validity threshold $\tau_* = 7680$, whereas `ruptureTime` lies strictly below $5353$. -/
theorem erratum_eq3_intro_formula_counterexample :
    validityDomainTauStar 1 (1 / 20) <
        96 * (1 : ℝ) ^ 6 / (5 * (1 / 20 : ℝ) ^ 2) *
          Real.sqrt ((1 : ℝ) / (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5)))) ∧
      ruptureTime 1 (1 / 20) (1 / 5) < validityDomainTauStar 1 (1 / 20) := by
  have hC : ruptureParamC 1 (1 / 5) = 17 / 125 := by rw [ruptureParamC_def]; norm_num
  have hC0 : 0 < ruptureParamC 1 (1 / 5) := by rw [hC]; norm_num
  have hC1 : ruptureParamC 1 (1 / 5) < 1 ^ 3 := by rw [hC]; norm_num
  have hc0 : 0 < Real.signedCbrt (ruptureParamC 1 (1 / 5)) := Real.signedCbrt_pos_iff.mpr hC0
  have hc1 : Real.signedCbrt (ruptureParamC 1 (1 / 5)) < 1 :=
    signedCbrt_lt_of_lt_cube (by rw [hC]; norm_num)
  have hgt : 1 < (1 : ℝ) / (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5))) :=
    (one_lt_div (by linarith)).mpr (by linarith)
  have hsqrt : 1 < Real.sqrt ((1 : ℝ) / (1 - Real.signedCbrt (ruptureParamC 1 (1 / 5)))) :=
    Real.lt_sqrt_of_sq_lt (by simpa using hgt)
  have htau : validityDomainTauStar 1 (1 / 20) = 7680 := by
    rw [validityDomainTauStar_def]; norm_num
  have hpref : 96 * (1 : ℝ) ^ 6 / (5 * (1 / 20 : ℝ) ^ 2) = 7680 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [htau, hpref]
    linarith
  · rw [ruptureTime_lt_validityDomainTauStar_iff (by norm_num) (by norm_num) hC1]
    exact isAdmissibleRuptureParams_of_le_one (by norm_num) le_rfl hC0

/-- Erratum 2 concrete counterexample (`paper3.tex`, line 284 unnumbered display): substituting
$y_0^{2/3}$ for $y_0^{3/2}$ in the cubic denominator of $I_s(z, p, n)$ disagrees with both
`secularInvariant` and `initialInvariantConst` at the admissible sub-separatrix point
$(y_0, \varepsilon, z, p, n) = (4, 0, 1, 0, 0)$ (where $0 < z_0 = 1 < \frac{1}{2} y_0^{5/2} = 16$).
-/
theorem erratum_line284_exponent_counterexample :
    (0 : ℝ) < 4 ∧ (1 : ℝ) < (4 : ℝ) ^ ((5 : ℝ) / 2) / 2 ∧
      (4 : ℝ) * 0 ^ 2 + 4 * 1 ^ 2 + 2 * 1 ^ 3 / (3 * (4 : ℝ) ^ ((2 : ℝ) / 3)) ≠
        secularInvariant 4 0 1 0 0 := by
  have h16 : (4 : ℝ) ^ ((5 : ℝ) / 2) / 2 = 16 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨by norm_num, by rw [h16]; norm_num, ?_⟩
  rw [secularInvariant_zero_eps, unperturbedInvariant_def]
  have h432 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  intro hEq
  have hfrac : 2 / (3 * (4 : ℝ) ^ ((2 : ℝ) / 3)) = 2 / (3 * (8 : ℝ)) := by
    rw [h432] at hEq
    linarith
  have hden : (4 : ℝ) ^ ((2 : ℝ) / 3) = 8 := by
    have hne : (4 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hinv : (3 * (4 : ℝ) ^ ((2 : ℝ) / 3)) = 3 * 8 := by
      have := congrArg (fun t ↦ 2 / t) hfrac
      simpa using this
    linarith
  have hcube : ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 8 ^ (3 : ℕ) := congrArg (· ^ 3) hden
  have hlhs : ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 16 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs] at hcube
  norm_num at hcube

/-- Erratum 3 proof (`paper3.tex`, line 379, Eq. (25)): without restricting the domain of
minimization to $\sin(2\varphi) > 0$, the rupture index function $n(\varphi)$ is unbounded below
on $(0, 2\pi)$ (diverging to $-\infty$ as $\varphi \to \pi^-$ in the second quadrant), so no
unconstrained global minimum on $(0, 2\pi)$ exists. -/
theorem erratum_eq25_unbounded_below {y₀ ε z₀ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (M : ℝ) :
    ∃ φ ∈ Set.Ioo 0 (2 * Real.pi),
      Real.sin (2 * φ) ≠ 0 ∧ ruptureIndexFn y₀ ε z₀ φ < M := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
    calc
      Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
        Real.strictMono_signedCbrt hCy
      _ = y₀ := Real.signedCbrt_cube y₀
  set α := min (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) y₀
  have hα_pos : 0 < α := lt_min (by linarith) hy₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  set pref := 96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2)
  have hpref_pos : 0 < pref := by positivity
  set δ := min (Real.pi / 4) (pref * α / (4 * (|M| + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_b : δ ≤ pref * α / (4 * (|M| + 1)) := min_le_right _ _
  set φ := Real.pi - δ
  have hφ_mem : φ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  have h2δ_pos : 0 < 2 * δ := by linarith
  have h2δ_lt_pi : 2 * δ < Real.pi := by linarith
  have hsin_pos : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi h2δ_pos h2δ_lt_pi
  have hsin_lt : Real.sin (2 * δ) < 2 * δ := Real.sin_lt h2δ_pos
  have hsin2_eq : Real.sin (2 * φ) = -Real.sin (2 * δ) := by
    have harg : 2 * φ = 2 * Real.pi - 2 * δ := by dsimp [φ]; ring
    rw [harg, Real.sin_two_pi_sub]
  have hsin2_ne : Real.sin (2 * φ) ≠ 0 := by rw [hsin2_eq]; exact neg_ne_zero.mpr hsin_pos.ne'
  refine ⟨φ, hφ_mem, hsin2_ne, ?_⟩
  have hnum_ge : α ≤ y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
    by_cases hc : 0 ≤ Real.signedCbrt (ruptureParamC y₀ z₀)
    · have hle : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤
          Real.signedCbrt (ruptureParamC y₀ z₀) := by nlinarith [Real.cos_sq_le_one φ]
      have hα1 : α ≤ y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) := min_le_left _ _
      linarith
    · push Not at hc
      have hnp : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
      have hα2 : α ≤ y₀ := min_le_right _ _
      linarith
  have hred_le : reducedRuptureFn y₀ z₀ φ ≤ -α / Real.sin (2 * δ) := by
    rw [reducedRuptureFn_def, hsin2_eq, div_neg, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hnum_ge hsin_pos.le)
  have hfrac_lt : -α / Real.sin (2 * δ) < -α / (2 * δ) := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hα_pos hsin_pos hsin_lt
  have hmul_le : pref * (-α / (2 * δ)) ≤ -(|M| + 1) := by
    have h1 : 4 * (|M| + 1) * δ ≤ pref * α := (le_div_iff₀' (by positivity : 0 < 4 * (|M| + 1))).mp
      hδ_le_b
    have h2 : 2 * (|M| + 1) ≤ pref * α / (2 * δ) := by
      rw [le_div_iff₀ h2δ_pos]
      linarith
    have h3 : pref * (-α / (2 * δ)) = -(pref * α / (2 * δ)) := by ring
    linarith [abs_nonneg M]
  have hlt_M : -(|M| + 1) < M := by linarith [neg_abs_le M]
  have hn_eq : ruptureIndexFn y₀ ε z₀ φ = pref * reducedRuptureFn y₀ z₀ φ := rfl
  rw [hn_eq]
  have h1 : pref * reducedRuptureFn y₀ z₀ φ ≤ pref * (-α / Real.sin (2 * δ)) :=
    mul_le_mul_of_nonneg_left hred_le hpref_pos.le
  have h2 : pref * (-α / Real.sin (2 * δ)) < pref * (-α / (2 * δ)) :=
    mul_lt_mul_of_pos_left hfrac_lt hpref_pos
  linarith

/-- Erratum 4(a) counterexample (`paper3.tex`, lines 496–500, Criterion 2): at
$(y_0, \varepsilon, z_0) = (1, 0.05, 0.20)$ (with $z_0 > 0$), Criterion 2 states that branches
with $z < 0$ are ruled out for $z_0 > 0$, yet every real double root with $\cos\varphi \ne 0$
(and specifically the physical branch `critAngleQ3`) satisfies $z = r^*\cos\varphi < 0$. -/
theorem erratum_criterion2_positive_z0_counterexample :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < (1 : ℝ) ^ ((5 : ℝ) / 2) / 2 ∧
      0 < ruptureIndexFn 1 (1 / 20) (1 / 5) (critAngleQ3 1 (1 / 5)) ∧
      0 < radialRuptureRadius 1 (1 / 5) (critAngleQ3 1 (1 / 5)) ∧
      ruptureCartesianZ 1 (1 / 5) (critAngleQ3 1 (1 / 5)) < 0 ∧
      ∀ φ : ℝ, Real.cos φ ≠ 0 → ruptureCartesianZ 1 (1 / 5) φ < 0 := by
  have hC0 : 0 < ruptureParamC 1 (1 / 5) := ruptureParamC_pos_of_pos (by norm_num) (by norm_num)
  have hC1 : ruptureParamC 1 (1 / 5) < 1 ^ 3 := by rw [ruptureParamC_def]; norm_num
  obtain ⟨_, hn_pos, hr_pos⟩ := critAngleQ3_branch_signs (y₀ := 1) (ε := 1 / 20) (z₀ := 1 / 5)
    (by norm_num) (by norm_num) hC0 hC1
  have hz_neg := ruptureCartesianZ_critAngleQ3_neg (y₀ := 1) (z₀ := 1 / 5) (by norm_num) hC0 hC1
  refine ⟨by norm_num, by norm_num, hn_pos, hr_pos, hz_neg, fun φ hcos ↦ ?_⟩
  rw [ruptureCartesianZ_eq_of_cos_ne_zero hcos]
  have hc0 : 0 < Real.signedCbrt (ruptureParamC 1 (1 / 5)) := Real.signedCbrt_pos_iff.mpr hC0
  have h1 : (1 : ℝ) ^ ((3 : ℝ) / 2) = 1 := by norm_num
  linarith

/-- Erratum 4(b) counterexample (`paper3.tex`, lines 588–589): the rupture mechanism does not
reverse to $z > 0$ for sub-separatrix negative initial values $z_0 \in (-y_0^{5/2}, 0)$. At
$(y_0, \varepsilon, z_0) = (1, 0.05, -0.20)$, we still have $D < 0$, $0 < C < 1$, physical Q3
branch signs $n(\varphi_{\mathrm{Q3}}) > 0$ and $r^*(\varphi_{\mathrm{Q3}}) > 0$, and
negative-$z$ rupture $z = r^*\cos\varphi_{\mathrm{Q3}} < 0$. -/
theorem erratum_negative_z0_symmetry_counterexample :
    -(1 : ℝ) ^ ((5 : ℝ) / 2) < -(1 / 5) ∧ (-(1 / 5) : ℝ) < 0 ∧
      cubicCoeffD 1 (-(1 / 5)) < 0 ∧
      0 < ruptureParamC 1 (-(1 / 5)) ∧
      ruptureParamC 1 (-(1 / 5)) < 1 ^ 3 ∧
      0 < ruptureIndexFn 1 (1 / 20) (-(1 / 5)) (critAngleQ3 1 (-(1 / 5))) ∧
      0 < radialRuptureRadius 1 (-(1 / 5)) (critAngleQ3 1 (-(1 / 5))) ∧
      ruptureCartesianZ 1 (-(1 / 5)) (critAngleQ3 1 (-(1 / 5))) < 0 := by
  have hD : cubicCoeffD 1 (-(1 / 5)) < 0 := by rw [cubicCoeffD_def]; norm_num
  have hC : ruptureParamC 1 (-(1 / 5)) = 13 / 125 := by rw [ruptureParamC_def]; norm_num
  have hC0 : 0 < ruptureParamC 1 (-(1 / 5)) := by rw [hC]; norm_num
  have hC1 : ruptureParamC 1 (-(1 / 5)) < 1 ^ 3 := by rw [hC]; norm_num
  obtain ⟨_, hn_pos, hr_pos⟩ :=
    critAngleQ3_branch_signs (y₀ := 1) (ε := 1 / 20) (z₀ := -(1 / 5))
      (by norm_num) (by norm_num) hC0 hC1
  have hz_neg :=
    ruptureCartesianZ_critAngleQ3_neg (y₀ := 1) (z₀ := -(1 / 5)) (by norm_num) hC0 hC1
  exact ⟨by norm_num, by norm_num, hD, hC0, hC1, hn_pos, hr_pos, hz_neg⟩

end Papers.arxiv_2512_00121
