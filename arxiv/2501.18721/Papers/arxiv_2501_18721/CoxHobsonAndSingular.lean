module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2501_18721.SublinearUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Explicit $\alpha = 2$ Cox--Hobson Solution and Singular Zero-Data Solution (16)

Formalization of the explicit $\alpha = 2$ identity-data solution $U_b$ (Johnson--Helms /
Cox--Hobson) and the singular zero-data solution (16) $U_\nu$ (Sections 5.3--5.4) of
Ekaterina A. Ladykova and Olga S. Rozanova, *On non-uniqueness in the option valuation problem*
(`arXiv:2501.18721v1`):

1. **Johnson--Helms / Cox--Hobson $\alpha = 2$ explicit identity-data solution $U_b$** (Section 5.3,
   `main.tex` L392--399): `cevCoxHobsonSol`, its equivalence with `cdf (gaussianReal 0 1)` and
   `cevIdSol σ 2`, uniform boundedness for $t > 0$, and non-uniqueness against
   $U_{\mathrm{st}} = x$.
2. **Singular zero-data solution (16) $U_\nu$** (Sections 5.3--5.4, `main.tex`
   L413--419, L433--434): refutation of the literal denominator $\nu^2$ in (16)
   (`printedCEVSingularSol` vs. `cevSingularSol`), Cauchy verification and $\sup_x U_\nu(t, x) \to
   +\infty$ blow-up for $\alpha > 1$, and refutation of the $\alpha < 1$ blow-up and
   non-integrability claims.

## Main declarations

- `Papers.arxiv_2501_18721.cevCoxHobsonSol`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_eq_cdf`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_eq_cevIdSol`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_isCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_pos_and_lt_self`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_bdd`.
- `Papers.arxiv_2501_18721.printedCEVSingularSol`,
  `Papers.arxiv_2501_18721.cevSingularSol`,
  `Papers.arxiv_2501_18721.not_solvesCEVPDEOn_printedCEVSingularSol`,
  `Papers.arxiv_2501_18721.cevSingularSol_solvesCEVPDEOn`,
  `Papers.arxiv_2501_18721.cevSingularSol_isCEVCauchySol_of_one_lt`,
  `Papers.arxiv_2501_18721.cevSingularSol_blowup_sup_of_one_lt`,
  `Papers.arxiv_2501_18721.tendsto_cevSingularSol_nhdsGT_zero_space_of_lt_one`,
  `Papers.arxiv_2501_18721.cevSingularSol_uniform_bdd_of_half_le_lt_one`,
  `Papers.arxiv_2501_18721.intervalIntegrable_cevSingularSol_of_lt_one`.

## Source correspondence

- **Section 5.3 ($\alpha = 2$ explicit solution $U_b$ and (16))**
  (`main.tex` L392--399, L413--419):
  `Papers.arxiv_2501_18721.cevCoxHobsonSol`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_isCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.cevCoxHobsonSol_bdd`,
  `Papers.arxiv_2501_18721.cevSingularSol`,
  `Papers.arxiv_2501_18721.cevSingularSol_isCEVCauchySol_of_one_lt`,
  `Papers.arxiv_2501_18721.cevSingularSol_blowup_sup_of_one_lt`.
- **Section 5.4 ($\alpha < 1$ remarks on (16))**
  (`main.tex` L433--434):
  `Papers.arxiv_2501_18721.tendsto_cevSingularSol_nhdsGT_zero_space_of_lt_one`,
  `Papers.arxiv_2501_18721.cevSingularSol_uniform_bdd_of_half_le_lt_one`,
  `Papers.arxiv_2501_18721.intervalIntegrable_cevSingularSol_of_lt_one`.

## Formalization notes

- **Section 5.3, eq. (16), line 415 of `arXiv:2501.18721v1`**: The printed exponential
  places $\nu^2$ in the denominator (`2 x^{-1/\nu} / (\sigma^2 \nu^2 t)`) instead of the numerator
  (`2 \nu^2 x^{-1/\nu} / (\sigma^2 t)`), failing the CEV PDE
  (`not_solvesCEVPDEOn_printedCEVSingularSol`).
- **Sections 5.3--5.4, lines 417--419 and 433--434**: For $\alpha < 1$, `cevSingularSol` does not
  vanish at $x = 0^+$ (`tendsto_cevSingularSol_nhdsGT_zero_space_of_lt_one`), is bounded and
  integrable near $x = 0$ for fixed $t > 0$ (`intervalIntegrable_cevSingularSol_of_lt_one`), and
  for $1/2 \le \alpha < 1$ stays uniformly bounded on $(0, T] \times (0, \infty)$ without
  $t \to 0^+$ supremum blow-up (`cevSingularSol_uniform_bdd_of_half_le_lt_one`).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Section 5.3: Explicit $\alpha = 2$ Solution $U_b$ (`Johnson--Helms / Cox--Hobson`) -/

/-- Explicit $\alpha = 2$ non-uniqueness solution
$U_b(t, x) = x (1 - 2 \Phi(-1 / (\sigma x \sqrt{t})))$ for identity initial data $\Phi(x) = x$
(Section 5.3, `main.tex` L394). -/
def cevCoxHobsonSol (σ t x : ℝ) : ℝ :=
  if t ≤ 0 then x
  else if x ≤ 0 then 0
  else x * (1 - 2 * gaussianQ (1 / (σ * x * Real.sqrt t)))

/-- Unfolding formula for `cevCoxHobsonSol`. -/
theorem cevCoxHobsonSol_def (σ t x : ℝ) :
    cevCoxHobsonSol σ t x =
      if t ≤ 0 then x
      else if x ≤ 0 then 0
      else x * (1 - 2 * gaussianQ (1 / (σ * x * Real.sqrt t))) := by rfl

/-- Simp/grind unfolding formula for `cevCoxHobsonSol`. -/
@[simp, grind =]
theorem cevCoxHobsonSol_apply (σ t x : ℝ) :
    cevCoxHobsonSol σ t x =
      if t ≤ 0 then x
      else if x ≤ 0 then 0
      else x * (1 - 2 * gaussianQ (1 / (σ * x * Real.sqrt t))) := by rfl

/-- Evaluation of `cevCoxHobsonSol` for $t \le 0$. -/
theorem cevCoxHobsonSol_of_nonpos_time (σ : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    cevCoxHobsonSol σ t x = x := by simp [ht]

/-- Evaluation of `cevCoxHobsonSol` for $t > 0$ and $x \le 0$. -/
theorem cevCoxHobsonSol_of_pos_of_nonpos (σ : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    cevCoxHobsonSol σ t x = 0 := by simp [not_le.mpr ht, hx]

/-- Evaluation of `cevCoxHobsonSol` for $t > 0$ and $x > 0$. -/
theorem cevCoxHobsonSol_of_pos_of_pos (σ : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cevCoxHobsonSol σ t x = x * (1 - 2 * gaussianQ (1 / (σ * x * Real.sqrt t))) := by
  simp [not_le.mpr ht, not_le.mpr hx]

/-- Identification of `cevCoxHobsonSol` with the standard normal CDF formula
$x (1 - 2 \Phi(-1 / (\sigma x \sqrt{t})))$ for $t > 0$ and $x > 0$. -/
theorem cevCoxHobsonSol_eq_cdf (σ : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cevCoxHobsonSol σ t x =
      x * (1 - 2 * cdf (gaussianReal 0 1) (-(1 / (σ * x * Real.sqrt t)))) := by
  rw [cevCoxHobsonSol_of_pos_of_pos σ ht hx, ← gaussianQ_eq_cdf_neg]

/-- For $\sigma > 0$, `cevCoxHobsonSol σ t x` equals the general supercritical identity-data
convolution solution `cevIdSol σ 2 t x` for all $t, x \in \mathbb{R}$. -/
theorem cevCoxHobsonSol_eq_cevIdSol {σ : ℝ} (hσ : 0 < σ) (t x : ℝ) :
    cevCoxHobsonSol σ t x = cevIdSol σ 2 t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cevCoxHobsonSol_of_nonpos_time σ ht, cevIdSol_of_nonpos_time σ 2 ht]
  · rcases le_or_gt x 0 with hx | hx
    · rw [cevCoxHobsonSol_of_pos_of_nonpos σ ht hx, cevIdSol_of_pos_of_nonpos σ 2 ht hx]
    · rw [cevCoxHobsonSol_of_pos_of_pos σ ht hx, cevIdSol_of_pos_of_pos σ 2 ht hx]
      have hnu : fellerNu 2 = 1 / 2 := by rw [fellerNu_def]; norm_num
      have hcoord : fellerCoord σ 2 x / (2 * t) = (1 / (σ * x * Real.sqrt (2 * t))) ^ 2 := by
        rw [fellerCoord_def, show (2 : ℝ) * (1 - 2) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hx.le, Real.rpow_natCast, show (1 - (2 : ℝ)) ^ 2 = 1 by norm_num,
          div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * t)]
        field_simp [hσ.ne', hx.ne', ht.ne']
      have harg : (1 / (σ * x * Real.sqrt t)) / Real.sqrt 2 = 1 / (σ * x * Real.sqrt (2 * t)) := by
        rw [Real.sqrt_mul zero_le_two t, mul_comm (Real.sqrt 2) (Real.sqrt t)]
        field_simp [hσ.ne', hx.ne', (Real.sqrt_pos.mpr ht).ne',
          (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [hnu, hcoord, gaussianQ_eq_erfc_div_two, harg,
        show 1 - 2 * (TauCeti.Real.erfc (1 / (σ * x * Real.sqrt (2 * t))) / 2) =
          TauCeti.Real.erf (1 / (σ * x * Real.sqrt (2 * t))) by
          rw [TauCeti.Real.erfc_def]; ring,
        TauCeti.Real.erf_eq_regularizedGamma_half_sq (by positivity)]

/-- For $\sigma > 0$, `cevCoxHobsonSol σ` is a closed-half-line classical CEV Cauchy solution for
$\alpha = 2$ with identity initial data $\Phi(x) = x$. -/
theorem cevCoxHobsonSol_isCEVClosedCauchySol {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    IsCEVClosedCauchySol σ 2 T id (cevCoxHobsonSol σ) := by
  have heq : cevCoxHobsonSol σ = cevIdSol σ 2 :=
    funext fun t ↦ funext (cevCoxHobsonSol_eq_cevIdSol hσ t)
  rw [heq]
  exact cevIdSol_isCEVClosedCauchySol hσ (by norm_num) T

/-- For $\sigma > 0$, $t > 0$, and $x > 0$, `cevCoxHobsonSol σ t x` coincides with the CEV
fundamental-solution convolution `cevConvolutionSol σ 2 id t x`. -/
theorem cevCoxHobsonSol_eq_cevConvolutionSol {σ t x : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hx : 0 < x) :
    cevCoxHobsonSol σ t x = cevConvolutionSol σ 2 id t x := by
  rw [cevCoxHobsonSol_eq_cevIdSol hσ, cevIdSol_eq_cevConvolutionSol hσ (by norm_num) ht hx]

/-- For $\sigma > 0$, $t > 0$, and $x > 0$, `0 < cevCoxHobsonSol σ t x < x`, exhibiting
non-uniqueness against the stationary identity solution `fun _ x ↦ x`. -/
theorem cevCoxHobsonSol_pos_and_lt_self {σ t x : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hx : 0 < x) :
    0 < cevCoxHobsonSol σ t x ∧ cevCoxHobsonSol σ t x < x := by
  rw [cevCoxHobsonSol_eq_cevIdSol hσ]
  refine ⟨?_, cevIdSol_lt_self (by norm_num) ht hx⟩
  rw [cevIdSol_of_pos_of_pos σ 2 ht hx, show fellerNu 2 = 1 / 2 by rw [fellerNu_def]; norm_num]
  exact mul_pos hx (TauCeti.regularizedGamma_pos (by norm_num)
    (div_pos (fellerCoord_pos hσ (by norm_num) hx) (by positivity)))

/-- **Uniform spatial boundedness of $U_b$ for $t > 0$ (`main.tex` L397)**: for $\sigma > 0$,
$t > 0$, and all $x \ge 0$, $|U_b(t, x)| \le \sqrt{2 / \pi} / (\sigma \sqrt{t})$. -/
theorem cevCoxHobsonSol_bdd {σ t x : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hx : 0 ≤ x) :
    |cevCoxHobsonSol σ t x| ≤ Real.sqrt (2 / Real.pi) / (σ * Real.sqrt t) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [cevCoxHobsonSol_of_pos_of_nonpos σ ht le_rfl, abs_zero]
    positivity
  · rw [abs_of_pos (cevCoxHobsonSol_pos_and_lt_self hσ ht hx_pos).1,
      cevCoxHobsonSol_eq_cevConvolutionSol hσ ht hx_pos]
    have hint := integral_mul_cevFundSol_Ioi_eta_le_const_of_one_lt hσ (by norm_num : (1 : ℝ) < 2)
      ht hx_pos
    have hnu : fellerNu 2 = 1 / 2 := by rw [fellerNu_def]; norm_num
    have hgam32 : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]; ring
    rw [hnu, show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, hgam32] at hint
    have hval : (2 * (1 / 2 : ℝ) ^ 2 / (σ ^ 2 * t)) ^ (1 / 2 : ℝ) / (Real.sqrt Real.pi / 2) =
        Real.sqrt (2 / Real.pi) / (σ * Real.sqrt t) := by
      rw [← Real.sqrt_eq_rpow, show 2 * (1 / 2 : ℝ) ^ 2 / (σ ^ 2 * t) = (2 * σ ^ 2 * t)⁻¹ by ring,
        Real.sqrt_inv, Real.sqrt_mul (by positivity) t, Real.sqrt_mul zero_le_two (σ ^ 2),
        Real.sqrt_sq hσ.le, Real.sqrt_div zero_le_two]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [hσ.ne', hs2, hsp, hst]
      rw [Real.sq_sqrt zero_le_two]
    rw [cevConvolutionSol_def]
    exact hint.trans_eq hval

/-! ### 2. Sections 5.3--5.4: Singular Solution (16) $U_\nu$ and Formalization Notes -/

/-- Literal printed singular formula (16) of `arXiv:2501.18721v1` (line 415), which
places $\nu^2$ in the denominator rather than the numerator. -/
def printedCEVSingularSol (σ α t x : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else t ^ (-fellerNu α - 1) *
    Real.exp (-(2 * x ^ (-1 / fellerNu α)) / (σ ^ 2 * fellerNu α ^ 2 * t))

/-- Unfolding formula for `printedCEVSingularSol`. -/
theorem printedCEVSingularSol_def (σ α t x : ℝ) :
    printedCEVSingularSol σ α t x =
      if t ≤ 0 then 0
      else t ^ (-fellerNu α - 1) *
        Real.exp (-(2 * x ^ (-1 / fellerNu α)) / (σ ^ 2 * fellerNu α ^ 2 * t)) := by rfl

/-- Simp/grind unfolding formula for `printedCEVSingularSol`. -/
@[simp, grind =]
theorem printedCEVSingularSol_apply (σ α t x : ℝ) :
    printedCEVSingularSol σ α t x =
      if t ≤ 0 then 0
      else t ^ (-fellerNu α - 1) *
        Real.exp (-(2 * x ^ (-1 / fellerNu α)) / (σ ^ 2 * fellerNu α ^ 2 * t)) := by rfl

/-- Corrected singular zero-data CEV solution $U_\nu(t, x) = t^{-\nu - 1}
\exp(-2 \nu^2 x^{-1/\nu} / (\sigma^2 t))$, obtained by pulling back `fellerSingularSol` along
`fellerCoord σ α`. -/
def cevSingularSol (σ α t x : ℝ) : ℝ :=
  fellerSingularSol α t (fellerCoord σ α x)

/-- Unfolding formula for `cevSingularSol`. -/
theorem cevSingularSol_def (σ α t x : ℝ) :
    cevSingularSol σ α t x = fellerSingularSol α t (fellerCoord σ α x) := by rfl

/-- Simp/grind unfolding formula for `cevSingularSol`. -/
@[simp, grind =]
theorem cevSingularSol_apply (σ α t x : ℝ) :
    cevSingularSol σ α t x = fellerSingularSol α t (fellerCoord σ α x) := by rfl

/-- Evaluation of `cevSingularSol` for $t \le 0$. -/
theorem cevSingularSol_of_nonpos_time (σ α : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    cevSingularSol σ α t x = 0 := by simp [ht]

/-- Explicit closed form of `cevSingularSol` for $\sigma \ne 0$, $\alpha \ne 1$, and $t > 0$. -/
theorem cevSingularSol_of_pos {σ α t : ℝ} (hσ : σ ≠ 0) (hα : α ≠ 1) (ht : 0 < t) (x : ℝ) :
    cevSingularSol σ α t x =
      t ^ (-fellerNu α - 1) *
        Real.exp (-(2 * fellerNu α ^ 2 * x ^ (-1 / fellerNu α)) / (σ ^ 2 * t)) := by
  rw [cevSingularSol_def, fellerSingularSol_of_pos α ht, fellerCoord_eq_nu_form hα]
  congr 2; field_simp [hσ, ht.ne']; ring

/-- **Formalization note (eq. (16), `main.tex` line 415)**: At $\sigma = 1$ and $\alpha = 2$
($\nu = 1/2$), the literal printed formula `printedCEVSingularSol 1 2` with $\nu^2$ in the
denominator fails the forward CEV PDE on $(0, \infty) \times (0, \infty)$. -/
theorem not_solvesCEVPDEOn_printedCEVSingularSol :
    ¬ SolvesCEVPDEOn 1 2 (Set.Ioi 0) (printedCEVSingularSol 1 2) := by
  intro hpde
  rw [solvesCEVPDEOn_iff] at hpde
  have h1 := hpde 1 one_pos 1 one_pos
  have hnu : fellerNu 2 = 1 / 2 := by rw [fellerNu_def]; norm_num
  have hdt : HasDerivAt (fun s : ℝ ↦ printedCEVSingularSol 1 2 s 1)
      ((13 / 2 : ℝ) * Real.exp (-8)) 1 := by
    have hev : (fun s : ℝ ↦ printedCEVSingularSol 1 2 s 1) =ᶠ[𝓝 (1 : ℝ)]
        fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ)) * Real.exp (-8 / s) := by
      filter_upwards [Ioi_mem_nhds one_pos] with s (hs : 0 < s)
      simp only [printedCEVSingularSol_apply, not_le.mpr hs, ↓reduceIte, hnu, Real.one_rpow]
      congr 2 <;> ring_nf
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ)) 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl one_ne_zero)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-8 / s)) (8 * Real.exp (-8)) 1 := by
      have harg : HasDerivAt (fun s : ℝ ↦ -8 / s) 8 1 := by
        simpa using ((hasDerivAt_inv one_ne_zero).const_mul (-8 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by ring)
      simpa [mul_comm] using harg.exp
    refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Real.one_rpow, div_one, one_mul]; ring
  have hdx_fn : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (printedCEVSingularSol 1 2 1)
        (16 * x ^ (-3 : ℝ) * Real.exp (-8 * x ^ (-2 : ℝ))) x := by
    intro x hx
    have heq : printedCEVSingularSol 1 2 1 =ᶠ[𝓝 x]
        fun z : ℝ ↦ Real.exp (-8 * z ^ (-2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with z _
      simp only [printedCEVSingularSol_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, hnu]
      norm_num
      ring
    have hpow : HasDerivAt (fun z : ℝ ↦ -8 * z ^ (-2 : ℝ)) (16 * x ^ (-3 : ℝ)) x := by
      refine ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hx.ne')).const_mul
        (-8)).congr_deriv ?_
      rw [show (-2 : ℝ) - 1 = -3 by ring]; ring
    exact (hpow.exp.congr_of_eventuallyEq heq).congr_deriv (by ring)
  have hdxx : HasDerivAt (deriv (printedCEVSingularSol 1 2 1)) (208 * Real.exp (-8)) 1 := by
    have heq : deriv (printedCEVSingularSol 1 2 1) =ᶠ[𝓝 (1 : ℝ)]
        fun z : ℝ ↦ 16 * z ^ (-3 : ℝ) * Real.exp (-8 * z ^ (-2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds one_pos] with z hz using (hdx_fn hz).deriv
    have h1d : HasDerivAt (fun z : ℝ ↦ 16 * z ^ (-3 : ℝ)) (-48 : ℝ) 1 :=
      ((Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl one_ne_zero)).const_mul
        (16 : ℝ)).congr_deriv (by norm_num)
    have h2d : HasDerivAt (fun z : ℝ ↦ Real.exp (-8 * z ^ (-2 : ℝ))) (16 * Real.exp (-8)) 1 := by
      have hpow : HasDerivAt (fun z : ℝ ↦ -8 * z ^ (-2 : ℝ)) 16 1 :=
        ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl one_ne_zero)).const_mul
          (-8 : ℝ)).congr_deriv (by norm_num)
      simpa [mul_comm] using hpow.exp
    refine ((h1d.mul h2d).congr_of_eventuallyEq heq).congr_deriv ?_
    norm_num; ring
  have hEq := h1.2.2.2
  rw [hdt.deriv, cevOp_def, hdxx.deriv] at hEq
  norm_num at hEq
  linarith [Real.exp_pos (-8 : ℝ)]

/-- For $\sigma > 0$ and $\alpha \ne 1$, the corrected `cevSingularSol σ α` solves the forward
zero-rate CEV PDE on $(0, \infty) \times (0, \infty)$. -/
theorem cevSingularSol_solvesCEVPDEOn {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) :
    SolvesCEVPDEOn σ α (Set.Ioi 0) (cevSingularSol σ α) :=
  (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr (fellerSingularSol_solvesFellerEqOn hα)

/-- Positivity and uniform-in-$x$ upper bound $0 < U_\nu(t, x) \le t^{-\nu - 1}$ for $t > 0$ and
$x > 0$. -/
theorem cevSingularSol_pos_and_le {σ α t x : ℝ} (hσ : 0 < σ) (hα : α ≠ 1)
    (ht : 0 < t) (hx : 0 < x) :
    0 < cevSingularSol σ α t x ∧ cevSingularSol σ α t x ≤ t ^ (-fellerNu α - 1) := by
  rw [cevSingularSol_def, fellerSingularSol_of_pos α ht]
  have hy := fellerCoord_pos hσ hα hx
  refine ⟨mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _), ?_⟩
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos ht _).le
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) (by positivity)))

/-- For $\sigma > 0$ and $\alpha > 1$, `cevSingularSol σ α` is a classical CEV Cauchy solution with
identically zero initial data on $[0, T] \times (0, \infty)$ (`main.tex` L414--418). -/
theorem cevSingularSol_isCEVCauchySol_of_one_lt {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) (T : ℝ) :
    IsCEVCauchySol σ α T (fun _ ↦ 0) (cevSingularSol σ α) := by
  refine isCEVCauchySol_iff.mpr ⟨?_, (cevSingularSol_solvesCEVPDEOn hσ hα.ne').mono
    Set.Ioo_subset_Ioi_self, fun x _ ↦ cevSingularSol_of_nonpos_time σ α le_rfl x⟩
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  change t₀ ∈ Set.Icc (0 : ℝ) T at ht₀
  change (0 : ℝ) < x₀ at hx₀
  rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · have hbot : ContinuousWithinAt (Function.uncurry (cevSingularSol σ α))
        ({(0 : ℝ)} ×ˢ Set.Ioi 0) (0, x₀) := by
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]
      rw [cevSingularSol_of_nonpos_time σ α le_rfl]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ⟨s, z⟩ ⟨hs, _⟩ ↦
        (cevSingularSol_of_nonpos_time σ α (Set.mem_singleton_iff.mp hs).le z).symm)
    have htop : ContinuousWithinAt (Function.uncurry (cevSingularSol σ α))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) (0, x₀) := by
      set ymin := fellerCoord σ α (2 * x₀)
      have hymin : 0 < ymin := fellerCoord_pos hσ hα.ne' (by positivity)
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(fellerNu α + 1)) * Real.exp (-(ymin / 2) / t))
          (𝓝[>] 0) (𝓝 0) := by
        obtain ⟨n, hn⟩ := exists_nat_ge (fellerNu α + 1)
        have hu : Tendsto (fun t : ℝ ↦ (ymin / 2) / t) (𝓝[>] 0) atTop := by
          simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hymin)
        have hdom : Tendsto (fun t : ℝ ↦ (ymin / 2) ^ (-(fellerNu α + 1)) *
            (((ymin / 2) / t) ^ n * Real.exp (-((ymin / 2) / t)))) (𝓝[>] 0) (𝓝 0) := by
          have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu).const_mul
            ((ymin / 2) ^ (-(fellerNu α + 1)))
          rw [mul_zero] at h
          exact h.congr fun _ ↦ rfl
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
          (eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ by positivity) ?_
        filter_upwards [hu.eventually_ge_atTop 1, self_mem_nhdsWithin] with t ht1 (ht : 0 < t)
        have hsplit : t ^ (-(fellerNu α + 1)) = (ymin / 2) ^ (-(fellerNu α + 1)) *
            ((ymin / 2) / t) ^ (fellerNu α + 1) := by
          conv_lhs => rw [show t = (ymin / 2) * ((ymin / 2) / t)⁻¹ by
            field_simp [hymin.ne', ht.ne']]
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), neg_neg]
        rw [hsplit, mul_assoc, show -(ymin / 2) / t = -((ymin / 2) / t) by ring]
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le ht1 hn).trans_eq (Real.rpow_natCast _ n)
      have hfst : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x₀)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.continuousWithinAt.tendsto,
          eventually_nhdsWithin_of_forall fun _ hp ↦ hp.1⟩
      have ht_lim : Tendsto (fun p : ℝ × ℝ ↦ p.1 ^ (-fellerNu α - 1) * Real.exp (-ymin / (2 * p.1)))
          (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x₀)) (𝓝 0) :=
        (h1.comp hfst).congr fun p ↦ by
          dsimp only [Function.comp_def]
          rw [show -fellerNu α - 1 = -(fellerNu α + 1) by ring,
            show -ymin / (2 * p.1) = -(ymin / 2) / p.1 by ring]
      have hmem2 : ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x₀), p.2 < 2 * x₀ :=
        (continuousAt_snd (p := ((0, x₀) : ℝ × ℝ))).continuousWithinAt.eventually
          (isOpen_Iio.mem_nhds (show ((0, x₀) : ℝ × ℝ).2 < 2 * x₀ by dsimp only; linarith))
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]
      rw [cevSingularSol_of_nonpos_time σ α le_rfl]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hmem2, self_mem_nhdsWithin] with ⟨t, x⟩ hx2 ⟨(ht : 0 < t), (hx : 0 < x)⟩
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_pos (cevSingularSol_pos_and_le hσ hα.ne' ht hx).1,
        cevSingularSol_def, fellerSingularSol_of_pos α ht]
      have hy_ge : ymin ≤ fellerCoord σ α x := by
        dsimp only [ymin]; rw [fellerCoord_def, fellerCoord_def]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx (le_of_lt hx2) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg hy_ge) (by positivity))) (Real.rpow_pos_of_pos ht _).le
    have hunion : Set.Icc (0 : ℝ) T ×ˢ Set.Ioi (0 : ℝ) ⊆
        ({(0 : ℝ)} ×ˢ Set.Ioi 0) ∪ (Set.Ioi 0 ×ˢ Set.Ioi 0) := fun ⟨s, z⟩ ⟨hs, hz⟩ ↦
      hs.1.eq_or_lt.elim (fun h ↦ Or.inl ⟨h.symm, hz⟩) fun h ↦ Or.inr ⟨h, hz⟩
    exact (hbot.union htop).mono hunion
  · have hcont_at : ContinuousAt (Function.uncurry (cevSingularSol σ α)) (t₀, x₀) := by
      have hhe : (Function.uncurry (cevSingularSol σ α)) =ᶠ[𝓝 (t₀, x₀)]
          fun p : ℝ × ℝ ↦ p.1 ^ (-fellerNu α - 1) *
            Real.exp (-fellerCoord σ α p.2 / (2 * p.1)) := by
        filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ht₀_pos, hx₀⟩] with ⟨s, z⟩ ⟨hs, _⟩
        exact fellerSingularSol_of_pos α hs _
      refine ContinuousAt.congr ?_ hhe.symm
      have hf : ContinuousAt (fun p : ℝ × ℝ ↦ fellerCoord σ α p.2) (t₀, x₀) := by
        rw [show (fun p : ℝ × ℝ ↦ fellerCoord σ α p.2) =
            fun p : ℝ × ℝ ↦ p.2 ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
          funext fun p ↦ fellerCoord_def σ α p.2]
        exact (continuousAt_snd.rpow_const (Or.inl hx₀.ne')).div_const _
      exact (continuousAt_fst.rpow_const (Or.inl ht₀_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (hf.neg.div (continuousAt_const.mul continuousAt_fst) (by positivity)))
    exact hcont_at.continuousWithinAt

/-- For $\sigma > 0$, $\alpha > 1$, and fixed $t > 0$, `cevSingularSol σ α t x → t^{-\nu - 1}` as
$x \to +\infty$. -/
theorem tendsto_cevSingularSol_atTop_space_of_one_lt {σ α t : ℝ}
    (_hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) :
    Tendsto (cevSingularSol σ α t) atTop (𝓝 (t ^ (-fellerNu α - 1))) := by
  have hc : Tendsto (fun x : ℝ ↦ fellerCoord σ α x) atTop (𝓝 0) := by
    have hdiv := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (α - 1))).div_const
      (σ ^ 2 * (1 - α) ^ 2)
    rw [zero_div] at hdiv
    exact hdiv.congr fun x ↦ by rw [fellerCoord_def, show -(2 * (α - 1)) = 2 * (1 - α) by ring]
  have hc0 : Tendsto (fun x : ℝ ↦ -fellerCoord σ α x / (2 * t)) atTop (𝓝 0) := by
    simpa using hc.neg.div_const (2 * t)
  have hexp : Tendsto (fun x : ℝ ↦ t ^ (-fellerNu α - 1) *
      Real.exp (-fellerCoord σ α x / (2 * t))) atTop (𝓝 (t ^ (-fellerNu α - 1))) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hc0).const_mul (t ^ (-fellerNu α - 1))
  exact hexp.congr fun x ↦ (fellerSingularSol_of_pos α ht _).symm

/-- **Unbounded supremum blow-up for $\alpha > 1$ (`main.tex` L418)**: for $\sigma > 0$ and
$\alpha > 1$, $\sup_{x > 0} U_\nu(t, x) \to +\infty$ as $t \to 0^+$. -/
theorem cevSingularSol_blowup_sup_of_one_lt {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    ∀ M : ℝ, ∀ᶠ t in 𝓝[>] 0, ∃ x > 0, M < cevSingularSol σ α t x := by
  intro M
  have hpow_top : Tendsto (fun t : ℝ ↦ t ^ (-fellerNu α - 1)) (𝓝[>] 0) atTop := by
    have hp : 0 < fellerNu α + 1 := by linarith [fellerNu_pos hα]
    have h1 : (fun t : ℝ ↦ t ^ (-fellerNu α - 1)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (t⁻¹) ^ (fellerNu α + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; congr 1; ring
    exact (((tendsto_rpow_atTop hp).comp tendsto_inv_nhdsGT_zero)).congr' h1.symm
  filter_upwards [hpow_top.eventually_gt_atTop (M + 1), self_mem_nhdsWithin] with t ht_big ht
  obtain ⟨x, hx1, hx2⟩ :=
    (((tendsto_cevSingularSol_atTop_space_of_one_lt hσ hα ht).eventually
      (eventually_gt_nhds ht_big)).and (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨x, hx2, by linarith⟩

/-- **Formalization note (`main.tex` L417--419 and L433--434, $\alpha < 1$ boundary limit)**: for
$\sigma > 0$, $\alpha < 1$, and $t > 0$, `cevSingularSol σ α t x → t^{-\nu - 1} > 0` as
$x \to 0^+$, so $U_\nu(t, 0^+) \ne 0$. -/
theorem tendsto_cevSingularSol_nhdsGT_zero_space_of_lt_one {σ α t : ℝ}
    (_hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) :
    Tendsto (cevSingularSol σ α t) (𝓝[>] 0) (𝓝 (t ^ (-fellerNu α - 1))) := by
  have hc : Tendsto (fellerCoord σ α) (𝓝[>] 0) (𝓝 0) := by
    have h1 : 0 < 2 * (1 - α) := by linarith
    have hcont : Continuous (fellerCoord σ α) := by
      rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
        funext fun x ↦ fellerCoord_def σ α x]
      exact (continuous_id.rpow_const fun _ ↦ Or.inr h1.le).div_const _
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [fellerCoord_def, Real.zero_rpow h1.ne'] using hcont.tendsto 0)
  have hc0 : Tendsto (fun x : ℝ ↦ -fellerCoord σ α x / (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.neg.div_const (2 * t)
  have hexp : Tendsto (fun x : ℝ ↦ t ^ (-fellerNu α - 1) *
      Real.exp (-fellerCoord σ α x / (2 * t))) (𝓝[>] 0) (𝓝 (t ^ (-fellerNu α - 1))) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hc0).const_mul (t ^ (-fellerNu α - 1))
  exact hexp.congr fun x ↦ (fellerSingularSol_of_pos α ht _).symm

/-- **Formalization note (`main.tex` L417--419 and L433--434, $1/2 \le \alpha < 1$ uniform bound)**:
when $1/2 \le \alpha < 1$ ($-\nu - 1 \ge 0$), `cevSingularSol σ α` is uniformly bounded on
$(0, T] \times (0, \infty)$ by $T^{-\nu - 1}$ (and equal to $\le 1$ at $\alpha = 1/2$), refuting
the claimed $\sup_x U_\nu(t, x) \to +\infty$ blow-up as $t \to 0^+$. -/
theorem cevSingularSol_uniform_bdd_of_half_le_lt_one {σ α T t x : ℝ}
    (hσ : 0 < σ) (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) (ht : t ∈ Set.Ioc 0 T) (hx : 0 < x) :
    0 < cevSingularSol σ α t x ∧ cevSingularSol σ α t x ≤ T ^ (-fellerNu α - 1) := by
  have hexp_nn : 0 ≤ -fellerNu α - 1 := by
    have hnu_le : fellerNu α ≤ -1 := by
      rw [fellerNu_def, div_le_iff₀ (by linarith : 0 < 2 * (1 - α))]
      linarith
    linarith
  obtain ⟨hpos, hle⟩ := cevSingularSol_pos_and_le hσ hα₂.ne ht.1 hx
  exact ⟨hpos, hle.trans (Real.rpow_le_rpow ht.1.le ht.2 hexp_nn)⟩

/-- **Formalization note (`main.tex` L433--434, integrability at $x = 0$ for $\alpha < 1$)**: for
fixed $t > 0$ and $\alpha < 1$, `cevSingularSol σ α t` is bounded on `(0, 1]` and hence
interval-integrable on `[0, 1]` (no non-integrable singularity at $x = 0$). -/
theorem intervalIntegrable_cevSingularSol_of_lt_one {σ α t : ℝ}
    (_hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) :
    IntervalIntegrable (cevSingularSol σ α t) volume 0 1 := by
  have h1 : 0 < 2 * (1 - α) := by linarith
  have hcont : Continuous (cevSingularSol σ α t) := by
    rw [show cevSingularSol σ α t = fun x : ℝ ↦ t ^ (-fellerNu α - 1) *
        Real.exp (-((x ^ (2 * (1 - α))) / (σ ^ 2 * (1 - α) ^ 2)) / (2 * t)) from
      funext fun x ↦ by rw [cevSingularSol_def, fellerSingularSol_of_pos α ht, fellerCoord_def]]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.rpow_const fun _ ↦ Or.inr h1.le).div_const _).neg.div_const _))
  exact hcont.intervalIntegrable 0 1

end Papers.arxiv_2501_18721

end
