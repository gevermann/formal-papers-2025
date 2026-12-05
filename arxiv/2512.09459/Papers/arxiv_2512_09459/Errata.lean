module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_09459.AnalyticalExamples
public import Papers.arxiv_2512_09459.Applications

import PaperLib.Analysis.SpecialFunctions.ShiBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2512_09459.Theorems

/-!
# Complex-Step Integral Transform: Formal Witnesses for Statement Discrepancies

This module provides compiling witnesses on genuine carriers for each of the seven statement
discrepancies documented in `README.md#formalization-notes` for Abreu, Durand, Kamm, Thomas,
and Pandey, *The Complex-Step Integral Transform* (`arXiv:2512.09459v1`).

## Main declarations

1. **Real-valuedness on $[x - H, x + H]$ (Item 1)**:
   - `Papers.arxiv_2512_09459.csitTrunc_const_I`,
     `Papers.arxiv_2512_09459.tendsto_csitTrunc_const_I_atTop`: for the entire constant function
     $f(z) = i$, `csitTrunc H Z (fun _ ↦ I) x ε = Real.log (Z / ε) / Z` tends to $+\infty$ as
     $\varepsilon \to 0^+$.
   - `Papers.arxiv_2512_09459.tendsto_csitTrunc_exp_I_pi_div_two`: $f(z) = e^{i z}$ diverges to
     $+\infty$ under `csitTrunc` at $x = \pi / 2$.
2. **$\mathbb{R}$-linearity versus $\mathbb{C}$-linearity of `csit` (Item 2)**:
   - `Papers.arxiv_2512_09459.csit_id_at_zero`,
     `Papers.arxiv_2512_09459.csit_mul_I_id_at_zero`,
     `Papers.arxiv_2512_09459.csit_mul_I_id_ne`: for $f(z) = z$, `csit 1 1 id 0 = 1` whereas
     `csit 1 1 (fun z ↦ I * z) 0 = 0`, so `(csit 1 1 (I * z) 0 : ℂ) ≠ I * (csit 1 1 id 0 : ℂ)`.
3. **$Z^{-1}$ normalization factor (Item 3)**:
   - `Papers.arxiv_2512_09459.csit_sin_ne_paper_formula`,
     `Papers.arxiv_2512_09459.tendsto_paper_sin_zero`,
     `Papers.arxiv_2512_09459.csit_exp_ne_paper_formula`.
4. **Complex exponential small-step limit sign (Item 4)**:
   - `Papers.arxiv_2512_09459.paper_expI_limit_ne_deriv`,
     `Papers.arxiv_2512_09459.not_tendsto_csitComplex_exp_I_neg`.
5. **Gaussian error-function primitive weight (Item 5)**:
   - `Papers.arxiv_2512_09459.paper_gaussian_inner_ne_csit_inner`.
6. **Superlinear growth of $\mathrm{Shi}(Z k) / (Z k)$ (Item 6)**:
   - `Papers.arxiv_2512_09459.not_bounded_shi_of_pos`,
     `Papers.arxiv_2512_09459.not_bddAbove_shi_div_of_pos`.
7. **Modulus inside the instantaneous-frequency logarithm (Item 7)**:
   - `Papers.arxiv_2512_09459.one_div_one_mem_arctanSlitPlane`,
     `Papers.arxiv_2512_09459.paper_if_log_im_ne_zero`.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 2.1, Section 2.2, Section 3.1 & Table 1, Section 3.4.3, Section 3.5.1, and Section 4.2.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real

/-! ### Item 1: Divergence of `csitTrunc` without real-valuedness on `[x - H, x + H]` -/

/-- Exact evaluation of `csitTrunc` on the entire constant function $f(z) = i$ for $H > 0$,
$Z > 0$, and $\varepsilon > 0$:
`csitTrunc H Z (fun _ ↦ I) x ε = Real.log (Z / ε) / Z`. -/
theorem csitTrunc_const_I {H Z x ε : ℝ} (hH : 0 < H) (hZ : 0 < Z) (hε : 0 < ε) :
    csitTrunc H Z (fun _ : ℂ ↦ Complex.I) x ε = Real.log (Z / ε) / Z := by
  rw [csitTrunc_def]
  have hinner : ∫ τ in ε..Z, (Complex.I).im / τ = Real.log (Z / ε) := by
    simp only [Complex.I_im]
    exact integral_one_div_of_pos hε hZ
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  rw [show H - -H = 2 * H by ring]
  field_simp [hH.ne', hZ.ne']

/-- For $H > 0$ and $Z > 0$, `csitTrunc H Z (fun _ ↦ I) x` diverges to $+\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_csitTrunc_const_I_atTop {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    Tendsto (csitTrunc H Z (fun _ : ℂ ↦ Complex.I) x) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (Z / ε) / Z) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun ε : ℝ ↦ Z / ε) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop hZ tendsto_inv_nhdsGT_zero
    have h1 := (Real.tendsto_log_atTop.comp hdiv).atTop_mul_const (one_div_pos.mpr hZ)
    simpa [div_eq_mul_inv] using h1
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (csitTrunc_const_I hH hZ hε).symm

/-- For $f(z) = e^{i z}$ at $x = \pi / 2$ with $H = \pi / 2$ and $Z = 1$, the imaginary-part
transform `csitTrunc (π / 2) 1 (fun z ↦ exp(I * z)) (π / 2)` diverges to $+\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_csitTrunc_exp_I_pi_div_two :
    Tendsto (csitTrunc (Real.pi / 2) 1 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) (Real.pi / 2))
      (𝓝[>] 0) atTop := by
  have him : ∀ η τ : ℝ,
      (Complex.exp (Complex.I * (((Real.pi / 2 + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im =
        Real.cos η * Real.exp (-τ) := fun η τ ↦ by
    have heq : Complex.I * (((Real.pi / 2 + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        ((-τ : ℝ) : ℂ) + ((Real.pi / 2 + η : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (τ : ℂ) * Complex.I_sq
    rw [heq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero,
      zero_add]
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have heval : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      csitTrunc (Real.pi / 2) 1 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) (Real.pi / 2) ε =
        (2 / Real.pi) * ∫ τ in ε..1, Real.exp (-τ) / τ := by
    intro ε _ _
    rw [csitTrunc_def]
    have hinner : ∀ η : ℝ,
        ∫ τ in ε..1,
          (Complex.exp (Complex.I * (((Real.pi / 2 + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im / τ =
          Real.cos η * ∫ τ in ε..1, Real.exp (-τ) / τ := fun η ↦ by
      simp_rw [him η, mul_div_assoc, intervalIntegral.integral_const_mul]
    simp_rw [hinner, intervalIntegral.integral_mul_const]
    have hcos : ∫ η in (-(Real.pi / 2))..(Real.pi / 2), Real.cos η = 2 := by
      have hprim : ∀ η ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
          HasDerivAt Real.sin (Real.cos η) η := fun η _ ↦ Real.hasDerivAt_sin η
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (Real.continuous_cos.intervalIntegrable _ _), Real.sin_neg, Real.sin_pi_div_two]
      ring
    rw [hcos]
    field_simp [Real.pi_ne_zero]
  have hlb : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (2 / Real.pi) * Real.exp (-1) * Real.log (1 / ε) ≤
        csitTrunc (Real.pi / 2) 1 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) (Real.pi / 2) ε := by
    intro ε hε hε1
    rw [heval ε hε hε1]
    have hmono : Real.exp (-1) * Real.log (1 / ε) ≤ ∫ τ in ε..1, Real.exp (-τ) / τ := by
      have hint1 : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-1) / τ) volume ε 1 := by
        refine (ContinuousOn.div continuousOn_const continuousOn_id fun τ hτ ↦
          ?_).intervalIntegrable
        rw [uIcc_of_le hε1] at hτ
        exact (hε.trans_le hτ.1).ne'
      have hint2 : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-τ) / τ) volume ε 1 := by
        refine (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn
          continuousOn_id fun τ hτ ↦ ?_).intervalIntegrable
        rw [uIcc_of_le hε1] at hτ
        exact (hε.trans_le hτ.1).ne'
      have hi := intervalIntegral.integral_mono_on hε1 hint1 hint2 fun τ hτ ↦ by
        have hτ0 : 0 < τ := hε.trans_le hτ.1
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hτ.2])) hτ0.le
      have hlhs : ∫ τ in ε..1, Real.exp (-1) / τ = Real.exp (-1) * Real.log (1 / ε) := by
        rw [intervalIntegral.integral_congr fun τ _ ↦ div_eq_mul_one_div (Real.exp (-1)) τ,
          intervalIntegral.integral_const_mul, integral_one_div_of_pos hε one_pos]
      rwa [hlhs] at hi
    have hc : 0 ≤ 2 / Real.pi := by positivity
    nlinarith
  have hlog : Tendsto (fun ε : ℝ ↦ (2 / Real.pi) * Real.exp (-1) * Real.log (1 / ε))
      (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun ε : ℝ ↦ (1 : ℝ) / ε) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact hlb ε hε.1 hε.2.le

/-! ### Item 2: Failure of $\mathbb{C}$-linearity for `csit` -/

/-- Exact evaluation `csit 1 1 id 0 = 1` on the identity function $f(z) = z$. -/
theorem csit_id_at_zero : csit 1 1 id 0 = 1 := by
  have h := abs_csit_sub_deriv_le (f := id) (x := 0) (H := 1) (Z := 1) (M := 0)
    (analyticOnNhd_of_differentiable differentiable_id _) one_pos one_pos
    (fun η _ ↦ by simp) (fun z _ ↦ by simp [iteratedDeriv_succ])
  simpa only [deriv_id, Complex.one_re, zero_div, zero_mul, add_zero, abs_nonpos_iff,
    sub_eq_zero] using h

/-- Exact evaluation `csit 1 1 (fun z ↦ I * z) 0 = 0` on $z \mapsto i z$, since
$\mathrm{Im}[i(\eta + i\tau)] / \tau = \eta / \tau$ averages to zero over $\eta \in [-1, 1]$. -/
theorem csit_mul_I_id_at_zero : csit 1 1 (fun z : ℂ ↦ Complex.I * z) 0 = 0 := by
  have hzero : ∀ ε : ℝ, 0 < ε → csitTrunc 1 1 (fun z : ℂ ↦ Complex.I * z) 0 ε = 0 :=
    fun ε _ ↦ by
      rw [csitTrunc_def]
      have him : ∀ η τ : ℝ, (Complex.I * (((0 + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im = η :=
        fun η τ ↦ by simp [Complex.mul_im]
      have hinner : ∀ η : ℝ,
          ∫ τ in ε..1, (Complex.I * (((0 + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
            η * ∫ τ in ε..1, (1 : ℝ) / τ := fun η ↦ by
        simp_rw [him η]
        rw [intervalIntegral.integral_congr fun τ _ ↦ div_eq_mul_one_div η τ,
          intervalIntegral.integral_const_mul]
      simp_rw [hinner, intervalIntegral.integral_mul_const, integral_id]
      norm_num
  have hlim : Tendsto (csitTrunc 1 1 (fun z : ℂ ↦ Complex.I * z) 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hzero ε hε).symm)
  rw [csit_def, hlim.limUnder_eq]

/-- Witness showing `csit` is not $\mathbb{C}$-homogeneous:
`(csit 1 1 (fun z ↦ I * z) 0 : ℂ) ≠ I * (csit 1 1 id 0 : ℂ)`. -/
theorem csit_mul_I_id_ne :
    (csit 1 1 (fun z : ℂ ↦ Complex.I * z) 0 : ℂ) ≠ Complex.I * (csit 1 1 id 0 : ℂ) := by
  rw [csit_mul_I_id_at_zero, csit_id_at_zero]
  simpa using Complex.I_ne_zero.symm

/-! ### Item 3: Missing $Z^{-1}$ normalization factor -/

/-- At $H = 1, Z = 2, x = 0$, `csit 1 2 Complex.sin 0` differs from the unnormalized expression
`Shi(2) * (sin 1 / 1) * cos 0` by the factor $Z^{-1} = 1 / 2$. -/
theorem csit_sin_ne_paper_formula :
    csit 1 2 Complex.sin 0 ≠ Real.hyperbolicSineIntegral 2 * (Real.sin 1 / 1) * Real.cos 0 := by
  rw [csit_sin one_pos (by norm_num : (0 : ℝ) < 2) 0, Real.cos_zero, mul_one, div_one]
  have hshi : 0 < Real.hyperbolicSineIntegral 2 :=
    Real.hyperbolicSineIntegral_pos_of_pos (by norm_num)
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  linarith [mul_pos hshi hsin]

/-- Without the $Z^{-1}$ factor, `Shi(Z) * (sin H / H) * cos x` tends to $0$ (rather than
$\cos x$) as $(H, Z) \to (0^+, 0^+)$. -/
theorem tendsto_paper_sin_zero (x : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦ Real.hyperbolicSineIntegral p.2 * (Real.sin p.1 / p.1) * Real.cos x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hshi : Tendsto Real.hyperbolicSineIntegral (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_hyperbolicSineIntegral.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h
  have hsinc : Tendsto (fun H : ℝ ↦ Real.sin H / H) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.continuous_sinc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rw [Real.sinc_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with H hH
    exact Real.sinc_of_ne_zero hH.ne'
  have hprod := ((hshi.comp tendsto_snd).mul (hsinc.comp tendsto_fst)).mul_const (Real.cos x)
  simpa using hprod

/-- At $H = 1, Z = 2, x = 0$, `csit 1 2 Complex.exp 0` differs from the unnormalized expression
`(Si(2) / (2 * 1)) * (exp 1 - exp (-1))` by the factor $Z^{-1} = 1 / 2$. -/
theorem csit_exp_ne_paper_formula :
    csit 1 2 Complex.exp 0 ≠
      (Real.sineIntegral 2 / (2 * 1)) * (Real.exp (0 + 1) - Real.exp (0 - 1)) := by
  rw [csit_exp one_pos (by norm_num : (0 : ℝ) < 2) 0]
  have hsi : 0 < Real.sineIntegral 2 :=
    Real.sineIntegral_pos_of_pos_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hexp : Real.exp (0 - 1) < Real.exp (0 + 1) := Real.exp_strictMono (by norm_num)
  have hdiff : 0 < Real.exp (0 + 1) - Real.exp (0 - 1) := sub_pos.mpr hexp
  have hquarter : Real.sineIntegral 2 / (2 * 1 * 2) < Real.sineIntegral 2 / (2 * 1) := by
    norm_num; linarith
  exact (mul_lt_mul_of_pos_right hquarter hdiff).ne

/-! ### Item 4: Sign of the complex exponential small-step limit -/

/-- At $x = 0$, the Hilbert-transform value $-i e^{i \cdot 0}$ is distinct from the derivative
$+i e^{i \cdot 0}$ of $x \mapsto e^{i x}$. -/
theorem paper_expI_limit_ne_deriv :
    -Complex.I * Complex.exp (Complex.I * (0 : ℂ)) ≠
      Complex.I * Complex.exp (Complex.I * (0 : ℂ)) := by
  intro h
  have him := congr_arg Complex.im h
  simp at him
  norm_num at him

/-- As $(H, Z) \to (0^+, 0^+)$, `csitComplex H Z (fun z ↦ exp(I * z)) 0` converges to
$+i e^{i \cdot 0}$ and therefore does not converge to $-i e^{i \cdot 0}$. -/
theorem not_tendsto_csitComplex_exp_I_neg :
    ¬ Tendsto
      (fun p : ℝ × ℝ ↦ csitComplex p.1 p.2 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) 0)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (-Complex.I * Complex.exp (Complex.I * (0 : ℂ)))) := by
  intro hneg
  have : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := Filter.prod_neBot.mpr
    ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
  exact paper_expI_limit_ne_deriv (tendsto_nhds_unique hneg (tendsto_csitComplex_exp_I 0))

/-! ### Item 5: Gaussian error-function integral without $\tau^{-1}$ weight -/

/-- At $u = 1 / 2$ and $Z = 1 / 2$, the unweighted Gaussian error-function antiderivative
$-\frac{\sqrt{\pi}}{4}\,\mathrm{Re}(\mathrm{erf}(u - i Z) + \mathrm{erf}(u + i Z) -
2\,\mathrm{erf}(u))$ differs strictly from the $\tau^{-1}$-weighted inner CSIT integral
$Z^{-1} \int_0^Z \mathrm{Im}[e^{-(u + i\tau)^2}] / \tau\,d\tau$. -/
theorem paper_gaussian_inner_ne_csit_inner :
    -(Real.sqrt Real.pi / 4) *
        (Complex.erf ((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I) +
          Complex.erf ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) -
          2 * Complex.erf (1 / 2 : ℂ)).re ≠
      (1 / (1 / 2 : ℝ)) *
        ∫ τ in (0 : ℝ)..(1 / 2),
          (Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ := by
  have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hcast, ← integral_im_exp_neg_sq (1 / 2) (1 / 2)]
  have him : ∀ τ : ℝ,
      (Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im =
        -Real.exp (-(1 / 4) + τ ^ 2) * Real.sin τ := fun τ ↦ by
    have heq : -(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2 =
        ((-(1 / 4) + τ ^ 2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination -((τ : ℂ) ^ 2) * Complex.I_sq
    rw [heq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero,
      zero_add]
    rw [Real.sin_neg]; ring
  have hint_pos :
      ∫ τ in (0 : ℝ)..(1 / 2),
          -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im <
        2 * ∫ τ in (0 : ℝ)..(1 / 2),
          -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ := by
    have hcont1 : Continuous (fun τ : ℝ ↦
        -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im) := by fun_prop
    have hcont2 : Continuous (fun τ : ℝ ↦
        Real.exp (-(1 / 4) + τ ^ 2) * Real.sinc τ) :=
      (Real.continuous_exp.comp (by fun_prop)).mul Real.continuous_sinc
    have heq2 : ∫ τ in (0 : ℝ)..(1 / 2),
        -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ =
        ∫ τ in (0 : ℝ)..(1 / 2), Real.exp (-(1 / 4) + τ ^ 2) * Real.sinc τ := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hτ
      rw [him τ, Real.sinc_of_ne_zero hτ.1.ne']
      ring
    rw [heq2]
    have hlt_integrand : ∀ τ ∈ Ioc (0 : ℝ) (1 / 2),
        -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im <
          2 * (Real.exp (-(1 / 4) + τ ^ 2) * Real.sinc τ) := fun τ hτ ↦ by
      rw [him τ, Real.sinc_of_ne_zero hτ.1.ne']
      have hexp_pos : 0 < Real.exp (-(1 / 4) + τ ^ 2) := Real.exp_pos _
      have hsin_pos : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, Real.two_le_pi])
      have hdiv : Real.sin τ < 2 * (Real.sin τ / τ) := by
        rw [← mul_div_assoc, lt_div_iff₀ hτ.1]; nlinarith [hτ.2]
      nlinarith
    have hmono : ∫ τ in (0 : ℝ)..(1 / 2),
          -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im <
        ∫ τ in (0 : ℝ)..(1 / 2), 2 * (Real.exp (-(1 / 4) + τ ^ 2) * Real.sinc τ) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) hcont1.continuousOn (continuous_const.mul hcont2).continuousOn
        (fun τ hτ ↦ (hlt_integrand τ hτ).le)
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hlt_integrand (1 / 4) ⟨by norm_num, by norm_num⟩⟩
    rwa [intervalIntegral.integral_const_mul] at hmono
  have h1 :
      (∫ τ in (0 : ℝ)..(1 / 2),
        (Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im) =
        -(∫ τ in (0 : ℝ)..(1 / 2),
          -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im) := by
    rw [intervalIntegral.integral_neg, neg_neg]
  have h2 :
      (1 / (1 / 2 : ℝ)) *
          (∫ τ in (0 : ℝ)..(1 / 2),
            (Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ) =
        -(2 * ∫ τ in (0 : ℝ)..(1 / 2),
          -(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ) := by
    have hrew : (fun τ : ℝ ↦
          (Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ) =
        fun τ : ℝ ↦
          -(-(Complex.exp (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im / τ) := by
      ext τ; ring
    rw [hrew, intervalIntegral.integral_neg]
    norm_num
  rw [h1, h2]
  linarith

/-! ### Item 6: Superlinear growth of $\mathrm{Shi}(Z k) / (Z k)$ -/

/-- Concrete amplification bound `3 ≤ Shi(1 * 6) / (1 * 6)` at $Z = 1, k = 6$. -/
theorem not_bounded_shi_of_pos : 3 ≤ Real.hyperbolicSineIntegral (1 * 6) / (1 * 6) := by
  simpa using Real.three_le_hyperbolicSineIntegral_six_div_six

/-- For any $Z > 0$, the single-step factor $k \mapsto \mathrm{Shi}(Z k) / (Z k)$ is not bounded
above on $\mathbb{R}$. -/
theorem not_bddAbove_shi_div_of_pos {Z : ℝ} (hZ : 0 < Z) :
    ¬ BddAbove (Set.range fun k : ℝ ↦ Real.hyperbolicSineIntegral (Z * k) / (Z * k)) := by
  rintro ⟨B, hB⟩
  have hev := (tendsto_shi_div_atTop hZ).eventually_gt_atTop B
  obtain ⟨k, hk⟩ := hev.exists
  exact (hB ⟨k, rfl⟩).not_gt hk

/-! ### Item 7: Modulus in the instantaneous-frequency logarithm -/

/-- The test ratio $(1 : \mathbb{C}) / 1 = 1$ lies in `Complex.arctanSlitPlane`. -/
theorem one_div_one_mem_arctanSlitPlane : ((1 : ℂ) / 1) ∈ Complex.arctanSlitPlane := by
  simp

/-- At $A = 1, B = 1, v = 1$ (where $B / A \in \mathrm{arctanSlitPlane}$), the complex logarithm
$(1 / (2 \cdot 1)) \log\bigl((1 - i) / (1 + i)\bigr) = -\frac{\pi}{4} i$ has nonzero imaginary
part, whereas $\mathrm{Im}[\arctan(1 / 1)] / 1 = 0 \in \mathbb{R}$. -/
theorem paper_if_log_im_ne_zero :
    ((1 / (2 * (1 : ℂ))) * Complex.log ((1 - Complex.I * 1) / (1 + Complex.I * 1))).im ≠
      (Complex.arctan ((1 : ℂ) / 1)).im / 1 := by
  have harc : (Complex.arctan ((1 : ℂ) / 1)).im / 1 = 0 := by
    rw [div_one, show (1 : ℂ) / 1 = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_arctan,
      Complex.ofReal_im]
  have hquot : (1 - Complex.I * 1) / (1 + Complex.I * 1) = -Complex.I := by
    have hne : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this
    rw [mul_one, div_eq_iff hne]
    linear_combination Complex.I_sq
  rw [harc, hquot, Complex.log_neg_I]
  simp only [mul_one, one_div, Complex.mul_im, Complex.inv_re, Complex.re_ofNat,
    Complex.normSq_ofNat, zero_div, neg_mul, Complex.neg_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.neg_im, Complex.div_ofNat_im,
    Complex.ofReal_im, Complex.I_im, add_zero]
  norm_num [Real.pi_ne_zero]

end Papers.arxiv_2512_09459
