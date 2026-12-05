module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2510_15008.ComplexPolylogIntegrals
import Papers.arxiv_2510_15008.CubicLogTrigIntegrals
import Papers.arxiv_2510_15008.LowerWeightAndCotangent
import Papers.arxiv_2510_15008.RealLogTrigReductions

/-!
# Weight-$5$ Logarithmic-Trigonometric Integrals (Lemma 7 and Lemma 8)

This module formalizes Lemma 7 (`\label{lma7}`, Equations `(2.9)` and `(2.14)`) and Lemma 8
(`\label{lma8}`, Equations `(2.18)`–`(2.20)`) of Jorge Antonio González Layja, *Evaluating Six
Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean axioms on canonical
shared carriers (`Real.cot`, `Real.sin`, `Real.cos`, `Real.tan`, `Real.arctan`, `Real.log`,
`Complex.log`, `MultipleZeta.polylog`, and `riemannZeta`).

## Main declarations

- `eq_2_9`, `lemma7_i`: decomposition and closed-form evaluation of
  $\int_0^{\pi/2} x^2 \cot(x) \ln^2(\cos x)\,dx$.
- `eq_2_14`, `lemma7_ii`: decomposition and closed-form evaluation of $\int_0^{\pi/2} x
  \ln^3(\sin x)\,dx$.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma8_i`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma8_ii`: interval integrability on
  $[0, \pi / 2]$ of $x \ln(\sin x)\ln^2(\cos x)$ and $x \ln^2(\sin x)\ln(\cos x)$.
- `Papers.arxiv_2510_15008.eq_2_18`, `Papers.arxiv_2510_15008.eq_2_19`,
  `Papers.arxiv_2510_15008.eq_2_20`, `Papers.arxiv_2510_15008.lemma8_i`,
  `lemma8_ii`: difference and symmetry reductions and closed-form evaluations of Lemma 8 `(i)`
  and `(ii)`.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2:
  - Equation `(2.9)` (`\label{2.x5}`, `main.tex:285`): `eq_2_9`
  - Lemma 7 `(i)` (`\label{lma7}`, `main.tex:271-272`): `lemma7_i`
  - Equation `(2.14)` (`\label{2.x10}`, `main.tex:329`): `eq_2_14`
  - Lemma 7 `(ii)` (`\label{lma7}`, `main.tex:273-274`): `lemma7_ii`
  - Equation `(2.18)` (`\label{2.x1}`, `main.tex:367-373`): `intervalIntegrable_lemma8_i`,
    `intervalIntegrable_lemma8_ii`, `eq_2_18`
  - Equation `(2.19)` (`\label{2.x2}`, `main.tex:376`): `eq_2_19`
  - Equation `(2.20)` (`\label{2.x3}`, `main.tex:383`): `eq_2_20`
  - Lemma 8 `(i)` (`\label{lma8}`, `main.tex:359-360`): `lemma8_i`
  - Lemma 8 `(ii)` (`\label{lma8}`, `main.tex:361-362`): `lemma8_ii`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Lemma 7: Weight-$5$ Integral Decompositions and Evaluations -/

/-- Linear decomposition of $\int_0^{\pi/2} x^2 \cot(x)\ln^2(\cos x)\,dx$ into
three half-line integrals:
$$\int_0^{\pi/2} x^2 \cot(x)\ln^2(\cos x)\,dx =
  \frac{1}{96}\int_0^\infty \frac{\ln^4(1 + x^2)}{x(1 + x^2)}\,dx +
  \frac{1}{6}\int_0^\infty \frac{\arctan^4(x)}{x(1 + x^2)}\,dx -
  \frac{1}{6}\Re\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{x(1 + x^2)}\,dx\right\}.$$ -/
theorem eq_2_9 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      1 / 96 * (∫ x in Set.Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2))) +
        1 / 6 * (∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 4 / (x * (1 + x ^ 2))) -
        1 / 6 * (∫ x in Set.Ioi (0 : ℝ),
          (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2))).re := by
  have hre_int : (∫ x in Ioi (0 : ℝ),
        (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2))).re =
      ∫ x in Ioi (0 : ℝ),
        ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / (x * (1 + x ^ 2)) := by
    have hcomm := Complex.reCLM.integral_comp_comm integrableOn_eq_2_12
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (x : ℂ) * (1 + (x : ℂ) ^ 2) = ((x * (1 + x ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re]
  have hint_re : IntegrableOn
      (fun x : ℝ ↦ ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / (x * (1 + x ^ 2)))
      (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp integrableOn_eq_2_12)
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Complex.reCLM_apply]
    rw [show (x : ℂ) * (1 + (x : ℂ) ^ 2) = ((x * (1 + x ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re]
  have h1 := integrableOn_eq_2_10.const_mul (1 / 96)
  have h2 := integrableOn_eq_2_11.const_mul (1 / 6)
  have h3 := hint_re.const_mul (1 / 6)
  have hadd := integral_add h1 h2
  have hsub := integral_sub (h1.add h2) h3
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  have hc1 : 1 / 96 * ∫ x in Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), 1 / 96 * ((Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2))) :=
    (integral_const_mul _ _).symm
  have hc2 : 1 / 6 * ∫ x in Ioi (0 : ℝ), (Real.arctan x) ^ 4 / (x * (1 + x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), 1 / 6 * ((Real.arctan x) ^ 4 / (x * (1 + x ^ 2))) :=
    (integral_const_mul _ _).symm
  have hc3 : 1 / 6 * ∫ x in Ioi (0 : ℝ),
        ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / (x * (1 + x ^ 2)) =
      ∫ x in Ioi (0 : ℝ),
        1 / 6 * (((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / (x * (1 + x ^ 2))) :=
    (integral_const_mul _ _).symm
  rw [eq_2_8, hre_int, hc1, hc2, hc3, ← hadd, ← hsub, ← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [eq_2_3 x]; ring).symm

/-- Closed-form evaluation of Lemma 7 `(i)`:
$$\int_0^{\pi/2} x^2 \cot(x)\ln^2(\cos x)\,dx
  = -\frac{217}{64}\zeta(5) - \frac{9}{16}\zeta(2)\zeta(3)
    + 2\mathrm{Li}_5\!\left(\frac{1}{2}\right) + \frac{79}{16}\ln(2)\zeta(4)
    + \frac{2}{3}\ln^3(2)\zeta(2) - \frac{1}{60}\ln^5(2).$$ -/
theorem lemma7_i :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      -217 / 64 * (riemannZeta 5).re - 9 / 16 * (riemannZeta 2).re * (riemannZeta 3).re +
        2 * MultipleZeta.polylog 5 (1 / 2) + 79 / 16 * Real.log 2 * (riemannZeta 4).re +
        2 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 1 / 60 * (Real.log 2) ^ 5 := by
  rw [eq_2_9, eq_2_10, eq_2_11, eq_2_12]
  ring

/-- Linear decomposition of $\int_0^{\pi/2} x\ln^3(\sin x)\,dx$:
$$\int_0^{\pi/2} x\ln^3(\sin x)\,dx =
  \frac{\pi}{2}\int_0^{\pi/2} \ln^3(\sin x)\,dx +
  \frac{1}{2}\int_0^\infty \frac{\arctan^3(x)\ln(1 + x^2)}{1 + x^2}\,dx +
  \frac{1}{4}\Im\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{1 + x^2}\,dx\right\}.$$ -/
theorem eq_2_14 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 =
      Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) +
        1 / 2 * (∫ x in Set.Ioi (0 : ℝ),
          (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2)) +
        1 / 4 * (∫ x in Set.Ioi (0 : ℝ),
          (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2)).im := by
  have him_int : (∫ x in Ioi (0 : ℝ),
        (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2)).im =
      ∫ x in Ioi (0 : ℝ), ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im / (1 + x ^ 2) := by
    have hcomm := Complex.imCLM.integral_comp_comm integrableOn_eq_2_17
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
  have hint_im : IntegrableOn
      (fun x : ℝ ↦ ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im / (1 + x ^ 2))
      (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (Complex.imCLM.integrable_comp integrableOn_eq_2_17)
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Complex.imCLM_apply]
    rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
  have h1 := integrableOn_eq_2_16.const_mul (1 / 2)
  have h2 := hint_im.const_mul (1 / 4)
  have hadd := integral_add h1 h2
  have hc1 : 1 / 2 * ∫ x in Ioi (0 : ℝ),
        (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      ∫ x in Ioi (0 : ℝ), 1 / 2 * ((Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2)) :=
    (integral_const_mul _ _).symm
  have hc2 : 1 / 4 * ∫ x in Ioi (0 : ℝ),
        ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im / (1 + x ^ 2) =
      ∫ x in Ioi (0 : ℝ),
        1 / 4 * (((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im / (1 + x ^ 2)) :=
    (integral_const_mul _ _).symm
  have hcomb :
      1 / 8 * ∫ x in Ioi (0 : ℝ), Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2) =
      1 / 2 * (∫ x in Ioi (0 : ℝ), (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2)) +
        1 / 4 * (∫ x in Ioi (0 : ℝ),
          ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im / (1 + x ^ 2)) := by
    rw [hc1, hc2, ← hadd, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [im_log_one_add_I_mul_pow_four x]; ring
  rw [eq_2_13, him_int, hcomb]; ring

/-- Closed-form evaluation of Lemma 7 `(ii)`:
$$\int_0^{\pi/2} x\ln^3(\sin x)\,dx
  = -\frac{93}{128}\zeta(5) - \frac{9}{8}\zeta(2)\zeta(3) + 3\mathrm{Li}_5\!\left(\frac{1}{2}\right)
    + \frac{57}{32}\ln(2)\zeta(4) - \frac{1}{2}\ln^3(2)\zeta(2) - \frac{1}{40}\ln^5(2).$$ -/
theorem lemma7_ii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 =
      -93 / 128 * (riemannZeta 5).re - 9 / 8 * (riemannZeta 2).re * (riemannZeta 3).re +
        3 * MultipleZeta.polylog 5 (1 / 2) + 57 / 32 * Real.log 2 * (riemannZeta 4).re -
        1 / 2 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 1 / 40 * (Real.log 2) ^ 5 := by
  rw [eq_2_14, eq_2_15, eq_2_16, eq_2_17]
  ring

/-! ### Lemma 8: Integrability, Reductions, and Evaluations -/

/-- Interval integrability of $x \ln(\sin x)\ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma8_i :
    IntervalIntegrable (fun x : ℝ ↦ x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  simpa only [id_eq, mul_assoc] using
    intervalIntegrable_log_sin_mul_log_cos_sq.continuousOn_mul continuousOn_id

/-- Interval integrability of $x \ln^2(\sin x)\ln(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma8_ii :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x))
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  have h := intervalIntegrable_log_sin_mul_log_cos_sq.comp_sub_left (Real.pi / 2)
  rw [sub_zero, sub_self] at h
  have hswap : IntervalIntegrable
      (fun x : ℝ ↦ (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x))
      volume (0 : ℝ) (Real.pi / 2) :=
    h.symm.congr_uIoo fun x _ ↦ by
      dsimp only; rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring
  simpa only [id_eq, mul_assoc] using hswap.continuousOn_mul continuousOn_id

private lemma intervalIntegrable_log_cos_cube :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log (Real.cos x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  have h := intervalIntegrable_log_sin_cube.comp_sub_left (Real.pi / 2)
  rw [sub_zero, sub_self] at h
  exact h.symm.congr_uIoo fun x _ ↦ by dsimp only; rw [Real.sin_pi_div_two_sub]

private lemma intervalIntegrable_mul_log_cos_cube :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.log (Real.cos x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  simpa only [id_eq] using intervalIntegrable_log_cos_cube.continuousOn_mul continuousOn_id

/-- Difference reduction for Lemma 8:
$$\int_0^{\pi/2} x\ln(\sin x)\ln^2(\cos x)\,dx -
  \int_0^{\pi/2} x\ln^2(\sin x)\ln(\cos x)\,dx =
  \frac{1}{3}\int_0^{\pi/2} x\ln^3(\tan x)\,dx -
  \frac{2}{3}\int_0^{\pi/2} x\ln^3(\sin x)\,dx +
  \frac{\pi}{6}\int_0^{\pi/2} \ln^3(\sin x)\,dx.$$ -/
theorem eq_2_18 :
    (∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) -
      (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x)) =
      1 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.tan x)) ^ 3) -
        2 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3) +
        Real.pi / 6 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) := by
  have hcomb : (∫ x in (0 : ℝ)..(Real.pi / 2),
        x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) -
      (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x)) =
      1 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.tan x)) ^ 3) -
        1 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3) +
        1 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.cos x)) ^ 3) := by
    have ht := intervalIntegrable_mul_log_tan_cube.const_mul (1 / 3)
    have hs := intervalIntegrable_lemma7_ii.const_mul (1 / 3)
    have hc := intervalIntegrable_mul_log_cos_cube.const_mul (1 / 3)
    rw [← intervalIntegral.integral_sub intervalIntegrable_lemma8_i intervalIntegrable_lemma8_ii,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ht hs,
      ← intervalIntegral.integral_add (ht.sub hs) hc,
      intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcx : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    rw [Real.tan_eq_sin_div_cos, Real.log_div hsx.ne' hcx.ne']
    ring
  have hcos_sub : ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.cos x)) ^ 3 =
      Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ x * (Real.log (Real.cos x)) ^ 3) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    have h1 := intervalIntegrable_log_sin_cube.const_mul (Real.pi / 2)
    have h2 := intervalIntegrable_lemma7_ii
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.cos_pi_div_two_sub]; ring
  rw [hcomb, hcos_sub]
  ring

/-- Difference evaluation for Lemma 8:
$$\int_0^{\pi/2} x\ln(\sin x)\ln^2(\cos x)\,dx -
  \int_0^{\pi/2} x\ln^2(\sin x)\ln(\cos x)\,dx =
  \frac{155}{64}\zeta(5) + \frac{7}{16}\zeta(2)\zeta(3) - 2\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  - \frac{49}{16}\ln(2)\zeta(4) - \frac{1}{6}\ln^3(2)\zeta(2) + \frac{1}{60}\ln^5(2).$$ -/
theorem eq_2_19 :
    (∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) -
      (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x)) =
      155 / 64 * (riemannZeta 5).re + 7 / 16 * (riemannZeta 2).re * (riemannZeta 3).re -
        2 * MultipleZeta.polylog 5 (1 / 2) - 49 / 16 * Real.log 2 * (riemannZeta 4).re -
        1 / 6 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 1 / 60 * (Real.log 2) ^ 5 := by
  have hpi6 : Real.pi / 6 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) =
      1 / 3 * (Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3)) := by
    ring
  rw [eq_2_18, hpi6, lemma5_iii, lemma7_ii, eq_2_15]
  ring

/-- Sum evaluation for Lemma 8:
$$\int_0^{\pi/2} x\ln(\sin x)\ln^2(\cos x)\,dx +
  \int_0^{\pi/2} x\ln^2(\sin x)\ln(\cos x)\,dx =
  \frac{3}{8}\zeta(2)\zeta(3) - \frac{3}{2}\ln^3(2)\zeta(2).$$ -/
theorem eq_2_20 :
    (∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) +
      (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x)) =
      3 / 8 * (riemannZeta 2).re * (riemannZeta 3).re -
        3 / 2 * (Real.log 2) ^ 3 * (riemannZeta 2).re := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x))
    (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at hcomp
  have h1 := intervalIntegrable_log_sin_mul_log_cos_sq.const_mul (Real.pi / 2)
  have h2 := intervalIntegrable_lemma8_i
  have hsym :
      ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x) =
      Real.pi / 2 *
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) -
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2 := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hsum : (∫ x in (0 : ℝ)..(Real.pi / 2),
        x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) +
      (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x)) =
      Real.pi / 2 *
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2) := by
    linarith [hsym]
  have hexp :
      Real.pi / 2 * (Real.pi / 8 * (riemannZeta 3).re - Real.pi / 2 * (Real.log 2) ^ 3) =
        1 / 16 * Real.pi ^ 2 * (riemannZeta 3).re - 1 / 4 * Real.pi ^ 2 * (Real.log 2) ^ 3 := by
    ring
  rw [hsum, lemma5_ii, hexp, hpi2]
  ring

/-- Closed-form evaluation of Lemma 8 `(i)`:
$$\int_0^{\pi/2} x\ln(\sin x)\ln^2(\cos x)\,dx =
  \frac{155}{128}\zeta(5) + \frac{13}{32}\zeta(2)\zeta(3) - \mathrm{Li}_5\!\left(\frac{1}{2}\right)
  - \frac{49}{32}\ln(2)\zeta(4) - \frac{5}{6}\ln^3(2)\zeta(2) + \frac{1}{120}\ln^5(2).$$ -/
theorem lemma8_i :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2 =
      155 / 128 * (riemannZeta 5).re + 13 / 32 * (riemannZeta 2).re * (riemannZeta 3).re -
        MultipleZeta.polylog 5 (1 / 2) - 49 / 32 * Real.log 2 * (riemannZeta 4).re -
        5 / 6 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 1 / 120 * (Real.log 2) ^ 5 := by
  linarith [eq_2_19, eq_2_20]

/-- Closed-form evaluation of Lemma 8 `(ii)`:
$$\int_0^{\pi/2} x\ln^2(\sin x)\ln(\cos x)\,dx =
  -\frac{155}{128}\zeta(5) - \frac{1}{32}\zeta(2)\zeta(3) + \mathrm{Li}_5\!\left(\frac{1}{2}\right)
  + \frac{49}{32}\ln(2)\zeta(4) - \frac{2}{3}\ln^3(2)\zeta(2) - \frac{1}{120}\ln^5(2).$$ -/
theorem lemma8_ii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 2 * Real.log (Real.cos x) =
      -155 / 128 * (riemannZeta 5).re - 1 / 32 * (riemannZeta 2).re * (riemannZeta 3).re +
        MultipleZeta.polylog 5 (1 / 2) + 49 / 32 * Real.log 2 * (riemannZeta 4).re -
        2 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 1 / 120 * (Real.log 2) ^ 5 := by
  linarith [eq_2_19, eq_2_20]

end Papers.arxiv_2510_15008
