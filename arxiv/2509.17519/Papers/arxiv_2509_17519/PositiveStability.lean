module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17519.CharEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Purely Imaginary Characteristic Roots, Critical Delays, Sextic Analysis, and Section 4 Errata

Formalization of Section 4 Case (b) (lines 358–452) of the delayed sterile insect population model:
purely imaginary root conditions eq. (4.10)–(4.12), the repaired sextic `repairedSextic`, quadrant-
aware critical delays `criticalAngle` / `criticalDelay`, repaired Lemma 2 and absolute stability,
and counterexamples to eq. (4.13)–(4.15), Lemmas 2–4 / `(H3)`, and the line 432 six-positive-roots
claim.

## Main declarations

* **Imaginary roots, Cramer formulas, & repaired sextic**:
  `Papers.arxiv_2509_17519.posCharPoly_imag_eq_zero_iff`,
  `Papers.arxiv_2509_17519.imagDenom`, `Papers.arxiv_2509_17519.imagCosNum`,
  `Papers.arxiv_2509_17519.imagSinFactor`, `Papers.arxiv_2509_17519.imagSinNum`,
  `Papers.arxiv_2509_17519.posCharPoly_imag_eq_zero_iff_cos_sin`,
  `Papers.arxiv_2509_17519.cos_sin_eq_of_posCharPoly_imag_eq_zero`,
  `Papers.arxiv_2509_17519.repairedSextic`,
  `Papers.arxiv_2509_17519.repairedGamma1`–`repairedGamma6`,
  `Papers.arxiv_2509_17519.repairedSextic_eq_poly`,
  `Papers.arxiv_2509_17519.repairedGamma6_eq`,
  `Papers.arxiv_2509_17519.continuous_repairedSextic`,
  `Papers.arxiv_2509_17519.strictMonoOn_repairedSextic_of_nonneg`.
* **Critical angles, delays, & repaired stability**:
  `Papers.arxiv_2509_17519.criticalAngle`, `Papers.arxiv_2509_17519.criticalDelay`,
  `Papers.arxiv_2509_17519.criticalAngle_mem_Ico`,
  `Papers.arxiv_2509_17519.cos_sin_criticalAngle`,
  `Papers.arxiv_2509_17519.posCharPoly_imag_criticalDelay_eq_zero`,
  `Papers.arxiv_2509_17519.criticalDelay_pos_of_condH2`,
  `Papers.arxiv_2509_17519.tendsto_criticalDelay_atTop`,
  `Papers.arxiv_2509_17519.exists_tau_posCharPoly_imag_eq_zero_iff`,
  `Papers.arxiv_2509_17519.not_posCharPoly_imag_eq_zero_of_lt_criticalDelay`,
  `Papers.arxiv_2509_17519.exists_pos_root_repairedSextic_of_neg`,
  `Papers.arxiv_2509_17519.forall_re_neg_of_no_pos_root_repairedSextic`,
  `Papers.arxiv_2509_17519.forall_re_neg_of_no_pos_root_repairedSextic_of_denom_ne_zero`.
* **Printed sextic errata & Lemma 3/4 counterexample**:
  `Papers.arxiv_2509_17519.paperGamma1`–`paperGamma6`,
  `Papers.arxiv_2509_17519.paperSextic`, `Papers.arxiv_2509_17519.PaperCondH3`,
  `Papers.arxiv_2509_17519.paperSextic_eq_add_sub`,
  `Papers.arxiv_2509_17519.paperGamma6_nonneg`,
  `Papers.arxiv_2509_17519.not_paperGamma6_neg`,
  `Papers.arxiv_2509_17519.counterexampleLemma34Parameters`,
  `Papers.arxiv_2509_17519.counterexampleLemma34Eq`,
  `Papers.arxiv_2509_17519.counterexampleLemma34_isPositive_eq`,
  `Papers.arxiv_2509_17519.counterexampleLemma34_refutes_lemmas34`,
  `Papers.arxiv_2509_17519.counterexampleLemma34_exactly_two_pos_roots`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 4 (lines 358–452):
- Case (b), eq. `\label{4.10}`–`\label{4.15}`, Lemmas 2–4, critical delays `τ_k^{(j)}`:
  `posCharPoly_imag_eq_zero_iff`, `posCharPoly_imag_eq_zero_iff_cos_sin`, `repairedSextic`,
  `criticalAngle`, `criticalDelay`, `posCharPoly_imag_criticalDelay_eq_zero`,
  `exists_pos_root_repairedSextic_of_neg`, `forall_re_neg_of_no_pos_root_repairedSextic`,
  `paperSextic`, `PaperCondH3`.

## Formalization Notes

Three statement discrepancies in Section 4 (lines 358–452) of `arXiv:2509.17519v1`:
1. In eq. (4.13)–(4.15), `paperGamma1`–`paperGamma6` equal `D^2 + N_c^2 - m N_{s,0}^2`
   (`paperSextic_eq_add_sub`) instead of `D^2 - N_c^2 - m N_{s,0}^2`, forcing `paperGamma6 ≥ 0`
   (`paperGamma6_nonneg`, `not_paperGamma6_neg`) and vacuity of printed Lemma 2; `repairedSextic`
   restores Lemma 2 (`exists_pos_root_repairedSextic_of_neg`).
2. Lemmas 3–4 (`γ₆ > 0` and `PaperCondH3`) and the six-positive-roots claim at line 432 fail on
   genuine positive equilibria satisfying `(H1)` and `(H2)` (`counterexampleLemma34_isPositive_eq`,
   `counterexampleLemma34_refutes_lemmas34`, `counterexampleLemma34_exactly_two_pos_roots`).
3. Line 439 uses bare `arccos`, omitting the `2π - arccos` quadrant adjustment when `sin(τ ω) < 0`
   (`criticalAngle` and `cos_sin_criticalAngle` repair all quadrants).
-/

public section

open Filter Set Topology
open scoped Real

namespace Papers.arxiv_2509_17519

noncomputable section

section PurelyImaginaryAndSextic

private lemma exp_imag_mul (τ ω : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) =
      (Real.cos (τ * ω) : ℂ) + (Real.sin (τ * ω) : ℂ) * Complex.I ∧
    Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (τ * ω) : ℂ) - (Real.sin (τ * ω) : ℂ) * Complex.I := by
  refine ⟨?_, ?_⟩
  · have harg : Complex.I * (ω : ℂ) * (τ : ℂ) = ((τ * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  · have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = (-(τ * ω) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

/-- **Real/imaginary splitting eq. (4.10)** for purely imaginary roots `z = i ω`. -/
theorem posCharPoly_imag_eq_zero_iff (p : Parameters) (e : Fin 3 → ℝ) (τ ω : ℝ) :
    posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0 ↔
      (delta1 p e - delta3 p e * ω ^ 2 + delta7 p e) * Real.cos (τ * ω) +
          (ω ^ 3 - delta2 p e * ω + delta6 p e * ω) * Real.sin (τ * ω) = -delta5 p e ∧
        (delta2 p e * ω - ω ^ 3 + delta6 p e * ω) * Real.cos (τ * ω) +
          (delta1 p e - delta3 p e * ω ^ 2 - delta7 p e) * Real.sin (τ * ω) =
        -delta4 p e * ω := by
  rw [← posCharPolyShifted_eq_zero_iff, posCharPolyShifted_apply]
  have ⟨hexp_p, hexp_m⟩ := exp_imag_mul τ ω
  have hsq : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hcube : (Complex.I * (ω : ℂ)) ^ 3 = -((ω ^ 3 : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, hsq]; push_cast; ring
  rw [hexp_p, hexp_m, hcube, hsq, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Cramer determinant `D(m)` in eq. (4.11)–(4.12) with `m = ω ^ 2`. -/
def imagDenom (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  m * (m - delta2 p e) ^ 2 + (delta1 p e - delta3 p e * m) ^ 2 -
    delta6 p e ^ 2 * m - delta7 p e ^ 2

/-- Cosine numerator `N_c(m)` in eq. (4.11) with `m = ω ^ 2`. -/
def imagCosNum (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  delta4 p e * m * (m - delta2 p e + delta6 p e) +
    delta5 p e * (delta3 p e * m - delta1 p e + delta7 p e)

/-- Polynomial factor `N_{s,0}(m)` of the sine numerator in eq. (4.12) with `m = ω ^ 2`. -/
def imagSinFactor (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  delta3 p e * delta4 p e * m + delta5 p e * (delta2 p e + delta6 p e - m) -
    delta1 p e * delta4 p e - delta4 p e * delta7 p e

/-- Sine numerator `N_s(ω) = ω * imagSinFactor p e (ω ^ 2)` in eq. (4.12). -/
def imagSinNum (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) : ℝ := ω * imagSinFactor p e (ω ^ 2)

lemma imagDenom_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    imagDenom p e m = m * (m - delta2 p e) ^ 2 + (delta1 p e - delta3 p e * m) ^ 2 -
      delta6 p e ^ 2 * m - delta7 p e ^ 2 := by
  rfl

lemma imagDenom_sq (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) :
    imagDenom p e (ω ^ 2) = (ω ^ 3 - delta2 p e * ω) ^ 2 +
      (delta1 p e - delta3 p e * ω ^ 2) ^ 2 - delta6 p e ^ 2 * ω ^ 2 - delta7 p e ^ 2 := by
  rw [imagDenom_def]; ring

lemma imagCosNum_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    imagCosNum p e m = delta4 p e * m * (m - delta2 p e + delta6 p e) +
      delta5 p e * (delta3 p e * m - delta1 p e + delta7 p e) := by
  rfl

lemma imagSinFactor_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    imagSinFactor p e m = delta3 p e * delta4 p e * m +
      delta5 p e * (delta2 p e + delta6 p e - m) - delta1 p e * delta4 p e -
      delta4 p e * delta7 p e := by
  rfl

lemma imagSinNum_def (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) :
    imagSinNum p e ω = ω * imagSinFactor p e (ω ^ 2) := by
  rfl

/-- **Exact Cramer equivalence eq. (4.11)–(4.12)** when `imagDenom p e (ω ^ 2) ≠ 0`. -/
theorem posCharPoly_imag_eq_zero_iff_cos_sin (p : Parameters) (e : Fin 3 → ℝ) {τ ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0) :
    posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0 ↔
      Real.cos (τ * ω) = imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2) ∧
        Real.sin (τ * ω) = imagSinNum p e ω / imagDenom p e (ω ^ 2) := by
  rw [posCharPoly_imag_eq_zero_iff]
  set c := Real.cos (τ * ω); set s := Real.sin (τ * ω)
  set A := delta1 p e - delta3 p e * ω ^ 2 + delta7 p e
  set B := ω ^ 3 - delta2 p e * ω + delta6 p e * ω
  set C := delta2 p e * ω - ω ^ 3 + delta6 p e * ω
  set E := delta1 p e - delta3 p e * ω ^ 2 - delta7 p e
  have hdet : A * E - B * C = imagDenom p e (ω ^ 2) := by
    dsimp [A, B, C, E]; rw [imagDenom_def]; ring
  have hNc : E * (-delta5 p e) - B * (-delta4 p e * ω) = imagCosNum p e (ω ^ 2) := by
    dsimp [B, E]; rw [imagCosNum_def]; ring
  have hNs : -C * (-delta5 p e) + A * (-delta4 p e * ω) = imagSinNum p e ω := by
    dsimp [A, C]; rw [imagSinNum_def, imagSinFactor_def]; ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨eq_div_of_mul_eq hD ?_, eq_div_of_mul_eq hD ?_⟩
    · rw [← hdet, ← hNc, ← h1, ← h2]; ring
    · rw [← hdet, ← hNs, ← h1, ← h2]; ring
  · rintro ⟨hc, hs⟩
    rw [hc, hs]
    constructor <;> (field_simp [hD]; rw [← hdet, ← hNc, ← hNs]; ring)

/-- Forward Cramer formula eq. (4.11)–(4.12). -/
theorem cos_sin_eq_of_posCharPoly_imag_eq_zero (p : Parameters) (e : Fin 3 → ℝ) {τ ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0) (hz : posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0) :
    Real.cos (τ * ω) = imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2) ∧
      Real.sin (τ * ω) = imagSinNum p e ω / imagDenom p e (ω ^ 2) :=
  (posCharPoly_imag_eq_zero_iff_cos_sin p e hD).mp hz

/-- **Repaired sextic** `D(m)^2 - N_c(m)^2 - m * N_{s,0}(m)^2` in `m = ω ^ 2`. -/
def repairedSextic (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  imagDenom p e m ^ 2 - imagCosNum p e m ^ 2 - m * imagSinFactor p e m ^ 2

lemma repairedSextic_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    repairedSextic p e m =
      imagDenom p e m ^ 2 - imagCosNum p e m ^ 2 - m * imagSinFactor p e m ^ 2 := by
  rfl

/-- Expanded `m^5` coefficient of `repairedSextic`. -/
def repairedGamma1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  2 * delta3 p e ^ 2 - 4 * delta2 p e

lemma repairedGamma1_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma1 p e = 2 * delta3 p e ^ 2 - 4 * delta2 p e := by
  rfl

/-- Expanded `m^4` coefficient of `repairedSextic`. -/
def repairedGamma2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d6 := delta6 p e
  d3 ^ 4 - 4 * d2 * d3 ^ 2 - 4 * d1 * d3 + 6 * d2 ^ 2 - d4 ^ 2 - 2 * d6 ^ 2

lemma repairedGamma2_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma2 p e =
      delta3 p e ^ 4 - 4 * delta2 p e * delta3 p e ^ 2 - 4 * delta1 p e * delta3 p e +
        6 * delta2 p e ^ 2 - delta4 p e ^ 2 - 2 * delta6 p e ^ 2 := by
  rfl

/-- Expanded `m^3` coefficient of `repairedSextic`. -/
def repairedGamma3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  (-4 * d2 ^ 3 + 2 * d3 ^ 2 * d2 ^ 2 + 2 * d4 ^ 2 * d2 + 4 * d6 ^ 2 * d2 + 8 * d1 * d3 * d2 -
    4 * d1 * d3 ^ 3 + 2 * d1 ^ 2 - d3 ^ 2 * d4 ^ 2 - d5 ^ 2 - 2 * d3 ^ 2 * d6 ^ 2 - 2 * d7 ^ 2 -
    2 * d4 ^ 2 * d6)

lemma repairedGamma3_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma3 p e =
      -4 * delta2 p e ^ 3 + 2 * delta3 p e ^ 2 * delta2 p e ^ 2 +
        2 * delta4 p e ^ 2 * delta2 p e + 4 * delta6 p e ^ 2 * delta2 p e +
        8 * delta1 p e * delta3 p e * delta2 p e - 4 * delta1 p e * delta3 p e ^ 3 +
        2 * delta1 p e ^ 2 - delta3 p e ^ 2 * delta4 p e ^ 2 - delta5 p e ^ 2 -
        2 * delta3 p e ^ 2 * delta6 p e ^ 2 - 2 * delta7 p e ^ 2 -
        2 * delta4 p e ^ 2 * delta6 p e := by
  rfl

/-- Expanded `m^2` coefficient of `repairedSextic`. -/
def repairedGamma4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  d2 ^ 4 - d4 ^ 2 * d2 ^ 2 - 2 * d6 ^ 2 * d2 ^ 2 - 4 * d1 * d3 * d2 ^ 2 - 4 * d1 ^ 2 * d2 +
    2 * d5 ^ 2 * d2 + 4 * d7 ^ 2 * d2 + 2 * d4 ^ 2 * d6 * d2 + d6 ^ 4 + 6 * d1 ^ 2 * d3 ^ 2 +
    2 * d1 * d3 * d4 ^ 2 - d3 ^ 2 * d5 ^ 2 - d4 ^ 2 * d6 ^ 2 + 4 * d1 * d3 * d6 ^ 2 -
    2 * d3 ^ 2 * d7 ^ 2 + 2 * d5 ^ 2 * d6 + 2 * d3 * d4 ^ 2 * d7 - 4 * d3 * d4 * d5 * d6 -
    4 * d4 * d5 * d7

lemma repairedGamma4_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma4 p e =
      delta2 p e ^ 4 - delta4 p e ^ 2 * delta2 p e ^ 2 - 2 * delta6 p e ^ 2 * delta2 p e ^ 2 -
        4 * delta1 p e * delta3 p e * delta2 p e ^ 2 - 4 * delta1 p e ^ 2 * delta2 p e +
        2 * delta5 p e ^ 2 * delta2 p e + 4 * delta7 p e ^ 2 * delta2 p e +
        2 * delta4 p e ^ 2 * delta6 p e * delta2 p e + delta6 p e ^ 4 +
        6 * delta1 p e ^ 2 * delta3 p e ^ 2 + 2 * delta1 p e * delta3 p e * delta4 p e ^ 2 -
        delta3 p e ^ 2 * delta5 p e ^ 2 - delta4 p e ^ 2 * delta6 p e ^ 2 +
        4 * delta1 p e * delta3 p e * delta6 p e ^ 2 - 2 * delta3 p e ^ 2 * delta7 p e ^ 2 +
        2 * delta5 p e ^ 2 * delta6 p e + 2 * delta3 p e * delta4 p e ^ 2 * delta7 p e -
        4 * delta3 p e * delta4 p e * delta5 p e * delta6 p e -
        4 * delta4 p e * delta5 p e * delta7 p e := by
  rfl

/-- Expanded `m` coefficient of `repairedSextic`. -/
def repairedGamma5 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  (-4 * d3 * d1 ^ 3 + 2 * d2 ^ 2 * d1 ^ 2 - d4 ^ 2 * d1 ^ 2 - 2 * d6 ^ 2 * d1 ^ 2 +
    2 * d3 * d5 ^ 2 * d1 + 4 * d3 * d7 ^ 2 * d1 - 2 * d4 ^ 2 * d7 * d1 + 4 * d4 * d5 * d6 * d1 -
    d2 ^ 2 * d5 ^ 2 - d5 ^ 2 * d6 ^ 2 - 2 * d2 ^ 2 * d7 ^ 2 - d4 ^ 2 * d7 ^ 2 +
    2 * d6 ^ 2 * d7 ^ 2 - 2 * d2 * d5 ^ 2 * d6 - 2 * d3 * d5 ^ 2 * d7 + 4 * d2 * d4 * d5 * d7)

lemma repairedGamma5_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma5 p e =
      -4 * delta3 p e * delta1 p e ^ 3 + 2 * delta2 p e ^ 2 * delta1 p e ^ 2 -
        delta4 p e ^ 2 * delta1 p e ^ 2 - 2 * delta6 p e ^ 2 * delta1 p e ^ 2 +
        2 * delta3 p e * delta5 p e ^ 2 * delta1 p e +
        4 * delta3 p e * delta7 p e ^ 2 * delta1 p e -
        2 * delta4 p e ^ 2 * delta7 p e * delta1 p e +
        4 * delta4 p e * delta5 p e * delta6 p e * delta1 p e -
        delta2 p e ^ 2 * delta5 p e ^ 2 - delta5 p e ^ 2 * delta6 p e ^ 2 -
        2 * delta2 p e ^ 2 * delta7 p e ^ 2 - delta4 p e ^ 2 * delta7 p e ^ 2 +
        2 * delta6 p e ^ 2 * delta7 p e ^ 2 - 2 * delta2 p e * delta5 p e ^ 2 * delta6 p e -
        2 * delta3 p e * delta5 p e ^ 2 * delta7 p e +
        4 * delta2 p e * delta4 p e * delta5 p e * delta7 p e := by
  rfl

/-- Expanded constant term of `repairedSextic`. -/
def repairedGamma6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d5 := delta5 p e; let d7 := delta7 p e
  d1 ^ 4 - d5 ^ 2 * d1 ^ 2 - 2 * d7 ^ 2 * d1 ^ 2 + 2 * d5 ^ 2 * d7 * d1 + d7 ^ 4 - d5 ^ 2 * d7 ^ 2

lemma repairedGamma6_def (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma6 p e =
      delta1 p e ^ 4 - delta5 p e ^ 2 * delta1 p e ^ 2 - 2 * delta7 p e ^ 2 * delta1 p e ^ 2 +
        2 * delta5 p e ^ 2 * delta7 p e * delta1 p e + delta7 p e ^ 4 -
        delta5 p e ^ 2 * delta7 p e ^ 2 := by
  rfl

/-- Expanded monic degree-6 polynomial form of `repairedSextic`. -/
theorem repairedSextic_eq_poly (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    repairedSextic p e m = m ^ 6 + repairedGamma1 p e * m ^ 5 + repairedGamma2 p e * m ^ 4 +
      repairedGamma3 p e * m ^ 3 + repairedGamma4 p e * m ^ 2 +
      repairedGamma5 p e * m + repairedGamma6 p e := by
  simp only [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def,
    repairedGamma1_def, repairedGamma2_def, repairedGamma3_def, repairedGamma4_def,
    repairedGamma5_def, repairedGamma6_def]
  ring

/-- Exact factorization of `repairedGamma6`. -/
theorem repairedGamma6_eq (p : Parameters) (e : Fin 3 → ℝ) :
    repairedGamma6 p e =
      (delta1 p e - delta7 p e) ^ 2 * ((delta1 p e + delta7 p e) ^ 2 - delta5 p e ^ 2) := by
  rw [repairedGamma6_def]; ring

@[simp, grind =]
lemma repairedSextic_zero (p : Parameters) (e : Fin 3 → ℝ) :
    repairedSextic p e 0 = repairedGamma6 p e := by
  rw [repairedSextic_eq_poly]; ring

/-- Continuity of `repairedSextic p e`. -/
theorem continuous_repairedSextic (p : Parameters) (e : Fin 3 → ℝ) :
    Continuous (repairedSextic p e) := by
  have heq : repairedSextic p e = fun m ↦ m ^ 6 + repairedGamma1 p e * m ^ 5 +
      repairedGamma2 p e * m ^ 4 + repairedGamma3 p e * m ^ 3 +
      repairedGamma4 p e * m ^ 2 + repairedGamma5 p e * m + repairedGamma6 p e :=
    funext (repairedSextic_eq_poly p e)
  rw [heq]; fun_prop

/-- Strict monotonicity of `repairedSextic p e` on `[0, ∞)` when `repairedGamma1`–`5 ≥ 0`. -/
theorem strictMonoOn_repairedSextic_of_nonneg (p : Parameters) (e : Fin 3 → ℝ)
    (h1 : 0 ≤ repairedGamma1 p e) (h2 : 0 ≤ repairedGamma2 p e) (h3 : 0 ≤ repairedGamma3 p e)
    (h4 : 0 ≤ repairedGamma4 p e) (h5 : 0 ≤ repairedGamma5 p e) :
    StrictMonoOn (repairedSextic p e) (Ici 0) := by
  intro x hx y _ hxy
  rw [repairedSextic_eq_poly, repairedSextic_eq_poly]
  have hx_nn : 0 ≤ x := hx
  have h6 : x ^ 6 < y ^ 6 := pow_lt_pow_left₀ hxy hx_nn (by decide)
  have h5p : x ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ hx_nn hxy.le 5
  have h4p : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx_nn hxy.le 4
  have h3p : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx_nn hxy.le 3
  have h2p : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx_nn hxy.le 2
  nlinarith

/-- Quadrant-aware critical phase angle `θ₀ ∈ [0, 2π)` solving `(cos θ₀, sin θ₀) = (Nc/D, Ns/D)`.
-/
def criticalAngle (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) : ℝ :=
  if 0 ≤ imagSinNum p e ω / imagDenom p e (ω ^ 2) then
    Real.arccos (imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2))
  else
    2 * Real.pi - Real.arccos (imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2))

/-- Critical delay sequence `τ_j = (θ₀ + 2π j) / ω`. -/
def criticalDelay (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) (j : ℕ) : ℝ :=
  (criticalAngle p e ω + 2 * Real.pi * (j : ℝ)) / ω

lemma criticalAngle_def (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) :
    criticalAngle p e ω =
      if 0 ≤ imagSinNum p e ω / imagDenom p e (ω ^ 2) then
        Real.arccos (imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2))
      else
        2 * Real.pi - Real.arccos (imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2)) := by
  rfl

lemma criticalDelay_def (p : Parameters) (e : Fin 3 → ℝ) (ω : ℝ) (j : ℕ) :
    criticalDelay p e ω j = (criticalAngle p e ω + 2 * Real.pi * (j : ℝ)) / ω := by
  rfl

private lemma cos_sq_add_sin_sq_ratio {p : Parameters} {e : Fin 3 → ℝ} {ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0) (hF : repairedSextic p e (ω ^ 2) = 0) :
    (imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2)) ^ 2 +
      (imagSinNum p e ω / imagDenom p e (ω ^ 2)) ^ 2 = 1 := by
  rw [repairedSextic_def] at hF; rw [imagSinNum_def]; field_simp [hD]; linear_combination -hF

/-- `criticalAngle` lies in `[0, 2π)` at any root of `repairedSextic` with nonzero denominator. -/
theorem criticalAngle_mem_Ico {p : Parameters} {e : Fin 3 → ℝ} {ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0) (hF : repairedSextic p e (ω ^ 2) = 0) :
    criticalAngle p e ω ∈ Ico 0 (2 * Real.pi) := by
  have hunit := cos_sq_add_sin_sq_ratio hD hF
  rw [criticalAngle_def]
  set c := imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2)
  set s := imagSinNum p e ω / imagDenom p e (ω ^ 2)
  split_ifs with hs
  · exact ⟨Real.arccos_nonneg c, lt_of_le_of_lt (Real.arccos_le_pi c) (by linarith [Real.pi_pos])⟩
  · have hc_lt : c < 1 := by nlinarith [sq_pos_of_neg (lt_of_not_ge hs)]
    have harc_pos : 0 < Real.arccos c := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by nlinarith [sq_nonneg s]) hc_lt (le_refl 1)
    exact ⟨by linarith [Real.arccos_le_pi c], by linarith⟩

/-- Exact cosine and sine values of `criticalAngle`. -/
theorem cos_sin_criticalAngle {p : Parameters} {e : Fin 3 → ℝ} {ω : ℝ}
    (hD : imagDenom p e (ω ^ 2) ≠ 0) (hF : repairedSextic p e (ω ^ 2) = 0) :
    Real.cos (criticalAngle p e ω) = imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2) ∧
      Real.sin (criticalAngle p e ω) = imagSinNum p e ω / imagDenom p e (ω ^ 2) := by
  have hunit := cos_sq_add_sin_sq_ratio hD hF
  set c := imagCosNum p e (ω ^ 2) / imagDenom p e (ω ^ 2)
  set s := imagSinNum p e ω / imagDenom p e (ω ^ 2)
  have hc_abs : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  have hsqrt : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rw [criticalAngle_def]
  split_ifs with hs
  · exact ⟨Real.cos_arccos hc_abs.1 hc_abs.2, by rw [Real.sin_arccos, hsqrt, abs_of_nonneg hs]⟩
  · exact ⟨by rw [Real.cos_two_pi_sub, Real.cos_arccos hc_abs.1 hc_abs.2],
      by rw [Real.sin_two_pi_sub, Real.sin_arccos, hsqrt, abs_of_neg (lt_of_not_ge hs), neg_neg]⟩

/-- Every critical delay `criticalDelay p e ω j` yields the purely imaginary root `i ω`. -/
theorem posCharPoly_imag_criticalDelay_eq_zero {p : Parameters} {e : Fin 3 → ℝ} {ω : ℝ}
    (hω : ω ≠ 0) (hD : imagDenom p e (ω ^ 2) ≠ 0) (hF : repairedSextic p e (ω ^ 2) = 0)
    (j : ℕ) :
    posCharPoly p e (criticalDelay p e ω j) (Complex.I * (ω : ℂ)) = 0 := by
  rw [posCharPoly_imag_eq_zero_iff_cos_sin p e hD]
  have harg : criticalDelay p e ω j * ω = criticalAngle p e ω + (j : ℕ) * (2 * Real.pi) := by
    rw [criticalDelay_def]; field_simp [hω]
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact cos_sin_criticalAngle hD hF

/-- Strict positivity of `criticalDelay p e ω j` under `CondH2 p e`. -/
theorem criticalDelay_pos_of_condH2 {p : Parameters} {e : Fin 3 → ℝ} (hH2 : CondH2 p e)
    {ω : ℝ} (hω : 0 < ω) (hD : imagDenom p e (ω ^ 2) ≠ 0)
    (hF : repairedSextic p e (ω ^ 2) = 0) (j : ℕ) :
    0 < criticalDelay p e ω j := by
  have hnn : 0 ≤ criticalDelay p e ω j := by
    rw [criticalDelay_def]
    exact div_nonneg (add_nonneg (criticalAngle_mem_Ico hD hF).1 (by positivity)) hω.le
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hz := posCharPoly_imag_criticalDelay_eq_zero hω.ne' hD hF j
  rw [← h0] at hz
  have hre := (forall_re_neg_posCharPoly_zero_iff_condH2 p e).mpr hH2 (Complex.I * (ω : ℂ)) hz
  simp at hre

/-- Critical delays `criticalDelay p e ω j` diverge to `+∞` as `j → ∞` when `0 < ω`. -/
theorem tendsto_criticalDelay_atTop (p : Parameters) (e : Fin 3 → ℝ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun j : ℕ ↦ criticalDelay p e ω j) atTop atTop := by
  have heq : (fun j : ℕ ↦ criticalDelay p e ω j) =
      fun j : ℕ ↦ criticalAngle p e ω / ω + (2 * Real.pi / ω) * (j : ℝ) := by
    ext j; rw [criticalDelay_def]; ring
  rw [heq]
  exact tendsto_const_nhds.add_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))

/-- **Exact necessary and sufficient condition for purely imaginary roots** when `ω ≠ 0` and
`imagDenom p e (ω ^ 2) ≠ 0`. -/
theorem exists_tau_posCharPoly_imag_eq_zero_iff (p : Parameters) (e : Fin 3 → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (hD : imagDenom p e (ω ^ 2) ≠ 0) :
    (∃ τ : ℝ, posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0) ↔
      repairedSextic p e (ω ^ 2) = 0 := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨hc, hs⟩ := cos_sin_eq_of_posCharPoly_imag_eq_zero p e hD hτ
    have hsc := Real.sin_sq_add_cos_sq (τ * ω)
    rw [hc, hs, imagSinNum_def] at hsc; rw [repairedSextic_def]; field_simp [hD] at hsc; linarith
  · intro hF
    exact ⟨criticalDelay p e ω 0, posCharPoly_imag_criticalDelay_eq_zero hω hD hF 0⟩

/-- No nonnegative delay strictly below `criticalDelay p e ω 0` yields the imaginary root `i ω`. -/
theorem not_posCharPoly_imag_eq_zero_of_lt_criticalDelay {p : Parameters} {e : Fin 3 → ℝ}
    {τ ω : ℝ} (hτ : 0 ≤ τ) (hω : 0 < ω) (hD : imagDenom p e (ω ^ 2) ≠ 0)
    (hF : repairedSextic p e (ω ^ 2) = 0) (hlt : τ < criticalDelay p e ω 0) :
    posCharPoly p e τ (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hz
  obtain ⟨hc, hs⟩ := cos_sin_eq_of_posCharPoly_imag_eq_zero p e hD hz
  obtain ⟨hc0, hs0⟩ := cos_sin_criticalAngle hD hF
  have hexp_eq : Complex.exp ((τ * ω : ℝ) * Complex.I) =
      Complex.exp ((criticalAngle p e ω : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, hc0, hs0]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨k, hk⟩ := hexp_eq
  have hk_real : τ * ω = criticalAngle p e ω + k * (2 * Real.pi) := by
    have h1 : ((τ * ω : ℝ) : ℂ) * Complex.I =
        ((criticalAngle p e ω + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      calc ((τ * ω : ℝ) : ℂ) * Complex.I
          = (criticalAngle p e ω : ℂ) * Complex.I +
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = ((criticalAngle p e ω + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hprod_lt : τ * ω < criticalAngle p e ω := by
    have h1 := (mul_lt_mul_iff_left₀ hω).mpr hlt
    rwa [criticalDelay_def, Nat.cast_zero, mul_zero, add_zero, div_mul_cancel₀ _ hω.ne'] at h1
  have hmem := criticalAngle_mem_Ico hD hF
  have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
  have hk_real_le : (k : ℝ) ≤ -1 := by
    exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast hk_neg : k < 0)
  have hprod_nn : 0 ≤ τ * ω := mul_nonneg hτ hω.le
  nlinarith [Real.pi_pos, hmem.2]

/-- Printed `m^5` coefficient in eq. (4.13) of the paper. -/
def paperGamma1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ := 2 * delta3 p e ^ 2 - 4 * delta2 p e

lemma paperGamma1_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma1 p e = 2 * delta3 p e ^ 2 - 4 * delta2 p e := by
  rfl

/-- Printed `m^4` coefficient in eq. (4.13) of the paper. -/
def paperGamma2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d6 := delta6 p e
  d3 ^ 4 - 4 * d2 * d3 ^ 2 - 4 * d1 * d3 + 6 * d2 ^ 2 + d4 ^ 2 - 2 * d6 ^ 2

lemma paperGamma2_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma2 p e =
      delta3 p e ^ 4 - 4 * delta2 p e * delta3 p e ^ 2 - 4 * delta1 p e * delta3 p e +
        6 * delta2 p e ^ 2 + delta4 p e ^ 2 - 2 * delta6 p e ^ 2 := by
  rfl

/-- Printed `m^3` coefficient in eq. (4.13) of the paper. -/
def paperGamma3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  (-4 * d2 ^ 3 + 2 * d3 ^ 2 * d2 ^ 2 - 2 * d4 ^ 2 * d2 + 4 * d6 ^ 2 * d2 + 8 * d1 * d3 * d2 -
    4 * d1 * d3 ^ 3 + 2 * d1 ^ 2 - d3 ^ 2 * d4 ^ 2 - d5 ^ 2 - 2 * d3 ^ 2 * d6 ^ 2 - 2 * d7 ^ 2 +
    4 * d3 * d4 * d5 + 2 * d4 ^ 2 * d6)

lemma paperGamma3_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma3 p e =
      -4 * delta2 p e ^ 3 + 2 * delta3 p e ^ 2 * delta2 p e ^ 2 -
        2 * delta4 p e ^ 2 * delta2 p e + 4 * delta6 p e ^ 2 * delta2 p e +
        8 * delta1 p e * delta3 p e * delta2 p e - 4 * delta1 p e * delta3 p e ^ 3 +
        2 * delta1 p e ^ 2 - delta3 p e ^ 2 * delta4 p e ^ 2 - delta5 p e ^ 2 -
        2 * delta3 p e ^ 2 * delta6 p e ^ 2 - 2 * delta7 p e ^ 2 +
        4 * delta3 p e * delta4 p e * delta5 p e + 2 * delta4 p e ^ 2 * delta6 p e := by
  rfl

/-- Printed `m^2` coefficient in eq. (4.13) of the paper. -/
def paperGamma4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  d2 ^ 4 + d4 ^ 2 * d2 ^ 2 - 2 * d6 ^ 2 * d2 ^ 2 - 4 * d1 * d3 * d2 ^ 2 - 4 * d1 ^ 2 * d2 +
    2 * d5 ^ 2 * d2 + 4 * d7 ^ 2 * d2 - 4 * d3 * d4 * d5 * d2 - 2 * d4 ^ 2 * d6 * d2 + d6 ^ 4 +
    6 * d1 ^ 2 * d3 ^ 2 + 2 * d1 * d3 * d4 ^ 2 + d3 ^ 2 * d5 ^ 2 + d4 ^ 2 * d6 ^ 2 +
    4 * d1 * d3 * d6 ^ 2 - 2 * d3 ^ 2 * d7 ^ 2 - 4 * d1 * d4 * d5 + 2 * d5 ^ 2 * d6 +
    2 * d3 * d4 ^ 2 * d7

lemma paperGamma4_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma4 p e =
      delta2 p e ^ 4 + delta4 p e ^ 2 * delta2 p e ^ 2 - 2 * delta6 p e ^ 2 * delta2 p e ^ 2 -
        4 * delta1 p e * delta3 p e * delta2 p e ^ 2 - 4 * delta1 p e ^ 2 * delta2 p e +
        2 * delta5 p e ^ 2 * delta2 p e + 4 * delta7 p e ^ 2 * delta2 p e -
        4 * delta3 p e * delta4 p e * delta5 p e * delta2 p e -
        2 * delta4 p e ^ 2 * delta6 p e * delta2 p e + delta6 p e ^ 4 +
        6 * delta1 p e ^ 2 * delta3 p e ^ 2 + 2 * delta1 p e * delta3 p e * delta4 p e ^ 2 +
        delta3 p e ^ 2 * delta5 p e ^ 2 + delta4 p e ^ 2 * delta6 p e ^ 2 +
        4 * delta1 p e * delta3 p e * delta6 p e ^ 2 - 2 * delta3 p e ^ 2 * delta7 p e ^ 2 -
        4 * delta1 p e * delta4 p e * delta5 p e + 2 * delta5 p e ^ 2 * delta6 p e +
        2 * delta3 p e * delta4 p e ^ 2 * delta7 p e := by
  rfl

/-- Printed `m` coefficient in eq. (4.13) of the paper. -/
def paperGamma5 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d2 := delta2 p e; let d3 := delta3 p e
  let d4 := delta4 p e; let d5 := delta5 p e; let d6 := delta6 p e; let d7 := delta7 p e
  (-4 * d3 * d1 ^ 3 + 2 * d2 ^ 2 * d1 ^ 2 - d4 ^ 2 * d1 ^ 2 - 2 * d6 ^ 2 * d1 ^ 2 -
    2 * d3 * d5 ^ 2 * d1 + 4 * d3 * d7 ^ 2 * d1 + 4 * d2 * d4 * d5 * d1 - 2 * d4 ^ 2 * d7 * d1 -
    d2 ^ 2 * d5 ^ 2 - d5 ^ 2 * d6 ^ 2 - 2 * d2 ^ 2 * d7 ^ 2 - d4 ^ 2 * d7 ^ 2 +
    2 * d6 ^ 2 * d7 ^ 2 - 2 * d2 * d5 ^ 2 * d6 + 2 * d3 * d5 ^ 2 * d7 + 4 * d4 * d5 * d6 * d7)

lemma paperGamma5_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma5 p e =
      -4 * delta3 p e * delta1 p e ^ 3 + 2 * delta2 p e ^ 2 * delta1 p e ^ 2 -
        delta4 p e ^ 2 * delta1 p e ^ 2 - 2 * delta6 p e ^ 2 * delta1 p e ^ 2 -
        2 * delta3 p e * delta5 p e ^ 2 * delta1 p e +
        4 * delta3 p e * delta7 p e ^ 2 * delta1 p e +
        4 * delta2 p e * delta4 p e * delta5 p e * delta1 p e -
        2 * delta4 p e ^ 2 * delta7 p e * delta1 p e -
        delta2 p e ^ 2 * delta5 p e ^ 2 - delta5 p e ^ 2 * delta6 p e ^ 2 -
        2 * delta2 p e ^ 2 * delta7 p e ^ 2 - delta4 p e ^ 2 * delta7 p e ^ 2 +
        2 * delta6 p e ^ 2 * delta7 p e ^ 2 - 2 * delta2 p e * delta5 p e ^ 2 * delta6 p e +
        2 * delta3 p e * delta5 p e ^ 2 * delta7 p e +
        4 * delta4 p e * delta5 p e * delta6 p e * delta7 p e := by
  rfl

/-- Printed constant term `γ₆` in eq. (4.13) of the paper. -/
def paperGamma6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  let d1 := delta1 p e; let d5 := delta5 p e; let d7 := delta7 p e
  d1 ^ 4 + d5 ^ 2 * d1 ^ 2 - 2 * d7 ^ 2 * d1 ^ 2 - 2 * d5 ^ 2 * d7 * d1 + d7 ^ 4 + d5 ^ 2 * d7 ^ 2

lemma paperGamma6_def (p : Parameters) (e : Fin 3 → ℝ) :
    paperGamma6 p e =
      delta1 p e ^ 4 + delta5 p e ^ 2 * delta1 p e ^ 2 - 2 * delta7 p e ^ 2 * delta1 p e ^ 2 -
        2 * delta5 p e ^ 2 * delta7 p e * delta1 p e + delta7 p e ^ 4 +
        delta5 p e ^ 2 * delta7 p e ^ 2 := by
  rfl

/-- Printed sextic `F(m)` from eq. (4.13)–(4.15) of the paper. -/
def paperSextic (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  m ^ 6 + paperGamma1 p e * m ^ 5 + paperGamma2 p e * m ^ 4 + paperGamma3 p e * m ^ 3 +
    paperGamma4 p e * m ^ 2 + paperGamma5 p e * m + paperGamma6 p e

/-- Printed condition `(H3)` from Lemma 4 of the paper. -/
def PaperCondH3 (p : Parameters) (e : Fin 3 → ℝ) : Prop :=
  delta5 p e ^ 2 < 2 * delta7 p e ^ 2 ∧
    delta1 p e ^ 4 + delta7 p e ^ 4 + delta5 p e ^ 2 * delta7 p e ^ 2 <
      2 * delta5 p e ^ 2 * delta7 p e * delta1 p e

lemma paperSextic_def (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    paperSextic p e m = m ^ 6 + paperGamma1 p e * m ^ 5 + paperGamma2 p e * m ^ 4 +
      paperGamma3 p e * m ^ 3 + paperGamma4 p e * m ^ 2 +
      paperGamma5 p e * m + paperGamma6 p e := by
  rfl

lemma paperCondH3_def (p : Parameters) (e : Fin 3 → ℝ) :
    PaperCondH3 p e = (delta5 p e ^ 2 < 2 * delta7 p e ^ 2 ∧
      delta1 p e ^ 4 + delta7 p e ^ 4 + delta5 p e ^ 2 * delta7 p e ^ 2 <
        2 * delta5 p e ^ 2 * delta7 p e * delta1 p e) := by
  rfl

@[simp, grind =]
lemma paperCondH3_iff (p : Parameters) (e : Fin 3 → ℝ) :
    PaperCondH3 p e ↔ delta5 p e ^ 2 < 2 * delta7 p e ^ 2 ∧
      delta1 p e ^ 4 + delta7 p e ^ 4 + delta5 p e ^ 2 * delta7 p e ^ 2 <
        2 * delta5 p e ^ 2 * delta7 p e * delta1 p e := by
  rfl

/-- **Erratum 1 (eq. (4.13) sign discrepancy)**: `paperSextic` equals
`D(m)^2 + N_c(m)^2 - m * N_{s,0}(m)^2` rather than `D(m)^2 - N_c(m)^2 - m * N_{s,0}(m)^2`. -/
theorem paperSextic_eq_add_sub (p : Parameters) (e : Fin 3 → ℝ) (m : ℝ) :
    paperSextic p e m =
      imagDenom p e m ^ 2 + imagCosNum p e m ^ 2 - m * imagSinFactor p e m ^ 2 := by
  simp only [paperSextic_def, paperGamma1_def, paperGamma2_def, paperGamma3_def,
    paperGamma4_def, paperGamma5_def, paperGamma6_def, imagDenom_def, imagCosNum_def,
    imagSinFactor_def]
  ring

/-- **Erratum 1 (vacuity of printed Lemma 2)**: `paperGamma6 p e` is always nonnegative. -/
theorem paperGamma6_nonneg (p : Parameters) (e : Fin 3 → ℝ) : 0 ≤ paperGamma6 p e := by
  have hfac : paperGamma6 p e = (delta1 p e ^ 2 - delta7 p e ^ 2) ^ 2 +
      delta5 p e ^ 2 * (delta1 p e - delta7 p e) ^ 2 := by rw [paperGamma6_def]; ring
  rw [hfac]; positivity

/-- Negation of the printed Lemma 2 hypothesis `paperGamma6 p e < 0`. -/
theorem not_paperGamma6_neg (p : Parameters) (e : Fin 3 → ℝ) : ¬ paperGamma6 p e < 0 :=
  not_lt_of_ge (paperGamma6_nonneg p e)

private lemma pos_of_sextic_bound {g1 g2 g3 g4 g5 g6 B M : ℝ}
    (hB : B = |g1| + |g2| + |g3| + |g4| + |g5| + |g6|) (hM : M = 1 + B) :
    0 ≤ M ∧ 0 < M ^ 6 + g1 * M ^ 5 + g2 * M ^ 4 + g3 * M ^ 3 + g4 * M ^ 2 + g5 * M + g6 := by
  have hB_nn : 0 ≤ B := by rw [hB]; positivity
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hterm : ∀ (c : ℝ) (k : ℕ), k ≤ 5 → -(|c| * M ^ 5) ≤ c * M ^ k := fun c k hk ↦ by
    have h1 : -(|c| * M ^ 5) ≤ -(|c| * M ^ k) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hk) (abs_nonneg c))
    have h2 : -(|c| * M ^ k) ≤ c * M ^ k := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le c) (pow_nonneg hM0 k)
    exact h1.trans h2
  have ht1 := hterm g1 5 (by decide)
  have ht2 := hterm g2 4 (by decide)
  have ht3 := hterm g3 3 (by decide)
  have ht4 := hterm g4 2 (by decide)
  have ht5 := hterm g5 1 (by decide)
  have ht6 := hterm g6 0 (by decide)
  simp only [pow_one, pow_zero, mul_one] at ht5 ht6
  have hsum : B * M ^ 5 = |g1| * M ^ 5 + |g2| * M ^ 5 + |g3| * M ^ 5 +
      |g4| * M ^ 5 + |g5| * M ^ 5 + |g6| * M ^ 5 := by rw [hB]; ring
  have hMB : M ^ 6 - B * M ^ 5 = M ^ 5 := by rw [hM]; ring
  have hM5 : 0 < M ^ 5 := pow_pos (by linarith) 5
  exact ⟨hM0, by linarith⟩

/-- **Repaired Lemma 2**: if `repairedGamma6 p e < 0`, `repairedSextic p e` has a positive root. -/
theorem exists_pos_root_repairedSextic_of_neg {p : Parameters} {e : Fin 3 → ℝ}
    (hneg : repairedGamma6 p e < 0) : ∃ m > 0, repairedSextic p e m = 0 := by
  obtain ⟨hM0, hFM⟩ := pos_of_sextic_bound
    (g1 := repairedGamma1 p e) (g2 := repairedGamma2 p e) (g3 := repairedGamma3 p e)
    (g4 := repairedGamma4 p e) (g5 := repairedGamma5 p e) (g6 := repairedGamma6 p e) rfl rfl
  rw [← repairedSextic_eq_poly] at hFM
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Ioo hM0
    (continuous_repairedSextic p e).continuousOn
    ⟨by simpa [repairedSextic_zero] using hneg, hFM⟩
  exact ⟨m, hm_mem.1, hm_eq⟩

private lemma posCharPoly_imag_neg {p : Parameters} {e : Fin 3 → ℝ} {τ ω : ℝ}
    (hz : posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0) :
    posCharPoly p e τ (Complex.I * ((-ω : ℝ) : ℂ)) = 0 := by
  have hstar : Complex.I * ((-ω : ℝ) : ℂ) = star (Complex.I * (ω : ℂ)) := by
    apply Complex.ext <;> simp
  rw [hstar, posCharPoly_conj, hz, star_zero]

/-- **Repaired absolute stability theorem**: if `CondH2 p e` holds, `repairedSextic p e` has no
positive real root, and no degenerate zero of `imagDenom` yields an imaginary root of
`posCharPoly`, then every root of `posCharPoly p e τ` satisfies `z.re < 0` for all `τ ≥ 0`. -/
theorem forall_re_neg_of_no_pos_root_repairedSextic {p : Parameters} {e : Fin 3 → ℝ}
    (hH2 : CondH2 p e) (hno : ∀ m > 0, repairedSextic p e m ≠ 0)
    (hdeg : ∀ ω > 0, imagDenom p e (ω ^ 2) = 0 →
      ∀ τ ≥ 0, posCharPoly p e τ (Complex.I * (ω : ℂ)) ≠ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : posCharPoly p e τ z = 0) : z.re < 0 := by
  have hpos : ∀ s : ℝ, 0 ≤ s → ∀ ω : ℝ, 0 < ω →
      posCharPoly p e s (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s hs ω hω hzero
    by_cases hD : imagDenom p e (ω ^ 2) = 0
    · exact hdeg ω hω hD s hs hzero
    · exact hno (ω ^ 2) (sq_pos_of_pos hω)
        ((exists_tau_posCharPoly_imag_eq_zero_iff p e hω.ne' hD).mp ⟨s, hzero⟩)
  have himag : ∀ s ∈ Icc 0 τ, ∀ ω : ℝ, posCharPoly p e s (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s hs ω hzero
    rcases lt_trichotomy ω 0 with hω | rfl | hω
    · exact hpos s hs.1 (-ω) (neg_pos.mpr hω) (posCharPoly_imag_neg hzero)
    · rw [Complex.ofReal_zero, mul_zero] at hzero
      exact posCharPoly_zero_ne_zero_of_condH2 p e hH2 s hzero
    · exact hpos s hs.1 ω hω hzero
  exact posCharPoly_ruanWei_forall_re_neg p e le_rfl
    ((forall_re_neg_posCharPoly_zero_iff_condH2 p e).mpr hH2) himag ⟨hτ, le_rfl⟩ hz

/-- Corollary of `forall_re_neg_of_no_pos_root_repairedSextic` when `imagDenom ≠ 0` on `(0, ∞)`. -/
theorem forall_re_neg_of_no_pos_root_repairedSextic_of_denom_ne_zero {p : Parameters}
    {e : Fin 3 → ℝ} (hH2 : CondH2 p e) (hno : ∀ m > 0, repairedSextic p e m ≠ 0)
    (hD : ∀ m > 0, imagDenom p e m ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ}
    (hz : posCharPoly p e τ z = 0) : z.re < 0 :=
  forall_re_neg_of_no_pos_root_repairedSextic hH2 hno
    (fun ω hω h0 _ _ ↦ absurd h0 (hD (ω ^ 2) (sq_pos_of_pos hω))) hτ hz

/-- Parameters for the genuine positive equilibrium counterexample refuting Lemmas 3 and 4 and
the line 432 six-positive-roots claim. -/
def counterexampleLemma34Parameters : Parameters :=
  ⟨77 / 128, 7 / 4, 7 / 32, 231 / 32, 1 / 2, 1, 3 / 4⟩

/-- Positive equilibrium `e_c = ![1, 1/2, 1/4]` for `counterexampleLemma34Parameters`. -/
def counterexampleLemma34Eq : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]

lemma counterexampleLemma34Parameters_def :
    counterexampleLemma34Parameters =
      (⟨77 / 128, 7 / 4, 7 / 32, 231 / 32, 1 / 2, 1, 3 / 4⟩ : Parameters) := by
  rfl

lemma counterexampleLemma34Eq_def :
    counterexampleLemma34Eq = (![1, 1 / 2, 1 / 4] : Fin 3 → ℝ) := by
  rfl

private lemma counterexampleLemma34_deltas :
    let p := counterexampleLemma34Parameters; let e := counterexampleLemma34Eq
    delta1 p e = -19697 / 495616 ∧ delta2 p e = 161283 / 123904 ∧ delta3 p e = 255 / 88 ∧
      delta4 p e = -1113 / 11264 ∧ delta5 p e = -82077 / 495616 ∧ delta6 p e = 47541 / 123904 ∧
      delta7 p e = 427869 / 495616 := by
  simp only [delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def, delta7_def,
    coeffA2_def, coeffA3_def, coeffA4_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
    coeffC3_def, coeffC4_def, coeffC8_def, counterexampleLemma34Parameters_def,
    counterexampleLemma34Eq_def]
  norm_num

/-- `counterexampleLemma34Eq` is a genuine positive equilibrium satisfying `(H1)`, `(H2)`,
`0 < repairedGamma6`, `0 < paperGamma6`, and `¬ PaperCondH3`. -/
theorem counterexampleLemma34_isPositive_eq :
    let p := counterexampleLemma34Parameters; let e := counterexampleLemma34Eq
    p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ sitOdeField p e = 0 ∧ 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2 ∧
      CondH2 p e ∧ 0 < repairedGamma6 p e ∧ 0 < paperGamma6 p e ∧ ¬ PaperCondH3 p e := by
  intro p e
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := counterexampleLemma34_deltas
  have heq : sitOdeField p e = 0 := by
    ext i
    match i with
    | 0 =>
      rw [Pi.zero_apply, sitOdeField_zero]; dsimp [p, e]
      rw [counterexampleLemma34Parameters_def, counterexampleLemma34Eq_def]; norm_num
    | 1 =>
      rw [Pi.zero_apply, sitOdeField_one]; dsimp [p, e]
      rw [counterexampleLemma34Parameters_def, counterexampleLemma34Eq_def]; norm_num
    | 2 =>
      rw [Pi.zero_apply, sitOdeField_two]; dsimp [p, e]
      rw [counterexampleLemma34Parameters_def, counterexampleLemma34Eq_def]; norm_num
  refine ⟨by
      rw [Parameters.isPositive_iff]; dsimp [p]
      rw [counterexampleLemma34Parameters_def]; norm_num,
    by dsimp [p]; rw [counterexampleLemma34Parameters_def]; norm_num, heq,
    by dsimp [e]; rw [counterexampleLemma34Eq_def]; norm_num,
    by dsimp [e]; rw [counterexampleLemma34Eq_def]; norm_num,
    by dsimp [e]; rw [counterexampleLemma34Eq_def]; norm_num,
    by rw [condH2_iff]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num,
    by rw [repairedGamma6_def]; dsimp [p, e]; rw [hd1, hd5, hd7]; norm_num,
    by rw [paperGamma6_def]; dsimp [p, e]; rw [hd1, hd5, hd7]; norm_num,
    by rw [paperCondH3_iff]; dsimp [p, e]; rw [hd1, hd5, hd7]; norm_num⟩

/-- **Erratum 2 (refutation of Lemmas 3 and 4)**: at `(counterexampleLemma34Parameters,
counterexampleLemma34Eq)`, `repairedSextic (1/4) < 0 < repairedSextic (1/2)`, giving a positive
root `m ∈ (1/4, 1/2)` with `0 < imagDenom` and a purely imaginary root `i ω` at a delay `τ > 0`. -/
theorem counterexampleLemma34_refutes_lemmas34 :
    let p := counterexampleLemma34Parameters; let e := counterexampleLemma34Eq
    repairedSextic p e (1 / 4) < 0 ∧ 0 < repairedSextic p e (1 / 2) ∧
      (∃ m ∈ Ioo (1 / 4 : ℝ) (1 / 2), repairedSextic p e m = 0 ∧ 0 < imagDenom p e m) ∧
      (∃ τ > 0, ∃ ω : ℝ, 0 < ω ∧ posCharPoly p e τ (Complex.I * (ω : ℂ)) = 0) := by
  intro p e
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := counterexampleLemma34_deltas
  have hF_q : repairedSextic p e (1 / 4) < 0 := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def]
    dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  have hF_h : 0 < repairedSextic p e (1 / 2) := by
    rw [repairedSextic_def, imagDenom_def, imagCosNum_def, imagSinFactor_def]
    dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    (continuous_repairedSextic p e).continuousOn ⟨hF_q, hF_h⟩
  have hD_pos : 0 < imagDenom p e m := by
    rw [imagDenom_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd6, hd7]
    nlinarith [hm_mem.1, sq_nonneg m]
  let ω : ℝ := Real.sqrt m
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith [hm_mem.1])
  have hω_sq : ω ^ 2 = m := Real.sq_sqrt (by linarith [hm_mem.1])
  have hD_ne : imagDenom p e (ω ^ 2) ≠ 0 := by rw [hω_sq]; exact hD_pos.ne'
  have hF_ω : repairedSextic p e (ω ^ 2) = 0 := by rw [hω_sq]; exact hm_eq
  have hH2 : CondH2 p e := counterexampleLemma34_isPositive_eq.2.2.2.2.2.2.1
  exact ⟨hF_q, hF_h, ⟨m, hm_mem, hm_eq, hD_pos⟩,
    ⟨criticalDelay p e ω 0, criticalDelay_pos_of_condH2 hH2 hω_pos hD_ne hF_ω 0,
      ω, hω_pos, posCharPoly_imag_criticalDelay_eq_zero hω_pos.ne' hD_ne hF_ω 0⟩⟩

private lemma hasDerivAt_sextic_poly (g1 g2 g3 g4 g5 g6 x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 6 + g1 * t ^ 5 + g2 * t ^ 4 + g3 * t ^ 3 + g4 * t ^ 2 +
        g5 * t + g6)
      (6 * x ^ 5 + 5 * g1 * x ^ 4 + 4 * g2 * x ^ 3 + 3 * g3 * x ^ 2 + 2 * g4 * x + g5) x := by
  have h6 := hasDerivAt_pow 6 x
  have h5 := (hasDerivAt_pow 5 x).const_mul g1
  have h4 := (hasDerivAt_pow 4 x).const_mul g2
  have h3 := (hasDerivAt_pow 3 x).const_mul g3
  have h2 := (hasDerivAt_pow 2 x).const_mul g4
  have h1 := (hasDerivAt_id x).const_mul g5
  have h0 := hasDerivAt_const x g6
  have hall := (((((h6.add h5).add h4).add h3).add h2).add h1).add h0
  exact hall.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_quintic_poly (g1 g2 g3 g4 g5 x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 6 * t ^ 5 + 5 * g1 * t ^ 4 + 4 * g2 * t ^ 3 + 3 * g3 * t ^ 2 +
        2 * g4 * t + g5)
      (30 * x ^ 4 + 20 * g1 * x ^ 3 + 12 * g2 * x ^ 2 + 6 * g3 * x + 2 * g4) x := by
  have h5 := (hasDerivAt_pow 5 x).const_mul 6
  have h4 := (hasDerivAt_pow 4 x).const_mul (5 * g1)
  have h3 := (hasDerivAt_pow 3 x).const_mul (4 * g2)
  have h2 := (hasDerivAt_pow 2 x).const_mul (3 * g3)
  have h1 := (hasDerivAt_id x).const_mul (2 * g4)
  have h0 := hasDerivAt_const x g5
  have hall := ((((h5.add h4).add h3).add h2).add h1).add h0
  exact hall.congr_deriv (by norm_num; ring)

private lemma strictMonoOn_quartic_poly {g1 g2 g3 g4 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hg3 : 0 < g3) :
    StrictMonoOn (fun x : ℝ ↦ 30 * x ^ 4 + 20 * g1 * x ^ 3 + 12 * g2 * x ^ 2 +
      6 * g3 * x + 2 * g4) (Ici 0) := by
  intro x hx y _ hxy
  dsimp only
  nlinarith [pow_lt_pow_left₀ hxy hx (by norm_num : 4 ≠ 0), pow_le_pow_left₀ hx hxy.le 3,
    pow_le_pow_left₀ hx hxy.le 2]

/-- **Erratum 2 (refutation of the line 432 "more than one implies six positive roots" claim)**:
at `(counterexampleLemma34Parameters, counterexampleLemma34Eq)`, `repairedSextic` has strictly more
than one positive root, namely exactly two positive roots: `m₁ ∈ (0, 1/4)` and `m₂ ∈ (1/4, 1/2)`. -/
theorem counterexampleLemma34_exactly_two_pos_roots :
    let p := counterexampleLemma34Parameters; let e := counterexampleLemma34Eq
    ∃ m₁ ∈ Ioo (0 : ℝ) (1 / 4), ∃ m₂ ∈ Ioo (1 / 4 : ℝ) (1 / 2),
      repairedSextic p e m₁ = 0 ∧ repairedSextic p e m₂ = 0 ∧
      ∀ m > 0, repairedSextic p e m = 0 → m = m₁ ∨ m = m₂ := by
  intro p e
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := counterexampleLemma34_deltas
  have hrg : 0 < repairedGamma6 p e := counterexampleLemma34_isPositive_eq.2.2.2.2.2.2.2.1
  obtain ⟨hF_q, _, ⟨m₂, hm₂_mem, hm₂_eq, _⟩, _⟩ := counterexampleLemma34_refutes_lemmas34
  obtain ⟨m₁, hm₁_mem, hm₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (continuous_repairedSextic p e).continuousOn
    ⟨hF_q, by simpa [repairedSextic_zero] using hrg⟩
  refine ⟨m₁, hm₁_mem, m₂, hm₂_mem, hm₁_eq, hm₂_eq, fun m hm hm_eq ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1 : 0 < repairedGamma1 p e := by
    rw [repairedGamma1_def]; dsimp [p, e]; rw [hd2, hd3]; norm_num
  have h2 : 0 < repairedGamma2 p e := by
    rw [repairedGamma2_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd6]; norm_num
  have h3 : 0 < repairedGamma3 p e := by
    rw [repairedGamma3_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  have h5 : repairedGamma5 p e < 0 := by
    rw [repairedGamma5_def]; dsimp [p, e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]; norm_num
  let F := repairedSextic p e
  let F' : ℝ → ℝ := fun x ↦ 6 * x ^ 5 + 5 * repairedGamma1 p e * x ^ 4 +
    4 * repairedGamma2 p e * x ^ 3 + 3 * repairedGamma3 p e * x ^ 2 +
    2 * repairedGamma4 p e * x + repairedGamma5 p e
  let F'' : ℝ → ℝ := fun x ↦ 30 * x ^ 4 + 20 * repairedGamma1 p e * x ^ 3 +
    12 * repairedGamma2 p e * x ^ 2 + 6 * repairedGamma3 p e * x + 2 * repairedGamma4 p e
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have heq : F = fun t ↦ t ^ 6 + repairedGamma1 p e * t ^ 5 + repairedGamma2 p e * t ^ 4 +
        repairedGamma3 p e * t ^ 3 + repairedGamma4 p e * t ^ 2 +
        repairedGamma5 p e * t + repairedGamma6 p e := funext (repairedSextic_eq_poly p e)
    rw [heq]; exact hasDerivAt_sextic_poly _ _ _ _ _ _ x
  have hF'_deriv : ∀ x : ℝ, HasDerivAt F' (F'' x) x := fun x ↦
    hasDerivAt_quintic_poly _ _ _ _ _ x
  have hF''_mono : StrictMonoOn F'' (Ici 0) := strictMonoOn_quartic_poly h1 h2 h3
  have h_le2 : ∀ a b c : ℝ, 0 < a → a < b → b < c → F a = 0 → F b = 0 → F c = 0 → False := by
    intro a b c ha hab hbc hFa hFb hFc
    obtain ⟨s₁, hs₁, hFs₁⟩ := exists_hasDerivAt_eq_zero hab
      (fun x _ ↦ (hF_deriv x).continuousAt.continuousWithinAt) (hFa.trans hFb.symm)
      (fun x _ ↦ hF_deriv x)
    obtain ⟨s₂, hs₂, hFs₂⟩ := exists_hasDerivAt_eq_zero hbc
      (fun x _ ↦ (hF_deriv x).continuousAt.continuousWithinAt) (hFb.trans hFc.symm)
      (fun x _ ↦ hF_deriv x)
    have hs₁_pos : 0 < s₁ := lt_trans ha hs₁.1
    obtain ⟨u, hu, hF''u⟩ := exists_hasDerivAt_eq_zero (lt_trans hs₁.2 hs₂.1)
      (fun x _ ↦ (hF'_deriv x).continuousAt.continuousWithinAt) (hFs₁.trans hFs₂.symm)
      (fun x _ ↦ hF'_deriv x)
    obtain ⟨v, hv, hslope⟩ := exists_hasDerivAt_eq_slope F' F'' hs₁_pos
      (fun x _ ↦ (hF'_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hF'_deriv x)
    have hF'0 : F' 0 = repairedGamma5 p e := by dsimp [F']; ring
    have hF''v : 0 < F'' v := by
      rw [hslope, hFs₁, hF'0, sub_zero]; exact div_pos (by linarith) hs₁_pos
    linarith [hF''_mono hv.1.le (le_trans hs₁_pos.le hu.1.le) (lt_trans hv.2 hu.1)]
  have hm₁₂ : m₁ < m₂ := lt_trans hm₁_mem.2 hm₂_mem.1
  rcases lt_trichotomy m m₁ with hlt1 | rfl | hgt1
  · exact h_le2 m m₁ m₂ hm hlt1 hm₁₂ hm_eq hm₁_eq hm₂_eq
  · exact hne.1 rfl
  · rcases lt_trichotomy m m₂ with hlt2 | rfl | hgt2
    · exact h_le2 m₁ m m₂ hm₁_mem.1 hgt1 hlt2 hm₁_eq hm_eq hm₂_eq
    · exact hne.2 rfl
    · exact h_le2 m₁ m₂ m hm₁_mem.1 hm₁₂ hgt2 hm₁_eq hm₂_eq hm_eq

end PurelyImaginaryAndSextic

end

end Papers.arxiv_2509_17519
