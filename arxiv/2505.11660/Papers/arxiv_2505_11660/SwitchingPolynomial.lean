module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lifset and Ryan P. Russell,
   "Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing",
   arXiv:2505.11660 (v1), https://arxiv.org/abs/2505.11660, DOI:
   https://doi.org/10.2514/1.G009348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2505_11660.OptimalControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sixth-Order Switching Polynomial and Three-Thrust-Arc Revolution Bound

Formalizes the switching polynomial equivalence and root-count upper bound of Lifset and
Russell (2026), *Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
(`arXiv:2505.11660v1`):

* Half-angle tangent substitution $u = \tan(L/2)$ mapping $\cos L = \frac{1-u^2}{1+u^2}$ and
  $\sin L = \frac{2u}{1+u^2}$ (`sec:averaging_multi`, Eq. 26).
* Exact sixth-degree switching polynomial $S_p(u) = \sum_{j=1}^7 \beta_j u^{7-j}$ and its
  closed-form coefficients $\beta_1, \dots, \beta_7$ (Eq. 26 and Appendix Table 1).
* Exact algebraic identity $4w^2(1+u^2)^3 (c^2 p \|\bm{\lambda}^T \mathbf{B}\|^2 -
  \mu m^2(\lambda_m - 1)^2) = -\mu S_p(u)$ and root equivalence $S(L) = 0 \iff S_p(\tan(L/2)) = 0$
  for $L \in (-\pi, \pi)$.
* Upper bound of at most $6$ switching function roots and at most $3$ separate thrusting arcs
  per orbital revolution (`sec:averaging_multi`).
* Explicit counterexample demonstrating the sign typo in $\beta_1$ of Appendix Table 1
  (`tab:beta_coefficients`, line 760 of `main_updated.tex`).

## Main declarations

* `switchingPolyBeta1` .. `switchingPolyBeta7`: exact coefficients of the sixth-degree
  switching polynomial (Appendix Table 1, with sign repair in $\beta_1$).
* `switchingPolynomial`: sixth-degree polynomial $S_p \in \mathbb{R}[X]$ in $u = \tan(L/2)$
  (Eq. 26).
* `switchingFunction_poly_identity`: exact cleared-denominator polynomial identity relating
  $S(L)$ to $S_p(\tan(L/2))$.
* `switchingFunction_eq_zero_iff_eval_eq_zero`: equivalence of roots $S(L) = 0 \iff
  S_p(\tan(L/2)) = 0$ on $(-\pi, \pi)$.
* `switchingFunction_roots_card_le_six`: at most $6$ switching function roots in $(-\pi, \pi)$
  whenever $S_p \neq 0$.
* `table1_beta1_counterexample`: concrete parameter point refuting Table 1's verbatim $\beta_1$.

## Source correspondence

* `sec:averaging_multi`, Eq. (26), `fig:switch_poly`, and Appendix Table 1
  (`tab:beta_coefficients`) in `main_updated.tex`.
-/

namespace Papers.arxiv_2505_11660

noncomputable section

public section

/-! ### 1. Half-Angle Tangent Parameterization `u = tan(L / 2)` -/

/-- Rational cosine in terms of `u = tan(L / 2)`: `(1 - u²) / (1 + u²)`. -/
def halfAngleCos (u : ℝ) : ℝ :=
  (1 - u ^ 2) / (1 + u ^ 2)

/-- Rational sine in terms of `u = tan(L / 2)`: `2u / (1 + u²)`. -/
def halfAngleSin (u : ℝ) : ℝ :=
  2 * u / (1 + u ^ 2)

theorem halfAngleCos_eq_cos {L : ℝ} (hL : L ∈ Set.Ioo (-Real.pi) Real.pi) :
    halfAngleCos (Real.tan (L / 2)) = Real.cos L := by
  have hL2 : L / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hL.1, hL.2]
  have hcos : Real.cos (L / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hL2).ne'
  unfold halfAngleCos
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.cos (L / 2) ^ 2 + Real.sin (L / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (L / 2)
  have hdouble : Real.cos L = Real.cos (L / 2) ^ 2 - Real.sin (L / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (L / 2)
  rw [hdouble]
  field_simp [hcos]
  rw [hsc]
  ring

theorem halfAngleSin_eq_sin {L : ℝ} (hL : L ∈ Set.Ioo (-Real.pi) Real.pi) :
    halfAngleSin (Real.tan (L / 2)) = Real.sin L := by
  have hL2 : L / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hL.1, hL.2]
  have hcos : Real.cos (L / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hL2).ne'
  unfold halfAngleSin
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.cos (L / 2) ^ 2 + Real.sin (L / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (L / 2)
  have hdouble : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
    simpa [two_mul] using Real.sin_two_mul (L / 2)
  rw [hdouble]
  field_simp [hcos]
  rw [hsc]
  ring

/-! ### 2. Switching Polynomial Coefficients `β₁ .. β₇` (Eq. 26 and Appendix Table 1) -/

/-- Exact coefficient `\beta_1` of `u^6` in the switching polynomial `S_p(u)` (repaired from
Appendix Table 1). -/
def switchingPolyBeta1 (μ c p f g h k m lp lf lg lh lL lm : ℝ) : ℝ :=
  -16 * c ^ 2 * p ^ 3 * lp ^ 2 -
    32 * lp * (lf * f + (1 / 2) * lg * g - lf) * c ^ 2 * p ^ 2 -
    16 * (((1 / 4) * lg ^ 2 + lf ^ 2 + (1 / 4) * lg ^ 2 * k ^ 2) * f ^ 2 +
      (-lg * lh * k ^ 3 / 4 - lg * (lf * g - lL) * k ^ 2 / 2 -
        lg * lh * (h ^ 2 + 1) * k / 4 - lg ^ 2 / 2 - 2 * lf ^ 2 + lf * lg * g) * f +
      lh ^ 2 * k ^ 4 / 16 + lh * (lf * g - lL) * k ^ 3 / 4 +
      (((1 / 8) + h ^ 2 / 8) * lh ^ 2 + (lf * g - lL) ^ 2 / 4) * k ^ 2 +
      lh * (h ^ 2 + 1) * (lf * g - lL) * k / 4 + (h ^ 2 + 1) ^ 2 * lh ^ 2 / 16 +
      lf ^ 2 - lf * lg * g + lg ^ 2 * (g ^ 2 + 1) / 4) * c ^ 2 * p +
    4 * μ * m ^ 2 * (f - 1) ^ 2 * (lm - 1) ^ 2

/-- Verbatim `\beta_1` as printed in Appendix Table 1 (`tab:beta_coefficients`, line 760 of
`main_updated.tex`). -/
def switchingPolyBeta1Paper (μ c p f g h k m lp lf lg lh lL lm : ℝ) : ℝ :=
  -16 * c ^ 2 * p ^ 3 * lp ^ 2 -
    32 * lp * (lf * f + (1 / 2) * lg * g + lf) * c ^ 2 * p ^ 2 -
    16 * (((1 / 4) * lg ^ 2 + lf ^ 2 + (1 / 4) * lg ^ 2 * k ^ 2) * f ^ 2 +
      (-lg * lh * k ^ 3 / 4 - lg * (lf * g - lL) * k ^ 2 / 2 -
        lg * lh * (h ^ 2 + 1) * k / 4 + lg ^ 2 / 2 + 2 * lf ^ 2 + lf * lg * g) * f +
      lh ^ 2 * k ^ 4 / 16 + lh * (lf * g - lL) * k ^ 3 / 4 +
      (((1 / 8) + h ^ 2 / 8) * lh ^ 2 + (lf * g - lL) ^ 2 / 4) * k ^ 2 +
      lh * (h ^ 2 + 1) * (lf * g - lL) * k / 4 + (h ^ 2 + 1) ^ 2 * lh ^ 2 / 16 +
      lf ^ 2 + lf * lg * g + lg ^ 2 * (g ^ 2 + 1) / 4) * c ^ 2 * p +
    4 * μ * m ^ 2 * (f + 1) ^ 2 * (lm - 1) ^ 2

/-- Coefficient `\beta_2` of `u^5` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta2 (μ c p f g h k m lp lf lg lh lk lL lm : ℝ) : ℝ :=
  32 * lp * (g * lf + lg * (f - 2)) * c ^ 2 * p ^ 2 +
    32 * c ^ 2 * (-lf * (h * k * lf - lg) * g ^ 2 / 2 +
      (-lf * lh * h ^ 3 / 4 + lf * lk * h ^ 2 * k / 4 +
        (-lh * k ^ 2 / 4 + (f * lg + lL) * k - lh / 4) * lf * h +
        lf * lk * k ^ 3 / 4 + lf * lk * k / 4 + (f - 3 / 2) * lg ^ 2 +
        lf ^ 2 * (f - 1)) * g +
      lh * lk * h ^ 4 / 8 + lh * (f * lg + lL) * h ^ 3 / 4 -
      lk * (-lh * k ^ 2 + (f * lg + lL) * k - lh) * h ^ 2 / 4 -
      (f * lg + lL) * (-lh * k ^ 2 / 2 + (f * lg + lL) * k - lh / 2) * h / 2 +
      lh * lk * k ^ 4 / 8 - lk * (f * lg + lL) * k ^ 3 / 4 +
      lh * lk * k ^ 2 / 4 - lk * (f * lg + lL) * k / 4 +
      lf * (f - 1) * (f - 3) * lg / 2 + lh * lk / 8) * p -
    16 * μ * g * m ^ 2 * (lm - 1) ^ 2 * (f - 1)

/-- Coefficient `\beta_3` of `u^4` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta3 (μ c p f g h k m lp lf lg lh lk lL lm : ℝ) : ℝ :=
  -48 * c ^ 2 * p ^ 3 * lp ^ 2 -
    32 * (lf * f + (7 / 2) * lg * g - lf) * lp * c ^ 2 * p ^ 2 -
    16 * ((-lh ^ 2 / 16 + lk ^ 2 / 4) * h ^ 4 - lk * (-f * lg + g * lf - lL) * h ^ 3 +
      ((lk ^ 2 / 2 - lh ^ 2 / 8) * k ^ 2 - lh * (-f * lg + g * lf - lL) * k / 4 +
        lg ^ 2 * f ^ 2 - 2 * lg * (g * lf - lL) * f + lf ^ 2 * g ^ 2 -
        2 * lf * lL * g - lh ^ 2 / 8 + lk ^ 2 / 2 + lL ^ 2) * h ^ 2 -
      lk * (k ^ 2 + 1) * (-f * lg + g * lf - lL) * h +
      (-lh ^ 2 / 16 + lk ^ 2 / 4) * k ^ 4 - lh * (-f * lg + g * lf - lL) * k ^ 3 / 4 +
      (-lg ^ 2 * f ^ 2 / 4 + lg * (g * lf - lL) * f / 2 + lf * lL * g / 2 -
        lh ^ 2 / 8 + lk ^ 2 / 2 - lL ^ 2 / 4 - lf ^ 2 * g ^ 2 / 4) * k ^ 2 -
      lh * (-f * lg + g * lf - lL) * k / 4 - lg ^ 2 * f ^ 2 / 4 +
      (-(5 / 2) * lg ^ 2 + 3 * lf * lg * g) * f +
      (lf ^ 2 + 15 * lg ^ 2 / 4) * g ^ 2 - 5 * lf * lg * g +
      lk ^ 2 / 4 + 15 * lg ^ 2 / 4 - lh ^ 2 / 16) * c ^ 2 * p -
    4 * μ * m ^ 2 * (f ^ 2 - 4 * g ^ 2 + 2 * f - 3) * (lm - 1) ^ 2

/-- Coefficient `\beta_4` of `u^3` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta4 (μ c p g m lp lg lm : ℝ) : ℝ :=
  (32 * μ * (lm - 1) ^ 2 * m ^ 2 - 160 * c ^ 2 * p * lg ^ 2) * g -
    128 * c ^ 2 * p ^ 2 * lp * lg

/-- Coefficient `\beta_5` of `u^2` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta5 (μ c p f g h k m lp lf lg lh lk lL lm : ℝ) : ℝ :=
  -48 * c ^ 2 * p ^ 3 * lp ^ 2 -
    32 * (lf * f + (7 / 2) * lg * g + lf) * lp * c ^ 2 * p ^ 2 -
    16 * ((-lh ^ 2 / 16 + lk ^ 2 / 4) * h ^ 4 - lk * (-f * lg + g * lf - lL) * h ^ 3 +
      ((lk ^ 2 / 2 - lh ^ 2 / 8) * k ^ 2 - lh * (-f * lg + g * lf - lL) * k / 4 +
        lg ^ 2 * f ^ 2 - 2 * lg * (g * lf - lL) * f + lf ^ 2 * g ^ 2 -
        2 * lf * lL * g - lh ^ 2 / 8 + lk ^ 2 / 2 + lL ^ 2) * h ^ 2 -
      lk * (k ^ 2 + 1) * (-f * lg + g * lf - lL) * h +
      (-lh ^ 2 / 16 + lk ^ 2 / 4) * k ^ 4 - lh * (-f * lg + g * lf - lL) * k ^ 3 / 4 +
      (-lg ^ 2 * f ^ 2 / 4 + lg * (g * lf - lL) * f / 2 + lf * lL * g / 2 -
        lh ^ 2 / 8 + lk ^ 2 / 2 - lL ^ 2 / 4 - lf ^ 2 * g ^ 2 / 4) * k ^ 2 -
      lh * (-f * lg + g * lf - lL) * k / 4 - lg ^ 2 * f ^ 2 / 4 +
      ((5 / 2) * lg ^ 2 + 3 * lf * lg * g) * f +
      (lf ^ 2 + 15 * lg ^ 2 / 4) * g ^ 2 + 5 * lf * lg * g +
      lk ^ 2 / 4 + 15 * lg ^ 2 / 4 - lh ^ 2 / 16) * c ^ 2 * p -
    4 * μ * m ^ 2 * (f ^ 2 - 4 * g ^ 2 - 2 * f - 3) * (lm - 1) ^ 2

/-- Coefficient `\beta_6` of `u^1` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta6 (μ c p f g h k m lp lf lg lh lk lL lm : ℝ) : ℝ :=
  -32 * lp * (g * lf + lg * (f + 2)) * c ^ 2 * p ^ 2 -
    32 * (-lf * (h * k * lf - lg) * g ^ 2 / 2 +
      (-lf * lh * h ^ 3 / 4 + lf * lk * h ^ 2 * k / 4 +
        (-lh * k ^ 2 / 4 + (f * lg + lL) * k - lh / 4) * lf * h +
        lf * lk * k ^ 3 / 4 + lf * lk * k / 4 + (f + 3 / 2) * lg ^ 2 +
        lf ^ 2 * (f + 1)) * g +
      lh * lk * h ^ 4 / 8 + lh * (f * lg + lL) * h ^ 3 / 4 -
      lk * (-lh * k ^ 2 + (f * lg + lL) * k - lh) * h ^ 2 / 4 -
      (f * lg + lL) * (-lh * k ^ 2 / 2 + (f * lg + lL) * k - lh / 2) * h / 2 +
      lh * lk * k ^ 4 / 8 - lk * (f * lg + lL) * k ^ 3 / 4 +
      lh * lk * k ^ 2 / 4 - lk * (f * lg + lL) * k / 4 +
      lf * (f + 3) * (f + 1) * lg / 2 + lh * lk / 8) * c ^ 2 * p +
    16 * μ * g * m ^ 2 * (lm - 1) ^ 2 * (f + 1)

/-- Coefficient `\beta_7` of `u^0` in the switching polynomial `S_p(u)` (Appendix Table 1). -/
def switchingPolyBeta7 (μ c p f g h k m lp lf lg lh lL lm : ℝ) : ℝ :=
  -16 * c ^ 2 * p ^ 3 * lp ^ 2 -
    32 * lp * (lf * f + (1 / 2) * lg * g + lf) * c ^ 2 * p ^ 2 -
    16 * (((1 / 4) * lg ^ 2 + lf ^ 2 + (1 / 4) * lg ^ 2 * k ^ 2) * f ^ 2 +
      (-lg * lh * k ^ 3 / 4 - lg * (g * lf - lL) * k ^ 2 / 2 -
        lg * lh * (h ^ 2 + 1) * k / 4 + lg ^ 2 / 2 + 2 * lf ^ 2 + lf * lg * g) * f +
      lh ^ 2 * k ^ 4 / 16 + lh * (g * lf - lL) * k ^ 3 / 4 +
      (((1 / 8) + h ^ 2 / 8) * lh ^ 2 + (g * lf - lL) ^ 2 / 4) * k ^ 2 +
      lh * (h ^ 2 + 1) * (g * lf - lL) * k / 4 + (h ^ 2 + 1) ^ 2 * lh ^ 2 / 16 +
      lf ^ 2 + lf * lg * g + lg ^ 2 * (g ^ 2 + 1) / 4) * c ^ 2 * p +
    4 * μ * m ^ 2 * (f + 1) ^ 2 * (lm - 1) ^ 2

/-- Sixth-degree switching polynomial `S_p(u) = \sum_{j=1}^7 \beta_j u^{7-j}` in `u = \tan(L/2)`
(Eq. 26). -/
def switchingPolynomial (μ c p f g h k m : ℝ) (lam : Fin 8 → ℝ) (lamM : ℝ) : Polynomial ℝ :=
  let lp := lam 0
  let lf := lam 1
  let lg := lam 2
  let lh := lam 3
  let lk := lam 4
  let lL := lam 5
  Polynomial.C (switchingPolyBeta1 μ c p f g h k m lp lf lg lh lL lamM) * Polynomial.X ^ 6 +
    Polynomial.C (switchingPolyBeta2 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 5 +
    Polynomial.C (switchingPolyBeta3 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 4 +
    Polynomial.C (switchingPolyBeta4 μ c p g m lp lg lamM) * Polynomial.X ^ 3 +
    Polynomial.C (switchingPolyBeta5 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 2 +
    Polynomial.C (switchingPolyBeta6 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X +
    Polynomial.C (switchingPolyBeta7 μ c p f g h k m lp lf lg lh lL lamM)

/-- Switching polynomial using verbatim Table 1 `\beta_1` (for errata verification). -/
def switchingPolynomialPaper (μ c p f g h k m : ℝ) (lam : Fin 8 → ℝ) (lamM : ℝ) : Polynomial ℝ :=
  let lp := lam 0
  let lf := lam 1
  let lg := lam 2
  let lh := lam 3
  let lk := lam 4
  let lL := lam 5
  Polynomial.C (switchingPolyBeta1Paper μ c p f g h k m lp lf lg lh lL lamM) * Polynomial.X ^ 6 +
    Polynomial.C (switchingPolyBeta2 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 5 +
    Polynomial.C (switchingPolyBeta3 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 4 +
    Polynomial.C (switchingPolyBeta4 μ c p g m lp lg lamM) * Polynomial.X ^ 3 +
    Polynomial.C (switchingPolyBeta5 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X ^ 2 +
    Polynomial.C (switchingPolyBeta6 μ c p f g h k m lp lf lg lh lk lL lamM) * Polynomial.X +
    Polynomial.C (switchingPolyBeta7 μ c p f g h k m lp lf lg lh lL lamM)

/-! ### 3. Exact Polynomial Identity and Root Equivalence (Eq. 26) -/

private def clearedPrimerR (f g lf lg u : ℝ) : ℝ :=
  ((1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)) * (lf * (2 * u) - lg * (1 - u ^ 2))

private def clearedPrimerT (p f g lp lf lg u : ℝ) : ℝ :=
  let wN := (1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)
  lp * 2 * p * (1 + u ^ 2) ^ 2 +
    lf * ((wN + (1 + u ^ 2)) * (1 - u ^ 2) + f * (1 + u ^ 2) ^ 2) +
    lg * ((wN + (1 + u ^ 2)) * (2 * u) + g * (1 + u ^ 2) ^ 2)

private def clearedPrimerN (f g h k lf lg lh lk lL u : ℝ) : ℝ :=
  let s2 := 1 + h ^ 2 + k ^ 2
  let hkN := h * (2 * u) - k * (1 - u ^ 2)
  (1 + u ^ 2) * ((-lf * g + lg * f + lL) * hkN +
    lh * s2 * (1 - u ^ 2) / 2 + lk * s2 * (2 * u) / 2)

private theorem cleared_poly_pieceA (p f g lp lf lg u : ℝ) :
    let wN := (1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)
    let T0 := lp * 2 * p * (1 + u ^ 2) ^ 2
    let T1 := lf * ((wN + (1 + u ^ 2)) * (1 - u ^ 2) + f * (1 + u ^ 2) ^ 2) +
      lg * ((wN + (1 + u ^ 2)) * (2 * u) + g * (1 + u ^ 2) ^ 2)
    4 * p * (T0 ^ 2 + 2 * T0 * T1) =
      -(1 + u ^ 2) *
        ((-16 * p ^ 3 * lp ^ 2 - 32 * lp * (lf * f + (1 / 2) * lg * g - lf) * p ^ 2) * u ^ 6 +
          (32 * lp * (g * lf + lg * (f - 2)) * p ^ 2) * u ^ 5 +
          (-48 * p ^ 3 * lp ^ 2 - 32 * (lf * f + (7 / 2) * lg * g - lf) * lp * p ^ 2) * u ^ 4 +
          (-128 * p ^ 2 * lp * lg) * u ^ 3 +
          (-48 * p ^ 3 * lp ^ 2 - 32 * (lf * f + (7 / 2) * lg * g + lf) * lp * p ^ 2) * u ^ 2 +
          (-32 * lp * (g * lf + lg * (f + 2)) * p ^ 2) * u +
          (-16 * p ^ 3 * lp ^ 2 - 32 * lp * (lf * f + (1 / 2) * lg * g + lf) * p ^ 2)) := by
  dsimp only
  ring

private theorem cleared_poly_pieceRT (f g lf lg u : ℝ) :
    let wN := (1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)
    let T1 := lf * ((wN + (1 + u ^ 2)) * (1 - u ^ 2) + f * (1 + u ^ 2) ^ 2) +
      lg * ((wN + (1 + u ^ 2)) * (2 * u) + g * (1 + u ^ 2) ^ 2)
    4 * (clearedPrimerR f g lf lg u ^ 2 + T1 ^ 2) =
      -(1 + u ^ 2) *
        ((-16 * f * g * lf * lg + 32 * f * lf ^ 2 + 8 * f * lg ^ 2 - 16 * f ^ 2 * lf ^ 2 -
            4 * f ^ 2 * lg ^ 2 + 16 * g * lf * lg - 4 * g ^ 2 * lg ^ 2 - 16 * lf ^ 2 -
            4 * lg ^ 2) * u ^ 6 +
          (32 * f * g * lf ^ 2 + 32 * f * g * lg ^ 2 - 64 * f * lf * lg + 16 * f ^ 2 * lf * lg -
            32 * g * lf ^ 2 - 48 * g * lg ^ 2 + 16 * g ^ 2 * lf * lg + 48 * lf * lg) * u ^ 5 +
          (-48 * f * g * lf * lg + 40 * f * lg ^ 2 + 4 * f ^ 2 * lg ^ 2 + 80 * g * lf * lg -
            16 * g ^ 2 * lf ^ 2 - 60 * g ^ 2 * lg ^ 2 - 60 * lg ^ 2) * u ^ 4 +
          (-160 * g * lg ^ 2) * u ^ 3 +
          (-48 * f * g * lf * lg - 40 * f * lg ^ 2 + 4 * f ^ 2 * lg ^ 2 - 80 * g * lf * lg -
            16 * g ^ 2 * lf ^ 2 - 60 * g ^ 2 * lg ^ 2 - 60 * lg ^ 2) * u ^ 2 +
          (-32 * f * g * lf ^ 2 - 32 * f * g * lg ^ 2 - 64 * f * lf * lg - 16 * f ^ 2 * lf * lg -
            32 * g * lf ^ 2 - 48 * g * lg ^ 2 - 16 * g ^ 2 * lf * lg - 48 * lf * lg) * u +
          (-16 * f * g * lf * lg - 32 * f * lf ^ 2 - 8 * f * lg ^ 2 - 16 * f ^ 2 * lf ^ 2 -
            4 * f ^ 2 * lg ^ 2 - 16 * g * lf * lg - 4 * g ^ 2 * lg ^ 2 - 16 * lf ^ 2 -
            4 * lg ^ 2)) := by
  unfold clearedPrimerR
  dsimp only
  ring

private def pieceNCoeff6 (f g h k lf lg lh lL : ℝ) : ℝ :=
  8 * f * g * k ^ 2 * lf * lg + 4 * f * h ^ 2 * k * lg * lh + 4 * f * k * lg * lh -
    8 * f * k ^ 2 * lL * lg + 4 * f * k ^ 3 * lg * lh - 4 * f ^ 2 * k ^ 2 * lg ^ 2 -
    4 * g * h ^ 2 * k * lf * lh - 4 * g * k * lf * lh + 8 * g * k ^ 2 * lL * lf -
    4 * g * k ^ 3 * lf * lh - 4 * g ^ 2 * k ^ 2 * lf ^ 2 + 4 * h ^ 2 * k * lL * lh -
    2 * h ^ 2 * k ^ 2 * lh ^ 2 - 2 * h ^ 2 * lh ^ 2 - h ^ 4 * lh ^ 2 + 4 * k * lL * lh -
    4 * k ^ 2 * lL ^ 2 - 2 * k ^ 2 * lh ^ 2 + 4 * k ^ 3 * lL * lh - k ^ 4 * lh ^ 2 - lh ^ 2

private def pieceNCoeff5 (f g h k lf lg lh lk lL : ℝ) : ℝ :=
  32 * f * g * h * k * lf * lg - 32 * f * h * k * lL * lg + 8 * f * h * k ^ 2 * lg * lh +
    8 * f * h * lg * lh - 8 * f * h ^ 2 * k * lg * lk + 8 * f * h ^ 3 * lg * lh -
    8 * f * k * lg * lk - 8 * f * k ^ 3 * lg * lk - 16 * f ^ 2 * h * k * lg ^ 2 +
    32 * g * h * k * lL * lf - 8 * g * h * k ^ 2 * lf * lh - 8 * g * h * lf * lh +
    8 * g * h ^ 2 * k * lf * lk - 8 * g * h ^ 3 * lf * lh + 8 * g * k * lf * lk +
    8 * g * k ^ 3 * lf * lk - 16 * g ^ 2 * h * k * lf ^ 2 - 16 * h * k * lL ^ 2 +
    8 * h * k ^ 2 * lL * lh + 8 * h * lL * lh - 8 * h ^ 2 * k * lL * lk +
    8 * h ^ 2 * k ^ 2 * lh * lk + 8 * h ^ 2 * lh * lk + 8 * h ^ 3 * lL * lh +
    4 * h ^ 4 * lh * lk - 8 * k * lL * lk + 8 * k ^ 2 * lh * lk - 8 * k ^ 3 * lL * lk +
    4 * k ^ 4 * lh * lk + 4 * lh * lk

private def pieceNCoeff4 (f g h k lf lg lh lk lL : ℝ) : ℝ :=
  32 * f * g * h ^ 2 * lf * lg - 8 * f * g * k ^ 2 * lf * lg -
    16 * f * h * k ^ 2 * lg * lk - 16 * f * h * lg * lk - 4 * f * h ^ 2 * k * lg * lh -
    32 * f * h ^ 2 * lL * lg - 16 * f * h ^ 3 * lg * lk - 4 * f * k * lg * lh +
    8 * f * k ^ 2 * lL * lg - 4 * f * k ^ 3 * lg * lh - 16 * f ^ 2 * h ^ 2 * lg ^ 2 +
    4 * f ^ 2 * k ^ 2 * lg ^ 2 + 16 * g * h * k ^ 2 * lf * lk + 16 * g * h * lf * lk +
    4 * g * h ^ 2 * k * lf * lh + 32 * g * h ^ 2 * lL * lf + 16 * g * h ^ 3 * lf * lk +
    4 * g * k * lf * lh - 8 * g * k ^ 2 * lL * lf + 4 * g * k ^ 3 * lf * lh -
    16 * g ^ 2 * h ^ 2 * lf ^ 2 + 4 * g ^ 2 * k ^ 2 * lf ^ 2 - 16 * h * k ^ 2 * lL * lk -
    16 * h * lL * lk - 4 * h ^ 2 * k * lL * lh + 2 * h ^ 2 * k ^ 2 * lh ^ 2 -
    8 * h ^ 2 * k ^ 2 * lk ^ 2 - 16 * h ^ 2 * lL ^ 2 + 2 * h ^ 2 * lh ^ 2 -
    8 * h ^ 2 * lk ^ 2 - 16 * h ^ 3 * lL * lk + h ^ 4 * lh ^ 2 - 4 * h ^ 4 * lk ^ 2 -
    4 * k * lL * lh + 4 * k ^ 2 * lL ^ 2 + 2 * k ^ 2 * lh ^ 2 - 8 * k ^ 2 * lk ^ 2 -
    4 * k ^ 3 * lL * lh + k ^ 4 * lh ^ 2 - 4 * k ^ 4 * lk ^ 2 + lh ^ 2 - 4 * lk ^ 2

private theorem cleared_poly_pieceN (f g h k lf lg lh lk lL u : ℝ) :
    4 * clearedPrimerN f g h k lf lg lh lk lL u ^ 2 =
      -(1 + u ^ 2) *
        (pieceNCoeff6 f g h k lf lg lh lL * u ^ 6 +
          pieceNCoeff5 f g h k lf lg lh lk lL * u ^ 5 +
          pieceNCoeff4 f g h k lf lg lh lk lL * u ^ 4 +
          pieceNCoeff4 f g h k lf lg lh lk lL * u ^ 2 -
          pieceNCoeff5 f g h k lf lg lh lk lL * u +
          pieceNCoeff6 f g h k lf lg lh lL) := by
  let s2 := 1 + h ^ 2 + k ^ 2
  let M := -lf * g + lg * f + lL
  let A : ℝ := M * k - lh * s2 / 2
  let B : ℝ := 2 * M * h + lk * s2
  have hN_quad :
      clearedPrimerN f g h k lf lg lh lk lL u = (1 + u ^ 2) * (A * u ^ 2 + B * u - A) := by
    unfold clearedPrimerN
    dsimp only [s2, M, A, B]
    ring
  have hsq :
      4 * ((1 + u ^ 2) * (A * u ^ 2 + B * u - A)) ^ 2 =
        -(1 + u ^ 2) *
          ((-4 * A ^ 2) * u ^ 6 + (-8 * A * B) * u ^ 5 +
            (-4 * (B ^ 2 - A ^ 2)) * u ^ 4 +
            (-4 * (B ^ 2 - A ^ 2)) * u ^ 2 + (8 * A * B) * u + (-4 * A ^ 2)) := by
    clear_value A B
    ring
  have hc6 : -4 * A ^ 2 = pieceNCoeff6 f g h k lf lg lh lL := by
    dsimp only [A, s2, M]
    unfold pieceNCoeff6
    ring
  have hc5 : -8 * A * B = pieceNCoeff5 f g h k lf lg lh lk lL := by
    dsimp only [A, B, s2, M]
    unfold pieceNCoeff5
    ring
  have hc4 : -4 * (B ^ 2 - A ^ 2) = pieceNCoeff4 f g h k lf lg lh lk lL := by
    dsimp only [A, B, s2, M]
    unfold pieceNCoeff4
    ring
  have hc5' : 8 * A * B = -pieceNCoeff5 f g h k lf lg lh lk lL := by
    rw [← hc5]; ring
  rw [hN_quad, hsq, hc6, hc5, hc4, hc5']
  ring

private theorem cleared_poly_pieceC (f g u : ℝ) :
    -4 * ((1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)) ^ 2 * (1 + u ^ 2) ^ 2 =
      -(1 + u ^ 2) * ((4 * (f - 1) ^ 2) * u ^ 6 + (-16 * g * (f - 1)) * u ^ 5 +
        (-4 * (f ^ 2 - 4 * g ^ 2 + 2 * f - 3)) * u ^ 4 + (32 * g) * u ^ 3 +
        (-4 * (f ^ 2 - 4 * g ^ 2 - 2 * f - 3)) * u ^ 2 + (16 * g * (f + 1)) * u +
        (4 * (f + 1) ^ 2)) := by
  ring

private theorem beta1_match (μ c p f g h k m lp lf lg lh lL lamM : ℝ) :
    ((-16 * p ^ 3 * lp ^ 2 - 32 * lp * (lf * f + (1 / 2) * lg * g - lf) * p ^ 2) +
        (-16 * f * g * lf * lg + 32 * f * lf ^ 2 + 8 * f * lg ^ 2 - 16 * f ^ 2 * lf ^ 2 -
          4 * f ^ 2 * lg ^ 2 + 16 * g * lf * lg - 4 * g ^ 2 * lg ^ 2 - 16 * lf ^ 2 -
          4 * lg ^ 2) * p +
        pieceNCoeff6 f g h k lf lg lh lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (4 * (f - 1) ^ 2) =
    switchingPolyBeta1 μ c p f g h k m lp lf lg lh lL lamM := by
  unfold pieceNCoeff6 switchingPolyBeta1
  ring

private theorem beta2_match (μ c p f g h k m lp lf lg lh lk lL lamM : ℝ) :
    ((32 * lp * (g * lf + lg * (f - 2)) * p ^ 2) +
        (32 * f * g * lf ^ 2 + 32 * f * g * lg ^ 2 - 64 * f * lf * lg + 16 * f ^ 2 * lf * lg -
          32 * g * lf ^ 2 - 48 * g * lg ^ 2 + 16 * g ^ 2 * lf * lg + 48 * lf * lg) * p +
        pieceNCoeff5 f g h k lf lg lh lk lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (-16 * g * (f - 1)) =
    switchingPolyBeta2 μ c p f g h k m lp lf lg lh lk lL lamM := by
  unfold pieceNCoeff5 switchingPolyBeta2
  ring

private theorem beta3_match (μ c p f g h k m lp lf lg lh lk lL lamM : ℝ) :
    ((-48 * p ^ 3 * lp ^ 2 - 32 * (lf * f + (7 / 2) * lg * g - lf) * lp * p ^ 2) +
        (-48 * f * g * lf * lg + 40 * f * lg ^ 2 + 4 * f ^ 2 * lg ^ 2 + 80 * g * lf * lg -
          16 * g ^ 2 * lf ^ 2 - 60 * g ^ 2 * lg ^ 2 - 60 * lg ^ 2) * p +
        pieceNCoeff4 f g h k lf lg lh lk lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (-4 * (f ^ 2 - 4 * g ^ 2 + 2 * f - 3)) =
    switchingPolyBeta3 μ c p f g h k m lp lf lg lh lk lL lamM := by
  unfold pieceNCoeff4 switchingPolyBeta3
  ring

private theorem beta4_match (μ c p g m lp lg lamM : ℝ) :
    ((-128 * p ^ 2 * lp * lg) + (-160 * g * lg ^ 2) * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (32 * g) =
    switchingPolyBeta4 μ c p g m lp lg lamM := by
  unfold switchingPolyBeta4
  ring

private theorem beta5_match (μ c p f g h k m lp lf lg lh lk lL lamM : ℝ) :
    ((-48 * p ^ 3 * lp ^ 2 - 32 * (lf * f + (7 / 2) * lg * g + lf) * lp * p ^ 2) +
        (-48 * f * g * lf * lg - 40 * f * lg ^ 2 + 4 * f ^ 2 * lg ^ 2 - 80 * g * lf * lg -
          16 * g ^ 2 * lf ^ 2 - 60 * g ^ 2 * lg ^ 2 - 60 * lg ^ 2) * p +
        pieceNCoeff4 f g h k lf lg lh lk lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (-4 * (f ^ 2 - 4 * g ^ 2 - 2 * f - 3)) =
    switchingPolyBeta5 μ c p f g h k m lp lf lg lh lk lL lamM := by
  unfold pieceNCoeff4 switchingPolyBeta5
  ring

private theorem beta6_match (μ c p f g h k m lp lf lg lh lk lL lamM : ℝ) :
    ((-32 * lp * (g * lf + lg * (f + 2)) * p ^ 2) +
        (-32 * f * g * lf ^ 2 - 32 * f * g * lg ^ 2 - 64 * f * lf * lg - 16 * f ^ 2 * lf * lg -
          32 * g * lf ^ 2 - 48 * g * lg ^ 2 - 16 * g ^ 2 * lf * lg - 48 * lf * lg) * p -
        pieceNCoeff5 f g h k lf lg lh lk lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (16 * g * (f + 1)) =
    switchingPolyBeta6 μ c p f g h k m lp lf lg lh lk lL lamM := by
  unfold pieceNCoeff5 switchingPolyBeta6
  ring

private theorem beta7_match (μ c p f g h k m lp lf lg lh lL lamM : ℝ) :
    ((-16 * p ^ 3 * lp ^ 2 - 32 * lp * (lf * f + (1 / 2) * lg * g + lf) * p ^ 2) +
        (-16 * f * g * lf * lg - 32 * f * lf ^ 2 - 8 * f * lg ^ 2 - 16 * f ^ 2 * lf ^ 2 -
          4 * f ^ 2 * lg ^ 2 - 16 * g * lf * lg - 4 * g ^ 2 * lg ^ 2 - 16 * lf ^ 2 -
          4 * lg ^ 2) * p +
        pieceNCoeff6 f g h k lf lg lh lL * p) * c ^ 2 +
      μ * m ^ 2 * (lamM - 1) ^ 2 * (4 * (f + 1) ^ 2) =
    switchingPolyBeta7 μ c p f g h k m lp lf lg lh lL lamM := by
  unfold pieceNCoeff6 switchingPolyBeta7
  ring

private theorem cleared_switching_poly_identity (μ c p f g h k m : ℝ)
    (lam : Fin 8 → ℝ) (lamM u : ℝ) :
    4 * (c ^ 2 * p *
          (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
            clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
            clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2) -
        μ * m ^ 2 * (lamM - 1) ^ 2 *
          ((1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u)) ^ 2 * (1 + u ^ 2) ^ 2) =
      -(1 + u ^ 2) * (switchingPolynomial μ c p f g h k m lam lamM).eval u := by
  have hA := cleared_poly_pieceA p f g (lam 0) (lam 1) (lam 2) u
  have hRT := cleared_poly_pieceRT f g (lam 1) (lam 2) u
  have hN := cleared_poly_pieceN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u
  have hC := cleared_poly_pieceC f g u
  have hb1 := beta1_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 5) lamM
  have hb2 := beta2_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) lamM
  have hb3 := beta3_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) lamM
  have hb4 := beta4_match μ c p g m (lam 0) (lam 2) lamM
  have hb5 := beta5_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) lamM
  have hb6 := beta6_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) lamM
  have hb7 := beta7_match μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3) (lam 5) lamM
  dsimp only at hA hRT
  unfold clearedPrimerT switchingPolynomial
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← hb1, ← hb2, ← hb3, ← hb4, ← hb5, ← hb6, ← hb7]
  linear_combination c ^ 2 * hA + c ^ 2 * p * hRT + c ^ 2 * p * hN +
    μ * m ^ 2 * (lamM - 1) ^ 2 * hC

/-- Exact algebraic identity connecting the switching function `S(L)` to the sixth-degree
switching polynomial `S_p(tan(L / 2))` for `L ∈ (-π, π)` (Eq. 26):
`4 μ w² (1 + u²)³ (c² ‖λᵀ B‖² - m² (λ_m - 1)²) = -S_p(u)`. -/
theorem switchingFunction_poly_identity {μ c p f g h k t α m L : ℝ}
    (hp : 0 ≤ p) (hμ : 0 < μ) (hw : equinoctialW f g L ≠ 0)
    (hL : L ∈ Set.Ioo (-Real.pi) Real.pi)
    (lam : Fin 8 → ℝ) (lamM : ℝ) :
    let u := Real.tan (L / 2)
    let x := expandedState p f g h k L t α
    let w := equinoctialW f g L
    4 * μ * w ^ 2 * (1 + u ^ 2) ^ 3 *
        (c ^ 2 * vecNormSq3 (primerRow μ x lam) - m ^ 2 * (lamM - 1) ^ 2) =
      -(switchingPolynomial μ c p f g h k m lam lamM).eval u := by
  intro u x w
  have hw' : w ≠ 0 := hw
  have hu2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hcos : Real.cos L = (1 - u ^ 2) / (1 + u ^ 2) := (halfAngleCos_eq_cos hL).symm
  have hsin : Real.sin L = 2 * u / (1 + u ^ 2) := (halfAngleSin_eq_sin hL).symm
  have hw_eq : w * (1 + u ^ 2) = (1 + u ^ 2) + f * (1 - u ^ 2) + g * (2 * u) := by
    dsimp only [w]
    rw [equinoctialW_def, hcos, hsin]
    field_simp [hu2]
  have hsqrt_sq : Real.sqrt (p / μ) ^ 2 = p / μ :=
    Real.sq_sqrt (div_nonneg hp hμ.le)
  have hR : w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 0 =
      Real.sqrt (p / μ) * clearedPrimerR f g (lam 1) (lam 2) u := by
    rw [primerRow_apply]
    unfold clearedPrimerR
    simp only [x, expandedState_zero, expandedState_one, expandedState_two, expandedState_three,
      expandedState_four, expandedState_five, gaussMatrixB_apply, Fin.sum_univ_eight,
      mul_zero, zero_add, add_zero]
    change w * (1 + u ^ 2) ^ 2 *
        (lam 1 * (Real.sqrt (p / μ) * Real.sin L) +
          lam 2 * (-Real.sqrt (p / μ) * Real.cos L)) = _
    rw [hcos, hsin, ← hw_eq]
    field_simp [hu2]
    ring
  have hT : w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 1 =
      Real.sqrt (p / μ) * clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u := by
    rw [primerRow_apply]
    unfold clearedPrimerT
    simp only [x, expandedState_zero, expandedState_one, expandedState_two, expandedState_three,
      expandedState_four, expandedState_five, gaussMatrixB_apply, Fin.sum_univ_eight,
      mul_zero, add_zero]
    change w * (1 + u ^ 2) ^ 2 *
        (lam 0 * (Real.sqrt (p / μ) * (2 * p / w)) +
          lam 1 * (Real.sqrt (p / μ) * (((w + 1) * Real.cos L + f) / w)) +
          lam 2 * (Real.sqrt (p / μ) * (((w + 1) * Real.sin L + g) / w))) = _
    have hmul_w :
        w * (1 + u ^ 2) ^ 2 *
            (lam 0 * (Real.sqrt (p / μ) * (2 * p / w)) +
              lam 1 * (Real.sqrt (p / μ) * (((w + 1) * Real.cos L + f) / w)) +
              lam 2 * (Real.sqrt (p / μ) * (((w + 1) * Real.sin L + g) / w))) =
          Real.sqrt (p / μ) *
            (lam 0 * (2 * p * (1 + u ^ 2) ^ 2) +
              lam 1 * ((w * (1 + u ^ 2) + (1 + u ^ 2)) * (1 + u ^ 2) * Real.cos L +
                f * (1 + u ^ 2) ^ 2) +
              lam 2 * ((w * (1 + u ^ 2) + (1 + u ^ 2)) * (1 + u ^ 2) * Real.sin L +
                g * (1 + u ^ 2) ^ 2)) := by
      clear_value w
      field_simp [hw']
    rw [hmul_w, hw_eq, hcos, hsin]
    field_simp [hu2]
  have hN : w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 2 =
      Real.sqrt (p / μ) * clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u := by
    rw [primerRow_apply]
    unfold clearedPrimerN
    simp only [x, expandedState_zero, expandedState_one, expandedState_two, expandedState_three,
      expandedState_four, expandedState_five, gaussMatrixB_apply, equinoctialS2_def,
      Fin.sum_univ_eight, mul_zero, zero_add, add_zero]
    change w * (1 + u ^ 2) ^ 2 *
        (lam 1 * (-Real.sqrt (p / μ) * (g * (h * Real.sin L - k * Real.cos L) / w)) +
          lam 2 * (Real.sqrt (p / μ) * (f * (h * Real.sin L - k * Real.cos L) / w)) +
          lam 3 * (Real.sqrt (p / μ) * ((1 + h ^ 2 + k ^ 2) * Real.cos L / (2 * w))) +
          lam 4 * (Real.sqrt (p / μ) * ((1 + h ^ 2 + k ^ 2) * Real.sin L / (2 * w))) +
          lam 5 * (Real.sqrt (p / μ) * ((h * Real.sin L - k * Real.cos L) / w))) = _
    have hmul_w :
        w * (1 + u ^ 2) ^ 2 *
            (lam 1 * (-Real.sqrt (p / μ) * (g * (h * Real.sin L - k * Real.cos L) / w)) +
              lam 2 * (Real.sqrt (p / μ) * (f * (h * Real.sin L - k * Real.cos L) / w)) +
              lam 3 * (Real.sqrt (p / μ) * ((1 + h ^ 2 + k ^ 2) * Real.cos L / (2 * w))) +
              lam 4 * (Real.sqrt (p / μ) * ((1 + h ^ 2 + k ^ 2) * Real.sin L / (2 * w))) +
              lam 5 * (Real.sqrt (p / μ) * ((h * Real.sin L - k * Real.cos L) / w))) =
          Real.sqrt (p / μ) * (1 + u ^ 2) *
            ((-lam 1 * g + lam 2 * f + lam 5) * (h * ((1 + u ^ 2) * Real.sin L) -
                k * ((1 + u ^ 2) * Real.cos L)) +
              lam 3 * (1 + h ^ 2 + k ^ 2) * ((1 + u ^ 2) * Real.cos L) / 2 +
              lam 4 * (1 + h ^ 2 + k ^ 2) * ((1 + u ^ 2) * Real.sin L) / 2) := by
      clear_value w
      field_simp [hw']
      ring
    rw [hmul_w, hcos, hsin]
    field_simp [hu2]
  have hnorm_scaled :
      w ^ 2 * (1 + u ^ 2) ^ 4 * vecNormSq3 (primerRow μ x lam) =
        (p / μ) *
          (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
            clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
            clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2) := by
    rw [vecNormSq3_def, vecDot3_def]
    calc
      w ^ 2 * (1 + u ^ 2) ^ 4 *
          (primerRow μ x lam 0 * primerRow μ x lam 0 +
            primerRow μ x lam 1 * primerRow μ x lam 1 +
            primerRow μ x lam 2 * primerRow μ x lam 2)
          = (w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 0) ^ 2 +
              (w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 1) ^ 2 +
              (w * (1 + u ^ 2) ^ 2 * primerRow μ x lam 2) ^ 2 := by ring
      _ = (Real.sqrt (p / μ) * clearedPrimerR f g (lam 1) (lam 2) u) ^ 2 +
            (Real.sqrt (p / μ) * clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u) ^ 2 +
            (Real.sqrt (p / μ) *
              clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u) ^ 2 := by
          rw [hR, hT, hN]
      _ = Real.sqrt (p / μ) ^ 2 *
            (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
              clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
              clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2) := by ring
      _ = (p / μ) *
            (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
              clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
              clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2) := by
          rw [hsqrt_sq]
  have hid := cleared_switching_poly_identity μ c p f g h k m lam lamM u
  have hmul_u2 :
      (1 + u ^ 2) *
          (4 * μ * w ^ 2 * (1 + u ^ 2) ^ 3 *
            (c ^ 2 * vecNormSq3 (primerRow μ x lam) - m ^ 2 * (lamM - 1) ^ 2)) =
        (1 + u ^ 2) * -(switchingPolynomial μ c p f g h k m lam lamM).eval u := by
    have h1 :
        (1 + u ^ 2) *
            (4 * μ * w ^ 2 * (1 + u ^ 2) ^ 3 *
              (c ^ 2 * vecNormSq3 (primerRow μ x lam) - m ^ 2 * (lamM - 1) ^ 2)) =
          4 * (c ^ 2 * μ * (w ^ 2 * (1 + u ^ 2) ^ 4 * vecNormSq3 (primerRow μ x lam)) -
            μ * m ^ 2 * (lamM - 1) ^ 2 * (w * (1 + u ^ 2)) ^ 2 * (1 + u ^ 2) ^ 2) := by ring
    rw [h1, hnorm_scaled, hw_eq]
    have hmu_cancel :
        c ^ 2 * μ * ((p / μ) *
          (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
            clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
            clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2)) =
        c ^ 2 * p *
          (clearedPrimerR f g (lam 1) (lam 2) u ^ 2 +
            clearedPrimerT p f g (lam 0) (lam 1) (lam 2) u ^ 2 +
            clearedPrimerN f g h k (lam 1) (lam 2) (lam 3) (lam 4) (lam 5) u ^ 2) := by
      field_simp [hμ.ne']
    rw [hmu_cancel, hid]
    ring
  exact mul_left_cancel₀ hu2 hmul_u2

/-- Root equivalence theorem (`sec:averaging_multi`, Eq. 26): for `0 < p`, `0 < μ`, `0 < m`,
`0 < c`, `w ≠ 0`, `lamM ≤ 1`, and `L ∈ (-π, π)`, `S(L) = 0` holds if and only if `u = tan(L / 2)`
is a root of `switchingPolynomial`. -/
theorem switchingFunction_eq_zero_iff_eval_eq_zero {μ c p f g h k t α m lamM L : ℝ}
    (hp : 0 < p) (hμ : 0 < μ) (hm : 0 < m) (hc : 0 < c)
    (hw : equinoctialW f g L ≠ 0) (hlamM : lamM ≤ 1)
    (hL : L ∈ Set.Ioo (-Real.pi) Real.pi)
    (lam : Fin 8 → ℝ) :
    switchingFunction μ c m (expandedState p f g h k L t α) lam lamM = 0 ↔
      (switchingPolynomial μ c p f g h k m lam lamM).eval (Real.tan (L / 2)) = 0 := by
  set x := expandedState p f g h k L t α
  set u := Real.tan (L / 2)
  have hid := switchingFunction_poly_identity (μ := μ) (c := c) (p := p) (f := f) (g := g)
    (h := h) (k := k) (t := t) (α := α) (m := m) hp.le hμ hw hL lam lamM
  have hpre_ne : 4 * μ * equinoctialW f g L ^ 2 * (1 + u ^ 2) ^ 3 ≠ 0 := by positivity
  have hS_iff :
      switchingFunction μ c m x lam lamM = 0 ↔
        c ^ 2 * vecNormSq3 (primerRow μ x lam) - m ^ 2 * (lamM - 1) ^ 2 = 0 := by
    rw [switchingFunction_def]
    have hnonneg_lhs : 0 ≤ (c / m) * vecNorm3 (primerRow μ x lam) :=
      mul_nonneg (div_nonneg hc.le hm.le) (vecNorm3_nonneg _)
    have hnonneg_rhs : 0 ≤ 1 - lamM := by linarith
    constructor
    · intro hS
      have heq : (c / m) * vecNorm3 (primerRow μ x lam) = 1 - lamM := by linarith
      have hsq : ((c / m) * vecNorm3 (primerRow μ x lam)) ^ 2 = (1 - lamM) ^ 2 := by rw [heq]
      rw [mul_pow, vecNorm3_sq] at hsq
      field_simp [hm.ne'] at hsq
      linarith [show m ^ 2 * (1 - lamM) ^ 2 = m ^ 2 * (lamM - 1) ^ 2 by ring]
    · intro hdiff
      have hsq : ((c / m) * vecNorm3 (primerRow μ x lam)) ^ 2 = (1 - lamM) ^ 2 := by
        rw [mul_pow, vecNorm3_sq]
        field_simp [hm.ne']
        linarith [show m ^ 2 * (1 - lamM) ^ 2 = m ^ 2 * (lamM - 1) ^ 2 by ring]
      have habs : (c / m) * vecNorm3 (primerRow μ x lam) = 1 - lamM := by
        nlinarith
      linarith
  rw [hS_iff]
  constructor
  · intro h0
    have hneg : -(switchingPolynomial μ c p f g h k m lam lamM).eval u = 0 := by
      rw [← hid, h0, mul_zero]
    linarith
  · intro heval
    have hprod : 4 * μ * equinoctialW f g L ^ 2 * (1 + u ^ 2) ^ 3 *
        (c ^ 2 * vecNormSq3 (primerRow μ x lam) - m ^ 2 * (lamM - 1) ^ 2) = 0 := by
      rw [hid, heval, neg_zero]
    exact (mul_eq_zero.mp hprod).resolve_left hpre_ne

/-! ### 4. Upper Bound of 6 Roots and 3 Thrusting Arcs per Revolution (`sec:averaging_multi`) -/

/-- The switching polynomial has degree at most `6`. -/
theorem switchingPolynomial_natDegree_le_six (μ c p f g h k m : ℝ)
    (lam : Fin 8 → ℝ) (lamM : ℝ) :
    (switchingPolynomial μ c p f g h k m lam lamM).natDegree ≤ 6 := by
  unfold switchingPolynomial
  dsimp only
  have h1 : (Polynomial.C (switchingPolyBeta1 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 5) lamM) * Polynomial.X ^ 6).natDegree ≤ 6 := by
    compute_degree!
  have h2 : (Polynomial.C (switchingPolyBeta2 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 4) (lam 5) lamM) * Polynomial.X ^ 5).natDegree ≤ 6 := by
    compute_degree!
  have h3 : (Polynomial.C (switchingPolyBeta3 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 4) (lam 5) lamM) * Polynomial.X ^ 4).natDegree ≤ 6 := by
    compute_degree!
  have h4 : (Polynomial.C (switchingPolyBeta4 μ c p g m (lam 0) (lam 2) lamM) *
      Polynomial.X ^ 3).natDegree ≤ 6 := by
    compute_degree!
  have h5 : (Polynomial.C (switchingPolyBeta5 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 4) (lam 5) lamM) * Polynomial.X ^ 2).natDegree ≤ 6 := by
    compute_degree!
  have h6 : (Polynomial.C (switchingPolyBeta6 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 4) (lam 5) lamM) * Polynomial.X).natDegree ≤ 6 := by
    compute_degree!
  have h7 : (Polynomial.C (switchingPolyBeta7 μ c p f g h k m (lam 0) (lam 1) (lam 2) (lam 3)
      (lam 5) lamM)).natDegree ≤ 6 := by
    compute_degree!
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le
            (Polynomial.natDegree_add_le_of_degree_le h1 h2) h3) h4) h5) h6) h7

/-- Upper bound of at most `6` roots per revolution (`sec:averaging_multi`): whenever the
switching polynomial is not identically zero, the switching function `S(L)` has at most `6`
roots in `(-π, π)`. -/
theorem switchingFunction_roots_card_le_six {μ c p f g h k t α m lamM : ℝ}
    (hp : 0 < p) (hμ : 0 < μ) (hm : 0 < m) (hc : 0 < c)
    (hw : ∀ L ∈ Set.Ioo (-Real.pi) Real.pi, equinoctialW f g L ≠ 0) (hlamM : lamM ≤ 1)
    (lam : Fin 8 → ℝ)
    (hne : switchingPolynomial μ c p f g h k m lam lamM ≠ 0)
    (Z : Finset ℝ)
    (hZ_mem : ∀ L ∈ Z, L ∈ Set.Ioo (-Real.pi) Real.pi)
    (hZ_root : ∀ L ∈ Z, switchingFunction μ c m (expandedState p f g h k L t α) lam lamM = 0) :
    Z.card ≤ 6 := by
  set P := switchingPolynomial μ c p f g h k m lam lamM
  let φ : ℝ → ℝ := fun L ↦ Real.tan (L / 2)
  have hinj : Set.InjOn φ Z := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1 := hZ_mem L₁ hL₁
    have h2 := hZ_mem L₂ hL₂
    have hhalf1 : L₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [h1.1, h1.2]
    have hhalf2 : L₂ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [h2.1, h2.2]
    have htan : Real.tan (L₁ / 2) = Real.tan (L₂ / 2) := heq
    have harctan := congrArg Real.arctan htan
    rw [Real.arctan_tan hhalf1.1 hhalf1.2, Real.arctan_tan hhalf2.1 hhalf2.2] at harctan
    linarith
  have hsub : Z.image φ ⊆ P.roots.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨L, hL, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact (switchingFunction_eq_zero_iff_eval_eq_zero hp hμ hm hc
      (hw L (hZ_mem L hL)) hlamM (hZ_mem L hL) lam).mp (hZ_root L hL)
  calc
    Z.card = (Z.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 6 := switchingPolynomial_natDegree_le_six μ c p f g h k m lam lamM

/-- Three-thrusting-arc bound per revolution (`sec:averaging_multi`): if `k` disjoint thrusting
arcs in `(-π, π)` yield a `2 * k`-element endpoint set of switching roots `S(L) = 0`, then at
most `3` separate thrusting arcs can occur in one period (`k ≤ 3`). -/
theorem thrusting_arcs_le_three_of_distinct_endpoints {μ c p f g h kOrb t α m lamM : ℝ}
    (hp : 0 < p) (hμ : 0 < μ) (hm : 0 < m) (hc : 0 < c)
    (hw : ∀ L ∈ Set.Ioo (-Real.pi) Real.pi, equinoctialW f g L ≠ 0) (hlamM : lamM ≤ 1)
    (lam : Fin 8 → ℝ)
    (hne : switchingPolynomial μ c p f g h kOrb m lam lamM ≠ 0)
    {k : ℕ} {endpoints : Finset ℝ}
    (hend : endpoints.card = 2 * k)
    (hZ_mem : ∀ L ∈ endpoints, L ∈ Set.Ioo (-Real.pi) Real.pi)
    (hZ_root : ∀ L ∈ endpoints,
      switchingFunction μ c m (expandedState p f g h kOrb L t α) lam lamM = 0) :
    k ≤ 3 := by
  have hcard := switchingFunction_roots_card_le_six hp hμ hm hc hw hlamM lam hne endpoints
    hZ_mem hZ_root
  omega

/-! ### 5. Counterexample to Appendix Table 1's `β₁` (`README.md#formalization-notes`) -/

/-- Compiling counterexample showing that Appendix Table 1's verbatim `\beta_1`
(`switchingPolyBeta1Paper`) breaks root equivalence at `L = π / 2` (`u = 1`) for an eccentric
orbit `f = 1/2`, whereas the repaired `switchingPolyBeta1` vanishes identically with `S(π/2)`. -/
theorem table1_beta1_counterexample :
    let p : ℝ := 1
    let f : ℝ := 1 / 2
    let g : ℝ := 0
    let h : ℝ := 0
    let k : ℝ := 0
    let L : ℝ := Real.pi / 2
    let t : ℝ := 0
    let α : ℝ := 1
    let μ : ℝ := 1
    let c : ℝ := 1
    let m : ℝ := 1
    let lam : Fin 8 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let lamM : ℝ := 0
    let x := expandedState p f g h k L t α
    switchingFunction μ c m x lam lamM = 0 ∧
      (switchingPolynomial μ c p f g h k m lam lamM).eval 1 = 0 ∧
      (switchingPolynomialPaper μ c p f g h k m lam lamM).eval 1 = 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [switchingFunction_def, vecNorm3_def, vecNormSq3_def, vecDot3_def]
    simp only [primerRow_apply, expandedState_zero, expandedState_one, expandedState_two,
      expandedState_three, expandedState_four, expandedState_five, gaussMatrixB_apply,
      equinoctialW_def, equinoctialS2_def, Fin.sum_univ_eight, ↓reduceIte, one_ne_zero,
      Fin.reduceEq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · unfold switchingPolynomial switchingPolyBeta1 switchingPolyBeta2 switchingPolyBeta3
      switchingPolyBeta4 switchingPolyBeta5 switchingPolyBeta6 switchingPolyBeta7
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ↓reduceIte, Fin.reduceEq]
    norm_num
  · unfold switchingPolynomialPaper switchingPolyBeta1Paper switchingPolyBeta2 switchingPolyBeta3
      switchingPolyBeta4 switchingPolyBeta5 switchingPolyBeta6 switchingPolyBeta7
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ↓reduceIte, Fin.reduceEq]
    norm_num

end

end

end Papers.arxiv_2505_11660
