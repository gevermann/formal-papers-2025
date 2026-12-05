module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohsan Raza, Nikola Tuneski, "The Third Hankel determinant for inverse coefficients of bounded
turning functions", arXiv:2506.16212 (v1), https://arxiv.org/abs/2506.16212. Original paper
copyright (c) 2025 Mohsan Raza, Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnivalentFunctions.BoundedTurning
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2506_16212.PolynomialBounds

/-!
# Sharp Third Hankel Determinant for Inverse Coefficients of Bounded Turning Functions

Formalizes the recall of Lemma 1.1, Theorem 2.1 of Raza–Tuneski (`arXiv:2506.16212v1`) for the
bounded turning class `Complex.IsNoshiroWarschawski` ($\mathcal{R}$), its extremal function
`boundedTurningExtremal` $f_0(z) = -z + 2\,\mathrm{arctanh}(z)$ attaining `44 / 135`, and the
resulting refutation of the Gelova–Tuneski conjecture `‖H₃(1)(f⁻¹)‖ ≤ 1 / 4` on $\mathcal{R}$.
Compiling counterexamples for the literal source statement's $\mathcal{S}^\ast$ typo and unrotated
`1 - t₁²` display live in `Papers.arxiv_2506_16212.ErrataCounterexamples`; see also
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2506_16212.caratheodory_coeff_one_to_four_repr`: 1-to-1 recall of Lemma 1.1
  (Cho–Kowalczyk–Lecko–Śmiarowska) parameterizing the first four Taylor coefficients of a
  normalized Carathéodory function.
- `Papers.arxiv_2506_16212.boundedTurning_hankelDet_repr`: exact fourth-order Carathéodory
  parameterization of `8640 * Complex.taylorHankelDet (Complex.localInvZero f) 3 1` for
  `f ∈ Complex.IsNoshiroWarschawski`.
- `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_le_of_isNoshiroWarschawski`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_le_of_isNoshiroWarschawski`: repaired
  Theorem 2.1 sharp bound `‖H₃(1)(f⁻¹)‖ ≤ 44 / 135` for `f ∈ Complex.IsNoshiroWarschawski`.
- `Papers.arxiv_2506_16212.boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.isNoshiroWarschawski_boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_boundedTurningExtremal`:
  extremal function $f_0(z) = -z + \log(1 + z) - \log(1 - z)$ in $\mathcal{R}$ attaining `44 / 135`.
- `exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_localInvZero`,
  `exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_invFunOn`
  (in `Papers.arxiv_2506_16212`): negative answer to the Gelova–Tuneski conjecture
  `|H₃(1)(f⁻¹)| ≤ 1 / 4` on $\mathcal{R}$, witnessed by `boundedTurningExtremal`
  (`44 / 135 > 1 / 4`).

## Source correspondence

In `H31_inverse_bounded_turning.tex` (`arXiv:2506.16212v1`):

- Lemma 1.1 (Cho–Kowalczyk–Lecko–Śmiarowska):
  `Papers.arxiv_2506_16212.caratheodory_coeff_one_to_four_repr`.
- Theorem 2.1 (Eq. (2.1), Eq. (2.8), repaired for $\mathcal{R}$):
  `Papers.arxiv_2506_16212.boundedTurning_hankelDet_repr`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_le_of_isNoshiroWarschawski`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_le_of_isNoshiroWarschawski`,
  `Papers.arxiv_2506_16212.boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.boundedTurningExtremal_def`,
  `Papers.arxiv_2506_16212.boundedTurningExtremal_apply`,
  `Papers.arxiv_2506_16212.hasDerivAt_boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.isNoshiroWarschawski_boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_boundedTurningExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_boundedTurningExtremal`.
- Abstract & Section 1 refutation of the Gelova–Tuneski conjecture (`|H₃(1)(f⁻¹)| ≤ 1 / 4`),
  in `Papers.arxiv_2506_16212`:
  `exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_localInvZero`,
  `exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_invFunOn`.
-/

public section

namespace Papers.arxiv_2506_16212

open Complex Filter Metric Set Topology

/-! ### Carathéodory fourth-order parameterization recall -/

section CaratheodoryRecall

/-- Lemma 1.1 (Cho–Kowalczyk–Lecko–Śmiarowska): fourth-order Carathéodory
coefficient parameterization recalled in `namespace Papers.arxiv_2506_16212`. -/
theorem caratheodory_coeff_one_to_four_repr {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero p 1 = 2 * t₁ ∧
      taylorCoeffZero p 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      taylorCoeffZero p 3 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ ∧
      taylorCoeffZero p 4 =
        2 * t₁ ^ 4 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
            (3 * t₁ ^ 2 + starRingEnd ℂ t₁ ^ 2 * t₂ ^ 2 -
              3 * ((‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ + t₂) * t₂ +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (2 * t₁ - 2 * starRingEnd ℂ t₁ * t₂ - starRingEnd ℂ t₂ * t₃) * t₃ +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ :=
  hp.exists_coeff_one_to_four_repr

end CaratheodoryRecall

/-! ### Exact representation and sharp bound on $\mathcal{R}$ -/

section BoundedTurningBound

private lemma norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- Exact Carathéodory representation of `8640 * H₃(1)(f⁻¹)` for `f ∈ IsNoshiroWarschawski`. -/
theorem boundedTurning_hankelDet_repr {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      8640 * taylorHankelDet (localInvZero f) 3 1 =
        208 * t₁ ^ 6 +
          16 * t₂ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
            (-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
              4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2 +
              9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3) -
          288 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
              2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 3 * t₁ ^ 3) * t₃ -
          144 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((‖t₂‖ ^ 2 + 15 : ℝ) : ℂ) -
              8 * t₁ ^ 2 * starRingEnd ℂ t₂) * t₃ ^ 2 +
          1152 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) *
            (2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ - t₁ ^ 2) * t₄ := by
  have hfA : IsNormalizedAnalytic f := (isNoshiroWarschawski_iff.mp hf).1
  have hp : IsNormalizedCaratheodory (deriv f) := (isNoshiroWarschawski_iff.mp hf).2
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have ha2 : taylorCoeffZero f 2 = taylorCoeffZero (deriv f) 1 / 2 := by
    simpa using taylorCoeffZero_succ_eq_deriv f 1
  have ha3 : taylorCoeffZero f 3 = taylorCoeffZero (deriv f) 2 / 3 := by
    simpa using taylorCoeffZero_succ_eq_deriv f 2
  have ha4 : taylorCoeffZero f 4 = taylorCoeffZero (deriv f) 3 / 4 := by
    simpa using taylorCoeffZero_succ_eq_deriv f 3
  have ha5 : taylorCoeffZero f 5 = taylorCoeffZero (deriv f) 4 / 5 := by
    simpa using taylorCoeffZero_succ_eq_deriv f 4
  have hdet := hfA.taylorHankelDet_localInvZero_three_one
  rw [hfA.invTaylorCoeff_two, hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four,
    hfA.invTaylorCoeff_five, ha2, ha3, ha4, ha5, hc1, hc2, hc3, hc4] at hdet
  refine ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, ?_⟩
  have hn1 : (‖t₁‖ : ℂ) ^ 2 = t₁ * starRingEnd ℂ t₁ := by rw [mul_comm, conj_mul']
  have hn2 : (‖t₂‖ : ℂ) ^ 2 = t₂ * starRingEnd ℂ t₂ := by rw [mul_comm, conj_mul']
  have hn3 : (‖t₃‖ : ℂ) ^ 2 = t₃ * starRingEnd ℂ t₃ := by rw [mul_comm, conj_mul']
  have hn1_4 : (‖t₁‖ : ℂ) ^ 4 = (t₁ * starRingEnd ℂ t₁) ^ 2 := by
    rw [show (‖t₁‖ : ℂ) ^ 4 = ((‖t₁‖ : ℂ) ^ 2) ^ 2 by ring, hn1]
  rw [hdet]
  push_cast
  simp only [hn1, hn2, hn3, hn1_4]
  ring

private lemma bound_quadratic_v {A B K M P_norm Q_norm P_ub Q_ub v cap : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hP : P_norm ≤ P_ub) (hQ : Q_norm ≤ Q_ub)
    (hA : A + B + K * P_ub ≤ cap) (hAlt : A + B + K * (M * Q_ub) ≤ cap) :
    A + B * v + K * P_norm * v ^ 2 + (K * M) * (1 - v ^ 2) * Q_norm ≤ cap := by
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hBv : B * v ≤ B := by nlinarith
  have hcomb : K * P_norm * v ^ 2 + (K * M) * (1 - v ^ 2) * Q_norm =
      K * ((P_norm - M * Q_norm) * v ^ 2 + M * Q_norm) := by ring
  rw [add_assoc (A + B * v), hcomb]
  by_cases hcase : 0 ≤ P_norm - M * Q_norm
  · have h1 : (P_norm - M * Q_norm) * v ^ 2 + M * Q_norm ≤ P_ub := by nlinarith
    nlinarith
  · have h2 : (P_norm - M * Q_norm) * v ^ 2 + M * Q_norm ≤ M * Q_ub := by
      nlinarith [sq_nonneg v]
    nlinarith

private lemma norm_bt_t1_poly_le {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    ‖-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2 +
        9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ ≤
      132 * ‖t₁‖ ^ 4 + 6 * ‖t₁‖ ^ 2 * (50 - 41 * ‖t₁‖ ^ 2) * ‖t₂‖ +
        4 * (35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44) * ‖t₂‖ ^ 2 +
        9 * ‖t₁‖ ^ 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ ^ 3 := by
  have hs0 : 0 ≤ ‖t₁‖ := norm_nonneg t₁
  have h1s : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith
  have h50 : 0 ≤ 50 - 41 * ‖t₁‖ ^ 2 := by nlinarith
  have h35 : 0 ≤ 35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 := by
    nlinarith [sq_nonneg (70 * ‖t₁‖ ^ 2 - 61)]
  have htri :
      ‖-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
          4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2 +
          9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ ≤
        ‖-132 * t₁ ^ 4‖ + ‖6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ +
          ‖4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2‖ +
          ‖9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ := by
    have h1 := norm_add_le (-132 * t₁ ^ 4)
      (6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
    have h2 := norm_sub_le (-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
      (4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2)
    have h3 := norm_add_le
      (-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((35 * ‖t₁‖ ^ 4 - 61 * ‖t₁‖ ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2)
      (9 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3)
    linarith
  refine htri.trans_eq ?_
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_conj,
    show (132 : ℂ) = ((132 : ℝ) : ℂ) by norm_num,
    show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num,
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 132),
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
    norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg h50, norm_ofReal_of_nonneg h35]

private lemma norm_bt_t3_lin_le {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 3 * t₁ ^ 3‖ ≤
      (1 - ‖t₁‖ ^ 2) * ‖t₁‖ * ‖t₂‖ ^ 2 + 2 * (3 + ‖t₁‖ ^ 2) * ‖t₁‖ * ‖t₂‖ +
        3 * ‖t₁‖ ^ 3 := by
  have hs0 : 0 ≤ ‖t₁‖ := norm_nonneg t₁
  have h1s : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith
  have h3s : 0 ≤ 3 + ‖t₁‖ ^ 2 := by positivity
  have htri :
      ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
          2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 3 * t₁ ^ 3‖ ≤
        ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2‖ +
          ‖2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ + ‖3 * t₁ ^ 3‖ := by
    have h1 := norm_sub_le (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2)
      (2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂)
    have h2 := norm_add_le
      (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂)
      (3 * t₁ ^ 3)
    linarith
  refine htri.trans_eq ?_
  simp only [norm_mul, norm_pow, Complex.norm_conj,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg h3s]

/-- Every function `f` in the Noshiro–Warschawski bounded turning class
`Complex.IsNoshiroWarschawski` satisfies `‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 44 / 135`. -/
theorem norm_taylorHankelDet_localInvZero_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : IsNoshiroWarschawski f) : ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 44 / 135 := by
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hrep⟩ := boundedTurning_hankelDet_repr hf
  set s : ℝ := ‖t₁‖
  set u : ℝ := ‖t₂‖
  set v : ℝ := ‖t₃‖
  have hs0 : 0 ≤ s := norm_nonneg t₁
  have hu0 : 0 ≤ u := norm_nonneg t₂
  have hv0 : 0 ≤ v := norm_nonneg t₃
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith
  let P : ℂ := ((1 - s ^ 2 : ℝ) : ℂ) * ((u ^ 2 + 15 : ℝ) : ℂ) - 8 * t₁ ^ 2 * starRingEnd ℂ t₂
  let Q : ℂ := 2 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂ - t₁ ^ 2
  have hP_le : ‖P‖ ≤ (1 - s ^ 2) * (15 + u ^ 2) + 8 * s ^ 2 * u := by
    have hsub := norm_sub_le (((1 - s ^ 2 : ℝ) : ℂ) * ((u ^ 2 + 15 : ℝ) : ℂ))
      (8 * t₁ ^ 2 * starRingEnd ℂ t₂)
    refine hsub.trans_eq ?_
    simp only [norm_mul, norm_pow, Complex.norm_conj,
      show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
      norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg (by positivity : 0 ≤ u ^ 2 + 15)]
    ring
  have hQ_le : ‖Q‖ ≤ 2 * (1 - s ^ 2) * u + s ^ 2 := by
    have hsub := norm_sub_le (2 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂) (t₁ ^ 2)
    refine hsub.trans_eq ?_
    simp only [norm_mul, norm_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_ofReal_of_nonneg h1s]
    dsimp only [s, u]
  have hpoly_bound : ‖8640 * taylorHankelDet (localInvZero f) 3 1‖ ≤ 2816 := by
    rw [hrep]
    let T₀ : ℂ := 208 * t₁ ^ 6
    let T₁ : ℂ := 16 * t₂ * ((1 - s ^ 2 : ℝ) : ℂ) *
      (-132 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((50 - 41 * s ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((35 * s ^ 4 - 61 * s ^ 2 + 44 : ℝ) : ℂ) * t₂ ^ 2 +
        9 * starRingEnd ℂ t₁ ^ 2 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂ ^ 3)
    let T₂ : ℂ := 288 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) *
      (((1 - s ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + s ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 3 * t₁ ^ 3) * t₃
    let T₃ : ℂ := 144 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * P * t₃ ^ 2
    let T₄ : ℂ := 1152 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) *
      ((1 - v ^ 2 : ℝ) : ℂ) * Q * t₄
    have htri : ‖T₀ + T₁ - T₂ - T₃ + T₄‖ ≤ ‖T₀‖ + ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ := by
      have h1 := norm_add_le T₀ T₁
      have h2 := norm_sub_le (T₀ + T₁) T₂
      have h3 := norm_sub_le (T₀ + T₁ - T₂) T₃
      have h4 := norm_add_le (T₀ + T₁ - T₂ - T₃) T₄
      linarith
    have hT0 : ‖T₀‖ = 208 * s ^ 6 := by
      simp [T₀, norm_pow, s]
    have hT1 : ‖T₁‖ ≤ 16 * u * (1 - s ^ 2) *
        (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
          4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) := by
      dsimp only [T₁]
      rw [norm_mul, norm_mul, norm_mul,
        show ‖(16 : ℂ)‖ = 16 by norm_num, norm_ofReal_of_nonneg h1s]
      exact mul_le_mul_of_nonneg_left (norm_bt_t1_poly_le ht₁) (by positivity)
    have hT2 : ‖T₂‖ ≤ 288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
        ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) * v := by
      dsimp only [T₂]
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖(288 : ℂ)‖ = 288 by norm_num, norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg h1u]
      have hlin := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_bt_t3_lin_le (t₂ := t₂) ht₁)
          (by positivity : 0 ≤ 288 * (1 - s ^ 2) * (1 - u ^ 2)))
        hv0
      refine hlin.trans_eq (by ring)
    have hT3 : ‖T₃‖ = 144 * (1 - s ^ 2) * (1 - u ^ 2) * ‖P‖ * v ^ 2 := by
      dsimp only [T₃]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        show ‖(144 : ℂ)‖ = 144 by norm_num, norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg h1u]
    have hT4 : ‖T₄‖ ≤ (144 * (1 - s ^ 2) * (1 - u ^ 2) * 8) * (1 - v ^ 2) * ‖Q‖ := by
      dsimp only [T₄]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖(1152 : ℂ)‖ = 1152 by norm_num,
        norm_ofReal_of_nonneg h1s, norm_ofReal_of_nonneg h1u, norm_ofReal_of_nonneg h1v]
      have hq : 1152 * (1 - s ^ 2) * (1 - u ^ 2) * (1 - v ^ 2) * ‖Q‖ * ‖t₄‖ ≤
          1152 * (1 - s ^ 2) * (1 - u ^ 2) * (1 - v ^ 2) * ‖Q‖ * 1 :=
        mul_le_mul_of_nonneg_left ht₄ (by positivity)
      linarith
    have hquad :
        208 * s ^ 6 + 16 * u * (1 - s ^ 2) *
          (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
            4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
          288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
            ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) * v +
          144 * (1 - s ^ 2) * (1 - u ^ 2) * ‖P‖ * v ^ 2 +
          (144 * (1 - s ^ 2) * (1 - u ^ 2) * 8) * (1 - v ^ 2) * ‖Q‖ ≤
        2816 := by
      refine bound_quadratic_v hv0 ht₃
        (by positivity : 0 ≤ 288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
          ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2))
        (by positivity : 0 ≤ 144 * (1 - s ^ 2) * (1 - u ^ 2)) (by norm_num : (0 : ℝ) ≤ 8)
        hP_le hQ_le ?_ ?_
      · rw [show 208 * s ^ 6 + 16 * u * (1 - s ^ 2) *
            (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
              4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
            288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
              ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
            144 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (15 + u ^ 2) + 8 * s ^ 2 * u) =
            boundedTurningPoly s u by
          rw [boundedTurningPoly_def]]
        exact boundedTurningPoly_le hs0 ht₁ hu0 ht₂
      · rw [show 208 * s ^ 6 + 16 * u * (1 - s ^ 2) *
            (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
              4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
            288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
              ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
            144 * (1 - s ^ 2) * (1 - u ^ 2) * (8 * (2 * (1 - s ^ 2) * u + s ^ 2)) =
            boundedTurningPolyAlt s u by
          rw [boundedTurningPolyAlt_def]; ring]
        exact boundedTurningPolyAlt_le hs0 ht₁ hu0 ht₂
    change ‖T₀ + T₁ - T₂ - T₃ + T₄‖ ≤ 2816
    linarith
  rw [norm_mul, show ‖(8640 : ℂ)‖ = 8640 by norm_num] at hpoly_bound
  linarith

/-- Global-inverse version of the sharp third Hankel bound for `f ∈ Complex.IsNoshiroWarschawski`.
-/
theorem norm_taylorHankelDet_invFunOn_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : IsNoshiroWarschawski f) :
    ‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 44 / 135 := by
  rw [hf.isSchlicht.taylorHankelDet_invFunOn_three_one]
  exact norm_taylorHankelDet_localInvZero_le_of_isNoshiroWarschawski hf

end BoundedTurningBound

/-! ### Extremal function $f_0(z) = -z + 2\,\mathrm{arctanh}(z)$ -/

section BoundedTurningExtremal

/-- Extremal bounded turning function `f₀(z) = -z + log (1 + z) - log (1 - z)` (`= -z + 2 arctanh z`
on `Metric.ball (0 : ℂ) 1`). -/
noncomputable def boundedTurningExtremal (z : ℂ) : ℂ :=
  -z + Complex.log (1 + z) - Complex.log (1 - z)

/-- Definitional formula for `Papers.arxiv_2506_16212.boundedTurningExtremal`. -/
theorem boundedTurningExtremal_def :
    boundedTurningExtremal = fun z ↦ -z + Complex.log (1 + z) - Complex.log (1 - z) := by
  funext z
  rw [boundedTurningExtremal]

/-- Pointwise evaluation formula for `Papers.arxiv_2506_16212.boundedTurningExtremal`. -/
@[simp, grind =]
theorem boundedTurningExtremal_apply (z : ℂ) :
    boundedTurningExtremal z = -z + Complex.log (1 + z) - Complex.log (1 - z) := by
  rw [boundedTurningExtremal_def]

private lemma one_add_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre := abs_le.mp (abs_re_le_norm z)
  have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [add_re, one_re]
  linarith

private lemma one_sub_mem_slitPlane_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre := abs_le.mp (abs_re_le_norm z)
  have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]
  linarith

/-- Derivative of `Papers.arxiv_2506_16212.boundedTurningExtremal` on `Metric.ball (0 : ℂ) 1`:
`deriv boundedTurningExtremal z = (1 + z ^ 2) / (1 - z ^ 2)`. -/
theorem hasDerivAt_boundedTurningExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt boundedTurningExtremal ((1 + z ^ 2) / (1 - z ^ 2)) z := by
  rw [boundedTurningExtremal_def]
  have hadd_slit : 1 + z ∈ Complex.slitPlane := one_add_mem_slitPlane_of_mem_ball hz
  have hsub_slit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_ball hz
  have h1p : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id' z).const_add 1
  have h1m : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hlogp : HasDerivAt (fun w ↦ Complex.log (1 + w)) ((1 + z)⁻¹ * 1) z :=
    (Complex.hasDerivAt_log hadd_slit).comp z h1p
  have hlogm : HasDerivAt (fun w ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hsub_slit).comp z h1m
  have hd := (((hasDerivAt_id' z).neg).add hlogp).sub hlogm
  refine hd.congr_deriv ?_
  have hpne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hadd_slit
  have hmne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hsub_slit
  have hsq : 1 - z ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero hmne hpne
  field_simp [hpne, hmne, hsq]
  ring

/-- `Papers.arxiv_2506_16212.boundedTurningExtremal` belongs to
`Complex.IsNoshiroWarschawski` ($\mathcal{R}$). -/
theorem isNoshiroWarschawski_boundedTurningExtremal :
    IsNoshiroWarschawski boundedTurningExtremal := by
  have hdiff : DifferentiableOn ℂ boundedTurningExtremal (Metric.ball 0 1) :=
    fun _ hz ↦ (hasDerivAt_boundedTurningExtremal hz).differentiableAt.differentiableWithinAt
  have h0 : boundedTurningExtremal 0 = 0 := by simp
  have hd0 : deriv boundedTurningExtremal 0 = 1 := by
    simpa using (hasDerivAt_boundedTurningExtremal (mem_ball_self one_pos)).deriv
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  have hcar : IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 2) / (1 - z ^ 2)) := by
    have hfun : (fun z : ℂ ↦ (1 + z ^ 2) / (1 - z ^ 2)) =
        fun z ↦ cayleyCaratheodoryKernel (z ^ 2) := by
      ext z; simp [cayleyCaratheodoryKernel_apply]
    rw [hfun]
    exact isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo (differentiableOn_id.pow 2) hmaps,
        by simp⟩
  rw [isNoshiroWarschawski_iff_deriv_re_pos]
  refine ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩, fun z hz ↦ ?_⟩
  rw [(hasDerivAt_boundedTurningExtremal hz).deriv]
  exact hcar.re_pos hz

private noncomputable def btExtremalCoeff : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Odd (n + 2) then 2 / (((n + 2 : ℕ) : ℂ)) else 0

private lemma hasSum_boundedTurningExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ btExtremalCoeff n * z ^ n) (boundedTurningExtremal z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hneg1 : ‖-z‖ < 1 := by simpa using hz1
  have h1 := Complex.hasSum_taylorSeries_neg_log hz1
  have h2 := Complex.hasSum_taylorSeries_neg_log hneg1
  rw [sub_neg_eq_add] at h2
  have hdiff := (h1.sub h2).add (hasSum_ite_eq 1 (-z))
  have hval : (-Complex.log (1 - z) - -Complex.log (1 + z)) + (-z) =
      boundedTurningExtremal z := by
    rw [boundedTurningExtremal_apply]
    ring
  rw [hval] at hdiff
  refine hdiff.congr_fun fun n ↦ ?_
  rcases n with _ | _ | k
  · simp [btExtremalCoeff]
  · simp [btExtremalCoeff]
  · have hne : k + 2 ≠ 1 := by omega
    simp only [btExtremalCoeff, hne, ↓reduceIte, add_zero]
    rcases Nat.even_or_odd (k + 2) with hev | hodd
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte, zero_mul]
      have hev_neg : (-z) ^ (k + 2) = z ^ (k + 2) := hev.neg_pow z
      rw [hev_neg, sub_self]
    · simp only [hodd, ↓reduceIte]
      have hodd_neg : (-z) ^ (k + 2) = -(z ^ (k + 2)) := hodd.neg_pow z
      change 2 / ((k + 2 : ℕ) : ℂ) * z ^ (k + 2) =
        z ^ (k + 2) / ((k + 2 : ℕ) : ℂ) - (-z) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)
      rw [hodd_neg, neg_div, sub_neg_eq_add]
      ring

/-- Sharpness witness for `Complex.IsNoshiroWarschawski`:
`Papers.arxiv_2506_16212.boundedTurningExtremal` attains
`‖taylorHankelDet (localInvZero boundedTurningExtremal) 3 1‖ = 44 / 135`. -/
theorem norm_taylorHankelDet_localInvZero_boundedTurningExtremal :
    ‖taylorHankelDet (localInvZero boundedTurningExtremal) 3 1‖ = 44 / 135 := by
  have hfA := (isNoshiroWarschawski_iff.mp isNoshiroWarschawski_boundedTurningExtremal).1
  have ha2 : taylorCoeffZero boundedTurningExtremal 2 = 0 := by
    simpa [btExtremalCoeff, show ¬ Odd 2 by decide] using
      taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_boundedTurningExtremal hz) 2
  have ha3 : taylorCoeffZero boundedTurningExtremal 3 = 2 / 3 := by
    have h := taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_boundedTurningExtremal hz) 3
    simpa [btExtremalCoeff, show Odd 3 by decide] using h
  have ha4 : taylorCoeffZero boundedTurningExtremal 4 = 0 := by
    have h := taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_boundedTurningExtremal hz) 4
    simpa [btExtremalCoeff, show ¬ Odd 4 by decide] using h
  have ha5 : taylorCoeffZero boundedTurningExtremal 5 = 2 / 5 := by
    have h := taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_boundedTurningExtremal hz) 5
    simpa [btExtremalCoeff, show Odd 5 by decide] using h
  have hdet : taylorHankelDet (localInvZero boundedTurningExtremal) 3 1 = -(44 / 135) := by
    rw [hfA.taylorHankelDet_localInvZero_three_one, hfA.invTaylorCoeff_two,
      hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four, hfA.invTaylorCoeff_five,
      ha2, ha3, ha4, ha5]
    norm_num
  rw [hdet, norm_neg, show ((44 : ℂ) / 135) = (((44 / 135 : ℝ) : ℂ)) by push_cast; rfl,
    norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 44 / 135)]

/-- Global-inverse sharpness witness for `Complex.IsNoshiroWarschawski`. -/
theorem norm_taylorHankelDet_invFunOn_boundedTurningExtremal :
    ‖taylorHankelDet (Function.invFunOn boundedTurningExtremal (Metric.ball 0 1)) 3 1‖ =
      44 / 135 := by
  rw [isNoshiroWarschawski_boundedTurningExtremal.isSchlicht.taylorHankelDet_invFunOn_three_one]
  exact norm_taylorHankelDet_localInvZero_boundedTurningExtremal

/-- Refutation of the Gelova–Tuneski conjecture `|H₃(1)(f⁻¹)| ≤ 1 / 4` on
`Complex.IsNoshiroWarschawski`: `boundedTurningExtremal` attains `44 / 135 > 1 / 4`. -/
theorem exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_localInvZero :
    ∃ f : ℂ → ℂ, IsNoshiroWarschawski f ∧
      (1 / 4 : ℝ) < ‖taylorHankelDet (localInvZero f) 3 1‖ := by
  refine ⟨boundedTurningExtremal, isNoshiroWarschawski_boundedTurningExtremal, ?_⟩
  rw [norm_taylorHankelDet_localInvZero_boundedTurningExtremal]
  norm_num

/-- Global-inverse refutation of the Gelova–Tuneski conjecture `|H₃(1)(f⁻¹)| ≤ 1 / 4` on
`Complex.IsNoshiroWarschawski`. -/
theorem exists_isNoshiroWarschawski_quarter_lt_norm_taylorHankelDet_invFunOn :
    ∃ f : ℂ → ℂ, IsNoshiroWarschawski f ∧
      (1 / 4 : ℝ) < ‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ := by
  refine ⟨boundedTurningExtremal, isNoshiroWarschawski_boundedTurningExtremal, ?_⟩
  rw [norm_taylorHankelDet_invFunOn_boundedTurningExtremal]
  norm_num

end BoundedTurningExtremal

end Papers.arxiv_2506_16212
