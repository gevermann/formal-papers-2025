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

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Papers.arxiv_2506_16212.PolynomialBounds

/-!
# Sharp Third Hankel Determinant for Inverse Coefficients of Chichra's Class $\mathcal{R}_1$

Formalizes Theorem 2.2 of Raza–Tuneski (`arXiv:2506.16212v1`) for Chichra's bounded turning
derivative class `Complex.IsChichraBoundedTurning` ($\mathcal{R}_1$), establishing the sharp
upper bound `‖Complex.taylorHankelDet (Complex.localInvZero f) 3 1‖ ≤ 1 / 64` and its attainment
by the extremal function `Papers.arxiv_2506_16212.chichraExtremal` satisfying
`(z f_*'(z))' = (1 + z^3) / (1 - z^3)`.

## Main declarations

- `Papers.arxiv_2506_16212.chichra_hankelDet_repr`: exact fourth-order Carathéodory
  parameterization of `74649600 * Complex.taylorHankelDet (Complex.localInvZero f) 3 1` for
  `f ∈ Complex.IsChichraBoundedTurning`.
- `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_le_of_isChichraBoundedTurning`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_le_of_isChichraBoundedTurning`:
  Theorem 2.2 sharp bound `‖H₃(1)(f⁻¹)‖ ≤ 1 / 64` for `f ∈ Complex.IsChichraBoundedTurning`.
- `Papers.arxiv_2506_16212.chichraExtremal`,
  `Papers.arxiv_2506_16212.isChichraBoundedTurning_chichraExtremal`,
  `Papers.arxiv_2506_16212.hasDerivAt_mul_deriv_chichraExtremal`,
  `Papers.arxiv_2506_16212.deriv_mul_deriv_chichraExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_chichraExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_chichraExtremal`: extremal function
  $f_\ast \in \mathcal{R}_1$ solving `(z f_*'(z))' = (1 + z^3) / (1 - z^3)` on
  `Metric.ball (0 : ℂ) 1` and attaining `1 / 64`.

## Source correspondence

In `H31_inverse_bounded_turning.tex` (`arXiv:2506.16212v1`):

- Theorem 2.2:
  `Papers.arxiv_2506_16212.chichra_hankelDet_repr`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_le_of_isChichraBoundedTurning`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_le_of_isChichraBoundedTurning`,
  `Papers.arxiv_2506_16212.chichraExtremal`, `Papers.arxiv_2506_16212.chichraExtremal_spec`,
  `Papers.arxiv_2506_16212.isChichraBoundedTurning_chichraExtremal`,
  `Papers.arxiv_2506_16212.hasDerivAt_mul_deriv_chichraExtremal`,
  `Papers.arxiv_2506_16212.deriv_mul_deriv_chichraExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_localInvZero_chichraExtremal`,
  `Papers.arxiv_2506_16212.norm_taylorHankelDet_invFunOn_chichraExtremal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16212

open Complex Filter Metric Set Topology

/-! ### Exact representation and sharp bound on $\mathcal{R}_1$ -/

section ChichraBound

private lemma chichra_norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- Exact Carathéodory representation of `74649600 * H₃(1)(f⁻¹)` for
`f ∈ IsChichraBoundedTurning`. -/
theorem chichra_hankelDet_repr {f : ℂ → ℂ} (hf : IsChichraBoundedTurning f) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      74649600 * taylorHankelDet (localInvZero f) 3 1 =
        -(76288 * t₁ ^ 6) +
          64 * t₂ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
            (-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
              4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2 +
              2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3) -
          10368 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
              2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 57 * t₁ ^ 3) * t₃ -
          5184 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((31 * ‖t₂‖ ^ 2 + 225 : ℝ) : ℂ) -
              32 * t₁ ^ 2 * starRingEnd ℂ t₂) * t₃ ^ 2 +
          165888 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) *
            (8 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ - t₁ ^ 2) * t₄ := by
  obtain ⟨hfA, hp⟩ := isChichraBoundedTurning_iff_isNormalizedCaratheodory.mp hf
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have ha2 : taylorCoeffZero f 2 =
      taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) 1 / 4 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 1]; norm_num
  have ha3 : taylorCoeffZero f 3 =
      taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) 2 / 9 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 2]; norm_num
  have ha4 : taylorCoeffZero f 4 =
      taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) 3 / 16 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 3]; norm_num
  have ha5 : taylorCoeffZero f 5 =
      taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) 4 / 25 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 4]; norm_num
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

private lemma chichra_bound_quadratic_v {A B K M P_norm Q_norm P_ub Q_ub v cap : ℝ}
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

private lemma norm_chichra_t1_poly_le {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    ‖-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2 +
        2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ ≤
      1740 * ‖t₁‖ ^ 4 + 6 * ‖t₁‖ ^ 2 * (2986 - 1447 * ‖t₁‖ ^ 2) * ‖t₂‖ +
        4 * (1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216) * ‖t₂‖ ^ 2 +
        2511 * ‖t₁‖ ^ 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ ^ 3 := by
  have hs0 : 0 ≤ ‖t₁‖ := norm_nonneg t₁
  have h1s : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith
  have h2986 : 0 ≤ 2986 - 1447 * ‖t₁‖ ^ 2 := by nlinarith
  have h1621 : 0 ≤ 1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 := by
    nlinarith [sq_nonneg (3242 * ‖t₁‖ ^ 2 - 2189)]
  have htri :
      ‖-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
          4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2 +
          2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ ≤
        ‖-1740 * t₁ ^ 4‖ + ‖6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ +
          ‖4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2‖ +
          ‖2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3‖ := by
    have h1 := norm_add_le (-1740 * t₁ ^ 4)
      (6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
    have h2 := norm_sub_le (-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
      (4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2)
    have h3 := norm_add_le
      (-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((1621 * ‖t₁‖ ^ 4 - 2189 * ‖t₁‖ ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2)
      (2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ^ 3)
    linarith
  refine htri.trans_eq ?_
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_conj,
    show (1740 : ℂ) = ((1740 : ℝ) : ℂ) by norm_num,
    show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    show (2511 : ℂ) = ((2511 : ℝ) : ℂ) by norm_num,
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1740),
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2511),
    chichra_norm_ofReal_of_nonneg h1s, chichra_norm_ofReal_of_nonneg h2986,
    chichra_norm_ofReal_of_nonneg h1621]

private lemma norm_chichra_t3_lin_le {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    ‖31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 57 * t₁ ^ 3‖ ≤
      31 * (1 - ‖t₁‖ ^ 2) * ‖t₁‖ * ‖t₂‖ ^ 2 + 2 * (3 + 13 * ‖t₁‖ ^ 2) * ‖t₁‖ * ‖t₂‖ +
        57 * ‖t₁‖ ^ 3 := by
  have hs0 : 0 ≤ ‖t₁‖ := norm_nonneg t₁
  have h1s : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith
  have h3s : 0 ≤ 3 + 13 * ‖t₁‖ ^ 2 := by positivity
  have htri :
      ‖31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
          2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 57 * t₁ ^ 3‖ ≤
        ‖31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2‖ +
          ‖2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ + ‖57 * t₁ ^ 3‖ := by
    have h1 := norm_sub_le (31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2)
      (2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂)
    have h2 := norm_add_le
      (31 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + 13 * ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂)
      (57 * t₁ ^ 3)
    linarith
  refine htri.trans_eq ?_
  simp only [norm_mul, norm_pow, Complex.norm_conj,
    show (31 : ℂ) = ((31 : ℝ) : ℂ) by norm_num,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    show (57 : ℂ) = ((57 : ℝ) : ℂ) by norm_num,
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 31),
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 57),
    chichra_norm_ofReal_of_nonneg h1s, chichra_norm_ofReal_of_nonneg h3s]

/-- Every function `f` in Chichra's bounded turning derivative class
`Complex.IsChichraBoundedTurning` satisfies `‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 64`. -/
theorem norm_taylorHankelDet_localInvZero_le_of_isChichraBoundedTurning {f : ℂ → ℂ}
    (hf : IsChichraBoundedTurning f) : ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 64 := by
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hrep⟩ := chichra_hankelDet_repr hf
  set s : ℝ := ‖t₁‖
  set u : ℝ := ‖t₂‖
  set v : ℝ := ‖t₃‖
  have hs0 : 0 ≤ s := norm_nonneg t₁
  have hu0 : 0 ≤ u := norm_nonneg t₂
  have hv0 : 0 ≤ v := norm_nonneg t₃
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith
  let P : ℂ := ((1 - s ^ 2 : ℝ) : ℂ) * ((31 * u ^ 2 + 225 : ℝ) : ℂ) -
    32 * t₁ ^ 2 * starRingEnd ℂ t₂
  let Q : ℂ := 8 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂ - t₁ ^ 2
  have hP_le : ‖P‖ ≤ (1 - s ^ 2) * (31 * u ^ 2 + 225) + 32 * s ^ 2 * u := by
    have hsub := norm_sub_le (((1 - s ^ 2 : ℝ) : ℂ) * ((31 * u ^ 2 + 225 : ℝ) : ℂ))
      (32 * t₁ ^ 2 * starRingEnd ℂ t₂)
    refine hsub.trans_eq ?_
    simp only [norm_mul, norm_pow, Complex.norm_conj,
      show (32 : ℂ) = ((32 : ℝ) : ℂ) by norm_num,
      chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 32),
      chichra_norm_ofReal_of_nonneg h1s,
      chichra_norm_ofReal_of_nonneg (by positivity : 0 ≤ 31 * u ^ 2 + 225)]
    ring
  have hQ_le : ‖Q‖ ≤ 8 * (1 - s ^ 2) * u + s ^ 2 := by
    have hsub := norm_sub_le (8 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂) (t₁ ^ 2)
    refine hsub.trans_eq ?_
    simp only [norm_mul, norm_pow, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
      chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      chichra_norm_ofReal_of_nonneg h1s]
    dsimp only [s, u]
  have hpoly_bound : ‖74649600 * taylorHankelDet (localInvZero f) 3 1‖ ≤ 1166400 := by
    rw [hrep]
    let T₀ : ℂ := -(76288 * t₁ ^ 6)
    let T₁ : ℂ := 64 * t₂ * ((1 - s ^ 2 : ℝ) : ℂ) *
      (-1740 * t₁ ^ 4 + 6 * t₁ ^ 2 * ((2986 - 1447 * s ^ 2 : ℝ) : ℂ) * t₂ -
        4 * ((1621 * s ^ 4 - 2189 * s ^ 2 + 1216 : ℝ) : ℂ) * t₂ ^ 2 +
        2511 * starRingEnd ℂ t₁ ^ 2 * ((1 - s ^ 2 : ℝ) : ℂ) * t₂ ^ 3)
    let T₂ : ℂ := 10368 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) *
      (31 * ((1 - s ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 -
        2 * ((3 + 13 * s ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 57 * t₁ ^ 3) * t₃
    let T₃ : ℂ := 5184 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * P * t₃ ^ 2
    let T₄ : ℂ := 165888 * ((1 - s ^ 2 : ℝ) : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) *
      ((1 - v ^ 2 : ℝ) : ℂ) * Q * t₄
    have htri : ‖T₀ + T₁ - T₂ - T₃ + T₄‖ ≤ ‖T₀‖ + ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ := by
      have h1 := norm_add_le T₀ T₁
      have h2 := norm_sub_le (T₀ + T₁) T₂
      have h3 := norm_sub_le (T₀ + T₁ - T₂) T₃
      have h4 := norm_add_le (T₀ + T₁ - T₂ - T₃) T₄
      linarith
    have hT0 : ‖T₀‖ = 76288 * s ^ 6 := by
      simp [T₀, norm_neg, norm_pow, s]
    have hT1 : ‖T₁‖ ≤ 64 * u * (1 - s ^ 2) *
        (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
          4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
          2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) := by
      dsimp only [T₁]
      rw [norm_mul, norm_mul, norm_mul,
        show ‖(64 : ℂ)‖ = 64 by norm_num, chichra_norm_ofReal_of_nonneg h1s]
      exact mul_le_mul_of_nonneg_left (norm_chichra_t1_poly_le ht₁) (by positivity)
    have hT2 : ‖T₂‖ ≤ 10368 * (1 - s ^ 2) * (1 - u ^ 2) *
        (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) * v := by
      dsimp only [T₂]
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖(10368 : ℂ)‖ = 10368 by norm_num,
        chichra_norm_ofReal_of_nonneg h1s, chichra_norm_ofReal_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_chichra_t3_lin_le ht₁)
          (by positivity : 0 ≤ 10368 * (1 - s ^ 2) * (1 - u ^ 2)))
        hv0
    have hT3 : ‖T₃‖ = 5184 * (1 - s ^ 2) * (1 - u ^ 2) * ‖P‖ * v ^ 2 := by
      dsimp only [T₃]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        show ‖(5184 : ℂ)‖ = 5184 by norm_num,
        chichra_norm_ofReal_of_nonneg h1s, chichra_norm_ofReal_of_nonneg h1u]
    have hT4 : ‖T₄‖ ≤ (5184 * (1 - s ^ 2) * (1 - u ^ 2) * 32) * (1 - v ^ 2) * ‖Q‖ := by
      dsimp only [T₄]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖(165888 : ℂ)‖ = 165888 by norm_num,
        chichra_norm_ofReal_of_nonneg h1s, chichra_norm_ofReal_of_nonneg h1u,
        chichra_norm_ofReal_of_nonneg h1v]
      have hq : 165888 * (1 - s ^ 2) * (1 - u ^ 2) * (1 - v ^ 2) * ‖Q‖ * ‖t₄‖ ≤
          165888 * (1 - s ^ 2) * (1 - u ^ 2) * (1 - v ^ 2) * ‖Q‖ * 1 :=
        mul_le_mul_of_nonneg_left ht₄ (by positivity)
      linarith
    have hquad :
        76288 * s ^ 6 + 64 * u * (1 - s ^ 2) *
          (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
            4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
            2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
          10368 * (1 - s ^ 2) * (1 - u ^ 2) *
            (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) * v +
          5184 * (1 - s ^ 2) * (1 - u ^ 2) * ‖P‖ * v ^ 2 +
          (5184 * (1 - s ^ 2) * (1 - u ^ 2) * 32) * (1 - v ^ 2) * ‖Q‖ ≤
        1166400 := by
      refine chichra_bound_quadratic_v hv0 ht₃
        (by positivity : 0 ≤ 10368 * (1 - s ^ 2) * (1 - u ^ 2) *
          (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3))
        (by positivity : 0 ≤ 5184 * (1 - s ^ 2) * (1 - u ^ 2)) (by norm_num : (0 : ℝ) ≤ 32)
        hP_le hQ_le ?_ ?_
      · rw [show 76288 * s ^ 6 + 64 * u * (1 - s ^ 2) *
            (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
              4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
              2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
            10368 * (1 - s ^ 2) * (1 - u ^ 2) *
              (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
            5184 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (31 * u ^ 2 + 225) + 32 * s ^ 2 * u) =
            chichraPoly s u by
          rw [chichraPoly_def]]
        exact chichraPoly_le hs0 ht₁ hu0 ht₂
      · rw [show 76288 * s ^ 6 + 64 * u * (1 - s ^ 2) *
            (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
              4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
              2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
            10368 * (1 - s ^ 2) * (1 - u ^ 2) *
              (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
            5184 * (1 - s ^ 2) * (1 - u ^ 2) * (32 * (8 * (1 - s ^ 2) * u + s ^ 2)) =
            chichraPolyAlt s u by
          rw [chichraPolyAlt_def]; ring]
        exact chichraPolyAlt_le hs0 ht₁ hu0 ht₂
    change ‖T₀ + T₁ - T₂ - T₃ + T₄‖ ≤ 1166400
    linarith
  rw [norm_mul, show ‖(74649600 : ℂ)‖ = 74649600 by norm_num] at hpoly_bound
  linarith

/-- Global-inverse version of the sharp third Hankel bound for
`f ∈ Complex.IsChichraBoundedTurning`. -/
theorem norm_taylorHankelDet_invFunOn_le_of_isChichraBoundedTurning {f : ℂ → ℂ}
    (hf : IsChichraBoundedTurning f) :
    ‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 1 / 64 := by
  rw [hf.isSchlicht.taylorHankelDet_invFunOn_three_one]
  exact norm_taylorHankelDet_localInvZero_le_of_isChichraBoundedTurning hf

end ChichraBound

/-! ### Extremal function solving $(z f_\ast'(z))' = (1 + z^3) / (1 - z^3)$ -/

section ChichraExtremal

private lemma exists_chichraExtremal :
    ∃ f : ℂ → ℂ, IsChichraBoundedTurning f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z + z * deriv (deriv f) z = (1 + z ^ 3) / (1 - z ^ 3) := by
  let p₀ : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
  have hp₀ : IsNormalizedCaratheodory p₀ := isNormalizedCaratheodory_cayleyKernel_cube
  have hp₀_diff : DifferentiableOn ℂ p₀ (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp₀).1).1
  obtain ⟨G₀₀, hG₀₀⟩ := hp₀_diff.isExactOn_ball
  let G₀ : ℂ → ℂ := fun z ↦ G₀₀ z - G₀₀ 0
  have hG₀_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G₀ (p₀ z) z :=
    fun z hz ↦ (hG₀₀ z hz).sub_const (G₀₀ 0)
  have hG₀_diff : DifferentiableOn ℂ G₀ (Metric.ball 0 1) :=
    fun z hz ↦ (hG₀_deriv z hz).differentiableAt.differentiableWithinAt
  let q₀ : ℂ → ℂ := dslope G₀ 0
  have hq₀_diff : DifferentiableOn ℂ q₀ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hG₀_diff
  obtain ⟨F₀₀, hF₀₀⟩ := hq₀_diff.isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ F₀₀ z - F₀₀ 0
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (q₀ z) z :=
    fun z hz ↦ (hF₀₀ z hz).sub_const (F₀₀ 0)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt
  have hq₀_0 : q₀ 0 = 1 := by
    dsimp only [q₀]
    rw [dslope_same, (hG₀_deriv 0 (mem_ball_self one_pos)).deriv]
    simp [p₀]
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨hf_diff, sub_self _, by rw [(hf_deriv 0 (mem_ball_self one_pos)).deriv, hq₀_0]⟩
  have hmul_eq : Set.EqOn (fun z ↦ z * deriv f z) G₀ (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only
    rw [(hf_deriv z hz).deriv]
    have hs := sub_smul_dslope G₀ 0 z
    rw [sub_zero, smul_eq_mul, show G₀ 0 = 0 from sub_self _, sub_zero] at hs
    exact hs
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + z * deriv (deriv f) z = p₀ z := by
    intro z hz
    have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf_diff.deriv isOpen_ball
    have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_mul : HasDerivAt (fun w ↦ w * deriv f w) (deriv f z + z * deriv (deriv f) z) z := by
      simpa [one_mul] using (hasDerivAt_id' z).fun_mul hfd2
    have hev : (fun w ↦ w * deriv f w) =ᶠ[𝓝 z] G₀ :=
      hmul_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [← hd_mul.deriv, hev.deriv_eq, (hG₀_deriv z hz).deriv]
  refine ⟨f, isChichraBoundedTurning_iff_isNormalizedCaratheodory.mpr ⟨hf_norm, ?_⟩, hode⟩
  have hp₀_car := isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp₀).1
  have hp₀' : IsNormalizedCaratheodory (fun z ↦ deriv f z + z * deriv (deriv f) z) :=
    isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr
        ⟨hp₀_car.1.congr fun z hz ↦ hode z hz,
          fun z hz ↦ by rw [hode z hz]; exact hp₀_car.2 z hz⟩,
        by
          have h0 := hode 0 (mem_ball_self one_pos)
          simpa [p₀] using h0⟩
  exact hp₀'

/-- Extremal function $f_\ast \in \mathcal{R}_1$ solving $(z f_\ast'(z))' = (1 + z^3)/(1 - z^3)$
on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def chichraExtremal : ℂ → ℂ :=
  Classical.choose exists_chichraExtremal

/-- Specification of `Papers.arxiv_2506_16212.chichraExtremal`: it belongs to
`Complex.IsChichraBoundedTurning` and satisfies
`deriv chichraExtremal z + z * deriv (deriv chichraExtremal) z = (1 + z^3)/(1 - z^3)`
on `Metric.ball (0 : ℂ) 1`. -/
theorem chichraExtremal_spec :
    IsChichraBoundedTurning chichraExtremal ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv chichraExtremal z + z * deriv (deriv chichraExtremal) z =
          (1 + z ^ 3) / (1 - z ^ 3) :=
  Classical.choose_spec exists_chichraExtremal

/-- `Papers.arxiv_2506_16212.chichraExtremal` belongs to
`Complex.IsChichraBoundedTurning` ($\mathcal{R}_1$). -/
theorem isChichraBoundedTurning_chichraExtremal :
    IsChichraBoundedTurning chichraExtremal :=
  chichraExtremal_spec.1

/-- Literal ODE form $(z f_\ast'(z))' = (1 + z^3) / (1 - z^3)$ for
`Papers.arxiv_2506_16212.chichraExtremal` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_mul_deriv_chichraExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ w * deriv chichraExtremal w) ((1 + z ^ 3) / (1 - z ^ 3)) z := by
  have hdiff : DifferentiableOn ℂ chichraExtremal (Metric.ball 0 1) :=
    (isNormalizedAnalytic_iff.mp isChichraBoundedTurning_chichraExtremal.isNormalizedAnalytic).1
  have hfd2 : HasDerivAt (deriv chichraExtremal) (deriv (deriv chichraExtremal) z) z :=
    ((hdiff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rw [← chichraExtremal_spec.2 z hz]
  simpa [one_mul] using (hasDerivAt_id' z).fun_mul hfd2

/-- Derivative equality $(z f_\ast'(z))' = (1 + z^3) / (1 - z^3)$ for
`Papers.arxiv_2506_16212.chichraExtremal` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_mul_deriv_chichraExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w ↦ w * deriv chichraExtremal w) z = (1 + z ^ 3) / (1 - z ^ 3) :=
  (hasDerivAt_mul_deriv_chichraExtremal hz).deriv

/-- Sharpness witness for `Complex.IsChichraBoundedTurning`:
`Papers.arxiv_2506_16212.chichraExtremal` attains
`‖taylorHankelDet (localInvZero chichraExtremal) 3 1‖ = 1 / 64`. -/
theorem norm_taylorHankelDet_localInvZero_chichraExtremal :
    ‖taylorHankelDet (localInvZero chichraExtremal) 3 1‖ = 1 / 64 := by
  have hspec := chichraExtremal_spec
  have hfA := hspec.1.isNormalizedAnalytic
  let p₀ : ℂ → ℂ := fun z ↦ (1 + z ^ 3) / (1 - z ^ 3)
  have hev : (fun z ↦ deriv chichraExtremal z + z * deriv (deriv chichraExtremal) z) =ᶠ[𝓝 0]
      p₀ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact hspec.2 z hz
  have htc_eq : ∀ n : ℕ,
      taylorCoeffZero (fun z ↦ deriv chichraExtremal z + z * deriv (deriv chichraExtremal) z) n =
        taylorCoeffZero p₀ n := fun n ↦ by
    simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq n]
  have hp₀_an : AnalyticAt ℂ p₀ 0 :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyKernel_cube).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 3) 0 := by fun_prop
  have hev_p₀ : (fun z : ℂ ↦ (1 - z ^ 3) * p₀ z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hne : 1 - z ^ 3 ≠ 0 := by
      have hnorm : ‖z ^ 3‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
      exact (isUnit_one_sub_of_norm_lt_one hnorm).ne_zero
    dsimp only [p₀]
    exact mul_div_cancel₀ _ hne
  have hp₀_rec : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero p₀ n =
        taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) n -
          ∑ k ∈ Finset.Ico 1 (n + 1),
            taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) k * taylorCoeffZero p₀ (n - k) :=
    fun n _ ↦ taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hp₀_an (by simp) hev_p₀ n
  have hp0 : taylorCoeffZero p₀ 0 = 1 := by simp [taylorCoeffZero_zero, p₀]
  have hN1 : taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) 1 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 1), iteratedDeriv_pow]
    simp
  have hN2 : taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) 2 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_pow]
    simp
  have hN3 : taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) 3 = 1 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 3),
      iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial]
  have hN4 : taylorCoeffZero (fun z : ℂ ↦ 1 + z ^ 3) 4 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const_add (by decide : 0 < 4),
      iteratedDeriv_fun_pow_zero]
    simp
  have hD1 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) 1 = 0 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 1), iteratedDeriv_fun_neg, iteratedDeriv_pow]
    simp
  have hD2 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) 2 = 0 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_fun_neg, iteratedDeriv_pow]
    simp
  have hD3 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) 3 = -1 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 3), iteratedDeriv_fun_neg,
      iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial]
  have hD4 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 3) 4 = 0 := by
    simp only [taylorCoeffZero_def, sub_eq_add_neg]
    rw [iteratedDeriv_const_add (by decide : 0 < 4), iteratedDeriv_fun_neg,
      iteratedDeriv_fun_pow_zero]
    simp
  have hp1 : taylorCoeffZero p₀ 1 = 0 := by
    have hr := hp₀_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hN1, hD1, zero_mul, sub_zero] at hr
    exact hr
  have hp2 : taylorCoeffZero p₀ 2 = 0 := by
    have hr := hp₀_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hN2, hD1, hD2, zero_mul,
      add_zero, sub_zero] at hr
    exact hr
  have hp3 : taylorCoeffZero p₀ 3 = 2 := by
    have hr := hp₀_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hN3, hD1, hD2, hD3, hp0, zero_mul, zero_add] at hr
    rw [hr]; ring
  have hp4 : taylorCoeffZero p₀ 4 = 0 := by
    have hr := hp₀_rec 4 (by decide)
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hN4, hD1, hD2, hD3, hD4, hp1,
      zero_mul, mul_zero, add_zero, sub_zero] at hr
    exact hr
  have ha2 : taylorCoeffZero chichraExtremal 2 = 0 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 1, htc_eq 1, hp1]; simp
  have ha3 : taylorCoeffZero chichraExtremal 3 = 0 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 2, htc_eq 2, hp2]; simp
  have ha4 : taylorCoeffZero chichraExtremal 4 = 1 / 8 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 3, htc_eq 3, hp3]; norm_num
  have ha5 : taylorCoeffZero chichraExtremal 5 = 0 := by
    rw [hfA.taylorCoeffZero_succ_eq_deriv_add_mul 4, htc_eq 4, hp4]; simp
  have hdet : taylorHankelDet (localInvZero chichraExtremal) 3 1 = -(1 / 64) := by
    rw [hfA.taylorHankelDet_localInvZero_three_one, hfA.invTaylorCoeff_two,
      hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four, hfA.invTaylorCoeff_five,
      ha2, ha3, ha4, ha5]
    norm_num
  rw [hdet, norm_neg, show ((1 : ℂ) / 64) = (((1 / 64 : ℝ) : ℂ)) by push_cast; rfl,
    chichra_norm_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]

/-- Global-inverse sharpness witness for `Complex.IsChichraBoundedTurning`. -/
theorem norm_taylorHankelDet_invFunOn_chichraExtremal :
    ‖taylorHankelDet (Function.invFunOn chichraExtremal (Metric.ball 0 1)) 3 1‖ = 1 / 64 := by
  rw [isChichraBoundedTurning_chichraExtremal.isSchlicht.taylorHankelDet_invFunOn_three_one]
  exact norm_taylorHankelDet_localInvZero_chichraExtremal

end ChichraExtremal

end Papers.arxiv_2506_16212
