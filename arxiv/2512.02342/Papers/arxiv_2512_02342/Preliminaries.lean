module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Preliminary Inequalities, Bregman Identities, and Uniform Sample-Space Engine

This module establishes the analytical, algebraic, and probabilistic foundations for safeguarded
stochastic Polyak step-size methods in nonsmooth convex finite-sum optimization:

- Measure-theoretic and finite-average positive-part Titu (Sedrakyan) inequalities, together with a
  concrete two-point sharpness counterexample showing that pointwise positivity of the denominator
  cannot be relaxed to positivity of its mean.
- The nonsmooth three-point momentum Bregman identity for Iterate Moving Average (IMA) updates on
  arbitrary real inner product spaces via `Optimization.subgradBregmanDiv`.
- Scalar algebraic identities, positive-part quadratic bounds, and integral/Cesàro Jensen
  inequalities used in the convergence analyses of safeguarded SSM and safeguarded IMA.
- Turnkey integrability and finite-prefix expectation reduction lemmas for functions of independent
  uniformly distributed coordinate draws in `Fin n`, together with a canonical inhabited infinite
  product probability space `(ℕ → Fin n, Papers.arxiv_2512_02342.uniformSampleMeasure n)`.

## Main declarations

- **Positive-part Titu / Sedrakyan inequalities**:
  - `Papers.arxiv_2512_02342.div_integral_posPart_sq_le_integral_div`
  - `Papers.arxiv_2512_02342.div_avg_posPart_sq_le_avg_div`
  - `Papers.arxiv_2512_02342.exists_not_div_avg_posPart_sq_le_of_not_pos`
- **Momentum Bregman identity**:
  - `Papers.arxiv_2512_02342.sub_add_lam_inner_eq_subgradBregmanDiv`
- **Scalar algebraic and Jensen inequalities**:
  - `Papers.arxiv_2512_02342.neg_two_mul_add_sq_eq`
  - `Papers.arxiv_2512_02342.neg_two_posPart_mul_add_posPart_sq_le`
  - `Papers.arxiv_2512_02342.sq_integral_le_integral_sq`
  - `Papers.arxiv_2512_02342.posPart_integral_sq_le_integral_posPart_sq`
  - `Papers.arxiv_2512_02342.sq_avg_fin_le_avg_sq`
  - `Papers.arxiv_2512_02342.avg_range_le_sqrt_avg_sq`
  - `Papers.arxiv_2512_02342.posPart_avg_range_sq_le_avg_posPart_sq`
  - `Papers.arxiv_2512_02342.sqrt_add_le_add_sqrt`
- **Finite-prefix i.i.d. uniform expectation and canonical sample space**:
  - `Papers.arxiv_2512_02342.integrable_comp_finPrefix`
  - `Papers.arxiv_2512_02342.integrable_comp_finPrefix_step`
  - `Papers.arxiv_2512_02342.integral_comp_finPrefix_eq_avg`
  - `Papers.arxiv_2512_02342.integral_comp_finPrefix_step`
  - `Papers.arxiv_2512_02342.uniformSampleMeasure`,
    `Papers.arxiv_2512_02342.uniformSampleMeasure_def`
  - `Papers.arxiv_2512_02342.instIsProbabilityMeasureUniformSampleMeasure`
  - `Papers.arxiv_2512_02342.measurable_sampleCoord`
  - `Papers.arxiv_2512_02342.iIndepFun_sampleCoord`
  - `Papers.arxiv_2512_02342.uniformSampleMeasure_coord_singleton`

## Source correspondence

`main.tex` (`arXiv:2512.02342v3`, 2026-06-02 revision):
- Lemma B.3 (`\label{lem:titu}`, lines 636–642):
  `Papers.arxiv_2512_02342.div_integral_posPart_sq_le_integral_div`,
  `Papers.arxiv_2512_02342.div_avg_posPart_sq_le_avg_div`,
  `Papers.arxiv_2512_02342.exists_not_div_avg_posPart_sq_le_of_not_pos`.
- Lemma B.4 (`\label{lem:bergman}`, lines 644–652):
  `Papers.arxiv_2512_02342.sub_add_lam_inner_eq_subgradBregmanDiv`.
- Proof of Theorem 3.1 (`\label{thm:sgd-M-lip}`, lines 579–628, step `(\star\star)` and Jensen /
  subadditivity steps): `Papers.arxiv_2512_02342.neg_two_mul_add_sq_eq`,
  `Papers.arxiv_2512_02342.sq_integral_le_integral_sq`,
  `Papers.arxiv_2512_02342.sq_avg_fin_le_avg_sq`,
  `Papers.arxiv_2512_02342.avg_range_le_sqrt_avg_sq`,
  `Papers.arxiv_2512_02342.sqrt_add_le_add_sqrt`.
- Proofs of Theorems 3.5 and 3.6 (`\label{thm:ima-M-lip}`,
  lines 654–811, step `(\star)` and positive-part Jensen steps):
  `Papers.arxiv_2512_02342.neg_two_posPart_mul_add_posPart_sq_le`,
  `Papers.arxiv_2512_02342.posPart_integral_sq_le_integral_posPart_sq`,
  `Papers.arxiv_2512_02342.posPart_avg_range_sq_le_avg_posPart_sq`.
- Uniform finite-sum sampling model (`\label{eq:main-problem}`,
  lines 107–128): `Papers.arxiv_2512_02342.integrable_comp_finPrefix`,
  `Papers.arxiv_2512_02342.integrable_comp_finPrefix_step`,
  `Papers.arxiv_2512_02342.integral_comp_finPrefix_eq_avg`,
  `Papers.arxiv_2512_02342.integral_comp_finPrefix_step`,
  `Papers.arxiv_2512_02342.uniformSampleMeasure`,
  `Papers.arxiv_2512_02342.instIsProbabilityMeasureUniformSampleMeasure`,
  `Papers.arxiv_2512_02342.measurable_sampleCoord`,
  `Papers.arxiv_2512_02342.iIndepFun_sampleCoord`,
  `Papers.arxiv_2512_02342.uniformSampleMeasure_coord_singleton`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-! ### Positive-part Titu / Sedrakyan inequalities -/

/-- Measure-theoretic positive-part Titu (Sedrakyan) inequality on a probability space: for
integrable real random variables `X` and `Y` with `0 < Y` almost everywhere and integrable ratio
`ω ↦ max (X ω) 0 ^ 2 / Y ω`, `max (𝔼[X]) 0 ^ 2 / 𝔼[Y] ≤ 𝔼[max X 0 ^ 2 / Y]`. -/
theorem div_integral_posPart_sq_le_integral_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ)
    (hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hXY : MeasureTheory.Integrable (fun ω ↦ max (X ω) 0 ^ 2 / Y ω) μ) :
    max (∫ ω, X ω ∂μ) 0 ^ 2 / (∫ ω, Y ω ∂μ) ≤ ∫ ω, max (X ω) 0 ^ 2 / Y ω ∂μ := by
  have hY_nonneg : 0 ≤ᵐ[μ] Y := hY_pos.mono fun _ h ↦ h.le
  have hEY_pos : 0 < ∫ ω, Y ω ∂μ := by
    refine (integral_nonneg_of_ae hY_nonneg).lt_of_ne' fun h0 ↦ ?_
    have hY0 : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nonneg hY).mp h0
    obtain ⟨_, hpos, hzero⟩ := (hY_pos.and hY0).exists
    exact hpos.ne' hzero
  let U : Ω → ℝ := fun ω ↦ max (X ω) 0
  have hU : Integrable U μ := hX.sup (integrable_const 0)
  have hEX_le_EU : max (∫ ω, X ω ∂μ) 0 ≤ ∫ ω, U ω ∂μ :=
    max_le (integral_mono hX hU fun _ ↦ le_max_left _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)
  have hsq_le : max (∫ ω, X ω ∂μ) 0 ^ 2 ≤ (∫ ω, U ω ∂μ) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hEX_le_EU 2
  set c : ℝ := (∫ ω, U ω ∂μ) / (∫ ω, Y ω ∂μ)
  have hlin_int : Integrable (fun ω ↦ 2 * c * U ω - c ^ 2 * Y ω) μ :=
    (hU.const_mul (2 * c)).sub (hY.const_mul (c ^ 2))
  have hpw : (fun ω ↦ 2 * c * U ω - c ^ 2 * Y ω) ≤ᵐ[μ] fun ω ↦ U ω ^ 2 / Y ω := by
    filter_upwards [hY_pos] with ω hYω
    have hsq : 0 ≤ (U ω - c * Y ω) ^ 2 / Y ω := div_nonneg (sq_nonneg _) hYω.le
    have hid : U ω ^ 2 / Y ω - (2 * c * U ω - c ^ 2 * Y ω) = (U ω - c * Y ω) ^ 2 / Y ω := by
      have hYne : Y ω ≠ 0 := hYω.ne'
      field_simp
      ring
    linarith
  have hint_le := integral_mono_ae hlin_int hXY hpw
  rw [integral_sub (hU.const_mul _) (hY.const_mul _), integral_const_mul,
    integral_const_mul] at hint_le
  have hval :
      2 * c * (∫ ω, U ω ∂μ) - c ^ 2 * (∫ ω, Y ω ∂μ) = (∫ ω, U ω ∂μ) ^ 2 / (∫ ω, Y ω ∂μ) := by
    have hEY_ne : ∫ ω, Y ω ∂μ ≠ 0 := hEY_pos.ne'
    simp only [c]
    field_simp
    ring
  calc
    max (∫ ω, X ω ∂μ) 0 ^ 2 / (∫ ω, Y ω ∂μ)
        ≤ (∫ ω, U ω ∂μ) ^ 2 / (∫ ω, Y ω ∂μ) := div_le_div_of_nonneg_right hsq_le hEY_pos.le
    _ = 2 * c * (∫ ω, U ω ∂μ) - c ^ 2 * (∫ ω, Y ω ∂μ) := hval.symm
    _ ≤ ∫ ω, max (X ω) 0 ^ 2 / Y ω ∂μ := hint_le

/-- Finite-average positive-part Titu (Sedrakyan) inequality over `Fin n` (`[NeZero n]`): when
`0 < Y i` for every `i`, the ratio of the squared positive part of the average of `X` to the
average of `Y` is at most the average of `max (X i) 0 ^ 2 / Y i`. -/
theorem div_avg_posPart_sq_le_avg_div {n : ℕ} [NeZero n] {X Y : Fin n → ℝ}
    (hY_pos : ∀ i, 0 < Y i) :
    max ((∑ i : Fin n, X i) / n) 0 ^ 2 / ((∑ i : Fin n, Y i) / n) ≤
      (∑ i : Fin n, max (X i) 0 ^ 2 / Y i) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hY_sum_pos : 0 < ∑ i : Fin n, Y i :=
    Finset.sum_pos (fun i _ ↦ hY_pos i) Finset.univ_nonempty
  have hmax_le : max ((∑ i : Fin n, X i) / n) 0 ≤ (∑ i : Fin n, max (X i) 0) / n :=
    max_le
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ le_max_left (X i) 0) hn.le)
      (div_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right (X i) 0) hn.le)
  have hsq_le : max ((∑ i : Fin n, X i) / n) 0 ^ 2 ≤ ((∑ i : Fin n, max (X i) 0) / n) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
  have htitu :
      (∑ i : Fin n, max (X i) 0) ^ 2 / ∑ i : Fin n, Y i ≤
        ∑ i : Fin n, max (X i) 0 ^ 2 / Y i :=
    Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i ↦ max (X i) 0) (fun i _ ↦ hY_pos i)
  calc
    max ((∑ i : Fin n, X i) / n) 0 ^ 2 / ((∑ i : Fin n, Y i) / n)
        ≤ ((∑ i : Fin n, max (X i) 0) / n) ^ 2 / ((∑ i : Fin n, Y i) / n) :=
          div_le_div_of_nonneg_right hsq_le (div_pos hY_sum_pos hn).le
    _ = ((∑ i : Fin n, max (X i) 0) ^ 2 / ∑ i : Fin n, Y i) / n := by
          have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
          have hY_ne : ∑ i : Fin n, Y i ≠ 0 := hY_sum_pos.ne'
          field_simp
    _ ≤ (∑ i : Fin n, max (X i) 0 ^ 2 / Y i) / n :=
          div_le_div_of_nonneg_right htitu hn.le

/-- Pointwise positivity of `Y` in `div_avg_posPart_sq_le_avg_div` cannot be weakened to positivity
of the sum `∑ i, Y i`: there exist `X, Y : Fin 2 → ℝ` with `0 < ∑ i, Y i` for which the
positive-part Titu inequality fails strictly. -/
theorem exists_not_div_avg_posPart_sq_le_of_not_pos :
    ∃ X Y : Fin 2 → ℝ, 0 < ∑ i : Fin 2, Y i ∧
      ¬ (max ((∑ i : Fin 2, X i) / (2 : ℕ)) 0 ^ 2 / ((∑ i : Fin 2, Y i) / (2 : ℕ)) ≤
          (∑ i : Fin 2, max (X i) 0 ^ 2 / Y i) / (2 : ℕ)) := by
  refine ⟨![1, 0], ![-1, 2], ?_, ?_⟩ <;> norm_num [Fin.sum_univ_two]

/-! ### Three-point momentum Bregman identity -/

/-- Nonsmooth three-point momentum Bregman identity on a real inner product space:
`f x_t - f x_star + lam_t * ⟪g, x_t - x_prev⟫_ℝ` decomposes into
`(1 + lam_t) * (f x_t - f x_star) - lam_t * (f x_prev - f x_star)` plus
`lam_t * subgradBregmanDiv f g x_prev x_t`. -/
theorem sub_add_lam_inner_eq_subgradBregmanDiv
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g x_t x_prev x_star : H) (lam_t : ℝ) :
    f x_t - f x_star + lam_t * ⟪g, x_t - x_prev⟫_ℝ =
      (1 + lam_t) * (f x_t - f x_star) - lam_t * (f x_prev - f x_star) +
        lam_t * subgradBregmanDiv f g x_prev x_t := by
  rw [subgradBregmanDiv_def, inner_sub_right, inner_sub_right]
  ring

/-! ### Scalar algebraic identities and Jensen inequalities -/

/-- Exact three-scalar quadratic identity:
`-2 * (b - c) * (b - a) + (b - c) ^ 2 = (a - c) ^ 2 - (b - a) ^ 2`. -/
theorem neg_two_mul_add_sq_eq (a b c : ℝ) :
    -2 * (b - c) * (b - a) + (b - c) ^ 2 = (a - c) ^ 2 - (b - a) ^ 2 := by
  ring

/-- Positive-part quadratic upper bound: whenever `ℓ ≤ a`,
`-2 * max (q - ℓ) 0 * (q - a) + max (q - ℓ) 0 ^ 2 ≤ (a - ℓ) ^ 2 - max (q - a) 0 ^ 2`. -/
theorem neg_two_posPart_mul_add_posPart_sq_le (q a ℓ : ℝ) (hℓa : ℓ ≤ a) :
    -2 * max (q - ℓ) 0 * (q - a) + max (q - ℓ) 0 ^ 2 ≤ (a - ℓ) ^ 2 - max (q - a) 0 ^ 2 := by
  rcases le_or_gt (q - ℓ) 0 with hqℓ | hqℓ
  · have hqa : q - a ≤ 0 := by linarith
    rw [max_eq_right hqℓ, max_eq_right hqa]
    nlinarith [sq_nonneg (a - ℓ)]
  · rw [max_eq_left hqℓ.le, neg_two_mul_add_sq_eq a q ℓ]
    have hmax_sq : max (q - a) 0 ^ 2 ≤ (q - a) ^ 2 := by
      rcases le_total (q - a) 0 with hqa | hqa
      · rw [max_eq_right hqa]
        simpa using sq_nonneg (q - a)
      · rw [max_eq_left hqa]
    linarith

/-- Second-moment Jensen inequality on a probability space: `(𝔼[Z]) ^ 2 ≤ 𝔼[Z ^ 2]` for any
integrable random variable `Z` with integrable square. -/
theorem sq_integral_le_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : MeasureTheory.Integrable Z μ) (hZ2 : MeasureTheory.Integrable (fun ω ↦ Z ω ^ 2) μ) :
    (∫ ω, Z ω ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, Z ω ∂μ
  have hlin_int : Integrable (fun ω ↦ 2 * c * Z ω - c ^ 2) μ :=
    (hZ.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have hle := integral_mono hlin_int hZ2 fun ω ↦ by nlinarith [sq_nonneg (Z ω - c)]
  rw [integral_sub (hZ.const_mul _) (integrable_const _), integral_const_mul,
    integral_const] at hle
  simp only [probReal_univ, smul_eq_mul, one_mul] at hle
  linarith

/-- Positive-part second-moment Jensen inequality on a probability space:
`max (𝔼[Z]) 0 ^ 2 ≤ 𝔼[max Z 0 ^ 2]`. -/
theorem posPart_integral_sq_le_integral_posPart_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : MeasureTheory.Integrable Z μ)
    (hZ2 : MeasureTheory.Integrable (fun ω ↦ max (Z ω) 0 ^ 2) μ) :
    max (∫ ω, Z ω ∂μ) 0 ^ 2 ≤ ∫ ω, max (Z ω) 0 ^ 2 ∂μ := by
  let U : Ω → ℝ := fun ω ↦ max (Z ω) 0
  have hU : Integrable U μ := hZ.sup (integrable_const 0)
  have hmax_le : max (∫ ω, Z ω ∂μ) 0 ≤ ∫ ω, U ω ∂μ :=
    max_le (integral_mono hZ hU fun _ ↦ le_max_left _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)
  exact (pow_le_pow_left₀ (le_max_right _ _) hmax_le 2).trans (sq_integral_le_integral_sq hU hZ2)

/-- Discrete second-moment Jensen inequality for uniform averages over `Fin n` (`[NeZero n]`). -/
theorem sq_avg_fin_le_avg_sq {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    ((∑ i : Fin n, u i) / n) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcs := Finset.sq_sum_div_le_sum_sq_div Finset.univ u (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_lt_one)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_one] at hcs
  calc
    ((∑ i : Fin n, u i) / n) ^ 2
        = ((∑ i : Fin n, u i) ^ 2 / n) / n := by ring
    _ ≤ (∑ i : Fin n, u i ^ 2) / n := div_le_div_of_nonneg_right hcs hn.le

private lemma sq_avg_range_le_avg_sq {T : ℕ} (hT : 0 < T) (u : ℕ → ℝ) :
    ((∑ t ∈ Finset.range T, u t) / T) ^ 2 ≤ (∑ t ∈ Finset.range T, u t ^ 2) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.range T) u (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_lt_one)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_one] at hcs
  calc
    ((∑ t ∈ Finset.range T, u t) / T) ^ 2
        = ((∑ t ∈ Finset.range T, u t) ^ 2 / T) / T := by ring
    _ ≤ (∑ t ∈ Finset.range T, u t ^ 2) / T := div_le_div_of_nonneg_right hcs hT_pos.le

/-- Cesàro root-mean-square inequality over `Finset.range T` (`0 < T`): the average of `u` is at
most the square root of the average of `u ^ 2`. -/
theorem avg_range_le_sqrt_avg_sq {T : ℕ} (hT : 0 < T) (u : ℕ → ℝ) :
    (∑ t ∈ Finset.range T, u t) / T ≤ Real.sqrt ((∑ t ∈ Finset.range T, u t ^ 2) / T) := by
  have hsq := sq_avg_range_le_avg_sq hT u
  rcases le_or_gt ((∑ t ∈ Finset.range T, u t) / T) 0 with hle | hgt
  · exact hle.trans (Real.sqrt_nonneg _)
  · rw [← Real.sqrt_sq hgt.le]
    exact Real.sqrt_le_sqrt hsq

/-- Positive-part Cesàro quadratic Jensen inequality over `Finset.range T` (`0 < T`). -/
theorem posPart_avg_range_sq_le_avg_posPart_sq {T : ℕ} (hT : 0 < T) (u : ℕ → ℝ) :
    max ((∑ t ∈ Finset.range T, u t) / T) 0 ^ 2 ≤
      (∑ t ∈ Finset.range T, max (u t) 0 ^ 2) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmax_le :
      max ((∑ t ∈ Finset.range T, u t) / T) 0 ≤
        (∑ t ∈ Finset.range T, max (u t) 0) / T :=
    max_le
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun t _ ↦ le_max_left (u t) 0) hT_pos.le)
      (div_nonneg (Finset.sum_nonneg fun t _ ↦ le_max_right (u t) 0) hT_pos.le)
  exact (pow_le_pow_left₀ (le_max_right _ _) hmax_le 2).trans
    (sq_avg_range_le_avg_sq hT fun t ↦ max (u t) 0)

/-- Subadditivity of `Real.sqrt` on nonnegative reals: `√(x + y) ≤ √x + √y`. -/
theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsum_nn : 0 ≤ Real.sqrt x + Real.sqrt y := by positivity
  rw [← Real.sqrt_sq hsum_nn]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  calc
    x + y = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by linarith [add_sq (Real.sqrt x) (Real.sqrt y)]

/-! ### Finite-prefix i.i.d. uniform expectation and canonical sample space -/

private lemma measurable_of_finPrefix {n t : ℕ} (F : (Fin t → Fin n) → ℝ) :
    Measurable F := by
  classical
  intro S _
  have hS : F ⁻¹' S = ⋃ w ∈ (Finset.univ.filter fun w ↦ w ∈ F ⁻¹' S), {w} := by
    ext w
    simp
  rw [hS]
  refine Finset.measurableSet_biUnion _ fun w _ ↦ ?_
  rw [← Set.univ_pi_singleton]
  exact MeasurableSet.univ_pi fun _ ↦ trivial

/-- Any real-valued function of the first `t` coordinates `(ξ 0 ω, …, ξ (t - 1) ω)` of measurable
`Fin n`-valued random variables is integrable under any finite measure `μ`. -/
theorem integrable_comp_finPrefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n t : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ_meas : ∀ s, Measurable (ξ s)) (F : (Fin t → Fin n) → ℝ) :
    MeasureTheory.Integrable (fun ω ↦ F (fun s : Fin t ↦ ξ s ω)) μ := by
  have hmeas : Measurable (fun ω ↦ F (fun s : Fin t ↦ ξ s ω)) :=
    (measurable_of_finPrefix F).comp (Measurable.of_eval fun s : Fin t ↦ hξ_meas s)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ w : Fin t → Fin n, ‖F w‖)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun w ↦ ‖F w‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ (fun s : Fin t ↦ ξ s ω))

/-- Any real-valued function `Φ` of the `t`-prefix `(ξ 0 ω, …, ξ (t - 1) ω)` and the next step
`ξ t ω` is integrable under any finite measure `μ`. -/
theorem integrable_comp_finPrefix_step
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n t : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ_meas : ∀ s, Measurable (ξ s)) (Φ : (Fin t → Fin n) → Fin n → ℝ) :
    MeasureTheory.Integrable (fun ω ↦ Φ (fun s : Fin t ↦ ξ s ω) (ξ t ω)) μ := by
  have hint := integrable_comp_finPrefix (μ := μ) hξ_meas
    (fun u : Fin (t + 1) → Fin n ↦ Φ (fun s : Fin t ↦ u s.castSucc) (u (Fin.last t)))
  simpa only [Fin.val_castSucc, Fin.val_last] using hint

/-- For independent `Fin n`-valued random variables `(ξ s)` each uniformly distributed on `Fin n`,
the expectation of `F (ξ 0 ω, …, ξ (t - 1) ω)` equals the uniform average
`(∑ w : Fin t → Fin n, F w) / n ^ t`. -/
theorem integral_comp_finPrefix_eq_avg
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n t : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (F : (Fin t → Fin n) → ℝ) :
    ∫ ω, F (fun s : Fin t ↦ ξ s ω) ∂μ =
      (∑ w : Fin t → Fin n, F w) / (n : ℝ) ^ t := by
  let π : Ω → (Fin t → Fin n) := fun ω s ↦ ξ s ω
  have hπ_meas : Measurable π := Measurable.of_eval fun s : Fin t ↦ hξ_meas s
  have hindep_fin : iIndepFun (fun s : Fin t ↦ ξ s) μ := hξ_indep.precomp Fin.val_injective
  have hmap_eq : μ.map π = Measure.pi (fun s : Fin t ↦ μ.map (ξ s)) :=
    hindep_fin.map_fun_eq_pi_map fun s ↦ (hξ_meas s).aemeasurable
  have hF_meas : Measurable F := measurable_of_finPrefix F
  have hF_int : Integrable F (μ.map π) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable hπ_meas.aemeasurable).mpr
      (integrable_comp_finPrefix hξ_meas F)
  have hsing : ∀ w : Fin t → Fin n, (μ.map π).real {w} = ((n : ℝ) ^ t)⁻¹ := fun w ↦ by
    have hμw : (μ.map π) {w} = ((n : ℝ≥0∞)⁻¹) ^ t := by
      rw [hmap_eq, ← Set.univ_pi_singleton, Measure.pi_pi]
      calc
        ∏ s : Fin t, (μ.map (ξ s)) {w s}
            = ∏ s : Fin t, μ (ξ s ⁻¹' {w s}) :=
              Finset.prod_congr rfl fun s _ ↦ Measure.map_apply (hξ_meas s) trivial
        _ = ∏ _s : Fin t, (n : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun s _ ↦ hξ_unif s (w s)
        _ = ((n : ℝ≥0∞)⁻¹) ^ t := by simp
    rw [measureReal_def, hμw, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_pow]
  have : MeasurableSingletonClass (Fin t → Fin n) := ⟨fun w ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ trivial⟩
  rw [← integral_map hπ_meas.aemeasurable hF_meas.aestronglyMeasurable, integral_fintype hF_int]
  simp_rw [hsing, smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_eq_div]

/-- One-step uniform expectation identity: under independent uniform `Fin n` draws `(ξ s)`,
integrating `Φ (ξ 0 ω, …, ξ (t - 1) ω) (ξ t ω)` equals integrating the uniform coordinate average
`(∑ i : Fin n, Φ (ξ 0 ω, …, ξ (t - 1) ω) i) / n`. -/
theorem integral_comp_finPrefix_step
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n t : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (Φ : (Fin t → Fin n) → Fin n → ℝ) :
    ∫ ω, Φ (fun s : Fin t ↦ ξ s ω) (ξ t ω) ∂μ =
      ∫ ω, ((∑ i : Fin n, Φ (fun s : Fin t ↦ ξ s ω) i) / n) ∂μ := by
  let F' : (Fin (t + 1) → Fin n) → ℝ :=
    fun u ↦ Φ (fun s : Fin t ↦ u s.castSucc) (u (Fin.last t))
  have hlhs :
      ∫ ω, Φ (fun s : Fin t ↦ ξ s ω) (ξ t ω) ∂μ =
        ∫ ω, F' (fun s : Fin (t + 1) ↦ ξ s ω) ∂μ := by
    simp only [F', Fin.val_castSucc, Fin.val_last]
  rw [hlhs, integral_comp_finPrefix_eq_avg hξ_meas hξ_indep hξ_unif F',
    integral_comp_finPrefix_eq_avg hξ_meas hξ_indep hξ_unif
      (fun w ↦ (∑ i : Fin n, Φ w i) / n)]
  have hsum :
      (∑ u : Fin (t + 1) → Fin n, F' u) = ∑ w : Fin t → Fin n, ∑ i : Fin n, Φ w i := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin n)), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F', Fin.snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsum, pow_succ', ← div_div, Finset.sum_div]

private lemma isProbabilityMeasure_uniformFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  simp [hn0, hntop, ENNReal.div_self]

/-- Canonical infinite product measure on `ℕ → Fin n` modeling an i.i.d. sequence of uniform index
draws from `Fin n`. -/
noncomputable def uniformSampleMeasure (n : ℕ) : MeasureTheory.Measure (ℕ → Fin n) :=
  MeasureTheory.Measure.infinitePi
    (fun _ : ℕ ↦ MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))

theorem uniformSampleMeasure_def (n : ℕ) :
    uniformSampleMeasure n =
      MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  rfl

/-- `uniformSampleMeasure n` is a probability measure on `ℕ → Fin n` whenever `[NeZero n]`. -/
instance instIsProbabilityMeasureUniformSampleMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (uniformSampleMeasure n) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    isProbabilityMeasure_uniformFin n
  rw [uniformSampleMeasure_def]
  infer_instance

/-- Coordinate evaluation `ω ↦ ω t` on `ℕ → Fin n` is measurable for every step `t : ℕ`. -/
theorem measurable_sampleCoord (n t : ℕ) : Measurable (fun ω : ℕ → Fin n ↦ ω t) :=
  measurable_pi_apply t

/-- Under `uniformSampleMeasure n`, the coordinate projections `t ↦ (ω ↦ ω t)` form an independent
family of random variables. -/
theorem iIndepFun_sampleCoord (n : ℕ) [NeZero n] :
    ProbabilityTheory.iIndepFun (fun t (ω : ℕ → Fin n) ↦ ω t) (uniformSampleMeasure n) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    isProbabilityMeasure_uniformFin n
  rw [uniformSampleMeasure_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Each coordinate `ω ↦ ω t` takes every value `i : Fin n` with probability `(n : ℝ≥0∞)⁻¹` under
`uniformSampleMeasure n`. -/
@[simp]
theorem uniformSampleMeasure_coord_singleton (n : ℕ) [NeZero n] (t : ℕ) (i : Fin n) :
    uniformSampleMeasure n ((fun ω : ℕ → Fin n ↦ ω t) ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    isProbabilityMeasure_uniformFin n
  have hmap :
      (uniformSampleMeasure n).map (fun ω : ℕ → Fin n ↦ ω t) =
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
    rw [uniformSampleMeasure_def]
    exact Measure.infinitePi_map_eval _ t
  rw [← Measure.map_apply (measurable_sampleCoord n t) trivial, hmap]
  simp

end Papers.arxiv_2512_02342
