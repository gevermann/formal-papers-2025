module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.PoissonCentralMoments
public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Papers.arxiv_2502_08274.MixedPoissonCoupling
public import Papers.arxiv_2502_08274.NormalVarianceMixture
public import PaperLib.Probability.Moments.CarlemanWeakConvergence

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Theorem 2: Moment Convergence and Centered Raw Moments for Mixed Poisson Laws

Formalization of Theorem 2 of Markus Kuba, *A note on mixed Poisson
distributions* (`arXiv:2502.08274v1`), establishing conditional and unconditional formulas for the
centered raw moments $m_s = \mathbb{E}[(Y - \rho X)^s]$ and convergence of all raw moments of
$\sqrt{\rho}\,(Y_\rho / \rho - X)$ to those of the normal variance mixture $\mathcal{N}(0, X)$:

1. Conditional central moments and recurrence:
   `integrable_sub_mul_pow_of_hasCondDistrib`, `condExp_sub_mul_pow_of_hasCondDistrib`, and
   `condExp_sub_mul_pow_succ_of_hasCondDistrib`.
2. Explicit $2$-associated Stirling expansion for $m_s = \mathbb{E}[(Y - \rho X)^s]$:
   `integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2` and
   `integral_sub_mul_pow_eq_sum_range_half`.
3. Even/odd raw-moment convergence, unified Theorem 2, degenerate $X \equiv 1$ case, and
   continuous unbounded exponential witness:
   `tendsto_integral_sqrt_mul_div_sub_two_mul`,
   `tendsto_integral_sqrt_mul_div_sub_two_mul_add_one`, `theorem2`,
   `theorem2_poisson_deg_one`, and `nonvacuity_theorem2`.
4. Proof-notation erratum counterexample: `errata_the2_notation_rho_omission_ne`.

## Main declarations

- `Papers.arxiv_2502_08274.integrable_sub_mul_pow_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.condExp_sub_mul_pow_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.condExp_sub_mul_pow_succ_of_hasCondDistrib`.
- `Papers.arxiv_2502_08274.errata_the2_notation_rho_omission_ne`.
- `Papers.arxiv_2502_08274.integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_2502_08274.integral_sub_mul_pow_eq_sum_range_half`.
- `Papers.arxiv_2502_08274.tendsto_integral_sqrt_mul_div_sub_two_mul`,
  `Papers.arxiv_2502_08274.tendsto_integral_sqrt_mul_div_sub_two_mul_add_one`,
  `Papers.arxiv_2502_08274.theorem2`,
  `Papers.arxiv_2502_08274.theorem2_poisson_deg_one`,
  `Papers.arxiv_2502_08274.nonvacuity_theorem2`.

## Source correspondence

`MomSeqLimit.tex` (`arXiv:2502.08274v1`), Section 2:

- Theorem 2 statement (`\label{the2}`, lines 221–237) and degenerate $X = 1$ note (line 220):
  `theorem2`, `theorem2_poisson_deg_one`, `tendsto_integral_sqrt_mul_div_sub_two_mul`,
  `tendsto_integral_sqrt_mul_div_sub_two_mul_add_one`.
- Proof of Theorem 2: conditional Poisson central moments $m_s(\rho X)$ and recurrence
  (lines 313–346): `integrable_sub_mul_pow_of_hasCondDistrib`,
  `condExp_sub_mul_pow_of_hasCondDistrib`, `condExp_sub_mul_pow_succ_of_hasCondDistrib`.
- Degree-$\lfloor s / 2 \rfloor$ and $2$-associated Stirling representation
  $m_s = \sum_{k=0}^{s} \rho^k \mu_k S_2(s, k)$ (lines 232–236, 346–351, 366–370):
  `integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2`, `integral_sub_mul_pow_eq_sum_range_half`.

## Formalization Notes

- `MomSeqLimit.tex:342-348,368`: several displayed formulas omit the scale parameter $\rho$ inside
  $m_k(\rho X)$ / $m_s(\rho X)$, writing $m_s(\rho X) = \rho X \sum_{k=0}^{s-2} \binom{s-1}{k}
  m_k(X)$ (`line 344`), $m_1(X) = 0, m_2(X) = \rho X$ (`line 346`),
  $m_{2m} = \mathbb{E}(m_{2m}(X))$ (`line 348`), and $m_s = \mathbb{E}(m_s(X))$ (`line 368`).
  Formalized counterexample at $X \equiv 1, \rho = 2$: `errata_the2_notation_rho_omission_ne`.
- `MomSeqLimit.tex:340`: prints `$s=s/2$` instead of `$s/2$` for the degree of $m_s(x)$ when $s$
  is even; `MomSeqLimit.tex:355,363` writes $\mu_s(x)$ and $\mu_s$ in place of $m_s(x)$ and $m_s$.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2502_08274

/-! ### Part 1: Conditional central moments and notation erratum -/

/-- Under a mixed Poisson coupling `HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P` on a
finite measure space, if `ω ↦ X ω ^ s` is `P`-integrable then the centered power
`ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s` is `P`-integrable. -/
theorem integrable_sub_mul_pow_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) {s : ℕ}
    (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    Integrable (fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s) P := by
  have hY_law := hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h
  have hYs : Integrable (fun ω ↦ (Y ω : ℝ) ^ s) P :=
    (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY_law h.aemeasurable_fst hXs).1
  have hY_meas : AEMeasurable (fun ω ↦ (Y ω : ℝ)) P :=
    Measurable.of_discrete.comp_aemeasurable h.aemeasurable_snd
  have hexp : (fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s) =
      fun ω ↦ ∑ j ∈ Finset.range (s + 1),
        ((s.choose j : ℝ) * (-ρ) ^ (s - j)) * ((Y ω : ℝ) ^ j * X ω ^ (s - j)) := by
    ext ω
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(ρ * X ω) = (-ρ) * X ω by ring, mul_pow]
    ring
  rw [hexp]
  refine integrable_finsetSum (Finset.range (s + 1)) fun j hj ↦ ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm : Integrable (fun ω ↦ (Y ω : ℝ) ^ j * X ω ^ (s - j)) P := by
    refine (hYs.norm.add hXs.norm).mono'
      ((hY_meas.pow_const j).mul (h.aemeasurable_fst.pow_const (s - j))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow]
    have hpow_le : |((Y ω : ℝ))| ^ j * |X ω| ^ (s - j) ≤ |((Y ω : ℝ))| ^ s + |X ω| ^ s := by
      rcases le_total |((Y ω : ℝ))| |X ω| with hle | hle
      · have h1 : |((Y ω : ℝ))| ^ j * |X ω| ^ (s - j) ≤ |X ω| ^ s := by
          calc |((Y ω : ℝ))| ^ j * |X ω| ^ (s - j)
            _ ≤ |X ω| ^ j * |X ω| ^ (s - j) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle j)
                  (pow_nonneg (abs_nonneg _) _)
            _ = |X ω| ^ s := by rw [← pow_add, Nat.add_sub_of_le hjs]
        linarith [pow_nonneg (abs_nonneg (Y ω : ℝ)) s]
      · have h1 : |((Y ω : ℝ))| ^ j * |X ω| ^ (s - j) ≤ |((Y ω : ℝ))| ^ s := by
          calc |((Y ω : ℝ))| ^ j * |X ω| ^ (s - j)
            _ ≤ |((Y ω : ℝ))| ^ j * |((Y ω : ℝ))| ^ (s - j) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle (s - j))
                  (pow_nonneg (abs_nonneg _) _)
            _ = |((Y ω : ℝ))| ^ s := by rw [← pow_add, Nat.add_sub_of_le hjs]
        linarith [pow_nonneg (abs_nonneg (X ω)) s]
    exact hpow_le
  exact hterm.const_mul _

/-- Conditional central-moment identity: under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P` with measurable `X`, `0 ≤ᵐ[P] X`, `0 ≤ ρ`,
and `X ^ s ∈ L¹(P)`, the conditional expectation `P[(Y - ρ X)^s | σ(X)]` equals
`ω ↦ poissonCentralMoment s (ρ.toNNReal * Real.toNNReal (X ω))` almost everywhere. -/
theorem condExp_sub_mul_pow_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hX : Measurable X) (hX_nn : 0 ≤ᵐ[P] X) (hρ : 0 ≤ ρ)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) {s : ℕ}
    (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    P[fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ poissonCentralMoment s (ρ.toNNReal * Real.toNNReal (X ω)) := by
  have hf_int : Integrable (fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s) P :=
    integrable_sub_mul_pow_of_hasCondDistrib h hXs
  have hcond := condExp_ae_eq_integral_of_hasCondDistrib hX h
    (f := fun p : ℝ × ℕ ↦ ((p.2 : ℝ) - ρ * p.1) ^ s) (by fun_prop) hf_int
  refine hcond.trans ?_
  filter_upwards [hX_nn] with ω hω
  rw [poissonRateKernel_apply, poissonCentralMoment_def]
  have hrate : ((ρ.toNNReal * Real.toNNReal (X ω) : ℝ≥0) : ℝ) = ρ * X ω := by
    rw [NNReal.coe_mul, Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω]
  simp_rw [hrate]

/-- Conditional central-moment recurrence for `2 ≤ s`:
`P[(Y - ρ X)^s | σ(X)] =ᵐ[P] (ρ * X) * ∑ k < s - 1, (s - 1).choose k * m_k(ρ X)`. -/
theorem condExp_sub_mul_pow_succ_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hX : Measurable X) (hX_nn : 0 ≤ᵐ[P] X) (hρ : 0 ≤ ρ)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) {s : ℕ} (hs : 2 ≤ s)
    (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    P[fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ (ρ * X ω) * ∑ k ∈ Finset.range (s - 1),
        ((s - 1).choose k : ℝ) * poissonCentralMoment k (ρ.toNNReal * Real.toNNReal (X ω)) := by
  refine (condExp_sub_mul_pow_of_hasCondDistrib hX hX_nn hρ h hXs).trans ?_
  filter_upwards [hX_nn] with ω hω
  rw [poissonCentralMoment_eq_mul_sum_choose hs, NNReal.coe_mul,
    Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω]

/-- Counterexample witnessing the scale-parameter omission in the conditional notation `m_k(X)` /
`m_s(X)` at `X ≡ 1`, `ρ = 2`: `poissonCentralMoment 2 2 = 2 ≠ 1 = poissonCentralMoment 2 1`,
`poissonCentralMoment 4 2 = 14 ≠ 4 = poissonCentralMoment 4 1`, and substituting `m_k(1)` into the
order-`4` recurrence gives `8` rather than `14`. -/
theorem errata_the2_notation_rho_omission_ne :
    poissonCentralMoment 2 (2 : ℝ≥0) = 2 ∧
    poissonCentralMoment 2 (1 : ℝ≥0) = 1 ∧
    poissonCentralMoment 2 (2 : ℝ≥0) ≠ poissonCentralMoment 2 (1 : ℝ≥0) ∧
    poissonCentralMoment 4 (2 : ℝ≥0) = 14 ∧
    poissonCentralMoment 4 (1 : ℝ≥0) = 4 ∧
    poissonCentralMoment 4 (2 : ℝ≥0) ≠ poissonCentralMoment 4 (1 : ℝ≥0) ∧
    (2 : ℝ) * ∑ k ∈ Finset.range 3,
      ((3 : ℕ).choose k : ℝ) * poissonCentralMoment k (1 : ℝ≥0) = 8 ∧
    poissonCentralMoment 4 (2 : ℝ≥0) ≠
      (2 : ℝ) * ∑ k ∈ Finset.range 3,
        ((3 : ℕ).choose k : ℝ) * poissonCentralMoment k (1 : ℝ≥0) := by
  have hm22 : poissonCentralMoment 2 (2 : ℝ≥0) = 2 := by
    rw [poissonCentralMoment_two]; norm_num
  have hm21 : poissonCentralMoment 2 (1 : ℝ≥0) = 1 := by
    rw [poissonCentralMoment_two]; norm_num
  have hm42 : poissonCentralMoment 4 (2 : ℝ≥0) = 14 := by
    rw [poissonCentralMoment_eq_sum_stirlingSecondAssoc2]
    simp [Finset.sum_range_succ, Nat.stirlingSecondAssoc2_add_two_succ]
    norm_num
  have hm41 : poissonCentralMoment 4 (1 : ℝ≥0) = 4 := by
    rw [poissonCentralMoment_eq_sum_stirlingSecondAssoc2]
    simp [Finset.sum_range_succ, Nat.stirlingSecondAssoc2_add_two_succ]
    norm_num
  have hrec_slip :
      (2 : ℝ) * ∑ k ∈ Finset.range 3,
        ((3 : ℕ).choose k : ℝ) * poissonCentralMoment k (1 : ℝ≥0) = 8 := by
    simp [Finset.sum_range_succ, poissonCentralMoment_zero, poissonCentralMoment_one,
      poissonCentralMoment_two]
    norm_num
  exact ⟨hm22, hm21, by rw [hm22, hm21]; norm_num, hm42, hm41, by rw [hm42, hm41]; norm_num,
    hrec_slip, by rw [hm42, hrec_slip]; norm_num⟩

/-! ### Part 2: Unconditional centered raw moments `m_s = E[(Y - ρ X)^s]` -/

/-- Explicit unconditional raw-moment formula for `Y - ρ X`: under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P` with `0 ≤ ρ`, `0 ≤ᵐ[P] X`, and
`X ^ s ∈ L¹(P)`,
`∫ ω, ((Y ω : ℝ) - ρ * X ω) ^ s ∂P = ∑ k ∈ range (s + 1), ρ ^ k * (∫ X ^ k) * S_2(s, k)`. -/
theorem integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 ≤ ρ)
    (hX_nn : 0 ≤ᵐ[P] X) {s : ℕ} (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    ∫ ω, ((Y ω : ℝ) - ρ * X ω) ^ s ∂P =
      ∑ k ∈ Finset.range (s + 1),
        ρ ^ k * (∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 s k : ℝ) := by
  have hint : Integrable (fun ω ↦ ((Y ω : ℝ) - ρ * X ω) ^ s) P :=
    integrable_sub_mul_pow_of_hasCondDistrib h hXs
  rw [integral_poissonRateKernel_of_hasCondDistrib h
    (f := fun p : ℝ × ℕ ↦ ((p.2 : ℝ) - ρ * p.1) ^ s) (by fun_prop) hint]
  have hae :
      (fun ω ↦ ∫ ℓ : ℕ, ((ℓ : ℝ) - ρ * X ω) ^ s
        ∂poissonMeasure (ρ.toNNReal * Real.toNNReal (X ω))) =ᵐ[P]
          fun ω ↦ ∑ k ∈ Finset.range (s + 1),
            (ρ ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ)) * X ω ^ k := by
    filter_upwards [hX_nn] with ω hω
    have hrate : ((ρ.toNNReal * Real.toNNReal (X ω) : ℝ≥0) : ℝ) = ρ * X ω := by
      rw [NNReal.coe_mul, Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω]
    calc ∫ ℓ : ℕ, ((ℓ : ℝ) - ρ * X ω) ^ s ∂poissonMeasure (ρ.toNNReal * Real.toNNReal (X ω))
      _ = poissonCentralMoment s (ρ.toNNReal * Real.toNNReal (X ω)) := by
          rw [poissonCentralMoment_def]; simp_rw [hrate]
      _ = ∑ k ∈ Finset.range (s + 1),
          ((ρ.toNNReal * Real.toNNReal (X ω) : ℝ≥0) : ℝ) ^ k *
            (Nat.stirlingSecondAssoc2 s k : ℝ) :=
          poissonCentralMoment_eq_sum_stirlingSecondAssoc2 s _
      _ = ∑ k ∈ Finset.range (s + 1),
          (ρ ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ)) * X ω ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hrate, mul_pow]; ring
  rw [integral_congr_ae hae]
  have hterm_int : ∀ k ∈ Finset.range (s + 1),
      Integrable (fun ω ↦ (ρ ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ)) * X ω ^ k) P := fun k hk ↦
    (integrable_pow_le_of_integrable_pow h.aemeasurable_fst hXs
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  rw [integral_finsetSum (Finset.range (s + 1)) hterm_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- Degree-`⌊s / 2⌋` truncated form of `integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2`:
`∫ ω, ((Y ω : ℝ) - ρ * X ω) ^ s ∂P = ∑ k ∈ range (s / 2 + 1), ρ ^ k * (∫ X ^ k) * S_2(s, k)`. -/
theorem integral_sub_mul_pow_eq_sum_range_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 ≤ ρ)
    (hX_nn : 0 ≤ᵐ[P] X) {s : ℕ} (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    ∫ ω, ((Y ω : ℝ) - ρ * X ω) ^ s ∂P =
      ∑ k ∈ Finset.range (s / 2 + 1),
        ρ ^ k * (∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 s k : ℝ) := by
  rw [integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2 h hρ hX_nn hXs]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hk
  rw [Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : s < 2 * k)]
  simp

/-! ### Part 3: Moment convergence of `√ρ * (Y / ρ - X)` and Theorem 2 -/

private lemma sqrt_mul_div_sub_eq_div_sqrt {ρ y x : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ρ * (y / ρ - x) = (y - ρ * x) / Real.sqrt ρ := by
  have hsne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  rw [eq_div_iff hsne, mul_right_comm, Real.mul_self_sqrt hρ.le]
  field_simp [hρ.ne']

private lemma tendsto_pow_mul_sqrt_atTop (d : ℕ) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ d * Real.sqrt ρ) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
  exact le_mul_of_one_le_left (Real.sqrt_nonneg ρ) (one_le_pow₀ hρ)

/-- Even-order moment convergence of `√ρ * (Y ρ / ρ - X)`: when `0 ≤ᵐ[P] X` and
`X ^ (2 * m) ∈ L¹(P)`,
`∫ ω, (√ρ * (Y ρ ω / ρ - X ω)) ^ (2 * m) ∂P → (2 * m - 1)‼ * ∫ ω, X ω ^ m ∂P`, which also equals
the `(2 * m)`-th moment of the normal variance mixture `normalVarianceMixture (P.map X)`. -/
theorem tendsto_integral_sqrt_mul_div_sub_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P)
    (m : ℕ) (hX2m : Integrable (fun ω ↦ X ω ^ (2 * m)) P) :
    Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m) ∂P) atTop
      (𝓝 (((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P)) ∧
    ∫ z, z ^ (2 * m) ∂normalVarianceMixture (P.map X) =
      ((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P := by
  have hXm : Integrable (fun ω ↦ X ω ^ m) P :=
    integrable_pow_le_of_integrable_pow hX hX2m (by omega)
  have hmap_nn : 0 ≤ᵐ[P.map X] (id : ℝ → ℝ) :=
    (ae_map_iff hX measurableSet_Ici).mpr hX_nn
  have hmap_int : Integrable (fun x : ℝ ↦ x ^ m) (P.map X) :=
    (integrable_map_measure (continuous_pow m).aestronglyMeasurable hX).mpr hXm
  have hnvm : ∫ z, z ^ (2 * m) ∂normalVarianceMixture (P.map X) =
      ((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P := by
    rw [integral_pow_two_mul_normalVarianceMixture hmap_nn hmap_int,
      integral_map hX (continuous_pow m).aestronglyMeasurable]
  refine ⟨?_, hnvm⟩
  have h_eq :
      (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m) ∂P) =ᶠ[atTop]
        fun ρ : ℝ ↦ ((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P +
          ∑ k ∈ Finset.range m,
            ((∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ)) / ρ ^ (m - k) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hY] with ρ hρ hY_ρ
    have hfun : (fun ω ↦ (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m)) =
        fun ω ↦ (1 / ρ ^ m) * ((Y ρ ω : ℝ) - ρ * X ω) ^ (2 * m) := by
      ext ω
      rw [sqrt_mul_div_sub_eq_div_sqrt hρ, div_pow, pow_mul (Real.sqrt ρ) 2 m,
        Real.sq_sqrt hρ.le, one_div, div_eq_mul_inv, mul_comm]
    rw [hfun, integral_const_mul,
      integral_sub_mul_pow_eq_sum_range_half hY_ρ hρ.le hX_nn hX2m,
      show 2 * m / 2 = m by omega, Finset.sum_range_succ,
      stirlingSecondAssoc2_two_mul_eq_doubleFactorial, mul_add, Finset.mul_sum, add_comm]
    congr 1
    · field_simp [hρ.ne']
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_range.mp hk).le
      have hsub : ρ ^ m = ρ ^ k * ρ ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [one_div, hsub]
      field_simp [hρ.ne']
  have h0 : Tendsto (fun ρ : ℝ ↦ ∑ k ∈ Finset.range m,
      ((∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ)) / ρ ^ (m - k))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range m) fun k hk ↦ tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)) :
        Tendsto (fun ρ : ℝ ↦ ρ ^ (m - k)) atTop atTop)
  exact (by simpa using tendsto_const_nhds.add h0 :
    Tendsto (fun ρ : ℝ ↦ ((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P + ∑ k ∈ Finset.range m,
      ((∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ)) / ρ ^ (m - k))
      atTop (𝓝 (((2 * m - 1)‼ : ℝ) * ∫ ω, X ω ^ m ∂P))).congr' h_eq.symm

/-- Odd-order moment convergence of `√ρ * (Y ρ / ρ - X)`: when `0 ≤ᵐ[P] X` and
`X ^ (2 * m + 1) ∈ L¹(P)`, `∫ ω, (√ρ * (Y ρ ω / ρ - X ω)) ^ (2 * m + 1) ∂P → 0`, matching the
vanishing `(2 * m + 1)`-th moment of `normalVarianceMixture (P.map X)`. -/
theorem tendsto_integral_sqrt_mul_div_sub_two_mul_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P)
    (m : ℕ) (hX_odd : Integrable (fun ω ↦ X ω ^ (2 * m + 1)) P) :
    Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m + 1) ∂P) atTop
      (𝓝 0) ∧
    ∫ z, z ^ (2 * m + 1) ∂normalVarianceMixture (P.map X) = 0 := by
  have hfin_map : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ]; exact measure_lt_top P _⟩
  have hXm1 : Integrable (fun ω ↦ X ω ^ (m + 1)) P :=
    integrable_pow_le_of_integrable_pow hX hX_odd (by omega)
  have hmap_int : Integrable (fun x : ℝ ↦ x ^ (m + 1)) (P.map X) :=
    (integrable_map_measure (continuous_pow (m + 1)).aestronglyMeasurable hX).mpr hXm1
  refine ⟨?_, integral_pow_two_mul_add_one_normalVarianceMixture hmap_int⟩
  have h_eq :
      (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m + 1) ∂P) =ᶠ[atTop]
        fun ρ : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          ((∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 (2 * m + 1) k : ℝ)) /
            (ρ ^ (m - k) * Real.sqrt ρ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hY] with ρ hρ hY_ρ
    have hfun : (fun ω ↦ (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ (2 * m + 1)) =
        fun ω ↦ (1 / (ρ ^ m * Real.sqrt ρ)) * ((Y ρ ω : ℝ) - ρ * X ω) ^ (2 * m + 1) := by
      ext ω
      rw [sqrt_mul_div_sub_eq_div_sqrt hρ, div_pow, pow_succ (Real.sqrt ρ),
        pow_mul (Real.sqrt ρ) 2 m, Real.sq_sqrt hρ.le, one_div, div_eq_mul_inv, mul_comm]
    rw [hfun, integral_const_mul,
      integral_sub_mul_pow_eq_sum_range_half hY_ρ hρ.le hX_nn hX_odd,
      show (2 * m + 1) / 2 = m by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ρ ^ m = ρ ^ k * ρ ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    have hsne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    rw [one_div, hsub]
    field_simp [hρ.ne', hsne]
  have h0 : Tendsto (fun ρ : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      ((∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 (2 * m + 1) k : ℝ)) /
        (ρ ^ (m - k) * Real.sqrt ρ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (m + 1)) fun k hk ↦
      tendsto_const_nhds.div_atTop
        (tendsto_pow_mul_sqrt_atTop (m - k) :
          Tendsto (fun ρ : ℝ ↦ ρ ^ (m - k) * Real.sqrt ρ) atTop atTop)
  exact h0.congr' h_eq.symm

/-- **Theorem 2**: for a nonnegative random variable `X` whose distribution is moment-determinate
and a family `(Y ρ)` satisfying
`∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P`:
1. Every `s`-th raw moment of `√ρ * (Y ρ / ρ - X)` converges as `ρ → ∞` to the `s`-th moment of
   `normalVarianceMixture (P.map X)`, namely `(s - 1)‼ * ∫ X ^ (s / 2)` for even `s` and `0` for
   odd `s`.
2. Whenever `0 ≤ ρ` and `HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P`, the centered
   raw moment `∫ ω, ((Y ρ ω : ℝ) - ρ * X ω) ^ s ∂P` equals
   `∑ k ∈ range (s + 1), ρ ^ k * (∫ ω, X ω ^ k ∂P) * S_2(s, k)`. -/
theorem theorem2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nn : 0 ≤ᵐ[P] X)
    (hdet : IsMomentDeterminate ((P.map X).toProbabilityMeasure))
    {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) :
    (∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ s ∂P) atTop
        (𝓝 (if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0))) ∧
    (∀ s : ℕ,
      ∫ z, z ^ s ∂normalVarianceMixture (P.map X) =
        if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0) ∧
    (∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ s ∂P) atTop
        (𝓝 (∫ z, z ^ s ∂normalVarianceMixture (P.map X)))) ∧
    (∀ (ρ : ℝ), 0 ≤ ρ → HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P →
      ∀ s : ℕ, ∫ ω, ((Y ρ ω : ℝ) - ρ * X ω) ^ s ∂P =
        ∑ k ∈ Finset.range (s + 1),
          ρ ^ k * (∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 s k : ℝ)) := by
  have hX_pow : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P := fun k ↦
    (integrable_map_measure (continuous_pow k).aestronglyMeasurable hX).mp (hdet.integrable_pow k)
  have h1 : ∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ s ∂P) atTop
        (𝓝 (if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0)) := by
    intro s
    rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
    · simpa only [even_two_mul, ↓reduceIte, Nat.mul_div_right m two_pos] using
        (tendsto_integral_sqrt_mul_div_sub_two_mul hX hX_nn hY m (hX_pow (2 * m))).1
    · simpa only [Nat.not_even_two_mul_add_one m, ↓reduceIte] using
        (tendsto_integral_sqrt_mul_div_sub_two_mul_add_one hX hX_nn hY m
          (hX_pow (2 * m + 1))).1
  have h2 : ∀ s : ℕ,
      ∫ z, z ^ s ∂normalVarianceMixture (P.map X) =
        if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0 := by
    intro s
    rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
    · simpa only [even_two_mul, ↓reduceIte, Nat.mul_div_right m two_pos] using
        (tendsto_integral_sqrt_mul_div_sub_two_mul hX hX_nn hY m (hX_pow (2 * m))).2
    · simpa only [Nat.not_even_two_mul_add_one m, ↓reduceIte] using
        (tendsto_integral_sqrt_mul_div_sub_two_mul_add_one hX hX_nn hY m
          (hX_pow (2 * m + 1))).2
  refine ⟨h1, h2, fun s ↦ by rw [h2 s]; exact h1 s, fun ρ hρ hY_ρ s ↦
    integral_sub_mul_pow_eq_sum_stirlingSecondAssoc2 hY_ρ hρ hX_nn (hX_pow s)⟩

private lemma hasCondDistrib_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ} {ρ : ℝ} (hY : HasLaw Y (poissonMeasure ρ.toNNReal) P) :
    HasCondDistrib Y (fun _ : Ω ↦ (1 : ℝ)) (poissonRateKernel ρ.toNNReal) P := by
  refine ⟨measurable_const.aemeasurable.prodMk hY.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (measurable_const.aemeasurable.prodMk hY.aemeasurable) hB,
    Measure.compProd_apply hB, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hB),
    poissonRateKernel_apply, Real.toNNReal_one, mul_one]
  change P (Y ⁻¹' (Prod.mk (1 : ℝ) ⁻¹' B)) = _
  rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable (hB.preimage measurable_prodMk_left),
    hY.map_eq]

/-- Degenerate `X ≡ 1` specialization of `theorem2` for the ordinary Poisson law:
`∫ ω, (√ρ * (Y ρ ω / ρ - 1)) ^ s ∂P → ∫ z, z ^ s ∂(gaussianReal 0 1)` as `ρ → ∞`, and
`∫ ω, (Y ρ ω - ρ) ^ s ∂P = ∑ k ∈ range (s + 1), ρ ^ k * S_2(s, k)` for `0 ≤ ρ`. -/
theorem theorem2_poisson_deg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℕ}
    (hY : ∀ᶠ ρ in atTop, HasLaw (Y ρ) (poissonMeasure ρ.toNNReal) P) :
    (∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - 1)) ^ s ∂P) atTop
        (𝓝 (if Even s then ((s - 1)‼ : ℝ) else 0))) ∧
    (∀ s : ℕ,
      ∫ z, z ^ s ∂(gaussianReal 0 1) = if Even s then ((s - 1)‼ : ℝ) else 0) ∧
    (∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - 1)) ^ s ∂P) atTop
        (𝓝 (∫ z, z ^ s ∂(gaussianReal 0 1)))) ∧
    (∀ (ρ : ℝ), 0 ≤ ρ → HasLaw (Y ρ) (poissonMeasure ρ.toNNReal) P →
      ∀ s : ℕ, ∫ ω, ((Y ρ ω : ℝ) - ρ) ^ s ∂P =
        ∑ k ∈ Finset.range (s + 1), ρ ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ)) := by
  let X₁ : Ω → ℝ := fun _ ↦ 1
  have hmap1 : P.map X₁ = Measure.dirac (1 : ℝ) := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hnvm : normalVarianceMixture (P.map X₁) = gaussianReal 0 1 := by
    rw [hmap1, normalVarianceMixture_dirac_of_nonneg zero_le_one]; rfl
  have hdet : IsMomentDeterminate ((P.map X₁).toProbabilityMeasure) :=
    ProbabilityTheory.isMomentDeterminate_of_isCompact_support (K := ({1} : Set ℝ))
      isCompact_singleton
      (by rw [show (((P.map X₁).toProbabilityMeasure : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac 1 from hmap1]; simp)
  have hthm := theorem2 measurable_const.aemeasurable (ae_of_all _ fun _ ↦ zero_le_one) hdet
    (hY.mono fun _ h ↦ hasCondDistrib_const_one h)
  have h1 : ∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - 1)) ^ s ∂P) atTop
        (𝓝 (if Even s then ((s - 1)‼ : ℝ) else 0)) := fun s ↦ by
    simpa [X₁] using hthm.1 s
  have h2 : ∀ s : ℕ,
      ∫ z, z ^ s ∂(gaussianReal 0 1) = if Even s then ((s - 1)‼ : ℝ) else 0 := fun s ↦ by
    have hs := hthm.2.1 s
    rw [hnvm] at hs
    simpa [X₁] using hs
  have h3 : ∀ s : ℕ,
      Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - 1)) ^ s ∂P) atTop
        (𝓝 (∫ z, z ^ s ∂(gaussianReal 0 1))) := fun s ↦ by
    have hs := hthm.2.2.1 s
    rw [hnvm] at hs
    simpa [X₁] using hs
  have h4 : ∀ (ρ : ℝ), 0 ≤ ρ → HasLaw (Y ρ) (poissonMeasure ρ.toNNReal) P →
      ∀ s : ℕ, ∫ ω, ((Y ρ ω : ℝ) - ρ) ^ s ∂P =
        ∑ k ∈ Finset.range (s + 1), ρ ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ) :=
    fun ρ hρ hY_ρ s ↦ by
      simpa [X₁] using hthm.2.2.2 ρ hρ (hasCondDistrib_const_one hY_ρ) s
  exact ⟨h1, h2, h3, h4⟩

/-- Non-vacuity witness for `theorem2` using the continuous unbounded exponential mixing law
`expMeasure 1` realized via `exists_cox_hasCondDistrib_family`, proving moment determinacy via
Carleman's criterion (`satisfiesCarlemanSeries_of_le_two_mul_pow`) and non-degeneracy
`P.map X ≠ Measure.dirac (∫ ω, X ω ∂P)`. -/
theorem nonvacuity_theorem2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Y : ℝ → Ω → ℕ),
      AEMeasurable X P ∧ (0 ≤ᵐ[P] X) ∧ IsMomentDeterminate ((P.map X).toProbabilityMeasure) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P) ∧
      (P.map X ≠ Measure.dirac (∫ ω, X ω ∂P)) ∧
      (∀ s : ℕ, ∫ ω, X ω ^ s ∂P = (s ! : ℝ)) ∧
      ((∀ s : ℕ,
        Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ s ∂P) atTop
          (𝓝 (if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0))) ∧
      (∀ s : ℕ,
        ∫ z, z ^ s ∂normalVarianceMixture (P.map X) =
          if Even s then ((s - 1)‼ : ℝ) * ∫ ω, X ω ^ (s / 2) ∂P else 0) ∧
      (∀ s : ℕ,
        Tendsto (fun ρ : ℝ ↦ ∫ ω, (Real.sqrt ρ * ((Y ρ ω : ℝ) / ρ - X ω)) ^ s ∂P) atTop
          (𝓝 (∫ z, z ^ s ∂normalVarianceMixture (P.map X)))) ∧
      (∀ (ρ : ℝ), 0 ≤ ρ → HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P →
        ∀ s : ℕ, ∫ ω, ((Y ρ ω : ℝ) - ρ * X ω) ^ s ∂P =
          ∑ k ∈ Finset.range (s + 1),
            ρ ^ k * (∫ ω, X ω ^ k ∂P) * (Nat.stirlingSecondAssoc2 s k : ℝ))) := by
  let μX : Measure ℝ := expMeasure (1 : ℝ)
  have hμX_prob : IsProbabilityMeasure μX := isProbabilityMeasure_expMeasure one_pos
  have hμX_nn : 0 ≤ᵐ[μX] (id : ℝ → ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure (1 : ℝ)).mono fun _ hx ↦ hx.le
  obtain ⟨Ω, mΩ, P, hP, X, Y, hX_meas, hX_law, hX_nn, hcond⟩ :=
    exists_cox_hasCondDistrib_family μX hμX_nn
  have hμX_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μX := fun k ↦
    TauCeti.Probability.integrable_pow_expMeasure one_pos k
  have hμX_mom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂μX = (k ! : ℝ) := fun k ↦ by
    rw [TauCeti.Probability.integral_pow_expMeasure one_pos k, one_pow, div_one]
  have hmap_eq : (((P.map X).toProbabilityMeasure : ProbabilityMeasure ℝ) : Measure ℝ) = μX := by
    rw [← hX_law.map_eq]; simp
  have hcarl :
      SatisfiesCarlemanSeries
        (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂((P.map X).toProbabilityMeasure :
          ProbabilityMeasure ℝ))) := by
    refine ProbabilityTheory.satisfiesCarlemanSeries_of_le_two_mul_pow
      (m := fun k ↦ ∫ x : ℝ, x ^ k ∂((P.map X).toProbabilityMeasure : ProbabilityMeasure ℝ))
      (A := 1) one_pos fun n _ ↦ ?_
    rw [hmap_eq, hμX_mom (2 * n)]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hfac_nat : (2 * n)! ≤ (2 * n) ^ (2 * n) := by
      simpa only [Nat.descFactorial_self] using Nat.descFactorial_le_pow (2 * n) (2 * n)
    have hfac_real : ((2 * n)! : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
      exact_mod_cast hfac_nat
    simpa [one_mul, Nat.cast_mul, Nat.cast_ofNat] using hfac_real
  have hdet : IsMomentDeterminate ((P.map X).toProbabilityMeasure) := by
    refine ProbabilityTheory.isMomentDeterminate_of_carleman (fun k ↦ ?_) hcarl
    rw [hmap_eq]
    exact hμX_int k
  have hnondeg : P.map X ≠ Measure.dirac (∫ ω, X ω ∂P) := by
    intro hdir
    have hsing := congrArg (fun ν : Measure ℝ ↦ ν {∫ ω, X ω ∂P}) hdir
    rw [hX_law.map_eq] at hsing
    let _ : NullSingletonClass μX := TauCeti.Probability.nullSingletonClass_expMeasure (1 : ℝ)
    simp at hsing
  have hX_mom : ∀ s : ℕ, ∫ ω, X ω ^ s ∂P = (s ! : ℝ) := fun s ↦ by
    rw [← integral_map hX_meas.aemeasurable (continuous_pow s).aestronglyMeasurable,
      hX_law.map_eq, hμX_mom s]
  have hcond_ev : ∀ᶠ ρ in atTop, HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P :=
    (eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦ hcond ρ hρ
  exact ⟨Ω, mΩ, P, hP, X, Y, hX_meas.aemeasurable, hX_nn, hdet, hcond, hnondeg, hX_mom,
    theorem2 hX_meas.aemeasurable hX_nn hdet hcond_ev⟩

end Papers.arxiv_2502_08274
