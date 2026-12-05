module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Concentration.Serfling
public import PaperLib.Probability.GaussianTail.LatticeCoverage
public import TauCeti.Analysis.InnerProductSpace.BilinearNet
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concentration Inequalities for Differentially Private Gaussian Sampling

This module formalizes the concentration inequalities of Appendix B of *Optimal Differentially
Private Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms:
1. Hypergeometric concentration (`hypergeometric_concentration_ge`,
   `hypergeometric_concentration_gt`, `powersetCard_inter_concentration_ge`,
   `powersetCard_inter_concentration_gt`).
2. Chi-squared and isotropic Gaussian norm tail bounds (`chiSquaredMeasure_sub_ge_le_of_beta`,
   `chiSquaredMeasure_ge_le_exp`, `stdGaussian_norm_sq_ge_le_exp`,
   `multivariateGaussian_zero_one_norm_sq_ge_le_exp`).
3. Hanson–Wright inequality (`c_hw`, `hanson_wright_ge`, `hanson_wright_gt`,
   `hanson_wright_gaussian_ge`, `hanson_wright_gaussian_gt`).
4. Gaussian sample covariance spectral concentration (`empCovMatrix`, `c_spec_conc`,
   `gaussian_sample_cov_opNorm_sub_one_gt_le`, `gaussian_sample_cov_opNorm_sub_one_le_ge`).

## Main declarations

- `Papers.arxiv_2503_01766.hypergeometric_concentration_ge`,
  `Papers.arxiv_2503_01766.powersetCard_inter_concentration_gt`.
- `Papers.arxiv_2503_01766.chiSquaredMeasure_sub_ge_le_of_beta`,
  `Papers.arxiv_2503_01766.chiSquaredMeasure_ge_le_exp`,
  `Papers.arxiv_2503_01766.multivariateGaussian_zero_one_norm_sq_ge_le_exp`.
- `Papers.arxiv_2503_01766.c_hw`, `Papers.arxiv_2503_01766.hanson_wright_gaussian_gt`.
- `Papers.arxiv_2503_01766.empCovMatrix`, `Papers.arxiv_2503_01766.c_spec_conc`,
  `Papers.arxiv_2503_01766.gaussian_sample_cov_opNorm_sub_one_gt_le`,
  `Papers.arxiv_2503_01766.gaussian_sample_cov_opNorm_sub_one_le_ge`.

## Source correspondence

`prob_facts.tex`: `\label{fact:hyp_geom_conc}`, `\label{fact:gaussian_spec_conc}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Matrix TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Hypergeometric Concentration -/
section HypergeometricConcentration
private lemma hypergeometric_serfling_exp_le {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (t : ℝ) :
    Real.exp (-2 * (t * (n : ℝ)) ^ 2 / ((n : ℝ) * (1 - ((n : ℝ) - 1) / (N : ℝ)))) ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hn1.trans hnN)
  have hnN' : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hfac_pos : 0 < 1 - ((n : ℝ) - 1) / (N : ℝ) := by rw [sub_pos, div_lt_one hN_pos]; linarith
  have hfac_le : 1 - ((n : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    have : 0 ≤ ((n : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le; linarith
  rw [show -2 * (t * (n : ℝ)) ^ 2 / ((n : ℝ) * (1 - ((n : ℝ) - 1) / (N : ℝ))) =
      -(2 * (t * (n : ℝ)) ^ 2 / ((n : ℝ) * (1 - ((n : ℝ) - 1) / (N : ℝ)))) by ring,
    show -2 * t ^ 2 * (n : ℝ) = -(2 * (t * (n : ℝ)) ^ 2 / (n : ℝ)) by field_simp [hn_pos.ne'],
    neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos hfac_pos)
    (mul_le_of_le_one_right hn_pos.le hfac_le)
/-- **Hypergeometric concentration inequality** (`≥` threshold). -/
theorem hypergeometric_concentration_ge {N k n : ℕ}
    (hk : k ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (hypergeometricMeasure N k n).real {y : ℕ | t ≤ |(y : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hset : {y : ℕ | t ≤ |(y : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} =
      {y : ℕ | t * (n : ℝ) ≤ |(y : ℝ) - (n : ℝ) * ((k : ℝ) / (N : ℝ))|} := by
    ext y; simp only [Set.mem_ofPred_eq]
    rw [show (y : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ) =
      ((y : ℝ) - (n : ℝ) * ((k : ℝ) / (N : ℝ))) / (n : ℝ) by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
  rw [hset]
  exact (hypergeometricMeasure_serfling_tail hk hn1 hnN (mul_nonneg ht hn_pos.le)).trans
    (mul_le_mul_of_nonneg_left (hypergeometric_serfling_exp_le hn1 hnN t) zero_le_two)
/-- **Hypergeometric concentration inequality** (`>` threshold). -/
theorem hypergeometric_concentration_gt {N k n : ℕ}
    (hk : k ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (hypergeometricMeasure N k n).real {y : ℕ | t < |(y : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hk hnN
  exact (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans (hypergeometric_concentration_ge hk hn1 hnN ht)
/-- **Hypergeometric concentration via `HasLaw`** (`≥` threshold). -/
theorem HasLaw.hypergeometric_concentration_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → ℕ} {N k n : ℕ} (hy : HasLaw y (hypergeometricMeasure N k n) P)
    (hk : k ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(y ω : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  rw [show P.real {ω | t ≤ |(y ω : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} =
      (hypergeometricMeasure N k n).real {m : ℕ | t ≤ |(m : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} by
    rw [← hy.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hy.aemeasurable MeasurableSet.of_discrete]; rfl]
  exact Papers.arxiv_2503_01766.hypergeometric_concentration_ge hk hn1 hnN ht
/-- **Hypergeometric concentration via `HasLaw`** (`>` threshold). -/
theorem HasLaw.hypergeometric_concentration_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → ℕ} {N k n : ℕ} (hy : HasLaw y (hypergeometricMeasure N k n) P)
    (hk : k ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |(y ω : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  rw [show P.real {ω | t < |(y ω : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} =
      (hypergeometricMeasure N k n).real {m : ℕ | t < |(m : ℝ) / (n : ℝ) - (k : ℝ) / (N : ℝ)|} by
    rw [← hy.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hy.aemeasurable MeasurableSet.of_discrete]; rfl]
  exact Papers.arxiv_2503_01766.hypergeometric_concentration_gt hk hn1 hnN ht
/-- **Hypergeometric concentration for uniform subset sampling (`Finset.powersetCard`)** (`≥`). -/
theorem powersetCard_inter_concentration_ge {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (A B : Finset α) {n : ℕ} (hn1 : 1 ≤ n) (hnA : n ≤ A.card) {t : ℝ} (ht : 0 ≤ t) :
    (uniformOn (A.powersetCard n : Set (Finset α))).real {R : Finset α |
          t ≤ |((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let x : α → ℝ := fun u ↦ if u ∈ B then 1 else 0
  have hx : ∀ u ∈ A, (0 : ℝ) ≤ x u ∧ x u ≤ 1 := fun u _ ↦ by dsimp [x]; split_ifs <;> norm_num
  have hsum : ∀ Q : Finset α, ∑ u ∈ Q, x u = ((Q ∩ B).card : ℝ) := fun Q ↦ by simp [x]
  have hset : {R : Finset α |
        t ≤ |((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ)|} =
      {R : Finset α |
        t * (n : ℝ) ≤ |(∑ u ∈ R, x u) - (n : ℝ) * ((∑ u ∈ A, x u) / (A.card : ℝ))|} := by
    ext R; simp only [Set.mem_ofPred_eq, hsum]
    rw [show ((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ) =
      (((R ∩ B).card : ℝ) - (n : ℝ) * (((A ∩ B).card : ℝ) / (A.card : ℝ))) / (n : ℝ) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
  rw [hset]
  have hserf := powersetCard_serfling_tail hn1 hnA zero_le_one hx (mul_nonneg ht hn_pos.le)
  rw [sub_zero, one_pow, mul_one] at hserf
  exact hserf.trans (mul_le_mul_of_nonneg_left (hypergeometric_serfling_exp_le hn1 hnA t)
    zero_le_two)
/-- **Hypergeometric concentration for uniform subset sampling (`Finset.powersetCard`)** (`>`). -/
theorem powersetCard_inter_concentration_gt {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (A B : Finset α) {n : ℕ} (hn1 : 1 ≤ n) (hnA : n ≤ A.card) {t : ℝ} (ht : 0 ≤ t) :
    (uniformOn (A.powersetCard n : Set (Finset α))).real {R : Finset α |
          t < |((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let x : α → ℝ := fun u ↦ if u ∈ B then 1 else 0
  have hx : ∀ u ∈ A, (0 : ℝ) ≤ x u ∧ x u ≤ 1 := fun u _ ↦ by dsimp [x]; split_ifs <;> norm_num
  have hsum : ∀ Q : Finset α, ∑ u ∈ Q, x u = ((Q ∩ B).card : ℝ) := fun Q ↦ by simp [x]
  have hset : {R : Finset α |
        t < |((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ)|} =
      {R : Finset α |
        t * (n : ℝ) < |(∑ u ∈ R, x u) - (n : ℝ) * ((∑ u ∈ A, x u) / (A.card : ℝ))|} := by
    ext R; simp only [Set.mem_ofPred_eq, hsum]
    rw [show ((R ∩ B).card : ℝ) / (n : ℝ) - ((A ∩ B).card : ℝ) / (A.card : ℝ) =
      (((R ∩ B).card : ℝ) - (n : ℝ) * (((A ∩ B).card : ℝ) / (A.card : ℝ))) / (n : ℝ) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos]
  rw [hset]
  have hserf := powersetCard_serfling_tail_lt hn1 hnA zero_le_one hx (mul_nonneg ht hn_pos.le)
  rw [sub_zero, one_pow, mul_one] at hserf
  exact hserf.trans (mul_le_mul_of_nonneg_left (hypergeometric_serfling_exp_le hn1 hnA t)
    zero_le_two)
end HypergeometricConcentration

/-! ### 2. Chi-Squared and Isotropic Gaussian Norm Concentration -/
section ChiSquaredAndGaussianTail
/-- **Laurent–Massart chi-squared upper tail in quantile form**. -/
theorem chiSquaredMeasure_sub_ge_le_of_beta {k : ℝ} (hk : 0 ≤ k) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (chiSquaredMeasure k).real
        {x : ℝ | 2 * Real.sqrt (k * Real.log (1 / β)) + 2 * Real.log (1 / β) ≤ x - k} ≤ β := by
  let knn : ℝ≥0 := ⟨k, hk⟩
  have hknn : (knn : ℝ) = k := rfl
  have hsg := (hasTwoSidedSubGammaMGF_iff.mp (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure knn)).1
  have hq := hsg.measureReal_ge_quantile_le (Or.inr (by norm_num : (0 : ℝ≥0) < 2))
    (Real.log_nonneg (one_le_div hβ0 |>.mpr hβ1))
  have hsqrt : Real.sqrt (2 * ((2 * knn : ℝ≥0) : ℝ) * Real.log (1 / β)) =
      2 * Real.sqrt (k * Real.log (1 / β)) := by
    change Real.sqrt (2 * (2 * k) * Real.log (1 / β)) = _
    rw [show 2 * (2 * k) * Real.log (1 / β) = (2 : ℝ) ^ 2 * (k * Real.log (1 / β)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hexp : Real.exp (-Real.log (1 / β)) = β := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hβ0]
  rw [hsqrt, hexp, NNReal.coe_ofNat, hknn] at hq; exact hq
/-- **Laurent–Massart chi-squared upper tail via `HasLaw`** (quantile form). -/
theorem HasLaw.chiSquared_sub_ge_le_of_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k : ℝ} (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    P.real {ω | 2 * Real.sqrt (k * Real.log (1 / β)) + 2 * Real.log (1 / β) ≤ X ω - k} ≤ β := by
  have hmeas : MeasurableSet
      {x : ℝ | 2 * Real.sqrt (k * Real.log (1 / β)) + 2 * Real.log (1 / β) ≤ x - k} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const)
  rw [show P.real {ω | 2 * Real.sqrt (k * Real.log (1 / β)) + 2 * Real.log (1 / β) ≤ X ω - k} =
      (chiSquaredMeasure k).real
        {x : ℝ | 2 * Real.sqrt (k * Real.log (1 / β)) + 2 * Real.log (1 / β) ≤ x - k} by
    rw [← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]; rfl]
  exact chiSquaredMeasure_sub_ge_le_of_beta hk hβ0 hβ1
private lemma laurent_massart_inv_threshold_eq {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) :
    let s := (Real.sqrt (2 * t - k) - Real.sqrt k) ^ 2 / 4
    2 * Real.sqrt (k * s) + 2 * s = t - k := by
  intro s
  have h2tk : k ≤ 2 * t - k := by linarith
  have hdiff_nn : 0 ≤ Real.sqrt (2 * t - k) - Real.sqrt k :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt h2tk)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hks : Real.sqrt (k * s) = Real.sqrt k * (Real.sqrt (2 * t - k) - Real.sqrt k) / 2 := by
    dsimp only [s]
    rw [Real.sqrt_mul hk, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hdiff_nn, hsqrt4, mul_div_assoc]
  rw [hks]; dsimp only [s]; nlinarith [Real.sq_sqrt (hk.trans h2tk), Real.sq_sqrt hk]
/-- **Laurent–Massart chi-squared upper tail in threshold form**. -/
theorem chiSquaredMeasure_ge_le_exp {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) :
    (chiSquaredMeasure k).real {x : ℝ | t ≤ x} ≤
      Real.exp (-((Real.sqrt (2 * t - k) - Real.sqrt k) ^ 2) / 4) := by
  let knn : ℝ≥0 := ⟨k, hk⟩
  have hknn : (knn : ℝ) = k := rfl
  have hsg := (hasTwoSidedSubGammaMGF_iff.mp (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure knn)).1
  set s : ℝ := (Real.sqrt (2 * t - k) - Real.sqrt k) ^ 2 / 4
  have hq := hsg.measureReal_ge_quantile_le (Or.inr (by norm_num : (0 : ℝ≥0) < 2))
    (by dsimp [s]; positivity : 0 ≤ s)
  have hsqrt : Real.sqrt (2 * ((2 * knn : ℝ≥0) : ℝ) * s) = 2 * Real.sqrt (k * s) := by
    change Real.sqrt (2 * (2 * k) * s) = _
    rw [show 2 * (2 * k) * s = (2 : ℝ) ^ 2 * (k * s) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hset : {x : ℝ | Real.sqrt (2 * ((2 * knn : ℝ≥0) : ℝ) * s) + (2 : ℝ≥0) * s ≤ x - (knn : ℝ)} =
      {x : ℝ | t ≤ x} := by
    ext x; simp only [Set.mem_ofPred_eq, hsqrt, NNReal.coe_ofNat, hknn]
    rw [laurent_massart_inv_threshold_eq hk hkt]; exact sub_le_sub_iff_right k
  rw [hset, hknn, show -s = -((Real.sqrt (2 * t - k) - Real.sqrt k) ^ 2) / 4 by dsimp [s]; ring]
    at hq
  exact hq
/-- **Laurent–Massart chi-squared upper tail via `HasLaw`** (threshold form). -/
theorem HasLaw.chiSquared_ge_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k t : ℝ} (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) (hkt : k ≤ t) :
    P.real {ω | t ≤ X ω} ≤ Real.exp (-((Real.sqrt (2 * t - k) - Real.sqrt k) ^ 2) / 4) := by
  have hmeas : MeasurableSet {x : ℝ | t ≤ x} := measurableSet_le measurable_const measurable_id
  rw [show P.real {ω | t ≤ X ω} = (chiSquaredMeasure k).real {x : ℝ | t ≤ x} by
    rw [← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]; rfl]
  exact chiSquaredMeasure_ge_le_exp hk hkt
/-- **Squared Euclidean norm tail bound for `stdGaussian`**. -/
theorem stdGaussian_norm_sq_ge_le_exp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}
    (ht : (Module.finrank ℝ E : ℝ) ≤ t) : (stdGaussian E).real {y : E | t ≤ ‖y‖ ^ 2} ≤
      Real.exp (-((Real.sqrt (2 * t - (Module.finrank ℝ E : ℝ)) -
        Real.sqrt (Module.finrank ℝ E : ℝ)) ^ 2) / 4) :=
  HasLaw.chiSquared_ge_le_exp ⟨by fun_prop, stdGaussian_map_norm_sq E⟩ (Nat.cast_nonneg _) ht
/-- **Squared Euclidean norm tail bound for `stdGaussian` via `HasLaw`**. -/
theorem HasLaw.stdGaussian_norm_sq_ge_le_exp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y : Ω → E}
    (hY : HasLaw Y (stdGaussian E) P) {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) ≤ t) :
    P.real {ω | t ≤ ‖Y ω‖ ^ 2} ≤ Real.exp (-((Real.sqrt (2 * t - (Module.finrank ℝ E : ℝ)) -
        Real.sqrt (Module.finrank ℝ E : ℝ)) ^ 2) / 4) :=
  HasLaw.chiSquared_ge_le_exp hY.norm_sq_stdGaussian (Nat.cast_nonneg _) ht
/-- **Squared Euclidean norm tail bound for `multivariateGaussian 0 1`** on `EuclideanSpace ℝ ι`. -/
theorem multivariateGaussian_zero_one_norm_sq_ge_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : (Fintype.card ι : ℝ) ≤ t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).real
        {y : EuclideanSpace ℝ ι | t ≤ ‖y‖ ^ 2} ≤
      Real.exp (-((Real.sqrt (2 * t - (Fintype.card ι : ℝ)) -
        Real.sqrt (Fintype.card ι : ℝ)) ^ 2) / 4) := by
  rw [multivariateGaussian_zero_one]
  simpa [finrank_euclideanSpace] using
    stdGaussian_norm_sq_ge_le_exp (EuclideanSpace ℝ ι) (by simpa [finrank_euclideanSpace] using ht)
end ChiSquaredAndGaussianTail

/-! ### 3. Hanson–Wright Inequality -/
section HansonWright
/-- Absolute constant $c_{\mathrm{hw}} = 1 / 2048 > 0$ in the Hanson–Wright inequality. -/
def c_hw : ℝ := 1 / 2048
/-- Unfolding identity for `c_hw`. -/
theorem c_hw_def : c_hw = 1 / 2048 := rfl
/-- Positivity of the Hanson–Wright constant `c_hw`. -/
theorem c_hw_pos : 0 < c_hw := by norm_num [c_hw]
/-- **Hanson–Wright inequality** (weak `≥ t` threshold). -/
theorem hanson_wright_ge {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {P : Measure Ω} {A : Matrix n n ℝ} (hA : A ≠ 0) {X : n → Ω → ℝ}
    {K : ℝ≥0} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) (K ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤ 2 * Real.exp (-c_hw *
        min (t ^ 2 / ((K : ℝ) ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hK2 : (0 : ℝ) < ((K ^ 2 : ℝ≥0) : ℝ) := by
    push_cast; exact sq_pos_of_pos (NNReal.coe_pos.mpr hK)
  simpa only [c_hw_def, NNReal.coe_pow, ← pow_mul] using
    hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF hX hK2 hA ht
/-- **Hanson–Wright inequality** (strict `> t` threshold). -/
theorem hanson_wright_gt {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n n ℝ} (hA : A ≠ 0) {X : n → Ω → ℝ}
    {K : ℝ≥0} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) (K ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤ 2 * Real.exp (-c_hw *
        min (t ^ 2 / ((K : ℝ) ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans (hanson_wright_ge hA hK hindep hX ht)
/-- **Gaussian Hanson–Wright inequality** (weak `≥ t` threshold). -/
theorem hanson_wright_gaussian_ge {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {P : Measure Ω} {A : Matrix n n ℝ} (hA : A ≠ 0) {G : n → Ω → ℝ}
    (hindep : iIndepFun G P) (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A G ω - A.trace|} ≤ 2 * Real.exp (-c_hw *
        min (t ^ 2 / ∑ i : n, ∑ j : n, A i j ^ 2) (t / ‖A‖)) := by
  have hX : ∀ i, HasSubgaussianMGF (G i) ((1 : ℝ≥0) ^ 2) P := fun i ↦ by
    simpa using hasSubgaussianMGF_of_hasLaw_gaussianReal (hG i)
  have hint_eq : ∫ ω', quadForm A G ω' ∂P = A.trace := by
    rw [integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hX i).integrable)
      (fun i ↦ ((hX i).memLp 2).integrable_sq)
      (fun i ↦ by rw [(hG i).integral_eq, integral_id_gaussianReal])]
    have hsq : ∀ i : n, ∫ ω, G i ω ^ 2 ∂P = 1 := fun i ↦ by
      have hchi : HasLaw (fun ω ↦ G i ω ^ 2) (chiSquaredMeasure 1) P := by
        simpa [Function.comp_def] using (HasLaw.mk (by fun_prop) gaussianReal_map_sq).comp (hG i)
      rw [hchi.integral_eq, integral_id_chiSquaredMeasure zero_le_one]
    simp [Matrix.trace, Matrix.diag, hsq]
  simpa only [hint_eq, NNReal.coe_one, one_pow, one_mul] using
    hanson_wright_ge hA zero_lt_one hindep hX ht
/-- **Gaussian Hanson–Wright inequality** (strict `> t` threshold). -/
theorem hanson_wright_gaussian_gt {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n n ℝ} (hA : A ≠ 0) {G : n → Ω → ℝ}
    (hindep : iIndepFun G P) (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |quadForm A G ω - A.trace|} ≤ 2 * Real.exp (-c_hw *
        min (t ^ 2 / ∑ i : n, ∑ j : n, A i j ^ 2) (t / ‖A‖)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans (hanson_wright_gaussian_ge hA hindep hG ht)
end HansonWright

/-! ### 4. Sample Covariance Concentration of Standard Gaussian -/
section SampleCovarianceConcentration
/-- Empirical second-moment matrix $\widehat{\Sigma} = \frac{1}{n} \sum_{i=1}^n X_i X_i^\top$. -/
def empCovMatrix {n : ℕ} {d : Type*} (X : Fin n → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp
/-- Unfolding identity for `empCovMatrix`. -/
theorem empCovMatrix_def {n : ℕ} {d : Type*} (X : Fin n → EuclideanSpace ℝ d) :
    empCovMatrix X = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp := rfl
/-- Entrywise formula for `empCovMatrix`. -/
@[simp] theorem empCovMatrix_apply {n : ℕ} {d : Type*} (X : Fin n → EuclideanSpace ℝ d) (j k : d) :
    empCovMatrix X j k = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k := by
  simp [empCovMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
/-- `empCovMatrix X` is symmetric. -/
theorem isSymm_empCovMatrix {n : ℕ} {d : Type*} (X : Fin n → EuclideanSpace ℝ d) :
    (empCovMatrix X).IsSymm := by ext j k; simp [empCovMatrix_apply, mul_comm]
/-- Quadratic form of `empCovMatrix X - 1` on a unit vector `u : EuclideanSpace ℝ d` (`1 ≤ n`). -/
theorem inner_empCovMatrix_sub_one_self {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (hn : 1 ≤ n) (X : Fin n → EuclideanSpace ℝ d) {u : EuclideanSpace ℝ d} (hu : ‖u‖ = 1) :
    ⟪u, (empCovMatrix X - 1).toEuclideanLin u⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪u, X i⟫ ^ 2 - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_sq : ∑ j : d, u j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have h1 : ⟪u, (empCovMatrix X - 1).toEuclideanLin u⟫ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - ∑ j : d, u j ^ 2 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; congr 1
    · simp only [Matrix.mulVec, dotProduct, empCovMatrix_apply]
      calc
        ∑ j : d, (∑ k : d, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k) * u k) * u j
            = ∑ j : d, ∑ k : d, ∑ i : Fin n, (n : ℝ)⁻¹ * ((X i j * u j) * (X i k * u k)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ j : d, X i j * u j) ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
              simp_rw [Finset.sum_comm (t := Finset.univ (α := Fin n))]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, X i⟫ ^ 2 := rfl
    · exact Finset.sum_congr rfl fun j _ ↦ (sq (u j)).symm
  rw [h1, hu_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one, mul_sub, inv_mul_cancel₀ hn0]
private lemma symmetric_opNorm_le_of_unit_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (hT : ∀ x y : E, ⟪y, T x⟫ = ⟪x, T y⟫)
    {α : ℝ} (hα : 0 ≤ α) (hquad : ∀ x : E, ‖x‖ = 1 → |⟪x, T x⟫| ≤ α) : ‖T‖ ≤ α := by
  have hquad_all : ∀ w : E, |⟪w, T w⟫| ≤ α * ‖w‖ ^ 2 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · let u : E := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by
        simpa only [u, RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hw
      have hw_eq : w = ‖w‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      have hinner : ⟪w, T w⟫ = ‖w‖ ^ 2 * ⟪u, T u⟫ := by
        conv_lhs => rw [hw_eq]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖), mul_comm]
      exact mul_le_mul_of_nonneg_right (hquad u hu) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hα fun x hx ↦ ?_
  by_cases hTx : T x = 0
  · simp [hTx, hα]
  · let y : E := ‖T x‖⁻¹ • T x
    have hy : ‖y‖ = 1 := by
      simpa only [y, RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hTx
    have hinner : ⟪y, T x⟫ = ‖T x‖ := by
      dsimp only [y]; rw [real_inner_smul_self_left]; field_simp [(norm_pos_iff.mpr hTx).ne']
    have hpol : ⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫ = 4 * ⟪y, T x⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]; linarith [hT x y]
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
      have h1 := norm_add_sq_real x y; have h2 := norm_sub_sq_real x y
      rw [hx, hy] at h1 h2; linarith
    have h4 : 4 * ‖T x‖ ≤ 4 * α := calc
      4 * ‖T x‖ = 4 * ⟪y, T x⟫ := by rw [hinner]
      _ ≤ |4 * ⟪y, T x⟫| := le_abs_self _
      _ = |⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫| := by rw [← hpol]
      _ ≤ |⟪x + y, T (x + y)⟫| + |⟪x - y, T (x - y)⟫| := abs_sub _ _
      _ ≤ α * ‖x + y‖ ^ 2 + α * ‖x - y‖ ^ 2 :=
          add_le_add (hquad_all (x + y)) (hquad_all (x - y))
      _ = 4 * α := by nlinarith
    linarith
private lemma symmetric_opNorm_le_two_mul_of_isCover_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (hT : ∀ x y : E, ⟪y, T x⟫ = ⟪x, T y⟫)
    {N : Set E} (hNs : N ⊆ sphere (0 : E) 1) (hcover : IsCover (1 / 4 : ℝ≥0) (sphere (0 : E) 1) N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ N, |⟪u, T u⟫| ≤ M) : ‖T‖ ≤ 2 * M := by
  have hunit : ∀ x : E, ‖x‖ = 1 → |⟪x, T x⟫| ≤ M + (1 / 2 : ℝ) * ‖T‖ := fun x hx ↦ by
    obtain ⟨u, huN, hxu⟩ := hcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hx)
    have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
    have herr := T.abs_real_inner_sub_le hx.le hu.le hxu hxu
    have htri := abs_sub_abs_le_abs_sub ⟪x, T x⟫ ⟪u, T u⟫
    have hsample := hM u huN
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num] at herr; linarith
  linarith [symmetric_opNorm_le_of_unit_quad T hT (by positivity) hunit]
private lemma hasLaw_inner_stdGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasLaw X (stdGaussian E) P) {u : E} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ ⟪u, X ω⟫) (gaussianReal 0 1) P := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have hmap : (stdGaussian E).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, show ‖L‖ = 1 by rw [innerSL_apply_norm, hu],
      one_pow, Real.toNNReal_one]
  exact (HasLaw.mk L.continuous.measurable.aemeasurable hmap).fun_comp hX
/-- Absolute constant $c_{\mathrm{spec}} = 12 > 0$ in the Gaussian sample covariance bound. -/
def c_spec_conc : ℝ := 12
/-- Unfolding identity for `c_spec_conc`. -/
theorem c_spec_conc_def : c_spec_conc = 12 := rfl
/-- Positivity of `c_spec_conc`. -/
theorem c_spec_conc_pos : 0 < c_spec_conc := by norm_num [c_spec_conc]
/-- **Gaussian sample covariance spectral concentration** (upper tail). -/
theorem gaussian_sample_cov_opNorm_sub_one_gt_le {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ d} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (stdGaussian (EuclideanSpace ℝ d)) P) {u : ℝ} (hu : 0 ≤ u) : P.real {ω |
        c_spec_conc * (Real.sqrt (((Fintype.card d : ℝ) + u) / (n : ℝ)) +
          ((Fintype.card d : ℝ) + u) / (n : ℝ)) <
        ‖empCovMatrix (fun i ↦ X i ω) - 1‖} ≤ 2 * Real.exp (-u) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set dim : ℕ := Fintype.card d; set s : ℝ := 3 * (dim : ℝ) + u
  have hs_nn : 0 ≤ s := by dsimp [s]; positivity
  obtain ⟨N, hNs, hNcover, hNc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ d)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNc' : (N.card : ℝ) ≤ (9 : ℝ) ^ dim := by
    rw [finrank_euclideanSpace] at hNc; norm_num at hNc; exact hNc
  have h9 : (9 : ℝ) ^ dim ≤ Real.exp (3 * (dim : ℝ)) := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h9e : (9 : ℝ) ≤ Real.exp 3 := by
      rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he1 3)
    calc
      (9 : ℝ) ^ dim ≤ (Real.exp 3) ^ dim := pow_le_pow_left₀ (by norm_num) h9e dim
      _ = Real.exp (3 * (dim : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  set q : ℝ := 2 * Real.sqrt (s / (n : ℝ)) + 2 * (s / (n : ℝ))
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have h2q_le : 2 * q ≤ c_spec_conc *
      (Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) + ((dim : ℝ) + u) / (n : ℝ)) := by
    have hs_le : s / (n : ℝ) ≤ 3 * (((dim : ℝ) + u) / (n : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by dsimp [s]; linarith) hn_pos.le
    have hsq_le : Real.sqrt (s / (n : ℝ)) ≤ 2 * Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) := calc
      Real.sqrt (s / (n : ℝ)) ≤ Real.sqrt (3 * (((dim : ℝ) + u) / (n : ℝ))) :=
        Real.sqrt_le_sqrt hs_le
      _ = Real.sqrt 3 * Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) := Real.sqrt_mul (by positivity) _
      _ ≤ 2 * Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left zero_le_two]; norm_num)
          (Real.sqrt_nonneg _)
    have hsq_nn : 0 ≤ Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) := Real.sqrt_nonneg _
    dsimp [q, c_spec_conc]; linarith
  have hbad : {ω |
        c_spec_conc * (Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) + ((dim : ℝ) + u) / (n : ℝ)) <
          ‖empCovMatrix (fun i ↦ X i ω) - 1‖} ⊆
      ⋃ v ∈ N, {ω | q < |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪v, X i ω⟫ ^ 2 - 1)|} := by
    intro ω hω; by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon hω
    let M : Matrix d d ℝ := empCovMatrix (fun i ↦ X i ω) - 1
    have hMsymm : M.IsSymm := (isSymm_empCovMatrix _).sub Matrix.isSymm_one
    let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
      LinearMap.toContinuousLinearMap M.toEuclideanLin
    have hTsymm : ∀ x y : EuclideanSpace ℝ d, ⟪y, T x⟫ = ⟪x, T y⟫ := fun x y ↦ by
      change ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec,
        dotProduct, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hjk : M k j = M j k := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hMsymm j) k
      rw [hjk]; ring
    have hT_net : ∀ v ∈ N, |⟪v, T v⟫| ≤ q := fun v hv ↦ by
      change |⟪v, (empCovMatrix (fun i ↦ X i ω) - 1).toEuclideanLin v⟫| ≤ q
      rw [inner_empCovMatrix_sub_one_self hn (fun i ↦ X i ω)
        (mem_sphere_zero_iff_norm.mp (hNs hv))]
      exact hcon v hv
    have hT_le := symmetric_opNorm_le_two_mul_of_isCover_sphere T hTsymm hNs hNcover hq_nn hT_net
    have hM_le : ‖M‖ ≤ 2 * q := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]; exact hT_le
    linarith
  have htail : ∀ v ∈ N,
      P.real {ω | q < |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪v, X i ω⟫ ^ 2 - 1)|} ≤
        2 * Real.exp (-s) := fun v hv ↦ by
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs hv)
    let Y : Fin n → Ω → ℝ := fun i ω ↦ ⟪v, X i ω⟫ ^ 2 - 1
    have hY_indep : iIndepFun Y P :=
      hindep.comp (fun _ x ↦ ⟪v, x⟫ ^ 2 - 1) (fun _ ↦ by fun_prop)
    have hY_sg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasTwoSidedSubGammaMGF (Y i) 2 2 P := fun i _ ↦
      hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hasLaw_inner_stdGaussian (hX i) hv_norm)
    have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin n, Y i ω) ((n : ℝ≥0) * 2) 2 P :=
      (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hY_indep hY_sg).mono (v' := (n : ℝ≥0) * 2)
        (c' := 2) (by simp) (by simp [Finset.sup_const (Finset.univ_nonempty (α := Fin n))])
    have hq_sum := hsum_sg.measureReal_abs_gt_quantile_le hs_nn
    have hset : {ω | q < |(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω|} =
        {ω | Real.sqrt (2 * (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * s) + (2 : ℝ≥0) * s <
          |∑ i : Fin n, Y i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hn_pos, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_ofNat]
      rw [lt_inv_mul_iff₀ hn_pos]
      have hrew : (n : ℝ) * q = Real.sqrt (2 * ((n : ℝ) * 2) * s) + 2 * s := by
        dsimp [q]
        have hsq : (n : ℝ) * (2 * Real.sqrt (s / (n : ℝ))) =
            Real.sqrt (2 * ((n : ℝ) * 2) * s) := by
          rw [show (n : ℝ) * (2 * Real.sqrt (s / (n : ℝ))) =
              Real.sqrt ((2 * (n : ℝ)) ^ 2) * Real.sqrt (s / (n : ℝ)) by
                rw [Real.sqrt_sq (by positivity)]; ring,
            ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; field_simp [hn_pos.ne']
        have hlin : (n : ℝ) * (2 * (s / (n : ℝ))) = 2 * s := by field_simp [hn_pos.ne']
        linarith
      rw [hrew]
    rwa [hset]
  calc
    P.real {ω |
        c_spec_conc * (Real.sqrt (((dim : ℝ) + u) / (n : ℝ)) + ((dim : ℝ) + u) / (n : ℝ)) <
          ‖empCovMatrix (fun i ↦ X i ω) - 1‖}
        ≤ P.real (⋃ v ∈ N, {ω | q < |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪v, X i ω⟫ ^ 2 - 1)|}) :=
      measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ∑ v ∈ N, P.real {ω | q < |(n : ℝ)⁻¹ * ∑ i : Fin n, (⟪v, X i ω⟫ ^ 2 - 1)|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, 2 * Real.exp (-s) := Finset.sum_le_sum htail
    _ = 2 * ((N.card : ℝ) * Real.exp (-s)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (Real.exp (3 * (dim : ℝ)) * Real.exp (-s)) := by gcongr; exact hNc'.trans h9
    _ = 2 * Real.exp (-u) := by rw [← Real.exp_add]; dsimp [s]; ring_nf
/-- **Gaussian sample covariance spectral concentration** (high-probability lower bound). -/
theorem gaussian_sample_cov_opNorm_sub_one_le_ge {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ d} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (stdGaussian (EuclideanSpace ℝ d)) P) {u : ℝ} (hu : 0 ≤ u) :
    1 - 2 * Real.exp (-u) ≤ P.real {ω | ‖empCovMatrix (fun i ↦ X i ω) - 1‖ ≤
          c_spec_conc * (Real.sqrt (((Fintype.card d : ℝ) + u) / (n : ℝ)) +
            ((Fintype.card d : ℝ) + u) / (n : ℝ))} := by
  have hmeas_norm : AEMeasurable (fun ω ↦ ‖empCovMatrix (fun i ↦ X i ω) - 1‖) P :=
    (by unfold empCovMatrix; fun_prop :
      Measurable fun (x : Fin n → EuclideanSpace ℝ d) ↦ ‖empCovMatrix x - 1‖).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  set B : ℝ := c_spec_conc * (Real.sqrt (((Fintype.card d : ℝ) + u) / (n : ℝ)) +
    ((Fintype.card d : ℝ) + u) / (n : ℝ))
  have hcompl : {ω | B < ‖empCovMatrix (fun i ↦ X i ω) - 1‖} =
      {ω | ‖empCovMatrix (fun i ↦ X i ω) - 1‖ ≤ B}ᶜ := by ext ω; simp [not_le]
  have hnull : NullMeasurableSet {ω | ‖empCovMatrix (fun i ↦ X i ω) - 1‖ ≤ B} P :=
    hmeas_norm.nullMeasurable measurableSet_Iic
  have hup := gaussian_sample_cov_opNorm_sub_one_gt_le hn hindep hX hu
  change P.real {ω | B < ‖empCovMatrix (fun i ↦ X i ω) - 1‖} ≤ 2 * Real.exp (-u) at hup
  rw [hcompl, measureReal_compl₀ hnull, probReal_univ] at hup; linarith
end SampleCovarianceConcentration

end Papers.arxiv_2503_01766
end
