module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.BernsteinKantorovich

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Simultaneous Confidence Bands (`arXiv:2508.13931v1`, Section 4)

Section 4 and the Section 4 proofs in the Appendix of José A. Adell,
J. T. Alcalá, and C. Sangüesa, *"Random positive linear operators and their applications to
nonparametric statistics"*, `arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2508_13931`.

## Main declarations

* `Papers.arxiv_2508_13931.empiricalBernstein_sub_cdfUnitInterval`,
  `Papers.arxiv_2508_13931.empiricalBernsteinDeriv_sub_iteratedDerivUnitInterval`:
  bias-variance decompositions for $B_m(Y_n) - F$ and $B_m^{(k)}(Y_n) - F^{(k)}$.
* `Papers.arxiv_2508_13931.empiricalBernsteinDeriv_eq_indicator_sum`,
  `Papers.arxiv_2508_13931.norm_bernsteinDerivMap_empiricalCdf_sub_le`:
  alternating indicator-sum expansion of $B_m^{(k)}(Y_n)$ and uniform operator-norm bound
  $\|B_m^{(k)}(Y_n - F)\| \le 2^k (m)_k D_{\mathrm{KS}}(\widehat{P}_n, Q)$.
* `Papers.arxiv_2508_13931.exists_bandDegree`,
  `Papers.arxiv_2508_13931.bandMinDegree`,
  `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernsteinDeriv_sub_gt_le_of_bias`,
  `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernsteinDeriv_sub_gt_le`:
  unconditional existence of the minimal degree $m > \max(k, 1)$ meeting the bias tolerance and
  non-asymptotic simultaneous confidence bands for $F^{(k)}$.
* `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernstein_sub_gt_le`,
  `Papers.arxiv_2508_13931.bandMinDegree_zero_le_of_ditzianTotik_holder`,
  `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernsteinDeriv_one_sub_gt_le`,
  `Papers.arxiv_2508_13931.bandMinDegree_one_le_of_holder`:
  specializations to $k = 0$ ($F$) and $k = 1$ ($F^{(1)}$) with Hölder degree bounds.
* `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernstein_two_sub_id_gt_le`,
  `Papers.arxiv_2508_13931.measureReal_norm_empiricalBernsteinDeriv_two_one_sub_one_gt_le`,
  `Papers.arxiv_2508_13931.integral_sq_empiricalBernstein_two_sub_uniform`,
  `Papers.arxiv_2508_13931.intervalIntegral_mse_empiricalBernstein_two_uniform`:
  sharp degree-$2$ confidence bands, exact quadratic representation, MSE, and MISE for the uniform
  distribution on $[0, 1]$.

## Source correspondence

* `randlindArxiv.tex`:
  `\label{seconf}`, `\label{cente3}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### Bias–Variance Decompositions and Random-Term Norm Bound -/

/-- Order-zero Bernstein derivative operator applied to a continuous distribution function
`cdf Q` on `[0, 1]` coincides with `bernsteinPosLinearMap m (cdfUnitInterval Q hQ)` under standard
Lean axioms. -/
theorem bernsteinDerivMap_zero_cdf_eq (m : ℕ) (Q : Measure ℝ)
    (hQ : ContinuousOn (cdf Q) unitInterval) :
    unitInterval.bernsteinDerivMap m 0 (cdf Q) =
      bernsteinPosLinearMap m (cdfUnitInterval Q hQ) := by
  ext t
  rw [unitInterval.bernsteinDerivMap_apply, iteratedDeriv_zero,
    unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap m (cdfUnitInterval Q hQ)
      (fun u ↦ (cdfUnitInterval_apply Q hQ u).symm) t]

/-- Bias-variance decomposition of the empirical Bernstein distribution estimator:
$B_m(Y_n) - F = B_m(Y_n - F) + (B_m(F) - F)$ on `C(unitInterval, ℝ)` under standard Lean
axioms. -/
theorem empiricalBernstein_sub_cdfUnitInterval {κ : Type*} [Fintype κ] [Nonempty κ]
    (m : ℕ) (x : κ → ℝ) (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) :
    empiricalBernstein m x - cdfUnitInterval Q hQ =
      unitInterval.bernsteinDerivMap m 0 (empiricalCdfOfFintype x - cdf Q) +
        (bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ) := by
  rw [empiricalBernstein_def, unitInterval.bernsteinDerivMap_sub,
    bernsteinDerivMap_zero_cdf_eq m Q hQ]
  abel

/-- Bias-variance decomposition of the $k$-th derivative empirical Bernstein estimator for
$F \in C^k([0, 1])$ and $k < m$:
$B_m^{(k)}(Y_n) - F^{(k)} = B_m^{(k)}(Y_n - F) + (\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}) - F^{(k)})$
under standard Lean axioms. -/
theorem empiricalBernsteinDeriv_sub_iteratedDerivUnitInterval {κ : Type*} [Fintype κ]
    [Nonempty κ] {m k : ℕ} (hm : k < m) (x : κ → ℝ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) :
    empiricalBernsteinDeriv m k x - iteratedDerivUnitInterval k (cdf Q) hF =
      unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x - cdf Q) +
        (((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap m k hm (iteratedDerivUnitInterval k (cdf Q) hF) -
          iteratedDerivUnitInterval k (cdf Q) hF) := by
  rw [empiricalBernsteinDeriv_def, unitInterval.bernsteinDerivMap_sub,
    bernsteinDerivMap_eq_descFactorial_div_pow_smul hm hF]
  abel

private lemma fwdDiff_real_apply (h : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    fwdDiff h f y = f (y + h) - f y := by
  simpa [Finset.sum_range_succ, sub_eq_add_neg, add_comm] using
    fwdDiff_iter_eq_alternating_sum 1 h f y

private lemma indicator_Iic_sub_indicator_Iic {y z u : ℝ} (hyz : y ≤ z) :
    (Set.Iic z).indicator (1 : ℝ → ℝ) u - (Set.Iic y).indicator (1 : ℝ → ℝ) u =
      (Set.Ioc y z).indicator (1 : ℝ → ℝ) u := by
  by_cases huy : u ≤ y
  · have huz : u ≤ z := huy.trans hyz
    have hnot : u ∉ Set.Ioc y z := fun h ↦ h.1.not_ge huy
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, huy, huz, hnot]
  · have hyu : y < u := lt_of_not_ge huy
    by_cases huz : u ≤ z
    · have hmem : u ∈ Set.Ioc y z := ⟨hyu, huz⟩
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, huy, huz, hmem]
    · have hnot : u ∉ Set.Ioc y z := fun h ↦ huz h.2
      simp [Set.indicator_of_notMem, huy, huz, hnot]

/-- First forward difference of the empirical distribution function `empiricalCdfOfFintype x` at
nonnegative step $h \ge 0$, expressed as a sample average of half-open interval indicators
$1_{(y, y + h]}(x_r)$ under standard Lean axioms. -/
theorem fwdDiff_empiricalCdfOfFintype_eq_indicator_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    fwdDiff h (empiricalCdfOfFintype x) y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ r : κ, (Set.Ioc y (y + h)).indicator (1 : ℝ → ℝ) (x r) := by
  rw [fwdDiff_real_apply, empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact indicator_Iic_sub_indicator_Iic (by linarith)

/-- Iterated $k$-th forward difference ($k \ge 1$) of the empirical distribution function at
nonnegative step $h \ge 0$ as an alternating binomial sum of half-open interval indicators under
standard Lean axioms. -/
theorem fwdDiff_iter_empiricalCdfOfFintype_eq_indicator_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    {k : ℕ} (hk : 1 ≤ k) (x : κ → ℝ) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    (fwdDiff h)^[k] (empiricalCdfOfFintype x) y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) *
          ∑ r : κ, (Set.Ioc (y + (j : ℝ) * h) (y + ((j : ℝ) + 1) * h)).indicator
            (1 : ℝ → ℝ) (x r) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, Function.iterate_succ_apply]
  rw [fwdDiff_iter_eq_alternating_sum (k - 1) h (fwdDiff h (empiricalCdfOfFintype x)) y,
    show k - 1 + 1 = k by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fwdDiff_empiricalCdfOfFintype_eq_indicator_sum x hh (y + (j : ℝ) * h)]
  have hshift : y + (j : ℝ) * h + h = y + ((j : ℝ) + 1) * h := by ring
  rw [hshift]
  ring

/-- Alternating binomial-indicator representation of the $k$-th derivative empirical Bernstein
estimator $B_m^{(k)}(Y_n; t)$ for $k \ge 1$ under standard Lean axioms:
$$B_m^{(k)}(Y_n; t) = \frac{(m)_k}{n} \sum_{l = 0}^{m - k} \binom{m - k}{l} t^l (1 - t)^{m - k - l}
  \sum_{j = 0}^{k - 1} \binom{k - 1}{j} (-1)^{k - 1 - j}
  \sum_{r} \mathbf{1}_{((l + j)/m, (l + j + 1)/m]}(x_r).$$ -/
theorem empiricalBernsteinDeriv_eq_indicator_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : κ → ℝ) (t : unitInterval) :
    empiricalBernsteinDeriv m k x t =
      ((m.descFactorial k : ℝ) / (Fintype.card κ : ℝ)) *
        ∑ l ∈ Finset.range (m - k + 1),
          (((m - k).choose l : ℝ) * (t : ℝ) ^ l * (1 - (t : ℝ)) ^ (m - k - l)) *
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) *
              ∑ r : κ, (Set.Ioc (((l : ℝ) + j) / m) (((l : ℝ) + j + 1) / m)).indicator
                (1 : ℝ → ℝ) (x r) := by
  rw [empiricalBernsteinDeriv_eq_sum_fwdDiff, div_eq_mul_inv (m.descFactorial k : ℝ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [fwdDiff_iter_empiricalCdfOfFintype_eq_indicator_sum hk x (by positivity) ((l : ℝ) / m)]
  have h1 : ∀ j : ℕ, (l : ℝ) / m + (j : ℝ) * (1 / (m : ℝ)) = ((l : ℝ) + j) / m :=
    fun j ↦ by ring
  have h2 : ∀ j : ℕ, (l : ℝ) / m + ((j : ℝ) + 1) * (1 / (m : ℝ)) = ((l : ℝ) + j + 1) / m :=
    fun j ↦ by ring
  simp_rw [h1, h2]
  ring

/-- Alternating increment representation of the centered random derivative term
$B_m^{(k)}(Y_n - F; t)$ for $k \ge 1$ under standard Lean axioms. -/
theorem bernsteinDerivMap_empiricalCdf_sub_eq_increment_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : κ → ℝ) (Q : Measure ℝ) (t : unitInterval) :
    unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x - cdf Q) t =
      (m.descFactorial k : ℝ) *
        ∑ l ∈ Finset.range (m - k + 1),
          (((m - k).choose l : ℝ) * (t : ℝ) ^ l * (1 - (t : ℝ)) ^ (m - k - l)) *
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) *
              ((empiricalCdfOfFintype x (((l : ℝ) + j + 1) / m) -
                  empiricalCdfOfFintype x (((l : ℝ) + j) / m)) -
                (cdf Q (((l : ℝ) + j + 1) / m) - cdf Q (((l : ℝ) + j) / m))) := by
  rw [unitInterval.bernsteinDerivMap_apply, unitInterval.iteratedDeriv_bernsteinPoly]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let diffFn : ℝ → ℝ := ⇑(empiricalCdfOfFintype x) - ⇑(cdf Q)
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hiter :
      (fwdDiff (1 / (m : ℝ)))^[k] diffFn ((l : ℝ) / m) =
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) *
          ((empiricalCdfOfFintype x (((l : ℝ) + j + 1) / m) -
              empiricalCdfOfFintype x (((l : ℝ) + j) / m)) -
            (cdf Q (((l : ℝ) + j + 1) / m) - cdf Q (((l : ℝ) + j) / m))) := by
    conv_lhs => rw [hk_eq, Function.iterate_succ_apply]
    rw [fwdDiff_iter_eq_alternating_sum (k - 1) (1 / (m : ℝ))
      (fwdDiff (1 / (m : ℝ)) diffFn) ((l : ℝ) / m), show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [fwdDiff_real_apply]
    simp only [diffFn, Pi.sub_apply]
    have e1 : (l : ℝ) / m + (j : ℝ) * (1 / (m : ℝ)) + 1 / (m : ℝ) = ((l : ℝ) + j + 1) / m := by
      ring
    have e2 : (l : ℝ) / m + (j : ℝ) * (1 / (m : ℝ)) = ((l : ℝ) + j) / m := by ring
    rw [e1, e2]
    ring
  change (fwdDiff (1 / (m : ℝ)))^[k] diffFn ((l : ℝ) / m) * _ * _ * _ = _
  rw [hiter]
  ring

/-- Uniform operator-norm bound $\|B_m^{(k)}(Y_n - F)\| \le 2^k (m)_k D_{\mathrm{KS}}(\widehat{P}_n,
Q)$ bounding the stochastic fluctuation of the $k$-th derivative Bernstein estimator by the
Kolmogorov–Smirnov distance under standard Lean axioms. -/
theorem norm_bernsteinDerivMap_empiricalCdf_sub_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (m k : ℕ) (x : κ → ℝ) (Q : Measure ℝ) :
    ‖unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x - cdf Q)‖ ≤
      (2 : ℝ) ^ k * (m.descFactorial k : ℝ) *
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q := by
  refine unitInterval.norm_bernsteinDerivMap_le m k fun t _ ↦ ?_
  rw [Pi.sub_apply, empiricalCdfOfFintype_def]
  exact ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ Q t

/-! ### Simultaneous Confidence Bands for $F^{(k)}$ -/

/-- Unconditional existence of a Bernstein degree $m > \max(k, 1)$ whose $k$-th order
Bernstein–Kantorovich bias $\|\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}) - F^{(k)}\|$ does not exceed
$\frac{1}{2} l_{k, \alpha}(m) / \sqrt{n}$ for any $F \in C^k([0, 1])$, $\alpha \in (0, 2)$, and
$n \ge 1$, proved under standard Lean axioms. -/
theorem exists_bandDegree (k : ℕ) (Q : Measure ℝ) (hF : ContDiffOn ℝ k (cdf Q) unitInterval)
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, ∃ hm_gt : max k 1 < m,
      ‖((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap m k
            (lt_of_le_of_lt (le_max_left k 1) hm_gt)
            (iteratedDerivUnitInterval k (cdf Q) hF) -
        iteratedDerivUnitInterval k (cdf Q) hF‖ ≤
        bandScale k m α / (2 * Real.sqrt n) := by
  let fk : C(unitInterval, ℝ) := iteratedDerivUnitInterval k (cdf Q) hF
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr hα2)
  let c : ℝ := (2 : ℝ) ^ k * Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt n)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have htend := tendsto_norm_descFactorial_div_pow_smul_bernsteinKantorovichMap_sub_zero k fk
  have hev1 : ∀ᶠ j : ℕ in atTop,
      ‖(((j + k + 1).descFactorial k : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap (j + k + 1) k (by omega) fk - fk‖ < c :=
    htend.eventually (Iio_mem_nhds hc_pos)
  obtain ⟨j, hj1, hj_lt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev1).exists
  refine ⟨j + k + 1, by omega, hj_lt.le.trans ?_⟩
  dsimp [c]
  rw [bandScale_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdesc1 : (1 : ℝ) ≤ ((j + k + 1).descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k ≤ j + k + 1)
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.log (2 / α)) := Real.sqrt_nonneg _
  calc
    (2 : ℝ) ^ k * Real.sqrt (2 * Real.log (2 / α))
      = (2 : ℝ) ^ k * 1 * Real.sqrt (2 * Real.log (2 / α)) := by ring
    _ ≤ (2 : ℝ) ^ k * ((j + k + 1).descFactorial k : ℝ) * Real.sqrt (2 * Real.log (2 / α)) := by
        refine mul_le_mul_of_nonneg_right ?_ hsqrt_nn
        exact mul_le_mul_of_nonneg_left hdesc1 (by positivity)

/-- Minimal Bernstein degree $m > \max(k, 1)$ satisfying the $k$-th derivative confidence-band bias
condition $\|\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}) - F^{(k)}\| \le l_{k, \alpha}(m) / (2 \sqrt{n})$,
defined under standard Lean axioms via `Nat.find`. -/
noncomputable def bandMinDegree (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_bandDegree k Q hF α hα0 hα2 n hn)

/-- Explicit unfolding of `bandMinDegree`. -/
lemma bandMinDegree_def (k : ℕ) (Q : Measure ℝ) (hF : ContDiffOn ℝ k (cdf Q) unitInterval)
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (n : ℕ) (hn : 1 ≤ n) :
    bandMinDegree k Q hF α hα0 hα2 n hn =
      @Nat.find _ (Classical.decPred _) (exists_bandDegree k Q hF α hα0 hα2 n hn) := by
  rfl

/-- The minimal confidence-band degree strictly exceeds $\max(k, 1)$ under standard Lean axioms. -/
theorem max_lt_bandMinDegree (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) :
    max k 1 < bandMinDegree k Q hF α hα0 hα2 n hn :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_bandDegree k Q hF α hα0 hα2 n hn)).1

/-- The minimal confidence-band degree satisfies $k < m$ under standard Lean axioms. -/
theorem lt_bandMinDegree (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) :
    k < bandMinDegree k Q hF α hα0 hα2 n hn :=
  lt_of_le_of_lt (le_max_left k 1) (max_lt_bandMinDegree k Q hF α hα0 hα2 n hn)

/-- The minimal confidence-band degree satisfies $1 < m$ under standard Lean axioms. -/
theorem one_lt_bandMinDegree (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) :
    1 < bandMinDegree k Q hF α hα0 hα2 n hn :=
  lt_of_le_of_lt (le_max_right k 1) (max_lt_bandMinDegree k Q hF α hα0 hα2 n hn)

/-- `bandMinDegree` satisfies the uniform Bernstein–Kantorovich bias bound
$\|\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}) - F^{(k)}\| \le l_{k, \alpha}(m) / (2 \sqrt{n})$ under
standard Lean axioms. -/
theorem bandMinDegree_spec (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) :
    let m := bandMinDegree k Q hF α hα0 hα2 n hn
    ‖((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
        unitInterval.bernsteinKantorovichMap m k
          (lt_bandMinDegree k Q hF α hα0 hα2 n hn)
          (iteratedDerivUnitInterval k (cdf Q) hF) -
      iteratedDerivUnitInterval k (cdf Q) hF‖ ≤
      bandScale k m α / (2 * Real.sqrt n) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_bandDegree k Q hF α hα0 hα2 n hn)).2

/-- Minimality of `bandMinDegree`: no integer $m' < \mathrm{bandMinDegree}$ with $m' > \max(k, 1)$
satisfies the confidence-band bias bound, proved under standard Lean axioms. -/
theorem bandMinDegree_min (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) {m' : ℕ}
    (hm'_lt : m' < bandMinDegree k Q hF α hα0 hα2 n hn) (hm'_gt : max k 1 < m') :
    bandScale k m' α / (2 * Real.sqrt n) <
      ‖((m'.descFactorial k : ℝ) / (m' : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap m' k
            (lt_of_le_of_lt (le_max_left k 1) hm'_gt)
            (iteratedDerivUnitInterval k (cdf Q) hF) -
        iteratedDerivUnitInterval k (cdf Q) hF‖ := by
  have hnot := @Nat.find_min _ (Classical.decPred _)
    (exists_bandDegree k Q hF α hα0 hα2 n hn) m' hm'_lt
  push Not at hnot
  exact hnot hm'_gt

/-- Upper-bound characterization of `bandMinDegree`: any degree $m > \max(k, 1)$ satisfying the
bias tolerance bounds `bandMinDegree` from above under standard Lean axioms. -/
theorem bandMinDegree_le (k : ℕ) (Q : Measure ℝ)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (hm_gt : max k 1 < m)
    (hbias : ‖((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
        unitInterval.bernsteinKantorovichMap m k
          (lt_of_le_of_lt (le_max_left k 1) hm_gt)
          (iteratedDerivUnitInterval k (cdf Q) hF) -
      iteratedDerivUnitInterval k (cdf Q) hF‖ ≤ bandScale k m α / (2 * Real.sqrt n)) :
    bandMinDegree k Q hF α hα0 hα2 n hn ≤ m :=
  @Nat.find_min' _ (Classical.decPred _) (exists_bandDegree k Q hF α hα0 hα2 n hn) m ⟨hm_gt, hbias⟩

/-- Simultaneous $(1 - \alpha)$-confidence band for $F^{(k)}$ on $[0, 1]$ at any degree $m > k$
satisfying the bias condition
$\|\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}) - F^{(k)}\| \le l_{k, \alpha}(m) / (2 \sqrt{n})$, proved
from Massart's inequality under standard Lean axioms:
$$P\left(\|B_m^{(k)}(Y_n) - F^{(k)}\| > \frac{l_{k, \alpha}(m)}{\sqrt{n}}\right) \le \alpha.$$ -/
theorem measureReal_norm_empiricalBernsteinDeriv_sub_gt_le_of_bias
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) {k m : ℕ} (hm : k < m)
    (hF : ContDiffOn ℝ k (cdf Q) unitInterval) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hbias : ‖((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
        unitInterval.bernsteinKantorovichMap m k hm (iteratedDerivUnitInterval k (cdf Q) hF) -
      iteratedDerivUnitInterval k (cdf Q) hF‖ ≤
      bandScale k m α / (2 * Real.sqrt (Fintype.card κ))) :
    P.real {ω | bandScale k m α / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m k (fun r ↦ X r ω) -
          iteratedDerivUnitInterval k (cdf Q) hF‖} ≤ α := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_n_pos : 0 < Real.sqrt (Fintype.card κ) := Real.sqrt_pos.mpr hn_pos
  have hdesc_pos : (0 : ℝ) < m.descFactorial k :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm.le)
  have hfac_pos : 0 < (2 : ℝ) ^ k * (m.descFactorial k : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα2)
  let δ : ℝ := Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt (Fintype.card κ))
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hsub :
      {ω | bandScale k m α / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m k (fun r ↦ X r ω) -
          iteratedDerivUnitInterval k (cdf Q) hF‖} ⊆
      {ω | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun r ↦ X r ω) : Measure ℝ) Q} := by
    intro ω hω
    change bandScale k m α / Real.sqrt (Fintype.card κ) < _ at hω
    change δ < _
    rw [empiricalBernsteinDeriv_sub_iteratedDerivUnitInterval hm (fun r ↦ X r ω) Q hF] at hω
    have htri := norm_add_le
      (unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype (fun r ↦ X r ω) - cdf Q))
      (((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
        unitInterval.bernsteinKantorovichMap m k hm (iteratedDerivUnitInterval k (cdf Q) hF) -
        iteratedDerivUnitInterval k (cdf Q) hF)
    have hhalf : bandScale k m α / (2 * Real.sqrt (Fintype.card κ)) =
        (bandScale k m α / Real.sqrt (Fintype.card κ)) / 2 := by ring
    have hran_gt : bandScale k m α / (2 * Real.sqrt (Fintype.card κ)) <
        ‖unitInterval.bernsteinDerivMap m k
          (empiricalCdfOfFintype (fun r ↦ X r ω) - cdf Q)‖ := by
      linarith
    have hrterm := norm_bernsteinDerivMap_empiricalCdf_sub_le m k (fun r ↦ X r ω) Q
    have hmul_gt : (2 : ℝ) ^ k * (m.descFactorial k : ℝ) * δ <
        (2 : ℝ) ^ k * (m.descFactorial k : ℝ) *
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun r ↦ X r ω) : Measure ℝ) Q := by
      have hlhs : (2 : ℝ) ^ k * (m.descFactorial k : ℝ) * δ =
          bandScale k m α / (2 * Real.sqrt (Fintype.card κ)) := by
        dsimp [δ]
        rw [bandScale_def]
        ring
      linarith
    exact lt_of_mul_lt_mul_left hmul_gt hfac_pos.le
  have hprob_le : P.real {ω | bandScale k m α / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m k (fun r ↦ X r ω) -
          iteratedDerivUnitInterval k (cdf Q) hF‖} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
    (measureReal_mono hsub).trans
      (ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
        h_indep h_meas h_law hδ_nn)
  have hexp_eq : 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) = α := by
    have hδ_sq : δ ^ 2 = Real.log (2 / α) / (2 * (Fintype.card κ : ℝ)) := by
      dsimp [δ]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
      ring
    have hexp_arg : -2 * (Fintype.card κ : ℝ) * δ ^ 2 = -Real.log (2 / α) := by
      rw [hδ_sq]
      have hne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos two_pos hα0)]
    have hα_ne : α ≠ 0 := hα0.ne'
    field_simp
  exact hprob_le.trans_eq hexp_eq

/-- Simultaneous $(1 - \alpha)$-confidence band for $F^{(k)}$ on $[0, 1]$ at the minimal degree
`m = bandMinDegree k Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos`, proved under standard Lean
axioms. -/
theorem measureReal_norm_empiricalBernsteinDeriv_sub_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (k : ℕ) (hF : ContDiffOn ℝ k (cdf Q) unitInterval)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    let m := bandMinDegree k Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos
    P.real {ω | bandScale k m α / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m k (fun r ↦ X r ω) -
          iteratedDerivUnitInterval k (cdf Q) hF‖} ≤ α :=
  measureReal_norm_empiricalBernsteinDeriv_sub_gt_le_of_bias h_indep h_meas h_law
    (lt_bandMinDegree k Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos) hF hα0 hα2.le
    (bandMinDegree_spec k Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos)

/-! ### Corollaries for $F$ ($k = 0$) and $F^{(1)}$ ($k = 1$) with Hölder Degree Bounds -/

private lemma iteratedDerivUnitInterval_zero_cdf_eq (Q : Measure ℝ)
    (hQ : ContinuousOn (cdf Q) unitInterval)
    (hF0 : ContDiffOn ℝ (0 : ℕ) (cdf Q) unitInterval) :
    iteratedDerivUnitInterval 0 (cdf Q) hF0 = cdfUnitInterval Q hQ := by
  ext x
  rw [iteratedDerivUnitInterval_zero, cdfUnitInterval_apply]

private lemma rpow_half_sqrt_inv (m : ℕ) (β : ℝ) :
    (1 / Real.sqrt m) ^ β = 1 / (m : ℝ) ^ (β / 2) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.div_rpow zero_le_one (Real.sqrt_nonneg m), Real.one_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hm_nn]
  ring_nf

/-- At order $k = 0$, `bandMinDegree` satisfies the Bernstein uniform bias bound
$\|B_m(F) - F\| \le \sqrt{2 \log(2 / \alpha)} / (2 \sqrt{n})$ under standard Lean axioms. -/
theorem bandMinDegree_zero_spec (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (n : ℕ) (hn : 1 ≤ n) :
    let m := bandMinDegree 0 Q (contDiffOn_zero.mpr hQ) α hα0 hα2 n hn
    ‖bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ‖ ≤
      Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt n) := by
  let hF0 : ContDiffOn ℝ (0 : ℕ) (cdf Q) unitInterval := contDiffOn_zero.mpr hQ
  have hspec := bandMinDegree_spec 0 Q hF0 α hα0 hα2 n hn
  dsimp only at hspec ⊢
  have hm0 := lt_bandMinDegree 0 Q hF0 α hα0 hα2 n hn
  simpa [unitInterval.bernsteinKantorovichMap_zero_order _ hm0,
    iteratedDerivUnitInterval_zero_cdf_eq Q hQ hF0] using hspec

/-- Simultaneous $(1 - \alpha)$-confidence band for a continuous distribution function $F$ on
$[0, 1]$ at any degree $m > 0$ satisfying
$\|B_m(F) - F\| \le \sqrt{2 \log(2 / \alpha)} / (2 \sqrt{n})$, proved under standard Lean
axioms. -/
theorem measureReal_norm_empiricalBernstein_sub_gt_le_of_bias
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) {m : ℕ} (hm : 0 < m)
    (hQ : ContinuousOn (cdf Q) unitInterval) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hbias : ‖bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ‖ ≤
      Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt (Fintype.card κ))) :
    P.real {ω | Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernstein m (fun r ↦ X r ω) - cdfUnitInterval Q hQ‖} ≤ α := by
  have hF0 : ContDiffOn ℝ (0 : ℕ) (cdf Q) unitInterval := contDiffOn_zero.mpr hQ
  have hbias' :
      ‖((m.descFactorial 0 : ℝ) / (m : ℝ) ^ 0) •
          unitInterval.bernsteinKantorovichMap m 0 hm
            (iteratedDerivUnitInterval 0 (cdf Q) hF0) -
        iteratedDerivUnitInterval 0 (cdf Q) hF0‖ ≤
      bandScale 0 m α / (2 * Real.sqrt (Fintype.card κ)) := by
    simpa [unitInterval.bernsteinKantorovichMap_zero_order m hm,
      iteratedDerivUnitInterval_zero_cdf_eq Q hQ hF0] using hbias
  simpa [empiricalBernsteinDeriv_zero, iteratedDerivUnitInterval_zero_cdf_eq Q hQ hF0] using
    measureReal_norm_empiricalBernsteinDeriv_sub_gt_le_of_bias h_indep h_meas h_law hm hF0
      hα0 hα2 hbias'

/-- Simultaneous $(1 - \alpha)$-confidence band for a continuous distribution function $F$ on
$[0, 1]$ at the minimal degree $m > 1$ (`bandMinDegree 0`), proved under standard Lean axioms. -/
theorem measureReal_norm_empiricalBernstein_sub_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (hQ : ContinuousOn (cdf Q) unitInterval)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    let m := bandMinDegree 0 Q (contDiffOn_zero.mpr hQ) α hα0 hα2
      (Fintype.card κ) Fintype.card_pos
    P.real {ω | Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernstein m (fun r ↦ X r ω) - cdfUnitInterval Q hQ‖} ≤ α :=
  measureReal_norm_empiricalBernstein_sub_gt_le_of_bias h_indep h_meas h_law
    (lt_bandMinDegree 0 Q (contDiffOn_zero.mpr hQ) α hα0 hα2 (Fintype.card κ) Fintype.card_pos)
    hQ hα0 hα2.le
    (bandMinDegree_zero_spec Q hQ α hα0 hα2 (Fintype.card κ) Fintype.card_pos)

/-- Under the Ditzian–Totik Hölder smoothness condition $\omega_2^\sigma(F; h) \le C h^\beta$ for
$h \ge 0$, every degree $m \ge 1$ satisfying
$\frac{5 C}{2 m^{\beta / 2}} \le \frac{\sqrt{2 \log(2 / \alpha)}}{2 \sqrt{n}}$ fulfills the
order-zero confidence-band bias bound under standard Lean axioms. -/
theorem norm_bernsteinPosLinearMap_cdf_sub_le_of_ditzianTotik_holder
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) {C β : ℝ}
    (hholder : ∀ h : ℝ, 0 ≤ h →
      ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight (cdfUnitInterval Q hQ) h ≤
        C * h ^ β)
    {m n : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hm_deg : 5 * C / (2 * (m : ℝ) ^ (β / 2)) ≤
      Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt n)) :
    ‖bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ‖ ≤
      Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt n) := by
  have hpalt := norm_bernsteinPosLinearMap_sub_le hm (cdfUnitInterval Q hQ)
  have hmod := hholder (1 / Real.sqrt m) (by positivity)
  rw [rpow_half_sqrt_inv m β] at hmod
  have h52 : (5 / 2 : ℝ) * (C * (1 / (m : ℝ) ^ (β / 2))) =
      5 * C / (2 * (m : ℝ) ^ (β / 2)) := by ring
  linarith

/-- Under $\omega_2^\sigma(F; h) \le C h^\beta$, any integer $m > 1$ with
$\frac{5 C}{2 m^{\beta / 2}} \le \frac{\sqrt{2 \log(2 / \alpha)}}{2 \sqrt{n}}$ bounds
`bandMinDegree 0` from above under standard Lean axioms. -/
theorem bandMinDegree_zero_le_of_ditzianTotik_holder
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) {C β : ℝ}
    (hholder : ∀ h : ℝ, 0 ≤ h →
      ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight (cdfUnitInterval Q hQ) h ≤
        C * h ^ β)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 < m)
    (hm_deg : 5 * C / (2 * (m : ℝ) ^ (β / 2)) ≤
      Real.sqrt (2 * Real.log (2 / α)) / (2 * Real.sqrt n)) :
    bandMinDegree 0 Q (contDiffOn_zero.mpr hQ) α hα0 hα2 n hn ≤ m := by
  let hF0 : ContDiffOn ℝ (0 : ℕ) (cdf Q) unitInterval := contDiffOn_zero.mpr hQ
  have hbias := norm_bernsteinPosLinearMap_cdf_sub_le_of_ditzianTotik_holder Q hQ hholder hm.le
    hm_deg
  refine bandMinDegree_le 0 Q hF0 α hα0 hα2 n hn (by simpa using hm) ?_
  have hm0 : 0 < m := by omega
  simpa [unitInterval.bernsteinKantorovichMap_zero_order m hm0,
    iteratedDerivUnitInterval_zero_cdf_eq Q hQ hF0] using hbias

/-- At order $k = 1$, `bandMinDegree` satisfies the Kantorovich density bias bound
$\|B_{m, 1}(F^{(1)}) - F^{(1)}\| \le m \sqrt{2 \log(2 / \alpha)} / \sqrt{n}$ under standard Lean
axioms. -/
theorem bandMinDegree_one_spec (Q : Measure ℝ) (hF : ContDiffOn ℝ 1 (cdf Q) unitInterval)
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (n : ℕ) (hn : 1 ≤ n) :
    let m := bandMinDegree 1 Q hF α hα0 hα2 n hn
    ‖unitInterval.bernsteinKantorovichMap m 1 (lt_bandMinDegree 1 Q hF α hα0 hα2 n hn)
        (iteratedDerivUnitInterval 1 (cdf Q) hF) -
      iteratedDerivUnitInterval 1 (cdf Q) hF‖ ≤
      (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt n := by
  have hspec := bandMinDegree_spec 1 Q hF α hα0 hα2 n hn
  dsimp only at hspec ⊢
  set m := bandMinDegree 1 Q hF α hα0 hα2 n hn
  have hm1 : 1 < m := lt_bandMinDegree 1 Q hF α hα0 hα2 n hn
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1 = 1 := by
    rw [Nat.descFactorial_one, pow_one, div_self hm_ne]
  have hrhs : bandScale 1 m α / (2 * Real.sqrt n) =
      (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt n := by
    rw [bandScale_one]
    ring
  rwa [hrat, one_smul, hrhs] at hspec

/-- Simultaneous $(1 - \alpha)$-confidence band for a continuous density $F^{(1)}$ on $[0, 1]$ at
any degree $m > 1$ satisfying
$\|B_{m, 1}(F^{(1)}) - F^{(1)}\| \le m \sqrt{2 \log(2 / \alpha)} / \sqrt{n}$, proved under standard
Lean axioms:
$$P\left(\|B_m^{(1)}(Y_n) - F^{(1)}\| > \frac{2 m \sqrt{2 \log(2 / \alpha)}}{\sqrt{n}}\right)
  \le \alpha.$$ -/
theorem measureReal_norm_empiricalBernsteinDeriv_one_sub_gt_le_of_bias
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) {m : ℕ} (hm : 1 < m)
    (hF : ContDiffOn ℝ 1 (cdf Q) unitInterval) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hbias : ‖unitInterval.bernsteinKantorovichMap m 1 hm
        (iteratedDerivUnitInterval 1 (cdf Q) hF) -
      iteratedDerivUnitInterval 1 (cdf Q) hF‖ ≤
      (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt (Fintype.card κ)) :
    P.real {ω | 2 * (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m 1 (fun r ↦ X r ω) -
          iteratedDerivUnitInterval 1 (cdf Q) hF‖} ≤ α := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1 = 1 := by
    rw [Nat.descFactorial_one, pow_one, div_self hm_ne]
  have hbias' :
      ‖((m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1) •
          unitInterval.bernsteinKantorovichMap m 1 hm
            (iteratedDerivUnitInterval 1 (cdf Q) hF) -
        iteratedDerivUnitInterval 1 (cdf Q) hF‖ ≤
      bandScale 1 m α / (2 * Real.sqrt (Fintype.card κ)) := by
    rw [hrat, one_smul, bandScale_one]
    exact hbias.trans_eq (by ring)
  simpa [bandScale_one] using
    measureReal_norm_empiricalBernsteinDeriv_sub_gt_le_of_bias h_indep h_meas h_law hm hF
      hα0 hα2 hbias'

/-- Simultaneous $(1 - \alpha)$-confidence band for a continuous density $F^{(1)}$ on $[0, 1]$ at
the minimal degree $m > 1$ (`bandMinDegree 1`), proved under standard Lean axioms. -/
theorem measureReal_norm_empiricalBernsteinDeriv_one_sub_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (hF : ContDiffOn ℝ 1 (cdf Q) unitInterval)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    let m := bandMinDegree 1 Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos
    P.real {ω | 2 * (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt (Fintype.card κ) <
        ‖empiricalBernsteinDeriv m 1 (fun r ↦ X r ω) -
          iteratedDerivUnitInterval 1 (cdf Q) hF‖} ≤ α :=
  measureReal_norm_empiricalBernsteinDeriv_one_sub_gt_le_of_bias h_indep h_meas h_law
    (lt_bandMinDegree 1 Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos) hF hα0 hα2.le
    (bandMinDegree_one_spec Q hF α hα0 hα2 (Fintype.card κ) Fintype.card_pos)

/-- Under the Kantorovich smoothness rate
$\|B_{m, 1}(F^{(1)}) - F^{(1)}\| \le C / m^{\beta / 2}$, any integer $m > 1$ satisfying
$C / m^{\beta / 2} \le m \sqrt{2 \log(2 / \alpha)} / \sqrt{n}$ fulfills the $k = 1$ bias condition
and bounds `bandMinDegree 1` from above under standard Lean axioms. -/
theorem bandMinDegree_one_le_of_holder
    (Q : Measure ℝ) (hF : ContDiffOn ℝ 1 (cdf Q) unitInterval)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (hm : 1 < m) {C β : ℝ}
    (hrate : ‖unitInterval.bernsteinKantorovichMap m 1 hm
        (iteratedDerivUnitInterval 1 (cdf Q) hF) -
      iteratedDerivUnitInterval 1 (cdf Q) hF‖ ≤ C / (m : ℝ) ^ (β / 2))
    (hm_deg : C / (m : ℝ) ^ (β / 2) ≤
      (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt n) :
    bandMinDegree 1 Q hF α hα0 hα2 n hn ≤ m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1 = 1 := by
    rw [Nat.descFactorial_one, pow_one, div_self hm_ne]
  refine bandMinDegree_le 1 Q hF α hα0 hα2 n hn (by simpa using hm) ?_
  rw [hrat, one_smul, bandScale_one]
  exact (hrate.trans hm_deg).trans_eq (by ring)

/-! ### Uniform Distribution on $[0, 1]$: Zero Bias, Degree-$2$ Bands, MSE, and MISE -/

private lemma isProbabilityMeasure_volume_restrict_unitInterval :
    IsProbabilityMeasure (volume.restrict unitInterval) := by
  constructor
  rw [Measure.restrict_apply_univ, unitInterval, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma volume_restrict_unitInterval_apply_unitInterval :
    (volume.restrict unitInterval) unitInterval = 1 := by
  rw [Measure.restrict_apply_self, unitInterval, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma cdf_volume_restrict_unitInterval (t : ℝ) :
    cdf (volume.restrict unitInterval) t = min (max t 0) 1 := by
  let _ := isProbabilityMeasure_volume_restrict_unitInterval
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ unitInterval = Set.Icc 0 (min t 1) from by
      ext y
      simp only [unitInterval, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Real.volume_Icc, sub_zero]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le ht0.le), ENNReal.toReal_zero,
      max_eq_right ht0.le, min_eq_left zero_le_one]
  · rw [ENNReal.toReal_ofReal (le_min ht0 zero_le_one), max_eq_left ht0]

private lemma cdf_volume_restrict_unitInterval_coe (x : unitInterval) :
    cdf (volume.restrict unitInterval) x = (x : ℝ) := by
  rw [cdf_volume_restrict_unitInterval, max_eq_left x.2.1, min_eq_left x.2.2]

/-- Smoothness $F \in C^k([0, 1])$ of the uniform distribution function on `unitInterval` for every
$k \in \mathbb{N}$ under standard Lean axioms. -/
theorem contDiffOn_cdf_volume_restrict_unitInterval (k : ℕ) :
    ContDiffOn ℝ k (cdf (volume.restrict unitInterval)) unitInterval :=
  contDiffOn_id.congr fun t ht ↦ cdf_volume_restrict_unitInterval_coe ⟨t, ht⟩

private lemma cdfUnitInterval_volume_restrict_eq_id :
    cdfUnitInterval (volume.restrict unitInterval)
      (contDiffOn_zero.mp (contDiffOn_cdf_volume_restrict_unitInterval 0)) =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
  ext x
  simp [cdf_volume_restrict_unitInterval_coe]

private lemma iteratedDerivUnitInterval_one_volume_restrict_eq_one :
    iteratedDerivUnitInterval 1 (cdf (volume.restrict unitInterval))
      (contDiffOn_cdf_volume_restrict_unitInterval 1) = 1 := by
  ext x
  rw [iteratedDerivUnitInterval_apply, iteratedDerivWithin_one, ContinuousMap.one_apply]
  have hcongr : EqOn (cdf (volume.restrict unitInterval)) (fun t : ℝ ↦ t) unitInterval :=
    fun t ht ↦ cdf_volume_restrict_unitInterval_coe ⟨t, ht⟩
  rw [derivWithin_congr hcongr (cdf_volume_restrict_unitInterval_coe x),
    derivWithin_id' (x : ℝ) unitInterval (uniqueDiffOn_Icc_zero_one x x.2)]

/-- Exact zero bias $\|\frac{(m)_0}{m^0} B_{m, 0}(F) - F\| = 0$ for the uniform distribution on
$[0, 1]$ and every $m \ge 1$ (in particular $m \ge 2$) under standard Lean axioms. -/
theorem norm_bernsteinKantorovich_uniform_zero_sub_eq_zero {m : ℕ} (hm : 0 < m) :
    let hF := contDiffOn_cdf_volume_restrict_unitInterval 0
    ‖((m.descFactorial 0 : ℝ) / (m : ℝ) ^ 0) •
        unitInterval.bernsteinKantorovichMap m 0 hm
          (iteratedDerivUnitInterval 0 (cdf (volume.restrict unitInterval)) hF) -
      iteratedDerivUnitInterval 0 (cdf (volume.restrict unitInterval)) hF‖ = 0 := by
  dsimp only
  have hF0_eq :
      iteratedDerivUnitInterval 0 (cdf (volume.restrict unitInterval))
        (contDiffOn_cdf_volume_restrict_unitInterval 0) =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
    ext x
    rw [iteratedDerivUnitInterval_zero]
    simp [cdf_volume_restrict_unitInterval_coe]
  rw [unitInterval.bernsteinKantorovichMap_zero_order m hm, hF0_eq, Nat.descFactorial_zero,
    pow_zero, Nat.cast_one, div_one, one_smul,
    PositiveLinearMap.bernsteinPosLinearMap_id hm.ne', sub_self, norm_zero]

/-- Exact zero derivative bias $\|\frac{(m)_1}{m^1} B_{m, 1}(F^{(1)}) - F^{(1)}\| = 0$ for the
uniform distribution on $[0, 1]$ and every $m \ge 2$ under standard Lean axioms. -/
theorem norm_bernsteinKantorovich_uniform_one_sub_eq_zero {m : ℕ} (hm : 1 < m) :
    let hF := contDiffOn_cdf_volume_restrict_unitInterval 1
    ‖((m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1) •
        unitInterval.bernsteinKantorovichMap m 1 hm
          (iteratedDerivUnitInterval 1 (cdf (volume.restrict unitInterval)) hF) -
      iteratedDerivUnitInterval 1 (cdf (volume.restrict unitInterval)) hF‖ = 0 := by
  dsimp only
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iteratedDerivUnitInterval_one_volume_restrict_eq_one,
    unitInterval.bernsteinKantorovichMap_one m 1 hm, Nat.descFactorial_one, pow_one,
    div_self hm_ne, one_smul, sub_self, norm_zero]

/-- For every sample $x : \kappa \to \mathbb{R}$ supported in $(0, 1]$, the degree-$2$ empirical
Bernstein polynomial simplifies to the one-parameter quadratic
$B_2(Y_n; t) = 2 t (1 - t) Y_n(1 / 2) + t^2$ under standard Lean axioms. -/
theorem empiricalBernstein_two_eq_of_mem_Ioc {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} (hx : ∀ r, x r ∈ Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
    empiricalBernstein 2 x t =
      2 * ((t : ℝ) * (1 - (t : ℝ))) * empiricalCdfOfFintype x (1 / 2) + (t : ℝ) ^ 2 := by
  have hy0 : empiricalCdfOfFintype x 0 = 0 := by
    rw [empiricalCdfOfFintype_apply]
    have h0 : ∀ r : κ, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x r) = 0 := fun r ↦
      Set.indicator_of_notMem (not_le.mpr (hx r).1) _
    simp [h0]
  have hy1 : empiricalCdfOfFintype x 1 = 1 := by
    rw [empiricalCdfOfFintype_apply]
    have h1 : ∀ r : κ, (Set.Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) (x r) = 1 := fun r ↦
      Set.indicator_of_mem (hx r).2 _
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [empiricalBernstein_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hdiv0 : ((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 0 := by norm_num
  have hdiv1 : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hdiv2 : ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hdiv0, hdiv1, hdiv2, hy0, hy1]
  norm_num [Nat.choose]
  ring

/-- Pointwise deviation identity $B_2(Y_n; t) - t = 2 t (1 - t) (Y_n(1 / 2) - 1 / 2)$ for samples
supported in $(0, 1]$ under standard Lean axioms. -/
theorem empiricalBernstein_two_sub_eq_of_mem_Ioc {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} (hx : ∀ r, x r ∈ Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
    empiricalBernstein 2 x t - (t : ℝ) =
      2 * ((t : ℝ) * (1 - (t : ℝ))) * (empiricalCdfOfFintype x (1 / 2) - 1 / 2) := by
  rw [empiricalBernstein_two_eq_of_mem_Ioc hx t]
  ring

/-- Uniform supremum bound $\|B_2(Y_n) - \mathrm{id}\| \le \frac{1}{2} |Y_n(1 / 2) - 1 / 2| \le
\frac{1}{2} D_{\mathrm{KS}}(\widehat{P}_n, \mathrm{Unif}[0, 1])$ for samples in $(0, 1]$ under
standard Lean axioms. -/
theorem norm_empiricalBernstein_two_sub_id_le_of_mem_Ioc {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} (hx : ∀ r, x r ∈ Set.Ioc (0 : ℝ) 1) :
    ‖empiricalBernstein 2 x - ContinuousMap.restrict unitInterval (.id ℝ)‖ ≤
      (1 / 2 : ℝ) *
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          (volume.restrict unitInterval) := by
  have hmid : |empiricalCdfOfFintype x (1 / 2) - 1 / 2| ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (volume.restrict unitInterval) := by
    have hcdf_half : cdf (volume.restrict unitInterval) (1 / 2) = 1 / 2 := by
      rw [cdf_volume_restrict_unitInterval]
      norm_num
    calc
      |empiricalCdfOfFintype x (1 / 2) - 1 / 2|
        = |cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (1 / 2) -
            cdf (volume.restrict unitInterval) (1 / 2)| := by
          rw [empiricalCdfOfFintype_def, hcdf_half]
      _ ≤ kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
            (volume.restrict unitInterval) :=
          ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ (1 / 2)
  have hks_nn : 0 ≤ (1 / 2 : ℝ) *
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (volume.restrict unitInterval) :=
    mul_nonneg (by norm_num) (ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _)
  rw [ContinuousMap.norm_le _ hks_nn]
  intro t
  rw [ContinuousMap.sub_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    Real.norm_eq_abs, empiricalBernstein_two_sub_eq_of_mem_Ioc hx t, abs_mul]
  have ht_nn : 0 ≤ 2 * ((t : ℝ) * (1 - (t : ℝ))) :=
    mul_nonneg zero_le_two (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
  have ht_le : 2 * ((t : ℝ) * (1 - (t : ℝ))) ≤ 1 / 2 := by
    nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  rw [abs_of_nonneg ht_nn]
  exact (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hmid (by norm_num))

private lemma ae_forall_mem_Ioc_of_law_uniform {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable κ] {X : κ → Ω → ℝ}
    (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval) :
    ∀ᵐ ω ∂P, ∀ r : κ, X r ω ∈ Set.Ioc (0 : ℝ) 1 := by
  let _ := isProbabilityMeasure_volume_restrict_unitInterval
  have hcont : Continuous (cdf (volume.restrict unitInterval)) := by
    have heq : ⇑(cdf (volume.restrict unitInterval)) = fun t ↦ min (max t 0) 1 :=
      funext cdf_volume_restrict_unitInterval
    rw [heq]
    fun_prop
  have h0 := cdf_zero_of_measure_unitInterval_of_continuous
    volume_restrict_unitInterval_apply_unitInterval hcont
  have hae_Q := ae_mem_Ioc_of_measure_unitInterval
    volume_restrict_unitInterval_apply_unitInterval h0
  rw [ae_all_iff]
  intro r
  have hae_map : ∀ᵐ t ∂(P.map (X r)), t ∈ Set.Ioc (0 : ℝ) 1 := by rwa [h_law r]
  exact (ae_map_iff (h_meas r).aemeasurable measurableSet_Ioc).mp hae_map

/-- Sharp simultaneous confidence band for the uniform distribution on $[0, 1]$ using the quadratic
Bernstein estimator $B_2(Y_n)$ under standard Lean axioms:
$$P\left(\|B_2(Y_n) - \mathrm{id}\| > \delta\right) \le 2 e^{-8 n \delta^2}.$$ -/
theorem measureReal_norm_empiricalBernstein_two_sub_id_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ < ‖empiricalBernstein 2 (fun r ↦ X r ω) -
        ContinuousMap.restrict unitInterval (.id ℝ)‖} ≤
      2 * Real.exp (-8 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let _ := isProbabilityMeasure_volume_restrict_unitInterval
  let E : Set Ω := {ω | ∀ r : κ, X r ω ∈ Set.Ioc (0 : ℝ) 1}
  have hEc_zero : P Eᶜ = 0 := ae_iff.mp (ae_forall_mem_Ioc_of_law_uniform h_meas h_law)
  let A : Set Ω := {ω | δ < ‖empiricalBernstein 2 (fun r ↦ X r ω) -
      ContinuousMap.restrict unitInterval (.id ℝ)‖}
  let B : Set Ω := {ω | 2 * δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun r ↦ X r ω) : Measure ℝ)
      (volume.restrict unitInterval)}
  have hsub : A ⊆ B ∪ Eᶜ := by
    intro ω hω
    by_cases hE : ω ∈ E
    · left
      change 2 * δ < _
      change δ < _ at hω
      have hle := norm_empiricalBernstein_two_sub_id_le_of_mem_Ioc hE
      linarith
    · exact Or.inr hE
  have hP_le : P A ≤ P B := by
    calc
      P A ≤ P (B ∪ Eᶜ) := measure_mono hsub
      _ ≤ P B + P Eᶜ := measure_union_le B Eᶜ
      _ = P B := by rw [hEc_zero, add_zero]
  have hreal_le : P.real A ≤ P.real B := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P B) hP_le
  have hdkw := ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    h_indep h_meas h_law (by positivity : 0 ≤ 2 * δ)
  have hexp : -2 * (Fintype.card κ : ℝ) * (2 * δ) ^ 2 = -8 * (Fintype.card κ : ℝ) * δ ^ 2 := by
    ring
  rw [hexp] at hdkw
  exact hreal_le.trans hdkw

/-- Simultaneous confidence band for the uniform density $F^{(1)} \equiv 1$ on $[0, 1]$ via
$B_2^{(1)}(Y_n)$ under standard Lean axioms:
$$P\left(\|B_2^{(1)}(Y_n) - 1\| > \delta\right) \le 2 e^{-n \delta^2 / 8}.$$ -/
theorem measureReal_norm_empiricalBernsteinDeriv_two_one_sub_one_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ < ‖empiricalBernsteinDeriv 2 1 (fun r ↦ X r ω) - 1‖} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) * δ ^ 2 / 8) := by
  let _ := isProbabilityMeasure_volume_restrict_unitInterval
  have hF1 := contDiffOn_cdf_volume_restrict_unitInterval 1
  have hsub :
      {ω | δ < ‖empiricalBernsteinDeriv 2 1 (fun r ↦ X r ω) - 1‖} ⊆
      {ω | δ / 4 < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun r ↦ X r ω) : Measure ℝ)
        (volume.restrict unitInterval)} := by
    intro ω hω
    change δ < _ at hω
    change δ / 4 < _
    rw [← iteratedDerivUnitInterval_one_volume_restrict_eq_one,
      empiricalBernsteinDeriv_sub_iteratedDerivUnitInterval (by omega : 1 < 2)
        (fun r ↦ X r ω) (volume.restrict unitInterval) hF1] at hω
    have hbias0 :=
      norm_eq_zero.mp (norm_bernsteinKantorovich_uniform_one_sub_eq_zero (m := 2) (by omega))
    rw [hbias0, add_zero] at hω
    have hrterm := norm_bernsteinDerivMap_empiricalCdf_sub_le 2 1 (fun r ↦ X r ω)
      (volume.restrict unitInterval)
    have h4 : (2 : ℝ) ^ 1 * (Nat.descFactorial 2 1 : ℝ) = 4 := by norm_num [Nat.descFactorial]
    rw [h4] at hrterm
    linarith
  have hdkw := ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    h_indep h_meas h_law (by positivity : 0 ≤ δ / 4)
  have hexp : -2 * (Fintype.card κ : ℝ) * (δ / 4) ^ 2 = -(Fintype.card κ : ℝ) * δ ^ 2 / 8 := by
    ring
  rw [hexp] at hdkw
  exact (measureReal_mono hsub).trans hdkw

/-- Exact pointwise mean squared error of the quadratic Bernstein estimator $B_2(Y_n; x)$ under
the uniform distribution on $[0, 1]$, proved under standard Lean axioms:
$$\mathbb{E}\left[(B_2(Y_n; x) - x)^2\right] = \frac{\sigma^4(x)}{n}
  = \frac{(x (1 - x))^2}{n}.$$ -/
theorem integral_sq_empiricalBernstein_two_sub_uniform
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval) (x : unitInterval) :
    ∫ ω, (empiricalBernstein 2 (fun r ↦ X r ω) x - (x : ℝ)) ^ 2 ∂P =
      ((x : ℝ) * (1 - (x : ℝ))) ^ 2 / (Fintype.card κ : ℝ) := by
  let _ := isProbabilityMeasure_volume_restrict_unitInterval
  have hcdf_half : cdf (volume.restrict unitInterval) (1 / 2) = 1 / 2 := by
    rw [cdf_volume_restrict_unitInterval]
    norm_num
  have hae :
      (fun ω ↦ (empiricalBernstein 2 (fun r ↦ X r ω) x - (x : ℝ)) ^ 2) =ᵐ[P]
        fun ω ↦ 4 * ((x : ℝ) * (1 - (x : ℝ))) ^ 2 *
          (empiricalCdfOfFintype (fun r ↦ X r ω) (1 / 2) -
            cdf (volume.restrict unitInterval) (1 / 2)) ^ 2 := by
    filter_upwards [ae_forall_mem_Ioc_of_law_uniform h_meas h_law] with ω hω
    rw [empiricalBernstein_two_sub_eq_of_mem_Ioc hω x, hcdf_half]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    ProbabilityTheory.integral_sq_empiricalCdfOfFintype_sub_cdf h_meas h_law
      (fun _ _ hij ↦ h_indep.indepFun hij) (1 / 2),
    hcdf_half]
  ring

/-- Exact mean integrated squared error (MISE) of the quadratic Bernstein estimator $B_2(Y_n)$
under the uniform distribution on $[0, 1]$, proved under standard Lean axioms:
$$\int_0^1 \mathbb{E}\left[(B_2(Y_n; t) - t)^2\right] dt = \frac{1}{30 n}.$$ -/
theorem intervalIntegral_mse_empiricalBernstein_two_uniform
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval) :
    ∫ t in (0 : ℝ)..1,
      (∫ ω, (empiricalBernstein 2 (fun r ↦ X r ω)
        (Set.projIcc 0 1 zero_le_one t) - t) ^ 2 ∂P) =
      1 / (30 * (Fintype.card κ : ℝ)) := by
  have hcongr : EqOn
      (fun t : ℝ ↦ ∫ ω, (empiricalBernstein 2 (fun r ↦ X r ω)
        (Set.projIcc 0 1 zero_le_one t) - t) ^ 2 ∂P)
      (fun t : ℝ ↦ (t ^ 2 - 2 * t ^ 3 + t ^ 4) / (Fintype.card κ : ℝ))
      (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ :=
      Set.projIcc_of_mem zero_le_one ht
    rw [hproj]
    have hmse := integral_sq_empiricalBernstein_two_sub_uniform h_indep h_meas h_law ⟨t, ht⟩
    dsimp only at hmse
    rw [hmse]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 - 2 * t ^ 3) volume 0 1 :=
    (continuous_pow 2 |>.sub (continuous_const.mul (continuous_pow 3))).intervalIntegrable 0 1
  have hint_4 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4) volume 0 1 :=
    (continuous_pow 4).intervalIntegrable 0 1
  have hint_2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hint_3 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint_sub hint_4,
    intervalIntegral.integral_sub hint_2 hint_3,
    intervalIntegral.integral_const_mul,
    integral_pow 2, integral_pow 3, integral_pow 4]
  ring

end Papers.arxiv_2508_13931
