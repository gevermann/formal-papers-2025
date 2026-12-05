module

/- Source paper attribution (adapted work):
Title: Finite Version of the q-Analogue of de Finetti's Theorem
Authors: Adyan Dordzhiev
Source: arXiv:2506.01176 (v1), https://arxiv.org/abs/2506.01176
Copyright: Copyright (c) 2025 Adyan Dordzhiev
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2506_01176.ClassicalFinite
public import Papers.arxiv_2506_01176.QBernoulli
public import Papers.arxiv_2506_01176.QExchangeable
public import Papers.arxiv_2506_01176.RateEstimates
public import TauCeti.Probability.DeFinetti.Correspondence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Finite $q$-de Finetti Approximation, Gnedin--Olshanski Bijection, and $O(q^n)$ Sharpness

This module establishes the main results of Adyan Dordzhiev, *Finite Version of the $q$-Analogue of
de Finetti's Theorem* (`arXiv:2506.01176v1`):

1. **Classical infinite binary de Finetti bijection**:
   `Papers.arxiv_2506_01176.classicalMixtureInf`,
   `Papers.arxiv_2506_01176.classicalMixtureInf_real_cylinder_splitBoolWord`, and
   `Papers.arxiv_2506_01176.classicalDeFinettiEquiv` formulate the classical $q = 1$ convex
   isomorphism between Borel probability measures on `[0, 1]` and exchangeable probability laws on
   `{0, 1}^∞` together with the cylinder integral formula $\int_0^1 p^k (1 - p)^{n - k} \mu(dp)$.
2. **Exact discrete total-variation expansion on extreme $q$-exchangeable marginals**:
   `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qBernoulliFinite_eq` expresses
   $\|(e^q_{n, n_1})_k - (\nu^q_{q^{n_1}})_k\|$ as the $q$-binomial weighted sum of deviations
   $|\binom{n - k}{n_1 - k_1}_q / \binom{n}{n_1}_q - (q^{n_1}; q^{-1})_{k_1}|$.
3. **Finite $q$-de Finetti $O(q^n)$ approximation**:
   `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qBernoulliFinite_le` and
   `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qDeFinettiMixtureFinite_dirac_le` prove the
   uniform $c_k(q) \, q^n$ bound in the extreme case, and
   `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureFinite_tvDist_le` together with
   `Papers.arxiv_2506_01176.qDeFinettiFinite_exists_rate` deduce the finite $q$-de Finetti
   approximation for every $q$-exchangeable probability measure on $\{0, 1\}^n$.
4. **Finite-to-infinite weak-compactness surjectivity, the Gnedin--Olshanski bijection, and
   infinite extreme points**:
   `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureInf_eq` derives surjectivity of the infinite
   $q$-de Finetti mixture map via Prokhorov compactness of `ProbabilityMeasure (qInterval q)`;
   `Papers.arxiv_2506_01176.existsUnique_qDeFinettiMixtureInf` and
   `Papers.arxiv_2506_01176.qDeFinettiEquiv` establish the full Gnedin--Olshanski bijection; and
   `Papers.arxiv_2506_01176.extremePoints_qExchangeableInf_probabilityMeasures` identifies the
   extreme points of infinite $q$-exchangeable probability laws as $\{\nu^q_x : x \in \Delta_q\}$.
5. **Sharpness of the $q^n$ convergence rate**:
   `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_tvDist_extremeQMeasure` proves the
   matched $x = q^{n_1}$ lower bound $\tilde{c}_k(q) \, q^n$ for $k \le n_1 \le n$, and
   `Papers.arxiv_2506_01176.qDeFinettiFinite_rate_sharp_forall_measure` proves an unconditional
   lower bound $2 (1 - q)^2 (1 - q^2) \, q^n$ uniformly over **every** directing probability
   measure $\mu$ on $\Delta_q$ when $2 \le k \le n$.

## Main declarations

* `Papers.arxiv_2506_01176.classicalMixtureInf`,
  `Papers.arxiv_2506_01176.classicalMixtureInf_def`,
  `Papers.arxiv_2506_01176.map_prefixProj_classicalMixtureInf`,
  `Papers.arxiv_2506_01176.classicalMixtureInf_real_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.classicalDeFinettiEquiv`
* `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qBernoulliFinite_eq`,
  `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qBernoulliFinite_le`,
  `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qDeFinettiMixtureFinite_dirac_le`
* `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureFinite_tvDist_le`,
  `Papers.arxiv_2506_01176.qDeFinettiFinite_exists_rate`
* `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureInf_eq`,
  `Papers.arxiv_2506_01176.existsUnique_qDeFinettiMixtureInf`,
  `Papers.arxiv_2506_01176.qDeFinettiEquiv`, `Papers.arxiv_2506_01176.qDeFinettiEquiv_def`,
  `Papers.arxiv_2506_01176.qDeFinettiEquiv_apply_toMeasure`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureInf_qDeFinettiEquiv_symm`,
  `Papers.arxiv_2506_01176.qDeFinettiEquiv_symm_eq`,
  `Papers.arxiv_2506_01176.qDeFinettiEquiv_dirac`,
  `Papers.arxiv_2506_01176.extremePoints_qExchangeableInf_probabilityMeasures`
* `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_tvDist_extremeQMeasure`,
  `Papers.arxiv_2506_01176.qDeFinettiFinite_rate_sharp_forall_measure`

## Source correspondence

* `main.tex` (`arXiv:2506.01176v1`), Section 1:
  `Papers.arxiv_2506_01176.classicalMixtureInf`,
  `Papers.arxiv_2506_01176.classicalMixtureInf_real_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.classicalDeFinettiEquiv`.
* `main.tex` (`arXiv:2506.01176v1`), Section 2.1:
  `Papers.arxiv_2506_01176.existsUnique_qDeFinettiMixtureInf`,
  `Papers.arxiv_2506_01176.qDeFinettiEquiv`.
* `main.tex` (`arXiv:2506.01176v1`), Section 2.3(1):
  `Papers.arxiv_2506_01176.extremePoints_qExchangeableInf_probabilityMeasures`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.1:
  `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qBernoulliFinite_le`,
  `Papers.arxiv_2506_01176.tvDist_extremeQMeasure_qDeFinettiMixtureFinite_dirac_le`,
  `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureFinite_tvDist_le`,
  `Papers.arxiv_2506_01176.qDeFinettiFinite_exists_rate`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.2: `tvDist_extremeQMeasure_qBernoulliFinite_eq`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.3:
  `Papers.arxiv_2506_01176.exists_qDeFinettiMixtureInf_eq`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.4:
  `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_tvDist_extremeQMeasure`,
  `Papers.arxiv_2506_01176.qDeFinettiFinite_rate_sharp_forall_measure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_01176

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter BoundedContinuousFunction
open scoped ENNReal NNReal Topology

/-! ### 0. Classical infinite binary de Finetti bijection -/

section ClassicalInfDeFinetti

/-- Infinite classical binary Bernoulli mixture `∫_{[0, 1]} ν_p^⊗ℕ dμ(p)` on `ℕ → Bool`
directed by a Borel measure `μ` on `unitInterval`. -/
noncomputable def classicalMixtureInf (μ : Measure unitInterval) : Measure (ℕ → Bool) :=
  Measure.deFinettiBarycenter (μ.map TauCeti.Probability.coinKernel)

/-- Definitional unfolding of `classicalMixtureInf`. -/
theorem classicalMixtureInf_def (μ : Measure unitInterval) :
    classicalMixtureInf μ =
      Measure.deFinettiBarycenter (μ.map TauCeti.Probability.coinKernel) := rfl

/-- Projecting `classicalMixtureInf μ` onto the first `n` coordinates yields
`classicalFiniteMixture μ n`. -/
@[simp, grind =] theorem map_prefixProj_classicalMixtureInf (μ : Measure unitInterval) (n : ℕ) :
    (classicalMixtureInf μ).map (TauCeti.Probability.prefixProj Bool n) =
      classicalFiniteMixture μ n := by
  have hm : Measurable (TauCeti.Probability.prefixProj Bool n) :=
    TauCeti.Probability.measurable_prefixProj n
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, classicalMixtureInf_def,
    Measure.deFinettiBarycenter_apply _ (hm hA), ← coinKernelMeasurableEquiv_def,
    lintegral_map'
      (f := fun P : ProbabilityMeasure Bool ↦
        (Measure.infinitePi fun _ : ℕ ↦ (P : Measure Bool))
          (TauCeti.Probability.prefixProj Bool n ⁻¹' A))
      ((Measure.measurable_coe (hm hA)).comp
        TauCeti.MeasureTheory.measurable_infinitePi_const).aemeasurable
      coinKernelMeasurableEquiv.measurable.aemeasurable,
    classicalFiniteMixture_apply _ _ hA]
  refine lintegral_congr fun p ↦ ?_
  rw [← Measure.map_apply hm hA,
    show TauCeti.Probability.prefixProj Bool n = fun (x : ℕ → Bool) (i : Fin n) ↦ x i.val from rfl,
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const, coinKernelMeasurableEquiv_apply,
    bernoulliTupleMeasure_def]

/-- Cylinder integral formula: for any Borel measure `μ` on
`unitInterval` and `k ≤ n`,
`(classicalMixtureInf μ).map (prefixProj Bool n) {splitBoolWord n k} =`
`∫ p : unitInterval, p ^ k * (1 - p) ^ (n - k) dμ(p)`. -/
theorem classicalMixtureInf_real_cylinder_splitBoolWord (μ : Measure unitInterval)
    {n k : ℕ} (hk : k ≤ n) :
    ((classicalMixtureInf μ).map (TauCeti.Probability.prefixProj Bool n)).real
        {splitBoolWord n k} =
      ∫ p : unitInterval, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ∂μ := by
  rw [map_prefixProj_classicalMixtureInf,
    classicalFiniteMixture_real_apply μ n (measurableSet_singleton _)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [bernoulliTupleMeasure_real_singleton, trueCount_splitBoolWord hk]

/-- Classical infinite binary de Finetti equivalence: Borel
probability measures on `unitInterval` are in bijection with exchangeable probability measures on
`ℕ → Bool` via `classicalMixtureInf`. -/
noncomputable def classicalDeFinettiEquiv :
    ProbabilityMeasure unitInterval ≃
      {P : ProbabilityMeasure (ℕ → Bool) // TauCeti.Probability.ExchangeableLaw P.toMeasure} :=
  (Equiv.ofBijective
    (fun μ : ProbabilityMeasure unitInterval ↦
      (⟨(μ : Measure unitInterval).map coinKernelMeasurableEquiv,
        (Measure.isProbabilityMeasure_map_iff
          coinKernelMeasurableEquiv.measurable.aemeasurable).mpr μ.prop⟩ :
        ProbabilityMeasure (ProbabilityMeasure Bool)))
    ⟨fun μ ν h ↦ ProbabilityMeasure.toMeasure_injective (by
      have hmap := congrArg
        (fun π : ProbabilityMeasure (ProbabilityMeasure Bool) ↦
          (π : Measure (ProbabilityMeasure Bool)).map coinKernelMeasurableEquiv.symm) h
      dsimp only at hmap
      rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk,
          Measure.map_map coinKernelMeasurableEquiv.symm.measurable
            coinKernelMeasurableEquiv.measurable,
          Measure.map_map coinKernelMeasurableEquiv.symm.measurable
            coinKernelMeasurableEquiv.measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at hmap
      exact hmap),
     fun π ↦ ⟨⟨(π : Measure (ProbabilityMeasure Bool)).map coinKernelMeasurableEquiv.symm,
       (Measure.isProbabilityMeasure_map_iff
         coinKernelMeasurableEquiv.symm.measurable.aemeasurable).mpr π.prop⟩,
       ProbabilityMeasure.toMeasure_injective (by
         dsimp only
         rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk,
             Measure.map_map coinKernelMeasurableEquiv.measurable
               coinKernelMeasurableEquiv.symm.measurable,
             MeasurableEquiv.self_comp_symm, Measure.map_id]
         rfl)⟩⟩).trans
    TauCeti.Probability.deFinettiEquiv

/-- Underlying measure of `classicalDeFinettiEquiv μ` equals `classicalMixtureInf μ.toMeasure`. -/
@[simp, grind =] theorem classicalDeFinettiEquiv_apply_toMeasure
    (μ : ProbabilityMeasure unitInterval) :
    ((classicalDeFinettiEquiv μ).1 : Measure (ℕ → Bool)) = classicalMixtureInf μ.toMeasure :=
  (TauCeti.Probability.deFinettiEquiv_apply_coe _).trans rfl

end ClassicalInfDeFinetti

/-! ### 1. Exact discrete total-variation expansion on extreme $q$-exchangeable marginals -/

section ExtremeTVExpansion

private lemma intQBinom_div_eq_guardedQBinomRatio (q : ℝ) (n n₁ k k₁ : ℕ) :
    intQBinom q (n - k) ((n₁ : ℤ) - k₁) / QAnalogue.qBinom q n n₁ =
      guardedQBinomRatio q n n₁ k k₁ := by
  rcases le_or_gt k₁ n₁ with hle | hlt
  · rw [show (n₁ : ℤ) - (k₁ : ℤ) = ((n₁ - k₁ : ℕ) : ℤ) by omega, intQBinom_natCast,
      guardedQBinomRatio_of_le q n k hle]
  · rw [intQBinom_of_neg q (n - k) (by omega), zero_div,
      guardedQBinomRatio_of_lt q n k hlt]

/-- Exact discrete total-variation distance between the $k$-prefix marginal of
`extremeQMeasure q n n₁` and `qBernoulliFinite q (q ^ n₁) k` for `0 < q < 1`, `n₁ ≤ n`, and
`k ≤ n`. -/
theorem tvDist_extremeQMeasure_qBernoulliFinite_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n n₁ k : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) :
    tvDist ((extremeQMeasure q n n₁).map (finPrefixProj hk)) (qBernoulliFinite q (q ^ n₁) k) =
      ∑ k₁ ∈ Finset.range (k + 1),
        QAnalogue.qBinom q k k₁ *
          (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
            |guardedQBinomRatio q n n₁ k k₁ -
              QAnalogue.qPochhammer (q ^ n₁) q⁻¹ k₁|) := by
  let P_k := (extremeQMeasure q n n₁).map (finPrefixProj hk)
  let Q_k := qBernoulliFinite q (q ^ n₁) k
  have hP_prob : IsProbabilityMeasure (extremeQMeasure q n n₁) :=
    isProbabilityMeasure_extremeQMeasure hq₀ hn₁
  have : IsFiniteMeasure P_k := Measure.isFiniteMeasure_map _ _
  have hπ : finPrefixProj (α := Bool) hk = fun x i ↦ x (i.castLE hk) :=
    funext fun x ↦ finPrefixProj_def hk x
  have hPk_exch : IsQExchangeable q P_k := by
    dsimp only [P_k]; rw [hπ]
    exact (isQExchangeable_extremeQMeasure hq₀ n n₁).map_prefix hq₀ hk
  have hQk_exch : IsQExchangeable q Q_k := isQExchangeable_qBernoulliFinite q (q ^ n₁) k
  have hPk_split := (isQExchangeable_iff_real_singleton_eq_splitBoolWord hq₀ P_k).mp hPk_exch
  have hQk_split := (isQExchangeable_iff_real_singleton_eq_splitBoolWord hq₀ Q_k).mp hQk_exch
  rw [tvDist_fintype_eq_sum_abs_sub P_k Q_k,
    ← Finset.sum_fiberwise_of_maps_to
      (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (trueCount_le w)))]
  refine Finset.sum_congr rfl fun k₁ hk₁_mem ↦ ?_
  have hk₁ : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁_mem)
  have hfiber : (∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool ↦ trueCount w = k₁),
        |P_k.real {w} - Q_k.real {w}|) =
      QAnalogue.qBinom q k k₁ *
        |P_k.real {splitBoolWord k k₁} - Q_k.real {splitBoolWord k k₁}| := by
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : Fin k → Bool ↦ trueCount w = k₁),
        |P_k.real {w} - Q_k.real {w}| =
          q ^ wordCoinv w *
            |P_k.real {splitBoolWord k k₁} - Q_k.real {splitBoolWord k k₁}| := fun w hw ↦ by
      rw [hPk_split w, hQk_split w, (Finset.mem_filter.mp hw).2, ← mul_sub, abs_mul,
        abs_of_nonneg (pow_nonneg hq₀.le _)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_pow_wordCoinv_eq_qBinom]
  rw [hfiber]
  congr 1
  have hP_eval : P_k.real {splitBoolWord k k₁} =
      q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * guardedQBinomRatio q n n₁ k k₁ := by
    dsimp only [P_k]
    rw [hπ, extremeQMeasure_map_prefix_real_splitBoolWord hq₀ hn₁ hk hk₁,
      intQBinom_div_eq_guardedQBinomRatio]
  have hQ_eval : Q_k.real {splitBoolWord k k₁} =
      q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * QAnalogue.qPochhammer (q ^ n₁) q⁻¹ k₁ :=
    qBernoulliFinite_pow_real_splitBoolWord hq₀ hq₁ n₁ hk₁
  rw [hP_eval, hQ_eval, ← mul_sub, abs_mul, abs_of_nonneg (zpow_nonneg hq₀.le _)]

end ExtremeTVExpansion

/-! ### 2. Uniform $O(q^n)$ finite $q$-de Finetti approximation -/

section FiniteQDeFinetti

/-- Uniform $O(q^n)$ total-variation bound between the $k$-prefix marginal of the extreme
$q$-exchangeable measure `extremeQMeasure q n n₁` and `qBernoulliFinite q (q ^ n₁) k` for
`0 < q < 1`, `n₁ ≤ n`, and `k ≤ n`. -/
theorem tvDist_extremeQMeasure_qBernoulliFinite_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n n₁ k : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) :
    tvDist ((extremeQMeasure q n n₁).map (finPrefixProj hk)) (qBernoulliFinite q (q ^ n₁) k) ≤
      qFiniteRateConst q k * q ^ n := by
  rw [tvDist_extremeQMeasure_qBernoulliFinite_eq hq₀ hq₁ hn₁ hk]
  exact sum_qBinom_mul_zpow_abs_guardedQBinomRatio_sub_le hq₀ hq₁ hn₁ hk

/-- Dirac-mixture form of the extreme-case $O(q^n)$ bound: comparing
`(extremeQMeasure q n n₁).map (finPrefixProj hk)` against
`qDeFinettiMixtureFinite q (Measure.dirac ⟨q ^ n₁, pow_mem_qInterval q n₁⟩) k`. -/
theorem tvDist_extremeQMeasure_qDeFinettiMixtureFinite_dirac_le {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) {n n₁ k : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) :
    tvDist ((extremeQMeasure q n n₁).map (finPrefixProj hk))
        (qDeFinettiMixtureFinite q (Measure.dirac ⟨q ^ n₁, pow_mem_qInterval q n₁⟩) k) ≤
      qFiniteRateConst q k * q ^ n := by
  rw [qDeFinettiMixtureFinite_dirac]
  exact tvDist_extremeQMeasure_qBernoulliFinite_le hq₀ hq₁ hn₁ hk

private lemma isFiniteMeasure_extremeQMeasure_all (q : ℝ) (n i : ℕ) :
    IsFiniteMeasure (extremeQMeasure q n i) := by
  by_cases h : 0 < q ∧ i ≤ n
  · have := isProbabilityMeasure_extremeQMeasure h.1 h.2; infer_instance
  · rw [extremeQMeasure_of_invalid h]; infer_instance

private lemma map_finset_sum_smul {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (s : Finset ι) (α : ι → ℝ≥0∞) (ν : ι → Measure Ω) {f : Ω → Ω'} (hf : Measurable f) :
    (∑ i ∈ s, α i • ν i).map f = ∑ i ∈ s, α i • (ν i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, ih,
      Finset.sum_insert hj]

private lemma measure_finset_sum_apply_univ {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (f : ι → Measure Ω) : (∑ i ∈ s, f i) Set.univ = ∑ i ∈ s, f i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.sum_insert hj, _root_.add_apply, ih, Finset.sum_insert hj]

/-- Finite $q$-de Finetti approximation with explicit rate constant: for `0 < q < 1` and any
$q$-exchangeable probability measure `P` on `Fin n → Bool`, there exists a Borel probability
measure `μ` on `qInterval q` such that for every `k ≤ n`,
`tvDist (P.map (finPrefixProj hkn)) (qDeFinettiMixtureFinite q μ k) ≤`
`qFiniteRateConst q k * q ^ n`. -/
theorem exists_qDeFinettiMixtureFinite_tvDist_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ}
    (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] (hP : IsQExchangeable q P) :
    ∃ μ : Measure (qInterval q), IsProbabilityMeasure μ ∧
      ∀ ⦃k : ℕ⦄ (hkn : k ≤ n),
        tvDist (P.map (finPrefixProj hkn)) (qDeFinettiMixtureFinite q μ k) ≤
          qFiniteRateConst q k * q ^ n := by
  let α : ℕ → ℝ≥0∞ := fun i ↦ P {w : Fin n → Bool | trueCount w = i}
  let pt : ℕ → qInterval q := fun i ↦ ⟨q ^ i, pow_mem_qInterval q i⟩
  let μ : Measure (qInterval q) := ∑ i ∈ Finset.range (n + 1), α i • Measure.dirac (pt i)
  have hP_decomp : P = ∑ i ∈ Finset.range (n + 1), α i • extremeQMeasure q n i :=
    eq_sum_extremeQMeasure hq₀ hP
  have hα_sum : ∑ i ∈ Finset.range (n + 1), α i = 1 := by
    have huniv := congrArg (fun ν : Measure (Fin n → Bool) ↦ ν Set.univ) hP_decomp
    rw [measure_univ, measure_finset_sum_apply_univ] at huniv
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm.trans huniv.symm
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [_root_.smul_apply, smul_eq_mul,
      (isProbabilityMeasure_extremeQMeasure hq₀ hi_le).measure_univ, mul_one]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [measure_finset_sum_apply_univ]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hα_sum
    simp⟩
  have hα_toReal_sum : ∑ i ∈ Finset.range (n + 1), (α i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _), hα_sum, ENNReal.toReal_one]
  refine ⟨μ, hμ_prob, fun k hkn ↦ ?_⟩
  let _ : ∀ i, IsFiniteMeasure (extremeQMeasure q n i) := isFiniteMeasure_extremeQMeasure_all q n
  let _ : ∀ i, IsFiniteMeasure ((extremeQMeasure q n i).map (finPrefixProj hkn)) :=
    fun _ ↦ Measure.isFiniteMeasure_map _ _
  have hP_map : P.map (finPrefixProj hkn) =
      ∑ i ∈ Finset.range (n + 1), α i • (extremeQMeasure q n i).map (finPrefixProj hkn) := by
    conv_lhs => rw [hP_decomp]
    exact map_finset_sum_smul _ _ _ (measurable_finPrefixProj hkn)
  have hQ_mix : qDeFinettiMixtureFinite q μ k =
      ∑ i ∈ Finset.range (n + 1), α i • qBernoulliFinite q (q ^ i) k := by
    dsimp only [μ]
    rw [qDeFinettiMixtureFinite_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [qDeFinettiMixtureFinite_dirac]
  rw [hP_map, hQ_mix]
  calc tvDist (∑ i ∈ Finset.range (n + 1), α i • (extremeQMeasure q n i).map (finPrefixProj hkn))
        (∑ i ∈ Finset.range (n + 1), α i • qBernoulliFinite q (q ^ i) k)
      ≤ ∑ i ∈ Finset.range (n + 1),
          (α i).toReal *
            tvDist ((extremeQMeasure q n i).map (finPrefixProj hkn))
              (qBernoulliFinite q (q ^ i) k) :=
        tvDist_finsetSum_smul_le (Finset.range (n + 1)) α _ _ hα_sum
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (α i).toReal * (qFiniteRateConst q k * q ^ n) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (tvDist_extremeQMeasure_qBernoulliFinite_le hq₀ hq₁
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hkn)
          ENNReal.toReal_nonneg
    _ = qFiniteRateConst q k * q ^ n := by
        rw [← Finset.sum_mul, hα_toReal_sum, one_mul]

/-- Existential-constant formulation of the finite $q$-de Finetti approximation theorem for
`0 < q < 1`: there exists a sequence of nonnegative constants `c k` depending only on `(q, k)` such
that every $q$-exchangeable probability measure on `Fin n → Bool` is approximated within
`c k * q ^ n` in total variation across all prefix horizons `k ≤ n` by a `qInterval q` mixture. -/
theorem qDeFinettiFinite_exists_rate {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
      ∀ (n : ℕ) (P : Measure (Fin n → Bool)), IsProbabilityMeasure P → IsQExchangeable q P →
        ∃ μ : Measure (qInterval q), IsProbabilityMeasure μ ∧
          ∀ (k : ℕ) (hkn : k ≤ n),
            tvDist (P.map (finPrefixProj hkn)) (qDeFinettiMixtureFinite q μ k) ≤ c k * q ^ n := by
  refine ⟨qFiniteRateConst q, qFiniteRateConst_nonneg hq₀ hq₁,
    fun n P hPprob hPexch ↦ ?_⟩
  let _ : IsProbabilityMeasure P := hPprob
  obtain ⟨μ, hμ, hbound⟩ := exists_qDeFinettiMixtureFinite_tvDist_le hq₀ hq₁ P hPexch
  exact ⟨μ, hμ, fun k hkn ↦ hbound hkn⟩

end FiniteQDeFinetti

/-! ### 3. Weak-compactness surjectivity, the Gnedin--Olshanski bijection, and extreme points -/

section InfiniteQDeFinetti

private lemma map_finPrefixProj_map_prefixProj {n k : ℕ} (P : Measure (ℕ → Bool)) (hkn : k ≤ n) :
    (P.map (TauCeti.Probability.prefixProj Bool n)).map (finPrefixProj hkn) =
      P.map (TauCeti.Probability.prefixProj Bool k) :=
  Measure.map_map (measurable_finPrefixProj hkn) (TauCeti.Probability.measurable_prefixProj n)

/-- Surjectivity of the infinite $q$-de Finetti mixture map (`0 < q < 1`): every $q$-exchangeable
probability measure `P` on `ℕ → Bool` arises as `qDeFinettiMixtureInf q μ` for a Borel probability
measure `μ` on `qInterval q`, proved by passing from finite $O(q^n)$ approximations to a
weakly convergent subsequence on the compact space `ProbabilityMeasure (qInterval q)`. -/
theorem exists_qDeFinettiMixtureInf_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (hP : IsQExchangeableInf q P) :
    ∃ μ : Measure (qInterval q), IsProbabilityMeasure μ ∧ P = qDeFinettiMixtureInf q μ := by
  classical
  let _ : CompactSpace (qInterval q) := compactSpace_qInterval hq₀ hq₁
  have hPn_prob : ∀ n : ℕ, IsProbabilityMeasure (P.map (TauCeti.Probability.prefixProj Bool n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff
      (TauCeti.Probability.measurable_prefixProj n).aemeasurable).mpr inferInstance
  have hPn_exch := (isQExchangeableInf_iff_forall_prefix hq₀ P).mp hP
  choose μ_raw hμ_prob hμ_rate using fun n ↦
    @exists_qDeFinettiMixtureFinite_tvDist_le q hq₀ hq₁ n
      (P.map (TauCeti.Probability.prefixProj Bool n)) (hPn_prob n) (hPn_exch n)
  let μs : ℕ → ProbabilityMeasure (qInterval q) := fun n ↦ ⟨μ_raw n, hμ_prob n⟩
  obtain ⟨μ, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq μs
  refine ⟨(μ : Measure (qInterval q)), inferInstance, ?_⟩
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun k ↦ ?_
  rw [map_prefixProj_qDeFinettiMixtureInf]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [← ofReal_measureReal (μ := P.map (TauCeti.Probability.prefixProj Bool k)) (s := {w}),
    ← ofReal_measureReal (μ := qDeFinettiMixtureFinite q (μ : Measure (qInterval q)) k) (s := {w})]
  congr 1
  let g : qInterval q →ᵇ ℝ := mkOfCompact
    ⟨fun x : qInterval q ↦ (qBernoulliFinite q x.1 k).real {w},
      continuous_qBernoulliFinite_real_singleton hq₀ hq₁ k w⟩
  have hweak : Tendsto (fun m ↦ (qDeFinettiMixtureFinite q (μ_raw (φ m)) k).real {w}) atTop
      (𝓝 ((qDeFinettiMixtureFinite q (μ : Measure (qInterval q)) k).real {w})) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) g
    have hfun : (fun m ↦ ∫ x, g x ∂(μs (φ m) : Measure (qInterval q))) =
        fun m ↦ (qDeFinettiMixtureFinite q (μ_raw (φ m)) k).real {w} := by
      ext m
      exact (qDeFinettiMixtureFinite_real_apply q (μ_raw (φ m)) k (measurableSet_singleton w)).symm
    have hlim : ∫ x, g x ∂(μ : Measure (qInterval q)) =
        (qDeFinettiMixtureFinite q (μ : Measure (qInterval q)) k).real {w} :=
      (qDeFinettiMixtureFinite_real_apply q (μ : Measure (qInterval q)) k
        (measurableSet_singleton w)).symm
    rwa [Function.comp_def, hfun, hlim] at ht
  have htv_lim : Tendsto (fun m ↦ (qDeFinettiMixtureFinite q (μ_raw (φ m)) k).real {w}) atTop
      (𝓝 ((P.map (TauCeti.Probability.prefixProj Bool k)).real {w})) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow_zero : Tendsto (fun m ↦ qFiniteRateConst q k * q ^ φ m) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).comp
        hφ_mono.tendsto_atTop).const_mul (qFiniteRateConst q k)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hpow_zero
    filter_upwards [eventually_ge_atTop k] with m hm
    have hkφ : k ≤ φ m := hm.trans (hφ_mono.id_le m)
    let _ : IsProbabilityMeasure (P.map (TauCeti.Probability.prefixProj Bool k)) := hPn_prob k
    let _ : IsProbabilityMeasure (μ_raw (φ m)) := hμ_prob (φ m)
    let _ : IsProbabilityMeasure (qDeFinettiMixtureFinite q (μ_raw (φ m)) k) :=
      isProbabilityMeasure_qDeFinettiMixtureFinite hq₀ hq₁ (μ_raw (φ m)) k
    have h2 := two_mul_abs_measureReal_sub_le_tvDist
      (P.map (TauCeti.Probability.prefixProj Bool k))
      (qDeFinettiMixtureFinite q (μ_raw (φ m)) k) (measurableSet_singleton w)
    have hrate := hμ_rate (φ m) hkφ
    rw [map_finPrefixProj_map_prefixProj P hkφ] at hrate
    rw [Real.norm_eq_abs, abs_sub_comm]
    linarith [abs_nonneg ((P.map (TauCeti.Probability.prefixProj Bool k)).real {w} -
      (qDeFinettiMixtureFinite q (μ_raw (φ m)) k).real {w})]
  exact tendsto_nhds_unique htv_lim hweak

/-- Existence and uniqueness (`∃!`) of the directing probability measure on `qInterval q` for any
infinite $q$-exchangeable probability measure `P` on `ℕ → Bool` (`0 < q < 1`). -/
theorem existsUnique_qDeFinettiMixtureInf {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (hP : IsQExchangeableInf q P) :
    ∃! μ : ProbabilityMeasure (qInterval q), P = qDeFinettiMixtureInf q μ.toMeasure := by
  obtain ⟨μ, hμ_prob, hP_eq⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P hP
  let _ : IsProbabilityMeasure μ := hμ_prob
  refine ⟨⟨μ, hμ_prob⟩, hP_eq, fun ν hν ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  change (ν : Measure (qInterval q)) = μ
  exact qDeFinettiMixtureInf_injective hq₀ hq₁ (hν.symm.trans hP_eq)

/-- The Gnedin--Olshanski equivalence between Borel probability measures on `qInterval q`
(`0 < q < 1`) and $q$-exchangeable probability measures on `ℕ → Bool`. -/
noncomputable def qDeFinettiEquiv {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ProbabilityMeasure (qInterval q) ≃
      {P : ProbabilityMeasure (ℕ → Bool) // IsQExchangeableInf q P.toMeasure} :=
  Equiv.ofBijective
    (fun μ ↦ ⟨⟨qDeFinettiMixtureInf q μ.toMeasure,
      isProbabilityMeasure_qDeFinettiMixtureInf hq₀ hq₁ μ.toMeasure⟩,
      isQExchangeableInf_qDeFinettiMixtureInf q μ.toMeasure⟩)
    ⟨fun μ ν h ↦ ProbabilityMeasure.toMeasure_injective
        (qDeFinettiMixtureInf_injective hq₀ hq₁ (congrArg (fun x ↦ x.1.toMeasure) h)),
      fun ⟨P, hP⟩ ↦ by
        obtain ⟨μ, hμ, hP_eq⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P.toMeasure hP
        exact ⟨⟨μ, hμ⟩, Subtype.ext (ProbabilityMeasure.toMeasure_injective hP_eq.symm)⟩⟩

/-- Definitional unfolding of `qDeFinettiEquiv`. -/
theorem qDeFinettiEquiv_def {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    qDeFinettiEquiv hq₀ hq₁ =
      Equiv.ofBijective
        (fun μ ↦ ⟨⟨qDeFinettiMixtureInf q μ.toMeasure,
          isProbabilityMeasure_qDeFinettiMixtureInf hq₀ hq₁ μ.toMeasure⟩,
          isQExchangeableInf_qDeFinettiMixtureInf q μ.toMeasure⟩)
        ⟨fun μ ν h ↦ ProbabilityMeasure.toMeasure_injective
            (qDeFinettiMixtureInf_injective hq₀ hq₁ (congrArg (fun x ↦ x.1.toMeasure) h)),
          fun ⟨P, hP⟩ ↦ by
            obtain ⟨μ, hμ, hP_eq⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P.toMeasure hP
            exact ⟨⟨μ, hμ⟩, Subtype.ext (ProbabilityMeasure.toMeasure_injective hP_eq.symm)⟩⟩ :=
  rfl

/-- Underlying measure of `qDeFinettiEquiv hq₀ hq₁ μ`. -/
@[simp, grind =] theorem qDeFinettiEquiv_apply_toMeasure {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (μ : ProbabilityMeasure (qInterval q)) :
    ((qDeFinettiEquiv hq₀ hq₁ μ).1 : Measure (ℕ → Bool)) =
      qDeFinettiMixtureInf q μ.toMeasure := rfl

/-- Applying `qDeFinettiMixtureInf q` to `(qDeFinettiEquiv hq₀ hq₁).symm P` recovers `P`. -/
@[simp, grind =] theorem qDeFinettiMixtureInf_qDeFinettiEquiv_symm {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1)
    (P : {P : ProbabilityMeasure (ℕ → Bool) // IsQExchangeableInf q P.toMeasure}) :
    qDeFinettiMixtureInf q ((qDeFinettiEquiv hq₀ hq₁).symm P).toMeasure = P.1.toMeasure := by
  have h := congrArg
    (fun Q : {P : ProbabilityMeasure (ℕ → Bool) // IsQExchangeableInf q P.toMeasure} ↦
      (Q.1 : Measure (ℕ → Bool)))
    ((qDeFinettiEquiv hq₀ hq₁).apply_symm_apply P)
  rwa [qDeFinettiEquiv_apply_toMeasure] at h

/-- Uniqueness characterization of `(qDeFinettiEquiv hq₀ hq₁).symm P`. -/
theorem qDeFinettiEquiv_symm_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {P : {P : ProbabilityMeasure (ℕ → Bool) // IsQExchangeableInf q P.toMeasure}}
    {μ : ProbabilityMeasure (qInterval q)}
    (h : P.1.toMeasure = qDeFinettiMixtureInf q μ.toMeasure) :
    (qDeFinettiEquiv hq₀ hq₁).symm P = μ := by
  apply (qDeFinettiEquiv hq₀ hq₁).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (ProbabilityMeasure.toMeasure_injective h)

/-- Evaluating `qDeFinettiEquiv` at the Dirac probability measure `(Measure.dirac x)` yields
`qBernoulliInf q x.1`. -/
@[simp, grind =] theorem qDeFinettiEquiv_dirac {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (x : qInterval q) :
    qDeFinettiEquiv hq₀ hq₁ (Measure.dirac x).toProbabilityMeasure =
      ⟨⟨qBernoulliInf q x.1, isProbabilityMeasure_qBernoulliInf hq₀ hq₁ x.2⟩,
        isQExchangeableInf_qBernoulliInf q x.1⟩ := by
  refine Subtype.ext (ProbabilityMeasure.toMeasure_injective ?_)
  simp

private lemma isZeroOneMeasure_of_extreme_qDeFinettiMixtureInf {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {μ : Measure (qInterval q)} [IsProbabilityMeasure μ]
    (hext : ∀ P₁ ∈ {P : Measure (ℕ → Bool) | IsQExchangeableInf q P ∧ IsProbabilityMeasure P},
      ∀ P₂ ∈ {P : Measure (ℕ → Bool) | IsQExchangeableInf q P ∧ IsProbabilityMeasure P},
        qDeFinettiMixtureInf q μ ∈ openSegment ℝ≥0∞ P₁ P₂ → P₁ = qDeFinettiMixtureInf q μ) :
    IsZeroOneMeasure μ := by
  refine ⟨fun s hs ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hs0, hs1⟩ := hnot
  let a := μ s
  let b := μ sᶜ
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, measure_univ]
  have ha_lt : a < 1 := lt_of_le_of_ne (prob_le_one (μ := μ)) hs1
  have ha_pos : 0 < a := pos_iff_ne_zero.mpr hs0
  have hb_pos : 0 < b := by
    have hb_eq : b = 1 - a := by rw [← hab, ENNReal.add_sub_cancel_left (ne_top_of_lt ha_lt)]
    rw [hb_eq]
    exact tsub_pos_iff_lt.mpr ha_lt
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha_lt
  have hb_ne_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  let μ₁ : Measure (qInterval q) := a⁻¹ • μ.restrict s
  let μ₂ : Measure (qInterval q) := b⁻¹ • μ.restrict sᶜ
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    dsimp only [μ₁]
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel ha_pos.ne' ha_ne_top]⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    dsimp only [μ₂]
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hb_pos.ne' hb_ne_top]⟩
  have hμ_comb : a • μ₁ + b • μ₂ = μ := by
    dsimp only [μ₁, μ₂]
    rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel ha_pos.ne' ha_ne_top,
      ENNReal.mul_inv_cancel hb_pos.ne' hb_ne_top, one_smul, one_smul,
      Measure.restrict_add_restrict_compl hs]
  have hseg : qDeFinettiMixtureInf q μ ∈
      openSegment ℝ≥0∞ (qDeFinettiMixtureInf q μ₁) (qDeFinettiMixtureInf q μ₂) := by
    refine ⟨a, b, ha_pos, hb_pos, hab, ?_⟩
    rw [← qDeFinettiMixtureInf_smul, ← qDeFinettiMixtureInf_smul, ← qDeFinettiMixtureInf_add,
      hμ_comb]
  have hP₁_eq := hext (qDeFinettiMixtureInf q μ₁)
    ⟨isQExchangeableInf_qDeFinettiMixtureInf q μ₁,
      @isProbabilityMeasure_qDeFinettiMixtureInf q hq₀ hq₁ μ₁ hμ₁_prob⟩
    (qDeFinettiMixtureInf q μ₂)
    ⟨isQExchangeableInf_qDeFinettiMixtureInf q μ₂,
      @isProbabilityMeasure_qDeFinettiMixtureInf q hq₀ hq₁ μ₂ hμ₂_prob⟩ hseg
  let _ : IsProbabilityMeasure μ₁ := hμ₁_prob
  have hμ₁_eq : μ₁ = μ := qDeFinettiMixtureInf_injective hq₀ hq₁ hP₁_eq
  have heval := congrArg (fun ν : Measure (qInterval q) ↦ ν s) hμ₁_eq
  dsimp only [μ₁] at heval
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_self,
    ENNReal.inv_mul_cancel ha_pos.ne' ha_ne_top] at heval
  exact hs1 heval.symm

/-- For `0 < q < 1`, the extreme points of the convex set of $q$-exchangeable probability measures
on `ℕ → Bool` are precisely `{qBernoulliInf q x.1 | x : qInterval q}`. -/
theorem extremePoints_qExchangeableInf_probabilityMeasures {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Set.extremePoints ℝ≥0∞
      {P : Measure (ℕ → Bool) | IsQExchangeableInf q P ∧ IsProbabilityMeasure P} =
      Set.range (fun x : qInterval q ↦ qBernoulliInf q x.1) := by
  let S : Set (Measure (ℕ → Bool)) := {P | IsQExchangeableInf q P ∧ IsProbabilityMeasure P}
  ext P; simp only [Set.mem_range]; constructor
  · intro hP_ext
    obtain ⟨⟨hP_exch, hP_prob⟩, hextr⟩ := mem_extremePoints_iff_left.mp hP_ext
    let _ : IsProbabilityMeasure P := hP_prob
    obtain ⟨μ, hμ_prob, rfl⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P hP_exch
    let _ : IsProbabilityMeasure μ := hμ_prob
    let _ : StandardBorelSpace (qInterval q) :=
      (isClosed_qInterval hq₀ hq₁).measurableSet.standardBorel
    let _ : IsZeroOneMeasure μ := isZeroOneMeasure_of_extreme_qDeFinettiMixtureInf hq₀ hq₁ hextr
    obtain ⟨x, rfl⟩ := MeasureTheory.IsZeroOneMeasure.exists_eq_dirac (μ := μ)
    exact ⟨x, (qDeFinettiMixtureInf_dirac q x).symm⟩
  · rintro ⟨x, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨isQExchangeableInf_qBernoulliInf q x.1,
      isProbabilityMeasure_qBernoulliInf hq₀ hq₁ x.2⟩, ?_⟩
    rintro P₁ ⟨hP₁_exch, hP₁_prob⟩ P₂ ⟨hP₂_exch, hP₂_prob⟩ ⟨a, b, ha, _, hab, hcomb⟩
    let _ : IsProbabilityMeasure P₁ := hP₁_prob
    let _ : IsProbabilityMeasure P₂ := hP₂_prob
    obtain ⟨μ₁, hμ₁_prob, rfl⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P₁ hP₁_exch
    obtain ⟨μ₂, hμ₂_prob, rfl⟩ := exists_qDeFinettiMixtureInf_eq hq₀ hq₁ P₂ hP₂_exch
    let _ : IsProbabilityMeasure μ₁ := hμ₁_prob
    let _ : IsProbabilityMeasure μ₂ := hμ₂_prob
    have hcomb_prob : IsProbabilityMeasure (a • μ₁ + b • μ₂) := ⟨by
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        measure_univ, measure_univ, mul_one, mul_one, hab]⟩
    have hmix_eq : qDeFinettiMixtureInf q (a • μ₁ + b • μ₂) =
        qDeFinettiMixtureInf q (Measure.dirac x) := by
      rw [qDeFinettiMixtureInf_add, qDeFinettiMixtureInf_smul, qDeFinettiMixtureInf_smul, hcomb,
        qDeFinettiMixtureInf_dirac]
    have hdirac := qDeFinettiMixtureInf_injective hq₀ hq₁ hmix_eq
    have hsmul := (TauCeti.eq_smul_dirac_and_eq_smul_dirac_of_add_eq_dirac hdirac).1
    have hμ₁_dirac : μ₁ = Measure.dirac x := by
      refine μ₁.eq_smul_dirac_of_forall_notMem x (fun s hs hxs ↦ ?_) |>.trans (by simp)
      have hev := congrArg (fun ν : Measure (qInterval q) ↦ ν s) hsmul
      rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' x hs, Set.indicator_of_notMem hxs, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left ha.ne'
    rw [hμ₁_dirac, qDeFinettiMixtureInf_dirac]

end InfiniteQDeFinetti

/-! ### 4. Sharpness of the $O(q^n)$ convergence rate -/

section Sharpness

/-- Matched-parameter sharpness lower bound: for `0 < q < 1` and `k ≤ n₁ ≤ n`,
`qSharpLowerConst q k * q ^ n ≤
  tvDist ((extremeQMeasure q n n₁).map (finPrefixProj (hk.trans hn₁)))
    (qBernoulliFinite q (q ^ n₁) k)`. -/
theorem qSharpLowerConst_mul_pow_le_tvDist_extremeQMeasure {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n n₁ k : ℕ} (hk : k ≤ n₁) (hn₁ : n₁ ≤ n) :
    qSharpLowerConst q k * q ^ n ≤
      tvDist ((extremeQMeasure q n n₁).map (finPrefixProj (hk.trans hn₁)))
        (qBernoulliFinite q (q ^ n₁) k) := by
  rw [tvDist_extremeQMeasure_qBernoulliFinite_eq hq₀ hq₁ hn₁ (hk.trans hn₁)]
  exact qSharpLowerConst_mul_pow_le_sum_qBinom_mul_zpow_abs hq₀ hq₁ hk hn₁

private lemma qBernoulliFinite_two_combination_ge {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (x : qInterval q) :
    (1 - q) ^ 2 * q ^ 2 ≤
      (1 - q) ^ 2 * (qBernoulliFinite q x.1 2).real {splitBoolWord 2 0} +
        q ^ 2 * (qBernoulliFinite q x.1 2).real {splitBoolWord 2 2} := by
  rw [qBernoulliFinite_real_splitBoolWord hq₀ hq₁ x.2 (Nat.zero_le 2),
    qBernoulliSplitWeight_zero_right,
    qBernoulliFinite_real_splitBoolWord hq₀ hq₁ x.2 (le_refl 2),
    qBernoulliSplitWeight_def, sub_self, mul_zero, neg_zero, zpow_zero, Nat.sub_self, pow_zero,
    mul_one, one_mul, QAnalogue.qPochhammer_succ_right, QAnalogue.qPochhammer_one, pow_one]
  rcases mem_qInterval_iff.mp x.2 with hx0 | ⟨m, hxm⟩
  · rw [hx0]; norm_num
    exact mul_le_of_le_one_left (sq_nonneg q) (by nlinarith)
  · rw [← hxm]
    match m with
    | 0 =>
      rw [pow_zero]; norm_num
      exact mul_le_of_le_one_right (sq_nonneg (1 - q)) (by nlinarith)
    | 1 =>
      rw [pow_one, mul_inv_cancel₀ hq₀.ne', sub_self, mul_zero, mul_zero, add_zero]
    | r + 2 =>
      have hmul_inv : q ^ (r + 2) * q⁻¹ = q ^ (r + 1) := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hq₀.ne', mul_one]
      rw [hmul_inv]
      have hr2 : q ^ (r + 2) ≤ q ^ 1 := pow_le_pow_of_le_one hq₀.le hq₁.le (by omega)
      have hr1 : q ^ (r + 1) ≤ q ^ 1 := pow_le_pow_of_le_one hq₀.le hq₁.le (by omega)
      rw [pow_one] at hr2 hr1
      have hprod : (1 - q) ^ 2 ≤ (1 - q ^ (r + 2)) * (1 - q ^ (r + 1)) := by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hq₁.le) (by linarith)
      have hterm1 : 0 ≤ (1 - q) ^ 2 * (q ^ (r + 2)) ^ 2 := by positivity
      have hterm2 : (1 - q) ^ 2 * q ^ 2 ≤ q ^ 2 * ((1 - q ^ (r + 2)) * (1 - q ^ (r + 1))) := by
        rw [mul_comm ((1 - q) ^ 2) (q ^ 2)]
        exact mul_le_mul_of_nonneg_left hprod (sq_nonneg q)
      linarith

private lemma extremeQMeasure_one_prefix_two_bounds {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (hn2 : 2 ≤ n) :
    ((extremeQMeasure q n 1).map (finPrefixProj hn2)).real {splitBoolWord 2 2} = 0 ∧
      ((extremeQMeasure q n 1).map (finPrefixProj hn2)).real {splitBoolWord 2 0} ≤
        q ^ 2 - (1 - q ^ 2) * q ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hπ : finPrefixProj (α := Bool) hn2 = fun x i ↦ x (i.castLE hn2) :=
    funext fun x ↦ finPrefixProj_def hn2 x
  rw [hπ, extremeQMeasure_map_prefix_real_splitBoolWord hq₀ hn1 hn2 (le_refl 2),
    extremeQMeasure_map_prefix_real_splitBoolWord hq₀ hn1 hn2 (Nat.zero_le 2)]
  refine ⟨by rw [intQBinom_of_neg q (n - 2) (by omega), zero_div, mul_zero], ?_⟩
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  have h1qn_pos : 0 < 1 - q ^ n :=
    sub_pos.mpr (lt_of_le_of_lt (pow_le_pow_of_le_one hq₀.le hq₁.le hn1) (by simpa using hq₁))
  have h1qn_le : 1 - q ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hq₀.le n)
  rw [show (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = (2 : ℤ) by
      norm_num, zpow_ofNat,
    show (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) by norm_num, intQBinom_natCast,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_one_right, qInt_eq_one_sub_pow_div hq₁.ne,
    qInt_eq_one_sub_pow_div hq₁.ne, div_div_div_cancel_right₀ h1q]
  have hdiff : q ^ 2 - q ^ 2 * ((1 - q ^ (n - 2)) / (1 - q ^ n)) =
      ((1 - q ^ 2) * q ^ n) / (1 - q ^ n) := by
    have hpow_eq : q ^ 2 * q ^ (n - 2) = q ^ n := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    rw [eq_div_iff h1qn_pos.ne', sub_mul, mul_assoc (q ^ 2), div_mul_cancel₀ _ h1qn_pos.ne',
      ← hpow_eq]
    ring
  have hlow : (1 - q ^ 2) * q ^ n ≤ ((1 - q ^ 2) * q ^ n) / (1 - q ^ n) := by
    have hnn : 0 ≤ (1 - q ^ 2) * q ^ n :=
      mul_nonneg (sub_nonneg.mpr (by nlinarith)) (pow_nonneg hq₀.le n)
    simpa using div_le_div_of_nonneg_left hnn h1qn_pos h1qn_le
  linarith

/-- Universal sharpness of the $O(q^n)$ rate over **every** directing probability measure: for
`0 < q < 1`, `2 ≤ k ≤ n`, and any probability measure `μ` on `qInterval q`, the $k$-prefix
marginal of `extremeQMeasure q n 1` has total-variation distance at least
`2 * (1 - q) ^ 2 * (1 - q ^ 2) * q ^ n` from `qDeFinettiMixtureFinite q μ k`. -/
theorem qDeFinettiFinite_rate_sharp_forall_measure {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (μ : Measure (qInterval q)) [IsProbabilityMeasure μ] :
    2 * (1 - q) ^ 2 * (1 - q ^ 2) * q ^ n ≤
      tvDist ((extremeQMeasure q n 1).map (finPrefixProj hkn))
        (qDeFinettiMixtureFinite q μ k) := by
  have hn2 : 2 ≤ n := hk.trans hkn
  have hn1 : 1 ≤ n := by omega
  let _ : CompactSpace (qInterval q) := compactSpace_qInterval hq₀ hq₁
  let P := extremeQMeasure q n 1
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_extremeQMeasure hq₀ hn1
  let _ : IsProbabilityMeasure (P.map (finPrefixProj hkn)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finPrefixProj hkn).aemeasurable).mpr
      inferInstance
  let P₂ := P.map (finPrefixProj hn2)
  let _ : IsProbabilityMeasure P₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finPrefixProj hn2).aemeasurable).mpr
      inferInstance
  let Q₂ := qDeFinettiMixtureFinite q μ 2
  let _ : IsProbabilityMeasure Q₂ := isProbabilityMeasure_qDeFinettiMixtureFinite hq₀ hq₁ μ 2
  let _ : IsProbabilityMeasure (qDeFinettiMixtureFinite q μ k) :=
    isProbabilityMeasure_qDeFinettiMixtureFinite hq₀ hq₁ μ k
  have hmono :
      tvDist P₂ Q₂ ≤ tvDist (P.map (finPrefixProj hkn)) (qDeFinettiMixtureFinite q μ k) := by
    have hP_proj : (P.map (finPrefixProj hkn)).map (finPrefixProj hk) = P₂ := by
      rw [Measure.map_map (measurable_finPrefixProj hk) (measurable_finPrefixProj hkn),
        finPrefixProj_comp]
    calc tvDist P₂ Q₂
        = tvDist ((P.map (finPrefixProj hkn)).map (finPrefixProj hk))
            ((qDeFinettiMixtureFinite q μ k).map (finPrefixProj hk)) := by
          rw [hP_proj, map_finPrefixProj_qDeFinettiMixtureFinite]
      _ ≤ tvDist (P.map (finPrefixProj hkn)) (qDeFinettiMixtureFinite q μ k) :=
          tvDist_map_le _ _ (measurable_finPrefixProj hk)
  let w₀₀ := splitBoolWord 2 0
  let w₁₁ := splitBoolWord 2 2
  have hint₀₀ : Integrable (fun x : qInterval q ↦ (qBernoulliFinite q x.1 2).real {w₀₀}) μ :=
    (continuous_qBernoulliFinite_real_singleton hq₀ hq₁ 2 w₀₀).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint₁₁ : Integrable (fun x : qInterval q ↦ (qBernoulliFinite q x.1 2).real {w₁₁}) μ :=
    (continuous_qBernoulliFinite_real_singleton hq₀ hq₁ 2 w₁₁).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hQ₂_comb : (1 - q) ^ 2 * q ^ 2 ≤ (1 - q) ^ 2 * Q₂.real {w₀₀} + q ^ 2 * Q₂.real {w₁₁} := by
    have hmono_int : ∫ _ : qInterval q, (1 - q) ^ 2 * q ^ 2 ∂μ ≤
        ∫ x : qInterval q,
          ((1 - q) ^ 2 * (qBernoulliFinite q x.1 2).real {w₀₀} +
            q ^ 2 * (qBernoulliFinite q x.1 2).real {w₁₁}) ∂μ :=
      integral_mono (integrable_const _)
        ((hint₀₀.const_mul ((1 - q) ^ 2)).add (hint₁₁.const_mul (q ^ 2)))
        (qBernoulliFinite_two_combination_ge hq₀ hq₁)
    rw [integral_const, probReal_univ, one_smul,
      integral_add (hint₀₀.const_mul _) (hint₁₁.const_mul _),
      integral_const_mul, integral_const_mul,
      ← qDeFinettiMixtureFinite_real_apply q μ 2 (measurableSet_singleton w₀₀),
      ← qDeFinettiMixtureFinite_real_apply q μ 2 (measurableSet_singleton w₁₁)] at hmono_int
    exact hmono_int
  obtain ⟨hP₂_11, hP₂_00⟩ := extremeQMeasure_one_prefix_two_bounds hq₀ hq₁ hn2
  have hdiff₀₀ : 2 * (Q₂.real {w₀₀} - P₂.real {w₀₀}) ≤ tvDist P₂ Q₂ := by
    have h2 := two_mul_abs_measureReal_sub_le_tvDist P₂ Q₂ (measurableSet_singleton w₀₀)
    rw [abs_sub_comm] at h2
    linarith [le_abs_self (Q₂.real {w₀₀} - P₂.real {w₀₀})]
  have hdiff₁₁ : 2 * (Q₂.real {w₁₁} - P₂.real {w₁₁}) ≤ tvDist P₂ Q₂ := by
    have h2 := two_mul_abs_measureReal_sub_le_tvDist P₂ Q₂ (measurableSet_singleton w₁₁)
    rw [abs_sub_comm] at h2
    linarith [le_abs_self (Q₂.real {w₁₁} - P₂.real {w₁₁})]
  have hD₂_nonneg : 0 ≤ tvDist P₂ Q₂ := by
    have h0 := two_mul_abs_measureReal_sub_le_tvDist P₂ Q₂ MeasurableSet.empty
    linarith [abs_nonneg (P₂.real ∅ - Q₂.real ∅)]
  have hcoeff_le : (1 - q) ^ 2 + q ^ 2 ≤ 1 := by nlinarith
  have htv₂ : 2 * (1 - q) ^ 2 * (1 - q ^ 2) * q ^ n ≤ tvDist P₂ Q₂ := by
    change P₂.real {w₁₁} = 0 at hP₂_11
    change P₂.real {w₀₀} ≤ q ^ 2 - (1 - q ^ 2) * q ^ n at hP₂_00
    calc 2 * (1 - q) ^ 2 * (1 - q ^ 2) * q ^ n
        = 2 * ((1 - q) ^ 2 * q ^ 2 - (1 - q) ^ 2 * (q ^ 2 - (1 - q ^ 2) * q ^ n)) := by ring
      _ ≤ 2 * (((1 - q) ^ 2 * Q₂.real {w₀₀} + q ^ 2 * Q₂.real {w₁₁}) -
            (1 - q) ^ 2 * P₂.real {w₀₀}) := by
          gcongr
      _ = (1 - q) ^ 2 * (2 * (Q₂.real {w₀₀} - P₂.real {w₀₀})) +
            q ^ 2 * (2 * (Q₂.real {w₁₁} - P₂.real {w₁₁})) := by
          rw [hP₂_11]; ring
      _ ≤ (1 - q) ^ 2 * tvDist P₂ Q₂ + q ^ 2 * tvDist P₂ Q₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff₀₀ (sq_nonneg (1 - q)))
            (mul_le_mul_of_nonneg_left hdiff₁₁ (sq_nonneg q))
      _ = ((1 - q) ^ 2 + q ^ 2) * tvDist P₂ Q₂ := by ring
      _ ≤ 1 * tvDist P₂ Q₂ := mul_le_mul_of_nonneg_right hcoeff_le hD₂_nonneg
      _ = tvDist P₂ Q₂ := one_mul _
  exact htv₂.trans hmono

end Sharpness

end Papers.arxiv_2506_01176
