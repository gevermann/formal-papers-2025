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

public import PaperLib.Analysis.Approximation.BernsteinKantorovich
public import PaperLib.Analysis.Approximation.Paltanea
public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Statistics.Nonparametric.MassartDkwExt

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for Random Positive Linear Operators (`arXiv:2508.13931v1`)

Core estimators, variance operators, and explicit non-asymptotic constants for José A. Adell,
J. T. Alcalá, and C. Sangüesa, *"Random positive linear operators and their applications to
nonparametric statistics"*, `arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2508_13931`.

## Main declarations

* `Papers.arxiv_2508_13931.cdfUnitInterval`,
  `Papers.arxiv_2508_13931.varianceWeightCdf`,
  `Papers.arxiv_2508_13931.iteratedDerivUnitInterval`:
  continuous restrictions of a distribution function $F$, its Bernoulli variance profile
  $\sigma^2(F) = F(1 - F)$, and its $k$-th derivative $F^{(k)}$ to `unitInterval`.
* `Papers.arxiv_2508_13931.empiricalBernstein`,
  `Papers.arxiv_2508_13931.empiricalBernsteinDeriv`:
  random Bernstein polynomial estimator $B_m(Y_n; \cdot)$ and its $k$-th derivative estimator
  $B_m^{(k)}(Y_n; \cdot)$ associated with a finite sample $x : \kappa \to \mathbb{R}$.
* `Papers.arxiv_2508_13931.bandScale`,
  `Papers.arxiv_2508_13931.bernsteinInteriorWeight`,
  `Papers.arxiv_2508_13931.intervalQuantile`,
  `Papers.arxiv_2508_13931.centralBinomMax`,
  `Papers.arxiv_2508_13931.derivRateRatio`,
  `Papers.arxiv_2508_13931.derivIntervalScale`:
  explicit constants $l_{k,\alpha}(m)$, $q_m(x)$, $l_\alpha$, $d_k$, $r_k(m)$, and $s_k(m)$.
* `Papers.arxiv_2508_13931.squaredBinomUniformMeasure`,
  `Papers.arxiv_2508_13931.derivVarianceOperator`:
  the law of $\widetilde{R}_{k-1} + \widetilde{V}$ on $[0, k]$ and the specialized shifted-binomial
  positive linear operator $L_{m,k}(\rho; \cdot)$ governing derivative variance bounds.

## Source correspondence

* `randlindArxiv.tex`:
  `\label{pampiri}`, `\label{dfskm}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix Lemma A.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### Continuous Restrictions of Distribution Functions and Iterated Derivatives -/

/-- Restriction of a distribution function `cdf Q` continuous on `[0, 1]` to an element of
`C(unitInterval, ℝ)`. -/
noncomputable def cdfUnitInterval (Q : Measure ℝ)
    (hQ : ContinuousOn (cdf Q) unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ cdf Q x, hQ.domRestrict⟩

/-- Explicit unfolding of `cdfUnitInterval`. -/
lemma cdfUnitInterval_def (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) :
    cdfUnitInterval Q hQ = ⟨fun x : unitInterval ↦ cdf Q x, hQ.domRestrict⟩ := by rfl

@[simp, grind =]
theorem cdfUnitInterval_apply (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) :
    cdfUnitInterval Q hQ x = cdf Q x := by rfl

/-- The variance profile $\sigma^2(F)(t) = F(t)(1 - F(t))$ on `unitInterval` associated with a
distribution function `F = cdf Q` continuous on `[0, 1]`. -/
noncomputable def varianceWeightCdf (Q : Measure ℝ)
    (hQ : ContinuousOn (cdf Q) unitInterval) : C(unitInterval, ℝ) :=
  cdfUnitInterval Q hQ * (1 - cdfUnitInterval Q hQ)

/-- Explicit unfolding of `varianceWeightCdf`. -/
lemma varianceWeightCdf_def (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) :
    varianceWeightCdf Q hQ = cdfUnitInterval Q hQ * (1 - cdfUnitInterval Q hQ) := by rfl

@[simp, grind =]
theorem varianceWeightCdf_apply (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) :
    varianceWeightCdf Q hQ x = cdf Q x * (1 - cdf Q x) := by
  simp [varianceWeightCdf_def]

/-- Nonnegativity $0 \le \sigma^2(F)(x)$ on `unitInterval`. -/
theorem varianceWeightCdf_nonneg (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) :
    0 ≤ varianceWeightCdf Q hQ x := by
  rw [varianceWeightCdf_apply]
  exact mul_nonneg (cdf_nonneg Q x) (sub_nonneg.mpr (cdf_le_one Q x))

/-- For a Borel probability measure `Q` concentrated on `[0, 1]`, `cdf Q 1 = 1`. -/
theorem cdf_one_of_measure_unitInterval {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hsupp : Q unitInterval = 1) :
    cdf Q 1 = 1 := by
  rw [cdf_eq_real, Measure.real]
  have hle : Q (Set.Iic 1) ≤ 1 := prob_le_one
  have hge : 1 ≤ Q (Set.Iic 1) :=
    hsupp ▸ measure_mono (fun t ht ↦ ht.2)
  rw [le_antisymm hle hge, ENNReal.toReal_one]

/-- For a Borel probability measure `Q` concentrated on `[0, 1]` with `Continuous (cdf Q)` on `ℝ`,
`cdf Q 0 = 0` and `Q {0} = 0`. -/
theorem cdf_zero_of_measure_unitInterval_of_continuous {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hsupp : Q unitInterval = 1) (hcont : Continuous (cdf Q)) :
    cdf Q 0 = 0 := by
  have hneg : ∀ x < (0 : ℝ), cdf Q x = 0 := by
    intro x hx
    rw [cdf_eq_real, Measure.real]
    have hdisj : Disjoint (Set.Iic x) unitInterval :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Icc] at hy1 hy2
        linarith
    have hzero : Q (Set.Iic x) = 0 := by
      have hcompl : Q unitIntervalᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp
      exact measure_mono_null (Disjoint.subset_compl_right hdisj) hcompl
    simp [hzero]
  have htend : Tendsto (cdf Q) (𝓝[<] 0) (𝓝 (cdf Q 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto (cdf Q) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun x hx ↦ (hneg x hx).symm))
  exact tendsto_nhds_unique htend htend0

/-- Almost-sure membership in `(0, 1]` for a probability measure concentrated on `[0, 1]` with
`cdf Q 0 = 0`. -/
theorem ae_mem_Ioc_of_measure_unitInterval {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hsupp : Q unitInterval = 1) (h0 : cdf Q 0 = 0) :
    ∀ᵐ t ∂Q, t ∈ Set.Ioc (0 : ℝ) 1 := by
  have hIic0 : Q (Set.Iic 0) = 0 := by
    have hreal : Q.real (Set.Iic 0) = 0 := by rwa [← cdf_eq_real]
    exact (measureReal_eq_zero_iff (h := measure_ne_top Q _)).mp hreal
  have hcompl0 : Q unitIntervalᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp
  rw [ae_iff]
  have hsub : {t : ℝ | t ∉ Set.Ioc (0 : ℝ) 1} ⊆ Set.Iic 0 ∪ unitIntervalᶜ := by
    intro t ht
    change t ∉ Set.Ioc (0 : ℝ) 1 at ht
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle0 | hgt1
    · exact Or.inl hle0
    · exact Or.inr fun hmem ↦ by linarith [hmem.2]
  exact measure_mono_null hsub (measure_union_null hIic0 hcompl0)

/-- Continuous restriction of the $k$-th iterated derivative `iteratedDerivWithin k f unitInterval`
of a $C^k([0, 1])$ function `f : ℝ → ℝ` to `C(unitInterval, ℝ)`. -/
noncomputable def iteratedDerivUnitInterval (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ k f unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ iteratedDerivWithin k f unitInterval x,
    (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩

/-- Explicit unfolding of `iteratedDerivUnitInterval`. -/
lemma iteratedDerivUnitInterval_def (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ k f unitInterval) :
    iteratedDerivUnitInterval k f hf =
      ⟨fun x : unitInterval ↦ iteratedDerivWithin k f unitInterval x,
        (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩ := by
  rfl

@[simp, grind =]
theorem iteratedDerivUnitInterval_apply (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ k f unitInterval) (x : unitInterval) :
    iteratedDerivUnitInterval k f hf x = iteratedDerivWithin k f unitInterval x := by rfl

/-- At order $k = 0$, `iteratedDerivUnitInterval 0 f hf` evaluates to `f x`. -/
theorem iteratedDerivUnitInterval_zero (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (0 : ℕ) f unitInterval) (x : unitInterval) :
    iteratedDerivUnitInterval 0 f hf x = f x := by
  simp

/-! ### Empirical Bernstein and Derivative Estimators -/

section EmpiricalEstimators

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The empirical Bernstein polynomial estimator $B_m(Y_n; \cdot) \in C([0, 1], \mathbb{R})$ of
degree $m$ associated with a finite sample $x : \kappa \to \mathbb{R}$. -/
noncomputable def empiricalBernstein (m : ℕ) (x : κ → ℝ) : C(unitInterval, ℝ) :=
  unitInterval.bernsteinDerivMap m 0 (empiricalCdfOfFintype x)

/-- Explicit unfolding of `empiricalBernstein`. -/
lemma empiricalBernstein_def (m : ℕ) (x : κ → ℝ) :
    empiricalBernstein m x =
      unitInterval.bernsteinDerivMap m 0 (empiricalCdfOfFintype x) := by rfl

@[simp, grind =]
theorem empiricalBernstein_apply (m : ℕ) (x : κ → ℝ) (t : unitInterval) :
    empiricalBernstein m x t = unitInterval.bernsteinPoly m (empiricalCdfOfFintype x) t := by
  simp [empiricalBernstein_def]

/-- Explicit binomial expansion $B_m(Y_n; t) = \sum_{j=0}^m Y_n(j / m) \binom{m}{j} t^j
(1 - t)^{m - j}$. -/
theorem empiricalBernstein_eq_sum (m : ℕ) (x : κ → ℝ) (t : unitInterval) :
    empiricalBernstein m x t =
      ∑ j ∈ Finset.range (m + 1),
        empiricalCdfOfFintype x ((j : ℝ) / m) * (m.choose j : ℝ) *
          (t : ℝ) ^ j * (1 - (t : ℝ)) ^ (m - j) := by
  rw [empiricalBernstein_apply, unitInterval.bernsteinPoly_def]

/-- The $k$-th derivative empirical Bernstein estimator $B_m^{(k)}(Y_n; \cdot) \in C([0, 1],
\mathbb{R})$ associated with a finite sample $x : \kappa \to \mathbb{R}$. -/
noncomputable def empiricalBernsteinDeriv (m k : ℕ) (x : κ → ℝ) : C(unitInterval, ℝ) :=
  unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x)

/-- Explicit unfolding of `empiricalBernsteinDeriv`. -/
lemma empiricalBernsteinDeriv_def (m k : ℕ) (x : κ → ℝ) :
    empiricalBernsteinDeriv m k x =
      unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x) := by rfl

@[simp, grind =]
theorem empiricalBernsteinDeriv_apply (m k : ℕ) (x : κ → ℝ) (t : unitInterval) :
    empiricalBernsteinDeriv m k x t =
      iteratedDeriv k (unitInterval.bernsteinPoly m (empiricalCdfOfFintype x)) t := by
  simp [empiricalBernsteinDeriv_def]

@[simp, grind =]
theorem empiricalBernsteinDeriv_zero (m : ℕ) (x : κ → ℝ) :
    empiricalBernsteinDeriv m 0 x = empiricalBernstein m x := by
  rw [empiricalBernsteinDeriv_def, empiricalBernstein_def]

/-- Forward-difference binomial expansion of $B_m^{(k)}(Y_n; t)$. -/
theorem empiricalBernsteinDeriv_eq_sum_fwdDiff (m k : ℕ) (x : κ → ℝ) (t : unitInterval) :
    empiricalBernsteinDeriv m k x t =
      (m.descFactorial k : ℝ) * ∑ j ∈ Finset.range (m - k + 1),
        (fwdDiff (1 / (m : ℝ)))^[k] (empiricalCdfOfFintype x) ((j : ℝ) / m) *
          ((m - k).choose j : ℝ) * (t : ℝ) ^ j * (1 - (t : ℝ)) ^ (m - k - j) := by
  rw [empiricalBernsteinDeriv_apply, unitInterval.iteratedDeriv_bernsteinPoly]

/-- Pointwise evaluation $x \mapsto B_m^{(k)}(Y_n(x); t)$ is Borel measurable on $\kappa \to
\mathbb{R}$. -/
theorem measurable_empiricalBernsteinDeriv_apply (m k : ℕ) (t : unitInterval) :
    Measurable (fun x : κ → ℝ ↦ empiricalBernsteinDeriv m k x t) := by
  simp_rw [empiricalBernsteinDeriv_eq_sum_fwdDiff, unitInterval.fwdDiff_iter_eq_sum_shift_real]
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  refine (((Finset.measurable_sum _ fun l _ ↦ ?_).mul measurable_const).mul
    measurable_const).mul measurable_const
  exact measurable_const.mul (measurable_empiricalCdfOfFintype_apply _)

/-- Pointwise evaluation $x \mapsto B_m(Y_n(x); t)$ is Borel measurable on $\kappa \to
\mathbb{R}$. -/
theorem measurable_empiricalBernstein_apply (m : ℕ) (t : unitInterval) :
    Measurable (fun x : κ → ℝ ↦ empiricalBernstein m x t) := by
  simpa [← empiricalBernsteinDeriv_zero] using
    measurable_empiricalBernsteinDeriv_apply (κ := κ) m 0 t

private lemma norm_continuousMap_unitInterval_eq_iSup_rat (g : C(unitInterval, ℝ)) :
    ‖g‖ = ⨆ q : {q : ℚ // (q : ℝ) ∈ unitInterval}, |g ⟨(q : ℝ), q.2⟩| := by
  let q0 : {q : ℚ // (q : ℝ) ∈ unitInterval} := ⟨0, by simp [unitInterval]⟩
  have hne : Nonempty {q : ℚ // (q : ℝ) ∈ unitInterval} := ⟨q0⟩
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ unitInterval} ↦
      |g ⟨(q : ℝ), q.2⟩|) := by
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨q, rfl⟩
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨(q : ℝ), q.2⟩
  refine le_antisymm ?_ (ciSup_le
    (f := fun q : {q : ℚ // (q : ℝ) ∈ unitInterval} ↦ |g ⟨(q : ℝ), q.2⟩|) fun q ↦ by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨(q : ℝ), q.2⟩)
  rw [ContinuousMap.norm_le _ (le_trans (abs_nonneg _) (le_ciSup hbdd q0))]
  intro t
  rw [Real.norm_eq_abs]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := t)) ε hε
  have hlo : max (0 : ℝ) ((t : ℝ) - δ / 2) < min 1 ((t : ℝ) + δ / 2) := by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
  have hq_mem : (q : ℝ) ∈ unitInterval :=
    ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
  have hdist : dist (⟨(q : ℝ), hq_mem⟩ : unitInterval) t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right (0 : ℝ) ((t : ℝ) - δ / 2)).trans_lt hq1],
      by linarith [hq2.trans_le (min_le_right 1 ((t : ℝ) + δ / 2))]⟩
  have hclose : |g ⟨(q : ℝ), hq_mem⟩ - g t| < ε := by simpa [Real.dist_eq] using hδ hdist
  have hle_sup : |g ⟨(q : ℝ), hq_mem⟩| ≤
      ⨆ r : {r : ℚ // (r : ℝ) ∈ unitInterval}, |g ⟨(r : ℝ), r.2⟩| :=
    le_ciSup hbdd ⟨q, hq_mem⟩
  have htri := abs_sub_abs_le_abs_sub (g t) (g ⟨(q : ℝ), hq_mem⟩)
  rw [abs_sub_comm] at hclose
  linarith

/-- Uniform norm deviation $x \mapsto \|B_m^{(k)}(Y_n(x)) - g\|_{C([0, 1])}$ is Borel measurable
on $\kappa \to \mathbb{R}$ for every $g \in C([0, 1], \mathbb{R})$. -/
theorem measurable_norm_empiricalBernsteinDeriv_sub (m k : ℕ) (g : C(unitInterval, ℝ)) :
    Measurable (fun x : κ → ℝ ↦ ‖empiricalBernsteinDeriv m k x - g‖) := by
  simp_rw [norm_continuousMap_unitInterval_eq_iSup_rat, ContinuousMap.sub_apply]
  refine Measurable.iSup fun q ↦ ?_
  exact continuous_abs.measurable.comp
    ((measurable_empiricalBernsteinDeriv_apply m k ⟨(q : ℝ), q.2⟩).sub measurable_const)

/-- Uniform norm deviation $x \mapsto \|B_m(Y_n(x)) - g\|_{C([0, 1])}$ is Borel measurable on
$\kappa \to \mathbb{R}$ for every $g \in C([0, 1], \mathbb{R})$. -/
theorem measurable_norm_empiricalBernstein_sub (m : ℕ) (g : C(unitInterval, ℝ)) :
    Measurable (fun x : κ → ℝ ↦ ‖empiricalBernstein m x - g‖) := by
  simpa [← empiricalBernsteinDeriv_zero] using
    measurable_norm_empiricalBernsteinDeriv_sub (κ := κ) m 0 g

end EmpiricalEstimators

/-! ### Confidence Band and Confidence Interval Constants (Sections 4–6) -/

/-- Confidence-band width constant $l_{k, \alpha}(m) = 2^k (m)_k \sqrt{2 \log(2 / \alpha)}$
(`\label{dflkam}`, equation (18)). -/
noncomputable def bandScale (k m : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (m.descFactorial k : ℝ) * Real.sqrt (2 * Real.log (2 / α))

/-- Explicit unfolding of `bandScale`. -/
lemma bandScale_def (k m : ℕ) (α : ℝ) :
    bandScale k m α =
      (2 : ℝ) ^ k * (m.descFactorial k : ℝ) * Real.sqrt (2 * Real.log (2 / α)) := by rfl

@[simp, grind =]
theorem bandScale_zero (m : ℕ) (α : ℝ) :
    bandScale 0 m α = Real.sqrt (2 * Real.log (2 / α)) := by
  simp [bandScale_def]

@[simp, grind =]
theorem bandScale_one (m : ℕ) (α : ℝ) :
    bandScale 1 m α = 2 * (m : ℝ) * Real.sqrt (2 * Real.log (2 / α)) := by
  simp [bandScale_def]

/-- Strict positivity $l_{k, \alpha}(m) > 0$ for $k \le m$ and $\alpha \in (0, 2)$. -/
theorem bandScale_pos {k m : ℕ} (hkm : k ≤ m) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < bandScale k m α := by
  rw [bandScale_def]
  have hdesc : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr hkm
  have hdiv : 1 < 2 / α := (one_lt_div hα0).mpr hα2
  have hlog : 0 < Real.log (2 / α) := Real.log_pos hdiv
  positivity

/-- Interior binomial probability sum
$q_m(x) = 1 - x^m - (1 - x)^m = \sum_{i = 1}^{m - 1} p_{m, i}(x)$ (`\label{dfqmx}`, eq. (21)). -/
def bernsteinInteriorWeight (m : ℕ) (x : ℝ) : ℝ :=
  1 - x ^ m - (1 - x) ^ m

/-- Explicit unfolding of `bernsteinInteriorWeight`. -/
lemma bernsteinInteriorWeight_def (m : ℕ) (x : ℝ) :
    bernsteinInteriorWeight m x = 1 - x ^ m - (1 - x) ^ m := by rfl

@[simp, grind =]
theorem bernsteinInteriorWeight_two (x : ℝ) :
    bernsteinInteriorWeight 2 x = 2 * x * (1 - x) := by
  rw [bernsteinInteriorWeight_def]; ring

/-- Strict bounds $0 < q_m(x) < 1$ for $m \ge 2$ and $x \in (0, 1)$. -/
theorem bernsteinInteriorWeight_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    bernsteinInteriorWeight m x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bernsteinInteriorWeight_def]
  have h1mx0 : 0 < 1 - x := sub_pos.mpr hx1
  have h1mx1 : 1 - x < 1 := by linarith
  have hxm_pos : 0 < x ^ m := pow_pos hx0 m
  have h1mxm_pos : 0 < (1 - x) ^ m := pow_pos h1mx0 m
  have hxm_lt : x ^ m < x ^ 1 := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega)
  have h1mxm_lt : (1 - x) ^ m < (1 - x) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ h1mx0 h1mx1 (by omega)
  rw [pow_one] at hxm_lt h1mxm_lt
  exact ⟨by linarith, by linarith⟩

/-- Confidence-interval quantile constant $l_\alpha = \sqrt{3 \log(2 e^{1 / 3} / \alpha)}$
(`\label{dflalph}`, equation (23)). -/
noncomputable def intervalQuantile (α : ℝ) : ℝ :=
  Real.sqrt (3 * Real.log (2 * Real.exp (1 / 3) / α))

/-- Explicit unfolding of `intervalQuantile`. -/
lemma intervalQuantile_def (α : ℝ) :
    intervalQuantile α = Real.sqrt (3 * Real.log (2 * Real.exp (1 / 3) / α)) := by rfl

/-- Lower bound $l_\alpha \ge 1$ whenever $\alpha \in (0, 2]$. -/
theorem one_le_intervalQuantile {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    1 ≤ intervalQuantile α := by
  have hge : Real.exp (1 / 3) ≤ 2 * Real.exp (1 / 3) / α := by
    rw [le_div_iff₀ hα0]
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hlog : (1 / 3 : ℝ) ≤ Real.log (2 * Real.exp (1 / 3) / α) := by
    have h := Real.log_le_log (Real.exp_pos (1 / 3 : ℝ)) hge
    rwa [Real.log_exp] at h
  rw [intervalQuantile_def, Real.le_sqrt (by norm_num) (by linarith)]
  linarith

/-- Strict positivity $l_\alpha > 0$ for $\alpha \in (0, 2 e^{1 / 3})$. -/
theorem intervalQuantile_pos {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3)) :
    0 < intervalQuantile α := by
  rw [intervalQuantile_def]
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hα0).mpr hα)))

/-- Exact calibration identity $2 e^{1 / 3} \exp(-l_\alpha^2 / 3) = \alpha$ for
$\alpha \in (0, 2 e^{1 / 3}]$. -/
theorem two_mul_exp_intervalQuantile_eq {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ 2 * Real.exp (1 / 3)) :
    2 * Real.exp (1 / 3 - intervalQuantile α ^ 2 / 3) = α := by
  have hge1 : 1 ≤ 2 * Real.exp (1 / 3) / α := (one_le_div hα0).mpr hα
  have hlog_nonneg : 0 ≤ 3 * Real.log (2 * Real.exp (1 / 3) / α) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hsq : intervalQuantile α ^ 2 / 3 = Real.log (2 * Real.exp (1 / 3) / α) := by
    rw [intervalQuantile_def, Real.sq_sqrt hlog_nonneg]
    ring
  rw [hsq, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) hα0)]
  have hexp : Real.exp (1 / 3 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp

/-- Maximum binomial coefficient $d_k = \binom{k - 1}{\lfloor k / 2 \rfloor}$ of row $k - 1$
(`\label{leprz1}`, equation (25)). -/
def centralBinomMax (k : ℕ) : ℕ :=
  (k - 1).choose (k / 2)

/-- Explicit unfolding of `centralBinomMax`. -/
lemma centralBinomMax_def (k : ℕ) :
    centralBinomMax k = (k - 1).choose (k / 2) := by rfl

@[simp, grind =]
theorem centralBinomMax_one : centralBinomMax 1 = 1 := by rfl

@[simp, grind =]
theorem centralBinomMax_two : centralBinomMax 2 = 1 := by rfl

/-- Positivity $d_k \ge 1$ for every $k \in \mathbb{N}$. -/
theorem centralBinomMax_pos (k : ℕ) : 0 < centralBinomMax k := by
  rw [centralBinomMax_def]
  exact Nat.choose_pos (by omega)

/-- Row-maximum property $\binom{k - 1}{j} \le d_k$ for every $k \ge 1$ and $j \in \mathbb{N}$. -/
theorem choose_le_centralBinomMax {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (k - 1).choose j ≤ centralBinomMax k := by
  rw [centralBinomMax_def]
  have hmid : (k - 1).choose ((k - 1) / 2) = (k - 1).choose (k / 2) := by
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      have e1 : (2 * q - 1) / 2 = q - 1 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      rw [e1, e2, ← Nat.choose_symm (by omega : q ≤ 2 * q - 1)]
      congr 1; omega
    · have e1 : (2 * q + 1 - 1) / 2 = q := by omega
      have e2 : (2 * q + 1) / 2 = q := by omega
      rw [e1, e2]
  rw [← hmid]
  exact Nat.choose_le_middle j (k - 1)

/-- Derivative concentration ratio $r_k(m) = \frac{m d_k}{(m)_k \binom{2(k - 1)}{k - 1}}$
(`\label{dfrkm}`, equation (24)). -/
noncomputable def derivRateRatio (k m : ℕ) : ℝ :=
  (m : ℝ) * (centralBinomMax k : ℝ) /
    ((m.descFactorial k : ℝ) * ((2 * (k - 1)).choose (k - 1) : ℝ))

/-- Explicit unfolding of `derivRateRatio`. -/
lemma derivRateRatio_def (k m : ℕ) :
    derivRateRatio k m =
      (m : ℝ) * (centralBinomMax k : ℝ) /
        ((m.descFactorial k : ℝ) * ((2 * (k - 1)).choose (k - 1) : ℝ)) := by rfl

@[simp, grind =]
theorem derivRateRatio_one {m : ℕ} (hm : m ≠ 0) :
    derivRateRatio 1 m = 1 := by
  rw [derivRateRatio_def, centralBinomMax_one]
  simp [hm]

/-- Strict positivity $r_k(m) > 0$ for $1 \le k \le m$ (`m > 0`). -/
theorem derivRateRatio_pos {k m : ℕ} (hm0 : 0 < m) (hkm : k ≤ m) :
    0 < derivRateRatio k m := by
  rw [derivRateRatio_def]
  have hd : 0 < centralBinomMax k := centralBinomMax_pos k
  have hdesc : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr hkm
  have hch : 0 < (2 * (k - 1)).choose (k - 1) := Nat.choose_pos (by omega)
  positivity

/-- Derivative confidence-interval scale $s_k(m) = \frac{(m)_k}{\sqrt{m}}
\sqrt{\binom{2(k - 1)}{k - 1}}$ (`\label{dfskm}`, equation (26)). -/
noncomputable def derivIntervalScale (k m : ℕ) : ℝ :=
  ((m.descFactorial k : ℝ) / Real.sqrt m) * Real.sqrt ((2 * (k - 1)).choose (k - 1) : ℝ)

/-- Explicit unfolding of `derivIntervalScale`. -/
lemma derivIntervalScale_def (k m : ℕ) :
    derivIntervalScale k m =
      ((m.descFactorial k : ℝ) / Real.sqrt m) *
        Real.sqrt ((2 * (k - 1)).choose (k - 1) : ℝ) := by rfl

@[simp, grind =]
theorem derivIntervalScale_one (m : ℕ) :
    derivIntervalScale 1 m = Real.sqrt m := by
  rw [derivIntervalScale_def]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [Nat.descFactorial_one, Nat.sub_self, mul_zero, Nat.choose_self, Nat.cast_one,
      Real.sqrt_one, mul_one]
    rw [div_eq_iff (Real.sqrt_pos.mpr hm_pos).ne', Real.mul_self_sqrt hm_pos.le]

/-- Strict positivity $s_k(m) > 0$ for $0 < m$ and $k \le m$. -/
theorem derivIntervalScale_pos {k m : ℕ} (hm0 : 0 < m) (hkm : k ≤ m) :
    0 < derivIntervalScale k m := by
  rw [derivIntervalScale_def]
  have hdesc : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr hkm
  have hch : 0 < (2 * (k - 1)).choose (k - 1) := Nat.choose_pos (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  positivity

/-! ### Squared-Binomial Measure and Operator $L_{m, k}$ -/

/-- Probability distribution on $[0, k]$ of $\widetilde{R}_{k - 1} + \widetilde{V}$, where
$\widetilde{P}(\widetilde{R}_{k - 1} = j) = \binom{k - 1}{j}^2 / \binom{2(k - 1)}{k - 1}$ for
$j = 0, \dots, k - 1$ and $\widetilde{V} \sim \mathrm{Uniform}([0, 1])$. -/
noncomputable def squaredBinomUniformMeasure (k : ℕ) : Measure ℝ :=
  (((2 * (k - 1)).choose (k - 1) : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ j ∈ Finset.range k,
      (((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) •
        (TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v)

/-- Explicit unfolding of `squaredBinomUniformMeasure`. -/
lemma squaredBinomUniformMeasure_def (k : ℕ) :
    squaredBinomUniformMeasure k =
      (((2 * (k - 1)).choose (k - 1) : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ j ∈ Finset.range k,
          (((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) •
            (TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v) := by rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma integral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) ∧ Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integral_zero_measure, integrable_zero_measure]
  | insert i s hi ih =>
    have hi_int : Integrable f (μ i) := hf i (Finset.mem_insert_self i s)
    obtain ⟨hsum_eq, hs_int⟩ :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure hi_int hs_int, hsum_eq]
    exact ⟨rfl, hi_int.add_measure hs_int⟩

/-- For $k \ge 1$, `squaredBinomUniformMeasure k` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_squaredBinomUniformMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (squaredBinomUniformMeasure k) := by
  constructor
  rw [squaredBinomUniformMeasure_def, smul_apply, measure_finset_sum_apply]
  have huniv : ∀ j ∈ Finset.range k,
      ((((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) •
        (TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v)) Set.univ =
      (((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) := by
    intro j _
    rw [smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, smul_eq_mul, mul_one]
  have hk_eq : k - 1 + 1 = k := by omega
  have hsum : ∑ j ∈ Finset.range k, (k - 1).choose j ^ 2 = (2 * (k - 1)).choose (k - 1) := by
    simpa [hk_eq] using Nat.sum_range_choose_sq (k - 1)
  rw [Finset.sum_congr rfl huniv, ← Nat.cast_sum, hsum, smul_eq_mul]
  have hpos : ((2 * (k - 1)).choose (k - 1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ 2 * (k - 1))).ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

/-- For $k \ge 1$, `squaredBinomUniformMeasure k` is supported on `[0, k]`. -/
theorem squaredBinomUniformMeasure_Icc {k : ℕ} (hk : 1 ≤ k) :
    squaredBinomUniformMeasure k (Set.Icc 0 (k : ℝ)) = 1 := by
  rw [squaredBinomUniformMeasure_def, smul_apply, measure_finset_sum_apply]
  have hterm : ∀ j ∈ Finset.range k,
      ((((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) •
        (TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v))
          (Set.Icc 0 (k : ℝ)) =
      (((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [smul_apply, Measure.map_apply (by fun_prop) measurableSet_Icc]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ (fun v : ℝ ↦ (j : ℝ) + v) ⁻¹' Set.Icc 0 (k : ℝ) := by
      intro v hv
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hj_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc (0 : ℝ) 1) = 1 := by
      have hae := TauCeti.Probability.ae_mem_Icc_irwinHallMeasure 1
      rw [TauCeti.Probability.irwinHallMeasure_one, Nat.cast_one, ae_iff] at hae
      exact (prob_compl_eq_zero_iff measurableSet_Icc).mp hae
    have hmeas_eq : TauCeti.Probability.uniformMeasure 0 1
        ((fun v : ℝ ↦ (j : ℝ) + v) ⁻¹' Set.Icc 0 (k : ℝ)) = 1 :=
      le_antisymm prob_le_one (h1 ▸ measure_mono hsub)
    rw [hmeas_eq, smul_eq_mul, mul_one]
  have hk_eq : k - 1 + 1 = k := by omega
  have hsum : ∑ j ∈ Finset.range k, (k - 1).choose j ^ 2 = (2 * (k - 1)).choose (k - 1) := by
    simpa [hk_eq] using Nat.sum_range_choose_sq (k - 1)
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, hsum, smul_eq_mul]
  have hpos : ((2 * (k - 1)).choose (k - 1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ 2 * (k - 1))).ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

/-- At $k = 1$, `squaredBinomUniformMeasure 1` coincides with `irwinHallMeasure 1`. -/
theorem squaredBinomUniformMeasure_one :
    squaredBinomUniformMeasure 1 = TauCeti.Probability.irwinHallMeasure 1 := by
  rw [squaredBinomUniformMeasure_def, TauCeti.Probability.irwinHallMeasure_one]
  simp only [Nat.sub_self, mul_zero, Nat.choose_self, Nat.cast_one, inv_one, one_smul,
    Finset.range_one, Finset.sum_singleton, one_pow, Nat.cast_zero, zero_add]
  exact Measure.map_id

/-- Expectation against `squaredBinomUniformMeasure k` for any continuous function `g : ℝ → ℝ`. -/
theorem integral_squaredBinomUniformMeasure (k : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ t, g t ∂(squaredBinomUniformMeasure k) =
      (((2 * (k - 1)).choose (k - 1) : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k,
          (((k - 1).choose j ^ 2 : ℕ) : ℝ) *
            ∫ v, g ((j : ℝ) + v) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
  rw [squaredBinomUniformMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint_all : ∀ j ∈ Finset.range k,
      Integrable g ((((k - 1).choose j ^ 2 : ℕ) : ℝ≥0∞) •
        (TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v)) := by
    intro j _
    have hint : Integrable g
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v)) := by
      have hsupp : ((TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v))
          (Set.Icc (j : ℝ) ((j : ℝ) + 1))ᶜ = 0 := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
        have hae := TauCeti.Probability.ae_mem_Icc_irwinHallMeasure 1
        rw [TauCeti.Probability.irwinHallMeasure_one, Nat.cast_one, ae_iff] at hae
        have hsub1 : (fun v : ℝ ↦ (j : ℝ) + v) ⁻¹' (Set.Icc (j : ℝ) ((j : ℝ) + 1))ᶜ ⊆
            {v : ℝ | v ∉ Set.Icc (0 : ℝ) 1} :=
          fun v hv hv_mem ↦ hv ⟨by linarith [hv_mem.1], by linarith [hv_mem.2]⟩
        exact measure_mono_null hsub1 hae
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (j : ℝ) ((j : ℝ) + 1)) hg.continuousOn
      let _ : IsProbabilityMeasure
          ((TauCeti.Probability.uniformMeasure 0 1).map (fun v : ℝ ↦ (j : ℝ) + v)) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      refine Integrable.of_bound hg.aestronglyMeasurable C ?_
      rw [ae_iff]
      have hsub2 : {t : ℝ | ¬ ‖g t‖ ≤ C} ⊆ (Set.Icc (j : ℝ) ((j : ℝ) + 1))ᶜ :=
        fun t ht ht_mem ↦ ht (hC t ht_mem)
      exact measure_mono_null hsub2 hsupp
    exact hint.smul_measure (ENNReal.natCast_ne_top _)
  rw [(integral_finset_sum_measure_aux _ _ g hint_all).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- The specialized shifted-binomial positive linear operator $L_{m, k} : C([0, 1], \mathbb{R})
\to_{\mathrm{p}} C([0, 1], \mathbb{R})$ of Section 6 (`\label{dfkan2}`, equation (25)), built as a
particular instance of `unitInterval.shiftedBinomialMap`. -/
noncomputable def derivVarianceOperator (m k : ℕ) (hk : 1 ≤ k) (hm : k < m) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  unitInterval.shiftedBinomialMap m k hm (squaredBinomUniformMeasure k)
    (squaredBinomUniformMeasure_Icc hk)

/-- Explicit unfolding of `derivVarianceOperator`. -/
lemma derivVarianceOperator_def (m k : ℕ) (hk : 1 ≤ k) (hm : k < m) :
    derivVarianceOperator m k hk hm =
      unitInterval.shiftedBinomialMap m k hm (squaredBinomUniformMeasure k)
        (squaredBinomUniformMeasure_Icc hk) := by rfl

@[simp, grind =]
theorem derivVarianceOperator_apply (m k : ℕ) (hk : 1 ≤ k) (hm : k < m)
    (ρ : C(unitInterval, ℝ)) (x : unitInterval) :
    derivVarianceOperator m k hk hm ρ x =
      ∑ j : Fin (m - k + 1), bernstein (m - k) j x *
        ∫ t, ρ (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))
          ∂(squaredBinomUniformMeasure k) := by
  let _ : IsProbabilityMeasure (squaredBinomUniformMeasure k) :=
    isProbabilityMeasure_squaredBinomUniformMeasure hk
  rw [derivVarianceOperator_def, unitInterval.shiftedBinomialMap_apply]

/-- At order $k = 1$, $L_{m, 1}$ coincides identically with the first-order Bernstein–Kantorovich
operator $B_{m, 1}$ (Section 6, paragraph preceding Corollary 6.3). -/
@[simp, grind =]
theorem derivVarianceOperator_one (m : ℕ) (hm : 1 < m) :
    derivVarianceOperator m 1 le_rfl hm = unitInterval.bernsteinKantorovichMap m 1 hm := by
  ext ρ x
  rw [derivVarianceOperator_apply, unitInterval.bernsteinKantorovichMap_apply,
    squaredBinomUniformMeasure_one]

end Papers.arxiv_2508_13931
