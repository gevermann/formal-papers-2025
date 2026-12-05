module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Cdf

/-!
# Foundational Tail Classes, Order-Statistic Estimators, and Population Tail Moments

Foundational definitions, distribution-class hierarchy, finite-sample order-statistic and
empirical-quantile tail estimators, and population tail moment parameters for Hamidreza Maleki
Almani, *Insights into Tail-Based and Order Statistics* (`arXiv:2511.04784`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2511.04784».IsHeavyTailedCdf`, `Papers.«arxiv-2511.04784».IsHeavyTailedMeasure`,
  `Papers.«arxiv-2511.04784».IsFatTailedCdf`, `Papers.«arxiv-2511.04784».IsFatTailedMeasure`,
  `Papers.«arxiv-2511.04784».IsLongTailed.isHeavyTailedCdf`,
  `Papers.«arxiv-2511.04784».IsFatTailedCdf.isLongTailed`,
  `Papers.«arxiv-2511.04784».IsFatTailedCdf.isHeavyTailedCdf`,
  `Papers.«arxiv-2511.04784».IsSubexponentialMeasure.isHeavyTailedMeasure`,
  `Papers.«arxiv-2511.04784».tendsto_prob_sum_gt_div_max_gt_of_isSubexponentialMeasure`,
  `Papers.«arxiv-2511.04784».isHeavyTailedMeasure_paretoMeasure`.
* `Papers.«arxiv-2511.04784».sampleQuantile`, `Papers.«arxiv-2511.04784».one_le_ceil_mul`,
  `Papers.«arxiv-2511.04784».ceil_mul_sub_one_lt`, `Papers.«arxiv-2511.04784».orderStatTailSum`,
  `Papers.«arxiv-2511.04784».sum_orderStatistic`, `Papers.«arxiv-2511.04784».orderStatTailMean`,
  `Papers.«arxiv-2511.04784».empiricalTailMean`, `Papers.«arxiv-2511.04784».populationTailMean`,
  `Papers.«arxiv-2511.04784».quantileContribution`,
  `Papers.«arxiv-2511.04784».sampleQuantile_eq_orderStatistic`,
  `Papers.«arxiv-2511.04784».orderStatTailSum_eq_sum_indicator_of_injective`,
  `Papers.«arxiv-2511.04784».ae_injective_of_iid_noAtoms`,
  `Papers.«arxiv-2511.04784».orderStatTailMean_ae_eq_empiricalTailMean`,
  `Papers.«arxiv-2511.04784».quantileContribution_ae_eq_empiricalTailMean_div_sampleMean`,
  `Papers.«arxiv-2511.04784».quantileContribution_mem_Icc_of_nonneg`,
  `Papers.«arxiv-2511.04784».exists_abs_quantileContribution_gt_one`.
* `Papers.«arxiv-2511.04784».tailMoment`, `Papers.«arxiv-2511.04784».lowerTailMoment`,
  `Papers.«arxiv-2511.04784».tailSecondMoment`, `Papers.«arxiv-2511.04784».tailPosMean`,
  `Papers.«arxiv-2511.04784».tailNegMean`, `Papers.«arxiv-2511.04784».tailPosStd`,
  `Papers.«arxiv-2511.04784».tailNegStd`, `Papers.«arxiv-2511.04784».tailVariance`,
  `Papers.«arxiv-2511.04784».centeredTailVariance`, `Papers.«arxiv-2511.04784».centeredTailCov`.

## Source correspondence

From `Ptail.tex`: Section 1 (lines 166–198), Section 2 `(2.1)`
`\eqref{eq:LOS}` (lines 201–208), Section 4 `(4.6)` `\eqref{eq: LQn}` (lines 577–592, 665–685), and
Sections 5–6 (lines 718–726, 850–860).

-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 1. Heavy-Tailed Distribution Classes and Hierarchy -/

/-- A cumulative distribution function $F : \mathbb{R} \to \mathbb{R}$ is *heavy-tailed* if
$e^{sx} (1 - F(x)) \to +\infty$ as $x \to +\infty$ for every $s > 0$. -/
def IsHeavyTailedCdf (F : ℝ → ℝ) : Prop :=
  ProbabilityTheory.IsCdf F ∧ ∀ s : ℝ, 0 < s →
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (s * x) * (1 - F x)) Filter.atTop Filter.atTop
/-- Unfolding identity for `IsHeavyTailedCdf`. -/
theorem isHeavyTailedCdf_def (F : ℝ → ℝ) :
    IsHeavyTailedCdf F = (ProbabilityTheory.IsCdf F ∧ ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun x : ℝ ↦ Real.exp (s * x) * (1 - F x)) Filter.atTop Filter.atTop) := (rfl)
/-- Characterization of `IsHeavyTailedCdf` via `IsCdf` and exponential right-tail divergence. -/
@[simp, grind =] theorem isHeavyTailedCdf_iff {F : ℝ → ℝ} :
    IsHeavyTailedCdf F ↔ ProbabilityTheory.IsCdf F ∧ ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun x : ℝ ↦ Real.exp (s * x) * (1 - F x)) Filter.atTop Filter.atTop := by rfl

/-- A Borel probability measure $\mu$ on $\mathbb{R}$ is *heavy-tailed* if `cdf μ` is heavy-tailed.
-/
def IsHeavyTailedMeasure (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsHeavyTailedCdf (ProbabilityTheory.cdf μ)
/-- Unfolding identity for `IsHeavyTailedMeasure`. -/
theorem isHeavyTailedMeasure_def (μ : Measure ℝ) : IsHeavyTailedMeasure μ =
    (IsProbabilityMeasure μ ∧ IsHeavyTailedCdf (ProbabilityTheory.cdf μ)) := (rfl)
/-- Characterization of `IsHeavyTailedMeasure`. -/
@[simp, grind =] theorem isHeavyTailedMeasure_iff {μ : Measure ℝ} : IsHeavyTailedMeasure μ ↔
    IsProbabilityMeasure μ ∧ IsHeavyTailedCdf (ProbabilityTheory.cdf μ) := by rfl

/-- A CDF $F$ is *fat-tailed* with index $\alpha \in (0, 2)$ if $(1 - F(x)) / x^{-\alpha} \to 1$. -/
def IsFatTailedCdf (α : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < α ∧ α < 2 ∧ ProbabilityTheory.IsCdf F ∧
    Filter.Tendsto (fun x : ℝ ↦ (1 - F x) / x ^ (-α)) Filter.atTop (nhds 1)
/-- Unfolding identity for `IsFatTailedCdf`. -/
theorem isFatTailedCdf_def (α : ℝ) (F : ℝ → ℝ) :
    IsFatTailedCdf α F = (0 < α ∧ α < 2 ∧ ProbabilityTheory.IsCdf F ∧
      Filter.Tendsto (fun x : ℝ ↦ (1 - F x) / x ^ (-α)) Filter.atTop (nhds 1)) := (rfl)
/-- Characterization of `IsFatTailedCdf`. -/
@[simp, grind =] theorem isFatTailedCdf_iff {α : ℝ} {F : ℝ → ℝ} :
    IsFatTailedCdf α F ↔ 0 < α ∧ α < 2 ∧ ProbabilityTheory.IsCdf F ∧
      Filter.Tendsto (fun x : ℝ ↦ (1 - F x) / x ^ (-α)) Filter.atTop (nhds 1) := by rfl

/-- A Borel probability measure $\mu$ on $\mathbb{R}$ is *fat-tailed* with index $\alpha$ if
`cdf μ` satisfies `IsFatTailedCdf α`. -/
def IsFatTailedMeasure (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsFatTailedCdf α (ProbabilityTheory.cdf μ)
/-- Unfolding identity for `IsFatTailedMeasure`. -/
theorem isFatTailedMeasure_def (α : ℝ) (μ : Measure ℝ) : IsFatTailedMeasure α μ =
    (IsProbabilityMeasure μ ∧ IsFatTailedCdf α (ProbabilityTheory.cdf μ)) := (rfl)
/-- Characterization of `IsFatTailedMeasure`. -/
@[simp, grind =] theorem isFatTailedMeasure_iff {α : ℝ} {μ : Measure ℝ} : IsFatTailedMeasure α μ ↔
    IsProbabilityMeasure μ ∧ IsFatTailedCdf α (ProbabilityTheory.cdf μ) := by rfl

/-- Every long-tailed cumulative distribution function is heavy-tailed. -/
theorem IsLongTailed.isHeavyTailedCdf {F : ℝ → ℝ} (hF : ProbabilityTheory.IsLongTailed F) :
    IsHeavyTailedCdf F := by
  obtain ⟨hCdf, hInf, hAdd⟩ := ProbabilityTheory.isLongTailed_iff_pos_add.mp hF
  refine ⟨hCdf, fun s hs ↦ ?_⟩
  have hlt1 : Real.exp (-(s / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp ((hAdd 1 zero_lt_one).eventually (Ioi_mem_nhds hlt1))
  have hstep : ∀ z ≥ x₀, Real.exp (-(s / 2)) * (1 - F z) ≤ 1 - F (z + 1) := fun z hz ↦
    ((lt_div_iff₀ (hInf.one_sub_pos z)).mp (hx₀ z hz)).le
  have hind : ∀ k : ℕ, (Real.exp (-(s / 2))) ^ k * (1 - F x₀) ≤ 1 - F (x₀ + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (Real.exp (-(s / 2))) ^ (k + 1) * (1 - F x₀)
          = Real.exp (-(s / 2)) * ((Real.exp (-(s / 2))) ^ k * (1 - F x₀)) := by
              rw [pow_succ']; ring
        _ ≤ Real.exp (-(s / 2)) * (1 - F (x₀ + k)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ ≤ 1 - F (x₀ + k + 1) := hstep (x₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))
        _ = 1 - F (x₀ + ↑(k + 1)) := by push_cast; ring_nf
  let c : ℝ := Real.exp ((s / 2) * (x₀ - 1)) * (1 - F x₀)
  have hc_pos : 0 < c := mul_pos (Real.exp_pos _) (hInf.one_sub_pos x₀)
  refine tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hs))).const_mul_atTop
      hc_pos)
  filter_upwards [eventually_ge_atTop x₀] with y hy
  let m : ℕ := ⌊y - x₀⌋₊ + 1
  have hy_le : y ≤ x₀ + (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (y - x₀); dsimp [m]; push_cast; linarith
  have hm_le : (m : ℝ) ≤ y - x₀ + 1 := by
    have hfl := Nat.floor_le (sub_nonneg.mpr hy); dsimp [m]; push_cast; linarith
  have hFy : (Real.exp (-(s / 2))) ^ m * (1 - F x₀) ≤ 1 - F y :=
    (hind m).trans (by linarith [hCdf.monotone hy_le])
  have hexp_pow : (Real.exp (-(s / 2))) ^ m = Real.exp (-(s / 2) * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_mono : Real.exp (-(s / 2) * (y - x₀ + 1)) ≤ Real.exp (-(s / 2) * (m : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc c * Real.exp ((s / 2) * y)
      = Real.exp (s * y) * (Real.exp (-(s / 2) * (y - x₀ + 1)) * (1 - F x₀)) := by
          dsimp [c]; rw [mul_comm (Real.exp _ * _) _, ← mul_assoc, ← Real.exp_add,
            ← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (s * y) * ((Real.exp (-(s / 2))) ^ m * (1 - F x₀)) := by
          rw [hexp_pow]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_mono (hInf.one_sub_pos x₀).le) (Real.exp_pos _).le
    _ ≤ Real.exp (s * y) * (1 - F y) := mul_le_mul_of_nonneg_left hFy (Real.exp_pos _).le

/-- Every fat-tailed cumulative distribution function is long-tailed. -/
theorem IsFatTailedCdf.isLongTailed {α : ℝ} {F : ℝ → ℝ} (hF : IsFatTailedCdf α F) :
    ProbabilityTheory.IsLongTailed F := by
  rcases hF with ⟨_, _, hCdf, hlim⟩
  have hinf : ProbabilityTheory.HasInfiniteRightEndpoint F :=
    ProbabilityTheory.hasInfiniteRightEndpoint_iff.mpr fun x ↦ by
      obtain ⟨u, hu1, hu2⟩ := ((eventually_gt_atTop (max x 1)).and
        (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_right x 1).trans hu1.le)
      have hrpos : 0 < u ^ (-α) := Real.rpow_pos_of_pos hu_pos (-α)
      have hFu : F u < 1 := by linarith [(lt_div_iff₀ hrpos).mp hu2]
      exact (hCdf.monotone ((le_max_left x 1).trans hu1.le)).trans_lt hFu
  refine ProbabilityTheory.isLongTailed_iff_pos_add.mpr ⟨hCdf, hinf, fun y hy ↦ ?_⟩
  have hshift : Tendsto (fun x : ℝ ↦ (1 - F (x + y)) / (x + y) ^ (-α)) atTop (nhds 1) :=
    hlim.comp (tendsto_atTop_add_const_right _ y tendsto_id)
  have hbase : Tendsto (fun x : ℝ ↦ 1 + y / x) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hbase
  have hpow : Tendsto (fun x : ℝ ↦ (1 + y / x) ^ (-α)) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hbase
  have hprod := (hshift.mul hpow).mul (hlim.inv₀ one_ne_zero)
  simp only [mul_one, inv_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxy : 0 < x + y := add_pos hx hy
  rw [show 1 + y / x = (x + y) / x by field_simp [hx.ne'], Real.div_rpow hxy.le hx.le]
  field_simp [(Real.rpow_pos_of_pos hx (-α)).ne', (Real.rpow_pos_of_pos hxy (-α)).ne',
    (hinf.one_sub_pos x).ne']

/-- Every fat-tailed cumulative distribution function is heavy-tailed. -/
theorem IsFatTailedCdf.isHeavyTailedCdf {α : ℝ} {F : ℝ → ℝ} (hF : IsFatTailedCdf α F) :
    IsHeavyTailedCdf F := IsLongTailed.isHeavyTailedCdf hF.isLongTailed

/-- Every subexponential Borel probability measure on $\mathbb{R}$ is heavy-tailed. -/
theorem IsSubexponentialMeasure.isHeavyTailedMeasure {μ : Measure ℝ}
    (hμ : ProbabilityTheory.IsSubexponentialMeasure μ) : IsHeavyTailedMeasure μ :=
  ⟨(ProbabilityTheory.isSubexponentialMeasure_iff.mp hμ).1,
    IsLongTailed.isHeavyTailedCdf hμ.isLongTailed⟩

private lemma hasLaw_finsetSum_convolutionPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (s : Finset (Fin n)) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (μ.convolutionPower s.card) P := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty, Finset.card_empty, Measure.convolutionPower_zero] using
      ProbabilityTheory.hasLaw_dirac_of_ae_eq (P := P) (EventuallyEq.refl _ _)
  | insert a s ha ih =>
    have hind : ProbabilityTheory.IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (X a) P := by
      convert hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable) ha using 1
      ext ω; simp
    have hadd := hind.hasLaw_fun_add ih (hlaw a)
    rw [← Measure.convolutionPower_succ, ← Finset.card_insert_of_notMem ha] at hadd
    exact hadd.congr (Eventually.of_forall fun ω ↦ by
      change ∑ i ∈ insert a s, X i ω = (∑ i ∈ s, X i ω) + X a ω
      rw [Finset.sum_insert ha, add_comm])

private lemma probReal_sum_gt_eq_one_sub_cdf_convolutionPower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | x < ∑ i, X i ω} = 1 - ProbabilityTheory.cdf (μ.convolutionPower n) x := by
  have hsum := hasLaw_finsetSum_convolutionPower hindep hlaw Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  rw [hsum.measureReal_eq (p := fun z ↦ x < z) measurableSet_Ioi,
    show {z : ℝ | x < z} = Ioi x from rfl, Measure.measureReal_Ioi_eq_one_sub_cdf]

private lemma probReal_exists_gt_eq_one_sub_cdf_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | ∃ i, x < X i ω} = 1 - ProbabilityTheory.cdf μ x ^ n := by
  have hpi : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
    hindep.hasLaw_pi hlaw
  have hcompl : {y : Fin n → ℝ | ∃ i, x < y i} = (univ.pi fun _ : Fin n ↦ Iic x)ᶜ := by
    ext y; simp only [mem_ofPred_eq, mem_compl_iff, mem_univ_pi, mem_Iic, not_forall, not_le]
  have hset_meas : MeasurableSet ({y : Fin n → ℝ | ∃ i, x < y i}) :=
    hcompl ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).compl
  rw [hpi.measureReal_eq (p := fun y : Fin n → ℝ ↦ ∃ i, x < y i) hset_meas, hcompl,
    probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic),
    Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  simp [ProbabilityTheory.cdf_eq_real, Measure.real]

/-- For $n \ge 1$ independent identically distributed random variables with a subexponential
common law $\mu$, the upper-tail probability of their sum is asymptotically equivalent to the
upper-tail probability of their maximum as $x \to +\infty$. -/
theorem tendsto_prob_sum_gt_div_max_gt_of_isSubexponentialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    (hμ : ProbabilityTheory.IsSubexponentialMeasure μ) {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun x : ℝ ↦ P.real {ω | x < ∑ i, X i ω} / P.real {ω | ∃ i, x < X i ω})
      Filter.atTop (nhds 1) := by
  obtain ⟨_, _, hInf, _⟩ := ProbabilityTheory.isSubexponentialMeasure_iff.mp hμ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgeom : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.range n, ProbabilityTheory.cdf μ x ^ j)
      atTop (nhds (n : ℝ)) := by
    have hind : ∀ k : ℕ,
        Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.range k, ProbabilityTheory.cdf μ x ^ j)
          atTop (nhds (k : ℝ)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        simpa [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] using
          ih.add ((ProbabilityTheory.tendsto_cdf_atTop μ).pow k)
    exact hind n
  have hquot : Tendsto (fun x : ℝ ↦
      ((1 - ProbabilityTheory.cdf (μ.convolutionPower n) x) / (1 - ProbabilityTheory.cdf μ x)) /
        ∑ j ∈ Finset.range n, ProbabilityTheory.cdf μ x ^ j) atTop (nhds 1) := by
    simpa only [Pi.div_def, div_self hn_ne] using
      (hμ.tendsto_convolutionPower_div hn).div hgeom hn_ne
  refine hquot.congr fun x ↦ ?_
  rw [probReal_sum_gt_eq_one_sub_cdf_convolutionPower hindep hlaw x,
    probReal_exists_gt_eq_one_sub_cdf_pow hindep hlaw x]
  have h1x : 1 - ProbabilityTheory.cdf μ x ≠ 0 := (hInf.one_sub_pos x).ne'
  have hpow_sub : 1 - ProbabilityTheory.cdf μ x ^ n =
      (1 - ProbabilityTheory.cdf μ x) * ∑ j ∈ Finset.range n, ProbabilityTheory.cdf μ x ^ j := by
    linarith [geom_sum_mul (ProbabilityTheory.cdf μ x) n]
  have hsum_pos : 0 < ∑ j ∈ Finset.range n, ProbabilityTheory.cdf μ x ^ j :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < ProbabilityTheory.cdf μ x ^ 0)
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg (ProbabilityTheory.cdf_nonneg μ x) j)
        (Finset.mem_range.mpr (by omega)))
  rw [hpow_sub]; field_simp [h1x, hsum_pos.ne']

/-- Every Pareto probability measure with positive threshold $t > 0$ and positive shape $r > 0$
(including square-integrable regimes $r > 2$) is heavy-tailed. -/
theorem isHeavyTailedMeasure_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsHeavyTailedMeasure (ProbabilityTheory.paretoMeasure t r) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure t r) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure ht hr
  refine ⟨inferInstance, ProbabilityTheory.isCdf_cdf _, fun s hs ↦ ?_⟩
  have hexp : Tendsto (fun x : ℝ ↦ (t ^ r * s ^ r) * (Real.exp (s * x) / (s * x) ^ r))
      atTop atTop :=
    ((tendsto_exp_div_rpow_atTop r).comp (tendsto_id.const_mul_atTop hs)).const_mul_atTop
      (mul_pos (Real.rpow_pos_of_pos ht r) (Real.rpow_pos_of_pos hs r))
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop t] with x hxt
  have hx0 : 0 < x := ht.trans_le hxt
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr x, ite_eq_right (not_lt.mpr hxt),
    sub_sub_cancel, Real.div_rpow ht.le hx0.le, Real.mul_rpow hs.le hx0.le]
  field_simp [(Real.rpow_pos_of_pos hs r).ne', (Real.rpow_pos_of_pos hx0 r).ne']

/-! ### 2. Empirical Quantiles, Order-Statistic Numerators, and Quantile Contribution -/

/-- Empirical $p$-quantile of $x : \mathrm{Fin}\, n \to \mathbb{R}$ via `empiricalMeasureOfFintype`,
totalized to $0$ when $n = 0$. -/
def sampleQuantile {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  @dite ℝ (NeZero n) (Classical.propDecidable _)
    (fun _ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile p) (fun _ ↦ 0)
/-- Unfolding identity for `sampleQuantile`. -/
theorem sampleQuantile_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : sampleQuantile p x =
    @dite ℝ (NeZero n) (Classical.propDecidable _)
      (fun _ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile p)
      (fun _ ↦ 0) := (rfl)
/-- For `[NeZero n]`, `sampleQuantile p x` equals the empirical measure quantile at level $p$. -/
@[simp, grind =] theorem sampleQuantile_eq_quantile {n : ℕ} [NeZero n] (p : ℝ) (x : Fin n → ℝ) :
    sampleQuantile p x =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile p := by
  rw [sampleQuantile_def]; exact dite_eq_left_of_eq_true (eq_true ‹NeZero n›)
/-- On the empty sample (`n = 0`), `sampleQuantile` evaluates to $0$. -/
@[simp] theorem sampleQuantile_zero (p : ℝ) (x : Fin 0 → ℝ) : sampleQuantile p x = 0 := by
  rw [sampleQuantile_def]; exact dite_eq_right_of_eq_false (eq_false (not_neZero.mpr rfl))

/-- For $n \ne 0$ and $p > 0$, $\lceil n p \rceil \ge 1$. -/
theorem one_le_ceil_mul {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p) : 1 ≤ ⌈(n : ℝ) * p⌉₊ :=
  Nat.one_le_iff_ne_zero.mpr <| (Nat.ceil_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hp0)).ne'

/-- For $n \ne 0$ and $p \in (0, 1]$, $\lceil n p \rceil - 1 < n$. -/
theorem ceil_mul_sub_one_lt {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ⌈(n : ℝ) * p⌉₊ - 1 < n := by
  have h1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp0
  have hle : ⌈(n : ℝ) * p⌉₊ ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp1)
  omega

/-- For `[NeZero n]` and $p \in (0, 1]$, `sampleQuantile p x` equals the
$(\lceil n p \rceil - 1)$-th ascending order statistic of $x$. -/
theorem sampleQuantile_eq_orderStatistic {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) : sampleQuantile p x =
      TauCeti.orderStatistic ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp0 hp1⟩ x := by
  let k : Fin n := ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp0 hp1⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk1 : (k : ℕ) + 1 = ⌈(n : ℝ) * p⌉₊ := Nat.sub_add_cancel (one_le_ceil_mul hp0)
  rw [sampleQuantile_eq_quantile, Measure.quantile_def]
  have hset : {t : ℝ |
      p ≤ ProbabilityTheory.cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t} =
      Ici (TauCeti.orderStatistic k x) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, ← ProbabilityTheory.empiricalCdfOfFintype_def,
      ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hsum : (∑ i : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (x i)) =
        ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : x i ≤ t <;> simp [hi]
    rw [hsum, inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm p (n : ℝ), ← Nat.ceil_le, ← hk1,
      ← Nat.lt_iff_add_one_le, ← TauCeti.orderStatistic_le_iff]
  rw [hset, csInf_Ici]

/-- Borel measurability of `sampleQuantile p` on $\mathbb{R}^n$. -/
theorem measurable_sampleQuantile {n : ℕ} (p : ℝ) : Measurable (sampleQuantile (n := n) p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show sampleQuantile (n := 0) p = fun _ ↦ 0 from funext (sampleQuantile_zero p)]
    exact measurable_const
  · let _ : NeZero n := ⟨hn⟩
    rcases le_or_gt p 0 with hp0 | hp0
    · rw [show sampleQuantile (n := n) p = fun _ ↦ 0 from funext fun x ↦ by
        rw [sampleQuantile_eq_quantile, Measure.quantile_of_nonpos _ hp0]]; exact measurable_const
    · rcases le_or_gt p 1 with hp1 | hp1
      · rw [show sampleQuantile (n := n) p =
            TauCeti.orderStatistic ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp0 hp1⟩ from
            funext (sampleQuantile_eq_orderStatistic hp0 hp1)]
        exact TauCeti.measurable_orderStatistic _
      · rw [show sampleQuantile (n := n) p = fun _ ↦ 0 from funext fun x ↦ by
          rw [sampleQuantile_eq_quantile, Measure.quantile_of_one_lt _ hp1]]; exact measurable_const

/-- Upper order-statistic sum $\sum_{k : \lceil n p \rceil \le k + 1} X_{(k+1)}^n$. -/
def orderStatTailSum {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
    TauCeti.orderStatistic k x
/-- Unfolding identity for `orderStatTailSum`. -/
theorem orderStatTailSum_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : orderStatTailSum p x =
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
      TauCeti.orderStatistic k x := (rfl)
/-- Pointwise evaluation of `orderStatTailSum`. -/
@[simp, grind =] theorem orderStatTailSum_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    orderStatTailSum p x = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
      TauCeti.orderStatistic k x := (rfl)
/-- Borel measurability of `orderStatTailSum p` on $\mathbb{R}^n$. -/
theorem measurable_orderStatTailSum {n : ℕ} (p : ℝ) : Measurable (orderStatTailSum (n := n) p) :=
  Finset.measurable_sum _ fun k _ ↦ TauCeti.measurable_orderStatistic k

/-- Summing all ascending order statistics recovers $\sum_{i=1}^n x_i$. -/
theorem sum_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    (∑ k : Fin n, TauCeti.orderStatistic k x) = ∑ i : Fin n, x i := by
  simp_rw [TauCeti.orderStatistic_def]; exact Equiv.sum_comp (Tuple.sort x) x

/-- Normalized upper order-statistic tail mean $n^{-1} \sum_{i=\lceil n p \rceil}^n X_{(i)}^n$. -/
def orderStatTailMean {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ := orderStatTailSum p x / (n : ℝ)
/-- Unfolding identity for `orderStatTailMean`. -/
theorem orderStatTailMean_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    orderStatTailMean p x = orderStatTailSum p x / (n : ℝ) := (rfl)
/-- Pointwise evaluation of `orderStatTailMean`. -/
@[simp, grind =] theorem orderStatTailMean_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    orderStatTailMean p x = orderStatTailSum p x / (n : ℝ) := (rfl)
/-- Borel measurability of `orderStatTailMean p` on $\mathbb{R}^n$. -/
theorem measurable_orderStatTailMean {n : ℕ} (p : ℝ) : Measurable (orderStatTailMean (n := n) p) :=
  (measurable_orderStatTailSum p).div_const (n : ℝ)

/-- Empirical indicator tail mean $n^{-1} \sum_{i=1}^n x_i \mathbf{1}_{\{x_i \ge Q_n(p)\}}$. -/
def empiricalTailMean {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (Set.Ici (sampleQuantile p x)).indicator id (x i)) / (n : ℝ)
/-- Unfolding identity for `empiricalTailMean`. -/
theorem empiricalTailMean_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : empiricalTailMean p x =
    (∑ i : Fin n, (Set.Ici (sampleQuantile p x)).indicator id (x i)) / (n : ℝ) := (rfl)
/-- Pointwise evaluation of `empiricalTailMean`. -/
@[simp, grind =] theorem empiricalTailMean_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    empiricalTailMean p x =
      (∑ i : Fin n, (Set.Ici (sampleQuantile p x)).indicator id (x i)) / (n : ℝ) := (rfl)
/-- Borel measurability of `empiricalTailMean p` on $\mathbb{R}^n$. -/
theorem measurable_empiricalTailMean {n : ℕ} (p : ℝ) :
    Measurable (empiricalTailMean (n := n) p) := by
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const (n : ℝ)
  have hset : MeasurableSet {x : Fin n → ℝ | sampleQuantile p x ≤ x i} :=
    measurableSet_le (measurable_sampleQuantile p) (measurable_pi_apply i)
  have heq : (fun x : Fin n → ℝ ↦ (Set.Ici (sampleQuantile p x)).indicator id (x i)) =
      {x : Fin n → ℝ | sampleQuantile p x ≤ x i}.indicator (fun x ↦ x i) := by
    ext x; by_cases hx : sampleQuantile p x ≤ x i <;> simp [hx]
  rw [heq]; exact (measurable_pi_apply i).indicator hset

/-- Sample tail mean $n^{-1} \sum_{i=1}^n x_i \mathbf{1}_{\{x_i \ge q\}}$ above $q \in \mathbb{R}$.
-/
def populationTailMean {n : ℕ} (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (Set.Ici q).indicator id (x i)) / (n : ℝ)
/-- Unfolding identity for `populationTailMean`. -/
theorem populationTailMean_def {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    populationTailMean q x = (∑ i : Fin n, (Set.Ici q).indicator id (x i)) / (n : ℝ) := (rfl)
/-- Pointwise evaluation of `populationTailMean`. -/
@[simp, grind =] theorem populationTailMean_apply {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    populationTailMean q x = (∑ i : Fin n, (Set.Ici q).indicator id (x i)) / (n : ℝ) := (rfl)
/-- Borel measurability of `populationTailMean q` on $\mathbb{R}^n$. -/
theorem measurable_populationTailMean {n : ℕ} (q : ℝ) :
    Measurable (populationTailMean (n := n) q) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_id.indicator measurableSet_Ici).comp (measurable_pi_apply i)).div_const (n : ℝ)

/-- Sample quantile contribution $\Lambda_n(p) = (\sum_{i=\lceil n p \rceil}^n X_{(i)}^n) /
\sum_{i=1}^n X_i$. -/
def quantileContribution {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  orderStatTailSum p x / ∑ i : Fin n, x i
/-- Unfolding identity for `quantileContribution`. -/
theorem quantileContribution_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    quantileContribution p x = orderStatTailSum p x / ∑ i : Fin n, x i := (rfl)
/-- Pointwise evaluation of `quantileContribution`. -/
@[simp, grind =] theorem quantileContribution_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    quantileContribution p x = orderStatTailSum p x / ∑ i : Fin n, x i := (rfl)
/-- Borel measurability of `quantileContribution p` on $\mathbb{R}^n$. -/
theorem measurable_quantileContribution {n : ℕ} (p : ℝ) :
    Measurable (quantileContribution (n := n) p) :=
  (measurable_orderStatTailSum p).div (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_pi_apply i)

/-- Pure order-statistic ratio form of `quantileContribution`. -/
theorem quantileContribution_eq_sum_orderStatistic {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    quantileContribution p x = orderStatTailSum p x / ∑ k : Fin n, TauCeti.orderStatistic k x := by
  rw [quantileContribution_apply, sum_orderStatistic]

/-- Ratio-of-means form of `quantileContribution` for $n \ne 0$. -/
theorem quantileContribution_eq_orderStatTailMean_div_sampleMean {n : ℕ} [NeZero n] (p : ℝ)
    (x : Fin n → ℝ) :
    quantileContribution p x = orderStatTailMean p x / ProbabilityTheory.sampleMean x := by
  rw [quantileContribution_apply, orderStatTailMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- When $x$ has no ties (`Injective x`) and $p \in (0, 1]$, `orderStatTailSum p x` equals the sum
of observations at or above `sampleQuantile p x`. -/
theorem orderStatTailSum_eq_sum_indicator_of_injective {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {x : Fin n → ℝ} (hinj : Function.Injective x) :
    orderStatTailSum p x = ∑ i : Fin n, (Set.Ici (sampleQuantile p x)).indicator id (x i) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)
  let k₀ : Fin n := ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp0 hp1⟩
  have h1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp0
  rw [sampleQuantile_eq_orderStatistic hp0 hp1 x,
    ← Equiv.sum_comp σ (fun z ↦ (Ici (TauCeti.orderStatistic k₀ x)).indicator id (x z)),
    orderStatTailSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1 ↔ TauCeti.orderStatistic k₀ x ≤ x (σ k) := by
    rw [TauCeti.orderStatistic_def]
    change ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1 ↔ (x ∘ σ) k₀ ≤ (x ∘ σ) k
    rw [hstrict.le_iff_le, Fin.le_iff_val_le_val]
    change ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1 ↔ ⌈(n : ℝ) * p⌉₊ - 1 ≤ (k : ℕ); omega
  by_cases hk : ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1
  · rw [ite_eq_left hk, indicator_of_mem (mem_Ici.mpr (hiff.mp hk)),
      TauCeti.orderStatistic_def, id_eq]
  · rw [ite_eq_right hk, indicator_of_notMem (by rw [mem_Ici]; exact fun h ↦ hk (hiff.mpr h))]

/-- For tie-free samples and $p \in (0, 1]$, `orderStatTailMean p x = empiricalTailMean p x`. -/
theorem orderStatTailMean_eq_empiricalTailMean_of_injective {n : ℕ} [NeZero n] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {x : Fin n → ℝ} (hinj : Function.Injective x) :
    orderStatTailMean p x = empiricalTailMean p x := by
  rw [orderStatTailMean_apply, empiricalTailMean_apply,
    orderStatTailSum_eq_sum_indicator_of_injective hp0 hp1 hinj]

/-- For tie-free samples and $p \in (0, 1]$, `quantileContribution` equals `empiricalTailMean` over
`sampleMean`. -/
theorem quantileContribution_eq_empiricalTailMean_div_sampleMean_of_injective {n : ℕ} [NeZero n]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {x : Fin n → ℝ} (hinj : Function.Injective x) :
    quantileContribution p x = empiricalTailMean p x / ProbabilityTheory.sampleMean x := by
  rw [quantileContribution_eq_orderStatTailMean_div_sampleMean,
    orderStatTailMean_eq_empiricalTailMean_of_injective hp0 hp1 hinj]

/-- Independent identically distributed real random variables with an atomless law are almost surely
injective. -/
theorem ae_injective_of_iid_noAtoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  let _ := hindep.isProbabilityMeasure
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ ω ∂P, X i ω ≠ X j ω := fun i j hij ↦ by
    have hprod := (hindep.indepFun hij).hasLaw_prod (hlaw i) (hlaw j)
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 ≠ p.2) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [hprod.ae_iff hmeas, ae_iff]
    have hdiag : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
    rw [hdiag, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [show ∀ a : ℝ, {b : ℝ | a = b} = {a} by intro a; ext b; simp [eq_comm]]
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j → X i ω ≠ X j ω :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      if hij : i = j then Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
      else (hpair i j hij).mono fun _ h _ ↦ h
  exact hall.mono fun _ hω i j heq ↦ by_contra fun hij ↦ hω i j hij heq

/-- Under an atomless i.i.d. model with $p \in (0, 1]$, `orderStatTailMean` and `empiricalTailMean`
agree almost surely. -/
theorem orderStatTailMean_ae_eq_empiricalTailMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ} [NeZero n]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P) (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    (fun ω ↦ orderStatTailMean p (fun i ↦ X i ω)) =ᵐ[P]
      (fun ω ↦ empiricalTailMean p (fun i ↦ X i ω)) :=
  (ae_injective_of_iid_noAtoms hindep hlaw).mono fun _ hω ↦
    orderStatTailMean_eq_empiricalTailMean_of_injective hp0 hp1 hω

/-- Under an atomless i.i.d. model with $p \in (0, 1]$, `quantileContribution` agrees almost surely
with `empiricalTailMean` divided by `sampleMean`. -/
theorem quantileContribution_ae_eq_empiricalTailMean_div_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} [NeZero n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P) (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    (fun ω ↦ quantileContribution p (fun i ↦ X i ω)) =ᵐ[P]
      (fun ω ↦ empiricalTailMean p (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) :=
  (ae_injective_of_iid_noAtoms hindep hlaw).mono fun _ hω ↦
    quantileContribution_eq_empiricalTailMean_div_sampleMean_of_injective hp0 hp1 hω

/-- For nonnegative observations $x_i \ge 0$, `quantileContribution p x` lies in $[0, 1]$. -/
theorem quantileContribution_mem_Icc_of_nonneg {n : ℕ} (p : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : quantileContribution p x ∈ Set.Icc 0 1 := by
  have hord : ∀ k : Fin n, 0 ≤ TauCeti.orderStatistic k x := fun k ↦ by
    rw [TauCeti.orderStatistic_def]; exact hx (Tuple.sort x k)
  have hnum0 : 0 ≤ orderStatTailSum p x := Finset.sum_nonneg fun k _ ↦ hord k
  have hle : orderStatTailSum p x ≤ ∑ i : Fin n, x i := by
    rw [← sum_orderStatistic x, orderStatTailSum_apply]; exact Finset.sum_le_univ_sum_of_nonneg hord
  have hden0 : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
  rw [quantileContribution_apply]; refine ⟨div_nonneg hnum0 hden0, ?_⟩
  rcases eq_or_lt_of_le hden0 with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- For nonnegative observations $x_i \ge 0$, $|\Lambda_n(p)| \le 1$. -/
theorem abs_quantileContribution_le_one_of_nonneg {n : ℕ} (p : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : |quantileContribution p x| ≤ 1 := by
  have h := quantileContribution_mem_Icc_of_nonneg p hx; rw [abs_of_nonneg h.1]; exact h.2

/-- For nonpositive observations $x_i \le 0$, $|\Lambda_n(p)| \le 1$. -/
theorem abs_quantileContribution_le_one_of_nonpos {n : ℕ} (p : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i ≤ 0) : |quantileContribution p x| ≤ 1 := by
  have hord : ∀ k : Fin n, 0 ≤ -TauCeti.orderStatistic k x := fun k ↦ by
    rw [TauCeti.orderStatistic_def]; exact neg_nonneg.mpr (hx (Tuple.sort x k))
  have hnum0 : 0 ≤ -orderStatTailSum p x := by
    rw [orderStatTailSum_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_nonneg fun k _ ↦ hord k
  have hle : -orderStatTailSum p x ≤ -∑ i : Fin n, x i := by
    rw [← sum_orderStatistic x, orderStatTailSum_apply, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]; exact Finset.sum_le_univ_sum_of_nonneg hord
  have hden0 : 0 ≤ -∑ i : Fin n, x i := neg_nonneg.mpr (Finset.sum_nonpos fun i _ ↦ hx i)
  rw [quantileContribution_apply, ← neg_div_neg_eq, abs_of_nonneg (div_nonneg hnum0 hden0)]
  rcases eq_or_lt_of_le hden0 with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- Mixed-sign observations can violate $|\Lambda_n(p)| \le 1$: for $x = (-1, 2)$ and $p = 3/4$,
$|\Lambda_2(3/4)| = 2 > 1$. -/
theorem exists_abs_quantileContribution_gt_one :
    ∃ x : Fin 2 → ℝ, |quantileContribution (3 / 4) x| > 1 := by
  let x : Fin 2 → ℝ := ![-1, 2]
  refine ⟨x, ?_⟩
  have hceil : ⌈((2 : ℕ) : ℝ) * (3 / 4)⌉₊ = 2 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ 2 ≤ (k : ℕ) + 1) = {Fin.last 1} := by
    ext k; fin_cases k <;> simp [Fin.last]
  have hlast : TauCeti.orderStatistic (Fin.last 1) x = 2 := by
    rw [TauCeti.orderStatistic_last]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [x])
      (Finset.le_sup' x (Finset.mem_univ (1 : Fin 2)))
  have hsum : (∑ i : Fin 2, x i) = 1 := by rw [Fin.sum_univ_two]; norm_num [x]
  rw [quantileContribution_apply, orderStatTailSum_apply, hceil, hfilt, Finset.sum_singleton,
    hlast, hsum, div_one, abs_of_pos two_pos]; norm_num

/-! ### 3. Population Tail Moment Parameters and Second-Order Identities -/

/-- Upper truncated first moment $a_q = \int x \mathbf{1}_{[q, \infty)}(x) \, d\mu(x)$. -/
def tailMoment (μ : Measure ℝ) (q : ℝ) : ℝ := ∫ x, (Set.Ici q).indicator id x ∂μ
/-- Unfolding identity for `tailMoment`. -/
theorem tailMoment_def (μ : Measure ℝ) (q : ℝ) :
    tailMoment μ q = ∫ x, (Set.Ici q).indicator id x ∂μ := (rfl)
/-- Pointwise evaluation of `tailMoment`. -/
@[simp, grind =] theorem tailMoment_apply (μ : Measure ℝ) (q : ℝ) :
    tailMoment μ q = ∫ x, (Set.Ici q).indicator id x ∂μ := (rfl)

/-- Complementary lower tail moment $\tilde{a}_q = \int x \, d\mu(x) - a_q$. -/
def lowerTailMoment (μ : Measure ℝ) (q : ℝ) : ℝ := (∫ x, x ∂μ) - tailMoment μ q
/-- Unfolding identity for `lowerTailMoment`. -/
theorem lowerTailMoment_def (μ : Measure ℝ) (q : ℝ) :
    lowerTailMoment μ q = (∫ x, x ∂μ) - tailMoment μ q := (rfl)
/-- Pointwise evaluation of `lowerTailMoment`. -/
@[simp, grind =] theorem lowerTailMoment_apply (μ : Measure ℝ) (q : ℝ) :
    lowerTailMoment μ q = (∫ x, x ∂μ) - tailMoment μ q := (rfl)

/-- Upper truncated second moment $a^{(2)}_q = \int x^2 \mathbf{1}_{[q, \infty)}(x) \, d\mu(x)$. -/
def tailSecondMoment (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ∫ x, (Set.Ici q).indicator (fun t ↦ t ^ 2) x ∂μ
/-- Unfolding identity for `tailSecondMoment`. -/
theorem tailSecondMoment_def (μ : Measure ℝ) (q : ℝ) :
    tailSecondMoment μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ t ^ 2) x ∂μ := (rfl)
/-- Pointwise evaluation of `tailSecondMoment`. -/
@[simp, grind =] theorem tailSecondMoment_apply (μ : Measure ℝ) (q : ℝ) :
    tailSecondMoment μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ t ^ 2) x ∂μ := (rfl)

/-- Positive-part upper tail expectation $a^+_q = \int \max(x, 0) \mathbf{1}_{[q, \infty)}(x)$. -/
def tailPosMean (μ : Measure ℝ) (q : ℝ) : ℝ := ∫ x, (Set.Ici q).indicator (fun t ↦ max t 0) x ∂μ
/-- Unfolding identity for `tailPosMean`. -/
theorem tailPosMean_def (μ : Measure ℝ) (q : ℝ) :
    tailPosMean μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ max t 0) x ∂μ := (rfl)
/-- Pointwise evaluation of `tailPosMean`. -/
@[simp, grind =] theorem tailPosMean_apply (μ : Measure ℝ) (q : ℝ) :
    tailPosMean μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ max t 0) x ∂μ := (rfl)

/-- Negative-part upper tail expectation $a^-_q = \int \max(-x, 0) \mathbf{1}_{[q, \infty)}(x)$. -/
def tailNegMean (μ : Measure ℝ) (q : ℝ) : ℝ := ∫ x, (Set.Ici q).indicator (fun t ↦ max (-t) 0) x ∂μ
/-- Unfolding identity for `tailNegMean`. -/
theorem tailNegMean_def (μ : Measure ℝ) (q : ℝ) :
    tailNegMean μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ max (-t) 0) x ∂μ := (rfl)
/-- Pointwise evaluation of `tailNegMean`. -/
@[simp, grind =] theorem tailNegMean_apply (μ : Measure ℝ) (q : ℝ) :
    tailNegMean μ q = ∫ x, (Set.Ici q).indicator (fun t ↦ max (-t) 0) x ∂μ := (rfl)

/-- Standard deviation $b^+_q$ of $\max(X, 0) \mathbf{1}_{\{X \ge q\}}$ under $\mu$. -/
def tailPosStd (μ : Measure ℝ) (q : ℝ) : ℝ :=
  √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max t 0)) μ)
/-- Unfolding identity for `tailPosStd`. -/
theorem tailPosStd_def (μ : Measure ℝ) (q : ℝ) : tailPosStd μ q =
    √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max t 0)) μ) := (rfl)
/-- Pointwise evaluation of `tailPosStd`. -/
@[simp, grind =] theorem tailPosStd_apply (μ : Measure ℝ) (q : ℝ) : tailPosStd μ q =
    √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max t 0)) μ) := (rfl)

/-- Standard deviation $b^-_q$ of $\max(-X, 0) \mathbf{1}_{\{X \ge q\}}$ under $\mu$. -/
def tailNegStd (μ : Measure ℝ) (q : ℝ) : ℝ :=
  √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max (-t) 0)) μ)
/-- Unfolding identity for `tailNegStd`. -/
theorem tailNegStd_def (μ : Measure ℝ) (q : ℝ) : tailNegStd μ q =
    √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max (-t) 0)) μ) := (rfl)
/-- Pointwise evaluation of `tailNegStd`. -/
@[simp, grind =] theorem tailNegStd_apply (μ : Measure ℝ) (q : ℝ) : tailNegStd μ q =
    √(ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ max (-t) 0)) μ) := (rfl)

/-- Variance $b^2_q = \mathrm{Var}_\mu(X \mathbf{1}_{\{X \ge q\}})$ of the upper-tail truncation. -/
def tailVariance (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ProbabilityTheory.variance ((Set.Ici q).indicator id) μ
/-- Unfolding identity for `tailVariance`. -/
theorem tailVariance_def (μ : Measure ℝ) (q : ℝ) :
    tailVariance μ q = ProbabilityTheory.variance ((Set.Ici q).indicator id) μ := (rfl)
/-- Pointwise evaluation of `tailVariance`. -/
@[simp, grind =] theorem tailVariance_apply (μ : Measure ℝ) (q : ℝ) :
    tailVariance μ q = ProbabilityTheory.variance ((Set.Ici q).indicator id) μ := (rfl)

/-- Variance $\tau^2_q = \mathrm{Var}_\mu((X - q) \mathbf{1}_{\{X \ge q\}})$ of the excess. -/
def centeredTailVariance (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ t - q)) μ
/-- Unfolding identity for `centeredTailVariance`. -/
theorem centeredTailVariance_def (μ : Measure ℝ) (q : ℝ) : centeredTailVariance μ q =
    ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ t - q)) μ := (rfl)
/-- Pointwise evaluation of `centeredTailVariance`. -/
@[simp, grind =] theorem centeredTailVariance_apply (μ : Measure ℝ) (q : ℝ) :
    centeredTailVariance μ q =
      ProbabilityTheory.variance ((Set.Ici q).indicator (fun t ↦ t - q)) μ := (rfl)

/-- Covariance $\mathrm{Cov}_\mu((X - q) \mathbf{1}_{\{X \ge q\}}, X)$ with the identity. -/
def centeredTailCov (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ProbabilityTheory.covariance ((Set.Ici q).indicator (fun t ↦ t - q)) id μ
/-- Unfolding identity for `centeredTailCov`. -/
theorem centeredTailCov_def (μ : Measure ℝ) (q : ℝ) : centeredTailCov μ q =
    ProbabilityTheory.covariance ((Set.Ici q).indicator (fun t ↦ t - q)) id μ := (rfl)
/-- Pointwise evaluation of `centeredTailCov`. -/
@[simp, grind =] theorem centeredTailCov_apply (μ : Measure ℝ) (q : ℝ) : centeredTailCov μ q =
    ProbabilityTheory.covariance ((Set.Ici q).indicator (fun t ↦ t - q)) id μ := (rfl)

private lemma integrable_indicator_pos {μ : Measure ℝ} (h1 : Integrable id μ) (q : ℝ) :
    Integrable ((Set.Ici q).indicator (fun t ↦ max t 0)) μ :=
  (h1.norm.mono' ((measurable_id.max measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (le_max_right x 0)]
      exact max_le (le_abs_self x) (abs_nonneg x))).indicator measurableSet_Ici

private lemma integrable_indicator_neg {μ : Measure ℝ} (h1 : Integrable id μ) (q : ℝ) :
    Integrable ((Set.Ici q).indicator (fun t ↦ max (-t) 0)) μ :=
  (h1.norm.mono' (((measurable_id.neg).max measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      change |max (-x) 0| ≤ |x|
      rw [abs_of_nonneg (le_max_right (-x) 0)]
      exact max_le (neg_le_abs x) (abs_nonneg x))).indicator measurableSet_Ici

private lemma memLp_indicator_id {μ : Measure ℝ} (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator id) 2 μ := MemLp.indicator measurableSet_Ici.nullMeasurableSet h2

private lemma memLp_indicator_pos {μ : Measure ℝ} (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator (fun t ↦ max t 0)) 2 μ :=
  MemLp.indicator measurableSet_Ici.nullMeasurableSet <|
    MemLp.mono' h2.norm ((measurable_id.max measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (le_max_right x 0)]
        exact max_le (le_abs_self x) (abs_nonneg x))

private lemma memLp_indicator_neg {μ : Measure ℝ} (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator (fun t ↦ max (-t) 0)) 2 μ :=
  MemLp.indicator measurableSet_Ici.nullMeasurableSet <|
    MemLp.mono' h2.norm (((measurable_id.neg).max measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change |max (-x) 0| ≤ |x|
        rw [abs_of_nonneg (le_max_right (-x) 0)]
        exact max_le (neg_le_abs x) (abs_nonneg x))

private lemma memLp_indicator_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator (fun t ↦ t - q)) 2 μ := by
  have heq : (Set.Ici q).indicator (fun t ↦ t - q) =
      (Set.Ici q).indicator id - (Set.Ici q).indicator (fun _ ↦ q) := by
    ext x; by_cases hx : q ≤ x <;> simp [hx]
  rw [heq]
  exact (memLp_indicator_id h2 q).sub
    (MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_const q))

private lemma integrable_indicator_sq {μ : Measure ℝ} (h2 : MemLp id 2 μ) (q : ℝ) :
    Integrable ((Set.Ici q).indicator (fun t : ℝ ↦ t ^ 2)) μ := by
  have hsq_eq : (Set.Ici q).indicator (fun t : ℝ ↦ t ^ 2) =
      ((Set.Ici q).indicator (id : ℝ → ℝ)) ^ 2 := by ext x; by_cases hx : q ≤ x <;> simp [hx]
  rw [hsq_eq]; exact (memLp_indicator_id h2 q).integrable_sq

/-- Signed-part decomposition $a_q = a^+_q - a^-_q$ of `tailMoment`. -/
theorem tailMoment_eq_sub {μ : Measure ℝ} (h1 : Integrable id μ) (q : ℝ) :
    tailMoment μ q = tailPosMean μ q - tailNegMean μ q := by
  rw [tailMoment_apply, tailPosMean_apply, tailNegMean_apply,
    ← integral_sub (integrable_indicator_pos h1 q) (integrable_indicator_neg h1 q)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : q ≤ x
  · simp only [indicator_of_mem (mem_Ici.mpr hx), id_eq]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [max_eq_left hx0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hx0.le, max_eq_left (by linarith), zero_sub, neg_neg]
  · simp [hx]

/-- Integral representation of `lowerTailMoment` over $(-\infty, q)$ when $X \in L^1(\mu)$. -/
theorem lowerTailMoment_eq_integral_Iio {μ : Measure ℝ} (h1 : Integrable id μ) (q : ℝ) :
    lowerTailMoment μ q = ∫ x, (Set.Iio q).indicator id x ∂μ := by
  have hsplit : (∫ x, x ∂μ) =
      (∫ x, (Set.Iio q).indicator id x ∂μ) + (∫ x, (Set.Ici q).indicator id x ∂μ) := by
    rw [← integral_add (h1.indicator measurableSet_Iio) (h1.indicator measurableSet_Ici)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x < q <;> simp [hx, not_le.mpr, not_lt.mp]
  rw [lowerTailMoment_apply, tailMoment_apply, hsplit, add_sub_cancel_right]

/-- Under an atomless law $\mu$, `lowerTailMoment μ q` equals $\int x \mathbf{1}_{(-\infty, q]}(x)
\, d\mu(x)$. -/
theorem lowerTailMoment_eq_integral_Iic_of_noAtoms {μ : Measure ℝ} [NullSingletonClass μ]
    (h1 : Integrable id μ) (q : ℝ) :
    lowerTailMoment μ q = ∫ x, (Set.Iic q).indicator id x ∂μ := by
  rw [lowerTailMoment_eq_integral_Iio h1 q]
  have hne : ∀ᵐ x ∂μ, x ≠ q := by rw [ae_iff]; simp
  refine integral_congr_ae (hne.mono fun x hx ↦ ?_)
  by_cases hlt : x < q
  · simp [hlt, hlt.le]
  · have hgt : ¬ x ≤ q := fun hle ↦ hx (hle.antisymm (not_lt.mp hlt))
    simp [hlt, hgt]

/-- Second-moment decomposition of the uncentered tail variance: $b^2_q = a^{(2)}_q - a_q^2$. -/
theorem tailVariance_eq_tailSecondMoment_sub_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    tailVariance μ q = tailSecondMoment μ q - tailMoment μ q ^ 2 := by
  rw [tailVariance_apply, ProbabilityTheory.variance_eq_sub (memLp_indicator_id h2 q),
    tailSecondMoment_apply, tailMoment_apply]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : q ≤ x <;> simp [hx]

/-- Exact signed-part variance identity $(b^+_q)^2 + (b^-_q)^2 + 2 a^+_q a^-_q = b^2_q$. -/
theorem tailPosStd_sq_add_tailNegStd_sq_add_two_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    tailPosStd μ q ^ 2 + tailNegStd μ q ^ 2 + 2 * tailPosMean μ q * tailNegMean μ q =
      tailVariance μ q := by
  have h1 : Integrable id μ := h2.integrable one_le_two
  rw [tailPosStd_apply, tailNegStd_apply, Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _),
    Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _),
    ProbabilityTheory.variance_eq_sub (memLp_indicator_pos h2 q),
    ProbabilityTheory.variance_eq_sub (memLp_indicator_neg h2 q),
    tailVariance_eq_tailSecondMoment_sub_sq h2 q, tailMoment_eq_sub h1 q]
  have hsq_sum : (∫ x, (((Set.Ici q).indicator (fun t ↦ max t 0)) ^ 2) x ∂μ) +
      (∫ x, (((Set.Ici q).indicator (fun t ↦ max (-t) 0)) ^ 2) x ∂μ) =
      tailSecondMoment μ q := by
    refine (integral_add (memLp_indicator_pos h2 q).integrable_sq
      (memLp_indicator_neg h2 q).integrable_sq).symm.trans ?_
    rw [tailSecondMoment_apply]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : q ≤ x
    · change ((Set.Ici q).indicator (fun t ↦ max t 0) x) ^ 2 +
        ((Set.Ici q).indicator (fun t ↦ max (-t) 0) x) ^ 2 =
        (Set.Ici q).indicator (fun t ↦ t ^ 2) x
      simp only [indicator_of_mem (mem_Ici.mpr hx)]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [max_eq_left hx0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx0.le, max_eq_left (by linarith)]; ring
    · simp [hx]
  rw [← tailPosMean_apply, ← tailNegMean_apply]; linarith

/-- Algebraic covariance identity $b^2_q - \tilde{a}_q a_q = a^{(2)}_q - (\int x \, d\mu(x)) a_q$.
-/
theorem tailVariance_sub_lowerTailMoment_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    tailVariance μ q - lowerTailMoment μ q * tailMoment μ q =
      tailSecondMoment μ q - (∫ x, x ∂μ) * tailMoment μ q := by
  rw [tailVariance_eq_tailSecondMoment_sub_sq h2 q, lowerTailMoment_apply]; ring

private lemma integral_indicator_sub_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h1 : Integrable id μ)
    (q : ℝ) : ∫ x, (Set.Ici q).indicator (fun t ↦ t - q) x ∂μ =
      tailMoment μ q - q * μ.real (Set.Ici q) := by
  have hint1 : Integrable ((Set.Ici q).indicator (id : ℝ → ℝ)) μ := h1.indicator measurableSet_Ici
  have hint0 : Integrable (fun x ↦ q * (Set.Ici q).indicator (1 : ℝ → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul q
  have hcongr : (∫ x, (Set.Ici q).indicator (fun t ↦ t - q) x ∂μ) =
      ∫ x, (Set.Ici q).indicator id x - q * (Set.Ici q).indicator (1 : ℝ → ℝ) x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); by_cases hx : q ≤ x <;> simp [hx]
  rw [hcongr, integral_sub hint1 hint0, integral_const_mul,
    integral_indicator_one measurableSet_Ici, tailMoment_apply]

/-- Closed-form decomposition of `centeredTailVariance` via `tailVariance`, $\mu([q, \infty))$, and
`tailMoment`. -/
theorem centeredTailVariance_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (q : ℝ) : centeredTailVariance μ q =
      tailVariance μ q + μ.real (Set.Ici q) * (1 - μ.real (Set.Ici q)) * q ^ 2 -
        2 * q * (1 - μ.real (Set.Ici q)) * tailMoment μ q := by
  have h1 : Integrable id μ := h2.integrable one_le_two
  rw [centeredTailVariance_apply, ProbabilityTheory.variance_eq_sub (memLp_indicator_sub h2 q),
    integral_indicator_sub_eq h1 q, tailVariance_eq_tailSecondMoment_sub_sq h2 q]
  have hsq : ∫ x, (((Set.Ici q).indicator (fun t ↦ t - q)) ^ 2) x ∂μ =
      tailSecondMoment μ q - 2 * q * tailMoment μ q + q ^ 2 * μ.real (Set.Ici q) := by
    have hint2 := integrable_indicator_sq h2 q
    have hint1 : Integrable (fun x ↦ (2 * q) * (Set.Ici q).indicator id x) μ :=
      (h1.indicator measurableSet_Ici).const_mul (2 * q)
    have hint21 : Integrable (fun x ↦ (Set.Ici q).indicator (fun t ↦ t ^ 2) x -
        (2 * q) * (Set.Ici q).indicator id x) μ := hint2.sub hint1
    have hint0 : Integrable (fun x ↦ q ^ 2 * (Set.Ici q).indicator (1 : ℝ → ℝ) x) μ :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul (q ^ 2)
    have hcongr : (∫ x, (((Set.Ici q).indicator (fun t ↦ t - q)) ^ 2) x ∂μ) =
        ∫ x, ((Set.Ici q).indicator (fun t ↦ t ^ 2) x - (2 * q) * (Set.Ici q).indicator id x) +
          q ^ 2 * (Set.Ici q).indicator (1 : ℝ → ℝ) x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : q ≤ x
      · simp only [Pi.pow_apply, indicator_of_mem (mem_Ici.mpr hx), id_eq, Pi.one_apply]; ring
      · simp [hx]
    rw [hcongr, integral_add hint21 hint0, integral_sub hint2 hint1,
      integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ici,
      tailSecondMoment_apply, tailMoment_apply]
  rw [hsq]; ring

private lemma measureReal_Ici_quantile_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ.real (Set.Ici (μ.quantile p)) = 1 - p := by
  have hIio : μ.real (Set.Iio (μ.quantile p)) = p := by
    rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)),
      ← ProbabilityTheory.cdf_eq_real, Measure.cdf_quantile_of_noAtoms μ hp.1 hp.2]
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hIio]

/-- Specialization of `centeredTailVariance_eq` at $q_p = \mu.\mathrm{quantile}(p)$ for atomless
$\mu$ and $p \in (0, 1)$. -/
theorem centeredTailVariance_quantile_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp id 2 μ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    centeredTailVariance μ (μ.quantile p) = tailVariance μ (μ.quantile p) +
      p * (1 - p) * (μ.quantile p) ^ 2 - 2 * p * (μ.quantile p) * tailMoment μ (μ.quantile p) := by
  rw [centeredTailVariance_eq h2 (μ.quantile p), measureReal_Ici_quantile_of_noAtoms hp]; ring

/-- Closed-form decomposition of `centeredTailCov` via `tailSecondMoment`, $\int x \, d\mu(x)$,
`tailMoment`, and $\mu([q, \infty))$. -/
theorem centeredTailCov_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (q : ℝ) :
    centeredTailCov μ q = (tailSecondMoment μ q - (∫ x, x ∂μ) * tailMoment μ q) -
      q * (tailMoment μ q - μ.real (Set.Ici q) * ∫ x, x ∂μ) := by
  have h1 : Integrable id μ := h2.integrable one_le_two
  rw [centeredTailCov_apply, ProbabilityTheory.covariance_eq_sub (memLp_indicator_sub h2 q) h2,
    integral_indicator_sub_eq h1 q]
  have hprod : ∫ x, (((Set.Ici q).indicator (fun t ↦ t - q)) * (id : ℝ → ℝ)) x ∂μ =
      tailSecondMoment μ q - q * tailMoment μ q := by
    have hint1 : Integrable (fun x ↦ q * (Set.Ici q).indicator id x) μ :=
      (h1.indicator measurableSet_Ici).const_mul q
    have hcongr : (∫ x, (((Set.Ici q).indicator (fun t ↦ t - q)) * (id : ℝ → ℝ)) x ∂μ) =
        ∫ x, (Set.Ici q).indicator (fun t ↦ t ^ 2) x - q * (Set.Ici q).indicator id x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : q ≤ x
      · simp only [Pi.mul_apply, indicator_of_mem (mem_Ici.mpr hx), id_eq]; ring
      · simp [hx]
    rw [hcongr, integral_sub (integrable_indicator_sq h2 q) hint1, integral_const_mul,
      tailSecondMoment_apply, tailMoment_apply]
  have hid : (∫ x, id x ∂μ) = ∫ x, x ∂μ := rfl
  rw [hprod, hid]; ring

/-- Specialization of `centeredTailCov_eq` at $q_p = \mu.\mathrm{quantile}(p)$ for atomless $\mu$
and $p \in (0, 1)$. -/
theorem centeredTailCov_quantile_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp id 2 μ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    centeredTailCov μ (μ.quantile p) =
      (tailSecondMoment μ (μ.quantile p) - (∫ x, x ∂μ) * tailMoment μ (μ.quantile p)) -
        (μ.quantile p) * (tailMoment μ (μ.quantile p) - (1 - p) * ∫ x, x ∂μ) := by
  rw [centeredTailCov_eq h2 (μ.quantile p), measureReal_Ici_quantile_of_noAtoms hp]

end Papers.arxiv_2511_04784
