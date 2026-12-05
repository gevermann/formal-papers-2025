module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova and Evelina Veleva,
"IAPO estimators in Exponentiated Fréchet case", arXiv:2506.12743 (v1),
https://arxiv.org/abs/2506.12743v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Empirical Distribution Functions, Type-1 Sample Quantiles, and Kolmogorov–Smirnov Bridges

This module formalizes the order-statistic representation of the empirical cumulative distribution
function and the Type-1 empirical quantile operator from Section 3 of Pavlina K. Jordanova and
Evelina Veleva,
*"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`), together with localized
Kolmogorov–Smirnov quantile and tail-probability convergence bridges for downstream consistency of
asymmetric empirical fences and outside-value estimators.

## Main declarations

* `Papers.arxiv_2506_12743.empiricalCdfOfFintype_eq_card_le`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_lt_orderStatistic_zero`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_mem_Ico_orderStatistic`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_orderStatistic_last_le`,
  `Papers.arxiv_2506_12743.le_empiricalCdfOfFintype_orderStatistic`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_orderStatistic_of_strictMono`: order-statistic
  step decomposition of `empiricalCdfOfFintype` and evaluation at sample order statistics.
* `Papers.arxiv_2506_12743.strictMono_orderStatistic_iff_injective`,
  `Papers.arxiv_2506_12743.ae_injective_of_iIndepFun_of_noAtoms`,
  `Papers.arxiv_2506_12743.ae_empiricalCdfOfFintype_orderStatistic_of_iIndepFun_of_noAtoms`:
  strict growth of order statistics for tie-free samples and almost-sure absence of ties under
  independent atomless observations.
* `Papers.arxiv_2506_12743.empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_quantile`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_genInvCdf`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_orderStatistic_ceil`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_mem_step`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_div`: Type-1 sample quantile function, bridges
  to `MeasureTheory.Measure.quantile` and `ProbabilityTheory.genInvCdf`, ceiling order-statistic
  representation, and step/grid evaluations.
* `Papers.arxiv_2506_12743.nat_pos_and_le_of_mul_eq_natCast`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_mul_eq_natCast`,
  `Papers.arxiv_2506_12743.floor_mul_add_one_eq_ceil_of_not_exists_natCast`,
  `Papers.arxiv_2506_12743.floor_mul_add_one_pos_and_le_of_not_exists_natCast`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_not_exists_natCast`: R `Type = 1` integer
  versus non-integer floor representation of `empiricalQuantileTypeOne`.
* `Papers.arxiv_2506_12743.monotoneOn_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.continuousWithinAt_Iio_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.measurable_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_add_mul`: monotonicity on `[0, 1]`,
  left-continuity on `(0, 1]`, Borel measurability, and positive affine equivariance.
* `Papers.arxiv_2506_12743.tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn`,
  `Papers.arxiv_2506_12743.tendsto_cdf_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_measureReal_Ioi_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_measureReal_Iio_of_tendsto_kolmogorovSmirnovDist`: localized
  Kolmogorov–Smirnov convergence bridges for interior quantiles on open order-connected full-mass
  supports and for upper/lower tail probabilities at converging thresholds.

## Source correspondence

From `AMEE2025ArXiv.tex` (`arXiv:2506.12743v1`, Section 3,
lines 138–165):

* `\label{ECF}` (lines 138–147):
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_eq_card_le`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_lt_orderStatistic_zero`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_mem_Ico_orderStatistic`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_of_orderStatistic_last_le`,
  `Papers.arxiv_2506_12743.le_empiricalCdfOfFintype_orderStatistic`,
  `Papers.arxiv_2506_12743.empiricalCdfOfFintype_orderStatistic_of_strictMono`,
  `Papers.arxiv_2506_12743.strictMono_orderStatistic_iff_injective`,
  `Papers.arxiv_2506_12743.ae_injective_of_iIndepFun_of_noAtoms`,
  `Papers.arxiv_2506_12743.ae_empiricalCdfOfFintype_orderStatistic_of_iIndepFun_of_noAtoms`.
* `\label{quantiles}` (lines 147–151):
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_def`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_nonpos`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_zero`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_mem_Ioc`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_one_lt`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_quantile`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_genInvCdf`,
  `Papers.arxiv_2506_12743.ceil_mul_pos`,
  `Papers.arxiv_2506_12743.ceil_mul_le`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_eq_orderStatistic_ceil`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_one`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_mem_step`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_div`,
  `Papers.arxiv_2506_12743.monotoneOn_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.continuousWithinAt_Iio_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.measurable_empiricalQuantileTypeOne`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_add_mul`.
* `\label{empquant3}` (lines 152–165):
  `Papers.arxiv_2506_12743.nat_pos_and_le_of_mul_eq_natCast`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_mul_eq_natCast`,
  `Papers.arxiv_2506_12743.floor_mul_add_one_eq_ceil_of_not_exists_natCast`,
  `Papers.arxiv_2506_12743.floor_mul_add_one_pos_and_le_of_not_exists_natCast`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_of_not_exists_natCast`.
* Downstream strong-consistency bridges (Section 3):
  `Papers.arxiv_2506_12743.tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn`,
  `Papers.arxiv_2506_12743.tendsto_cdf_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_measureReal_Ioi_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_measureReal_Iio_of_tendsto_kolmogorovSmirnovDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2506_12743

open ProbabilityTheory

/-! ### Order-Statistic Piecewise Representation of `empiricalCdfOfFintype` -/

section OrderStatisticEmpiricalCdf

/-- Normalized counting representation of `empiricalCdfOfFintype` on a nonempty finite sample
`x : Fin n → ℝ`: at every threshold `t ∈ ℝ`, the empirical cumulative distribution function equals
`#{j : Fin n | x j ≤ t} / n`. -/
theorem empiricalCdfOfFintype_eq_card_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    empiricalCdfOfFintype x t = ((#{j : Fin n | x j ≤ t} : ℕ) : ℝ) / (n : ℝ) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  have hsum : (∑ j : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x j)) =
      ∑ j : Fin n, if x j ≤ t then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : x j ≤ t <;> simp [hj]
  rw [hsum, Finset.sum_boole]

/-- Strictly below the minimum order statistic `TauCeti.orderStatistic 0 x`, the empirical
cumulative distribution function `empiricalCdfOfFintype x` vanishes. -/
theorem empiricalCdfOfFintype_of_lt_orderStatistic_zero {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {t : ℝ} (ht : t < TauCeti.orderStatistic 0 x) :
    empiricalCdfOfFintype x t = 0 := by
  rw [empiricalCdfOfFintype_eq_card_le]
  have hnot : ¬ TauCeti.orderStatistic 0 x ≤ t := ht.not_ge
  rw [TauCeti.orderStatistic_le_iff, Fin.val_zero] at hnot
  have hzero : #{j : Fin n | x j ≤ t} = 0 := by omega
  simp [hzero]

/-- On each half-open order-statistic step `[X_{(i)}, X_{(i+1)})` (`i + 1 < n`), the empirical
cumulative distribution function `empiricalCdfOfFintype x` takes the constant value
`(i + 1) / n`. -/
theorem empiricalCdfOfFintype_of_mem_Ico_orderStatistic {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {i : ℕ} {t : ℝ} (hi : i + 1 < n)
    (ht : t ∈ Set.Ico (TauCeti.orderStatistic ⟨i, Nat.lt_of_succ_lt hi⟩ x)
      (TauCeti.orderStatistic ⟨i + 1, hi⟩ x)) :
    empiricalCdfOfFintype x t = ((i + 1 : ℕ) : ℝ) / (n : ℝ) := by
  rw [empiricalCdfOfFintype_eq_card_le]
  have hlow : i < #{j : Fin n | x j ≤ t} :=
    (TauCeti.orderStatistic_le_iff ⟨i, Nat.lt_of_succ_lt hi⟩ x t).mp ht.1
  have hhigh : ¬ i + 1 < #{j : Fin n | x j ≤ t} := by
    rw [← TauCeti.orderStatistic_le_iff ⟨i + 1, hi⟩ x t]
    exact ht.2.not_ge
  have hcard : #{j : Fin n | x j ≤ t} = i + 1 := by omega
  rw [hcard]

/-- At or above the maximum order statistic `TauCeti.orderStatistic ⟨n - 1, _⟩ x`, the empirical
cumulative distribution function `empiricalCdfOfFintype x` equals `1`. -/
theorem empiricalCdfOfFintype_of_orderStatistic_last_le {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {t : ℝ}
    (ht : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x ≤ t) :
    empiricalCdfOfFintype x t = 1 := by
  rw [empiricalCdfOfFintype_eq_card_le]
  have hlow : n - 1 < #{j : Fin n | x j ≤ t} :=
    (TauCeti.orderStatistic_le_iff ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x t).mp ht
  have hhigh : #{j : Fin n | x j ≤ t} ≤ n := by
    simpa using Finset.card_le_univ ({j : Fin n | x j ≤ t} : Finset (Fin n))
  have hn_pos : 0 < n := NeZero.pos n
  have hcard : #{j : Fin n | x j ≤ t} = n := by omega
  rw [hcard, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- At every order statistic `TauCeti.orderStatistic i x` (allowing tied sample values), the
empirical cumulative distribution function is bounded below by `(i + 1) / n`. -/
theorem le_empiricalCdfOfFintype_orderStatistic {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) ≤
      empiricalCdfOfFintype x (TauCeti.orderStatistic i x) := by
  rw [empiricalCdfOfFintype_eq_card_le]
  have hlt : (i : ℕ) < #{j : Fin n | x j ≤ TauCeti.orderStatistic i x} :=
    (TauCeti.orderStatistic_le_iff i x (TauCeti.orderStatistic i x)).mp le_rfl
  have hle : ((i : ℕ) + 1 : ℕ) ≤ #{j : Fin n | x j ≤ TauCeti.orderStatistic i x} := by omega
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)

/-- When the order statistics of `x : Fin n → ℝ` are strictly increasing (no sample ties),
`empiricalCdfOfFintype x (TauCeti.orderStatistic i x)` equals `(i + 1) / n` for every
`i : Fin n`. -/
theorem empiricalCdfOfFintype_orderStatistic_of_strictMono {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hstrict : StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i x)) (i : Fin n) :
    empiricalCdfOfFintype x (TauCeti.orderStatistic i x) =
      (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) := by
  by_cases hi : (i : ℕ) + 1 < n
  · have hlt : TauCeti.orderStatistic ⟨(i : ℕ), Nat.lt_of_succ_lt hi⟩ x <
        TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x :=
      hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i : ℕ)))
    exact empiricalCdfOfFintype_of_mem_Ico_orderStatistic hi ⟨le_rfl, hlt⟩
  · have hn_pos : 0 < n := NeZero.pos n
    have hi_eq : (i : ℕ) = n - 1 := by omega
    have hfin : i = ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ := Fin.ext hi_eq
    have hlhs : empiricalCdfOfFintype x (TauCeti.orderStatistic i x) = 1 := by
      rw [hfin]
      exact empiricalCdfOfFintype_of_orderStatistic_last_le le_rfl
    have hadd : (i : ℕ) + 1 = n := by omega
    rw [hlhs, hadd, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- The sorted order-statistic tuple `i ↦ TauCeti.orderStatistic i x` is strictly increasing if and
only if the sample tuple `x : Fin n → ℝ` is injective (tie-free). -/
theorem strictMono_orderStatistic_iff_injective {n : ℕ} (x : Fin n → ℝ) :
    StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i x) ↔ Function.Injective x := by
  have hfun : (fun i : Fin n ↦ TauCeti.orderStatistic i x) = x ∘ Tuple.sort x :=
    funext fun i ↦ TauCeti.orderStatistic_def i x
  rw [hfun]
  refine ⟨fun h ↦ h.injective.of_comp_right (Tuple.sort x).surjective, fun hx ↦ ?_⟩
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

/-- Independent real random variables `(X i)_{i : Fin n}` with atomless marginal distributions are
almost surely pairwise distinct, so the sample tuple `i ↦ X i ω` is almost surely injective. -/
theorem ae_injective_of_iIndepFun_of_noAtoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) [∀ i, NullSingletonClass (P.map (X i))] :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i ω) := by
  simp_rw [injective_iff_pairwise_ne]
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
  · suffices ∀ᵐ ω ∂P, X i ω ≠ X j ω by
      filter_upwards [this] with ω hω _ using hω
    have hmeas : AEMeasurable (fun ω ↦ (X i ω, X j ω)) P := (hX i).prodMk (hX j)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hset : {ω : Ω | ¬ X i ω ≠ X j ω} =
        (fun ω ↦ (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω
      simp
    rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hmeas hdiag,
      (hindep.indepFun hij).map_prod_eq_prod_map_map (hX i) (hX j),
      Measure.prod_apply hdiag]
    simp

/-- For independent real random variables `(X j)_{j : Fin n}` (`[NeZero n]`) with atomless marginal
distributions, the empirical distribution function evaluated at each sample order statistic almost
surely satisfies `empiricalCdfOfFintype (X · ω) (orderStatistic i (X · ω)) = (i + 1) / n`. -/
theorem ae_empiricalCdfOfFintype_orderStatistic_of_iIndepFun_of_noAtoms {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    [∀ i, NullSingletonClass (P.map (X i))] :
    ∀ᵐ ω ∂P, ∀ i : Fin n,
      empiricalCdfOfFintype (fun j ↦ X j ω) (TauCeti.orderStatistic i (fun j ↦ X j ω)) =
        (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) := by
  filter_upwards [ae_injective_of_iIndepFun_of_noAtoms hindep hX] with ω hω i
  exact empiricalCdfOfFintype_orderStatistic_of_strictMono
    ((strictMono_orderStatistic_iff_injective _).mpr hω) i

end OrderStatisticEmpiricalCdf

/-! ### Type-1 Empirical Quantile Function and Order-Statistic Formulae -/

section EmpiricalQuantileTypeOne

private lemma monotone_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    Monotone (fun i : Fin n ↦ TauCeti.orderStatistic i x) := by
  intro i j hij
  rw [TauCeti.orderStatistic_le_iff]
  have hj : (j : ℕ) < #{k : Fin n | x k ≤ TauCeti.orderStatistic j x} :=
    (TauCeti.orderStatistic_le_iff j x (TauCeti.orderStatistic j x)).mp le_rfl
  exact (Fin.le_def.mp hij).trans_lt hj

/-- Type-1 empirical quantile function `F_n^←(p)` of a nonempty finite sample `x : Fin n → ℝ`:
equal to the minimum order statistic `TauCeti.orderStatistic 0 x` for `p ≤ 0`, to the lower
generalized inverse `sInf {t : ℝ | p ≤ empiricalCdfOfFintype x t}` for `p ∈ (0, 1]`, and totalized
to `0` for `1 < p`. -/
def empiricalQuantileTypeOne {n : ℕ} [NeZero n] (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  if p ≤ 0 then TauCeti.orderStatistic 0 x
  else if p ≤ 1 then sInf {t : ℝ | p ≤ empiricalCdfOfFintype x t}
  else 0

/-- Unfolding identity for `Papers.arxiv_2506_12743.empiricalQuantileTypeOne`. -/
theorem empiricalQuantileTypeOne_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (p : ℝ) :
    empiricalQuantileTypeOne x p =
      if p ≤ 0 then TauCeti.orderStatistic 0 x
      else if p ≤ 1 then sInf {t : ℝ | p ≤ empiricalCdfOfFintype x t}
      else 0 := by
  rfl

/-- At nonpositive probability levels `p ≤ 0`, `empiricalQuantileTypeOne x p` equals the minimum
order statistic `TauCeti.orderStatistic 0 x`. -/
theorem empiricalQuantileTypeOne_of_nonpos {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p : ℝ}
    (hp : p ≤ 0) :
    empiricalQuantileTypeOne x p = TauCeti.orderStatistic 0 x := by
  rw [empiricalQuantileTypeOne_def, ite_eq_left hp]

/-- At level `0`, `empiricalQuantileTypeOne x 0` equals the sample minimum
`TauCeti.orderStatistic 0 x`. -/
@[simp, grind =]
theorem empiricalQuantileTypeOne_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    empiricalQuantileTypeOne x 0 = TauCeti.orderStatistic 0 x :=
  empiricalQuantileTypeOne_of_nonpos x le_rfl

/-- On `p ∈ Set.Ioc 0 1`, `empiricalQuantileTypeOne x p` equals the superlevel infimum
`sInf {t : ℝ | p ≤ empiricalCdfOfFintype x t}`. -/
theorem empiricalQuantileTypeOne_of_mem_Ioc {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    empiricalQuantileTypeOne x p = sInf {t : ℝ | p ≤ empiricalCdfOfFintype x t} := by
  rw [empiricalQuantileTypeOne_def, ite_eq_right hp.1.not_ge, ite_eq_left hp.2]

/-- Above level `1`, `empiricalQuantileTypeOne x p` takes the totalized value `0`. -/
@[simp, grind =]
theorem empiricalQuantileTypeOne_of_one_lt {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p : ℝ}
    (hp : 1 < p) :
    empiricalQuantileTypeOne x p = 0 := by
  rw [empiricalQuantileTypeOne_def, ite_eq_right (by linarith), ite_eq_right hp.not_ge]

/-- On `p ∈ Set.Ioc 0 1`, `empiricalQuantileTypeOne x p` agrees with the measure quantile
`MeasureTheory.Measure.quantile` of `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalQuantileTypeOne_eq_quantile {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    empiricalQuantileTypeOne x p =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile p := by
  rw [empiricalQuantileTypeOne_of_mem_Ioc x hp, empiricalCdfOfFintype_def, Measure.quantile_def]

/-- On `p ∈ Set.Ioc 0 1`, `empiricalQuantileTypeOne x p` agrees with the functional lower
generalized inverse `ProbabilityTheory.genInvCdf (empiricalCdfOfFintype x) p`. -/
theorem empiricalQuantileTypeOne_eq_genInvCdf {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    empiricalQuantileTypeOne x p = genInvCdf (empiricalCdfOfFintype x) p := by
  rw [empiricalQuantileTypeOne_of_mem_Ioc x hp, genInvCdf_apply]

/-- For positive sample size (`[NeZero n]`) and positive level `0 < p`, the ceiling index
`⌈(n : ℝ) * p⌉₊` is strictly positive. -/
theorem ceil_mul_pos {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) :
    0 < ⌈(n : ℝ) * p⌉₊ :=
  Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hp)

/-- For any `n : ℕ` and level `p ≤ 1`, the ceiling index `⌈(n : ℝ) * p⌉₊` is at most `n`. -/
theorem ceil_mul_le {n : ℕ} {p : ℝ} (hp : p ≤ 1) :
    ⌈(n : ℝ) * p⌉₊ ≤ n :=
  Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)).trans_eq (mul_one _))

/-- Ceiling order-statistic formula for `empiricalQuantileTypeOne`: for every `p ∈ Set.Ioc 0 1`,
`empiricalQuantileTypeOne x p` equals the `(⌈n * p⌉₊ - 1)`-th zero-indexed order statistic
`TauCeti.orderStatistic ⟨⌈(n : ℝ) * p⌉₊ - 1, _⟩ x` (corresponding to `X_{⌈np⌉ : n}` in 1-based
indexing). -/
theorem empiricalQuantileTypeOne_eq_orderStatistic_ceil {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    empiricalQuantileTypeOne x p =
      TauCeti.orderStatistic ⟨⌈(n : ℝ) * p⌉₊ - 1, by
        have := ceil_mul_pos (n := n) hp.1
        have := ceil_mul_le (n := n) hp.2
        omega⟩ x := by
  have hc_pos : 0 < ⌈(n : ℝ) * p⌉₊ := ceil_mul_pos (n := n) hp.1
  have hc_le : ⌈(n : ℝ) * p⌉₊ ≤ n := ceil_mul_le (n := n) hp.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let k : Fin n := ⟨⌈(n : ℝ) * p⌉₊ - 1, by omega⟩
  have hset : {t : ℝ | p ≤ empiricalCdfOfFintype x t} = Set.Ici (TauCeti.orderStatistic k x) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, empiricalCdfOfFintype_eq_card_le,
      le_div_iff₀' hn_pos, ← Nat.ceil_le, TauCeti.orderStatistic_le_iff, k]
    omega
  rw [empiricalQuantileTypeOne_of_mem_Ioc x hp, hset, csInf_Ici]

/-- At level `1`, `empiricalQuantileTypeOne x 1` equals the sample maximum
`TauCeti.orderStatistic ⟨n - 1, _⟩ x`. -/
@[simp, grind =]
theorem empiricalQuantileTypeOne_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    empiricalQuantileTypeOne x 1 =
      TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ x := by
  rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil x ⟨ zero_lt_one, le_rfl ⟩]
  congr 1
  ext
  simp

/-- Step-interval constancy of `empiricalQuantileTypeOne`: for every `i : Fin n` and every
`p ∈ (i / n, (i + 1) / n]`, `empiricalQuantileTypeOne x p = TauCeti.orderStatistic i x`. -/
theorem empiricalQuantileTypeOne_of_mem_step {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n)
    {p : ℝ} (hp : p ∈ Set.Ioc ((i : ℝ) / (n : ℝ)) ((((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ))) :
    empiricalQuantileTypeOne x p = TauCeti.orderStatistic i x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp0 : 0 < p := (div_nonneg (Nat.cast_nonneg (i : ℕ)) hn_pos.le).trans_lt hp.1
  have hi_le : ((i : ℕ) + 1 : ℕ) ≤ n := i.isLt
  have hp1 : p ≤ 1 :=
    hp.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hi_le))
  have hlt : ((i : ℕ) : ℝ) < (n : ℝ) * p := (div_lt_iff₀' hn_pos).mp hp.1
  have hle : (n : ℝ) * p ≤ (((i : ℕ) + 1 : ℕ) : ℝ) := (le_div_iff₀' hn_pos).mp hp.2
  have hceil_gt : (i : ℕ) < ⌈(n : ℝ) * p⌉₊ := Nat.lt_ceil.mpr hlt
  have hceil_le : ⌈(n : ℝ) * p⌉₊ ≤ (i : ℕ) + 1 := Nat.ceil_le.mpr hle
  rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil x ⟨hp0, hp1⟩]
  congr 1
  ext
  dsimp only
  omega

/-- Grid-point evaluation of `empiricalQuantileTypeOne`: for every `i : Fin n`,
`empiricalQuantileTypeOne x ((i + 1) / n) = TauCeti.orderStatistic i x`. -/
theorem empiricalQuantileTypeOne_div {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    empiricalQuantileTypeOne x ((((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) =
      TauCeti.orderStatistic i x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hlt : ((i : ℕ) : ℝ) / (n : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self (i : ℕ))) hn_pos
  exact empiricalQuantileTypeOne_of_mem_step x i ⟨hlt, le_rfl⟩

/-! ### R `Type = 1` Floor-vs-Integer Representation -/

/-- When `p ∈ Set.Ioc 0 1` and `(n : ℝ) * p = (k : ℝ)` (`k : ℕ`) for `[NeZero n]`, the integer `k`
satisfies `0 < k` and `k ≤ n`. -/
theorem nat_pos_and_le_of_mul_eq_natCast {n : ℕ} [NeZero n] {p : ℝ} {k : ℕ}
    (hp : p ∈ Set.Ioc 0 1) (hk : (n : ℝ) * p = (k : ℝ)) :
    0 < k ∧ k ≤ n := by
  have hk_pos : (0 : ℝ) < k := hk ▸ mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hp.1
  have hk_le : (k : ℝ) ≤ n :=
    hk ▸ (mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n)).trans_eq (mul_one _)
  exact ⟨Nat.cast_pos.mp hk_pos, Nat.cast_le.mp hk_le⟩

/-- Integer branch of the R `Type = 1` quantile representation: if `p ∈ Set.Ioc 0 1` and
`(n : ℝ) * p = (k : ℝ)` (`k : ℕ`), then `empiricalQuantileTypeOne x p` equals the `(k - 1)`-th
zero-indexed order statistic `TauCeti.orderStatistic ⟨k - 1, _⟩ x`. -/
theorem empiricalQuantileTypeOne_of_mul_eq_natCast {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {p : ℝ} {k : ℕ} (hp : p ∈ Set.Ioc 0 1) (hk : (n : ℝ) * p = (k : ℝ)) :
    empiricalQuantileTypeOne x p =
      TauCeti.orderStatistic ⟨k - 1, by
        have := nat_pos_and_le_of_mul_eq_natCast hp hk
        omega⟩ x := by
  rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil x hp]
  congr 1
  ext
  simp [hk]

/-- Non-integer ceiling-to-floor identity: for `[NeZero n]`, `0 < p`, and `(n : ℝ) * p` not equal
to any natural number, `⌊(n : ℝ) * p + 1⌋₊ = ⌈(n : ℝ) * p⌉₊`. -/
theorem floor_mul_add_one_eq_ceil_of_not_exists_natCast {n : ℕ} [NeZero n] {p : ℝ}
    (hp : 0 < p) (hnot : ¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)) :
    ⌊(n : ℝ) * p + 1⌋₊ = ⌈(n : ℝ) * p⌉₊ := by
  set m := ⌈(n : ℝ) * p⌉₊
  have hm_pos : 0 < m := ceil_mul_pos (n := n) hp
  have hlt_np : ((m - 1 : ℕ) : ℝ) < (n : ℝ) * p := by
    by_contra! hle
    have hm_le : m ≤ m - 1 := Nat.ceil_le.mpr hle
    omega
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    have h1 : 1 ≤ m := hm_pos
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
  have hm_le_floor : m ≤ ⌊(n : ℝ) * p + 1⌋₊ :=
    Nat.le_floor (by linarith)
  have hnp_lt : (n : ℝ) * p < (m : ℝ) := by
    refine lt_of_le_of_ne (Nat.le_ceil _) fun heq ↦ hnot ⟨m, heq⟩
  have hpos_add : 0 ≤ (n : ℝ) * p + 1 := by
    linarith [mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hp]
  have hfloor_lt : ⌊(n : ℝ) * p + 1⌋₊ < m + 1 :=
    (Nat.floor_lt hpos_add).mpr (by push_cast; linarith)
  omega

/-- Index bounds for the non-integer branch of the R `Type = 1` formula: if `p ∈ Set.Ioc 0 1` and
`¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)`, then `0 < ⌊(n : ℝ) * p + 1⌋₊` and `⌊(n : ℝ) * p + 1⌋₊ ≤ n`. -/
theorem floor_mul_add_one_pos_and_le_of_not_exists_natCast {n : ℕ} [NeZero n] {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hnot : ¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)) :
    0 < ⌊(n : ℝ) * p + 1⌋₊ ∧ ⌊(n : ℝ) * p + 1⌋₊ ≤ n := by
  rw [floor_mul_add_one_eq_ceil_of_not_exists_natCast hp.1 hnot]
  exact ⟨ceil_mul_pos hp.1, ceil_mul_le hp.2⟩

/-- Non-integer branch of the R `Type = 1` quantile representation: if `p ∈ Set.Ioc 0 1` and
`¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)`, then `empiricalQuantileTypeOne x p` equals the
`(⌊n * p + 1⌋₊ - 1)`-th zero-indexed order statistic
`TauCeti.orderStatistic ⟨⌊(n : ℝ) * p + 1⌋₊ - 1, _⟩ x`. -/
theorem empiricalQuantileTypeOne_of_not_exists_natCast {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (hnot : ¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)) :
    empiricalQuantileTypeOne x p =
      TauCeti.orderStatistic ⟨⌊(n : ℝ) * p + 1⌋₊ - 1, by
        have := floor_mul_add_one_pos_and_le_of_not_exists_natCast hp hnot
        omega⟩ x := by
  rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil x hp]
  congr 1
  ext
  simp [floor_mul_add_one_eq_ceil_of_not_exists_natCast hp.1 hnot]

/-! ### Regularity, Measurability, and Positive Affine Equivariance -/

/-- `empiricalQuantileTypeOne x` is monotone non-decreasing on the closed unit interval `[0, 1]`. -/
theorem monotoneOn_empiricalQuantileTypeOne {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    MonotoneOn (empiricalQuantileTypeOne x) (Set.Icc 0 1) := by
  rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ hpq
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · exact le_rfl
    · rw [empiricalQuantileTypeOne_zero,
        empiricalQuantileTypeOne_eq_orderStatistic_ceil x ⟨hq_pos, hq1⟩]
      exact monotone_orderStatistic x (Fin.zero_le _)
  · have hq_pos : 0 < q := hp_pos.trans_le hpq
    rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil x ⟨hp_pos, hp1⟩,
      empiricalQuantileTypeOne_eq_orderStatistic_ceil x ⟨hq_pos, hq1⟩]
    refine monotone_orderStatistic x (Fin.mk_le_mk.mpr ?_)
    have hceil : ⌈(n : ℝ) * p⌉₊ ≤ ⌈(n : ℝ) * q⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg n))
    omega

/-- `empiricalQuantileTypeOne x` is left-continuous at every level `p ∈ Set.Ioc 0 1`. -/
theorem continuousWithinAt_Iio_empiricalQuantileTypeOne {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    ContinuousWithinAt (empiricalQuantileTypeOne x) (Set.Iio p) p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set m := ⌈(n : ℝ) * p⌉₊
  have hm_pos : 0 < m := ceil_mul_pos (n := n) hp.1
  have hm_le : m ≤ n := ceil_mul_le (n := n) hp.2
  have hlt_np : ((m - 1 : ℕ) : ℝ) < (n : ℝ) * p := by
    by_contra! hle
    have : m ≤ m - 1 := Nat.ceil_le.mpr hle
    omega
  have hlow : ((m - 1 : ℕ) : ℝ) / (n : ℝ) < p := (div_lt_iff₀' hn_pos).mpr hlt_np
  have hhigh : p ≤ (((m - 1) + 1 : ℕ) : ℝ) / (n : ℝ) := by
    have hm_sub : m - 1 + 1 = m := by omega
    rw [hm_sub, le_div_iff₀' hn_pos]
    exact Nat.le_ceil _
  let idx : Fin n := ⟨m - 1, by omega⟩
  have hp_val : empiricalQuantileTypeOne x p = TauCeti.orderStatistic idx x :=
    empiricalQuantileTypeOne_of_mem_step x idx ⟨hlow, hhigh⟩
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ hp_val
  filter_upwards [Ioo_mem_nhdsLT hlow] with q hq
  exact empiricalQuantileTypeOne_of_mem_step x idx ⟨hq.1, hq.2.le.trans hhigh⟩

/-- For every fixed level `p ∈ ℝ`, the Type-1 empirical quantile map
`x ↦ empiricalQuantileTypeOne x p` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_empiricalQuantileTypeOne {n : ℕ} [NeZero n] (p : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalQuantileTypeOne x p) := by
  rcases le_or_gt p 0 with hp0 | hp0
  · simp_rw [empiricalQuantileTypeOne_of_nonpos _ hp0]
    exact TauCeti.measurable_orderStatistic 0
  · rcases le_or_gt p 1 with hp1 | hp1
    · simp_rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil _ ⟨hp0, hp1⟩]
      exact TauCeti.measurable_orderStatistic _
    · simp_rw [empiricalQuantileTypeOne_of_one_lt _ hp1]
      exact measurable_const

/-- Positive affine equivariance of `empiricalQuantileTypeOne` on `p ∈ Set.Icc 0 1`: shifting by
`m ∈ ℝ` and scaling by `σ > 0` maps sample quantiles to `m + σ * empiricalQuantileTypeOne x p`. -/
theorem empiricalQuantileTypeOne_add_mul {n : ℕ} [NeZero n] (x : Fin n → ℝ) (m : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    empiricalQuantileTypeOne (fun j ↦ m + σ * x j) p =
      m + σ * empiricalQuantileTypeOne x p := by
  let f : ℝ → ℝ := fun z ↦ m + σ * z
  have hf_mono : Monotone f := fun _ _ hab ↦ by
    dsimp only [f]
    linarith [mul_le_mul_of_nonneg_left hab hσ.le]
  have hcomp (k : Fin n) :
      TauCeti.orderStatistic k (fun j ↦ m + σ * x j) = m + σ * TauCeti.orderStatistic k x :=
    TauCeti.orderStatistic_comp_of_monotone f hf_mono k x
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [empiricalQuantileTypeOne_zero, empiricalQuantileTypeOne_zero, hcomp]
  · rw [empiricalQuantileTypeOne_eq_orderStatistic_ceil _ ⟨hp0, hp.2⟩,
      empiricalQuantileTypeOne_eq_orderStatistic_ceil _ ⟨hp0, hp.2⟩, hcomp]

end EmpiricalQuantileTypeOne

/-! ### Localized Kolmogorov–Smirnov Quantile and Survival Convergence Bridges -/

section KolmogorovSmirnovBridges

/-- Localized Van der Vaart quantile convergence under Kolmogorov–Smirnov convergence: if `Q` is a
probability measure on `ℝ` with continuous cumulative distribution function `cdf Q` that is strictly
increasing on an open order-connected set `s` carrying full `Q`-mass (`∀ᵐ y ∂Q, y ∈ s`), and
`kolmogorovSmirnovDist (ν a) Q → 0` along `l`, then `(ν a).quantile u → Q.quantile u` along `l` for
every interior level `u ∈ Set.Ioo 0 1`. -/
theorem tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected)
    (hQs : ∀ᵐ y ∂Q, y ∈ s) (hmono : StrictMonoOn (cdf Q) s) {ν : ι → Measure ℝ}
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun a ↦ (ν a).quantile u) l (𝓝 (Q.quantile u)) := by
  set q := Q.quantile u
  have hq_mem : q ∈ s := hs_ord.quantile_mem hQs hu.1 hu.2
  have hcdf_q : cdf Q q = u := Q.cdf_quantile hQ_cont hu.1 hu.2
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp hs q hq_mem
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := min (ε / 2) (δ₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ₀_pos)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_lt_δ : r < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have hq_sub_mem : q - r ∈ s := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hq_add_mem : q + r ∈ s := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hlow_lt : cdf Q (q - r) < u :=
    hcdf_q ▸ hmono hq_sub_mem hq_mem (sub_lt_self q hr_pos)
  have hhigh_gt : u < cdf Q (q + r) :=
    hcdf_q ▸ hmono hq_mem hq_add_mem (lt_add_of_pos_right q hr_pos)
  let η := min (u - cdf Q (q - r)) (cdf Q (q + r) - u)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hlow_lt) (sub_pos.mpr hhigh_gt)
  filter_upwards [hks.eventually (gt_mem_nhds hη_pos)] with a ha
  have h_add : (ν a).quantile u ≤ q + r := by
    rw [Measure.quantile_le_iff _ hu.1 hu.2]
    have h1 := (abs_lt.mp ((abs_cdf_sub_le_kolmogorovSmirnovDist (ν a) Q (q + r)).trans_lt ha)).1
    linarith [min_le_right (u - cdf Q (q - r)) (cdf Q (q + r) - u)]
  have h_sub : q - r < (ν a).quantile u := by
    rw [Measure.lt_quantile_iff _ hu.1 hu.2]
    have h2 := (abs_lt.mp ((abs_cdf_sub_le_kolmogorovSmirnovDist (ν a) Q (q - r)).trans_lt ha)).2
    linarith [min_le_left (u - cdf Q (q - r)) (cdf Q (q + r) - u)]
  rw [Real.dist_eq]
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt hr_lt_ε

/-- Joint evaluation limit for cumulative distribution functions under Kolmogorov–Smirnov
convergence: if `cdf Q` is continuous, `kolmogorovSmirnovDist (ν a) Q → 0`, and `r a → r₀`, then
`cdf (ν a) (r a) → cdf Q r₀`. -/
theorem tendsto_cdf_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} (hQ_cont : Continuous (cdf Q))
    {ν : ι → Measure ℝ} (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a ↦ cdf (ν a) (r a)) l (𝓝 (cdf Q r₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hQ_lim : Tendsto (fun a ↦ |cdf Q (r a) - cdf Q r₀|) l (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ cdf Q (r a)) l (𝓝 (cdf Q r₀)) := (hQ_cont.tendsto r₀).comp hr
    simpa only [sub_self, abs_zero] using (hlim.sub (tendsto_const_nhds (x := cdf Q r₀))).abs
  have hsum : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q + |cdf Q (r a) - cdf Q r₀|)
      l (𝓝 0) := by
    simpa only [add_zero] using hks.add hQ_lim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hsum
  rw [Real.norm_eq_abs]
  linarith [abs_sub_le (cdf (ν a) (r a)) (cdf Q (r a)) (cdf Q r₀),
    abs_cdf_sub_le_kolmogorovSmirnovDist (ν a) Q (r a)]

/-- Survival probability convergence at a converging threshold under Kolmogorov–Smirnov
convergence: if `Q` and each `ν a` are probability measures on `ℝ`, `cdf Q` is continuous,
`kolmogorovSmirnovDist (ν a) Q → 0`, and `r a → r₀`, then
`(ν a).real (Set.Ioi (r a)) → Q.real (Set.Ioi r₀)`. -/
theorem tendsto_measureReal_Ioi_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a ↦ (ν a).real (Set.Ioi (r a))) l (𝓝 (Q.real (Set.Ioi r₀))) := by
  simp_rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact tendsto_const_nhds.sub (tendsto_cdf_of_tendsto_kolmogorovSmirnovDist hQ_cont hks hr)

/-- Strict lower-tail probability convergence at a converging threshold under Kolmogorov–Smirnov
convergence: if `Q` and each `ν a` are probability measures on `ℝ`, `cdf Q` is continuous,
`kolmogorovSmirnovDist (ν a) Q → 0`, and `r a → r₀`, then
`(ν a).real (Set.Iio (r a)) → Q.real (Set.Iio r₀)`. -/
theorem tendsto_measureReal_Iio_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a ↦ (ν a).real (Set.Iio (r a))) l (𝓝 (Q.real (Set.Iio r₀))) := by
  have hQ_sing : Q {r₀} = 0 := (Q.continuousAt_cdf_iff r₀).mp hQ_cont.continuousAt
  have hQ_Iio : Q.real (Set.Iio r₀) = cdf Q r₀ := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hQ_sing)]
  rw [hQ_Iio]
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hleft : Tendsto (fun δ : ℝ ↦ cdf Q (r₀ - δ)) (𝓝[>] 0) (𝓝 (cdf Q r₀)) := by
      have hsub : Continuous (fun δ : ℝ ↦ r₀ - δ) := continuous_const.sub continuous_id
      have h0 : Tendsto (fun δ : ℝ ↦ cdf Q (r₀ - δ)) (𝓝 0) (𝓝 (cdf Q (r₀ - 0))) :=
        (hQ_cont.comp hsub).tendsto 0
      rw [sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ_gt, hδ_pos⟩ :=
      ((hleft.eventually (Ioi_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have hlim_sub : Tendsto (fun a ↦ cdf (ν a) (r a - δ)) l (𝓝 (cdf Q (r₀ - δ))) :=
      tendsto_cdf_of_tendsto_kolmogorovSmirnovDist hQ_cont hks (hr.sub_const δ)
    filter_upwards [hlim_sub.eventually (Ioi_mem_nhds hδ_gt)] with a ha
    refine ha.trans_le ?_
    rw [cdf_eq_real]
    exact measureReal_mono (Set.Iic_subset_Iio.mpr (sub_lt_self (r a) hδ_pos))
  · have hlim : Tendsto (fun a ↦ cdf (ν a) (r a)) l (𝓝 (cdf Q r₀)) :=
      tendsto_cdf_of_tendsto_kolmogorovSmirnovDist hQ_cont hks hr
    filter_upwards [hlim.eventually (Iio_mem_nhds hb)] with a ha
    refine (measureReal_mono Set.Iio_subset_Iic_self).trans_lt ?_
    rwa [← cdf_eq_real]

end KolmogorovSmirnovBridges

end Papers.arxiv_2506_12743
