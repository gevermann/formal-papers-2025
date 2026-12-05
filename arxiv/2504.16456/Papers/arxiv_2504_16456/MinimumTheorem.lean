module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Morales, "A measure-theoretic
   expansion exponent", arXiv:2504.16456, https://arxiv.org/abs/2504.16456. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16456.ExpansionExponent

/-!
# Minimum Theorem for the Measure-Theoretic Expansion Exponent

This module establishes the variational minimum theorem connecting Schreiber's metric expansion
exponent $E(T)$ (`expansionExponent`) with the measure-theoretic expansion exponents
$E_{\mu}(T)$ (`expansionExponentMeasure`) over probability measures on a pseudometric
measurable space:

- `expansionExponentMeasure_sum_le`: for any indexed family of measures $\mu_j$ and
  nonzero weights $w_j \in [0, \infty]$, $E_{\sum_j w_j \mu_j}(T) \le E_{\mu_i}(T)$ for all $i$.
- `expansionExponent_eq_iInf_measure`: $E(T)$ equals the infimum of $E_{\mu}(T)$ over
  all probability measures $\mu$.
- `theorem_A`: on a nonempty space, the infimum is attained by a probability measure
  $\mu$ satisfying $E(T) = E_{\mu}(T)$ and $E(T) \le E_{\nu}(T)$ for every probability measure
  $\nu$.
- `corollary_1`: $T$ expands small distances (`ExpandsSmallDistances`) if and
  only if every probability measure has strictly positive expansion exponent.

## Main declarations

- `Papers.arxiv_2504_16456.expansionExponentMeasure_sum_le`
- `Papers.arxiv_2504_16456.expansionExponent_eq_iInf_measure`
- `Papers.arxiv_2504_16456.theorem_A`
- `Papers.arxiv_2504_16456.corollary_1`

## Source correspondence

- `main.tex` (`arXiv:2504.16456`):
  - Section 2 (lines 395–408): `expansionExponentMeasure_sum_le`.
  - Section 2 (`\eqref{chugu}`, lines 338–394): `expansionExponent_eq_iInf_measure`.
  - Section 1 (`\label{white}`, `\eqref{chugule}`, lines 202–210; proof lines 409–423):
    `theorem_A`.
  - Section 1 (lines 220–222): `corollary_1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_16456

open MeasureTheory
open scoped ENNReal

section MinimumTheorem

private lemma isProbabilityMeasure_sum_half_pow {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (hμ : ∀ i : ℕ, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (Measure.sum fun i : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • μ i) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have huniv : ∀ i : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • μ i) Set.univ = (2 : ℝ≥0∞)⁻¹ ^ (i + 1) :=
    fun i ↦ by rw [smul_apply, smul_eq_mul, (hμ i).measure_univ, mul_one]
  simp_rw [huniv, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Convex-sum upper bound for the measure-theoretic expansion exponent: for any indexed family
of measures $\mu_j$ and nonzero weights $w_j \in [0, \infty]$,
$E_{\sum_j w_j \mu_j}(T) \le E_{\mu_i}(T)$ for every index $i$. -/
theorem expansionExponentMeasure_sum_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {ι : Type*} (T : X → X) (μ : ι → Measure X) {w : ι → ℝ≥0∞}
    (hw : ∀ i : ι, w i ≠ 0) (i : ι) :
    expansionExponentMeasure T (Measure.sum fun j ↦ w j • μ j) ≤
      expansionExponentMeasure T (μ i) := by
  rw [expansionExponentMeasure_le_iff]
  rintro lam ⟨ε, hε, hexp⟩
  refine le_expansionExponentMeasure hε fun x ↦ ?_
  have hle : w i • μ i ≤ Measure.sum fun j ↦ w j • μ j := Measure.le_sum (fun j ↦ w j • μ j) i
  have hzero : (w i • μ i)
      {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_iff'.mp hle _).trans_eq (hexp x))
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hzero
  exact hzero.resolve_left (hw i)

/-- Infimum characterization of the expansion exponent: for any self-map $T : X \to X$ on a
pseudometric measurable space, $E(T)$ equals the infimum of $E_{\mu}(T)$ over all probability
measures $\mu$ on $X$. -/
theorem expansionExponent_eq_iInf_measure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (T : X → X) :
    expansionExponent T =
      ⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ), expansionExponentMeasure T μ := by
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun _ ↦
    expansionExponent_le_expansionExponentMeasure T μ) ?_
  by_contra! hlt
  obtain ⟨lam, hgt_exp, hlt_iInf⟩ := EReal.exists_between_coe_real hlt
  have hnot : ∀ i : ℕ, ∃ x y : X,
      dist x y < 1 / ((i : ℝ) + 1) ∧ dist (T x) (T y) < Real.exp lam * dist x y := by
    intro i
    by_contra! hall
    exact hgt_exp.not_ge (le_expansionExponent (ε := 1 / ((i : ℝ) + 1)) (by positivity) hall)
  choose x y hxy using hnot
  let μStar : Measure X :=
    Measure.sum fun i : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • Measure.dirac (y i)
  have hprob : IsProbabilityMeasure μStar :=
    isProbabilityMeasure_sum_half_pow _ fun i ↦ Measure.dirac.isProbabilityMeasure
  have hlt_star : (lam : EReal) < expansionExponentMeasure T μStar :=
    lt_of_lt_of_le hlt_iInf (iInf_le_of_le μStar (iInf_le _ hprob))
  obtain ⟨lam', hlam', ε, hε, hzero⟩ := lt_expansionExponentMeasure_iff.mp hlt_star
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hy_mem : y j ∈
      {z ∈ Metric.ball (x j) ε | dist (T (x j)) (T z) < Real.exp lam' * dist (x j) z} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm]
      exact (hxy j).1.trans hj
    · have hlam_lt : lam < lam' := EReal.coe_lt_coe_iff.mp hlam'
      have hexp_le : Real.exp lam * dist (x j) (y j) ≤ Real.exp lam' * dist (x j) (y j) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlam_lt.le) dist_nonneg
      exact (hxy j).2.trans_le hexp_le
  have hle : ((2 : ℝ≥0∞)⁻¹ ^ (j + 1)) • Measure.dirac (y j) ≤ μStar :=
    Measure.le_sum (fun i : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • Measure.dirac (y i)) j
  have hle_eval :=
    (Measure.le_iff'.mp hle
      {z ∈ Metric.ball (x j) ε | dist (T (x j)) (T z) < Real.exp lam' * dist (x j) z}).trans_eq
      (hzero (x j))
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hy_mem, mul_one, le_zero_iff] at hle_eval
  exact pow_ne_zero (j + 1) (ENNReal.inv_ne_zero.mpr (by simp)) hle_eval

private lemma exists_prob_measure_lt_seq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (T : X → X) {f : ℕ → EReal}
    (hf : ∀ i : ℕ, expansionExponent T < f i) :
    ∃ (μ : Measure X), IsProbabilityMeasure μ ∧
      ∀ i : ℕ, expansionExponentMeasure T μ < f i := by
  have hex : ∀ i : ℕ, ∃ (ν : Measure X), IsProbabilityMeasure ν ∧
      expansionExponentMeasure T ν < f i := fun i ↦ by
    have hiInf : (⨅ (ν : Measure X) (_ : IsProbabilityMeasure ν),
        expansionExponentMeasure T ν) < f i := by
      rw [← expansionExponent_eq_iInf_measure]
      exact hf i
    simpa only [iInf_lt_iff, exists_prop] using hiInf
  choose ν hprob hlt using hex
  refine ⟨Measure.sum fun i : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • ν i,
    isProbabilityMeasure_sum_half_pow ν hprob, fun i ↦ ?_⟩
  exact (expansionExponentMeasure_sum_le T ν
    (fun j ↦ pow_ne_zero (j + 1) (ENNReal.inv_ne_zero.mpr (by simp))) i).trans_lt (hlt i)

/-- Minimum theorem for the expansion exponent: for any self-map $T : X \to X$ on a nonempty
pseudometric measurable space, there exists a probability measure $\mu$ on $X$ attaining
$E(T) = E_{\mu}(T)$ and $E(T) \le E_{\nu}(T)$ for every probability measure $\nu$ on $X$. -/
theorem theorem_A {X : Type*} [PseudoMetricSpace X] [Nonempty X] [MeasurableSpace X]
    (T : X → X) :
    ∃ (μ : Measure X), IsProbabilityMeasure μ ∧
      expansionExponent T = expansionExponentMeasure T μ ∧
      ∀ (ν : Measure X), IsProbabilityMeasure ν →
        expansionExponent T ≤ expansionExponentMeasure T ν := by
  have hle_all : ∀ (ν : Measure X), IsProbabilityMeasure ν →
      expansionExponent T ≤ expansionExponentMeasure T ν :=
    fun ν _ ↦ expansionExponent_le_expansionExponentMeasure T ν
  by_cases htop : expansionExponent T = ⊤
  · refine ⟨Measure.dirac (Classical.arbitrary X), Measure.dirac.isProbabilityMeasure, ?_, hle_all⟩
    exact le_antisymm (hle_all _ Measure.dirac.isProbabilityMeasure) (htop ▸ le_top)
  by_cases hbot : expansionExponent T = ⊥
  · obtain ⟨μ, hprob, hlt⟩ := exists_prob_measure_lt_seq T (f := fun i : ℕ ↦ (-(i : ℝ) : EReal))
      fun i ↦ by rw [hbot]; exact EReal.bot_lt_coe _
    refine ⟨μ, hprob, ?_, hle_all⟩
    rw [hbot]
    refine ((EReal.eq_bot_iff_forall_lt _).mpr fun y ↦ ?_).symm
    obtain ⟨i, hi⟩ := exists_nat_gt (-y)
    exact (hlt i).trans (EReal.coe_lt_coe_iff.mpr (neg_lt.mp hi))
  · have hex_coe : ((expansionExponent T).toReal : EReal) = expansionExponent T :=
      EReal.coe_toReal htop hbot
    set e : ℝ := (expansionExponent T).toReal
    obtain ⟨μ, hprob, hlt⟩ := exists_prob_measure_lt_seq T
      (f := fun i : ℕ ↦ ((e + 1 / ((i : ℝ) + 1) : ℝ) : EReal)) fun i ↦ by
        rw [← hex_coe]
        exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right e (by positivity))
    refine ⟨μ, hprob, le_antisymm (hle_all μ hprob) ?_, hle_all⟩
    by_contra! hgt
    rw [← hex_coe] at hgt
    obtain ⟨r, her, hr⟩ := EReal.exists_between_coe_real hgt
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp her))
    have hlt_r : expansionExponentMeasure T μ < (r : EReal) :=
      (hlt i).trans (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (hlt_r.trans hr).false

/-- A self-map $T : X \to X$ on a pseudometric measurable space expands small distances if and only
if every probability measure $\mu$ on $X$ has strictly positive expansion exponent
$0 < E_{\mu}(T)$. -/
theorem corollary_1 {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (T : X → X) :
    ExpandsSmallDistances T ↔
      ∀ (μ : Measure X), IsProbabilityMeasure μ → 0 < expansionExponentMeasure T μ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · constructor
    · intro _ μ _
      exact False.elim (not_nonempty_iff.mpr hX (nonempty_of_isProbabilityMeasure μ))
    · intro _
      exact expandsSmallDistances_iff.mpr ⟨2, one_lt_two, 1, one_pos, fun x ↦ IsEmpty.elim hX x⟩
  · obtain ⟨μ, hμ, h_eq, h_le⟩ := theorem_A T
    rw [expandsSmallDistances_iff_zero_lt_expansionExponent]
    exact ⟨fun hpos ν hν ↦ hpos.trans_le (h_le ν hν), fun hpos ↦ h_eq ▸ hpos μ hμ⟩

end MinimumTheorem

end Papers.arxiv_2504_16456
