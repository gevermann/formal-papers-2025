module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.Model

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Mean-and-Range Ambiguity Set Analysis

Formalizes the closed-form extremal tail probabilities, best-case conditional tail expectation,
and worst-case competitive ratio for the mean-and-upper-bound ambiguity set `meanRangeSet μ β`
consisting of probability distributions on `[0, β]` with mean `μ`, together with the direct
first-principles derivation of the worst-case competitive ratio and verification of its
decomposition into the three extremal functionals.

## Main declarations

- `meanRangeTwoPoint`, `meanRangeTwoPoint_mem`: extremal two-point distribution supported on
  `{q, β}` with mean `μ`.
- `infTail_meanRange`, `infTail_meanRange_eq_max`: worst-case tail probability over
  `meanRangeSet μ β`.
- `supTail_meanRange`: best-case tail probability over `meanRangeSet μ β`.
- `supCondExp_meanRange`: best-case conditional tail expectation over `meanRangeSet μ β`.
- `infCompRatio_meanRange`: first-principles worst-case competitive ratio over `meanRangeSet μ β`.
- `infCompRatio_meanRange_eq_decomposition`: verification of the competitive ratio decomposition
  identity on `meanRangeSet μ β`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `mainthr1`
  (equations `WCTP`, `P_2`, `BCCE`, `CRKM`, and the first-principles derivation ending at `CRMR`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set Filter

/-! ### Extremal Distributions in `meanRangeSet μ β` -/

/-- Two-point distribution supported on `{q, β}` with mean `μ`, placing weight `(β - μ) / (β - q)`
at `q` and weight `(μ - q) / (β - q)` at `β`. -/
noncomputable def meanRangeTwoPoint (μ β q : ℝ) : Measure ℝ :=
  twoPointMeasure q β ((β - μ) / (β - q)) ((μ - q) / (β - q))

/-- Definitional unfolding lemma for `meanRangeTwoPoint`. -/
lemma meanRangeTwoPoint_def (μ β q : ℝ) :
    meanRangeTwoPoint μ β q = twoPointMeasure q β ((β - μ) / (β - q)) ((μ - q) / (β - q)) := by
  rfl

/-- The Dirac point mass at `μ` belongs to `meanRangeSet μ β` whenever `0 ≤ μ ≤ β`. -/
theorem dirac_mem_meanRangeSet {μ β : ℝ} (hμ0 : 0 ≤ μ) (hμβ : μ ≤ β) :
    Measure.dirac μ ∈ meanRangeSet μ β := by
  rw [mem_meanRangeSet_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hμ0, hμβ]
  · simp

/-- The mean-range ambiguity set `meanRangeSet μ β` is nonempty whenever `0 ≤ μ ≤ β`. -/
theorem meanRangeSet_nonempty {μ β : ℝ} (hμ0 : 0 ≤ μ) (hμβ : μ ≤ β) :
    (meanRangeSet μ β).Nonempty :=
  ⟨Measure.dirac μ, dirac_mem_meanRangeSet hμ0 hμβ⟩

/-- For `0 ≤ q ≤ μ < β`, the two-point distribution `meanRangeTwoPoint μ β q` lies in
`meanRangeSet μ β`. -/
theorem meanRangeTwoPoint_mem {μ β q : ℝ} (hq0 : 0 ≤ q) (hqμ : q ≤ μ) (hμβ : μ < β) :
    meanRangeTwoPoint μ β q ∈ meanRangeSet μ β := by
  have hqβ : 0 < β - q := sub_pos.mpr (lt_of_le_of_lt hqμ hμβ)
  have hwx : 0 ≤ (β - μ) / (β - q) := div_nonneg (sub_nonneg.mpr hμβ.le) hqβ.le
  have hwy : 0 ≤ (μ - q) / (β - q) := div_nonneg (sub_nonneg.mpr hqμ) hqβ.le
  have hsum : (β - μ) / (β - q) + (μ - q) / (β - q) = 1 := by
    have hne : β - q ≠ 0 := hqβ.ne'
    field_simp
    ring
  rw [mem_meanRangeSet_iff, meanRangeTwoPoint_def]
  refine ⟨isProbabilityMeasure_twoPointMeasure hwx hwy hsum, ?_, ?_⟩
  · exact twoPointMeasure_compl_Icc_eq_zero ⟨hq0, (hqμ.trans_lt hμβ).le⟩
      ⟨hq0.trans (hqμ.trans_lt hμβ).le, le_rfl⟩
  · rw [integral_twoPointMeasure hwx hwy]
    have hne : β - q ≠ 0 := hqβ.ne'
    field_simp
    ring

/-- Tail probability `P(X ≥ p)` of `meanRangeTwoPoint μ β q` for `q < p ≤ β`. -/
theorem meanRangeTwoPoint_real_Ici {μ β q p : ℝ} (hqμ : q ≤ μ) (hμβ : μ < β)
    (hqp : q < p) (hpβ : p ≤ β) :
    (meanRangeTwoPoint μ β q).real (Ici p) = (μ - q) / (β - q) := by
  have hqβ : 0 < β - q := sub_pos.mpr (lt_of_le_of_lt hqμ hμβ)
  have hwx : 0 ≤ (β - μ) / (β - q) := div_nonneg (sub_nonneg.mpr hμβ.le) hqβ.le
  have hwy : 0 ≤ (μ - q) / (β - q) := div_nonneg (sub_nonneg.mpr hqμ) hqβ.le
  rw [meanRangeTwoPoint_def, twoPointMeasure_real_Ici hwx hwy]
  simp [not_le.mpr hqp, hpβ]

/-- Expected revenue at price `p` under `meanRangeTwoPoint μ β q` for `q < p ≤ β`. -/
theorem rev_meanRangeTwoPoint {μ β q p : ℝ} (hqμ : q ≤ μ) (hμβ : μ < β)
    (hqp : q < p) (hpβ : p ≤ β) :
    rev p (meanRangeTwoPoint μ β q) = p * ((μ - q) / (β - q)) := by
  rw [rev_def, meanRangeTwoPoint_real_Ici hqμ hμβ hqp hpβ]

/-- Optimal full-information revenue of `meanRangeTwoPoint μ β q` for `0 ≤ q ≤ μ < β`. -/
theorem optRev_meanRangeTwoPoint {μ β q : ℝ} (hq0 : 0 ≤ q) (hqμ : q ≤ μ) (hμβ : μ < β) :
    optRev (meanRangeTwoPoint μ β q) = max q (β * ((μ - q) / (β - q))) := by
  have hqβ : 0 < β - q := sub_pos.mpr (lt_of_le_of_lt hqμ hμβ)
  have hwx : 0 ≤ (β - μ) / (β - q) := div_nonneg (sub_nonneg.mpr hμβ.le) hqβ.le
  have hwy : 0 ≤ (μ - q) / (β - q) := div_nonneg (sub_nonneg.mpr hqμ) hqβ.le
  have hsum : (β - μ) / (β - q) + (μ - q) / (β - q) = 1 := by
    have hne : β - q ≠ 0 := hqβ.ne'
    field_simp
    ring
  rw [meanRangeTwoPoint_def, optRev_twoPointMeasure hq0 (lt_of_le_of_lt hqμ hμβ) hwx hwy,
    hsum, mul_one]

/-- Conditional tail expectation of `meanRangeTwoPoint μ β q` given `X ≥ p` equals `β` for
`q < p ≤ β` and `q < μ < β`. -/
theorem condExpTail_meanRangeTwoPoint {μ β q p : ℝ} (hqμ : q < μ) (hμβ : μ < β)
    (hqp : q < p) (hpβ : p ≤ β) :
    condExpTail p (meanRangeTwoPoint μ β q) = β := by
  have hqβ : 0 < β - q := sub_pos.mpr (hqμ.trans hμβ)
  have hwx : 0 ≤ (β - μ) / (β - q) := div_nonneg (sub_nonneg.mpr hμβ.le) hqβ.le
  have hwy : 0 < (μ - q) / (β - q) := div_pos (sub_pos.mpr hqμ) hqβ
  rw [meanRangeTwoPoint_def]
  exact condExpTail_twoPointMeasure_hi hwx hwy hqp hpβ

private lemma div_max_eq_min_div {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a / max b c = min (a / b) (a / c) := by
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, min_eq_right (div_le_div_of_nonneg_left ha hb hbc)]
  · rw [max_eq_left hcb, min_eq_left (div_le_div_of_nonneg_left ha hc hcb)]

/-- Competitive ratio at price `p` under `meanRangeTwoPoint μ β q` for `0 < q < p ≤ β` and
`q < μ < β`. -/
theorem compRatio_meanRangeTwoPoint {μ β q p : ℝ} (hq0 : 0 < q) (hqp : q < p) (hpβ : p ≤ β)
    (hqμ : q < μ) (hμβ : μ < β) :
    compRatio p (meanRangeTwoPoint μ β q) = min ((p / q) * ((μ - q) / (β - q))) (p / β) := by
  have hqβ : 0 < β - q := sub_pos.mpr (hqμ.trans hμβ)
  have hw : 0 < (μ - q) / (β - q) := div_pos (sub_pos.mpr hqμ) hqβ
  have hβ : 0 < β := hq0.trans (hqμ.trans hμβ)
  have hp0 : 0 < p := hq0.trans hqp
  rw [compRatio_def, rev_meanRangeTwoPoint hqμ.le hμβ hqp hpβ,
    optRev_meanRangeTwoPoint hq0.le hqμ.le hμβ,
    div_max_eq_min_div (mul_nonneg hp0.le hw.le) hq0 (mul_pos hβ hw)]
  rw [mul_div_right_comm, mul_div_mul_right p β hw.ne']

/-! ### Extremal Tail Probabilities and Conditional Expectation -/

/-- Markov lower bound on the tail probability: every `P ∈ meanRangeSet μ β` satisfies
`(μ - p) / (β - p) ≤ P(X ≥ p)` whenever `p < β`. -/
theorem meanRange_tail_lower_bound {μ β p : ℝ} {P : Measure ℝ}
    (hP : P ∈ meanRangeSet μ β) (hpβ : p < β) :
    (μ - p) / (β - p) ≤ P.real (Ici p) := by
  rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, hmean⟩
  have hβp : 0 < β - p := sub_pos.mpr hpβ
  have hdual :
      -p / (β - p) + (1 / (β - p)) * (∫ x, x ∂P) + 0 * (∫ x, (0 : ℝ) ∂P) ≤ P.real (Ioi p) := by
    refine dual_le_measureReal_Ioi (φ := fun _ ↦ (0 : ℝ)) hsupp (integrable_const 0) ?_
    intro x hx
    simp only [mul_zero, add_zero]
    have hrew : -p / (β - p) + 1 / (β - p) * x = (x - p) / (β - p) := by
      have hne : β - p ≠ 0 := hβp.ne'
      field_simp
      ring
    rw [hrew]
    split_ifs with hpx
    · exact (div_le_one hβp).mpr (sub_le_sub_right hx.2 p)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hpx)) hβp.le
  rw [hmean, zero_mul, add_zero] at hdual
  have hlhs : -p / (β - p) + 1 / (β - p) * μ = (μ - p) / (β - p) := by
    have hne : β - p ≠ 0 := hβp.ne'
    field_simp
    ring
  rw [hlhs] at hdual
  exact hdual.trans (measureReal_mono Ioi_subset_Ici_self)

/-- Worst-case tail probability over `meanRangeSet μ β` for `0 < μ < β` and `p ∈ (0, β]`. -/
theorem infTail_meanRange {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hp : p ∈ Ioc 0 β) :
    infTail (meanRangeSet μ β) p = if p ≤ μ then (μ - p) / (β - p) else 0 := by
  rw [infTail_def]
  have hne : ((fun P : Measure ℝ ↦ P.real (Ici p)) '' meanRangeSet μ β).Nonempty :=
    (meanRangeSet_nonempty hμ.le hμβ.le).image _
  have hbdd : BddBelow ((fun P : Measure ℝ ↦ P.real (Ici p)) '' meanRangeSet μ β) :=
    ⟨0, by rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg⟩
  split_ifs with hpμ
  · have hpβ : p < β := lt_of_le_of_lt hpμ hμβ
    apply le_antisymm
    · have hcont : ContinuousAt (fun q : ℝ ↦ (μ - q) / (β - q)) p :=
        (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hpβ.ne')
      have hev : ∀ᶠ q in nhdsWithin p (Iio p),
          sInf ((fun P : Measure ℝ ↦ P.real (Ici p)) '' meanRangeSet μ β) ≤
            (μ - q) / (β - q) := by
        refine eventually_of_mem (Ioo_mem_nhdsLT hp.1) fun q hq ↦ ?_
        have hmem : meanRangeTwoPoint μ β q ∈ meanRangeSet μ β :=
          meanRangeTwoPoint_mem hq.1.le (hq.2.le.trans hpμ) hμβ
        have htail : (meanRangeTwoPoint μ β q).real (Ici p) = (μ - q) / (β - q) :=
          meanRangeTwoPoint_real_Ici (hq.2.le.trans hpμ) hμβ hq.2 hp.2
        exact htail ▸ csInf_le hbdd ⟨meanRangeTwoPoint μ β q, hmem, rfl⟩
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    · refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      exact meanRange_tail_lower_bound hP hpβ
  · apply le_antisymm
    · have hmem : Measure.dirac μ ∈ meanRangeSet μ β := dirac_mem_meanRangeSet hμ.le hμβ.le
      have hdir : (Measure.dirac μ).real (Ici p) = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
        simp [hpμ]
      exact hdir ▸ csInf_le hbdd ⟨Measure.dirac μ, hmem, rfl⟩
    · refine le_csInf hne ?_
      rintro _ ⟨P, _, rfl⟩
      exact measureReal_nonneg

/-- Corollary: for `p ∈ (0, β)`, the worst-case tail probability over `meanRangeSet μ β` equals
`max ((μ - p) / (β - p)) 0`. -/
theorem infTail_meanRange_eq_max {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hp : p ∈ Ioo 0 β) :
    infTail (meanRangeSet μ β) p = max ((μ - p) / (β - p)) 0 := by
  rw [infTail_meanRange hμ hμβ ⟨hp.1, hp.2.le⟩]
  have hβp : 0 < β - p := sub_pos.mpr hp.2
  split_ifs with hpμ
  · exact (max_eq_left (div_nonneg (sub_nonneg.mpr hpμ) hβp.le)).symm
  · exact (max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge hpμ)) hβp.le)).symm

/-- Best-case tail probability over `meanRangeSet μ β` for `0 < μ < β` and `p ∈ (0, β]`. -/
theorem supTail_meanRange {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hp : p ∈ Ioc 0 β) :
    supTail (meanRangeSet μ β) p = min (μ / p) 1 := by
  rw [supTail_def]
  have hne : ((fun P : Measure ℝ ↦ P.real (Ici p)) '' meanRangeSet μ β).Nonempty :=
    (meanRangeSet_nonempty hμ.le hμβ.le).image _
  have hbdd : BddAbove ((fun P : Measure ℝ ↦ P.real (Ici p)) '' meanRangeSet μ β) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, _, _⟩
    exact measureReal_Ici_le_one P p
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨P, hP, rfl⟩
    rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, hmean⟩
    refine le_min ?_ (measureReal_Ici_le_one P p)
    rw [le_div_iff₀' hp.1]
    have hrev : rev p P ≤ μ := hmean ▸ rev_le_mean hsupp
    simpa [rev_def] using hrev
  · by_cases hpμ : p ≤ μ
    · refine (min_le_right _ _).trans ?_
      have hmem : Measure.dirac μ ∈ meanRangeSet μ β := dirac_mem_meanRangeSet hμ.le hμβ.le
      have hdir : (Measure.dirac μ).real (Ici p) = 1 := by
        rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
        simp [hpμ]
      exact hdir ▸ le_csSup hbdd ⟨Measure.dirac μ, hmem, rfl⟩
    · refine (min_le_left _ _).trans ?_
      have hμp : μ < p := lt_of_not_ge hpμ
      have hwy : 0 ≤ μ / p := div_nonneg hμ.le hp.1.le
      have hwx : 0 ≤ 1 - μ / p := sub_nonneg.mpr ((div_le_one hp.1).mpr hμp.le)
      have hsum : (1 - μ / p) + μ / p = 1 := sub_add_cancel 1 (μ / p)
      let Q : Measure ℝ := twoPointMeasure 0 p (1 - μ / p) (μ / p)
      have hQmem : Q ∈ meanRangeSet μ β := by
        rw [mem_meanRangeSet_iff]
        refine ⟨isProbabilityMeasure_twoPointMeasure hwx hwy hsum, ?_, ?_⟩
        · exact twoPointMeasure_compl_Icc_eq_zero ⟨le_rfl, (hμ.trans hμβ).le⟩ ⟨hp.1.le, hp.2⟩
        · rw [integral_twoPointMeasure hwx hwy]
          simp [div_mul_cancel₀ μ hp.1.ne']
      have hQtail : Q.real (Ici p) = μ / p := by
        rw [twoPointMeasure_real_Ici hwx hwy]
        simp [not_le.mpr hp.1]
      exact hQtail ▸ le_csSup hbdd ⟨Q, hQmem, rfl⟩

/-- Best-case conditional tail expectation over `meanRangeSet μ β` equals `β` for `0 < μ < β`
and `p ∈ (0, β]`. -/
theorem supCondExp_meanRange {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hp : p ∈ Ioc 0 β) :
    supCondExp (meanRangeSet μ β) p = β := by
  rw [supCondExp_def]
  let Q : Measure ℝ := meanRangeTwoPoint μ β 0
  have hQmem : Q ∈ meanRangeSet μ β := meanRangeTwoPoint_mem le_rfl hμ.le hμβ
  have hQtail : Q.real (Ici p) = μ / β := by
    simpa [Q] using meanRangeTwoPoint_real_Ici hμ.le hμβ hp.1 hp.2
  have hQpos : 0 < Q.real (Ici p) := by
    rw [hQtail]
    exact div_pos hμ (hμ.trans hμβ)
  have hQcond : condExpTail p Q = β := condExpTail_meanRangeTwoPoint hμ hμβ hp.1 hp.2
  have hQset : Q ∈ {P ∈ meanRangeSet μ β | 0 < P.real (Ici p)} := ⟨hQmem, hQpos⟩
  have hbdd : BddAbove ((fun P : Measure ℝ ↦ condExpTail p P) ''
      {P ∈ meanRangeSet μ β | 0 < P.real (Ici p)}) := by
    refine ⟨β, ?_⟩
    rintro _ ⟨P, ⟨hP, hPpos⟩, rfl⟩
    rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, _⟩
    exact condExpTail_le_beta hsupp hPpos
  apply le_antisymm
  · refine csSup_le ⟨condExpTail p Q, Q, hQset, rfl⟩ ?_
    rintro _ ⟨P, ⟨hP, hPpos⟩, rfl⟩
    rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, _⟩
    exact condExpTail_le_beta hsupp hPpos
  · exact hQcond.symm.trans_le (le_csSup hbdd ⟨Q, hQset, rfl⟩)

/-! ### Worst-Case Competitive Ratio and Decomposition Verification -/

/-- First-principles lower bound on `compRatio p P` for every `P ∈ meanRangeSet μ β` when
`0 < p ≤ μ < β`, proved without assuming attainment of `optRev P`. -/
theorem compRatio_ge_of_mem_meanRangeSet {μ β p : ℝ} {P : Measure ℝ}
    (hμ : 0 < μ) (hμβ : μ < β) (hp0 : 0 < p) (hpμ : p ≤ μ)
    (hP : P ∈ meanRangeSet μ β) :
    min ((μ - p) / (β - p)) (p / β) ≤ compRatio p P := by
  rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, hmean⟩
  have hβ : 0 < β := hμ.trans hμβ
  have hpβ : p < β := lt_of_le_of_lt hpμ hμβ
  have hopt : 0 < optRev P := optRev_pos hμ hβ hsupp hmean
  set c : ℝ := min ((μ - p) / (β - p)) (p / β)
  have hc_nonneg : 0 ≤ c :=
    le_min (div_nonneg (sub_nonneg.mpr hpμ) (sub_pos.mpr hpβ).le) (div_nonneg hp0.le hβ.le)
  by_cases hc0 : c = 0
  · rw [hc0]
    exact compRatio_nonneg hp0.le hopt.le
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have htail_lb : (μ - p) / (β - p) ≤ P.real (Ici p) :=
      meanRange_tail_lower_bound hP hpβ
    have hbound : ∀ t ∈ Ioi (0 : ℝ), c * rev t P ≤ rev p P := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      by_cases htp : t ≤ p
      · have hrev_le_p : rev t P ≤ p := by
          rw [rev_def]
          calc t * P.real (Ici t) ≤ p * 1 :=
                mul_le_mul htp (measureReal_Ici_le_one P t) measureReal_nonneg hp0.le
            _ = p := mul_one p
        have hc_le_tail : c ≤ P.real (Ici p) := (min_le_left _ _).trans htail_lb
        calc c * rev t P ≤ c * p := mul_le_mul_of_nonneg_left hrev_le_p hc_nonneg
          _ ≤ P.real (Ici p) * p := mul_le_mul_of_nonneg_right hc_le_tail hp0.le
          _ = p * P.real (Ici p) := mul_comm _ _
          _ = rev p P := (rev_def p P).symm
      · have hpt : p < t := lt_of_not_ge htp
        have hrev_le : rev t P ≤ β * P.real (Ici p) := by
          by_cases htβ : t ≤ β
          · rw [rev_def]
            exact mul_le_mul htβ (measureReal_mono (Ici_subset_Ici.mpr hpt.le))
              measureReal_nonneg hβ.le
          · rw [rev_eq_zero_of_gt_beta hsupp (lt_of_not_ge htβ)]
            exact mul_nonneg hβ.le measureReal_nonneg
        have hc_le : c ≤ p / β := min_le_right _ _
        calc c * rev t P ≤ (p / β) * rev t P :=
              mul_le_mul_of_nonneg_right hc_le (rev_nonneg ht0.le P)
          _ ≤ (p / β) * (β * P.real (Ici p)) :=
              mul_le_mul_of_nonneg_left hrev_le (div_nonneg hp0.le hβ.le)
          _ = p * P.real (Ici p) := by rw [← mul_assoc, div_mul_cancel₀ p hβ.ne']
          _ = rev p P := (rev_def p P).symm
    have hopt_le : optRev P ≤ rev p P / c := by
      rw [optRev_def]
      refine csSup_le (Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact (le_div_iff₀' hc_pos).mpr (hbound t ht)
    have hmul_le : c * optRev P ≤ rev p P := (le_div_iff₀' hc_pos).mp hopt_le
    rw [compRatio_def, le_div_iff₀ hopt]
    exact hmul_le

/-- Worst-case competitive ratio over `meanRangeSet μ β` for `0 < μ < β` and `p ∈ (0, β]`,
proved directly from first principles. -/
theorem infCompRatio_meanRange {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hp : p ∈ Ioc 0 β) :
    infCompRatio (meanRangeSet μ β) p =
      if p ≤ μ then min ((μ - p) / (β - p)) (p / β) else 0 := by
  rw [infCompRatio_def]
  have hβ : 0 < β := hμ.trans hμβ
  have hne : ((fun P : Measure ℝ ↦ compRatio p P) '' meanRangeSet μ β).Nonempty :=
    (meanRangeSet_nonempty hμ.le hμβ.le).image _
  have hbdd : BddBelow ((fun P : Measure ℝ ↦ compRatio p P) '' meanRangeSet μ β) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, hmean⟩
    exact compRatio_nonneg hp.1.le (optRev_pos hμ hβ hsupp hmean).le
  split_ifs with hpμ
  · have hpβ : p < β := lt_of_le_of_lt hpμ hμβ
    apply le_antisymm
    · have hcont : ContinuousAt
          (fun q : ℝ ↦ min ((p / q) * ((μ - q) / (β - q))) (p / β)) p :=
        ((continuousAt_const.div continuousAt_id hp.1.ne').mul
          ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hpβ.ne'))).min
          continuousAt_const
      have hval : min ((p / p) * ((μ - p) / (β - p))) (p / β) =
          min ((μ - p) / (β - p)) (p / β) := by
        rw [div_self hp.1.ne', one_mul]
      have hev : ∀ᶠ q in nhdsWithin p (Iio p),
          sInf ((fun P : Measure ℝ ↦ compRatio p P) '' meanRangeSet μ β) ≤
            min ((p / q) * ((μ - q) / (β - q))) (p / β) := by
        refine eventually_of_mem (Ioo_mem_nhdsLT hp.1) fun q hq ↦ ?_
        have hqμ : q < μ := lt_of_lt_of_le hq.2 hpμ
        have hmem : meanRangeTwoPoint μ β q ∈ meanRangeSet μ β :=
          meanRangeTwoPoint_mem hq.1.le hqμ.le hμβ
        have hcr : compRatio p (meanRangeTwoPoint μ β q) =
            min ((p / q) * ((μ - q) / (β - q))) (p / β) :=
          compRatio_meanRangeTwoPoint hq.1 hq.2 hp.2 hqμ hμβ
        exact hcr ▸ csInf_le hbdd ⟨meanRangeTwoPoint μ β q, hmem, rfl⟩
      rw [← hval]
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    · refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      exact compRatio_ge_of_mem_meanRangeSet hμ hμβ hp.1 hpμ hP
  · apply le_antisymm
    · have hmem : Measure.dirac μ ∈ meanRangeSet μ β := dirac_mem_meanRangeSet hμ.le hμβ.le
      have hcr : compRatio p (Measure.dirac μ) = 0 := by
        have hdir : (Measure.dirac μ).real (Ici p) = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
          simp [hpμ]
        rw [compRatio_def, rev_def, hdir, mul_zero, zero_div]
      exact hcr ▸ csInf_le hbdd ⟨Measure.dirac μ, hmem, rfl⟩
    · refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      rcases (mem_meanRangeSet_iff.mp hP) with ⟨hprob, hsupp, hmean⟩
      exact compRatio_nonneg hp.1.le (optRev_pos hμ hβ hsupp hmean).le

/-- Verification of the competitive ratio decomposition identity on `meanRangeSet μ β`:
`infCompRatio = min (infTail / supTail) (p / supCondExp)`. -/
theorem infCompRatio_meanRange_eq_decomposition {μ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hp : p ∈ Ioc 0 β) :
    infCompRatio (meanRangeSet μ β) p =
      min (infTail (meanRangeSet μ β) p / supTail (meanRangeSet μ β) p)
        (p / supCondExp (meanRangeSet μ β) p) := by
  rw [infCompRatio_meanRange hμ hμβ hp, infTail_meanRange hμ hμβ hp,
    supTail_meanRange hμ hμβ hp, supCondExp_meanRange hμ hμβ hp]
  split_ifs with hpμ
  · have hsup : min (μ / p) 1 = 1 := min_eq_right ((one_le_div hp.1).mpr hpμ)
    rw [hsup, div_one]
  · have hpβ : 0 ≤ p / β := div_nonneg hp.1.le (hμ.trans hμβ).le
    rw [zero_div, min_eq_left hpβ]

end Papers.arxiv_2509_06619
