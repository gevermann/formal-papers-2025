module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import PaperLib.Probability.ExtremeValue.PartialMaxCriterion
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.RecordHits

import Mathlib.Algebra.Field.GeomSum

/-!
# Almost-Sure Lower Asymptotics and Lower Stability of Discrete Partial Maxima

This module develops the almost-sure lower-envelope asymptotics and lower-stability theory for
partial maxima $\bar{\xi}_n = \max_{0 \le i < n} \xi_i$ of independent identically distributed
discrete random variables supported on $\mathbb{N}$, under standard Lean axioms.

First, we establish the pathwise and measure-theoretic bridge from discrete partial maxima
`sampleMax` on $\mathbb{N}$ to real partial maxima `ProbabilityTheory.prefixSupMax` on $\mathbb{R}$
under pushforward along `Nat.cast : ℕ → ℝ`, deriving the discrete specialization of the
Robbins–Siegmund–Klass series and boundary criteria.

Second, using exact geometric level-block summations over
$I_k = [\lceil \exp(R(k)) \rceil, \lceil \exp(R(k + 1)) \rceil)$, we prove the lower-envelope
dichotomy for $\mathbb{P}(\bar{\xi}_n \le a_n - l \text{ i.o.})$: probability $1$ at $l = 1$ via
bounded normalized tails along $n_k = \lceil \exp(R(k)) \rceil$, and the zero-one double-exponential
series criterion $\sum_{k \ge 1} \exp(-\exp((l - 1) r(k)))$ for $l > 1$.

Third, combining the $l = 1$ infinite-visitation result with the $l = 2$ eventual lower bound, we
establish the necessary and sufficient double-exponential criterion
$\sum_{k \ge 1} \exp(-\exp(r(k))) < \infty$ for $\liminf_{n \to \infty} (\bar{\xi}_n - a_n) = -1$
almost surely.

## Main declarations

* `Papers.arxiv_2503_20487.sampleMax_cast_real_eq_prefixSupMax`,
  `Papers.arxiv_2503_20487.isIIDSample_natCast_real`,
  `Papers.arxiv_2503_20487.map_natCast_measureReal_Ioi`,
  `Papers.arxiv_2503_20487.map_natCast_measureReal_Ioi_int`,
  `Papers.arxiv_2503_20487.map_natCast_measureReal_Ioi_nat`,
  `Papers.arxiv_2503_20487.map_natCast_measureReal_Ioi_int_of_neg`,
  `Papers.arxiv_2503_20487.map_natCast_probReal_Ioi_int_of_neg`: bridge from `sampleMax` on `ℕ`
  to `ProbabilityTheory.prefixSupMax` on `ℝ` and pushforward upper-tail formulas.
* `Papers.arxiv_2503_20487.lemma4_klass_series_criterion`,
  `Papers.arxiv_2503_20487.lemma4_klass_tendsto_pos_zero`,
  `Papers.arxiv_2503_20487.lemma4_klass_liminf_lt_top_one`,
  `Papers.arxiv_2503_20487.measure_limsup_sampleMax_le_eq_zero_iff`,
  `Papers.arxiv_2503_20487.measure_limsup_sampleMax_le_eq_one_iff`: series and boundary zero-one
  criteria for `sampleMax` below non-decreasing real thresholds.
* `Papers.arxiv_2503_20487.theorem2_part_i`,
  `Papers.arxiv_2503_20487.theorem2_part_ii_convergent`,
  `Papers.arxiv_2503_20487.theorem2_part_ii_divergent`,
  `Papers.arxiv_2503_20487.theorem2_part_ii_zero_one`,
  `Papers.arxiv_2503_20487.theorem2_part_ii_eq_zero_iff`,
  `Papers.arxiv_2503_20487.theorem2_part_ii_eq_one_iff`,
  `Papers.arxiv_2503_20487.theorem2_sampleMax_eq_sub_zero_of_summable`: almost-sure lower
  envelope criteria for $\bar{\xi}_n \le a_n - l$ infinitely often.
* `Papers.arxiv_2503_20487.theoremA_part_ii`,
  `Papers.arxiv_2503_20487.ae_theoremA_part_ii`: necessary and sufficient condition for
  $\liminf_{n \to \infty} (\bar{\xi}_n - a_n) = -1$ almost surely.

## Source correspondence

* `main.tex`:
  - Section 1, Theorem A(ii): `theoremA_part_ii`, `ae_theoremA_part_ii`,
    `theoremA_part_ii_of_monotoneOn_or_antitoneOn`.
  - Section 1, Theorem 2 and immediate
    exact-hit vanishing consequence (lines 291–295): `theorem2_part_i`,
    `theorem2_part_ii_convergent`, `theorem2_part_ii_divergent`, `theorem2_part_ii_zero_one`,
    `theorem2_part_ii_eq_zero_iff`, `theorem2_part_ii_eq_one_iff`,
    `theorem2_of_monotoneOn_or_antitoneOn`, `theorem2_sampleMax_eq_sub_zero_of_summable`,
    `measure_limsup_maxHitEvent_neg_eq_zero_of_summable`.
  - Section 3, Lemma 4: `lemma4_klass_series_criterion`,
    `lemma4_klass_tendsto_pos_zero`, `lemma4_klass_liminf_lt_top_one`,
    `measure_limsup_sampleMax_le_eq_zero_iff`, `measure_limsup_sampleMax_le_eq_one_iff`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

/-! ### 1. Bridge from Discrete `sampleMax` to Real `prefixSupMax` -/

section SampleMaxRealBridge

/-- Pathwise identity casting `sampleMax ξ n ω` (`ℕ`) to `ProbabilityTheory.prefixSupMax` (`ℝ`) at
every horizon `n : ℕ` (including `n = 0`, where both sides equal `0`). -/
@[simp, grind =]
theorem sampleMax_cast_real_eq_prefixSupMax {Ω : Type*} (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (sampleMax ξ n ω : ℝ) = ProbabilityTheory.prefixSupMax (fun i q ↦ (ξ i q : ℝ)) n ω := by
  induction n with
  | zero =>
    rw [sampleMax_zero, Nat.cast_zero, ProbabilityTheory.prefixSupMax_zero]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [sampleMax_one, ProbabilityTheory.prefixSupMax_one]
    · rw [sampleMax_succ, Nat.cast_max, ih, ProbabilityTheory.prefixSupMax_succ _ hm]

/-- Pushing an `IsIIDSample` sequence on `ℕ` forward along `Nat.cast : ℕ → ℝ` yields an
`IsIIDSample` sequence on `ℝ` with marginal law `ν.map (Nat.cast : ℕ → ℝ)`. -/
theorem isIIDSample_natCast_real {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) :
    ProbabilityTheory.IsIIDSample (fun i ω ↦ (ξ i ω : ℝ))
      (ν.map (Nat.cast : ℕ → ℝ)) μ :=
  hξ.comp_measurable Measurable.of_discrete

/-- Real upper-tail identity `(ν.map Nat.cast).real (Set.Ioi u) = ν.real {k : ℕ | u < (k : ℝ)}`
for any measure `ν` on `ℕ` and real threshold `u : ℝ`. -/
@[simp, grind =]
theorem map_natCast_measureReal_Ioi (ν : Measure ℕ) (u : ℝ) :
    (ν.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi u) = ν.real {k : ℕ | u < (k : ℝ)} := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Ioi,
    ← measureReal_def]
  rfl

/-- At an integer threshold `m : ℤ`, the real pushforward upper tail `(ν.map Nat.cast).real` of
`Set.Ioi (m : ℝ)` equals `ν.real {k : ℕ | m < (k : ℤ)}`. -/
theorem map_natCast_measureReal_Ioi_int (ν : Measure ℕ) (m : ℤ) :
    (ν.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi (m : ℝ)) =
      ν.real {k : ℕ | m < (k : ℤ)} := by
  rw [map_natCast_measureReal_Ioi]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  exact_mod_cast Iff.rfl

/-- At a natural-number threshold `k : ℕ`, the real pushforward upper tail
`(ν.map Nat.cast).real (Set.Ioi (k : ℝ))` equals `ν.real (Set.Ici (k + 1))`. -/
theorem map_natCast_measureReal_Ioi_nat (ν : Measure ℕ) (k : ℕ) :
    (ν.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi (k : ℝ)) =
      ν.real (Set.Ici (k + 1)) := by
  rw [map_natCast_measureReal_Ioi]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, Nat.cast_lt]
  omega

/-- At a negative integer threshold `m < 0`, the real pushforward upper tail
`(ν.map Nat.cast).real (Set.Ioi (m : ℝ))` equals `ν.real Set.univ`. -/
theorem map_natCast_measureReal_Ioi_int_of_neg (ν : Measure ℕ) {m : ℤ} (hm : m < 0) :
    (ν.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi (m : ℝ)) = ν.real Set.univ := by
  rw [map_natCast_measureReal_Ioi_int]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact hm.trans_le (Int.natCast_nonneg k)

/-- For a probability measure `ν` on `ℕ` and `m < 0`,
`(ν.map Nat.cast).real (Set.Ioi (m : ℝ)) = 1`. -/
theorem map_natCast_probReal_Ioi_int_of_neg (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {m : ℤ} (hm : m < 0) :
    (ν.map (Nat.cast : ℕ → ℝ)).real (Set.Ioi (m : ℝ)) = 1 := by
  rw [map_natCast_measureReal_Ioi_int_of_neg ν hm, probReal_univ]

/-- Identification of the `sampleMax` upper-bound `limsup` event with the corresponding
`ProbabilityTheory.prefixSupMax` `limsup` event. -/
theorem limsup_sampleMax_le_eq_limsup_prefixSupMax {Ω : Type*} (ξ : ℕ → Ω → ℕ) (u : ℕ → ℝ) :
    Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop =
      Filter.limsup
        (fun n : ℕ ↦
          {ω : Ω | ProbabilityTheory.prefixSupMax (fun i q ↦ (ξ i q : ℝ)) n ω ≤ u n})
        atTop := by
  congr 1
  ext n ω
  simp only [Set.mem_ofPred_eq, sampleMax_cast_real_eq_prefixSupMax]

/-- Set-theoretic identification of `{ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ a_n - l}` with
`Filter.limsup (fun n ↦ {ω | (sampleMax ξ n ω : ℝ) ≤ (a_n : ℝ) - (l : ℝ)}) atTop`. -/
theorem setOf_frequently_intCast_sampleMax_le_sub_eq_limsup {Ω : Type*}
    (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℕ) :
    {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} =
      Filter.limsup
        (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ (charLevel ν n : ℝ) - (l : ℝ)})
        atTop := by
  ext ω
  rw [Set.mem_ofPred_eq, mem_limsup_iff_frequently_mem]
  refine frequently_congr (Eventually.of_forall fun n ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hcast : ((charLevel ν n : ℝ) - (l : ℝ)) = (((charLevel ν n : ℤ) - (l : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact (Int.cast_le (R := ℝ)).symm

end SampleMaxRealBridge

/-! ### 2. Robbins–Siegmund–Klass Series and Boundary Criteria for `sampleMax` -/

section KlassCriterionForSampleMax

/-- Hewitt–Savage zero-one law for `Filter.limsup (fun n ↦ {ω | (sampleMax ξ n ω : ℝ) ≤ u n})`
under `IsIIDSample ξ ν μ` for an arbitrary deterministic sequence `u : ℕ → ℝ`. -/
theorem measure_limsup_sampleMax_le_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (u : ℕ → ℝ) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 ∨
      μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  exact ProbabilityTheory.measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample
    (isIIDSample_natCast_real hξ) u

/-- Convergent Robbins–Siegmund–Klass criterion for `sampleMax`: if `u` is non-decreasing on
`Set.Ici 1`, `(n : ℝ) * ν.real {k | u n < k} → ∞`, and
`∑_n p_{n+1} * exp(-(n + 1) * p_{n+1}) < ∞`, then
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 0`. -/
theorem measure_limsup_sampleMax_le_eq_zero_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) atTop atTop)
    (hsum : Summable (fun n : ℕ ↦
      ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
        Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_of_summable
    (isIIDSample_natCast_real hξ) hu ?_ ?_
  · simpa only [map_natCast_measureReal_Ioi] using hnp
  · simpa only [map_natCast_measureReal_Ioi] using hsum

/-- Divergent Robbins–Siegmund–Klass criterion in the critical regime (`p_n → 0`, `n * p_n → ∞`)
for `sampleMax`: if `u` is non-decreasing on `Set.Ici 1` and
`∑_n p_{n+1} * exp(-(n + 1) * p_{n+1})` diverges, then
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 1`. -/
theorem measure_limsup_sampleMax_le_eq_one_of_tendsto_of_not_summable {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hp0 : Tendsto (fun n : ℕ ↦ ν.real {k : ℕ | u n < (k : ℝ)}) atTop (𝓝 0))
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) atTop atTop)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
        Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_tendsto_of_not_summable
    (isIIDSample_natCast_real hξ) hu ?_ ?_ ?_
  · simpa only [map_natCast_measureReal_Ioi] using hp0
  · simpa only [map_natCast_measureReal_Ioi] using hnp
  · simpa only [map_natCast_measureReal_Ioi] using hdiv

/-- Unconditional divergent Robbins–Siegmund–Klass criterion for `sampleMax`: for `u`
non-decreasing on `Set.Ici 1`, divergence of `∑_n p_{n+1} * exp(-(n + 1) * p_{n+1})` implies
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 1`. -/
theorem measure_limsup_sampleMax_le_eq_one_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
        Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_not_summable
    (isIIDSample_natCast_real hξ) hu ?_
  simpa only [map_natCast_measureReal_Ioi] using hdiv

/-- Complete zero-probability characterization for `sampleMax` below a sequence `u` non-decreasing
on `Set.Ici 1`: `μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 0` holds if and only if
`n * p_n → ∞` and `∑_n p_{n+1} * exp(-(n + 1) * p_{n+1})` is summable. -/
theorem measure_limsup_sampleMax_le_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) atTop atTop ∧
        Summable (fun n : ℕ ↦
          ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
            Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)}))) := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax,
    ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_iff (isIIDSample_natCast_real hξ) hu]
  simp only [map_natCast_measureReal_Ioi]

/-- Complete unit-probability characterization for `sampleMax` below a sequence `u` non-decreasing
on `Set.Ici 1`: `μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 1` holds if and only if
either `n * p_n` fails to diverge to `∞` or `∑_n p_{n+1} * exp(-(n + 1) * p_{n+1})` diverges. -/
theorem measure_limsup_sampleMax_le_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 ↔
      ¬ (Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) atTop atTop ∧
        Summable (fun n : ℕ ↦
          ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
            Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax,
    ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_iff (isIIDSample_natCast_real hξ) hu]
  simp only [map_natCast_measureReal_Ioi]

/-- Klass zero-one series criterion for `sampleMax` in the critical regime (`p_n → 0`,
`n * p_n → ∞`): for `IsIIDSample ξ ν μ` and `u` non-decreasing on `Set.Ici 1`, the event
`limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop` has measure `0` if and only if
`∑_n p_{n+1} * exp(-(n + 1) * p_{n+1})` converges, and measure `1` if and only if it diverges. -/
theorem lemma4_klass_series_criterion {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hp0 : Tendsto (fun n : ℕ ↦ ν.real {k : ℕ | u n < (k : ℝ)}) atTop (𝓝 0))
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) atTop atTop) :
    (μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 ↔
      Summable (fun n : ℕ ↦
        ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
          Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) ∧
    (μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 ↔
      ¬ Summable (fun n : ℕ ↦
        ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
          Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)})))) := by
  have hconv :
      Summable (fun n : ℕ ↦
        ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
          Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)}))) →
      μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 :=
    measure_limsup_sampleMax_le_eq_zero_of_summable hξ hu hnp
  have hdiv :
      ¬ Summable (fun n : ℕ ↦
        ν.real {k : ℕ | u (n + 1) < (k : ℝ)} *
          Real.exp (-((n + 1 : ℝ) * ν.real {k : ℕ | u (n + 1) < (k : ℝ)}))) →
      μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 :=
    measure_limsup_sampleMax_le_eq_one_of_tendsto_of_not_summable hξ hu hp0 hnp
  refine ⟨⟨fun h0 ↦ by_contra fun hns ↦ zero_ne_one (h0 ▸ hdiv hns), hconv⟩,
    ⟨fun h1 hsum ↦ zero_ne_one (hconv hsum ▸ h1), hdiv⟩⟩

/-- Positive-limit tail criterion for `sampleMax`: if `ν.real {k | u n < k} → c` with `0 < c`, then
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 0` without any monotonicity assumption on
`u`. -/
theorem lemma4_klass_tendsto_pos_zero {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun n : ℕ ↦ ν.real {k : ℕ | u n < (k : ℝ)}) atTop (𝓝 c)) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 0 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_of_tendsto_pos
    (isIIDSample_natCast_real hξ) hc ?_
  simpa only [map_natCast_measureReal_Ioi] using htend

/-- Frequently bounded normalized-tail criterion for `sampleMax`: if
`(n : ℝ) * ν.real {k | u n < k} ≤ M` for infinitely many `n`, then
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 1`. -/
theorem measure_limsup_sampleMax_le_eq_one_of_frequently_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ} {M : ℝ}
    (hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)} ≤ M) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le
    (isIIDSample_natCast_real hξ) (M := M) ?_
  simpa only [map_natCast_measureReal_Ioi] using hfreq

/-- Finite-`liminf` normalized-tail criterion for `sampleMax`: if
`liminf_{n → ∞} (n * ν.real {k | u n < k}) < ⊤` in `EReal`, then
`μ (limsup {ω | (sampleMax ξ n ω : ℝ) ≤ u n} atTop) = 1` without any monotonicity assumption on
`u`. -/
theorem lemma4_klass_liminf_lt_top_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) {u : ℕ → ℝ}
    (hliminf : Filter.liminf
      (fun n : ℕ ↦ (((n : ℝ) * ν.real {k : ℕ | u n < (k : ℝ)}) : EReal)) atTop < ⊤) :
    μ (Filter.limsup (fun n : ℕ ↦ {ω : Ω | (sampleMax ξ n ω : ℝ) ≤ u n}) atTop) = 1 := by
  rw [limsup_sampleMax_le_eq_limsup_prefixSupMax]
  refine ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_liminf_lt_top
    (isIIDSample_natCast_real hξ) ?_
  simpa only [map_natCast_measureReal_Ioi] using hliminf

end KlassCriterionForSampleMax

/-! ### 3. Lower-Envelope Asymptotics Below Shifted Characteristic Levels -/

section LowerEnvelopeAsymptotics

/-- Elementary convexity-free bound `Real.exp (-d) ≤ 1 - d / 2` for `0 ≤ d ≤ 1`. -/
private lemma exp_neg_le_one_sub_half {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Real.exp (-d) ≤ 1 - d / 2 := by
  have hpoly : 1 ≤ (1 - d / 2) * (1 + d) := by
    have hdiff : (1 - d / 2) * (1 + d) - 1 = d * (1 - d) / 2 := by ring
    nlinarith
  have hexp : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hmul : 1 ≤ (1 - d / 2) * Real.exp d :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hprod := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-d))
  have hcancel : Real.exp (-d) * ((1 - d / 2) * Real.exp d) = 1 - d / 2 := by
    calc Real.exp (-d) * ((1 - d / 2) * Real.exp d)
        = (1 - d / 2) * (Real.exp (-d) * Real.exp d) := by ring
      _ = (1 - d / 2) * Real.exp (-d + d) := by rw [← Real.exp_add]
      _ = 1 - d / 2 := by simp
  simpa only [hcancel, mul_one] using hprod

/-- Ratio sandwich `1 ≤ d / (1 - Real.exp (-d)) ≤ 2` for `0 < d ≤ 1`. -/
private lemma one_le_div_one_sub_exp_neg_and_le_two {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    1 ≤ d / (1 - Real.exp (-d)) ∧ d / (1 - Real.exp (-d)) ≤ 2 := by
  have hlt1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have hpos : 0 < 1 - Real.exp (-d) := sub_pos.mpr hlt1
  have hhi_sub : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have hlo_sub : d / 2 ≤ 1 - Real.exp (-d) := by linarith [exp_neg_le_one_sub_half hd0.le hd1]
  exact ⟨(one_le_div hpos).mpr hhi_sub, (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Upper-tail evaluation `ν.real {i : ℕ | (k : ℝ) - 1 < (i : ℝ)} = ν.real (Set.Ici k)` for every
`k : ℕ` (including `k = 0`). -/
private lemma measureReal_gt_natCast_sub_one (ν : Measure ℕ) (k : ℕ) :
    ν.real {i : ℕ | (k : ℝ) - 1 < (i : ℝ)} = ν.real (Set.Ici k) := by
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  have hcast : (k : ℝ) - 1 = (((k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact ⟨fun h ↦ by
      have hi : (k : ℤ) - 1 < (i : ℤ) := by exact_mod_cast h
      omega,
    fun h ↦ by
      have hi : (k : ℤ) - 1 < (i : ℤ) := by omega
      exact_mod_cast hi⟩

/-- At offset `l = 1`, the partial maximum falls at or below `charLevel ν n - 1` infinitely often
almost surely: `μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1} = 1`. -/
theorem theorem2_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1} = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let u : ℕ → ℝ := fun n ↦ (charLevel ν n : ℝ) - 1
  have hevent := setOf_frequently_intCast_sampleMax_le_sub_eq_limsup ξ ν 1
  simp only [Nat.cast_one] at hevent
  rw [hevent]
  refine lemma4_klass_liminf_lt_top_one hξ (lt_of_le_of_lt ?_ (EReal.coe_lt_top (2 : ℝ)))
  obtain ⟨K₀, hK₀⟩ :=
    (eventually_one_le_exp_cumLogTail_succ_sub_of_tendsto_stepLogTail hpos
      htend).exists_forall_of_atTop
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) * ν.real {i : ℕ | u n < (i : ℝ)} ≤ 2 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_ge, hN_le⟩ :=
      ((eventually_ge_atTop K₀).and
        ((tendsto_firstIndex_atTop hpos).eventually_ge_atTop N)).exists
    refine ⟨firstIndex ν k, hN_le, ?_⟩
    have hchar : charLevel ν (firstIndex ν k) = k := charLevel_firstIndex_eq hpos (hK₀ k hk_ge)
    have hu_eq : u (firstIndex ν k) = (k : ℝ) - 1 := by dsimp only [u]; rw [hchar]
    rw [hu_eq, measureReal_gt_natCast_sub_one ν k, ← exp_neg_cumLogTail hpos k]
    have hceil : (firstIndex ν k : ℝ) ≤ Real.exp (cumLogTail ν k) + 1 := by
      rw [firstIndex_def]
      exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have hexp_le1 : Real.exp (-cumLogTail ν k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cumLogTail_nonneg ν k))
    calc (firstIndex ν k : ℝ) * Real.exp (-cumLogTail ν k)
        ≤ (Real.exp (cumLogTail ν k) + 1) * Real.exp (-cumLogTail ν k) :=
          mul_le_mul_of_nonneg_right hceil (Real.exp_nonneg _)
      _ = 1 + Real.exp (-cumLogTail ν k) := by
          rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ 2 := by linarith
  exact Filter.liminf_le_of_frequently_le
    (hu := hfreq.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)

/-- Upper-tail formula `ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)} =
ν.real (Set.Ici (charLevel ν n - l + 1))` whenever `l ≤ charLevel ν n`. -/
private lemma measureReal_gt_charLevel_sub_of_le (ν : Measure ℕ) {n l : ℕ}
    (hl : l ≤ charLevel ν n) :
    ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)} =
      ν.real (Set.Ici (charLevel ν n - l + 1)) := by
  have hsub : (charLevel ν n : ℝ) - (l : ℝ) = ((charLevel ν n - l : ℕ) : ℝ) :=
    (Nat.cast_sub hl).symm
  rw [hsub, ← map_natCast_measureReal_Ioi, map_natCast_measureReal_Ioi_nat]

/-- Vanishing of the shifted characteristic upper tail
`ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)} → 0` as `n → ∞`. -/
private lemma tendsto_tail_charLevel_sub_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (l : ℕ) :
    Tendsto (fun n : ℕ ↦ ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)})
      atTop (𝓝 0) := by
  have hidx : Tendsto (fun n : ℕ ↦ charLevel ν n - l + 1) atTop atTop :=
    tendsto_atTop.mpr fun M ↦
      ((tendsto_charLevel_atTop hpos).eventually_ge_atTop (M + l)).mono fun _ hn ↦ by omega
  refine ((tendsto_measureReal_Ici_zero ν).comp hidx).congr' ?_
  filter_upwards [(tendsto_charLevel_atTop hpos).eventually_ge_atTop l] with n hln
  exact (measureReal_gt_charLevel_sub_of_le ν hln).symm

/-- Divergence `(n : ℝ) * ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)} → ∞` for `1 < l`
whenever `stepLogTail ν n → ∞`. -/
private lemma tendsto_mul_tail_charLevel_sub_atTop {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 < l) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)})
      atTop atTop := by
  have hcomp : Tendsto (fun n : ℕ ↦ Real.exp (stepLogTail ν (charLevel ν n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (htend.comp (tendsto_charLevel_atTop hpos))
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_charLevel_atTop hpos).eventually_ge_atTop l,
    hcomp.eventually_ge_atTop B] with n hn1 hln hB
  set k : ℕ := charLevel ν n
  rw [measureReal_gt_charLevel_sub_of_le ν hln, ← exp_neg_cumLogTail hpos (k - l + 1)]
  have hn_ge : Real.exp (cumLogTail ν k) ≤ (n : ℝ) := ((charLevel_eq_iff hpos hn1).mp rfl).1
  have hmono_R : cumLogTail ν (k - l + 1) ≤ cumLogTail ν (k - 1) :=
    (strictMono_cumLogTail hpos).monotone (by omega)
  have hstep_le : stepLogTail ν k ≤ cumLogTail ν k - cumLogTail ν (k - l + 1) := by
    rw [stepLogTail_def]; linarith
  refine hB.trans ?_
  calc Real.exp (stepLogTail ν k)
      ≤ Real.exp (cumLogTail ν k - cumLogTail ν (k - l + 1)) := Real.exp_le_exp.mpr hstep_le
    _ = Real.exp (cumLogTail ν k) * Real.exp (-cumLogTail ν (k - l + 1)) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ (n : ℝ) * Real.exp (-cumLogTail ν (k - l + 1)) :=
        mul_le_mul_of_nonneg_right hn_ge (Real.exp_nonneg _)

/-- Exact geometric-sum sandwich on the `(m + l)`-th level block for the Klass series summand at
`u n = (charLevel ν n : ℝ) - (l : ℝ)`: the block sum is bounded above by
`2 * exp(-exp(R(m + l) - R(m + 1)))` for all `m` and eventually bounded below by
`(1 / 2) * exp(-1) * exp(-exp(R(m + l) - R(m + 1)))`. -/
private lemma levelBlock_klass_sum_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 ≤ l) :
    let p : ℕ → ℝ := fun n ↦ ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)}
    let f : ℕ → ℝ := fun n ↦ p n * Real.exp (-((n : ℝ) * p n))
    (∀ m : ℕ,
      (∑ n ∈ Finset.Ico (firstIndex ν (m + l)) (firstIndex ν (m + l + 1)), f n) ≤
        2 * Real.exp (-Real.exp (cumLogTail ν (m + l) - cumLogTail ν (m + 1)))) ∧
    (∀ᶠ m : ℕ in atTop,
      (1 / 2 : ℝ) * Real.exp (-1) *
          Real.exp (-Real.exp (cumLogTail ν (m + l) - cumLogTail ν (m + 1))) ≤
        ∑ n ∈ Finset.Ico (firstIndex ν (m + l)) (firstIndex ν (m + l + 1)), f n) := by
  intro p f
  have hblock_geom : ∀ m : ℕ,
      let d : ℝ := Real.exp (-cumLogTail ν (m + 1))
      let q : ℝ := Real.exp (-d)
      (∑ n ∈ Finset.Ico (firstIndex ν (m + l)) (firstIndex ν (m + l + 1)), f n) =
        (d / (1 - q)) * (q ^ firstIndex ν (m + l) - q ^ firstIndex ν (m + l + 1)) := by
    intro m d q
    have hd_pos : 0 < d := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd_pos)
    have hcongr : ∀ n ∈ Finset.Ico (firstIndex ν (m + l)) (firstIndex ν (m + l + 1)),
        f n = d * q ^ n := fun n hn ↦ by
      have hmem : n ∈ levelSet ν (m + l) := by
        rw [levelSet_eq_coe_Ico_firstIndex hpos (m + l)]; exact hn
      obtain ⟨_, hchar⟩ := mem_levelSet_iff.mp hmem
      have hp_eq : p n = d := by
        dsimp only [p, d]
        rw [measureReal_gt_charLevel_sub_of_le ν (hchar ▸ Nat.le_add_left l m), hchar,
          Nat.add_sub_cancel, exp_neg_cumLogTail hpos (m + 1)]
      dsimp only [f]
      rw [hp_eq]
      congr 1
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by ring)
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
      geom_sum_Ico hq_lt1.ne (monotone_firstIndex hpos (Nat.le_succ (m + l)))]
    have hden1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
    have hden2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
    field_simp [hden1, hden2]
    ring
  refine ⟨fun m ↦ ?_, ?_⟩
  · set d : ℝ := Real.exp (-cumLogTail ν (m + 1))
    set q : ℝ := Real.exp (-d)
    set Δ : ℝ := cumLogTail ν (m + l) - cumLogTail ν (m + 1)
    have hd_pos : 0 < d := Real.exp_pos _
    have hd_le1 : d ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cumLogTail_nonneg ν (m + 1)))
    obtain ⟨_, hrat_hi⟩ := one_le_div_one_sub_exp_neg_and_le_two hd_pos hd_le1
    have hqa_le : q ^ firstIndex ν (m + l) ≤ Real.exp (-Real.exp Δ) := by
      have ha_ge : Real.exp (cumLogTail ν (m + l)) ≤ (firstIndex ν (m + l) : ℝ) := by
        rw [firstIndex_def]; exact Nat.le_ceil _
      have hmul : Real.exp Δ ≤ (firstIndex ν (m + l) : ℝ) * d := by
        calc Real.exp Δ
            = Real.exp (cumLogTail ν (m + l)) * d := by
                dsimp only [Δ, d]; rw [sub_eq_add_neg, Real.exp_add]
          _ ≤ (firstIndex ν (m + l) : ℝ) * d := mul_le_mul_of_nonneg_right ha_ge hd_pos.le
      calc q ^ firstIndex ν (m + l)
          = Real.exp (-((firstIndex ν (m + l) : ℝ) * d)) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        _ ≤ Real.exp (-Real.exp Δ) := Real.exp_le_exp.mpr (neg_le_neg hmul)
    have hqb_nn : 0 ≤ q ^ firstIndex ν (m + l + 1) := pow_nonneg (Real.exp_nonneg _) _
    have hqb_le_qa : q ^ firstIndex ν (m + l + 1) ≤ q ^ firstIndex ν (m + l) := by
      have hle_idx : (firstIndex ν (m + l) : ℝ) ≤ (firstIndex ν (m + l + 1) : ℝ) :=
        Nat.cast_le.mpr (monotone_firstIndex hpos (Nat.le_succ (m + l)))
      have hmul_le :
          (firstIndex ν (m + l) : ℝ) * d ≤ (firstIndex ν (m + l + 1) : ℝ) * d :=
        mul_le_mul_of_nonneg_right hle_idx hd_pos.le
      calc q ^ firstIndex ν (m + l + 1)
          = Real.exp (-((firstIndex ν (m + l + 1) : ℝ) * d)) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        _ ≤ Real.exp (-((firstIndex ν (m + l) : ℝ) * d)) :=
              Real.exp_le_exp.mpr (neg_le_neg hmul_le)
        _ = q ^ firstIndex ν (m + l) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
    have hdiff_nn : 0 ≤ q ^ firstIndex ν (m + l) - q ^ firstIndex ν (m + l + 1) :=
      sub_nonneg.mpr hqb_le_qa
    rw [hblock_geom m]
    exact mul_le_mul hrat_hi (by linarith) hdiff_nn zero_le_two
  · have hev_step : ∀ᶠ m : ℕ in atTop, 2 ≤ stepLogTail ν (m + l + 1) :=
      (tendsto_add_atTop_nat (l + 1)).eventually (htend.eventually_ge_atTop 2)
    filter_upwards [hev_step] with m hm_step
    set d : ℝ := Real.exp (-cumLogTail ν (m + 1))
    set q : ℝ := Real.exp (-d)
    set Δ : ℝ := cumLogTail ν (m + l) - cumLogTail ν (m + 1)
    have hd_pos : 0 < d := Real.exp_pos _
    have hd_le1 : d ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cumLogTail_nonneg ν (m + 1)))
    obtain ⟨hrat_lo, _⟩ := one_le_div_one_sub_exp_neg_and_le_two hd_pos hd_le1
    have hΔ_nn : 0 ≤ Δ := by
      dsimp only [Δ]
      exact sub_nonneg.mpr ((strictMono_cumLogTail hpos).monotone (by omega))
    have hexp_Δ_ge1 : 1 ≤ Real.exp Δ := Real.one_le_exp hΔ_nn
    have had_hi : (firstIndex ν (m + l) : ℝ) * d ≤ Real.exp Δ + 1 := by
      have ha_lt : (firstIndex ν (m + l) : ℝ) ≤ Real.exp (cumLogTail ν (m + l)) + 1 := by
        rw [firstIndex_def]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      calc (firstIndex ν (m + l) : ℝ) * d
          ≤ (Real.exp (cumLogTail ν (m + l)) + 1) * d :=
            mul_le_mul_of_nonneg_right ha_lt hd_pos.le
        _ = Real.exp Δ + d := by
            dsimp only [Δ, d]; rw [add_mul, one_mul, sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp Δ + 1 := by linarith
    have hqa_lo : Real.exp (-1) * Real.exp (-Real.exp Δ) ≤ q ^ firstIndex ν (m + l) := by
      calc Real.exp (-1) * Real.exp (-Real.exp Δ)
          = Real.exp (-(Real.exp Δ + 1)) := by
              rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        _ ≤ Real.exp (-((firstIndex ν (m + l) : ℝ) * d)) :=
              Real.exp_le_exp.mpr (neg_le_neg had_hi)
        _ = q ^ firstIndex ν (m + l) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
    have hbd_lo : (firstIndex ν (m + l) : ℝ) * d + 1 ≤ (firstIndex ν (m + l + 1) : ℝ) * d := by
      have hb_ge : Real.exp (cumLogTail ν (m + l + 1)) ≤ (firstIndex ν (m + l + 1) : ℝ) := by
        rw [firstIndex_def]; exact Nat.le_ceil _
      have hexp_step_ge3 : (3 : ℝ) ≤ Real.exp (stepLogTail ν (m + l + 1)) := by
        linarith [Real.add_one_le_exp (stepLogTail ν (m + l + 1))]
      have hprod_eq : Real.exp (cumLogTail ν (m + l + 1)) * d =
          Real.exp (stepLogTail ν (m + l + 1)) * Real.exp Δ := by
        dsimp only [d, Δ]
        rw [← Real.exp_add, ← Real.exp_add, stepLogTail_succ]
        exact congrArg Real.exp (by ring)
      have hmul_b : Real.exp (stepLogTail ν (m + l + 1)) * Real.exp Δ ≤
          (firstIndex ν (m + l + 1) : ℝ) * d :=
        hprod_eq ▸ mul_le_mul_of_nonneg_right hb_ge hd_pos.le
      nlinarith
    have hexp_neg1_half : Real.exp (-1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le zero_lt_two h2
    have hqb_le_half : q ^ firstIndex ν (m + l + 1) ≤ (1 / 2 : ℝ) * q ^ firstIndex ν (m + l) := by
      have hqa_eq : q ^ firstIndex ν (m + l) = Real.exp (-((firstIndex ν (m + l) : ℝ) * d)) := by
        dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      calc q ^ firstIndex ν (m + l + 1)
          = Real.exp (-((firstIndex ν (m + l + 1) : ℝ) * d)) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        _ ≤ Real.exp (-((firstIndex ν (m + l) : ℝ) * d + 1)) :=
              Real.exp_le_exp.mpr (neg_le_neg hbd_lo)
        _ = Real.exp (-1) * q ^ firstIndex ν (m + l) := by
              rw [hqa_eq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
        _ ≤ (1 / 2 : ℝ) * q ^ firstIndex ν (m + l) :=
              mul_le_mul_of_nonneg_right hexp_neg1_half (pow_nonneg (Real.exp_nonneg _) _)
    have hdiff_lo :
        (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (-Real.exp Δ) ≤
          q ^ firstIndex ν (m + l) - q ^ firstIndex ν (m + l + 1) := by
      linarith
    rw [hblock_geom m]
    calc (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (-Real.exp Δ)
        = 1 * ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (-Real.exp Δ)) := (one_mul _).symm
      _ ≤ (d / (1 - q)) * (q ^ firstIndex ν (m + l) - q ^ firstIndex ν (m + l + 1)) :=
          mul_le_mul hrat_lo hdiff_lo (by positivity) (by linarith)

/-- Under `Monotone (stepLogTail ν)` and `1 ≤ l`, summability of
`exp(-exp(cumLogTail ν (m + l) - cumLogTail ν (m + 1)))` is equivalent to summability of
`exp(-exp(((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))`. -/
theorem summable_exp_neg_exp_cumLogTail_sub_iff {ν : Measure ℕ}
    (hmono : Monotone (stepLogTail ν)) {l : ℕ} (hl : 1 ≤ l) :
    Summable (fun m : ℕ ↦ Real.exp (-Real.exp (cumLogTail ν (m + l) - cumLogTail ν (m + 1)))) ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
  have hl_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
  constructor
  · intro hsum
    rw [← summable_nat_add_iff (l - 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hsum
    have hidx : m + (l - 1) + 1 = m + l := by omega
    rw [hidx, hl_cast]
    have hhi := (mul_stepLogTail_le_cumLogTail_sub_and_le hmono m hl).2
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr hhi))
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hsum
    rw [hl_cast]
    have hlo := (mul_stepLogTail_le_cumLogTail_sub_and_le hmono m hl).1
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr hlo))

/-- Reindexing equivalence between `k + 1` and `k` (with real vs natural subtraction) for the
double-exponential step-hazard series when `1 ≤ l`. -/
theorem summable_exp_neg_exp_mul_stepLogTail_succ_iff (ν : Measure ℕ) {l : ℕ} (hl : 1 ≤ l) :
    Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l : ℝ) - 1) * stepLogTail ν k))) := by
  rw [Nat.cast_sub hl, Nat.cast_one]
  exact summable_nat_add_iff
    (f := fun k : ℕ ↦ Real.exp (-Real.exp (((l : ℝ) - 1) * stepLogTail ν k))) 1

/-- Equivalence between summability of the Klass series at `u n = (charLevel ν n : ℝ) - (l : ℝ)`
and summability of the double-exponential step-hazard series for `1 < l`. -/
private lemma summable_klass_charLevel_sub_iff {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l) :
    Summable (fun n : ℕ ↦
      ν.real {i : ℕ | (charLevel ν (n + 1) : ℝ) - (l : ℝ) < (i : ℝ)} *
        Real.exp (-((n + 1 : ℝ) *
          ν.real {i : ℕ | (charLevel ν (n + 1) : ℝ) - (l : ℝ) < (i : ℝ)}))) ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
  let p : ℕ → ℝ := fun n ↦ ν.real {i : ℕ | (charLevel ν n : ℝ) - (l : ℝ) < (i : ℝ)}
  let f : ℕ → ℝ := fun n ↦ p n * Real.exp (-((n : ℝ) * p n))
  let B : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), f n
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_nonneg _)
  have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _
  have hcast_eq : (fun n : ℕ ↦
      p (n + 1) * Real.exp (-((n + 1 : ℝ) * p (n + 1)))) = fun n : ℕ ↦ f (n + 1) := by
    ext n; dsimp only [f]; push_cast; rfl
  change Summable (fun n : ℕ ↦ p (n + 1) * Real.exp (-((n + 1 : ℝ) * p (n + 1)))) ↔ _
  rw [hcast_eq, summable_iff_summable_sum_Ico_firstIndex hpos hf_nn]
  change Summable B ↔ _
  rw [← summable_nat_add_iff l,
    ← summable_exp_neg_exp_cumLogTail_sub_iff hmono (Nat.one_le_of_lt hl)]
  obtain ⟨hhi, hlo_ev⟩ := levelBlock_klass_sum_bounds hpos htend (Nat.one_le_of_lt hl)
  constructor
  · intro hsum
    obtain ⟨M₀, hM₀⟩ := hlo_ev.exists_forall_of_atTop
    rw [← summable_nat_add_iff M₀]
    have hsum_shift : Summable (fun m : ℕ ↦ B ((m + M₀) + l)) := (summable_nat_add_iff M₀).mpr hsum
    have hconst : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-1) := by positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_)
      (hsum_shift.mul_left ((1 / 2 : ℝ) * Real.exp (-1))⁻¹)
    have hle := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hconst).le
    rwa [← mul_assoc, inv_mul_cancel₀ hconst.ne', one_mul] at hmul
  · intro hsum
    exact Summable.of_nonneg_of_le (fun m ↦ hB_nn (m + l)) hhi (hsum.mul_left 2)

/-- Convergent lower-envelope criterion for `1 < l`: if
`∑_{k ≥ 1} exp(-exp((l - 1) * r(k))) < ∞`, then
`μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - l} = 0`. -/
theorem theorem2_part_ii_convergent {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l)
    (hsum : Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 0 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let u : ℕ → ℝ := fun n ↦ (charLevel ν n : ℝ) - (l : ℝ)
  have hu : MonotoneOn u (Set.Ici 1) := fun _ hm _ hn hmn ↦
    sub_le_sub_right (Nat.cast_le.mpr (monotoneOn_charLevel ν hm hn hmn)) (l : ℝ)
  rw [setOf_frequently_intCast_sampleMax_le_sub_eq_limsup]
  exact measure_limsup_sampleMax_le_eq_zero_of_summable hξ hu
    (tendsto_mul_tail_charLevel_sub_atTop hpos htend hl)
    ((summable_klass_charLevel_sub_iff hpos hmono htend hl).mpr hsum)

/-- Divergent lower-envelope criterion for `1 < l`: if
`∑_{k ≥ 1} exp(-exp((l - 1) * r(k))) = ∞`, then
`μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - l} = 1`. -/
theorem theorem2_part_ii_divergent {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l)
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let u : ℕ → ℝ := fun n ↦ (charLevel ν n : ℝ) - (l : ℝ)
  have hu : MonotoneOn u (Set.Ici 1) := fun _ hm _ hn hmn ↦
    sub_le_sub_right (Nat.cast_le.mpr (monotoneOn_charLevel ν hm hn hmn)) (l : ℝ)
  rw [setOf_frequently_intCast_sampleMax_le_sub_eq_limsup]
  exact measure_limsup_sampleMax_le_eq_one_of_tendsto_of_not_summable hξ hu
    (tendsto_tail_charLevel_sub_zero hpos l)
    (tendsto_mul_tail_charLevel_sub_atTop hpos htend hl)
    (mt (summable_klass_charLevel_sub_iff hpos hmono htend hl).mp hdiv)

/-- Necessary and sufficient condition for zero infinite-visitation probability below
`charLevel ν n - l` (`1 < l`). -/
theorem theorem2_part_ii_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 0 ↔
      Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :=
  ⟨fun h0 ↦ by_contra fun hdiv ↦
      zero_ne_one (h0 ▸ theorem2_part_ii_divergent hξ hpos hmono htend hl hdiv),
    theorem2_part_ii_convergent hξ hpos hmono htend hl⟩

/-- Necessary and sufficient condition for unit infinite-visitation probability below
`charLevel ν n - l` (`1 < l`). -/
theorem theorem2_part_ii_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 1 ↔
      ¬ Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :=
  ⟨fun h1 hsum ↦ zero_ne_one (theorem2_part_ii_convergent hξ hpos hmono htend hl hsum ▸ h1),
    theorem2_part_ii_divergent hξ hpos hmono htend hl⟩

/-- Complete zero-one double-exponential dichotomy for
`μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - l}` when `1 < l`. -/
theorem theorem2_part_ii_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l) :
    (μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 0 ↔
      Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) ∧
    (μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 1 ↔
      ¬ Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :=
  ⟨theorem2_part_ii_eq_zero_iff hξ hpos hmono htend hl,
    theorem2_part_ii_eq_one_iff hξ hpos hmono htend hl⟩

/-- Combined lower-envelope theorem under monotonicity on `[1, ∞)` in either direction (automatic
upgrade to non-decreasing `stepLogTail ν` via divergence to `∞`). -/
theorem theorem2_of_monotoneOn_or_antitoneOn {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : MonotoneOn (stepLogTail ν) (Set.Ici 1) ∨ AntitoneOn (stepLogTail ν) (Set.Ici 1))
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1} = 1 ∧
      ∀ l : ℕ, 1 < l →
        (μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 0 ↔
          Summable (fun k : ℕ ↦
            Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) ∧
        (μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 1 ↔
          ¬ Summable (fun k : ℕ ↦
            Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hmono' : Monotone (stepLogTail ν) :=
    monotone_stepLogTail_of_monotoneOn_or_antitoneOn_of_tendsto hpos hmono htend
  exact ⟨theorem2_part_i hξ hpos htend,
    fun _ hl ↦ theorem2_part_ii_zero_one hξ hpos hmono' htend hl⟩

/-- When `1 < l` and `∑_{k ≥ 1} exp(-exp((l - 1) * r(k))) < ∞`, the exact equality
`(sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - l` occurs infinitely often with probability `0`. -/
theorem theorem2_sampleMax_eq_sub_zero_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l)
    (hsum : Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_)
    (theorem2_part_ii_convergent hξ hpos hmono htend hl hsum)
  exact hω.mono fun _ hn ↦ hn.le

/-- When `1 < l` and `∑_{k ≥ 1} exp(-exp((l - 1) * r(k))) < ∞`, the negative-offset record-hit
events `maxHitEvent ξ ν (-(l : ℤ)) n` occur infinitely often with probability `0`. -/
theorem measure_limsup_maxHitEvent_neg_eq_zero_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l)
    (hsum : Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ (Filter.limsup (maxHitEvent ξ ν (-(l : ℤ))) atTop) = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_)
    (theorem2_sampleMax_eq_sub_zero_of_summable hξ hpos hmono htend hl hsum)
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hω.mono fun n hn ↦ ?_
  have heq := maxHitEvent_subset_sampleMax_eq ξ ν (-(l : ℤ)) n hn
  simpa only [Set.mem_ofPred_eq, sub_eq_add_neg] using heq

end LowerEnvelopeAsymptotics

/-! ### 4. Almost-Sure Lower Stability (`liminf (\bar{ξ}_n - a_n) = -1`) -/

section LowerStabilityCriterion

/-- Measurability of `{ω : Ω | ∃ᶠ n in atTop, P n (sampleMax ξ n ω)}` whenever every coordinate
`ξ i` is measurable. -/
theorem measurableSet_frequently_sampleMax_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} (hξ : ∀ i : ℕ, Measurable (ξ i)) (P : ℕ → ℕ → Prop) :
    MeasurableSet {ω : Ω | ∃ᶠ n in atTop, P n (sampleMax ξ n ω)} := by
  have hset : {ω : Ω | ∃ᶠ n in atTop, P n (sampleMax ξ n ω)} =
      Filter.limsup (fun n : ℕ ↦ sampleMax ξ n ⁻¹' {m : ℕ | P n m}) atTop := by
    ext ω
    change (∃ᶠ n in atTop, ω ∈ sampleMax ξ n ⁻¹' {m : ℕ | P n m}) ↔
      ω ∈ Filter.limsup (fun n : ℕ ↦ sampleMax ξ n ⁻¹' {m : ℕ | P n m}) atTop
    exact mem_limsup_iff_frequently_mem.symm
  rw [hset, limsup_eq_iInf_iSup_of_nat]
  exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
    MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ n)

/-- Equivalence `μ s = 1 ↔ ∀ᵐ ω ∂μ, ω ∈ s` for a measurable event `s` in a probability space. -/
private lemma prob_eq_one_iff_ae_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ s = 1 ↔ ∀ᵐ ω ∂μ, ω ∈ s := by
  rw [ae_iff]
  change μ s = 1 ↔ μ sᶜ = 0
  rw [prob_compl_eq_one_sub hs]
  exact ⟨fun h ↦ by rw [h, tsub_self],
    fun h ↦ le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h)⟩

/-- Pointwise characterization of `liminf ((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)) = -1` in
`EReal` in terms of finite visitation of `≤ a_n - 2` and infinite visitation of `≤ a_n - 1`. -/
private lemma liminf_sampleMax_sub_charLevel_eq_neg_one_iff {Ω : Type*}
    (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (ω : Ω) :
    Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-1 : ℝ) : EReal) ↔
      (¬ ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 2) ∧
        (∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1) := by
  let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)
  have hfun : (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) =
      fun n : ℕ ↦ ((u n : ℝ) : EReal) := by
    ext n; dsimp only [u]; push_cast; rfl
  have hneg1 : ((-1 : ℝ) : EReal) = (((-1 : ℤ) : ℝ) : EReal) := by norm_num
  rw [hfun, hneg1, ereal_liminf_intCast_eq_coe_iff_le u (-1), not_frequently]
  refine and_congr (eventually_congr (Eventually.of_forall fun n ↦ ?_))
    (frequently_congr (Eventually.of_forall fun n ↦ ?_))
  · dsimp only [u]; omega
  · dsimp only [u]; omega

/-- Almost-everywhere formulation of the lower-stability criterion:
`(∀ᵐ ω ∂μ, liminf (sampleMax ξ n ω - charLevel ν n) = -1)` holds if and only if
`∑_{k ≥ 1} exp(-exp(stepLogTail ν k)) < ∞`. -/
theorem ae_theoremA_part_ii {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    (∀ᵐ ω ∂μ, Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-1 : ℝ) : EReal)) ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let E₁ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1}
  let E₂ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 2}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_frequently_sampleMax_of_measurable hξ.measurable
      (fun n m ↦ (m : ℤ) ≤ (charLevel ν n : ℤ) - 1)
  have hcompl_E₂ : {ω : Ω | ¬ ω ∉ E₂} = E₂ := by
    ext ω; simp only [Set.mem_ofPred_eq, not_not]
  constructor
  · intro hae
    by_contra hdiv
    have hdiv2 : ¬ Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
      simpa using hdiv
    have hμE₂_one : μ E₂ = 1 :=
      theorem2_part_ii_divergent hξ hpos hmono htend one_lt_two hdiv2
    have hae_not_E₂ : ∀ᵐ ω ∂μ, ω ∉ E₂ :=
      hae.mono fun ω hω ↦ ((liminf_sampleMax_sub_charLevel_eq_neg_one_iff ξ ν ω).mp hω).1
    have hμE₂_zero : μ E₂ = 0 := by
      have h0 := ae_iff.mp hae_not_E₂
      rwa [hcompl_E₂] at h0
    exact zero_ne_one (hμE₂_zero ▸ hμE₂_one)
  · intro hsum
    have hsum2 : Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
      simpa using hsum
    have hμE₂_zero : μ E₂ = 0 :=
      theorem2_part_ii_convergent hξ hpos hmono htend one_lt_two hsum2
    have hae_not_E₂ : ∀ᵐ ω ∂μ, ω ∉ E₂ := by
      rw [ae_iff, hcompl_E₂]
      exact hμE₂_zero
    have hae_E₁ : ∀ᵐ ω ∂μ, ω ∈ E₁ :=
      (prob_eq_one_iff_ae_of_measurableSet hE₁_meas).mp (theorem2_part_i hξ hpos htend)
    exact (hae_not_E₂.and hae_E₁).mono fun ω hω ↦
      (liminf_sampleMax_sub_charLevel_eq_neg_one_iff ξ ν ω).mpr hω

/-- Necessary and sufficient condition for almost-sure lower stability
`μ {ω | liminf_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = -1} = 1`: convergence of the
double-exponential series `∑_{k ≥ 1} exp(-exp(stepLogTail ν k))`. -/
theorem theoremA_part_ii {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-1 : ℝ) : EReal)} = 1 ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let E₁ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1}
  let E₂ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 2}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_frequently_sampleMax_of_measurable hξ.measurable
      (fun n m ↦ (m : ℤ) ≤ (charLevel ν n : ℤ) - 1)
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_frequently_sampleMax_of_measurable hξ.measurable
      (fun n m ↦ (m : ℤ) ≤ (charLevel ν n : ℤ) - 2)
  have hset_eq :
      {ω : Ω | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
          atTop = ((-1 : ℝ) : EReal)} =
        E₂ᶜ ∩ E₁ := by
    ext ω
    exact liminf_sampleMax_sub_charLevel_eq_neg_one_iff ξ ν ω
  have hmeas : MeasurableSet
      {ω : Ω | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
          atTop = ((-1 : ℝ) : EReal)} := by
    rw [hset_eq]
    exact hE₂_meas.compl.inter hE₁_meas
  rw [prob_eq_one_iff_ae_of_measurableSet hmeas]
  exact ae_theoremA_part_ii hξ hpos hmono htend

/-- Lower-stability criterion under monotonicity of `stepLogTail ν` on `[1, ∞)` in either
direction. -/
theorem theoremA_part_ii_of_monotoneOn_or_antitoneOn {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : MonotoneOn (stepLogTail ν) (Set.Ici 1) ∨ AntitoneOn (stepLogTail ν) (Set.Ici 1))
    (htend : Tendsto (stepLogTail ν) atTop atTop) :
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-1 : ℝ) : EReal)} = 1 ↔
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  exact theoremA_part_ii hξ hpos
    (monotone_stepLogTail_of_monotoneOn_or_antitoneOn_of_tendsto hpos hmono htend) htend

end LowerStabilityCriterion

end Papers.arxiv_2503_20487
