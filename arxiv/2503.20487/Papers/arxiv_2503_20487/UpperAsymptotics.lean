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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.RecordHits

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage

/-!
# Almost Sure Upper Asymptotics and Exact Upper Record Hits of Discrete Partial Maxima

This module establishes the almost sure upper asymptotic behavior and exact shifted-quantile
hitting criteria for partial maxima $\bar{\xi}_n = \max_{0 \le i < n} \xi_i$ of independent
identically distributed discrete random variables supported on $\mathbb{N}$, in Lean with standard
axioms.

Combining the record-hit divergence and pairwise correlation bounds on
$A_n = \{\xi_{n-1} = \bar{\xi}_n = a_n + l\}$ with the Kochen–Stone lower bound, the Hewitt–Savage
exchangeable zero-one law, and a level-block Barndorff-Nielsen upper-envelope summability bound, we
establish:

* Exact recurrent hitting $\mathbb{P}(\bar{\xi}_n = a_n + l \text{ i.o.}) = 1$ for $l \in \{0, 1\}$,
  and the zero-one series criterion in terms of $\sum_{k \ge 1} \exp(-(l - 1) r(k))$ for $l > 1$.
* The necessary and sufficient series criterion $\sum_{k \ge 1} \exp(-r(k)) < \infty$ for upper
  relative stability $\mathbb{P}(\limsup_{n \to \infty} (\bar{\xi}_n - a_n) = 1) = 1$, together
  with its fast-tail logarithmic specialization $r(k) = C \log k + o(\log \log k)$ ($C > 1$).
* Upper integer `limsup` stabilization $\limsup_{n \to \infty} (\bar{\xi}_n - a_n) = m$ and
  recurrent hitting of all intermediate shifts $0 \le l \le m$ when $\sum_{k \ge 1} \exp(-j r(k))$
  converges at $j = m$ and diverges at $j = m - 1$, as well as recurrent hitting of every $l \ge 0$
  when the series diverges for all $j \ge 0$.

## Main declarations

* `Papers.arxiv_2503_20487.measure_limsup_maxHitEvent_eq_one_of_not_summable`,
  `Papers.arxiv_2503_20487.measure_frequently_sampleMax_eq_charLevel_add_of_not_summable`:
  zero-one upgrade from divergent record-hit probabilities to almost sure infinitely-often hits.
* `Papers.arxiv_2503_20487.summable_measureReal_Ici_charLevel_add_of_summable`,
  `Papers.arxiv_2503_20487.measure_frequently_charLevel_add_le_sampleMax_eq_zero_of_summable`:
  level-block tail summability and upper-envelope Borel–Cantelli vanishing.
* `Papers.arxiv_2503_20487.theorem1_part_i`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_divergent`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_convergent_ge`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_convergent`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_zero_one`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_eq_zero_iff`,
  `Papers.arxiv_2503_20487.theorem1_part_ii_eq_one_iff`: exact upper hitting zero-one dichotomy.
* `Papers.arxiv_2503_20487.theoremA_part_i`, `Papers.arxiv_2503_20487.theoremA_part_i_ae`,
  `Papers.arxiv_2503_20487.remark1b_upper`: upper relative stability criterion and logarithmic
  fast-tail specialization.
* `Papers.arxiv_2503_20487.corollary1_limsup`, `Papers.arxiv_2503_20487.corollary1_limsup_ae`,
  `Papers.arxiv_2503_20487.corollary1_nonneg_hits`,
  `Papers.arxiv_2503_20487.corollary1_nonneg_hits_int`,
  `Papers.arxiv_2503_20487.summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul`: integer
  `limsup` stabilization, nonnegative shift recurrence, and double-exponential tail bridge.
* `Papers.arxiv_2503_20487.remark3_forall_nonneg_hits`,
  `Papers.arxiv_2503_20487.remark3_forall_nonneg_hits_int`: universal nonnegative shift hitting
  when $\sum_{k \ge 1} \exp(-j r(k))$ diverges for all $j \ge 0$.

## Source correspondence

* `main.tex`:
  - Section 1, Theorem A(i), Eq. (4): `theoremA_part_i`, `theoremA_part_i_ae`.
  - Section 1, Remark 1(b), upper part: `remark1b_upper`.
  - Section 1, Theorem 1, Eq. (6)–(7) and Section 2
    proof (Eq. (25)–(28)): `theorem1_part_i`,
    `theorem1_part_ii_divergent`, `theorem1_part_ii_convergent_ge`, `theorem1_part_ii_convergent`,
    `theorem1_part_ii_zero_one`, `theorem1_part_ii_eq_zero_iff`, `theorem1_part_ii_eq_one_iff`.
  - Section 1, Corollary 1, Eq. (8)–(9), upper part:
    `corollary1_limsup`, `corollary1_limsup_ae`, `corollary1_nonneg_hits`,
    `corollary1_nonneg_hits_int`, `summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul`.
  - Section 2, Remark 3: `remark3_forall_nonneg_hits`,
    `remark3_forall_nonneg_hits_int`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

section RecordHitZeroOneAndUpperEnvelope

private lemma sampleMax_coord_permReindex_eq_of_ge' {π : Equiv.Perm ℕ} {N : ℕ}
    (hπ : ∀ k : ℕ, N ≤ k → π k = k) {n : ℕ} (hn : N ≤ n) (x : ℕ → ℕ) :
    sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n (TauCeti.Probability.permReindex π x) =
      sampleMax (fun i (p : ℕ → ℕ) ↦ p i) n x := by
  rw [sampleMax_def, sampleMax_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
  · have hi_lt : i < n := Finset.mem_range.mp hi
    have hπi_lt : π i < n := by
      by_contra! hge
      have heq : π i = i := π.injective (hπ (π i) (hn.trans hge))
      omega
    exact Finset.le_sup (f := fun k ↦ x k) (Finset.mem_range.mpr hπi_lt)
  · have hj_lt : j < n := Finset.mem_range.mp hj
    have hsymm_lt : π.symm j < n := by
      by_contra! hge
      have hfix : π (π.symm j) = π.symm j := hπ (π.symm j) (hn.trans hge)
      rw [π.apply_symm_apply] at hfix
      omega
    have hle := Finset.le_sup (f := fun k ↦ x (π k)) (Finset.mem_range.mpr hsymm_lt)
    change x j ≤ (Finset.range n).sup (fun k ↦ x (π k))
    simpa only [Equiv.apply_symm_apply] using hle

private lemma measurableSet_exchangeableSigma_limsup_maxHitEvent (ν : Measure ℕ) (l : ℤ) :
    MeasurableSet[TauCeti.Probability.exchangeableSigma ℕ]
      (Filter.limsup (maxHitEvent (fun i (p : ℕ → ℕ) ↦ p i) ν l) atTop) := by
  let coord : ℕ → (ℕ → ℕ) → ℕ := fun i p ↦ p i
  have hs_meas : MeasurableSet (Filter.limsup (maxHitEvent coord ν l) atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
      measurableSet_maxHitEvent (fun i ↦ measurable_pi_apply i) ν l n
  refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex hs_meas
    fun π hπ ↦ ?_
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hπ
  ext x
  rw [Set.mem_preimage, mem_limsup_iff_frequently_mem, mem_limsup_iff_frequently_mem]
  refine frequently_congr ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := by omega
  have hcoord : TauCeti.Probability.permReindex (α := ℕ) π x (n - 1) = x (n - 1) :=
    congrArg x (hN (n - 1) (by omega))
  have hsup :
      sampleMax coord n (TauCeti.Probability.permReindex (α := ℕ) π x) = sampleMax coord n x :=
    sampleMax_coord_permReindex_eq_of_ge' hN (by omega) x
  change TauCeti.Probability.permReindex (α := ℕ) π x ∈ maxHitEvent coord ν l n ↔
    x ∈ maxHitEvent coord ν l n
  rw [mem_maxHitEvent_iff, mem_maxHitEvent_iff]
  change (1 ≤ n ∧
      (TauCeti.Probability.permReindex (α := ℕ) π x (n - 1) : ℤ) = (charLevel ν n : ℤ) + l ∧
      (sampleMax coord n (TauCeti.Probability.permReindex (α := ℕ) π x) : ℤ) =
        (charLevel ν n : ℤ) + l) ↔
    (1 ≤ n ∧ (x (n - 1) : ℤ) = (charLevel ν n : ℤ) + l ∧
      (sampleMax coord n x : ℤ) = (charLevel ν n : ℤ) + l)
  rw [hcoord, hsup]

/-- Whenever the record-hit probabilities `μ.real (maxHitEvent ξ ν l n)` (`l : ℕ`) form a divergent
series, the record-hit event `maxHitEvent ξ ν l n` occurs infinitely often with probability `1`. -/
theorem measure_limsup_maxHitEvent_eq_one_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0) (l : ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (maxHitEvent ξ ν (l : ℤ) n))) :
    μ (Filter.limsup (maxHitEvent ξ ν (l : ℤ)) atTop) = 1 := by
  have hdiv1 : ¬ Summable (fun n : ℕ ↦ μ.real (maxHitEvent ξ ν (l : ℤ) (n + 1))) :=
    fun h ↦ hdiv ((summable_nat_add_iff 1).mp h)
  obtain ⟨K, hK_pos, hlimsup⟩ := lemma3_second_moment_bound hξ hpos l
  have hliminf := liminf_doubleSum_div_sq_le_two_mul_of_limsup_pairSum_le hdiv1 hlimsup
  let coord : ℕ → (ℕ → ℕ) → ℕ := fun i p ↦ p i
  have hstep : ∀ n : ℕ,
      maxHitEvent ξ ν (l : ℤ) n = (fun ω i ↦ ξ i ω) ⁻¹' maxHitEvent coord ν (l : ℤ) n := fun n ↦ by
    ext ω
    change ω ∈ maxHitEvent ξ ν (l : ℤ) n ↔ (fun i ↦ ξ i ω) ∈ maxHitEvent coord ν (l : ℤ) n
    simp only [mem_maxHitEvent_iff, sampleMax_def, coord]
  have heq :
      Filter.limsup (maxHitEvent ξ ν (l : ℤ)) atTop =
        (fun ω i ↦ ξ i ω) ⁻¹' Filter.limsup (maxHitEvent coord ν (l : ℤ)) atTop := by
    rw [limsup_eq_iInf_iSup_of_nat, limsup_eq_iInf_iSup_of_nat]
    simp only [iInf_eq_iInter, iSup_eq_iUnion, Set.preimage_iInter, Set.preimage_iUnion, hstep]
  exact remark2_exchangeable_zero_one hξ
    (fun n _ ↦ measurableSet_maxHitEvent hξ.measurable ν (l : ℤ) n)
    (measurableSet_exchangeableSigma_limsup_maxHitEvent ν (l : ℤ))
    heq hdiv1 (mul_pos zero_lt_two hK_pos) hliminf

/-- Whenever `∑_n μ.real (maxHitEvent ξ ν l n)` diverges (`l : ℕ`), the partial maximum
`sampleMax ξ n ω` hits `charLevel ν n + l` infinitely often with probability `1`. -/
theorem measure_frequently_sampleMax_eq_charLevel_add_of_not_summable
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0) (l : ℕ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (maxHitEvent ξ ν (l : ℤ) n))) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have h1 := measure_limsup_maxHitEvent_eq_one_of_not_summable hξ hpos l hdiv
  have hsub :
      Filter.limsup (maxHitEvent ξ ν (l : ℤ)) atTop ⊆
        {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} := fun ω hω ↦ by
    rw [mem_limsup_iff_frequently_mem] at hω
    exact hω.mono fun n hn ↦ by
      have heq := maxHitEvent_subset_sampleMax_eq ξ ν (l : ℤ) n hn
      exact_mod_cast heq
  exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)

/-- Under non-decreasing step hazards `stepLogTail ν` and `1 ≤ l`, convergence of
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` implies convergence of the sample-indexed upper tails
`∑_{n ≥ 1} ν.real (Set.Ici (charLevel ν n + l))`. -/
theorem summable_measureReal_Ici_charLevel_add_of_summable {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) {l : ℕ} (hl : 1 ≤ l)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    Summable (fun n : ℕ ↦ ν.real (Set.Ici (charLevel ν (n + 1) + l))) := by
  rw [summable_iff_summable_sum_Ico_firstIndex hpos
    (f := fun n ↦ ν.real (Set.Ici (charLevel ν n + l))) (fun _ ↦ measureReal_nonneg)]
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
  have hsum_k0 : Summable (fun k : ℕ ↦ Real.exp (-(l - 1 : ℝ) * stepLogTail ν k)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hcast] using hsum
  have hsum_R := (summable_exp_neg_cumLogTail_add_iff hmono hl).mpr hsum_k0
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (fun k ↦ ?_) hsum_R
  have hcongr : ∀ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
      ν.real (Set.Ici (charLevel ν n + l)) = Real.exp (-cumLogTail ν (k + l)) := fun n hn ↦ by
    have hmem : n ∈ levelSet ν k := by
      rw [levelSet_eq_coe_Ico_firstIndex hpos k]
      exact hn
    rw [(mem_levelSet_iff.mp hmem).2, ← exp_neg_cumLogTail hpos (k + l)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hmono_idx := monotone_firstIndex hpos (Nat.le_succ k)
  have hcard_le : ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) ≤
      Real.exp (cumLogTail ν (k + 1)) := by
    rw [Nat.card_Ico, Nat.cast_sub hmono_idx, firstIndex_def]
    have hceil := Nat.ceil_lt_add_one (Real.exp_pos (cumLogTail ν (k + 1))).le
    have hpos_idx : (1 : ℝ) ≤ (firstIndex ν k : ℝ) := Nat.one_le_cast.mpr (firstIndex_pos ν k)
    linarith
  calc ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) *
          Real.exp (-cumLogTail ν (k + l))
      ≤ Real.exp (cumLogTail ν (k + 1)) * Real.exp (-cumLogTail ν (k + l)) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ = Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1)) := by
        rw [mul_comm, ← Real.exp_add]

/-- Upper-envelope Borel–Cantelli vanishing for discrete partial maxima: if
`∑_{n ≥ 1} ν.real (Set.Ici (charLevel ν n + l)) < ∞`, then
`μ {ω | ∃ᶠ n in atTop, charLevel ν n + l ≤ sampleMax ξ n ω} = 0`. -/
theorem measure_frequently_charLevel_add_le_sampleMax_eq_zero_of_summable
    {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0) (l : ℕ)
    (hsum : Summable (fun n : ℕ ↦ ν.real (Set.Ici (charLevel ν (n + 1) + l)))) :
    μ {ω : Ω | ∃ᶠ n in atTop, charLevel ν n + l ≤ sampleMax ξ n ω} = 0 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let B : ℕ → Set Ω := fun n ↦ {ω : Ω | charLevel ν n + l ≤ ξ (n - 1) ω}
  have hB_prob : ∀ n : ℕ,
      μ.real (B (n + 1)) = ν.real (Set.Ici (charLevel ν (n + 1) + l)) := fun n ↦ by
    have hpre : B (n + 1) = ξ n ⁻¹' Set.Ici (charLevel ν (n + 1) + l) := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hξ.measurable n) MeasurableSet.of_discrete,
      hξ.map_eq n, ← measureReal_def]
  have hB_sum : Summable (fun n : ℕ ↦ μ.real (B (n + 1))) := by
    simpa only [hB_prob] using hsum
  have hB_null : μ (Filter.limsup B atTop) = 0 := lemma1_borel_cantelli_zero hB_sum
  refine measure_mono_null (fun ω hω ↦ ?_) hB_null
  rw [mem_limsup_iff_frequently_mem]
  by_contra hnot
  rw [not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  have hchar_gt : ∀ᶠ m in atTop, sampleMax ξ N ω < charLevel ν m :=
    (tendsto_charLevel_atTop hpos).eventually_gt_atTop (sampleMax ξ N ω)
  obtain ⟨m, hm_freq, ⟨hm1, hmN⟩, hm_gt⟩ :=
    (hω.and_eventually ((eventually_ge_atTop 1).and (eventually_ge_atTop N) |>.and hchar_gt)).exists
  have hpos_lvl : 1 ≤ charLevel ν m + l := by omega
  have hex_i : ∃ i < m, charLevel ν m + l ≤ ξ i ω := by
    by_contra! hall
    have hsup_le : sampleMax ξ m ω ≤ charLevel ν m + l - 1 :=
      sampleMax_le_iff.mpr fun i hi ↦ Nat.le_sub_one_of_lt (hall i hi)
    omega
  obtain ⟨i, him, hxi⟩ := hex_i
  by_cases hiN : i < N
  · have hle_N : ξ i ω ≤ sampleMax ξ N ω := by
      rw [sampleMax_def]
      exact Finset.le_sup (f := fun j ↦ ξ j ω) (Finset.mem_range.mpr hiN)
    omega
  · have hNi : N ≤ i := Nat.le_of_not_lt hiN
    have hlt_B : ξ i ω < charLevel ν (i + 1) + l := by
      have hnotB := hN (i + 1) (by omega)
      dsimp only [B, Set.mem_ofPred_eq, Nat.add_sub_cancel] at hnotB
      exact not_le.mp hnotB
    have hmono_a : charLevel ν (i + 1) ≤ charLevel ν m :=
      monotoneOn_charLevel ν (Nat.succ_pos i) hm1 (Nat.succ_le_of_lt him)
    omega

end RecordHitZeroOneAndUpperEnvelope

section Theorem1

/-- For `l = 0` or `l = 1`, if `stepLogTail ν n → ∞`, then `sampleMax ξ n ω` equals
`charLevel ν n + l` infinitely often with probability `1`. -/
theorem theorem1_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 :=
  measure_frequently_sampleMax_eq_charLevel_add_of_not_summable hξ hpos l
    (lemma2_part_i hξ hpos htend hl)

/-- For `1 < l`, if `stepLogTail ν` is non-decreasing, `stepLogTail ν n → ∞`, and
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` diverges, then `sampleMax ξ n ω` equals
`charLevel ν n + l` infinitely often with probability `1`. -/
theorem theorem1_part_ii_divergent {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 < l)
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 := by
  have hl1 : 1 ≤ l := Nat.one_le_of_lt hl
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl1, Nat.cast_one]
  have hdiv_k0 : ¬ Summable (fun k : ℕ ↦ Real.exp (-(l - 1 : ℝ) * stepLogTail ν k)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hcast] using hdiv
  have hdiv_R : ¬ Summable (fun k : ℕ ↦ Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1))) :=
    mt (summable_exp_neg_cumLogTail_add_iff hmono hl1).mp hdiv_k0
  exact measure_frequently_sampleMax_eq_charLevel_add_of_not_summable hξ hpos l
    ((lemma2_part_ii hξ hpos htend hl).mpr hdiv_R)

/-- For `1 < l`, if `stepLogTail ν` is non-decreasing and
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` converges, then `sampleMax ξ n ω ≥ charLevel ν n + l`
occurs infinitely often with probability `0`. -/
theorem theorem1_part_ii_convergent_ge {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) {l : ℕ} (hl : 1 < l)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    μ {ω : Ω | ∃ᶠ n in atTop, charLevel ν n + l ≤ sampleMax ξ n ω} = 0 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  exact measure_frequently_charLevel_add_le_sampleMax_eq_zero_of_summable hξ hpos l
    (summable_measureReal_Ici_charLevel_add_of_summable hpos hmono (Nat.one_le_of_lt hl) hsum)

/-- For `1 < l`, if `stepLogTail ν` is non-decreasing and
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` converges, then `sampleMax ξ n ω = charLevel ν n + l`
occurs infinitely often with probability `0`. -/
theorem theorem1_part_ii_convergent {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) {l : ℕ} (hl : 1 < l)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 0 :=
  measure_mono_null (fun _ hω ↦ hω.mono fun _ hn ↦ hn.symm.le)
    (theorem1_part_ii_convergent_ge hξ hpos hmono hl hsum)

/-- Zero-one dichotomy for `1 < l`: under non-decreasing `stepLogTail ν` tending to `∞`, the
probability `μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l}` equals `0` or `1`
according to whether `∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` converges or diverges. -/
theorem theorem1_part_ii_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 < l) :
    (Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) ∧
        μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 0) ∨
      (¬ Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) ∧
        μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1) := by
  by_cases hsum : Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))
  · exact Or.inl ⟨hsum, theorem1_part_ii_convergent hξ hpos hmono hl hsum⟩
  · exact Or.inr ⟨hsum, theorem1_part_ii_divergent hξ hpos hmono htend hl hsum⟩

/-- Necessary and sufficient condition for vanishing upper hitting probability (`1 < l`):
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 0` holds if and only if
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` is summable. -/
theorem theorem1_part_ii_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 < l) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 0 ↔
      Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
  refine ⟨fun h0 ↦ ?_, theorem1_part_ii_convergent hξ hpos hmono hl⟩
  by_contra hdiv
  have h1 := theorem1_part_ii_divergent hξ hpos hmono htend hl hdiv
  exact one_ne_zero (h1.symm.trans h0)

/-- Necessary and sufficient condition for unit upper hitting probability (`1 < l`):
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1` holds if and only if
`∑_k exp(-(l - 1) * stepLogTail ν (k + 1))` diverges. -/
theorem theorem1_part_ii_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 < l) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 ↔
      ¬ Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
  refine ⟨fun h1 hsum ↦ ?_, theorem1_part_ii_divergent hξ hpos hmono htend hl⟩
  have h0 := theorem1_part_ii_convergent hξ hpos hmono hl hsum
  exact one_ne_zero (h1.symm.trans h0)

end Theorem1

section TheoremAPart1AndFastTails

private lemma limsup_sampleMax_sub_charLevel_eq_iff {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ)
    (ω : Ω) (m : ℤ) :
    Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((m : ℝ) : EReal) ↔
      (∀ᶠ n in atTop, (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) ≤ m) ∧
        (∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) = m) := by
  let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)
  have hcast :
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) =
        fun n : ℕ ↦ ((u n : ℝ) : EReal) := by
    funext n
    simp [u]
  rw [hcast, ereal_limsup_intCast_eq_coe_iff u m]

private lemma measurableSet_frequently_sampleMax_eq {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} (hξ : ∀ i : ℕ, Measurable (ξ i)) (ν : Measure ℕ) (l : ℕ) :
    MeasurableSet {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} := by
  have hset :
      {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} =
        Filter.limsup (fun n : ℕ ↦ sampleMax ξ n ⁻¹' {charLevel ν n + l}) atTop := by
    ext ω
    change (∃ᶠ n in atTop, ω ∈ sampleMax ξ n ⁻¹' {charLevel ν n + l}) ↔
      ω ∈ Filter.limsup (fun n : ℕ ↦ sampleMax ξ n ⁻¹' {charLevel ν n + l}) atTop
    exact mem_limsup_iff_frequently_mem.symm
  rw [hset, limsup_eq_iInf_iSup_of_nat]
  exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
    MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ n)

private lemma ae_of_measure_eq_one_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (h1 : μ s = 1) :
    ∀ᵐ ω ∂μ, ω ∈ s := by
  rw [ae_iff]
  change μ sᶜ = 0
  have hadd := prob_add_prob_compl hs (μ := μ)
  rw [h1] at hadd
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)

private lemma measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hae : ∀ᵐ ω ∂μ, ω ∈ s) :
    μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

/-- Almost-sure upper relative stability criterion: under non-decreasing `stepLogTail ν` tending
to `∞`, `∀ᵐ ω ∂μ, limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = 1` holds if and only if
`∑_{k ≥ 1} exp(-stepLogTail ν k) < ∞`. -/
theorem theoremA_part_i_ae {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop) :
    (∀ᵐ ω ∂μ, Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((1 : ℝ) : EReal)) ↔
      Summable (fun k : ℕ ↦ Real.exp (-stepLogTail ν (k + 1))) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  constructor
  · intro hae
    by_contra hdiv
    have hdiv2 :
        ¬ Summable (fun k : ℕ ↦ Real.exp (-((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
      simpa using hdiv
    have h1_hit := theorem1_part_ii_divergent hξ hpos hmono htend (by omega : 1 < 2) hdiv2
    have hae_hit := ae_of_measure_eq_one_of_measurableSet
      (measurableSet_frequently_sampleMax_eq hξ.measurable ν 2) h1_hit
    obtain ⟨ω, hlim, hfreq2⟩ := (hae.and hae_hit).exists
    obtain ⟨hev_le1, _⟩ :=
      (limsup_sampleMax_sub_charLevel_eq_iff ξ ν ω 1).mp (by simpa using hlim)
    obtain ⟨n, hn_eq2, hn_le1⟩ := (hfreq2.and_eventually hev_le1).exists
    omega
  · intro hsum
    have hsum2 :
        Summable (fun k : ℕ ↦ Real.exp (-((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
      simpa using hsum
    have h0_ge2 := theorem1_part_ii_convergent_ge hξ hpos hmono (by omega : 1 < 2) hsum2
    have hae_lt2 : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, sampleMax ξ n ω < charLevel ν n + 2 := by
      rw [ae_iff]
      refine (congrArg μ ?_).trans h0_ge2
      ext ω
      simp only [Set.mem_ofPred_eq, not_eventually, not_lt]
    have hae_hit1 := ae_of_measure_eq_one_of_measurableSet
      (measurableSet_frequently_sampleMax_eq hξ.measurable ν 1)
      (theorem1_part_i hξ hpos htend (Or.inr rfl))
    filter_upwards [hae_lt2, hae_hit1] with ω hlt2 hhit1
    have hiff := limsup_sampleMax_sub_charLevel_eq_iff ξ ν ω 1
    simp only [Int.cast_one] at hiff
    exact hiff.mpr ⟨hlt2.mono fun n hn ↦ by omega, hhit1.mono fun n hn ↦ by omega⟩

/-- Probability-one upper relative stability criterion: under non-decreasing `stepLogTail ν`
tending to `∞`, `μ {ω | limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = 1} = 1` holds if and
only if `∑_{k ≥ 1} exp(-stepLogTail ν k) < ∞`. -/
theorem theoremA_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop) :
    μ {ω : Ω | Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((1 : ℝ) : EReal)} = 1 ↔
      Summable (fun k : ℕ ↦ Real.exp (-stepLogTail ν (k + 1))) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  refine ⟨fun h1 ↦ ?_, fun hsum ↦ measure_eq_one_of_ae
    ((theoremA_part_i_ae hξ hpos hmono htend).mpr hsum)⟩
  by_contra hdiv
  have hdiv2 :
      ¬ Summable (fun k : ℕ ↦ Real.exp (-((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
    simpa using hdiv
  let E₂ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + 2}
  have hE₂_meas : MeasurableSet E₂ := measurableSet_frequently_sampleMax_eq hξ.measurable ν 2
  have hE₂_one : μ E₂ = 1 := theorem1_part_ii_divergent hξ hpos hmono htend (by omega : 1 < 2) hdiv2
  have hE₂_compl : μ E₂ᶜ = 0 := by
    have hadd := prob_add_prob_compl hE₂_meas (μ := μ)
    rw [hE₂_one] at hadd
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
  have hsub :
      {ω : Ω | Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((1 : ℝ) : EReal)} ⊆ E₂ᶜ := fun ω hω hω2 ↦ by
    obtain ⟨hev_le1, _⟩ :=
      (limsup_sampleMax_sub_charLevel_eq_iff ξ ν ω 1).mp (by simpa using hω)
    obtain ⟨n, hn_eq2, hn_le1⟩ := (hω2.and_eventually hev_le1).exists
    omega
  have h0 : μ {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
        ((1 : ℝ) : EReal)} = 0 := measure_mono_null hsub hE₂_compl
  exact one_ne_zero (h1.symm.trans h0)

/-- Whenever `stepLogTail ν n → ∞` and `∑_k exp(-m * stepLogTail ν (k + 1))` converges (`m : ℕ`),
the faster double-exponential series `∑_k exp(-exp(stepLogTail ν (k + 1)))` also converges. -/
theorem summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul {ν : Measure ℕ}
    (htend : Tendsto (stepLogTail ν) atTop atTop) {m : ℕ}
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-(m : ℝ) * stepLogTail ν (k + 1)))) :
    Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) := by
  have hev : ∀ᶠ k in atTop, 4 * (m : ℝ) ≤ stepLogTail ν (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually (htend.eventually_ge_atTop (4 * (m : ℝ)))
  obtain ⟨K₀, hK₀⟩ := hev.exists_forall_of_atTop
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_nat_add_iff K₀).mpr hsum)
  set x : ℝ := stepLogTail ν (k + K₀ + 1)
  have hx_ge : 4 * (m : ℝ) ≤ x := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx_nn : 0 ≤ x := by linarith
  have hhalf : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
  have hsq : (x / 2 + 1) * (x / 2 + 1) ≤ Real.exp x := by
    calc (x / 2 + 1) * (x / 2 + 1)
        ≤ Real.exp (x / 2) * Real.exp (x / 2) := mul_self_le_mul_self (by linarith) hhalf
      _ = Real.exp x := by rw [← Real.exp_add, add_halves]
  have hmx_le : (m : ℝ) * x ≤ Real.exp x := by nlinarith
  exact Real.exp_le_exp.mpr (by linarith)

/-- Fast-tail logarithmic specialization (upper part): if `stepLogTail ν` is non-decreasing and
`stepLogTail ν k = C * log k + o(log (log k))` with `1 < C`, then `stepLogTail ν k → ∞`, both
`∑_{k ≥ 1} exp(-stepLogTail ν k)` and `∑_{k ≥ 1} exp(-exp(stepLogTail ν k))` converge,
`μ {ω | limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = 1} = 1`, and
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n} = 1`. -/
theorem remark1b_upper {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) {C : ℝ} (hC : 1 < C)
    (ho : Tendsto (fun k : ℕ ↦ (stepLogTail ν k - C * Real.log k) / Real.log (Real.log k))
      atTop (𝓝 0)) :
    Tendsto (stepLogTail ν) atTop atTop ∧
      Summable (fun k : ℕ ↦ Real.exp (-stepLogTail ν (k + 1))) ∧
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) ∧
      μ {ω : Ω | Filter.limsup
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
            ((1 : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n} = 1 := by
  let c : ℝ := (1 + C) / 2
  have hc_def : c = (1 + C) / 2 := rfl
  have hc_gt1 : 1 < c := by linarith
  have hCc_pos : 0 < C - c := by linarith
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hev_ratio : ∀ᶠ k in atTop,
      -(C - c) < (stepLogTail ν k - C * Real.log k) / Real.log (Real.log k) :=
    ho.eventually (lt_mem_nhds (neg_neg_of_pos hCc_pos))
  have hev_ge : ∀ᶠ k : ℕ in atTop, c * Real.log (k : ℝ) ≤ stepLogTail ν k := by
    filter_upwards [hlog_top.eventually_gt_atTop (0 : ℝ), hlog2_top.eventually_gt_atTop (0 : ℝ),
      hev_ratio] with k hlog_pos hlog2_pos hrat
    have hlog2_le_log : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hsub_gt :
        -(C - c) * Real.log (Real.log (k : ℝ)) < stepLogTail ν k - C * Real.log (k : ℝ) :=
      (lt_div_iff₀ hlog2_pos).mp hrat
    have hmul_le : (C - c) * Real.log (Real.log (k : ℝ)) ≤ (C - c) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2_le_log hCc_pos.le
    linarith
  have htend : Tendsto (stepLogTail ν) atTop atTop :=
    tendsto_atTop_mono' atTop hev_ge (hlog_top.const_mul_atTop (by positivity))
  have hsum_r : Summable (fun k : ℕ ↦ Real.exp (-stepLogTail ν (k + 1))) := by
    obtain ⟨K₀, hK₀⟩ := hev_ge.exists_forall_of_atTop
    rw [← summable_nat_add_iff K₀]
    have hp_base : Summable (fun n : ℕ ↦ ((n : ℝ) ^ c)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hc_gt1
    have hp_shift : Summable (fun k : ℕ ↦ (((k + K₀ + 1 : ℕ) : ℝ) ^ c)⁻¹) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff (K₀ + 1)).mpr hp_base
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hp_shift
    have hge_c : c * Real.log ((k + K₀ + 1 : ℕ) : ℝ) ≤ stepLogTail ν (k + K₀ + 1) :=
      hK₀ (k + K₀ + 1) (by omega)
    have hpos_cast : (0 : ℝ) < ((k + K₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc Real.exp (-stepLogTail ν (k + K₀ + 1))
        ≤ Real.exp (-(c * Real.log ((k + K₀ + 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hge_c)
      _ = (Real.exp (Real.log ((k + K₀ + 1 : ℕ) : ℝ) * c))⁻¹ := by
          rw [Real.exp_neg, mul_comm]
      _ = (((k + K₀ + 1 : ℕ) : ℝ) ^ c)⁻¹ := by
          rw [← Real.rpow_def_of_pos hpos_cast]
  have hsum_exp : Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) := by
    refine summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul htend (m := 1) ?_
    simpa using hsum_r
  have hlim1 := (theoremA_part_i hξ hpos hmono htend).mpr hsum_r
  have hhit0 : μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n} = 1 := by
    simpa only [Nat.add_zero] using theorem1_part_i hξ hpos htend (Or.inl rfl)
  exact ⟨htend, hsum_r, hsum_exp, hlim1, hhit0⟩

end TheoremAPart1AndFastTails

section Corollary1UpperAndRemark3

/-- Almost-sure integer `limsup` stabilization (`1 ≤ m`): if `stepLogTail ν` is non-decreasing,
`stepLogTail ν n → ∞`, `∑_k exp(-m * stepLogTail ν (k + 1))` converges, and
`∑_k exp(-(m - 1) * stepLogTail ν (k + 1))` diverges, then almost surely
`limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = m`. -/
theorem corollary1_limsup_ae {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-(m : ℝ) * stepLogTail ν (k + 1))))
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    ∀ᵐ ω ∂μ, Filter.limsup
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
        ((m : ℝ) : EReal) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hsum_succ :
      Summable (fun k : ℕ ↦ Real.exp (-(((m + 1) - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
    simpa using hsum
  have h0_ge := theorem1_part_ii_convergent_ge hξ hpos hmono (by omega : 1 < m + 1) hsum_succ
  have hae_lt : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, sampleMax ξ n ω < charLevel ν n + (m + 1) := by
    rw [ae_iff]
    refine (congrArg μ ?_).trans h0_ge
    ext ω
    simp only [Set.mem_ofPred_eq, not_eventually, not_lt]
  have h1_hit : μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + m} = 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm_gt1
    · exact theorem1_part_i hξ hpos htend (Or.inr rfl)
    · exact theorem1_part_ii_divergent hξ hpos hmono htend hm_gt1 hdiv
  have hae_hit := ae_of_measure_eq_one_of_measurableSet
    (measurableSet_frequently_sampleMax_eq hξ.measurable ν m) h1_hit
  filter_upwards [hae_lt, hae_hit] with ω hlt hhit
  have hiff := limsup_sampleMax_sub_charLevel_eq_iff ξ ν ω (m : ℤ)
  simp only [Int.cast_natCast] at hiff
  exact hiff.mpr ⟨hlt.mono fun n hn ↦ by omega, hhit.mono fun n hn ↦ by omega⟩

/-- Probability-one integer `limsup` stabilization (`1 ≤ m`): if `stepLogTail ν` is
non-decreasing, `stepLogTail ν n → ∞`, `∑_k exp(-m * stepLogTail ν (k + 1))` converges, and
`∑_k exp(-(m - 1) * stepLogTail ν (k + 1))` diverges, then
`μ {ω | limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = m} = 1`. -/
theorem corollary1_limsup {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-(m : ℝ) * stepLogTail ν (k + 1))))
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    μ {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
        ((m : ℝ) : EReal)} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  exact measure_eq_one_of_ae (corollary1_limsup_ae hξ hpos hmono htend hm hsum hdiv)

/-- Whenever `stepLogTail ν` is non-decreasing, `stepLogTail ν n → ∞`, and
`∑_k exp(-(m - 1) * stepLogTail ν (k + 1))` diverges, every nonnegative shift `l ≤ m` satisfies
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1`. -/
theorem corollary1_nonneg_hits {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop) {m : ℕ}
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))
    {l : ℕ} (hl : l ≤ m) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  by_cases hl1 : l ≤ 1
  · exact theorem1_part_i hξ hpos htend (by omega)
  · have hl_gt1 : 1 < l := Nat.lt_of_not_ge hl1
    have hdiv_l :
        ¬ Summable (fun k : ℕ ↦ Real.exp (-((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))) := by
      intro hsum_l
      refine hdiv (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hsum_l)
      have hsub_le : ((l - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le_sub_right hl 1)
      have hr_nn : 0 ≤ stepLogTail ν (k + 1) := stepLogTail_nonneg hpos (k + 1)
      have hmul := mul_le_mul_of_nonneg_right hsub_le hr_nn
      exact Real.exp_le_exp.mpr (by linarith)
    exact theorem1_part_ii_divergent hξ hpos hmono htend hl_gt1 hdiv_l

/-- Signed-integer formulation of `corollary1_nonneg_hits`: for every `l : ℤ` with `0 ≤ l` and
`l ≤ m`, `μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1`. -/
theorem corollary1_nonneg_hits_int {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop) {m : ℕ}
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))
    {l : ℤ} (hl0 : 0 ≤ l) (hlm : l ≤ (m : ℤ)) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  lift l to ℕ using hl0
  have hlm_nat : l ≤ m := Int.ofNat_le.mp hlm
  convert corollary1_nonneg_hits hξ hpos hmono htend hdiv hlm_nat using 2
  ext ω
  exact frequently_congr (Eventually.of_forall fun n ↦ by norm_cast)

/-- If `stepLogTail ν` is non-decreasing, `stepLogTail ν n → ∞`, and
`∑_k exp(-j * stepLogTail ν (k + 1))` diverges for every `j : ℕ`, then for every `l : ℕ`,
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1`. -/
theorem remark3_forall_nonneg_hits {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    (hdiv : ∀ j : ℕ, ¬ Summable (fun k : ℕ ↦ Real.exp (-(j : ℝ) * stepLogTail ν (k + 1))))
    (l : ℕ) :
    μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1 := by
  by_cases hl1 : l ≤ 1
  · exact theorem1_part_i hξ hpos htend (by omega)
  · exact theorem1_part_ii_divergent hξ hpos hmono htend (Nat.lt_of_not_ge hl1) (hdiv (l - 1))

/-- Signed-integer formulation of `remark3_forall_nonneg_hits`: for every `l : ℤ` with `0 ≤ l`,
`μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1`. -/
theorem remark3_forall_nonneg_hits_int {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    (hdiv : ∀ j : ℕ, ¬ Summable (fun k : ℕ ↦ Real.exp (-(j : ℝ) * stepLogTail ν (k + 1))))
    {l : ℤ} (hl : 0 ≤ l) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  lift l to ℕ using hl
  convert remark3_forall_nonneg_hits hξ hpos hmono htend hdiv l using 2
  ext ω
  exact frequently_congr (Eventually.of_forall fun n ↦ by norm_cast)

end Corollary1UpperAndRemark3

end Papers.arxiv_2503_20487
