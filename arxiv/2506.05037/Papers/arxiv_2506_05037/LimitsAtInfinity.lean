module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.MediansAndRelativeCap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pointwise Limits at Infinity Outside `(s, p)`-Thin Sets

This module formalizes pointwise limits at infinity outside exceptional sets, $(s, p)$-thin sets
at infinity with respect to variational relative capacity, the equivalence between median
convergence and pointwise convergence at infinity for quasicontinuous Hajłasz–Sobolev functions,
and the main limit-at-infinity theorems for $\dot{M}^{s,p}(X)$ and $M^{s,p}(X)$, in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».HasLimitAtInfinityOutside`,
  `Papers.«arxiv-2506.05037».HasLimitAtInfinityOutside.mono`,
  `Papers.«arxiv-2506.05037».HasLimitAtInfinityOutside.unique_of_unbounded`:
  pointwise convergence at infinity outside an exceptional set and uniqueness when the complement
  is unbounded.
* `Papers.«arxiv-2506.05037».IsSPThinAtInfinity`,
  `Papers.«arxiv-2506.05037».isSPThinAtInfinity_iff_tsum_ne_top`,
  `Papers.«arxiv-2506.05037».IsSPThinAtInfinity.mono`,
  `Papers.«arxiv-2506.05037».IsSPThinAtInfinity.empty`:
  $(s, p)$-thin sets at infinity, summability characterization, monotonicity, and emptiness.
* `Papers.«arxiv-2506.05037».isSPThinAtInfinity_of_preconnected_of_lt`,
  `Papers.«arxiv-2506.05037».exists_not_mem_dist_gt_of_isSPThinAtInfinity`,
  `Papers.«arxiv-2506.05037».unique_limit_of_isSPThinAtInfinity`:
  triviality of $(s, p)$-thinness on preconnected spaces when $sp > Q$ and unboundedness of
  complements (with limit uniqueness) when $sp \le \sigma$.
* `Papers.«arxiv-2506.05037».tendsto_median_annulus_of_hasLimitAtInfinityOutside`:
  pointwise convergence at infinity outside an $(s, p)$-thin set implies convergence of medians
  along $\kappa$-annuli when $sp \le \sigma$.
* `Papers.«arxiv-2506.05037».exists_antitone_pos_tendsto_zero_summable_div_rpow`:
  Klein–Koskela–Nguyen sequence lemma for nonnegative summable series.
* `Papers.«arxiv-2506.05037».exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_tendsto_median`:
  convergence of medians along $\kappa$-annuli implies pointwise convergence outside an
  $(s, p)$-thin set for quasicontinuous functions in $\dot{M}^{s,p}(X)$.
* `Papers.«arxiv-2506.05037».median_annulus_two_example`,
  `Papers.«arxiv-2506.05037».not_memDotHajlasz_example_of_le`,
  `Papers.«arxiv-2506.05037».isSPThinAtInfinity_univ_example_of_gt`:
  real-line benchmark example illustrating sharpness of $sp \le \sigma$ and $sp > Q$.
* `Papers.«arxiv-2506.05037».exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz`,
  `Papers.«arxiv-2506.05037».exists_isSPThinAtInfinity_hasLimitZeroAtInfinityOutside_of_memHajlasz`:
  existence and basepoint independence of limits at infinity outside $(s, p)$-thin sets for
  quasicontinuous functions in $\dot{M}^{s,p}(X)$ ($sp < \sigma$) and $M^{s,p}(X)$ (limit $0$).

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 7 (`s.thin`): `d.conv`,
  `sp thiness`, `r.neg`, `r.pos`, `t.p_implies_m`, `lm-Klein-original`, `l5`, `e.exe`, `t.main`,
  and `t.main_Lp`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Pointwise Limits at Infinity Outside Exceptional Sets -/

section PointwiseLimit

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise limit at infinity of `u : X → EReal` with basepoint `O` outside an exceptional set
`E`: for every `ε > 0`, there is `N : ℕ` such that every `x ∉ E` with `dist x O > N` has finite
value `u x` within `ε` of `c`. -/
def HasLimitAtInfinityOutside (u : X → EReal) (O : X) (E : Set X) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∉ E, (N : ℝ) < dist x O →
    u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ |(u x).toReal - c| < ε

lemma hasLimitAtInfinityOutside_def (u : X → EReal) (O : X) (E : Set X) (c : ℝ) :
    HasLimitAtInfinityOutside u O E c =
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∉ E, (N : ℝ) < dist x O →
        u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ |(u x).toReal - c| < ε) :=
  rfl

@[grind =]
lemma hasLimitAtInfinityOutside_iff {u : X → EReal} {O : X} {E : Set X} {c : ℝ} :
    HasLimitAtInfinityOutside u O E c ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∉ E, (N : ℝ) < dist x O →
        u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ |(u x).toReal - c| < ε :=
  Iff.rfl

/-- Enlarging the exceptional set preserves `HasLimitAtInfinityOutside`. -/
theorem HasLimitAtInfinityOutside.mono {u : X → EReal} {O : X} {E₁ E₂ : Set X} {c : ℝ}
    (hE : E₁ ⊆ E₂) (hlim : HasLimitAtInfinityOutside u O E₁ c) :
    HasLimitAtInfinityOutside u O E₂ c := by
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  exact ⟨N, fun x hx hdist ↦ hN x (fun hx₁ ↦ hx (hE hx₁)) hdist⟩

/-- If `Eᶜ` is unbounded from `O`, then the limit in `HasLimitAtInfinityOutside` is unique. -/
theorem HasLimitAtInfinityOutside.unique_of_unbounded {u : X → EReal} {O : X} {E : Set X}
    {c₁ c₂ : ℝ} (h₁ : HasLimitAtInfinityOutside u O E c₁)
    (h₂ : HasLimitAtInfinityOutside u O E c₂)
    (hunb : ∀ N : ℕ, ∃ x ∉ E, (N : ℝ) < dist x O) : c₁ = c₂ := by
  by_contra hne
  let ε : ℝ := |c₁ - c₂| / 2
  have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨N₁, hN₁⟩ := h₁ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  obtain ⟨x, hxE, hx_dist⟩ := hunb (max N₁ N₂)
  have hdist₁ : (N₁ : ℝ) < dist x O :=
    lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left N₁ N₂)) hx_dist
  have hdist₂ : (N₂ : ℝ) < dist x O :=
    lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right N₁ N₂)) hx_dist
  have hc₁ := (hN₁ x hxE hdist₁).2.2
  have hc₂ := (hN₂ x hxE hdist₂).2.2
  have htri : |c₁ - c₂| ≤ |(u x).toReal - c₁| + |(u x).toReal - c₂| := by
    rw [abs_sub_comm (u x).toReal c₁]
    exact abs_sub_le c₁ (u x).toReal c₂
  have hlt : |c₁ - c₂| < 2 * ε := by linarith
  dsimp only [ε] at hlt
  linarith

end PointwiseLimit

/-! ### 2. `(s, p)`-Thinness at Infinity -/

section SPThinness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A set `E` is `(s, p)`-thin at infinity (with basepoint `O` and scaling `κ`) if for every
`Λ > 1`, the tail sums `∑_{j ≥ m} relCap s p μ (E ∩ A_{κ^j}(O)) (Λ A_{κ^j}(O))` tend to `0` as
`m → ∞`. -/
def IsSPThinAtInfinity (s p κ : ℝ) (μ : Measure X) (O : X) (E : Set X) : Prop :=
  ∀ Λ : ℝ, 1 < Λ →
    Tendsto
      (fun m : ℕ ↦ ∑' j : ℕ,
        if m ≤ j then relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j))
        else 0)
      atTop (𝓝 0)

lemma isSPThinAtInfinity_def (s p κ : ℝ) (μ : Measure X) (O : X) (E : Set X) :
    IsSPThinAtInfinity s p κ μ O E =
      (∀ Λ : ℝ, 1 < Λ →
        Tendsto
          (fun m : ℕ ↦ ∑' j : ℕ,
            if m ≤ j then relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j))
            else 0)
          atTop (𝓝 0)) :=
  rfl

@[grind =]
lemma isSPThinAtInfinity_iff {s p κ : ℝ} {μ : Measure X} {O : X} {E : Set X} :
    IsSPThinAtInfinity s p κ μ O E ↔
      ∀ Λ : ℝ, 1 < Λ →
        Tendsto
          (fun m : ℕ ↦ ∑' j : ℕ,
            if m ≤ j then relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j))
            else 0)
          atTop (𝓝 0) :=
  Iff.rfl

private lemma tsum_ite_le_eq_tsum_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' j : ℕ, if m ≤ j then f j else 0) = ∑' k : ℕ, f (k + m) := by
  let g : ℕ → ℝ≥0∞ := fun j ↦ if m ≤ j then f j else 0
  have hnull : ∀ j ∉ Set.range (fun k : ℕ ↦ k + m), g j = 0 := by
    intro j hj
    have hnot : ¬ m ≤ j := by
      intro hmj
      exact hj ⟨j - m, Nat.sub_add_cancel hmj⟩
    simp [g, hnot]
  have hts := (add_left_injective m).tsum_eq (Function.support_subset_iff'.mpr hnull)
  refine hts.symm.trans ?_
  refine tsum_congr fun k ↦ ?_
  simp [g]

private lemma tendsto_tsum_ite_le_zero_of_tsum_ne_top {f : ℕ → ℝ≥0∞}
    (hf : (∑' j : ℕ, f j) ≠ ⊤) :
    Tendsto (fun m : ℕ ↦ ∑' j : ℕ, if m ≤ j then f j else 0) atTop (𝓝 0) := by
  simp_rw [tsum_ite_le_eq_tsum_add]
  exact ENNReal.tendsto_sum_nat_add f hf

private lemma tsum_ne_top_of_tendsto_tsum_ite_le_zero {f : ℕ → ℝ≥0∞}
    (hf_top : ∀ j : ℕ, f j ≠ ⊤)
    (htend : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, if m ≤ j then f j else 0) atTop (𝓝 0)) :
    (∑' j : ℕ, f j) ≠ ⊤ := by
  simp_rw [tsum_ite_le_eq_tsum_add] at htend
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have htail_top : (∑' k : ℕ, f (k + m)) < ⊤ := hm.trans_le le_top
  have hhead_top : (∑ i ∈ Finset.range m, f i) < ⊤ :=
    (ENNReal.sum_ne_top.mpr fun i _ ↦ hf_top i).lt_top
  have hle : ∀ n : ℕ, ∑ i ∈ Finset.range n, f i ≤
      (∑ i ∈ Finset.range m, f i) + ∑' k : ℕ, f (k + m) := by
    intro n
    rcases le_total n m with hnm | hmn
    · exact (Finset.sum_le_sum_of_subset (Finset.range_mono hnm)).trans le_self_add
    · rw [← Finset.sum_range_add_sum_Ico f hmn, Finset.sum_Ico_eq_sum_range]
      refine add_le_add le_rfl ?_
      simpa only [add_comm m _] using sum_le_tsum (f := fun k ↦ f (k + m)) (Finset.range (n - m))
  exact ((ENNReal.tsum_le_of_sum_range_le hle).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hhead_top, htail_top⟩)).ne

/-- For any sequence `f : ℕ → ℝ≥0∞` whose individual terms are finite (`≠ ⊤`), the tail sums
`∑_{j ≥ m} f j` converge to `0` if and only if the full series `∑' j, f j` is finite (`≠ ⊤`). -/
theorem tendsto_tsum_ite_le_zero_iff_tsum_ne_top {f : ℕ → ℝ≥0∞} (hf_top : ∀ j : ℕ, f j ≠ ⊤) :
    Tendsto (fun m : ℕ ↦ ∑' j : ℕ, if m ≤ j then f j else 0) atTop (𝓝 0) ↔
      (∑' j : ℕ, f j) ≠ ⊤ :=
  ⟨tsum_ne_top_of_tendsto_tsum_ite_le_zero hf_top, tendsto_tsum_ite_le_zero_of_tsum_ne_top⟩

/-- Under the standing metric measure assumptions and `0 < p`, a set `E` is `(s, p)`-thin at
infinity if and only if the capacity series over all `j : ℕ` is finite (`≠ ⊤`) for every
`Λ > 1`. -/
theorem isSPThinAtInfinity_iff_tsum_ne_top [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hp : 0 < p)
    {O : X} {E : Set X} :
    IsSPThinAtInfinity s p κ μ O E ↔
      ∀ Λ : ℝ, 1 < Λ →
        (∑' j : ℕ, relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j))) ≠ ⊤ := by
  refine forall₂_congr fun Λ hΛ ↦ tendsto_tsum_ite_le_zero_iff_tsum_ne_top fun j ↦ ?_
  have hκj : 0 < κ ^ j := pow_pos h.κ_pos j
  exact (relCap_lt_top_of_isStanding h hp (h.diam_scaledAnnulus_pos O hκj hΛ.le)
    (isBounded_scaledAnnulus κ Λ O (κ ^ j))).ne

/-- Finite-sum (`< ⊤`) characterization of `(s, p)`-thinness at infinity. -/
theorem isSPThinAtInfinity_iff_tsum_lt_top [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hp : 0 < p)
    {O : X} {E : Set X} :
    IsSPThinAtInfinity s p κ μ O E ↔
      ∀ Λ : ℝ, 1 < Λ →
        ∑' j : ℕ, relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j)) < ⊤ := by
  simp only [isSPThinAtInfinity_iff_tsum_ne_top h hp, lt_top_iff_ne_top]

/-- Extraction of the finite capacity series from `IsSPThinAtInfinity`. -/
theorem IsSPThinAtInfinity.tsum_ne_top [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hp : 0 < p)
    {O : X} {E : Set X} (hthin : IsSPThinAtInfinity s p κ μ O E) {Λ : ℝ} (hΛ : 1 < Λ) :
    (∑' j : ℕ, relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j))) ≠ ⊤ :=
  (isSPThinAtInfinity_iff_tsum_ne_top h hp).mp hthin Λ hΛ

/-- Subsets of `(s, p)`-thin sets at infinity are `(s, p)`-thin at infinity. -/
theorem IsSPThinAtInfinity.mono {s p κ : ℝ} {μ : Measure X} {O : X} {E₁ E₂ : Set X}
    (hE : E₁ ⊆ E₂) (hthin : IsSPThinAtInfinity s p κ μ O E₂) :
    IsSPThinAtInfinity s p κ μ O E₁ := by
  intro Λ hΛ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hthin Λ hΛ)
    (fun _ ↦ bot_le) fun m ↦ tsum_le_tsum fun j ↦ ?_
  split_ifs
  · exact relCap_mono_left (Set.inter_subset_inter_left _ hE)
  · exact le_rfl

/-- The empty set is `(s, p)`-thin at infinity whenever `0 < p`. -/
theorem IsSPThinAtInfinity.empty {s p κ : ℝ} (hp : 0 < p) (μ : Measure X) (O : X) :
    IsSPThinAtInfinity s p κ μ O ∅ := by
  intro Λ _
  have h0 : ∀ m : ℕ, (∑' j : ℕ, if m ≤ j then
      relCap s p μ (∅ ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j)) else 0) = 0 := by
    intro m
    simp [relCap_empty hp]
  simp_rw [h0]
  exact tendsto_const_nhds

end SPThinness

/-! ### 3. Parameter Regimes: Preconnected `sp > Q` and Reverse Doubling `sp ≤ σ` -/

section ParameterRegimes

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- On a preconnected metric measure space with iterated doubling exponent `Q`, every subset of `X`
is `(s, p)`-thin at infinity whenever `0 < s`, `0 < p`, and `Q < s * p`. -/
theorem isSPThinAtInfinity_of_preconnected_of_lt {c_μ c_R κ c_Q Q : ℝ}
    [PreconnectedSpace X] {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (hQ : IteratedDoublingWith c_Q Q μ) {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hQ_lt : Q < s * p) (O : X) (E : Set X) :
    IsSPThinAtInfinity s p κ μ O E := by
  have hsp_pos : 0 < s * p := mul_pos hs0 hp
  rw [isSPThinAtInfinity_iff_tsum_ne_top h hp]
  intro Λ hΛ
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hκ_gt1 : 1 < κ := h.one_lt_κ
  have hκ_pos : 0 < κ := h.κ_pos
  have hκm_pos : 0 < κ - 1 := sub_pos.mpr hκ_gt1
  let r : ℝ := κ ^ (Q - s * p)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hκ_pos.le _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hκ_gt1 (sub_neg.mpr hQ_lt)
  have hEr_lt1 : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt1
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (c_Q⁻¹ * κ ^ Q / (κ - 1) ^ (s * p)) * μ (Metric.ball O Λ)
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.measure_ball_lt_top O hΛ_pos).ne
  have hterm_le : ∀ j : ℕ,
      relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j)) ≤
        C * (ENNReal.ofReal r) ^ j := by
    intro j
    have hκj_pos : 0 < κ ^ j := pow_pos hκ_pos j
    have hle1 := relCap_le_measure_div_diam (s := s) hp μ (E ∩ annulus κ O (κ ^ j))
      (scaledAnnulus κ Λ O (κ ^ j))
    have hdiam_ge : (κ - 1) * κ ^ j ≤ Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) :=
      h.diam_scaledAnnulus_ge O hκj_pos hΛ.le
    have hdiam_pow : ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p)) ≤
        Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p) := by
      have h1 : ((κ - 1) * κ ^ j) ^ (s * p) ≤ Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p) :=
        Real.rpow_le_rpow (by positivity) hdiam_ge hsp_pos.le
      rwa [Real.mul_rpow hκm_pos.le hκj_pos.le] at h1
    have hdiam_enn : ENNReal.ofReal ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p)) ≤
        ENNReal.ofReal (Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p)) :=
      ENNReal.ofReal_le_ofReal hdiam_pow
    have hball_lt : Λ < Λ * κ ^ (j + 1) := by
      have hpow_gt : 1 < κ ^ (j + 1) := one_lt_pow₀ hκ_gt1 (Nat.succ_ne_zero j)
      nlinarith
    have hsub : scaledAnnulus κ Λ O (κ ^ j) ⊆ Metric.ball O (Λ * κ ^ (j + 1)) := by
      simpa only [pow_succ', mul_assoc] using scaledAnnulus_subset_ball κ Λ O (κ ^ j)
    have hmeas_ball := hQ.measure_ball_le O O hΛ_pos hball_lt
      (Metric.mem_ball_self (by positivity))
    have hratio : (Λ * κ ^ (j + 1)) / Λ = κ ^ (j + 1) := by
      field_simp [hΛ_pos.ne']
    rw [hratio] at hmeas_ball
    have hmeas_ann : μ (scaledAnnulus κ Λ O (κ ^ j)) ≤
        ENNReal.ofReal (c_Q⁻¹ * (κ ^ (j + 1)) ^ Q) * μ (Metric.ball O Λ) := by
      refine (measure_mono hsub).trans (hmeas_ball.trans_eq ?_)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hQ.c_Q_pos.le)]
    have hdiv_pow : (κ ^ (j + 1)) ^ Q / ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p)) =
        (κ ^ Q / (κ - 1) ^ (s * p)) * r ^ j := by
      have hκjQ : (κ ^ (j + 1)) ^ Q = κ ^ Q * (κ ^ j) ^ Q := by
        rw [pow_succ', Real.mul_rpow hκ_pos.le hκj_pos.le]
      have hrj : r ^ j = (κ ^ j) ^ Q / (κ ^ j) ^ (s * p) := by
        dsimp only [r]
        rw [← Real.rpow_natCast _ j, ← Real.rpow_mul hκ_pos.le, mul_comm (Q - s * p) (j : ℝ),
          Real.rpow_mul hκ_pos.le, Real.rpow_natCast, Real.rpow_sub hκj_pos]
      rw [hκjQ, hrj]
      ring
    have hnum_le : μ (scaledAnnulus κ Λ O (κ ^ j)) /
        ENNReal.ofReal (Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p)) ≤
        μ (scaledAnnulus κ Λ O (κ ^ j)) /
          ENNReal.ofReal ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p)) :=
      ENNReal.div_le_div_left hdiam_enn _
    refine hle1.trans (hnum_le.trans ?_)
    have hcQ_nn : 0 ≤ c_Q⁻¹ * κ ^ Q / (κ - 1) ^ (s * p) :=
      div_nonneg (mul_nonneg (inv_nonneg.mpr hQ.c_Q_pos.le) (Real.rpow_nonneg hκ_pos.le _))
        (Real.rpow_nonneg hκm_pos.le _)
    calc μ (scaledAnnulus κ Λ O (κ ^ j)) /
          ENNReal.ofReal ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p))
        ≤ (ENNReal.ofReal (c_Q⁻¹ * (κ ^ (j + 1)) ^ Q) * μ (Metric.ball O Λ)) /
            ENNReal.ofReal ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p)) :=
          ENNReal.div_le_div_right hmeas_ann _
      _ = (ENNReal.ofReal (c_Q⁻¹ * (κ ^ (j + 1)) ^ Q) /
            ENNReal.ofReal ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p))) * μ (Metric.ball O Λ) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal (c_Q⁻¹ * κ ^ Q / (κ - 1) ^ (s * p) * r ^ j) * μ (Metric.ball O Λ) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 2
          calc c_Q⁻¹ * (κ ^ (j + 1)) ^ Q / ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p))
              = c_Q⁻¹ * ((κ ^ (j + 1)) ^ Q / ((κ - 1) ^ (s * p) * (κ ^ j) ^ (s * p))) := by
                ring
            _ = c_Q⁻¹ * ((κ ^ Q / (κ - 1) ^ (s * p)) * r ^ j) := by rw [hdiv_pow]
            _ = c_Q⁻¹ * κ ^ Q / (κ - 1) ^ (s * p) * r ^ j := by ring
      _ = C * (ENNReal.ofReal r) ^ j := by
          rw [ENNReal.ofReal_mul hcQ_nn, ENNReal.ofReal_pow hr_nn j]
          dsimp only [C]; ring
  have hgeom_top : (∑' j : ℕ, C * (ENNReal.ofReal r) ^ j) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hEr_lt1).ne')
  exact ne_top_of_le_ne_top hgeom_top (tsum_le_tsum hterm_le)

private lemma exists_pos_le_measure_annulus_div_diam {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p ≤ σ) (O : X) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ j : ℕ,
      c₀ ≤ μ (annulus κ O (κ ^ j)) /
        ENNReal.ofReal (Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p)) := by
  have hκ_gt1 : 1 < κ := h.one_lt_κ
  have hκ_pos : 0 < κ := h.κ_pos
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hsp_pos : 0 < s * p := mul_pos hs0 hp
  have hd_pos : 0 < 1 - ENNReal.ofReal c_R := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h.c_R_pos.le]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h.c_R_lt_one)
  have hB0_pos : 0 < μ (Metric.ball O 1) := h.measure_ball_pos O zero_lt_one
  let c₁ : ℝ≥0∞ := (1 - ENNReal.ofReal c_R) * ENNReal.ofReal (κ ^ (s * p)) *
    (ENNReal.ofReal c_σ)⁻¹ * μ (Metric.ball O 1)
  have hc₁_pos : 0 < c₁ := by
    refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos hd_pos.ne' ?_).ne' ?_).ne'
      hB0_pos.ne'
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hκ_pos _)).ne'
    · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  let c₀ : ℝ≥0∞ := c₁ / ENNReal.ofReal ((2 * Λ * κ) ^ (s * p))
  have hc₀_pos : 0 < c₀ := ENNReal.div_pos hc₁_pos.ne' ENNReal.ofReal_ne_top
  refine ⟨c₀, hc₀_pos, fun j ↦ ?_⟩
  have hκj_pos : 0 < κ ^ j := pow_pos hκ_pos j
  have hκj1_gt1 : 1 < κ ^ (j + 1) := one_lt_pow₀ hκ_gt1 (Nat.succ_ne_zero j)
  have hrev := hσ.measure_ball_le O zero_lt_one hκj1_gt1
  have hrpow_le : (1 / κ ^ (j + 1)) ^ σ ≤ (1 / κ ^ (j + 1)) ^ (s * p) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (div_le_self zero_le_one hκj1_gt1.le) hsp
  have hinv_eq : (1 / κ ^ (j + 1)) ^ (s * p) = (κ ^ (s * p))⁻¹ * ((κ ^ j) ^ (s * p))⁻¹ := by
    rw [one_div, pow_succ', Real.inv_rpow (mul_pos hκ_pos hκj_pos).le,
      Real.mul_rpow hκ_pos.le hκj_pos.le, mul_inv]
  have hB_low : μ (Metric.ball O 1) ≤
      ENNReal.ofReal c_σ * (ENNReal.ofReal (κ ^ (s * p)))⁻¹ *
        (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹ * μ (Metric.ball O (κ * κ ^ j)) := by
    rw [← pow_succ']
    refine hrev.trans ?_
    have hof : ENNReal.ofReal ((1 / κ ^ (j + 1)) ^ σ) ≤
        (ENNReal.ofReal (κ ^ (s * p)))⁻¹ * (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹ := by
      refine (ENNReal.ofReal_le_ofReal (hrpow_le.trans_eq hinv_eq)).trans_eq ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hκ_pos.le _)),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hκ_pos _),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hκj_pos _)]
    calc ENNReal.ofReal c_σ * ENNReal.ofReal ((1 / κ ^ (j + 1)) ^ σ) *
          μ (Metric.ball O (κ ^ (j + 1)))
        ≤ ENNReal.ofReal c_σ * ((ENNReal.ofReal (κ ^ (s * p)))⁻¹ *
            (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹) * μ (Metric.ball O (κ ^ (j + 1))) := by
          gcongr
      _ = ENNReal.ofReal c_σ * (ENNReal.ofReal (κ ^ (s * p)))⁻¹ *
            (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹ * μ (Metric.ball O (κ ^ (j + 1))) := by ring
  have hcσ_ne0 : ENNReal.ofReal c_σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ.c_σ_pos).ne'
  have hκsp_ne0 : ENNReal.ofReal (κ ^ (s * p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hκ_pos _)).ne'
  have hκjsp_ne0 : ENNReal.ofReal ((κ ^ j) ^ (s * p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hκj_pos _)).ne'
  have hmul_ball : ENNReal.ofReal (κ ^ (s * p)) * (ENNReal.ofReal c_σ)⁻¹ *
      ENNReal.ofReal ((κ ^ j) ^ (s * p)) * μ (Metric.ball O 1) ≤
      μ (Metric.ball O (κ * κ ^ j)) := by
    let P : ℝ≥0∞ := ENNReal.ofReal c_σ * (ENNReal.ofReal (κ ^ (s * p)))⁻¹ *
      (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹
    let Pinv : ℝ≥0∞ := ENNReal.ofReal (κ ^ (s * p)) * (ENNReal.ofReal c_σ)⁻¹ *
      ENNReal.ofReal ((κ ^ j) ^ (s * p))
    have hPP : Pinv * P = 1 := by
      dsimp only [P, Pinv]
      calc (ENNReal.ofReal (κ ^ (s * p)) * (ENNReal.ofReal c_σ)⁻¹ *
              ENNReal.ofReal ((κ ^ j) ^ (s * p))) *
            (ENNReal.ofReal c_σ * (ENNReal.ofReal (κ ^ (s * p)))⁻¹ *
              (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹)
          = (ENNReal.ofReal (κ ^ (s * p)) * (ENNReal.ofReal (κ ^ (s * p)))⁻¹) *
              ((ENNReal.ofReal c_σ)⁻¹ * ENNReal.ofReal c_σ) *
              (ENNReal.ofReal ((κ ^ j) ^ (s * p)) * (ENNReal.ofReal ((κ ^ j) ^ (s * p)))⁻¹) := by
            ring
        _ = 1 * 1 * 1 := by
            rw [ENNReal.mul_inv_cancel hκsp_ne0 ENNReal.ofReal_ne_top,
              ENNReal.inv_mul_cancel hcσ_ne0 ENNReal.ofReal_ne_top,
              ENNReal.mul_inv_cancel hκjsp_ne0 ENNReal.ofReal_ne_top]
        _ = 1 := by ring
    calc Pinv * μ (Metric.ball O 1)
        ≤ Pinv * (P * μ (Metric.ball O (κ * κ ^ j))) := mul_le_mul_right hB_low Pinv
      _ = (Pinv * P) * μ (Metric.ball O (κ * κ ^ j)) := (mul_assoc _ _ _).symm
      _ = μ (Metric.ball O (κ * κ ^ j)) := by rw [hPP, one_mul]
  have hA_low : c₁ * ENNReal.ofReal ((κ ^ j) ^ (s * p)) ≤ μ (annulus κ O (κ ^ j)) := by
    calc c₁ * ENNReal.ofReal ((κ ^ j) ^ (s * p))
        = (1 - ENNReal.ofReal c_R) *
            (ENNReal.ofReal (κ ^ (s * p)) * (ENNReal.ofReal c_σ)⁻¹ *
              ENNReal.ofReal ((κ ^ j) ^ (s * p)) * μ (Metric.ball O 1)) := by
          dsimp only [c₁]; ring
      _ ≤ (1 - ENNReal.ofReal c_R) * μ (Metric.ball O (κ * κ ^ j)) :=
          mul_le_mul_right hmul_ball _
      _ ≤ μ (annulus κ O (κ ^ j)) := (h.annulus_ball_comparison O hκj_pos).1
  have hdiam_le : ENNReal.ofReal (Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p)) ≤
      ENNReal.ofReal ((2 * Λ * κ) ^ (s * p)) * ENNReal.ofReal ((κ ^ j) ^ (s * p)) := by
    have h1 := diam_scaledAnnulus_le hκ_pos.le (zero_le_one.trans hΛ) hκj_pos.le O
    have h2 : Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p) ≤
        (2 * Λ * κ * κ ^ j) ^ (s * p) :=
      Real.rpow_le_rpow Metric.diam_nonneg h1 hsp_pos.le
    rw [Real.mul_rpow (by positivity) hκj_pos.le] at h2
    exact (ENNReal.ofReal_le_ofReal h2).trans_eq
      (ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _))
  calc c₀ = (c₁ * ENNReal.ofReal ((κ ^ j) ^ (s * p))) /
          (ENNReal.ofReal ((2 * Λ * κ) ^ (s * p)) * ENNReal.ofReal ((κ ^ j) ^ (s * p))) := by
        dsimp only [c₀]
        rw [ENNReal.mul_div_mul_right _ _ hκjsp_ne0 ENNReal.ofReal_ne_top]
    _ ≤ μ (annulus κ O (κ ^ j)) /
          ENNReal.ofReal (Metric.diam (scaledAnnulus κ Λ O (κ ^ j)) ^ (s * p)) :=
        ENNReal.div_le_div hA_low hdiam_le

/-- If `0 < s`, `0 < p`, `s * p ≤ σ` (where `σ` is an iterated reverse doubling exponent), and
`E` is `(s, p)`-thin at infinity with basepoint `O`, then `Eᶜ` is unbounded from `O`. -/
theorem exists_not_mem_dist_gt_of_isSPThinAtInfinity {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p ≤ σ)
    {O : X} {E : Set X} (hthin : IsSPThinAtInfinity s p κ μ O E) (N : ℕ) :
    ∃ x : X, x ∉ E ∧ (N : ℝ) < dist x O := by
  by_contra! hle
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (N : ℝ) h.one_lt_κ
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_le_measure_annulus_div_diam h hσ hs0 hp hsp O (Λ := 2) (by norm_num)
  have hsum_ne_top := hthin.tsum_ne_top h hp (Λ := 2) one_lt_two
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top hsum_ne_top hc₀_pos.ne'
  have hsub : Set.Ici m ⊆ {j : ℕ | c₀ ≤
      relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j))} := by
    intro j hj
    have hmj : m ≤ j := hj
    have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
    have hA_sub_E : annulus κ O (κ ^ j) ⊆ E ∩ annulus κ O (κ ^ j) := by
      intro x hx
      refine ⟨?_, hx⟩
      by_contra hxE
      have hdist_le := hle x hxE
      have hκ_le : κ ^ m ≤ κ ^ j := pow_le_pow_right₀ h.one_lt_κ.le hmj
      rw [mem_annulus_iff] at hx
      linarith
    have hA_sub_scaled : annulus κ O (κ ^ j) ⊆ scaledAnnulus κ 2 O (κ ^ j) :=
      annulus_subset_scaledAnnulus h.κ_pos.le hκj_pos.le (by norm_num) O
    have hm_le := measure_div_diam_le_relCap (s := s) (p := p) hp (μ := μ)
      (measurableSet_scaledAnnulus κ 2 O (κ ^ j)) hA_sub_scaled
    exact (hc₀_le j).trans (hm_le.trans (relCap_mono_left hA_sub_E))
  exact Set.Ici_infinite m (hfin.subset hsub)

/-- Uniqueness of the limit in `HasLimitAtInfinityOutside` when `E` is `(s, p)`-thin at infinity
and `s * p ≤ σ`. -/
theorem unique_limit_of_isSPThinAtInfinity {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hσ : IteratedReverseDoublingWith c_σ σ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p ≤ σ)
    {u : X → EReal} {O : X} {E : Set X} (hthin : IsSPThinAtInfinity s p κ μ O E)
    {c₁ c₂ : ℝ} (h₁ : HasLimitAtInfinityOutside u O E c₁)
    (h₂ : HasLimitAtInfinityOutside u O E c₂) : c₁ = c₂ :=
  h₁.unique_of_unbounded h₂ (exists_not_mem_dist_gt_of_isSPThinAtInfinity h hσ hs0 hp hsp hthin)

end ParameterRegimes

/-! ### 4. Pointwise Limit Implies Median Limit -/

section PointwiseImpliesMedian

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `s * p ≤ σ`, `u ∈ L^0(X)`, `E` is `(s, p)`-thin at infinity, and `u(x) → c` as
`dist x O → ∞` along `Eᶜ`, then `median μ u (annulus κ O (κ ^ j)) → c` as `j → ∞`. -/
theorem tendsto_median_annulus_of_hasLimitAtInfinityOutside {c_μ c_R κ c_σ σ : ℝ}
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hsp : s * p ≤ σ) {u : X → EReal} (hu : InL0 μ u) {O : X} {E : Set X}
    (hthin : IsSPThinAtInfinity s p κ μ O E) {c : ℝ}
    (hlim : HasLimitAtInfinityOutside u O E c) :
    Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c) := by
  have hpick : ∀ j : ℕ, ∃ A_tilde ⊆ annulus κ O (κ ^ j),
      MeasurableSet A_tilde ∧ μ (annulus κ O (κ ^ j)) ≤ 2 * μ A_tilde ∧
      ∀ x ∈ A_tilde, u x ≠ ⊥ → u x ≠ ⊤ →
        |median μ u (annulus κ O (κ ^ j)) - c| ≤ |(u x).toReal - c| := by
    intro j
    have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
    exact exists_subset_abs_median_sub_const_le_real hu (measurableSet_annulus κ O (κ ^ j))
      (h.measure_annulus_pos O hκj_pos) (h.measure_annulus_lt_top O hκj_pos) c
  choose A_tilde hA_sub _ hμA_le hpt_med using hpick
  have hnonempty : ∃ M : ℕ, ∀ j : ℕ, M ≤ j → (A_tilde j \ E).Nonempty := by
    by_contra! h_empty
    have hS_inf : {j : ℕ | A_tilde j ⊆ E}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
      obtain ⟨j, hmj, hj⟩ := h_empty (m + 1)
      refine ⟨j, ?_, ?_⟩
      · intro x hx
        by_contra hxE
        have hmem : x ∈ A_tilde j \ E := ⟨hx, hxE⟩
        rw [hj] at hmem
        exact hmem
      · omega
    obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
      exists_pos_le_measure_annulus_div_diam h hσ hs0 hp hsp O (Λ := 2) (by norm_num)
    have hc₀2_pos : 0 < c₀ / 2 := ENNReal.half_pos hc₀_pos.ne'
    have hsum_ne_top := hthin.tsum_ne_top h hp (Λ := 2) one_lt_two
    have hfin := ENNReal.finite_const_le_of_tsum_ne_top hsum_ne_top hc₀2_pos.ne'
    have hsub : {j : ℕ | A_tilde j ⊆ E} ⊆ {j : ℕ | c₀ / 2 ≤
        relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j))} := by
      intro j hj
      have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
      have hμ_half : μ (annulus κ O (κ ^ j)) / 2 ≤ μ (A_tilde j) :=
        (ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top).mpr
          ((hμA_le j).trans_eq (mul_comm _ _))
      have hsub_E : A_tilde j ⊆ E ∩ annulus κ O (κ ^ j) :=
        fun x hx ↦ ⟨hj hx, hA_sub j hx⟩
      have hsub_scaled : A_tilde j ⊆ scaledAnnulus κ 2 O (κ ^ j) :=
        (hA_sub j).trans (annulus_subset_scaledAnnulus h.κ_pos.le hκj_pos.le (by norm_num) O)
      have hm_le := measure_div_diam_le_relCap (s := s) (p := p) hp (μ := μ)
        (measurableSet_scaledAnnulus κ 2 O (κ ^ j)) hsub_scaled
      let D : ℝ≥0∞ := ENNReal.ofReal (Metric.diam (scaledAnnulus κ 2 O (κ ^ j)) ^ (s * p))
      calc c₀ / 2
          ≤ (μ (annulus κ O (κ ^ j)) / D) / 2 := ENNReal.div_le_div_right (hc₀_le j) 2
        _ = (μ (annulus κ O (κ ^ j)) / 2) / D := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.div_eq_inv_mul]; ring
        _ ≤ μ (A_tilde j) / D := ENNReal.div_le_div_right hμ_half D
        _ ≤ relCap s p μ (A_tilde j) (scaledAnnulus κ 2 O (κ ^ j)) := hm_le
        _ ≤ relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j)) :=
            relCap_mono_left hsub_E
    exact hS_inf (hfin.subset hsub)
  obtain ⟨M, hM⟩ := hnonempty
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (N : ℝ) h.one_lt_κ
  refine ⟨max M (J + 1), fun j hj ↦ ?_⟩
  have hMj : M ≤ j := (le_max_left M (J + 1)).trans hj
  have hJj : J ≤ j := (Nat.le_succ J).trans ((le_max_right M (J + 1)).trans hj)
  obtain ⟨x, hxA, hxE⟩ := hM j hMj
  have hx_ann : x ∈ annulus κ O (κ ^ j) := hA_sub j hxA
  rw [mem_annulus_iff] at hx_ann
  have hκ_le : κ ^ J ≤ κ ^ j := pow_le_pow_right₀ h.one_lt_κ.le hJj
  have hdist : (N : ℝ) < dist x O := hJ.trans_le (hκ_le.trans hx_ann.2)
  obtain ⟨hxb, hxt, hx_lt⟩ := hN x hxE hdist
  rw [Real.dist_eq]
  exact (hpt_med j x hxA hxb hxt).trans_lt hx_lt

end PointwiseImpliesMedian

/-! ### 5. Klein–Koskela–Nguyen Sequence Lemma and Converse Theorem -/

section SequenceLemma

/-- Given `0 < p` and a nonnegative summable real sequence `(a j)`, there exists a positive
antitone sequence `(b j)` converging to `0` such that `∑' j, a j / (b j) ^ p` converges. -/
theorem exists_antitone_pos_tendsto_zero_summable_div_rpow {p : ℝ} (hp : 0 < p)
    {a : ℕ → ℝ} (ha_nonneg : ∀ j : ℕ, 0 ≤ a j) (ha_sum : Summable a) :
    ∃ b : ℕ → ℝ, (∀ j : ℕ, 0 < b j) ∧ Antitone b ∧ Tendsto b atTop (𝓝 0) ∧
      Summable (fun j : ℕ ↦ a j / (b j) ^ p) := by
  let c : ℕ → ℝ := fun j ↦ a j + (1 / 2 : ℝ) ^ (j + 1)
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have hc_sum : Summable c := ha_sum.add hgeom
  have hc_pos : ∀ j : ℕ, 0 < c j := fun j ↦
    add_pos_of_nonneg_of_pos (ha_nonneg j) (pow_pos (by positivity) (j + 1))
  let S : ℕ → ℝ := fun j ↦ ∑' k : ℕ, c (k + j)
  have hS_step : ∀ j : ℕ, S j = c j + S (j + 1) := fun j ↦ by
    have hsum_j : Summable (fun k : ℕ ↦ c (k + j)) := (summable_nat_add_iff j).mpr hc_sum
    have heq := hsum_j.tsum_eq_zero_add
    dsimp only [S]
    rw [heq, zero_add]
    congr 1
    exact tsum_congr fun k ↦ by ring_nf
  have hS_nonneg : ∀ j : ℕ, 0 ≤ S j := fun j ↦
    tsum_nonneg fun k ↦ (hc_pos (k + j)).le
  have hS_pos : ∀ j : ℕ, 0 < S j := fun j ↦ by
    rw [hS_step j]
    exact add_pos_of_pos_of_nonneg (hc_pos j) (hS_nonneg (j + 1))
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun j ↦ by
    have := hS_step j
    linarith [(hc_pos j).le]
  have hS_tend : Tendsto S atTop (𝓝 0) := tendsto_sum_nat_add c
  let b : ℕ → ℝ := fun j ↦ (S j) ^ (1 / (2 * p))
  have h2p_pos : 0 < 1 / (2 * p) := one_div_pos.mpr (by positivity)
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ Real.rpow_pos_of_pos (hS_pos j) _
  have hb_anti : Antitone b := fun m n hmn ↦
    Real.rpow_le_rpow (hS_nonneg n) (hS_anti hmn) h2p_pos.le
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have h := hS_tend.rpow_const (Or.inr h2p_pos.le)
    simpa only [Real.zero_rpow h2p_pos.ne'] using h
  have hbp_sqrt : ∀ j : ℕ, (b j) ^ p = √(S j) := fun j ↦ by
    dsimp only [b]
    rw [← Real.rpow_mul (hS_nonneg j), show 1 / (2 * p) * p = 1 / 2 by field_simp [hp.ne'],
      Real.sqrt_eq_rpow]
  have h_le : ∀ j : ℕ, a j / (b j) ^ p ≤ 2 * (√(S j) - √(S (j + 1))) := fun j ↦ by
    rw [hbp_sqrt j]
    have hsqrt_pos : 0 < √(S j) := Real.sqrt_pos.mpr (hS_pos j)
    have hsqrt_le : √(S (j + 1)) ≤ √(S j) := Real.sqrt_le_sqrt (hS_anti (Nat.le_succ j))
    have ha_le : a j ≤ S j - S (j + 1) := by
      have h1 := hS_step j
      dsimp only [c] at h1
      have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := pow_pos (by positivity) (j + 1)
      linarith
    have hdiff : S j - S (j + 1) = (√(S j) - √(S (j + 1))) * (√(S j) + √(S (j + 1))) := by
      nlinarith [Real.sq_sqrt (hS_nonneg j), Real.sq_sqrt (hS_nonneg (j + 1))]
    have hprod_le : (√(S j) - √(S (j + 1))) * (√(S j) + √(S (j + 1))) ≤
        (√(S j) - √(S (j + 1))) * (2 * √(S j)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_le)
    calc a j / √(S j)
        ≤ (S j - S (j + 1)) / √(S j) := div_le_div_of_nonneg_right ha_le hsqrt_pos.le
      _ = ((√(S j) - √(S (j + 1))) * (√(S j) + √(S (j + 1)))) / √(S j) := by rw [hdiff]
      _ ≤ ((√(S j) - √(S (j + 1))) * (2 * √(S j))) / √(S j) :=
          div_le_div_of_nonneg_right hprod_le hsqrt_pos.le
      _ = 2 * (√(S j) - √(S (j + 1))) := by field_simp [hsqrt_pos.ne']
  have hsum_range : ∀ n : ℕ, ∑ j ∈ Finset.range n, a j / (b j) ^ p ≤ 2 * √(S 0) := by
    intro n
    calc ∑ j ∈ Finset.range n, a j / (b j) ^ p
        ≤ ∑ j ∈ Finset.range n, 2 * (√(S j) - √(S (j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ h_le j
      _ = 2 * ∑ j ∈ Finset.range n, (√(S j) - √(S (j + 1))) := (Finset.mul_sum _ _ _).symm
      _ = 2 * (√(S 0) - √(S n)) := by rw [Finset.sum_range_sub']
      _ ≤ 2 * √(S 0) := by linarith [Real.sqrt_nonneg (S n)]
  refine ⟨b, hb_pos, hb_anti, hb_tend, summable_of_sum_range_le (fun j ↦ ?_) hsum_range⟩
  exact div_nonneg (ha_nonneg j) (Real.rpow_nonneg (hb_pos j).le p)

private lemma exists_diagonal_summable {J : ℕ → ℕ → ℝ} (hJ_nn : ∀ k j : ℕ, 0 ≤ J k j)
    (hJ_sum : ∀ k : ℕ, Summable (J k)) :
    ∃ a : ℕ → ℝ, (∀ j : ℕ, 0 ≤ a j) ∧ Summable a ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, J k j ≤ C * a j := by
  let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, J k j
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦ tsum_nonneg (hJ_nn k)
  have hS1_pos : ∀ k : ℕ, 0 < S k + 1 := fun k ↦ add_pos_of_nonneg_of_pos (hS_nn k) zero_lt_one
  let w : ℕ → ℕ → ℝ := fun k j ↦ (1 / 2 : ℝ) ^ (k + 1) / (S k + 1) * J k j
  have hw_nn : ∀ k j : ℕ, 0 ≤ w k j := fun k j ↦
    mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) (hS1_pos k).le) (hJ_nn k j)
  have hw_k_sum : ∀ k : ℕ, Summable (fun j : ℕ ↦ w k j) := fun k ↦ (hJ_sum k).mul_left _
  have hw_k_tsum_le : ∀ k : ℕ, (∑' j : ℕ, w k j) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have heq : (∑' j : ℕ, w k j) = (1 / 2 : ℝ) ^ (k + 1) * (S k / (S k + 1)) := by
      dsimp only [w]
      rw [tsum_mul_left]
      change (1 / 2 : ℝ) ^ (k + 1) / (S k + 1) * S k = _
      ring
    rw [heq]
    have hfrac : S k / (S k + 1) ≤ 1 :=
      (div_le_one (hS1_pos k)).mpr (le_add_of_nonneg_right zero_le_one)
    exact mul_le_of_le_one_right (pow_nonneg (by positivity) _) hfrac
  have hw_outer_sum : Summable (fun k : ℕ ↦ ∑' j : ℕ, w k j) :=
    Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg (hw_nn k)) hw_k_tsum_le
      ((summable_nat_add_iff 1).mpr summable_geometric_two)
  have hw_prod : Summable (fun q : ℕ × ℕ ↦ w q.1 q.2) :=
    (summable_prod_of_nonneg fun q ↦ hw_nn q.1 q.2).mpr ⟨hw_k_sum, hw_outer_sum⟩
  have hw_prod_swap : Summable (fun q : ℕ × ℕ ↦ w q.2 q.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hw_prod
  obtain ⟨hw_j_sum, ha_sum⟩ :=
    (summable_prod_of_nonneg fun q ↦ hw_nn q.2 q.1).mp hw_prod_swap
  refine ⟨fun j ↦ ∑' k : ℕ, w k j, fun j ↦ tsum_nonneg fun k ↦ hw_nn k j, ha_sum, fun k ↦ ?_⟩
  refine ⟨(S k + 1) * (2 : ℝ) ^ (k + 1), mul_pos (hS1_pos k) (pow_pos zero_lt_two _), fun j ↦ ?_⟩
  have hw_le : w k j ≤ ∑' k' : ℕ, w k' j := (hw_j_sum j).le_tsum k fun k' _ ↦ hw_nn k' j
  have hmul := mul_le_mul_of_nonneg_left hw_le
    (mul_nonneg (hS1_pos k).le (pow_nonneg zero_le_two (k + 1)))
  have hid : ((S k + 1) * (2 : ℝ) ^ (k + 1)) * w k j = J k j := by
    dsimp only [w]
    have hS1 : S k + 1 ≠ 0 := (hS1_pos k).ne'
    calc ((S k + 1) * (2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ (k + 1) / (S k + 1) * J k j)
        = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k + 1) * ((S k + 1) / (S k + 1)) * J k j := by
          rw [mul_pow]; ring
      _ = J k j := by
          rw [mul_one_div_cancel two_ne_zero, one_pow, div_self hS1, one_mul, one_mul]
  exact hid ▸ hmul

end SequenceLemma

section MedianImpliesPointwise

private lemma pairwise_disjoint_annulus_pow {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 1 < κ)
    (O : X) : Pairwise fun i j : ℕ ↦ Disjoint (annulus κ O (κ ^ i)) (annulus κ O (κ ^ j)) := by
  have h_lt : ∀ {i j : ℕ}, i < j → Disjoint (annulus κ O (κ ^ i)) (annulus κ O (κ ^ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [mem_annulus_iff] at hxi hxj
    have hκ_pow : κ ^ (i + 1) ≤ κ ^ j := pow_le_pow_right₀ hκ.le hij
    have hpow_i : κ * κ ^ i = κ ^ (i + 1) := (pow_succ' κ i).symm
    linarith [hxi.1, hxj.2]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact h_lt h
  · exact (h_lt h).symm

private lemma exists_ge_mem_annulus_of_pow_lt_dist {X : Type*} [MetricSpace X] {κ : ℝ}
    (hκ : 1 < κ) (M : ℕ) {O x : X} (hx : κ ^ M < dist x O) :
    ∃ n : ℕ, M ≤ n ∧ x ∈ annulus κ O (κ ^ n) := by
  classical
  have hne : ∃ n : ℕ, dist x O < κ ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist x O) hκ
    refine ⟨n, hn.trans ?_⟩
    exact pow_lt_pow_right₀ hκ (Nat.lt_succ_self n)
  let n : ℕ := Nat.find hne
  have hlt : dist x O < κ ^ (n + 1) := Nat.find_spec hne
  have hMn : M ≤ n := by
    by_contra! hnM
    have hle : κ ^ (n + 1) ≤ κ ^ M := pow_le_pow_right₀ hκ.le hnM
    linarith
  have hlow : κ ^ n ≤ dist x O := by
    cases hn : n with
    | zero =>
      have hM0 : M = 0 := by omega
      subst hM0
      exact hx.le
    | succ k =>
      have hk_not : ¬ dist x O < κ ^ (k + 1) := Nat.find_min hne (by omega)
      exact not_lt.mp hk_not
  refine ⟨n, hMn, ?_⟩
  rw [mem_annulus_iff, ← pow_succ']
  exact ⟨hlt, hlow⟩

private lemma tsum_lintegral_scaledAnnulus_ne_top {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {κ Λ p : ℝ} (hκ : 1 < κ) (hΛ : 1 ≤ Λ)
    (O : X) {g : X → ℝ≥0∞} (hg_meas : Measurable g) (hg_top : ∫⁻ x, g x ^ p ∂μ < ⊤) :
    (∑' j : ℕ, ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ) ≠ ⊤ := by
  have hind : ∀ j : ℕ, ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ =
      ∫⁻ x, (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun y ↦ g y ^ p) x ∂μ := fun j ↦ by
    rw [lintegral_indicator (measurableSet_scaledAnnulus κ Λ O (κ ^ j))]
  have hsum_eq : (∑' j : ℕ, ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ) =
      ∫⁻ x, ∑' j : ℕ, (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun y ↦ g y ^ p) x ∂μ := by
    simp_rw [hind]
    rw [lintegral_tsum]
    intro j
    exact ((hg_meas.pow_const p).indicator (measurableSet_scaledAnnulus κ Λ O (κ ^ j))).aemeasurable
  have hpoint : ∀ x : X,
      (∑' j : ℕ, (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun y ↦ g y ^ p) x) ≤
        (scaledAnnulusOverlapBound κ Λ : ℝ≥0∞) * g x ^ p := by
    intro x
    have hterm : (fun j : ℕ ↦
        (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun y ↦ g y ^ p) x) =
        fun j : ℕ ↦ (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          g x ^ p := by
      ext j
      by_cases hx : x ∈ scaledAnnulus κ Λ O (κ ^ j) <;> simp [hx]
    rw [hterm, ENNReal.tsum_mul_right]
    exact mul_le_mul_left (scaledAnnulus_overlap_indicator_le hκ hΛ O x) _
  have hle : (∑' j : ℕ, ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ) ≤
      (scaledAnnulusOverlapBound κ Λ : ℝ≥0∞) * ∫⁻ x, g x ^ p ∂μ := by
    rw [hsum_eq]
    refine (lintegral_mono hpoint).trans_eq ?_
    exact lintegral_const_mul _ (hg_meas.pow_const p)
  exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hg_top)).ne

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `u ∈ \dot{M}^{s,p}(X)` is `M^{s,p}`-quasicontinuous (`0 < s`, `0 < p`) and its medians
on `annulus κ O (κ ^ j)` converge to `c : ℝ`, then there exists an `(s, p)`-thin set `E` at
infinity such that `u(x) → c` as `dist x O → ∞` outside `E`. -/
theorem exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_tendsto_median
    {c_μ c_R κ : ℝ} {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) (hu_qc : IsMSpQuasicontinuous s p μ u) (O : X) (c : ℝ)
    (hmed : Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) :
    ∃ E : Set X, IsSPThinAtInfinity s p κ μ O E ∧ HasLimitAtInfinityOutside u O E c := by
  have ⟨_, g, hg, hg_lp⟩ := hu
  have hg_int_top : ∫⁻ x, g x ^ p ∂μ < ⊤ := (lpQuasiNorm_lt_top_iff hp).mp hg_lp
  let Λk : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hΛk_ge : ∀ k : ℕ, 1 ≤ Λk k := fun k ↦ by
    dsimp only [Λk]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let J_enn : ℕ → ℕ → ℝ≥0∞ := fun k j ↦
    ∫⁻ x in scaledAnnulus κ (Λk k) O (κ ^ j), g x ^ p ∂μ
  have hJ_tsum_ne_top : ∀ k : ℕ, (∑' j : ℕ, J_enn k j) ≠ ⊤ := fun k ↦
    tsum_lintegral_scaledAnnulus_ne_top h.one_lt_κ (hΛk_ge k) O hg.measurable hg_int_top
  let J : ℕ → ℕ → ℝ := fun k j ↦ (J_enn k j).toReal
  have hJ_nn : ∀ k j : ℕ, 0 ≤ J k j := fun _ _ ↦ ENNReal.toReal_nonneg
  have hJ_sum : ∀ k : ℕ, Summable (J k) :=
    fun k ↦ ENNReal.summable_toReal (hJ_tsum_ne_top k)
  obtain ⟨a, ha_nn, ha_sum, ha_dom⟩ := exists_diagonal_summable hJ_nn hJ_sum
  obtain ⟨b, hb_pos, _, hb_tend, hab_sum⟩ :=
    exists_antitone_pos_tendsto_zero_summable_div_rpow hp ha_nn ha_sum
  let E_j : ℕ → Set X := fun j ↦
    {x ∈ annulus κ O (κ ^ j) |
      ENNReal.ofReal (b j) < (u x - (median μ u (annulus κ O (κ ^ j)) : EReal)).abs}
  let E : Set X := ⋃ j : ℕ, E_j j
  have hE_inter : ∀ j : ℕ, E ∩ annulus κ O (κ ^ j) = E_j j := by
    intro j
    ext x
    simp only [E, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, hxj⟩
      rcases eq_or_ne i j with rfl | hij
      · exact hi
      · exact absurd hxj (Set.disjoint_left.mp (pairwise_disjoint_annulus_pow h.one_lt_κ O hij)
          hi.1)
    · intro hj
      exact ⟨⟨j, hj⟩, hj.1⟩
  refine ⟨E, ?_, ?_⟩
  · rw [isSPThinAtInfinity_iff_tsum_ne_top h hp]
    intro Λ hΛ
    obtain ⟨k, hk⟩ := exists_nat_ge Λ
    have hΛ_le : Λ ≤ Λk k := hk.trans (by dsimp only [Λk]; linarith)
    obtain ⟨C, _, hC_top, hcap_le⟩ := relCap_superlevel_le h hs0 hp hΛ.le
    obtain ⟨Ck, _, hCk_dom⟩ := ha_dom k
    have hJ_div_sum : Summable (fun j : ℕ ↦ J k j / (b j) ^ p) := by
      have hdom : ∀ j : ℕ, J k j / (b j) ^ p ≤ Ck * (a j / (b j) ^ p) := fun j ↦ by
        calc J k j / (b j) ^ p
            ≤ (Ck * a j) / (b j) ^ p :=
              div_le_div_of_nonneg_right (hCk_dom j) (Real.rpow_nonneg (hb_pos j).le p)
          _ = Ck * (a j / (b j) ^ p) := by ring
      refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hJ_nn k j)
        (Real.rpow_nonneg (hb_pos j).le p)) hdom (hab_sum.mul_left Ck)
    have hbound : ∀ j : ℕ,
        relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ Λ O (κ ^ j)) ≤
          C * ENNReal.ofReal (J k j / (b j) ^ p) := by
      intro j
      rw [hE_inter j]
      have hκj_pos : 0 < κ ^ j := pow_pos h.κ_pos j
      have hrel := hcap_le hu hu_qc hg O j (hb_pos j)
      have hsub_ann : scaledAnnulus κ Λ O (κ ^ j) ⊆ scaledAnnulus κ (Λk k) O (κ ^ j) :=
        scaledAnnulus_mono h.κ_pos.le hκj_pos.le (zero_lt_one.trans hΛ) hΛ_le O
      have hint_le : ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ ≤ J_enn k j :=
        lintegral_mono_set hsub_ann
      have hJ_top : J_enn k j ≠ ⊤ := ne_top_of_tsum_ne_top (hJ_tsum_ne_top k) j
      have hbp_pos : 0 < (b j) ^ p := Real.rpow_pos_of_pos (hb_pos j) p
      calc relCap s p μ (E_j j) (scaledAnnulus κ Λ O (κ ^ j))
          ≤ (C / ENNReal.ofReal ((b j) ^ p)) *
              ∫⁻ x in scaledAnnulus κ Λ O (κ ^ j), g x ^ p ∂μ := hrel
        _ ≤ (C / ENNReal.ofReal ((b j) ^ p)) * J_enn k j := by gcongr
        _ = C * (J_enn k j / ENNReal.ofReal ((b j) ^ p)) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
        _ = C * ENNReal.ofReal (J k j / (b j) ^ p) := by
            rw [← ENNReal.ofReal_toReal hJ_top, ENNReal.ofReal_div_of_pos hbp_pos]
    have htsum_top : (∑' j : ℕ, C * ENNReal.ofReal (J k j / (b j) ^ p)) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top hC_top.ne hJ_div_sum.tsum_ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_top (tsum_le_tsum hbound)
  · intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hmed (ε / 2) hε2)
    obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hb_tend (ε / 2) hε2)
    let M : ℕ := max M₁ M₂
    obtain ⟨N, hN⟩ := exists_nat_ge (κ ^ M)
    refine ⟨N, fun x hxE hx_dist ↦ ?_⟩
    have hx_pow : κ ^ M < dist x O := hN.trans_lt hx_dist
    obtain ⟨n, hMn, hxn⟩ := exists_ge_mem_annulus_of_pow_lt_dist h.one_lt_κ M hx_pow
    have hxn_E : x ∉ E_j n := fun hmem ↦ hxE (mem_iUnion.mpr ⟨n, hmem⟩)
    have hle_bn : (u x - (median μ u (annulus κ O (κ ^ n)) : EReal)).abs ≤
        ENNReal.ofReal (b n) := by
      by_contra! hlt
      exact hxn_E ⟨hxn, hlt⟩
    have hxb : u x ≠ ⊥ := by
      intro hbot
      rw [hbot, abs_sub_eq_top_left (Or.inl rfl)] at hle_bn
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_bn)
    have hxt : u x ≠ ⊤ := by
      intro htop
      rw [htop, abs_sub_eq_top_left (Or.inr rfl)] at hle_bn
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_bn)
    have hreal_le : |(u x).toReal - median μ u (annulus κ O (κ ^ n))| ≤ b n := by
      rw [← EReal.coe_toReal hxt hxb, abs_sub_coe,
        ENNReal.ofReal_le_ofReal_iff (hb_pos n).le] at hle_bn
      exact hle_bn
    have hbn_lt : b n < ε / 2 := by
      have h := hM₂ n ((le_max_right M₁ M₂).trans hMn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hb_pos n)] at h
      exact h
    have hmed_lt : |median μ u (annulus κ O (κ ^ n)) - c| < ε / 2 := by
      simpa only [Real.dist_eq] using hM₁ n ((le_max_left M₁ M₂).trans hMn)
    refine ⟨hxb, hxt, ?_⟩
    exact (abs_sub_le (u x).toReal (median μ u (annulus κ O (κ ^ n))) c).trans_lt (by linarith)

end MedianImpliesPointwise

/-! ### 6. Benchmark Example on the Real Line -/

section ExampleRealLine

open scoped Papers.arxiv_2506_05037

private def realZero : NullMeasurableSpace ℝ volume := (0 : ℝ)

private def realAnnulusL (j : ℕ) : Set (NullMeasurableSpace ℝ volume) :=
  (Set.Ioc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) : Set ℝ)

private def realAnnulusR (j : ℕ) : Set (NullMeasurableSpace ℝ volume) :=
  (Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) : Set ℝ)

private lemma annulus_two_real_decomp (j : ℕ) :
    annulus 2 realZero ((2 : ℝ) ^ j) = realAnnulusL j ∪ realAnnulusR j ∧
      Disjoint (realAnnulusL j) (realAnnulusR j) := by
  constructor
  · ext x
    let rx : ℝ := x
    have hdist : dist x realZero = |rx| := by
      change dist rx (0 : ℝ) = |rx|
      rw [Real.dist_eq, sub_zero]
    rw [mem_annulus_iff, hdist, Set.mem_union]
    change (|rx| < 2 * (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ |rx|) ↔
      ((-(2 : ℝ) ^ (j + 1) < rx ∧ rx ≤ -(2 : ℝ) ^ j) ∨
        ((2 : ℝ) ^ j ≤ rx ∧ rx < (2 : ℝ) ^ (j + 1)))
    have hpow : 2 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := (pow_succ' (2 : ℝ) j).symm
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := pow_pos zero_lt_two (j + 1)
    rw [hpow, abs_lt]
    rcases le_or_gt (0 : ℝ) rx with hx | hx
    · rw [abs_of_nonneg hx]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact Or.inr ⟨h3, h2⟩
      · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨⟨by linarith, h2⟩, h1⟩
    · rw [abs_of_neg hx]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact Or.inl ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨⟨h1, by linarith⟩, by linarith⟩
        · linarith
  · rw [Set.disjoint_left]
    intro x hxL hxR
    let rx : ℝ := x
    change rx ∈ Set.Ioc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) at hxL
    change rx ∈ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) at hxR
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
    linarith [hxL.2, hxR.1]

private lemma measure_Ioc_real_completion (a b : ℝ) :
    (volume.completion : Measure (NullMeasurableSpace ℝ volume))
      (Set.Ioc a b : Set ℝ) = ENNReal.ofReal (b - a) :=
  (Measure.completion_apply volume (Set.Ioc a b)).trans Real.volume_Ioc

private lemma measure_Ico_real_completion (a b : ℝ) :
    (volume.completion : Measure (NullMeasurableSpace ℝ volume))
      (Set.Ico a b : Set ℝ) = ENNReal.ofReal (b - a) :=
  (Measure.completion_apply volume (Set.Ico a b)).trans Real.volume_Ico

/-- On `(ℝ, |·|, dx)` with `κ = 2` and `O = 0`, any function `u : ℝ → EReal` with `u = -1` on
`(-∞, -1]` and `u = 1` on `[1, ∞)` satisfies `m_u(A_{2^j}(0)) = 1` for every `j : ℕ`. -/
theorem median_annulus_two_example {u : NullMeasurableSpace ℝ volume → EReal}
    (hu_neg : ∀ x : ℝ, x ≤ -1 → u (x : NullMeasurableSpace ℝ volume) = (-1 : EReal))
    (hu_pos : ∀ x : ℝ, 1 ≤ x → u (x : NullMeasurableSpace ℝ volume) = (1 : EReal))
    (j : ℕ) :
    median (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u
      (annulus 2 ((0 : ℝ) : NullMeasurableSpace ℝ volume) ((2 : ℝ) ^ j)) = 1 := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  change median μ u (annulus 2 realZero ((2 : ℝ) ^ j)) = 1
  let A : Set (NullMeasurableSpace ℝ volume) := annulus 2 realZero ((2 : ℝ) ^ j)
  obtain ⟨hA_eq, hdisj⟩ := annulus_two_real_decomp j
  have hAR_meas : MeasurableSet (realAnnulusR j) := measurableSet_Ico.nullMeasurableSet
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
  have hdiff_eq : (2 : ℝ) ^ (j + 1) - (2 : ℝ) ^ j = (2 : ℝ) ^ j := by
    rw [pow_succ']; ring
  have hμAL : μ (realAnnulusL j) = ENNReal.ofReal ((2 : ℝ) ^ j) := by
    dsimp only [μ, realAnnulusL]
    rw [measure_Ioc_real_completion]
    congr 1; linarith [hdiff_eq]
  have hμAR : μ (realAnnulusR j) = ENNReal.ofReal ((2 : ℝ) ^ j) := by
    dsimp only [μ, realAnnulusR]
    rw [measure_Ico_real_completion, hdiff_eq]
  have hμA : μ A = 2 * ENNReal.ofReal ((2 : ℝ) ^ j) := by
    dsimp only [A]
    rw [hA_eq, measure_union hdisj hAR_meas, hμAL, hμAR, two_mul]
  have hhalf : μ A / 2 = ENNReal.ofReal ((2 : ℝ) ^ j) := by
    rw [hμA, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hhalf_pos : 0 < μ A / 2 := by
    rw [hhalf]
    exact ENNReal.ofReal_pos.mpr h2j_pos
  have hu_AL : ∀ x ∈ realAnnulusL j, u x = (-1 : EReal) := fun x hx ↦
    hu_neg (x : ℝ) (hx.2.trans (by linarith))
  have hu_AR : ∀ x ∈ realAnnulusR j, u x = (1 : EReal) := fun x hx ↦
    hu_pos (x : ℝ) (h2j_ge1.trans hx.1)
  have hset : {a : ℝ | μ {x ∈ A | (a : EReal) < u x} < μ A / 2} = Set.Ici 1 := by
    ext a
    simp only [mem_ofPred_eq, Set.mem_Ici]
    by_cases ha : a < 1
    · constructor
      · intro hlt
        exfalso
        have hsub : realAnnulusR j ⊆ {x ∈ A | (a : EReal) < u x} := by
          intro x hx
          refine ⟨?_, ?_⟩
          · dsimp only [A]; rw [hA_eq]; exact Or.inr hx
          · rw [hu_AR x hx, ← EReal.coe_one, EReal.coe_lt_coe_iff]
            exact ha
        have hle : μ A / 2 ≤ μ {x ∈ A | (a : EReal) < u x} := by
          rw [hhalf, ← hμAR]
          exact measure_mono hsub
        exact absurd (hlt.trans_le hle) (lt_irrefl _)
      · intro h1a
        exact absurd (ha.trans_le h1a) (lt_irrefl _)
    · have h1a : 1 ≤ a := not_lt.mp ha
      have hempty : {x ∈ A | (a : EReal) < u x} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hx
        dsimp only [A] at hx
        rw [hA_eq] at hx
        rcases hx with hxL | hxR
        · rw [hu_AL x hxL, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
          linarith
        · rw [hu_AR x hxR, ← EReal.coe_one, EReal.coe_le_coe_iff]
          exact h1a
      rw [hempty, measure_empty]
      exact ⟨fun _ ↦ h1a, fun _ ↦ hhalf_pos⟩
  rw [median_def]
  change sInf {a : ℝ | μ {x ∈ A | (a : EReal) < u x} < μ A / 2} = 1
  rw [hset, csInf_Ici]

/-- The medians `m_u(A_{2^j}(0))` in `median_annulus_two_example` converge to `1`. -/
theorem tendsto_median_annulus_two_example {u : NullMeasurableSpace ℝ volume → EReal}
    (hu_neg : ∀ x : ℝ, x ≤ -1 → u (x : NullMeasurableSpace ℝ volume) = (-1 : EReal))
    (hu_pos : ∀ x : ℝ, 1 ≤ x → u (x : NullMeasurableSpace ℝ volume) = (1 : EReal)) :
    Tendsto (fun j : ℕ ↦
      median (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u
        (annulus 2 ((0 : ℝ) : NullMeasurableSpace ℝ volume) ((2 : ℝ) ^ j)))
      atTop (𝓝 1) := by
  have hconst : (fun j : ℕ ↦
      median (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u
        (annulus 2 ((0 : ℝ) : NullMeasurableSpace ℝ volume) ((2 : ℝ) ^ j))) = fun _ ↦ (1 : ℝ) := by
    ext j
    exact median_annulus_two_example hu_neg hu_pos j
  rw [hconst]
  exact tendsto_const_nhds

/-- In the example of `median_annulus_two_example`, if `0 < s`, `0 < p`, and `s * p ≤ 1`,
then `u ∉ \dot{M}^{s,p}(ℝ)` regardless of its values on `(-1, 1)`. -/
theorem not_memDotHajlasz_example_of_le {u : NullMeasurableSpace ℝ volume → EReal}
    (hu_neg : ∀ x : ℝ, x ≤ -1 → u (x : NullMeasurableSpace ℝ volume) = (-1 : EReal))
    (hu_pos : ∀ x : ℝ, 1 ≤ x → u (x : NullMeasurableSpace ℝ volume) = (1 : EReal))
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p ≤ 1) :
    ¬ MemDotHajlasz s p (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u := by
  intro hu_dot
  obtain ⟨_, g, hg, hg_lp⟩ := hu_dot
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  have hg_top : ∫⁻ x, g x ^ p ∂μ < ⊤ := (lpQuasiNorm_lt_top_iff hp).mp hg_lp
  have hsp_pos : 0 < s * p := mul_pos hs0 hp
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ p / ((4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p)))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
  have hterm_ge : ∀ j : ℕ, c₀ ≤ ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by
    intro j
    obtain ⟨hA_eq, hdisj⟩ := annulus_two_real_decomp j
    have hAL_meas : MeasurableSet (realAnnulusL j) := measurableSet_Ioc.nullMeasurableSet
    have hAR_meas : MeasurableSet (realAnnulusR j) := measurableSet_Ico.nullMeasurableSet
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    have hdiff_eq : (2 : ℝ) ^ (j + 1) - (2 : ℝ) ^ j = (2 : ℝ) ^ j := by
      rw [pow_succ']; ring
    have hμAL : μ (realAnnulusL j) = ENNReal.ofReal ((2 : ℝ) ^ j) := by
      dsimp only [μ, realAnnulusL]
      rw [measure_Ioc_real_completion]
      congr 1; linarith [hdiff_eq]
    have hμAR : μ (realAnnulusR j) = ENNReal.ofReal ((2 : ℝ) ^ j) := by
      dsimp only [μ, realAnnulusR]
      rw [measure_Ico_real_completion, hdiff_eq]
    have hAL_pos : 0 < μ (realAnnulusL j) := by rw [hμAL]; exact ENNReal.ofReal_pos.mpr h2j_pos
    have hAL_top : μ (realAnnulusL j) < ⊤ := by rw [hμAL]; exact ENNReal.ofReal_lt_top
    have hAR_pos : 0 < μ (realAnnulusR j) := by rw [hμAR]; exact ENNReal.ofReal_pos.mpr h2j_pos
    have hAR_top : μ (realAnnulusR j) < ⊤ := by rw [hμAR]; exact ENNReal.ofReal_lt_top
    have hAL_ne : (realAnnulusL j).Nonempty := by
      refine ⟨((-(2 : ℝ) ^ j : ℝ) : NullMeasurableSpace ℝ volume), ?_⟩
      change -(2 : ℝ) ^ (j + 1) < -(2 : ℝ) ^ j ∧ -(2 : ℝ) ^ j ≤ -(2 : ℝ) ^ j
      exact ⟨by linarith [hdiff_eq, h2j_pos], le_rfl⟩
    have hAR_ne : (realAnnulusR j).Nonempty := by
      refine ⟨(((2 : ℝ) ^ j : ℝ) : NullMeasurableSpace ℝ volume), ?_⟩
      change (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < (2 : ℝ) ^ (j + 1)
      exact ⟨le_rfl, by linarith [hdiff_eq, h2j_pos]⟩
    have hbdd : Bornology.IsBounded (realAnnulusL j ∪ realAnnulusR j) := by
      rw [← hA_eq]
      exact isBounded_annulus 2 realZero ((2 : ℝ) ^ j)
    have hmL : median μ u (realAnnulusL j) = -1 := by
      have hm1 : median μ (fun _ ↦ (-1 : EReal)) (realAnnulusL j) = -1 := by
        simpa only [← EReal.coe_one, ← EReal.coe_neg] using
          median_const hAL_pos hAL_top (-1 : ℝ)
      rw [← hm1]
      refine median_congr_ae_restrict hAL_meas
        (ae_restrict_of_forall_mem hAL_meas fun x hx ↦ ?_)
      exact hu_neg (x : ℝ) (hx.2.trans (by linarith))
    have hmR : median μ u (realAnnulusR j) = 1 := by
      have hm1 : median μ (fun _ ↦ (1 : EReal)) (realAnnulusR j) = 1 := by
        simpa only [← EReal.coe_one] using median_const hAR_pos hAR_top (1 : ℝ)
      rw [← hm1]
      refine median_congr_ae_restrict hAR_meas
        (ae_restrict_of_forall_mem hAR_meas fun x hx ↦ ?_)
      exact hu_pos (x : ℝ) (h2j_ge1.trans hx.1)
    have hmed_diff : |median μ u (realAnnulusL j) - median μ u (realAnnulusR j)| ^ p =
        (2 : ℝ) ^ p := by
      rw [hmL, hmR]
      norm_num
    have hD_le : setPairSupDist (realAnnulusL j) (realAnnulusR j) ≤ 4 * (2 : ℝ) ^ j := by
      refine setPairSupDist_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      let rx : ℝ := x
      let ry : ℝ := y
      change rx ∈ Set.Ioc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) at hx
      change ry ∈ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) at hy
      have hdist_eq : dist x y = |rx - ry| := by
        change dist rx ry = |rx - ry|
        exact Real.dist_eq rx ry
      rw [hdist_eq, abs_of_neg (by linarith [hx.2, hy.1, h2j_pos])]
      have h2j2 : (2 : ℝ) * (2 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ j := by
        rw [pow_succ']; ring
      linarith [hx.1, hy.2]
    have hest := rpow_abs_median_sub_median_le hs0 hp hg hAL_meas hAR_meas
      hAL_pos hAL_top hAR_pos hAR_top hAL_ne hAR_ne hbdd
    rw [hmed_diff] at hest
    have hD_pow : ENNReal.ofReal
        (4 * (2 : ℝ) ^ p * setPairSupDist (realAnnulusL j) (realAnnulusR j) ^ (s * p)) ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ p * 4 ^ (s * p)) * ENNReal.ofReal ((2 : ℝ) ^ j) := by
      have h1 : setPairSupDist (realAnnulusL j) (realAnnulusR j) ^ (s * p) ≤
          (4 * (2 : ℝ) ^ j) ^ (s * p) :=
        Real.rpow_le_rpow (setPairSupDist_nonneg _ _) hD_le hsp_pos.le
      have h2 : ((2 : ℝ) ^ j) ^ (s * p) ≤ (2 : ℝ) ^ j := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h2j_ge1 hsp
      have h3 : 4 * (2 : ℝ) ^ p * setPairSupDist (realAnnulusL j) (realAnnulusR j) ^ (s * p) ≤
          4 * (2 : ℝ) ^ p * 4 ^ (s * p) * (2 : ℝ) ^ j := by
        rw [Real.mul_rpow (by norm_num) h2j_pos.le] at h1
        calc 4 * (2 : ℝ) ^ p * setPairSupDist (realAnnulusL j) (realAnnulusR j) ^ (s * p)
            ≤ 4 * (2 : ℝ) ^ p * (4 ^ (s * p) * ((2 : ℝ) ^ j) ^ (s * p)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 4 * (2 : ℝ) ^ p * (4 ^ (s * p) * (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          _ = 4 * (2 : ℝ) ^ p * 4 ^ (s * p) * (2 : ℝ) ^ j := by ring
      exact (ENNReal.ofReal_le_ofReal h3).trans_eq (ENNReal.ofReal_mul (by positivity))
    have havg_sum : ⨍⁻ x in realAnnulusL j, g x ^ p ∂μ +
          ⨍⁻ y in realAnnulusR j, g y ^ p ∂μ =
        (ENNReal.ofReal ((2 : ℝ) ^ j))⁻¹ *
          ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by
      rw [setLAverage_eq, setLAverage_eq, hμAL, hμAR, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul, ← mul_add, hA_eq, lintegral_union hAR_meas hdisj]
    have hprod_le : ENNReal.ofReal ((2 : ℝ) ^ p) ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ p * 4 ^ (s * p)) *
          ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by
      have h2j_ne0 : ENNReal.ofReal ((2 : ℝ) ^ j) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr h2j_pos).ne'
      calc ENNReal.ofReal ((2 : ℝ) ^ p)
          ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ p *
                setPairSupDist (realAnnulusL j) (realAnnulusR j) ^ (s * p)) *
              (⨍⁻ x in realAnnulusL j, g x ^ p ∂μ +
                ⨍⁻ y in realAnnulusR j, g y ^ p ∂μ) := hest
        _ ≤ (ENNReal.ofReal (4 * (2 : ℝ) ^ p * 4 ^ (s * p)) * ENNReal.ofReal ((2 : ℝ) ^ j)) *
              ((ENNReal.ofReal ((2 : ℝ) ^ j))⁻¹ *
                ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ) := by
            rw [havg_sum]
            gcongr
        _ = ENNReal.ofReal (4 * (2 : ℝ) ^ p * 4 ^ (s * p)) *
              (ENNReal.ofReal ((2 : ℝ) ^ j) * (ENNReal.ofReal ((2 : ℝ) ^ j))⁻¹) *
              ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by ring
        _ = ENNReal.ofReal (4 * (2 : ℝ) ^ p * 4 ^ (s * p)) *
              ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by
            rw [ENNReal.mul_inv_cancel h2j_ne0 ENNReal.ofReal_ne_top, mul_one]
    have hK_pos : (0 : ℝ) < (4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p) := by positivity
    have hK_ne0 : ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hK_pos).ne'
    calc c₀ = ENNReal.ofReal ((2 : ℝ) ^ p) /
            ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p)) := by
          dsimp only [c₀]
          rw [ENNReal.ofReal_div_of_pos hK_pos]
      _ ≤ (ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p)) *
            ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ) /
            ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ p * (4 : ℝ) ^ (s * p)) :=
          ENNReal.div_le_div_right hprod_le _
      _ = ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hK_ne0 ENNReal.ofReal_ne_top]
  have htsum_le : ∑' j : ℕ, ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ ≤
      ∫⁻ x, g x ^ p ∂μ := by
    rw [← lintegral_iUnion (fun j ↦ measurableSet_annulus 2 realZero ((2 : ℝ) ^ j))
      (pairwise_disjoint_annulus_pow one_lt_two realZero)]
    exact setLIntegral_le_lintegral _ _
  have htsum_ne_top :
      (∑' j : ℕ, ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ) ≠ ⊤ :=
    (htsum_le.trans_lt hg_top).ne
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top htsum_ne_top hc₀_pos.ne'
  have huniv : (Set.univ : Set ℕ) ⊆
      {j : ℕ | c₀ ≤ ∫⁻ x in annulus 2 realZero ((2 : ℝ) ^ j), g x ^ p ∂μ} :=
    fun j _ ↦ hterm_ge j
  exact Set.infinite_univ (hfin.subset huniv)

/-- In the real-line setting (`Q = 1`), if `0 < s`, `0 < p`, and `1 < s * p`, then all of
`ℝ` (`Set.univ`) is `(s, p)`-thin at infinity. -/
theorem isSPThinAtInfinity_univ_example_of_gt {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hsp : 1 < s * p) :
    IsSPThinAtInfinity s p 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume))
      ((0 : ℝ) : NullMeasurableSpace ℝ volume) Set.univ := by
  have hstand := isStandingMetricMeasure_real_completion
  have hQ : IteratedDoublingWith ((2 : ℝ) ^ 2)⁻¹ 1
      (volume.completion : Measure (NullMeasurableSpace ℝ volume)) := by
    simpa only [Real.logb_self_eq_one one_lt_two] using hstand.iteratedDoublingWith
  exact isSPThinAtInfinity_of_preconnected_of_lt hstand hQ hs0 hp hsp
    ((0 : ℝ) : NullMeasurableSpace ℝ volume) Set.univ

end ExampleRealLine

/-! ### 7. Main Limit-at-Infinity Theorems -/

section MainTheorems

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Main theorem for homogeneous Hajłasz–Sobolev spaces `\dot{M}^{s,p}(X)`: if `0 < s`,
`0 < p < ∞`, `s * p < σ` (where `σ` is an iterated reverse doubling exponent), and
`u ∈ \dot{M}^{s,p}(X)` is `M^{s,p}`-quasicontinuous, then there exists a constant `c : ℝ`
independent of `O` such that the medians `m_u(A_{\kappa^j}(O))` converge to `c` for all `O`,
and for each `O : X` there exists an `(s, p)`-thin set `E` at infinity such that
`u(x) → c` as `dist x O → ∞` outside `E`. -/
theorem exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz
    {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hsp : s * p < σ) {u : X → EReal} (hu : MemDotHajlasz s p μ u)
    (hu_qc : IsMSpQuasicontinuous s p μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X, IsSPThinAtInfinity s p κ μ O E ∧ HasLimitAtInfinityOutside u O E c := by
  obtain ⟨c, hc⟩ := exists_tendsto_median_annulus_const h hσ hs0 hp hsp hu
  refine ⟨c, hc, fun O ↦ ?_⟩
  exact exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_tendsto_median h hs0 hp
    hu hu_qc O c (hc O)

/-- Canonical-exponent variant of
`exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz` using
`σ = -Real.logb κ c_R`. -/
theorem exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz_of_lt_neg_logb
    {c_μ c_R κ : ℝ} {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hsp : s * p < -Real.logb κ c_R)
    {u : X → EReal} (hu : MemDotHajlasz s p μ u) (hu_qc : IsMSpQuasicontinuous s p μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X, IsSPThinAtInfinity s p κ μ O E ∧ HasLimitAtInfinityOutside u O E c :=
  exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz h
    h.iteratedReverseDoublingWith hs0 hp hsp hu hu_qc

/-- Main theorem for inhomogeneous Hajłasz–Sobolev spaces `M^{s,p}(X)`: for all `0 < s` and
`0 < p < ∞` (without requiring `s * p < σ`), if `u ∈ M^{s,p}(X)` is `M^{s,p}`-quasicontinuous,
then for every basepoint `O : X` there exists an `(s, p)`-thin set `E` at infinity such that
`u(x) → 0` as `dist x O → ∞` outside `E`. -/
theorem exists_isSPThinAtInfinity_hasLimitZeroAtInfinityOutside_of_memHajlasz
    {c_μ c_R κ : ℝ} {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p)
    {u : X → EReal} (hu : MemHajlasz s p μ u) (hu_qc : IsMSpQuasicontinuous s p μ u)
    (O : X) :
    ∃ E : Set X, IsSPThinAtInfinity s p κ μ O E ∧ HasLimitAtInfinityOutside u O E 0 :=
  exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_tendsto_median h hs0 hp
    hu.memDotHajlasz hu_qc O 0 (tendsto_median_annulus_zero_of_inLp h hp hu.inLp O)

end MainTheorems

/-! ### 8. Non-Vacuity Witness on Completed ℝ -/

section NonVacuity

open scoped Papers.arxiv_2506_05037

/-- Non-vacuity witness on `(NullMeasurableSpace ℝ volume, volume.completion)` with `s = 1 / 2`,
`p = 1`, `σ = 1` (`s * p < σ`): the tent cutoff `u x = max 0 (1 - dist x 0)` satisfies
`MemHajlasz (1 / 2) 1` and `IsMSpQuasicontinuous (1 / 2) 1`, admits an `(s, p)`-thin set `E`
with unbounded complement on which `u(x) → 0`, and its medians converge to `0`. -/
theorem exists_nonvacuous_limitAtInfinity_witness_real :
    ∃ (u : NullMeasurableSpace ℝ volume → EReal) (E : Set (NullMeasurableSpace ℝ volume)),
      MemHajlasz (1 / 2) 1 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      IsMSpQuasicontinuous (1 / 2) 1
        (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      IsSPThinAtInfinity (1 / 2) 1 2
        (volume.completion : Measure (NullMeasurableSpace ℝ volume))
        ((0 : ℝ) : NullMeasurableSpace ℝ volume) E ∧
      HasLimitAtInfinityOutside u ((0 : ℝ) : NullMeasurableSpace ℝ volume) E 0 ∧
      ∀ N : ℕ, ∃ x : NullMeasurableSpace ℝ volume,
        x ∉ E ∧ (N : ℝ) < dist x ((0 : ℝ) : NullMeasurableSpace ℝ volume) := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  let O : NullMeasurableSpace ℝ volume := ((0 : ℝ) : NullMeasurableSpace ℝ volume)
  have hstand := isStandingMetricMeasure_real_completion
  have hσ : IteratedReverseDoublingWith (1 / 2 : ℝ)⁻¹ 1 μ := by
    have hlog : -Real.logb 2 (1 / 2 : ℝ) = 1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two, neg_neg]
    simpa only [hlog] using hstand.iteratedReverseDoublingWith
  let u : NullMeasurableSpace ℝ volume → EReal :=
    fun x ↦ ((max (0 : ℝ) (1 - dist x O) : ℝ) : EReal)
  have hu : MemHajlasz (1 / 2) 1 μ u := by
    simpa only [div_one] using memHajlasz_cutoff (s := 1 / 2) (p := 1) (by norm_num)
      (by norm_num) zero_lt_one O zero_lt_one (hstand.measure_ball_lt_top O zero_lt_one)
  have hu_qc : IsMSpQuasicontinuous (1 / 2) 1 μ u :=
    IsMSpQuasicontinuous.of_continuous zero_lt_one μ
      (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))
  obtain ⟨E, hE_thin, hE_lim⟩ :=
    exists_isSPThinAtInfinity_hasLimitZeroAtInfinityOutside_of_memHajlasz hstand (by norm_num)
      zero_lt_one hu hu_qc O
  refine ⟨u, E, hu, hu_qc, hE_thin, hE_lim, ?_⟩
  exact exists_not_mem_dist_gt_of_isSPThinAtInfinity hstand hσ (by norm_num)
    zero_lt_one (by norm_num) hE_thin

end NonVacuity

end

end Papers.arxiv_2506_05037
