module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Tomooki Yuasa, "How fake
   news can turn against its spreader", arXiv:2504.17820 (v1), https://arxiv.org/abs/2504.17820v1,
   DOI: https://doi.org/10.1371/journal.pone.0331608. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17820.SingleSource
public import TauCeti.Probability.Distributions.Categorical.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Overshoot Effect and Five-Candidate Disinformation Witnesses

Formalizes Section *"The overshoot effect"* (`FN_Reversal.tex`, lines 544–607, Eqs. (21)–(22))
and the five-candidate uniform-prior Gaussian witnesses of Figure 1 (`FN_Reversal.tex`,
lines 144–172, `fig_1.png`) from Dorje C. Brody and Tomooki Yuasa, *How fake news can turn
against its spreader* (`arXiv:2504.17820v1`).

## Main declarations

- `Papers.arxiv_2504_17820.wonhamPosterior_eq_exp_ratio`: explicit Gaussian Bayes ratio
  representation of `π_k(ξ)` (`FN_Reversal.tex` Eq. (21)).
- `Papers.arxiv_2504_17820.tendsto_wonhamPosterior_max_atTop`,
  `Papers.arxiv_2504_17820.tendsto_wonhamPosterior_min_atBot`,
  `Papers.arxiv_2504_17820.sSup_wonhamPosterior_max_eq_one`,
  `Papers.arxiv_2504_17820.sSup_wonhamPosterior_min_eq_one`,
  `Papers.arxiv_2504_17820.sSup_wonhamPosterior_interior_lt_one`: boundary asymptotics showing
  that extreme candidate posteriors attain supremum `1` while interior candidate posteriors are
  strictly bounded below `1` (`FN_Reversal.tex` lines 583–587).
- `Papers.arxiv_2504_17820.posteriorMean_eq_iff_criticalPoint`,
  `Papers.arxiv_2504_17820.existsUnique_posteriorMean_eq`,
  `Papers.arxiv_2504_17820.strictMonoOn_wonhamPosterior_Iic`,
  `Papers.arxiv_2504_17820.strictAntiOn_wonhamPosterior_Ici`: unique interior peak characterised
  by `𝔼[X | ξ*] = x_k` and strict unimodality (`FN_Reversal.tex` lines 600–602).
- `Papers.arxiv_2504_17820.overshoot_decrease_past_peak`,
  `Papers.arxiv_2504_17820.overshoot_overtaken_by_max`,
  `Papers.arxiv_2504_17820.overshoot_asymptotic_vanishing`, and symmetric left-overshoot
  counterparts (`FN_Reversal.tex` lines 602–607).
- `Papers.arxiv_2504_17820.fiveCandidatePrior`,
  `Papers.arxiv_2504_17820.fiveCandidatePositions`,
  `Papers.arxiv_2504_17820.fiveCandidateSimplex`,
  `Papers.arxiv_2504_17820.fiveCandidate_channel_witness`,
  `Papers.arxiv_2504_17820.fiveCandidate_fig1_skew_witness`,
  `Papers.arxiv_2504_17820.fiveCandidate_overshoot_witness`: intended-domain Gaussian
  witnesses for five ordered policy positions `x_k = k + 1` with `σ = 1/2` (`Fig. 1` & Sec. 4).

## Source correspondence

- `FN_Reversal.tex` Eq. (21): `wonhamPosterior_eq_exp_ratio`.
- `FN_Reversal.tex` lines 583–587 (`max π_1 = max π_n = 1`, `max π_k < 1`):
  `sSup_wonhamPosterior_max_eq_one`, `sSup_wonhamPosterior_min_eq_one`,
  `sSup_wonhamPosterior_interior_lt_one`.
- `FN_Reversal.tex` lines 600–602 (single peak at `𝔼[X | ξ] = x_k`):
  `posteriorMean_eq_iff_criticalPoint`, `existsUnique_posteriorMean_eq`,
  `strictMonoOn_wonhamPosterior_Iic`, `strictAntiOn_wonhamPosterior_Ici`.
- `FN_Reversal.tex` lines 602–607 (overshoot and overtaking by `x_n`):
  `overshoot_decrease_past_peak`, `overshoot_overtaken_by_max`,
  `overshoot_decrease_and_overtaken_of_gt`, `overshoot_asymptotic_vanishing`.
- `FN_Reversal.tex` lines 144–172 (`Fig. 1`): `fiveCandidatePrior`,
  `fiveCandidatePositions`, `fiveCandidateSimplex`, `fiveCandidate_channel_witness`,
  `fiveCandidate_fig1_skew_witness`, `fiveCandidate_overshoot_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_17820

/-! ### 1. Gaussian Bayes Ratio (Eq. 21) and Boundary Asymptotics -/

section BoundaryAsymptotics

variable {ι : Type*} [Fintype ι]

/-- Explicit exponential ratio formula for the unit-variance Gaussian posterior
(`FN_Reversal.tex` Eq. (21)). -/
theorem wonhamPosterior_eq_exp_ratio (p x : ι → ℝ) (σ ξ : ℝ) (k : ι) :
    wonhamPosterior p x σ 1 ξ k =
      (p k * Real.exp (σ * x k * ξ - (1 / 2 : ℝ) * σ ^ 2 * x k ^ 2)) /
        ∑ j, p j * Real.exp (σ * x j * ξ - (1 / 2 : ℝ) * σ ^ 2 * x j ^ 2) := by
  simp only [wonhamPosterior_def, wonhamDenom_def, wonhamWeight_def, mul_one]

/-- Normalizing a Wonham weight by a reference state `y₀`:
`wonhamWeight σ y t ξ / wonhamWeight σ y₀ t ξ = exp (σ * (y - y₀) * ξ - c)`. -/
private lemma wonhamWeight_div_wonhamWeight (σ : ℝ) (y y₀ t ξ : ℝ) :
    wonhamWeight σ y t ξ / wonhamWeight σ y₀ t ξ =
      Real.exp (σ * (y - y₀) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (y ^ 2 - y₀ ^ 2) * t) := by
  simp only [wonhamWeight_def, ← Real.exp_sub]
  congr 1
  ring

/-- Normalized weight of any state strictly to the left of `y_max` vanishes as `ξ → +∞`. -/
private lemma tendsto_wonhamWeight_div_atTop_zero {y y_max : ℝ} (hy : y < y_max)
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamWeight σ y t ξ / wonhamWeight σ y_max t ξ) atTop (𝓝 0) := by
  simp_rw [wonhamWeight_div_wonhamWeight]
  have hneg : σ * (y - y_max) < 0 := mul_neg_of_pos_of_neg hσ (sub_neg.mpr hy)
  have hexp : Tendsto (fun ξ : ℝ ↦
      σ * (y - y_max) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (y ^ 2 - y_max ^ 2) * t) atTop atBot :=
    tendsto_atBot_add_const_right atTop _ ((tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_id)
  exact Real.tendsto_exp_atBot.comp hexp

/-- Normalized weight of any state strictly to the right of `y_min` vanishes as `ξ → -∞`. -/
private lemma tendsto_wonhamWeight_div_atBot_zero {y_min y : ℝ} (hy : y_min < y)
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamWeight σ y t ξ / wonhamWeight σ y_min t ξ) atBot (𝓝 0) := by
  simp_rw [wonhamWeight_div_wonhamWeight]
  have hpos : 0 < σ * (y - y_min) := mul_pos hσ (sub_pos.mpr hy)
  have hexp : Tendsto (fun ξ : ℝ ↦
      σ * (y - y_min) * ξ - (1 / 2 : ℝ) * σ ^ 2 * (y ^ 2 - y_min ^ 2) * t) atBot atBot :=
    tendsto_atBot_add_const_right atBot _ (tendsto_id.const_mul_atBot hpos)
  exact Real.tendsto_exp_atBot.comp hexp

/-- Any state `k` with `x k < x k_max` has posterior probability tending to `0` as `ξ → +∞`. -/
theorem tendsto_wonhamPosterior_atTop_zero_of_lt {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamPosterior p x σ t ξ k) atTop (𝓝 0) := by
  have hnum : Tendsto (fun ξ ↦
      (p k / p k_max) * (wonhamWeight σ (x k) t ξ / wonhamWeight σ (x k_max) t ξ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_wonhamWeight_div_atTop_zero hx hσ t).const_mul (p k / p k_max)
  refine squeeze_zero (fun ξ ↦ wonhamPosterior_nonneg (fun l ↦ (hp l).le) x σ t ξ k)
    (fun ξ ↦ ?_) hnum
  rw [wonhamPosterior_def]
  have hw_pos : 0 < wonhamWeight σ (x k_max) t ξ := wonhamWeight_pos _ _ _ _
  have hden_ge : p k_max * wonhamWeight σ (x k_max) t ξ ≤ wonhamDenom p x σ t ξ := by
    rw [wonhamDenom_def]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp j).le (wonhamWeight_pos _ _ _ _).le)
      (Finset.mem_univ k_max)
  have hpos_term : 0 < p k_max * wonhamWeight σ (x k_max) t ξ := mul_pos (hp k_max) hw_pos
  calc p k * wonhamWeight σ (x k) t ξ / wonhamDenom p x σ t ξ
      ≤ p k * wonhamWeight σ (x k) t ξ / (p k_max * wonhamWeight σ (x k_max) t ξ) :=
        div_le_div_of_nonneg_left (mul_nonneg (hp k).le (wonhamWeight_pos _ _ _ _).le)
          hpos_term hden_ge
    _ = (p k / p k_max) * (wonhamWeight σ (x k) t ξ / wonhamWeight σ (x k_max) t ξ) := by ring

/-- Any state `k` with `x k_min < x k` has posterior probability tending to `0` as `ξ → -∞`. -/
theorem tendsto_wonhamPosterior_atBot_zero_of_gt {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k : ι} (hx : x k_min < x k) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamPosterior p x σ t ξ k) atBot (𝓝 0) := by
  have hnum : Tendsto (fun ξ ↦
      (p k / p k_min) * (wonhamWeight σ (x k) t ξ / wonhamWeight σ (x k_min) t ξ)) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_wonhamWeight_div_atBot_zero hx hσ t).const_mul (p k / p k_min)
  refine squeeze_zero (fun ξ ↦ wonhamPosterior_nonneg (fun l ↦ (hp l).le) x σ t ξ k)
    (fun ξ ↦ ?_) hnum
  rw [wonhamPosterior_def]
  have hw_pos : 0 < wonhamWeight σ (x k_min) t ξ := wonhamWeight_pos _ _ _ _
  have hden_ge : p k_min * wonhamWeight σ (x k_min) t ξ ≤ wonhamDenom p x σ t ξ := by
    rw [wonhamDenom_def]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp j).le (wonhamWeight_pos _ _ _ _).le)
      (Finset.mem_univ k_min)
  have hpos_term : 0 < p k_min * wonhamWeight σ (x k_min) t ξ := mul_pos (hp k_min) hw_pos
  calc p k * wonhamWeight σ (x k) t ξ / wonhamDenom p x σ t ξ
      ≤ p k * wonhamWeight σ (x k) t ξ / (p k_min * wonhamWeight σ (x k_min) t ξ) :=
        div_le_div_of_nonneg_left (mul_nonneg (hp k).le (wonhamWeight_pos _ _ _ _).le)
          hpos_term hden_ge
    _ = (p k / p k_min) * (wonhamWeight σ (x k) t ξ / wonhamWeight σ (x k_min) t ξ) := by ring

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun ξ ↦ ∑ a ∈ s, f a ξ) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [zero_add] using ha0.add hs0

/-- The unique rightmost state `k_max` (`x j < x k_max` for all `j ≠ k_max`) has posterior
probability tending to `1` as `ξ → +∞` (`FN_Reversal.tex` lines 583–585). -/
theorem tendsto_wonhamPosterior_max_atTop {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_max : ι} (hmax : ∀ j, j ≠ k_max → x j < x k_max) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamPosterior p x σ t ξ k_max) atTop (𝓝 1) := by
  classical
  have hsum_eq (ξ : ℝ) : wonhamPosterior p x σ t ξ k_max =
      1 - ∑ j ∈ Finset.univ.erase k_max, wonhamPosterior p x σ t ξ j := by
    have hden_ne : wonhamDenom p x σ t ξ ≠ 0 :=
      (wonhamDenom_pos (fun l ↦ (hp l).le) ⟨k_max, hp k_max⟩ x σ t ξ).ne'
    have h1 := sum_wonhamPosterior_eq_one hden_ne
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wonhamPosterior p x σ t ξ j)
      (Finset.mem_univ k_max)] at h1
    linarith
  simp_rw [hsum_eq]
  have hrest : Tendsto (fun ξ ↦ ∑ j ∈ Finset.univ.erase k_max, wonhamPosterior p x σ t ξ j)
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.univ.erase k_max) fun j hj ↦
      tendsto_wonhamPosterior_atTop_zero_of_lt hp (hmax j (Finset.ne_of_mem_erase hj)) hσ t
  simpa only [sub_zero] using tendsto_const_nhds.sub hrest

/-- The unique leftmost state `k_min` (`x k_min < x j` for all `j ≠ k_min`) has posterior
probability tending to `1` as `ξ → -∞` (`FN_Reversal.tex` lines 583–585). -/
theorem tendsto_wonhamPosterior_min_atBot {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min : ι} (hmin : ∀ j, j ≠ k_min → x k_min < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun ξ ↦ wonhamPosterior p x σ t ξ k_min) atBot (𝓝 1) := by
  classical
  have hsum_eq (ξ : ℝ) : wonhamPosterior p x σ t ξ k_min =
      1 - ∑ j ∈ Finset.univ.erase k_min, wonhamPosterior p x σ t ξ j := by
    have hden_ne : wonhamDenom p x σ t ξ ≠ 0 :=
      (wonhamDenom_pos (fun l ↦ (hp l).le) ⟨k_min, hp k_min⟩ x σ t ξ).ne'
    have h1 := sum_wonhamPosterior_eq_one hden_ne
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wonhamPosterior p x σ t ξ j)
      (Finset.mem_univ k_min)] at h1
    linarith
  simp_rw [hsum_eq]
  have hrest : Tendsto (fun ξ ↦ ∑ j ∈ Finset.univ.erase k_min, wonhamPosterior p x σ t ξ j)
      atBot (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.univ.erase k_min) fun j hj ↦
      tendsto_wonhamPosterior_atBot_zero_of_gt hp (hmin j (Finset.ne_of_mem_erase hj)) hσ t
  simpa only [sub_zero] using tendsto_const_nhds.sub hrest

/-- Helper: any function bounded above by `1` whose limit at `atTop` is `1` has `sSup = 1`. -/
private lemma sSup_range_eq_one_of_tendsto_atTop {f : ℝ → ℝ} (hle : ∀ ξ, f ξ ≤ 1)
    (htend : Tendsto f atTop (𝓝 1)) :
    sSup (Set.range f) = 1 ∧ (⨆ ξ, f ξ) = 1 := by
  have hbdd : BddAbove (Set.range f) := ⟨1, Set.forall_mem_range.mpr hle⟩
  have hsup : sSup (Set.range f) = 1 := by
    refine le_antisymm (csSup_le (Set.range_nonempty f) (Set.forall_mem_range.mpr hle)) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨ξ, hξ⟩ := ((tendsto_order.mp htend).1 (1 - ε) (by linarith)).exists
    have hle_sup : f ξ ≤ sSup (Set.range f) := le_csSup hbdd ⟨ξ, rfl⟩
    linarith
  exact ⟨hsup, hsup⟩

/-- Helper: any function bounded above by `1` whose limit at `atBot` is `1` has `sSup = 1`. -/
private lemma sSup_range_eq_one_of_tendsto_atBot {f : ℝ → ℝ} (hle : ∀ ξ, f ξ ≤ 1)
    (htend : Tendsto f atBot (𝓝 1)) :
    sSup (Set.range f) = 1 ∧ (⨆ ξ, f ξ) = 1 := by
  have hbdd : BddAbove (Set.range f) := ⟨1, Set.forall_mem_range.mpr hle⟩
  have hsup : sSup (Set.range f) = 1 := by
    refine le_antisymm (csSup_le (Set.range_nonempty f) (Set.forall_mem_range.mpr hle)) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨ξ, hξ⟩ := ((tendsto_order.mp htend).1 (1 - ε) (by linarith)).exists
    have hle_sup : f ξ ≤ sSup (Set.range f) := le_csSup hbdd ⟨ξ, rfl⟩
    linarith
  exact ⟨hsup, hsup⟩

/-- Supremum `1` for the unique rightmost state `k_max` (`FN_Reversal.tex` line 583). -/
theorem sSup_wonhamPosterior_max_eq_one {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_max : ι} (hmax : ∀ j, j ≠ k_max → x j < x k_max) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    sSup (Set.range (fun ξ ↦ wonhamPosterior p x σ t ξ k_max)) = 1 ∧
      (⨆ ξ, wonhamPosterior p x σ t ξ k_max) = 1 :=
  sSup_range_eq_one_of_tendsto_atTop
    (fun ξ ↦ wonhamPosterior_le_one (fun l ↦ (hp l).le) x σ t ξ k_max)
    (tendsto_wonhamPosterior_max_atTop hp hmax hσ t)

/-- Supremum `1` for the unique leftmost state `k_min` (`FN_Reversal.tex` line 583). -/
theorem sSup_wonhamPosterior_min_eq_one {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min : ι} (hmin : ∀ j, j ≠ k_min → x k_min < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    sSup (Set.range (fun ξ ↦ wonhamPosterior p x σ t ξ k_min)) = 1 ∧
      (⨆ ξ, wonhamPosterior p x σ t ξ k_min) = 1 :=
  sSup_range_eq_one_of_tendsto_atBot
    (fun ξ ↦ wonhamPosterior_le_one (fun l ↦ (hp l).le) x σ t ξ k_min)
    (tendsto_wonhamPosterior_min_atBot hp hmin hσ t)

/-- The posterior expectation `𝔼[X | ξ]` converges to the rightmost value `x k_max` as `ξ → +∞`. -/
theorem tendsto_posteriorMean_atTop {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_max : ι} (hmax : ∀ j, x j ≤ x k_max) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (posteriorMean p x σ t) atTop (𝓝 (x k_max)) := by
  have hdiff (ξ : ℝ) : posteriorMean p x σ t ξ - x k_max =
      ∑ j, (x j - x k_max) * wonhamPosterior p x σ t ξ j := by
    have hden_ne : wonhamDenom p x σ t ξ ≠ 0 :=
      (wonhamDenom_pos (fun l ↦ (hp l).le) ⟨k_max, hp k_max⟩ x σ t ξ).ne'
    have h1 := sum_wonhamPosterior_eq_one hden_ne
    rw [posteriorMean_def]
    calc (∑ j, x j * wonhamPosterior p x σ t ξ j) - x k_max
        = (∑ j, x j * wonhamPosterior p x σ t ξ j) -
            x k_max * ∑ j, wonhamPosterior p x σ t ξ j := by rw [h1, mul_one]
      _ = ∑ j, (x j - x k_max) * wonhamPosterior p x σ t ξ j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero : Tendsto (fun ξ ↦ posteriorMean p x σ t ξ - x k_max) atTop (𝓝 0) := by
    simp_rw [hdiff]
    refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hmax j) with heq | hlt
    · simp [heq]
    · simpa only [mul_zero] using
        (tendsto_wonhamPosterior_atTop_zero_of_lt hp hlt hσ t).const_mul (x j - x k_max)
  simpa only [sub_add_cancel, zero_add] using hzero.add_const (x k_max)

/-- The posterior expectation `𝔼[X | ξ]` converges to the leftmost value `x k_min` as `ξ → -∞`. -/
theorem tendsto_posteriorMean_atBot {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min : ι} (hmin : ∀ j, x k_min ≤ x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (posteriorMean p x σ t) atBot (𝓝 (x k_min)) := by
  have hdiff (ξ : ℝ) : posteriorMean p x σ t ξ - x k_min =
      ∑ j, (x j - x k_min) * wonhamPosterior p x σ t ξ j := by
    have hden_ne : wonhamDenom p x σ t ξ ≠ 0 :=
      (wonhamDenom_pos (fun l ↦ (hp l).le) ⟨k_min, hp k_min⟩ x σ t ξ).ne'
    have h1 := sum_wonhamPosterior_eq_one hden_ne
    rw [posteriorMean_def]
    calc (∑ j, x j * wonhamPosterior p x σ t ξ j) - x k_min
        = (∑ j, x j * wonhamPosterior p x σ t ξ j) -
            x k_min * ∑ j, wonhamPosterior p x σ t ξ j := by rw [h1, mul_one]
      _ = ∑ j, (x j - x k_min) * wonhamPosterior p x σ t ξ j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero : Tendsto (fun ξ ↦ posteriorMean p x σ t ξ - x k_min) atBot (𝓝 0) := by
    simp_rw [hdiff]
    refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hmin j) with heq | hlt
    · simp [heq]
    · simpa only [mul_zero] using
        (tendsto_wonhamPosterior_atBot_zero_of_gt hp hlt hσ t).const_mul (x j - x k_min)
  simpa only [sub_add_cancel, zero_add] using hzero.add_const (x k_min)

/-- Every interior candidate `k` (`∃ i, x i < x k` and `∃ j, x k < x j`) attains a global
maximum `ξstar` with supremum strictly less than `1` (`FN_Reversal.tex` lines 584–587). -/
theorem sSup_wonhamPosterior_interior_lt_one {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hleft : ∃ i, x i < x k) (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∃ ξstar : ℝ,
      IsMaxOn (fun ξ ↦ wonhamPosterior p x σ t ξ k) Set.univ ξstar ∧
      sSup (Set.range (fun ξ ↦ wonhamPosterior p x σ t ξ k)) =
        wonhamPosterior p x σ t ξstar k ∧
      wonhamPosterior p x σ t ξstar k < 1 := by
  obtain ⟨ξstar, hcrit, _⟩ := existsUnique_wonhamPosterior_criticalPoint hp hleft hright hσ t
  have hle (ξ : ℝ) : wonhamPosterior p x σ t ξ k ≤ wonhamPosterior p x σ t ξstar k :=
    wonhamPosterior_le_criticalPoint hp hright hσ t hcrit ξ
  have hsup : sSup (Set.range (fun ξ ↦ wonhamPosterior p x σ t ξ k)) =
      wonhamPosterior p x σ t ξstar k := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hle))
      (le_csSup ⟨wonhamPosterior p x σ t ξstar k, Set.forall_mem_range.mpr hle⟩ ⟨ξstar, rfl⟩)
  exact ⟨ξstar, fun ξ _ ↦ hle ξ, hsup, wonhamPosterior_criticalPoint_lt_one hp hright σ t ξstar⟩

end BoundaryAsymptotics

/-! ### 2. Unique Interior Peak `𝔼[X | ξ*] = x_k` and Strict Unimodality -/

section InteriorPeak

variable {ι : Type*} [Fintype ι]

/-- Equivalence between the posterior mean condition `𝔼[X | ξ] = x_k` and the critical-point
equation `∑ j, (x_j - x_k) p_j w_σ(x_j, t, ξ) = 0` (`FN_Reversal.tex` lines 600–602). -/
theorem posteriorMean_eq_iff_criticalPoint {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_pos : ∃ j, 0 < p j) (x : ι → ℝ) (σ t ξ : ℝ) (k : ι) :
    posteriorMean p x σ t ξ = x k ↔
      ∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ = 0 := by
  have hden_ne : wonhamDenom p x σ t ξ ≠ 0 := (wonhamDenom_pos hp hp_pos x σ t ξ).ne'
  have h1 := sum_wonhamPosterior_eq_one hden_ne
  have hdiff : posteriorMean p x σ t ξ - x k =
      (∑ j, (x j - x k) * p j * wonhamWeight σ (x j) t ξ) / wonhamDenom p x σ t ξ := by
    rw [posteriorMean_def, Finset.sum_div]
    calc (∑ j, x j * wonhamPosterior p x σ t ξ j) - x k
        = (∑ j, x j * wonhamPosterior p x σ t ξ j) -
            x k * ∑ j, wonhamPosterior p x σ t ξ j := by rw [h1, mul_one]
      _ = ∑ j, ((x j - x k) * p j * wonhamWeight σ (x j) t ξ) / wonhamDenom p x σ t ξ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [wonhamPosterior_def]
          ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hden_ne]

/-- **Unique interior peak (`FN_Reversal.tex` lines 600–602)**: for any interior candidate `k`
(`∃ i, x i < x k` and `∃ j, x k < x j`), there is a unique observation `ξ* : ℝ` at which
`𝔼[X | ξ*] = x_k`. -/
theorem existsUnique_posteriorMean_eq {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hleft : ∃ i, x i < x k) (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∃! ξstar : ℝ, posteriorMean p x σ t ξstar = x k := by
  simp_rw [posteriorMean_eq_iff_criticalPoint (fun l ↦ (hp l).le) ⟨k, hp k⟩ x σ t _ k]
  exact existsUnique_wonhamPosterior_criticalPoint hp hleft hright hσ t

/-- Strict monotonicity of `π_k` to the left of its peak `ξ*` (`Set.Iic ξ*`). -/
theorem strictMonoOn_wonhamPosterior_Iic {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k) :
    StrictMonoOn (fun ξ ↦ wonhamPosterior p x σ t ξ k) (Set.Iic ξstar) := by
  obtain ⟨j₀, hj₀⟩ := hright
  have hmono_mean := strictMono_posteriorMean hp hj₀.ne hσ t
  have hcont : Continuous (fun ξ ↦ wonhamPosterior p x σ t ξ k) :=
    continuous_wonhamPosterior (fun l ↦ (hp l).le) ⟨k, hp k⟩ x σ t k
  refine strictMonoOn_of_deriv_pos (convex_Iic ξstar) hcont.continuousOn fun ξ hξ ↦ ?_
  rw [interior_Iic] at hξ
  rw [(hasDerivAt_wonhamPosterior_eq (fun l ↦ (hp l).le) ⟨k, hp k⟩ x σ t k ξ).deriv]
  have hlt : posteriorMean p x σ t ξ < x k := hmean ▸ hmono_mean hξ
  exact mul_pos
    (mul_pos hσ (wonhamPosterior_pos (fun l ↦ (hp l).le) (hp k) x σ t ξ))
    (sub_pos.mpr hlt)

/-- Strict antitonicity of `π_k` to the right of its peak `ξ*` (`Set.Ici ξ*`). -/
theorem strictAntiOn_wonhamPosterior_Ici {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k) :
    StrictAntiOn (fun ξ ↦ wonhamPosterior p x σ t ξ k) (Set.Ici ξstar) := by
  obtain ⟨j₀, hj₀⟩ := hright
  have hmono_mean := strictMono_posteriorMean hp hj₀.ne hσ t
  have hcont : Continuous (fun ξ ↦ wonhamPosterior p x σ t ξ k) :=
    continuous_wonhamPosterior (fun l ↦ (hp l).le) ⟨k, hp k⟩ x σ t k
  refine strictAntiOn_of_deriv_neg (convex_Ici ξstar) hcont.continuousOn fun ξ hξ ↦ ?_
  rw [interior_Ici] at hξ
  rw [(hasDerivAt_wonhamPosterior_eq (fun l ↦ (hp l).le) ⟨k, hp k⟩ x σ t k ξ).deriv]
  have hgt : x k < posteriorMean p x σ t ξ := hmean ▸ hmono_mean hξ
  exact mul_neg_of_pos_of_neg
    (mul_pos hσ (wonhamPosterior_pos (fun l ↦ (hp l).le) (hp k) x σ t ξ))
    (sub_neg.mpr hgt)

/-- Strict global maximality at `ξ*`: for every `ξ ≠ ξ*`, `π_k(ξ) < π_k(ξ*)`. -/
theorem wonhamPosterior_lt_peak_of_ne {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k) {ξ : ℝ} (hne : ξ ≠ ξstar) :
    wonhamPosterior p x σ t ξ k < wonhamPosterior p x σ t ξstar k := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_wonhamPosterior_Iic hp hright hσ t hmean hlt.le le_rfl hlt
  · exact strictAntiOn_wonhamPosterior_Ici hp hright hσ t hmean le_rfl hgt.le hgt

end InteriorPeak

/-! ### 3. The Overshoot and Overtaking Theorems (and General-Variance Corollaries) -/

section OvershootTheorems

variable {ι : Type*} [Fintype ι]

/-- **Rightward overshoot decrease (`FN_Reversal.tex` lines 602–606)**: once the observation `ξ`
passes the peak `ξ*` (`𝔼[X | ξ*] = x_k`), pushing `ξ` further right (`ξ* ≤ ξ₁ < ξ₂`) strictly
decreases the posterior likelihood `π_k`. -/
theorem overshoot_decrease_past_peak {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k)
    {ξ₁ ξ₂ : ℝ} (h1 : ξstar ≤ ξ₁) (h12 : ξ₁ < ξ₂) :
    wonhamPosterior p x σ t ξ₂ k < wonhamPosterior p x σ t ξ₁ k :=
  strictAntiOn_wonhamPosterior_Ici hp hright hσ t hmean h1 (h1.trans h12.le) h12

/-- **Overtaking by a farther-right candidate (`FN_Reversal.tex` lines 605–606)**: whenever
`x k < x k_max` and `ξ` exceeds the pairwise Wonham threshold `wonhamThreshold p x σ t k_max k`,
candidate `k`'s posterior likelihood is strictly overtaken by `π_{k_max}(ξ)`. -/
theorem overshoot_overtaken_by_max {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) {σ : ℝ} (hσ : 0 < σ) (t ξ : ℝ)
    (hgt : wonhamThreshold p x σ t k_max k < ξ) :
    wonhamPosterior p x σ t ξ k < wonhamPosterior p x σ t ξ k_max :=
  (wonhamPosterior_lt_iff_of_lt (fun l ↦ (hp l).le) x (hp k) (hp k_max) hσ hx).mpr hgt

/-- **Combined overshoot and overtaking (`FN_Reversal.tex` lines 602–607)**: for
`max ξ* (wonhamThreshold p x σ t k_max k) < ξ`, `π_k` is strictly decreasing on `[ξ, ∞)` AND
strictly overtaken by `π_{k_max}(ξ)`. -/
theorem overshoot_decrease_and_overtaken_of_gt {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k) {ξ : ℝ}
    (hgt : max ξstar (wonhamThreshold p x σ t k_max k) < ξ) :
    StrictAntiOn (fun u ↦ wonhamPosterior p x σ t u k) (Set.Ici ξ) ∧
      wonhamPosterior p x σ t ξ k < wonhamPosterior p x σ t ξ k_max := by
  have hanti := strictAntiOn_wonhamPosterior_Ici hp ⟨k_max, hx⟩ hσ t hmean
  refine ⟨hanti.mono fun u hu ↦ (le_max_left _ _).trans (hgt.le.trans hu), ?_⟩
  exact overshoot_overtaken_by_max hp hx hσ t ξ ((le_max_right _ _).trans_lt hgt)

/-- **Asymptotic overshoot under excessive positive disinformation**: for any baseline `ξ₀ : ℝ`,
as positive bias `f → +∞`, `π_k(ξ₀ + f) → 0` for every `k` with `x k < x k_max`, while
`π_{k_max}(ξ₀ + f) → 1` when `k_max` is uniquely rightmost. -/
theorem overshoot_asymptotic_vanishing {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) (hmax : ∀ j, j ≠ k_max → x j < x k_max)
    {σ : ℝ} (hσ : 0 < σ) (t ξ₀ : ℝ) :
    Tendsto (fun f ↦ wonhamPosterior p x σ t (ξ₀ + f) k) atTop (𝓝 0) ∧
      Tendsto (fun f ↦ wonhamPosterior p x σ t (ξ₀ + f) k_max) atTop (𝓝 1) :=
  ⟨(tendsto_wonhamPosterior_atTop_zero_of_lt hp hx hσ t).comp
      (tendsto_atTop_add_const_left atTop ξ₀ tendsto_id),
    (tendsto_wonhamPosterior_max_atTop hp hmax hσ t).comp
      (tendsto_atTop_add_const_left atTop ξ₀ tendsto_id)⟩

/-- **Symmetric leftward overshoot decrease**: pushing `ξ` further left past the peak `ξ*`
(`ξ₂ < ξ₁ ≤ ξ*`) strictly decreases the posterior likelihood `π_k`. -/
theorem overshoot_left_decrease_past_peak {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k)
    {ξ₁ ξ₂ : ℝ} (h21 : ξ₂ < ξ₁) (h1 : ξ₁ ≤ ξstar) :
    wonhamPosterior p x σ t ξ₂ k < wonhamPosterior p x σ t ξ₁ k :=
  strictMonoOn_wonhamPosterior_Iic hp hright hσ t hmean (h21.le.trans h1) h1 h21

/-- **Overtaking by a farther-left candidate**: whenever `x k_min < x k` and
`ξ < wonhamThreshold p x σ t k k_min`, `π_k(ξ)` is strictly overtaken by `π_{k_min}(ξ)`. -/
theorem overshoot_overtaken_by_min {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k : ι} (hx : x k_min < x k) {σ : ℝ} (hσ : 0 < σ) (t ξ : ℝ)
    (hlt : ξ < wonhamThreshold p x σ t k k_min) :
    wonhamPosterior p x σ t ξ k < wonhamPosterior p x σ t ξ k_min := by
  rw [wonhamThreshold_symm x (hp k) (hp k_min)] at hlt
  exact (wonhamPosterior_lt_iff_of_gt (fun l ↦ (hp l).le) x (hp k) (hp k_min) hσ hx).mpr hlt

/-- **Combined leftward overshoot and overtaking**: for
`ξ < min ξ* (wonhamThreshold p x σ t k k_min)`, `π_k` is strictly increasing on `(-∞, ξ]` AND
strictly overtaken by `π_{k_min}(ξ)`. -/
theorem overshoot_left_decrease_and_overtaken_of_lt {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k : ι} (hx : x k_min < x k) (hright : ∃ j, x k < x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {ξstar : ℝ} (hmean : posteriorMean p x σ t ξstar = x k) {ξ : ℝ}
    (hlt : ξ < min ξstar (wonhamThreshold p x σ t k k_min)) :
    StrictMonoOn (fun u ↦ wonhamPosterior p x σ t u k) (Set.Iic ξ) ∧
      wonhamPosterior p x σ t ξ k < wonhamPosterior p x σ t ξ k_min := by
  have hmono := strictMonoOn_wonhamPosterior_Iic hp hright hσ t hmean
  refine ⟨hmono.mono fun u hu ↦ hu.trans (hlt.le.trans (min_le_left _ _)), ?_⟩
  exact overshoot_overtaken_by_min hp hx hσ t ξ (hlt.trans_le (min_le_right _ _))

/-- **Asymptotic overshoot under excessive negative disinformation**: for any baseline `ξ₀ : ℝ`,
as negative bias `f → -∞`, `π_k(ξ₀ + f) → 0` for every `k` with `x k_min < x k`, while
`π_{k_min}(ξ₀ + f) → 1` when `k_min` is uniquely leftmost. -/
theorem overshoot_left_asymptotic_vanishing {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k : ι} (hx : x k_min < x k) (hmin : ∀ j, j ≠ k_min → x k_min < x j)
    {σ : ℝ} (hσ : 0 < σ) (t ξ₀ : ℝ) :
    Tendsto (fun f ↦ wonhamPosterior p x σ t (ξ₀ + f) k) atBot (𝓝 0) ∧
      Tendsto (fun f ↦ wonhamPosterior p x σ t (ξ₀ + f) k_min) atBot (𝓝 1) :=
  ⟨(tendsto_wonhamPosterior_atBot_zero_of_gt hp hx hσ t).comp
      (tendsto_atBot_add_const_left atBot ξ₀ tendsto_id),
    (tendsto_wonhamPosterior_min_atBot hp hmin hσ t).comp
      (tendsto_atBot_add_const_left atBot ξ₀ tendsto_id)⟩

/-! #### General-Variance Gaussian `bayesUpdate` Corollaries (`0 < v`) -/

/-- General-variance Gaussian `bayesUpdate` boundary asymptotics for `k_max` and `k`. -/
theorem tendsto_bayesUpdate_gaussian_atTop {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) (hmax : ∀ j, j ≠ k_max → x j < x k_max)
    {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v) :
    Tendsto (fun ξ ↦ bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k) atTop (𝓝 0) ∧
      Tendsto (fun ξ ↦ bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max) atTop (𝓝 1) := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv]
  have hdiv : Tendsto (fun ξ : ℝ ↦ ξ / Real.sqrt (v : ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const hs_pos
  exact ⟨(tendsto_wonhamPosterior_atTop_zero_of_lt hp hx (div_pos hσ hs_pos) 1).comp hdiv,
    (tendsto_wonhamPosterior_max_atTop hp hmax (div_pos hσ hs_pos) 1).comp hdiv⟩

/-- General-variance Gaussian `bayesUpdate` unique interior peak where posterior mean equals
`x k`, together with strict bound `< 1`. -/
theorem existsUnique_bayesUpdate_gaussian_peak {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k : ι} (hleft : ∃ i, x i < x k) (hright : ∃ j, x k < x j)
    {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v) :
    ∃! ξstar : ℝ,
      (∑ j, x j * bayesUpdate p x σ (gaussianPDFReal 0 v) ξstar j = x k) ∧
      (∀ ξ : ℝ,
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k ≤
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξstar k) ∧
      bayesUpdate p x σ (gaussianPDFReal 0 v) ξstar k < 1 := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hs_ne : Real.sqrt (v : ℝ) ≠ 0 := hs_pos.ne'
  obtain ⟨ystar, hy_mean, hy_uniq⟩ :=
    existsUnique_posteriorMean_eq hp hleft hright (div_pos hσ hs_pos) 1
  have hy_crit : ∑ j, (x j - x k) * p j *
      wonhamWeight (σ / Real.sqrt (v : ℝ)) (x j) 1 ystar = 0 :=
    (posteriorMean_eq_iff_criticalPoint (fun l ↦ (hp l).le) ⟨k, hp k⟩ x _ 1 ystar k).mp hy_mean
  refine ⟨Real.sqrt (v : ℝ) * ystar, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, mul_div_cancel_left₀ _ hs_ne,
      ← posteriorMean_def]
    exact hy_mean
  · intro ξ
    simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, mul_div_cancel_left₀ _ hs_ne]
    exact wonhamPosterior_le_criticalPoint hp hright (div_pos hσ hs_pos) 1 hy_crit _
  · simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, mul_div_cancel_left₀ _ hs_ne]
    exact wonhamPosterior_criticalPoint_lt_one hp hright (σ / Real.sqrt (v : ℝ)) 1 ystar
  · intro ξ ⟨hξ_mean, _, _⟩
    simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, ← posteriorMean_def] at hξ_mean
    have hdiv_eq : ξ / Real.sqrt (v : ℝ) = ystar := hy_uniq (ξ / Real.sqrt (v : ℝ)) hξ_mean
    exact ((div_eq_iff hs_ne).mp hdiv_eq).trans (mul_comm _ _)

/-- General-variance Gaussian `bayesUpdate` overshoot and overtaking theorem. -/
theorem overshoot_gaussian_overtaken_and_vanishing {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k k_max : ι} (hx : x k < x k_max) (hmax : ∀ j, j ≠ k_max → x j < x k_max)
    {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v) (ξ₀ : ℝ) :
    (∀ ξ : ℝ,
      Real.sqrt (v : ℝ) * wonhamThreshold p x (σ / Real.sqrt (v : ℝ)) 1 k_max k < ξ →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max) ∧
    Tendsto (fun f ↦ bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ₀ + f) k) atTop (𝓝 0) ∧
    Tendsto (fun f ↦ bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ₀ + f) k_max) atTop (𝓝 1) := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  refine ⟨fun ξ hξ ↦ ?_, ?_, ?_⟩
  · simp_rw [bayesUpdate_gaussianPDFReal p x σ hv]
    exact overshoot_overtaken_by_max hp hx (div_pos hσ hs_pos) 1 _ ((lt_div_iff₀' hs_pos).mpr hξ)
  · have hshift : Tendsto (fun f : ℝ ↦ ξ₀ + f) atTop atTop :=
      tendsto_atTop_add_const_left atTop ξ₀ tendsto_id
    exact (tendsto_bayesUpdate_gaussian_atTop hp hx hmax hσ hv).1.comp hshift
  · have hshift : Tendsto (fun f : ℝ ↦ ξ₀ + f) atTop atTop :=
      tendsto_atTop_add_const_left atTop ξ₀ tendsto_id
    exact (tendsto_bayesUpdate_gaussian_atTop hp hx hmax hσ hv).2.comp hshift

end OvershootTheorems

/-! ### 4. Concrete Five-Candidate Gaussian Intended-Domain Witnesses (Fig. 1 & Sec. 4) -/

section FiveCandidateWitness

/-- Uniform prior `p_k = 1 / 5` over the five policy alternatives in Figure 1
(`FN_Reversal.tex` lines 161–162, `fig_1.png`). -/
@[expose] def fiveCandidatePrior : Fin 5 → ℝ := fun _ ↦ (1 / 5 : ℝ)

/-- Definitional unfolding of `fiveCandidatePrior`. -/
theorem fiveCandidatePrior_def : fiveCandidatePrior = fun _ ↦ (1 / 5 : ℝ) := rfl

/-- Pointwise evaluation of `fiveCandidatePrior`. -/
@[simp, grind =]
theorem fiveCandidatePrior_apply (k : Fin 5) : fiveCandidatePrior k = (1 / 5 : ℝ) := rfl

/-- Strict positivity of `fiveCandidatePrior`. -/
theorem fiveCandidatePrior_pos (k : Fin 5) : 0 < fiveCandidatePrior k := by
  simp only [fiveCandidatePrior_apply]; norm_num

/-- Ordered policy spectrum positions `x_k = (k : ℝ) + 1 ∈ {1, 2, 3, 4, 5}` in Figure 1
(`FN_Reversal.tex` lines 162, 553–555, `fig_1.png`). -/
@[expose] def fiveCandidatePositions : Fin 5 → ℝ := fun k ↦ (k : ℝ) + 1

/-- Definitional unfolding of `fiveCandidatePositions`. -/
theorem fiveCandidatePositions_def : fiveCandidatePositions = fun k : Fin 5 ↦ (k : ℝ) + 1 := rfl

/-- Pointwise evaluation of `fiveCandidatePositions`. -/
@[simp, grind =]
theorem fiveCandidatePositions_apply (k : Fin 5) :
    fiveCandidatePositions k = (k : ℝ) + 1 := rfl

/-- Strict monotonicity of `fiveCandidatePositions` along `Fin 5`. -/
theorem strictMono_fiveCandidatePositions : StrictMono fiveCandidatePositions := by
  intro a b hab
  simp only [fiveCandidatePositions_apply]
  exact add_lt_add_left (Nat.cast_lt.mpr hab) 1

/-- Uniform `ℝ≥0` probability simplex element corresponding to `fiveCandidatePrior`. -/
@[expose] def fiveCandidateSimplex : Convexity.StdSimplex ℝ≥0 (Fin 5) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 5 : ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    norm_num

/-- Real coercion of `fiveCandidateSimplex.weights` agrees with `fiveCandidatePrior`. -/
@[simp]
theorem fiveCandidateSimplex_weights_coe (j : Fin 5) :
    ((fiveCandidateSimplex.weights j : ℝ≥0) : ℝ) = fiveCandidatePrior j := by
  simp only [fiveCandidateSimplex, Finsupp.equivFunOnFinite_symm_apply_apply,
    fiveCandidatePrior_apply]
  norm_num

/-- **Intended-domain probabilistic channel witness (`FN_Reversal.tex` Eq. (2) & Fig. 1)**: on
`Fin 5 × ℝ` equipped with `(TauCeti.Probability.categoricalMeasure fiveCandidateSimplex).prod
(gaussianReal 0 1)`, `S := Prod.fst` has uniform five-candidate prior `1/5`, `ε := Prod.snd` is
independent `N(0, 1)` noise, and conditioning `1_{S = k}` on `σ(ξ)` equals the Gaussian
`bayesUpdate` almost everywhere. -/
theorem fiveCandidate_channel_witness (σ : ℝ) (k : Fin 5) :
    let P := (TauCeti.Probability.categoricalMeasure fiveCandidateSimplex).prod (gaussianReal 0 1)
    let S : Fin 5 × ℝ → Fin 5 := Prod.fst
    let ε : Fin 5 × ℝ → ℝ := Prod.snd
    let ξ := singleChannel σ (fiveCandidatePositions ∘ S) ε
    IsProbabilityMeasure P ∧ HasLaw ε (gaussianReal 0 1) P ∧ IndepFun S ε P ∧
      (∀ j, P.real (S ⁻¹' {j}) = fiveCandidatePrior j) ∧
      (P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ bayesUpdate fiveCandidatePrior fiveCandidatePositions σ
          (gaussianPDFReal 0 1) (ξ ω) k) := by
  intro P S ε ξ
  have hP : IsProbabilityMeasure P := inferInstance
  have hε : HasLaw ε (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hIndep : IndepFun S ε P := indepFun_prod measurable_id measurable_id
  have hp : ∀ j, P.real (S ⁻¹' {j}) = fiveCandidatePrior j := fun j ↦ by
    have hset : S ⁻¹' {j} = ({j} : Set (Fin 5)) ×ˢ Set.univ := by ext ⟨a, _⟩; simp [S]
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      TauCeti.Probability.categoricalMeasure_singleton, ENNReal.coe_toReal,
      fiveCandidateSimplex_weights_coe]
  exact ⟨hP, hε, hIndep, hp,
    condExp_indicator_singleChannel_eq_bayesUpdate measurable_fst hp zero_lt_one measurable_snd
      hε hIndep σ fiveCandidatePositions k⟩

/-- **Figure 1 active-disinformation skew witness (`FN_Reversal.tex` lines 163–170, `fig_1.png`)**:
for uniform five alternatives `x_k = k + 1` with `σ = 1/2` and `N(0, 1)` noise, `f > 0` strictly
increases the posterior mean and `π_5(ξ + f)` while decreasing `π_1(ξ + f)` (panel 3), and
`f < 0` has the opposite effect (panel 4). -/
theorem fiveCandidate_fig1_skew_witness (ξ f : ℝ) :
    (0 < f →
        ∑ k, fiveCandidatePositions k *
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            ξ k <
        ∑ k, fiveCandidatePositions k *
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            (ξ + f) k) ∧
      (f < 0 →
        ∑ k, fiveCandidatePositions k *
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            (ξ + f) k <
        ∑ k, fiveCandidatePositions k *
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            ξ k) ∧
      (0 < f →
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ + f) 0 <
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          ξ 0 ∧
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          ξ 4 <
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ + f) 4) ∧
      (f < 0 →
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          ξ 0 <
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ + f) 0 ∧
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ + f) 4 <
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          ξ 4) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have h04 : fiveCandidatePositions 0 ≠ fiveCandidatePositions 4 :=
    (strictMono_fiveCandidatePositions (by decide : (0 : Fin 5) < 4)).ne
  have hmin : ∀ j : Fin 5, fiveCandidatePositions 0 ≤ fiveCandidatePositions j := fun j ↦
    strictMono_fiveCandidatePositions.monotone (Fin.zero_le j)
  have hmax : ∀ j : Fin 5, fiveCandidatePositions j ≤ fiveCandidatePositions 4 := fun j ↦
    strictMono_fiveCandidatePositions.monotone (Fin.le_last j)
  have hstrict : fiveCandidatePositions 0 < fiveCandidatePositions 4 :=
    strictMono_fiveCandidatePositions (by decide : (0 : Fin 5) < 4)
  have hmean := activeDisinfo_skew_mean_gaussian fiveCandidatePrior_pos h04 hσ zero_lt_one ξ f
  have hext := activeDisinfo_skew_extreme_gaussian fiveCandidatePrior_pos hmin hmax hstrict
    hσ zero_lt_one ξ f
  exact ⟨hmean.1, hmean.2, hext.1, hext.2⟩

/-- **Five-candidate overshoot witness (`FN_Reversal.tex` lines 557–607 & Fig. 1)**:
with `σ = 1/2` and `N(0, 1)` noise, the interior candidate `k = 3` (`x_4 = 4 = x_{n-1}`) has a
unique peak `ξ*` where `𝔼[X | ξ*] = 4` with peak share `< 1`, and for any `ξ` exceeding
`max ξ* (wonhamThreshold fiveCandidatePrior fiveCandidatePositions (1 / 2) 1 4 3)`, `π_3` is
strictly decreasing on `[ξ, ∞)` AND overtaken by the rightmost candidate `k = 4` (`x_5 = 5 = x_n`),
with `π_3(ξ₀ + f) → 0` and `π_4(ξ₀ + f) → 1` as `f → +∞`. -/
theorem fiveCandidate_overshoot_witness (ξ₀ : ℝ) :
    ∃! ξstar : ℝ,
      posteriorMean fiveCandidatePrior fiveCandidatePositions (1 / 2) 1 ξstar =
        fiveCandidatePositions 3 ∧
      wonhamPosterior fiveCandidatePrior fiveCandidatePositions (1 / 2) 1 ξstar 3 < 1 ∧
      (∀ ξ : ℝ,
        max ξstar (wonhamThreshold fiveCandidatePrior fiveCandidatePositions (1 / 2) 1 4 3) < ξ →
          StrictAntiOn
            (fun u ↦ wonhamPosterior fiveCandidatePrior fiveCandidatePositions (1 / 2) 1 u 3)
            (Set.Ici ξ) ∧
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            ξ 3 <
          bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
            ξ 4) ∧
      Tendsto (fun f ↦
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ₀ + f) 3) atTop (𝓝 0) ∧
      Tendsto (fun f ↦
        bayesUpdate fiveCandidatePrior fiveCandidatePositions (1 / 2) (gaussianPDFReal 0 1)
          (ξ₀ + f) 4) atTop (𝓝 1) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hleft : ∃ i : Fin 5, fiveCandidatePositions i < fiveCandidatePositions 3 :=
    ⟨2, strictMono_fiveCandidatePositions (by decide : (2 : Fin 5) < 3)⟩
  have h34 : fiveCandidatePositions 3 < fiveCandidatePositions 4 :=
    strictMono_fiveCandidatePositions (by decide : (3 : Fin 5) < 4)
  have hmax : ∀ j : Fin 5, j ≠ 4 → fiveCandidatePositions j < fiveCandidatePositions 4 := by
    intro j hj
    exact strictMono_fiveCandidatePositions (lt_of_le_of_ne (Fin.le_last j) hj)
  obtain ⟨ξstar, hmean, huniq⟩ :=
    existsUnique_posteriorMean_eq fiveCandidatePrior_pos hleft ⟨4, h34⟩ hσ 1
  refine ⟨ξstar, ⟨hmean, ?_, ?_, ?_, ?_⟩, fun ξ ⟨hξ_mean, _⟩ ↦ huniq ξ hξ_mean⟩
  · exact wonhamPosterior_criticalPoint_lt_one fiveCandidatePrior_pos ⟨4, h34⟩ (1 / 2) 1 ξstar
  · intro ξ hξ
    have hcomb := overshoot_decrease_and_overtaken_of_gt fiveCandidatePrior_pos h34 hσ 1 hmean hξ
    refine ⟨hcomb.1, ?_⟩
    simpa only [bayesUpdate_gaussianPDFReal_one] using hcomb.2
  · simp_rw [bayesUpdate_gaussianPDFReal_one]
    exact (overshoot_asymptotic_vanishing fiveCandidatePrior_pos h34 hmax hσ 1 ξ₀).1
  · simp_rw [bayesUpdate_gaussianPDFReal_one]
    exact (overshoot_asymptotic_vanishing fiveCandidatePrior_pos h34 hmax hσ 1 ξ₀).2

end FiveCandidateWitness

end Papers.arxiv_2504_17820
