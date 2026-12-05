module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Modularity
public import PaperLib.Probability.Combinatorics.PreferentialAttachment
public import Papers.arxiv_2501_06771.MeasureDefs
public import Papers.arxiv_2501_06771.PairGreedyGain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Martingale.Basic
import Papers.arxiv_2501_06771.AnalyticEstimates
import Papers.arxiv_2501_06771.GreedyVolume
import Papers.arxiv_2501_06771.MartingaleInequalities
import Papers.arxiv_2501_06771.Martingales

/-!
# Rescaled Pair-Greedy Volume Imbalance Martingale and Residual Tail Bounds

This module formalizes the rescaled volume-imbalance martingale decomposition for the sequential
online pair-greedy bipartition on `paGraph h n`, establishing its telescoping identity, the
Azuma–Hoeffding tail bound on its martingale component, and the Markov tail bound on its new-block
residual sum, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».inv_six_sqrt_le_coeffC`: uniform lower bound `1 / (6 √j) ≤ c_j`.
* `Papers.«arxiv-2501.06771».greedyVdiff`, `Papers.«arxiv-2501.06771».greedyVdiff_of_le`,
  `Papers.«arxiv-2501.06771».greedyResid`, `Papers.«arxiv-2501.06771».greedyMartingale`,
  `Papers.«arxiv-2501.06771».greedy_telescoping`: prefix volume imbalance `D_k`, residual step
  error, martingale term, and telescoping identity for `c_{2hr} D_r`.
* `Papers.«arxiv-2501.06771».greedyMartingale_azuma_tail`: exponential Azuma–Hoeffding tail
  bound `2 exp(-n^{1/4} / 32)` for `|greedyMartingale h n (n / 2)| ≥ √h n^{1/4}`.
* `Papers.«arxiv-2501.06771».greedyResid_markov_tail`: Markov tail bound `4 / n^{1/4}` for
  the cumulative residual `∑_{k < n/2} |greedyResid h n k| ≥ √h n^{1/4}`.

## Source correspondence

* `modularity_PA.tex`, `\label{thm:Prokh_Gnh_modularity}`
  (Theorem 2, lines 197--207), supporting the pair-greedy lower bound of Prokhorenkova, Prałat,
  and Raigorodskii (*Internet Mathematics*, 2017).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Conditional expectation and `coeffC` comparison helpers -/

private lemma pa_ce_add {M t : ℕ} (f g : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ f ω + g ω | paFiltration M t] =
      fun ω ↦ (paTreeMeasure M)[f | paFiltration M t] ω +
        (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_add Integrable.of_finite Integrable.of_finite _)

private lemma pa_ce_sub {M t : ℕ} (f g : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ f ω - g ω | paFiltration M t] =
      fun ω ↦ (paTreeMeasure M)[f | paFiltration M t] ω -
        (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_sub Integrable.of_finite Integrable.of_finite _)

private lemma pa_ce_smul {M t : ℕ} (c : ℝ) (f : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ c * f ω | paFiltration M t] =
      fun ω ↦ c * (paTreeMeasure M)[f | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_smul c f _)

private lemma pa_ce_nest {M t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (f : PATrajectory M → ℝ) :
    (paTreeMeasure M)[(paTreeMeasure M)[f | paFiltration M t₂] | paFiltration M t₁] =
      (paTreeMeasure M)[f | paFiltration M t₁] :=
  eventuallyEq_paTreeMeasure_iff.mp <|
    condExp_condExp_of_le ((paFiltration M).mono h) ((paFiltration M).le _)

private lemma coeffC_sub_le {M₀ M₁ : ℕ} (hM₀ : 1 ≤ M₀) (hle : M₀ ≤ M₁) :
    0 ≤ coeffC M₀ - coeffC M₁ ∧
      coeffC M₀ - coeffC M₁ ≤ ((M₁ - M₀ : ℕ) : ℝ) * coeffC M₀ / (2 * (M₀ : ℝ)) := by
  refine ⟨sub_nonneg.mpr (coeffC_antitone hle), ?_⟩
  induction M₁, hle using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
    have hstep : coeffC m - coeffC (m + 1) ≤ coeffC M₀ / (2 * (M₀ : ℝ)) := by
      have hm_le : coeffC m ≤ coeffC M₀ := coeffC_antitone hm
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      have hden : 2 * (M₀ : ℝ) ≤ 2 * (m : ℝ) + 2 := by
        have : (M₀ : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [coeffC_succ m,
        show coeffC m - coeffC m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) =
          coeffC m / (2 * (m : ℝ) + 2) by field_simp [hm_pos.ne']; ring]
      exact (div_le_div_of_nonneg_right hm_le hm_pos.le).trans
        (div_le_div_of_nonneg_left (coeffC_nonneg M₀) (by positivity) hden)
    have hcast : ((m + 1 - M₀ : ℕ) : ℝ) = ((m - M₀ : ℕ) : ℝ) + 1 := by
      rw [show m + 1 - M₀ = m - M₀ + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith [show (((m - M₀ : ℕ) : ℝ) + 1) * coeffC M₀ / (2 * (M₀ : ℝ)) =
      ((m - M₀ : ℕ) : ℝ) * coeffC M₀ / (2 * (M₀ : ℝ)) + coeffC M₀ / (2 * (M₀ : ℝ)) by ring]

private lemma coeffC_le_inv_two_sqrt_mul {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    coeffC (2 * h * k) ≤ 1 / (2 * Real.sqrt h * Real.sqrt k) := by
  have h1 : 1 ≤ 2 * h * k := by nlinarith
  have hpi : 4 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hh_nn : (0 : ℝ) ≤ h := by positivity
  have hk_nn : (0 : ℝ) ≤ k := by positivity
  have hsq : 2 * Real.sqrt h * Real.sqrt k ≤ Real.sqrt (Real.pi * ((2 * h * k : ℕ) : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hh_nn, Real.sq_sqrt hk_nn]; push_cast
    nlinarith [mul_nonneg hh_nn hk_nn]
  exact (coeffC_bounds h1).2.trans (one_div_le_one_div_of_le (by positivity) hsq)

/-- Explicit lower bound `1 / (6 √j) ≤ coeffC j` for all `j ≥ 1`. -/
theorem inv_six_sqrt_le_coeffC {j : ℕ} (hj : 1 ≤ j) :
    1 / (6 * Real.sqrt j) ≤ coeffC j := by
  have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 := (coeffC_bounds hj).1
  have hexp_ge : 1 / (3 : ℝ) ≤ Real.exp (-1 / (8 * (j : ℝ)) - 1 / (4 * 144 * (j : ℝ) ^ 2)) := by
    have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h13 : (1 / (3 : ℝ)) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) hlt.le
    refine h13.trans (Real.exp_le_exp.mpr ?_)
    have h8 : 1 / (8 * (j : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h576 : 1 / (4 * 144 * (j : ℝ) ^ 2) ≤ 1 / 576 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    simp only [neg_div]
    linarith
  have hrt_le : Real.sqrt (Real.pi * (j : ℝ)) ≤ 2 * Real.sqrt j := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_lt_four]
  have hdiv : 1 / (2 * Real.sqrt j) ≤ 1 / Real.sqrt (Real.pi * j) :=
    one_div_le_one_div_of_le (by positivity) hrt_le
  calc 1 / (6 * Real.sqrt j) = (1 / 3) * (1 / (2 * Real.sqrt j)) := by ring
    _ ≤ Real.exp (-1 / (8 * (j : ℝ)) - 1 / (4 * 144 * (j : ℝ) ^ 2)) *
        (1 / Real.sqrt (Real.pi * j)) :=
      mul_le_mul hexp_ge hdiv (by positivity) (by positivity)
    _ ≤ coeffC j := h1

/-! ### Rescaled prefix volume difference, martingale decomposition, and tail bounds -/

private noncomputable def paVolDiff {M M₀ : ℕ} (t : ℕ) (htM : t ≤ M) (hM₀ : M₀ ≤ t)
    (mA mB : PATrajectory M₀ → Set ℕ) (ω : PATrajectory M) : ℝ :=
  ((paTree t (paPrefixProj t htM ω)).volume
      (mA (paPrefixProj M₀ (hM₀.trans htM) ω)) : ℝ) -
    ((paTree t (paPrefixProj t htM ω)).volume
      (mB (paPrefixProj M₀ (hM₀.trans htM) ω)) : ℝ)

private lemma condExp_coeffC_volDiff_step {M M₀ t : ℕ} (hM₀ : M₀ ≤ t) (ht1 : t + 1 ≤ M)
    (mA mB : PATrajectory M₀ → Set ℕ)
    (hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀) (hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀) :
    (paTreeMeasure M)[fun ω ↦ coeffC (t + 1) * paVolDiff (t + 1) ht1 (by omega) mA mB ω |
        paFiltration M t] =
      fun ω ↦ coeffC t * paVolDiff t (Nat.le_of_succ_le ht1) hM₀ mA mB ω := by
  have htM : t ≤ M := Nat.le_of_succ_le ht1
  have hM₀M : M₀ ≤ M := hM₀.trans htM
  let f₀ : PATrajectory t → ℕ → ℝ := fun ωt x ↦
    (mA (paPrefixProj M₀ hM₀ ωt)).indicator (fun _ ↦ 1) x -
      (mB (paPrefixProj M₀ hM₀ ωt)).indicator (fun _ ↦ 1) x
  have hstep : ∀ ω, paVolDiff (t + 1) ht1 (by omega) mA mB ω =
      paVolDiff t htM hM₀ mA mB ω + f₀ (paPrefixProj t htM ω) ((ω ⟨t, ht1⟩).1 + 1) := by
    intro ω
    let ω₀ := paPrefixProj M₀ hM₀M ω
    let ωt := paPrefixProj t htM ω
    have hω₀_eq : paPrefixProj M₀ hM₀ ωt = ω₀ := paPrefixProj_trans hM₀ htM ω
    have hvol_succ : ∀ U : Set ℕ, U ⊆ Set.Icc 1 M₀ →
        ((paTree (t + 1) (paPrefixProj (t + 1) ht1 ω)).volume U : ℝ) =
          ((paTree t ωt).volume U : ℝ) + U.indicator (fun _ ↦ (1 : ℝ)) ((ω ⟨t, ht1⟩).1 + 1) := by
      intro U hU
      have hUt1 : U ∩ Set.Icc 1 (t + 1) = U :=
        Set.inter_eq_left.mpr (hU.trans (Set.Icc_subset_Icc_right (by omega)))
      have hUt : U ∩ Set.Icc 1 t = U :=
        Set.inter_eq_left.mpr (hU.trans (Set.Icc_subset_Icc_right hM₀))
      have hnot : t + 1 ∉ U := fun hm ↦ by have := (hU hm).2; omega
      conv_lhs => rw [paPrefixProj_succ_eq_extend ht1 ω, ← hUt1]
      rw [volume_paTree_extend, hUt, hUt1]
      by_cases ha : (ω ⟨t, ht1⟩).1 + 1 ∈ U
      · simp [hnot, ha, ωt]
      · simp [hnot, ha, ωt]
    dsimp only [paVolDiff, f₀]; rw [hω₀_eq]
    rw [hvol_succ (mA ω₀) (hmA_sub ω₀), hvol_succ (mB ω₀) (hmB_sub ω₀)]
    ring
  have hsm : StronglyMeasurable[paFiltration M t] (paVolDiff t htM hM₀ mA mB) :=
    stronglyMeasurable_paFiltration_of_prefixProj htM fun ω₁ ω₂ hpref ↦ by
      have h0 : paPrefixProj M₀ hM₀M ω₁ = paPrefixProj M₀ hM₀M ω₂ := by
        rw [← paPrefixProj_trans hM₀ htM ω₁, ← paPrefixProj_trans hM₀ htM ω₂, hpref]
      simp only [paVolDiff, hpref, h0]
  have hf_ce : (paTreeMeasure M)[fun ω ↦ f₀ (paPrefixProj t htM ω) ((ω ⟨t, ht1⟩).1 + 1) |
        paFiltration M t] =
      fun ω ↦ paVolDiff t htM hM₀ mA mB ω / (2 * (t : ℝ) + 1) := by
    rw [condExp_step_target ht1 f₀]; ext ω
    let ωt := paPrefixProj t htM ω
    let U := mA (paPrefixProj M₀ hM₀ ωt)
    let W := mB (paPrefixProj M₀ hM₀ ωt)
    have hU_pre : prefixSet U t = U :=
      prefixSet_eq_self_of_subset ((hmA_sub _).trans (Set.Icc_subset_Icc_right hM₀))
    have hW_pre : prefixSet W t = W :=
      prefixSet_eq_self_of_subset ((hmB_sub _).trans (Set.Icc_subset_Icc_right hM₀))
    have hsum_U : ∑ a : Fin (t + 1),
          ((paStepWeight t ωt a : ℝ) / (2 * (t : ℝ) + 1)) * U.indicator (fun _ ↦ 1) (a.1 + 1) =
        ((paTree t ωt).volume U : ℝ) / (2 * (t : ℝ) + 1) := by
      have h1 := sum_paStepWeight_indicator_prefixSet t ωt U
      rw [hU_pre] at h1
      rw [← h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.1 + 1 ∈ U <;> simp [ha]
    have hsum_W : ∑ a : Fin (t + 1),
          ((paStepWeight t ωt a : ℝ) / (2 * (t : ℝ) + 1)) * W.indicator (fun _ ↦ 1) (a.1 + 1) =
        ((paTree t ωt).volume W : ℝ) / (2 * (t : ℝ) + 1) := by
      have h1 := sum_paStepWeight_indicator_prefixSet t ωt W
      rw [hW_pre] at h1
      rw [← h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.1 + 1 ∈ W <;> simp [ha]
    have hpt : (∑ a : Fin (t + 1), ((paStepWeight t ωt a : ℝ) / (2 * (t : ℝ) + 1)) *
          f₀ ωt (a.1 + 1)) =
        (∑ a : Fin (t + 1),
            ((paStepWeight t ωt a : ℝ) / (2 * (t : ℝ) + 1)) * U.indicator (fun _ ↦ 1) (a.1 + 1)) -
          (∑ a : Fin (t + 1),
            ((paStepWeight t ωt a : ℝ) / (2 * (t : ℝ) + 1)) *
              W.indicator (fun _ ↦ 1) (a.1 + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [f₀, U, W]; ring
    change _ = paVolDiff t htM hM₀ mA mB ω / (2 * (t : ℝ) + 1)
    rw [show ∑ a : Fin (t + 1), ((paStepWeight t (paPrefixProj t htM ω) a : ℝ) /
        (2 * (t : ℝ) + 1)) * f₀ (paPrefixProj t htM ω) (a.1 + 1) = _ from hpt,
      hsum_U, hsum_W, ← sub_div]
    dsimp only [paVolDiff, U, W, ωt]; rw [paPrefixProj_trans hM₀ htM ω]
  rw [show (fun ω ↦ coeffC (t + 1) * paVolDiff (t + 1) ht1 (by omega) mA mB ω) =
      fun ω ↦ coeffC (t + 1) *
        (paVolDiff t htM hM₀ mA mB ω + f₀ (paPrefixProj t htM ω) ((ω ⟨t, ht1⟩).1 + 1)) from
    funext fun ω ↦ congrArg (coeffC (t + 1) * ·) (hstep ω)]
  rw [pa_ce_smul, pa_ce_add, condExp_of_stronglyMeasurable ((paFiltration M).le t) hsm
    Integrable.of_finite, hf_ce]
  ext ω; rw [coeffC_succ t]
  field_simp [(by positivity : (2 * (t : ℝ) + 1) ≠ 0), (by positivity : (2 * (t : ℝ) + 2) ≠ 0)]
  ring

private lemma condExp_coeffC_volDiff_block {M M₀ : ℕ} (mA mB : PATrajectory M₀ → Set ℕ)
    (hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀) (hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀) :
    ∀ (s : ℕ) (hs : M₀ + s ≤ M),
      (paTreeMeasure M)[fun ω ↦ coeffC (M₀ + s) *
          paVolDiff (M₀ + s) hs (Nat.le_add_right M₀ s) mA mB ω | paFiltration M M₀] =
        fun ω ↦ coeffC M₀ * paVolDiff M₀ (hs.trans' (Nat.le_add_right M₀ s)) le_rfl mA mB ω := by
  intro s; induction s with
  | zero =>
    intro hs
    have hsm : StronglyMeasurable[paFiltration M M₀]
        (fun ω ↦ coeffC (M₀ + 0) * paVolDiff (M₀ + 0) hs (Nat.le_add_right M₀ 0) mA mB ω) :=
      stronglyMeasurable_paFiltration_of_prefixProj hs fun ω₁ ω₂ hpref ↦ by
        have h0 : paPrefixProj M₀ ((Nat.le_add_right M₀ 0).trans hs) ω₁ =
            paPrefixProj M₀ ((Nat.le_add_right M₀ 0).trans hs) ω₂ := hpref
        dsimp only [paVolDiff]
        rw [hpref, h0]
    exact condExp_of_stronglyMeasurable ((paFiltration M).le M₀) hsm Integrable.of_finite
  | succ s ih =>
    intro hs
    rw [← pa_ce_nest (Nat.le_add_right M₀ s)]
    have hstep := condExp_coeffC_volDiff_step (t := M₀ + s) (Nat.le_add_right M₀ s) hs
      mA mB hmA_sub hmB_sub
    have hlhs : (paTreeMeasure M)[fun ω ↦ coeffC (M₀ + (s + 1)) *
          paVolDiff (M₀ + (s + 1)) hs (Nat.le_add_right M₀ (s + 1)) mA mB ω |
          paFiltration M (M₀ + s)] =
        fun ω ↦ coeffC (M₀ + s) *
          paVolDiff (M₀ + s) (Nat.le_of_succ_le hs) (Nat.le_add_right M₀ s) mA mB ω := hstep
    rw [hlhs]
    exact ih (Nat.le_of_succ_le hs)

/-- Volume imbalance between the two sides of the step-`k` pair-greedy prefix partition at time
`2hk`. -/
noncomputable def greedyVdiff (h n k : ℕ) (ω : PATrajectory (h * n)) : ℝ :=
  if hk : 2 * k ≤ n then
    let M := 2 * h * k
    have hM : M ≤ h * n := by
      calc 2 * h * k = h * (2 * k) := by ring
        _ ≤ h * n := Nat.mul_le_mul_left h hk
    let A := pairGreedyPrefix 0 ∅ ω k
    let B := Set.Icc 1 (2 * k) \ A
    ((paTree M (paPrefixProj M hM ω)).volume (paMiniVertices h (2 * k) A) : ℝ) -
      ((paTree M (paPrefixProj M hM ω)).volume (paMiniVertices h (2 * k) B) : ℝ)
  else 0

/-- Evaluation of `greedyVdiff h n k ω` when `2k ≤ n`. -/
theorem greedyVdiff_of_le {h n k : ℕ} (hk : 2 * k ≤ n) (ω : PATrajectory (h * n)) :
    greedyVdiff h n k ω =
      let M := 2 * h * k
      have hM : M ≤ h * n := by
        calc 2 * h * k = h * (2 * k) := by ring
          _ ≤ h * n := Nat.mul_le_mul_left h hk
      let A := pairGreedyPrefix 0 ∅ ω k
      let B := Set.Icc 1 (2 * k) \ A
      ((paTree M (paPrefixProj M hM ω)).volume (paMiniVertices h (2 * k) A) : ℝ) -
        ((paTree M (paPrefixProj M hM ω)).volume (paMiniVertices h (2 * k) B) : ℝ) := by
  simp only [greedyVdiff, hk, ↓reduceDIte]

private lemma greedyVdiff_zero (h n : ℕ) (ω : PATrajectory (h * n)) :
    greedyVdiff h n 0 ω = 0 := by
  have hemp1 : pairGreedyPrefix 0 ∅ ω 0 = (∅ : Set ℕ) := by
    rw [pairGreedyPrefix_of_le le_rfl]; simp
  simp [greedyVdiff, hemp1]

private noncomputable def greedyDelta (h n k : ℕ) (ω : PATrajectory (h * n)) : ℝ :=
  if hk1 : 2 * (k + 1) ≤ n then
    let M₁ := 2 * h * (k + 1)
    have hM₁ : M₁ ≤ h * n := by
      calc 2 * h * (k + 1) = h * (2 * (k + 1)) := by ring
        _ ≤ h * n := Nat.mul_le_mul_left h hk1
    let A := pairGreedyPrefix 0 ∅ ω k
    let B := Set.Icc 1 (2 * k) \ A
    let mA := paMiniVertices h (2 * k) A
    let mB := paMiniVertices h (2 * k) B
    coeffC M₁ * (((paTree M₁ (paPrefixProj M₁ hM₁ ω)).volume mA : ℝ) -
        ((paTree M₁ (paPrefixProj M₁ hM₁ ω)).volume mB : ℝ)) -
      coeffC (2 * h * k) * greedyVdiff h n k ω
  else 0

private lemma greedyDelta_zero (h n : ℕ) (ω : PATrajectory (h * n)) :
    greedyDelta h n 0 ω = 0 := by
  have hemp1 : pairGreedyPrefix 0 ∅ ω 0 = (∅ : Set ℕ) := by
    rw [pairGreedyPrefix_of_le le_rfl]; simp
  dsimp only [greedyDelta]
  split_ifs
  · simp [hemp1, greedyVdiff_zero]
  · rfl

/-- Step-`k` residual error accounting for the newly arrived pair `2k + 1, 2k + 2` in the
rescaled greedy volume difference. -/
noncomputable def greedyResid (h n k : ℕ) (ω : PATrajectory (h * n)) : ℝ :=
  if 2 * (k + 1) ≤ n then
    coeffC (2 * h * (k + 1)) * greedyVdiff h n (k + 1) ω -
      coeffC (2 * h * k) * greedyVdiff h n k ω - greedyDelta h n k ω
  else 0

/-- Cumulative martingale component of the rescaled pair-greedy volume imbalance. -/
noncomputable def greedyMartingale (h n r : ℕ) (ω : PATrajectory (h * n)) : ℝ :=
  ∑ k ∈ Finset.range r, greedyDelta h n k ω

/-- Telescoping decomposition `greedyMartingale + ∑ greedyResid = coeffC (2hr) * greedyVdiff`. -/
theorem greedy_telescoping {h n r : ℕ} (hr : 2 * r ≤ n) (ω : PATrajectory (h * n)) :
    greedyMartingale h n r ω + ∑ k ∈ Finset.range r, greedyResid h n k ω =
      coeffC (2 * h * r) * greedyVdiff h n r ω := by
  dsimp only [greedyMartingale]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range r, greedyDelta h n k ω + greedyResid h n k ω =
      coeffC (2 * h * (k + 1)) * greedyVdiff h n (k + 1) ω -
        coeffC (2 * h * k) * greedyVdiff h n k ω := fun k hk ↦ by
    have hk1 : 2 * (k + 1) ≤ n := by have := Finset.mem_range.mp hk; omega
    simp only [greedyResid, hk1, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ coeffC (2 * h * k) *
    greedyVdiff h n k ω), greedyVdiff_zero, mul_zero, sub_zero]

private lemma martingale_greedyMartingale (h n : ℕ) :
    let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (PATrajectory (h * n))) :=
      { seq := fun j ↦ paFiltration (h * n) (2 * h * j)
        mono' := fun _ _ hij ↦ (paFiltration (h * n)).mono (Nat.mul_le_mul_left (2 * h) hij)
        le' := fun j ↦ (paFiltration (h * n)).le (2 * h * j) }
    Martingale (greedyMartingale h n) 𝒢 (paTreeMeasure (h * n)) := by
  intro 𝒢
  have hmeas_d : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (greedyDelta h n k) := fun k ↦ by
    by_cases hk1 : 2 * (k + 1) ≤ n
    · have hM₁ : 2 * h * (k + 1) ≤ h * n := by
        calc 2 * h * (k + 1) = h * (2 * (k + 1)) := by ring
          _ ≤ h * n := Nat.mul_le_mul_left h hk1
      refine stronglyMeasurable_paFiltration_of_prefixProj hM₁ fun ω₁ ω₂ hpref ↦ ?_
      have hM₀_le : 2 * h * k ≤ 2 * h * (k + 1) := Nat.mul_le_mul_left (2 * h) (Nat.le_succ k)
      have hpref0 : paPrefixProj (2 * h * k) (hM₀_le.trans hM₁) ω₁ =
          paPrefixProj (2 * h * k) (hM₀_le.trans hM₁) ω₂ := by
        rw [← paPrefixProj_trans hM₀_le hM₁ ω₁, ← paPrefixProj_trans hM₀_le hM₁ ω₂, hpref]
      have hA_eq : pairGreedyPrefix 0 ∅ ω₁ k = pairGreedyPrefix 0 ∅ ω₂ k :=
        pairGreedyPrefix_depends_on_prefix (by omega : 2 * k ≤ n) ∅ hpref0
      simp only [greedyDelta, hk1, ↓reduceDIte, greedyVdiff, (by omega : 2 * k ≤ n),
        hA_eq, hpref, hpref0]
    · rw [show greedyDelta h n k = 0 by ext ω; simp only [greedyDelta, hk1, ↓reduceDIte]; rfl]
      exact stronglyMeasurable_zero
  have hadp : StronglyAdapted 𝒢 (greedyMartingale h n) := fun r ↦ by
    rw [show greedyMartingale h n r = ∑ k ∈ Finset.range r, greedyDelta h n k by
      ext; simp [greedyMartingale]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hmeas_d k).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun _ ↦ Integrable.of_finite) fun k ↦ ?_
  rw [show greedyMartingale h n (k + 1) - greedyMartingale h n k = greedyDelta h n k by
    ext ω; simp [greedyMartingale, Finset.sum_range_succ]]
  by_cases hk1 : 2 * (k + 1) ≤ n
  · let M₀ := 2 * h * k
    have hk : 2 * k ≤ n := by omega
    have hM₁ : M₀ + 2 * h ≤ h * n := by
      calc M₀ + 2 * h = h * (2 * (k + 1)) := by dsimp [M₀]; ring
        _ ≤ h * n := Nat.mul_le_mul_left h hk1
    let liftM₀ : PATrajectory M₀ → PATrajectory (h * n) := fun ω₀ i ↦
      if hi : i.1 < M₀ then ω₀ ⟨i.1, hi⟩ else ⟨0, Nat.succ_pos i.1⟩
    let mA : PATrajectory M₀ → Set ℕ := fun ω₀ ↦
      paMiniVertices h (2 * k) (pairGreedyPrefix 0 ∅ (liftM₀ ω₀) k)
    let mB : PATrajectory M₀ → Set ℕ := fun ω₀ ↦
      paMiniVertices h (2 * k) (Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ (liftM₀ ω₀) k)
    have hM₀_eq : h * (2 * k) = M₀ := by dsimp [M₀]; ring
    have hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀ := fun ω₀ u hu ↦ by
      have := ((mem_paMiniVertices_iff _ _ _ _).mp hu).1; exact ⟨this.1, hM₀_eq ▸ this.2⟩
    have hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀ := fun ω₀ u hu ↦ by
      have := ((mem_paMiniVertices_iff _ _ _ _).mp hu).1; exact ⟨this.1, hM₀_eq ▸ this.2⟩
    have hpref_lift : ∀ ω : PATrajectory (h * n),
        pairGreedyPrefix 0 ∅ (liftM₀ (paPrefixProj M₀ (by omega) ω)) k =
          pairGreedyPrefix 0 ∅ ω k := fun ω ↦
      pairGreedyPrefix_depends_on_prefix hk ∅ (funext fun i ↦ Fin.ext
        (by have hi : i.1 < M₀ := i.2; simp [liftM₀, paPrefixProj_apply, hi]))
    have hdelta_eq : greedyDelta h n k = fun ω ↦
        coeffC (M₀ + 2 * h) * paVolDiff (M₀ + 2 * h) hM₁ (Nat.le_add_right M₀ (2 * h)) mA mB ω -
          coeffC M₀ * paVolDiff M₀ (hM₁.trans' (Nat.le_add_right M₀ (2 * h))) le_rfl mA mB ω := by
      ext ω
      have hM₁_eq : 2 * h * (k + 1) = M₀ + 2 * h := by dsimp [M₀]; ring
      have htree_eq : ∀ {M' : ℕ} (hM' : M' ≤ h * n) (hEq : M' = M₀ + 2 * h),
          paTree M' (paPrefixProj M' hM' ω) =
            paTree (M₀ + 2 * h) (paPrefixProj (M₀ + 2 * h) hM₁ ω) := by
        intro M' hM' hEq; subst hEq; rfl
      simp only [greedyDelta, hk1, ↓reduceDIte, greedyVdiff, hk, paVolDiff, mA, mB, hpref_lift ω]
      rw [htree_eq _ hM₁_eq, hM₁_eq]
    have hce_block := condExp_coeffC_volDiff_block mA mB hmA_sub hmB_sub (2 * h) hM₁
    have hsm0 : StronglyMeasurable[paFiltration (h * n) M₀]
        (fun ω ↦ coeffC M₀ *
          paVolDiff M₀ (hM₁.trans' (Nat.le_add_right M₀ (2 * h))) le_rfl mA mB ω) :=
      stronglyMeasurable_paFiltration_of_prefixProj (hM₁.trans' (Nat.le_add_right M₀ (2 * h)))
        fun ω₁ ω₂ hpref ↦ by simp only [paVolDiff, hpref]
    rw [hdelta_eq]
    change (paTreeMeasure (h * n))[fun ω ↦ _ - _ | paFiltration (h * n) M₀] =ᵐ[_] 0
    rw [eventuallyEq_paTreeMeasure_iff, pa_ce_sub, hce_block,
      condExp_of_stronglyMeasurable ((paFiltration (h * n)).le M₀) hsm0 Integrable.of_finite]
    ext ω; simp
  · rw [show greedyDelta h n k = 0 by ext ω; simp only [greedyDelta, hk1, ↓reduceDIte]; rfl,
      condExp_zero]

private lemma abs_greedyDelta_le {h n k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hk1 : 2 * (k + 1) ≤ n)
    (ω : PATrajectory (h * n)) :
    |greedyDelta h n k ω| ≤ 2 * Real.sqrt h / Real.sqrt k := by
  let M₀ := 2 * h * k
  let M₁ := 2 * h * (k + 1)
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; nlinarith
  have hM₀_le : M₀ ≤ M₁ := Nat.mul_le_mul_left (2 * h) (Nat.le_succ k)
  have hM₁ : M₁ ≤ h * n := by
    calc 2 * h * (k + 1) = h * (2 * (k + 1)) := by ring
      _ ≤ h * n := Nat.mul_le_mul_left h hk1
  have hM₀M : M₀ ≤ h * n := hM₀_le.trans hM₁
  have hk_rng : 2 * k ≤ n := by omega
  obtain ⟨_, _, _, _, _, hmA_sub, hmB_sub, _, _, _⟩ := greedy_ncard_eq hh hk_rng ω
  let A := pairGreedyPrefix 0 ∅ ω k
  let B := Set.Icc 1 (2 * k) \ A
  let mA := paMiniVertices h (2 * k) A
  let mB := paMiniVertices h (2 * k) B
  let ω₁ := paPrefixProj M₁ hM₁ ω
  have hω₀ : paPrefixProj M₀ hM₀_le ω₁ = paPrefixProj M₀ hM₀M ω :=
    paPrefixProj_trans hM₀_le hM₁ ω
  obtain ⟨hA_lo, hA_hi⟩ := volume_paTree_diff_le_sub hM₀_le ω₁ hmA_sub
  obtain ⟨hB_lo, hB_hi⟩ := volume_paTree_diff_le_sub hM₀_le ω₁ hmB_sub
  rw [hω₀] at hA_lo hA_hi hB_lo hB_hi
  have hM_diff : ((M₁ - M₀ : ℕ) : ℝ) = 2 * (h : ℝ) := by
    rw [show M₁ - M₀ = 2 * h by dsimp [M₀, M₁]; rw [mul_add, mul_one, Nat.add_sub_cancel_left]]
    push_cast; ring
  have hdiff_v : |(((paTree M₁ ω₁).volume mA : ℝ) - ((paTree M₁ ω₁).volume mB : ℝ)) -
      (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
        ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ))| ≤ 2 * (h : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hvol0 : |((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
      ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ)| ≤ 2 * (M₀ : ℝ) := by
    have hA0 : ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) ≤ 2 * (M₀ : ℝ) :=
      (Nat.cast_le.mpr (((paTree M₀ _).volume_le_graphVolume mA).trans_eq
        (graphVolume_paTree M₀ _))).trans_eq (by push_cast; rfl)
    have hB0 : ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ) ≤ 2 * (M₀ : ℝ) :=
      (Nat.cast_le.mpr (((paTree M₀ _).volume_le_graphVolume mB).trans_eq
        (graphVolume_paTree M₀ _))).trans_eq (by push_cast; rfl)
    have hA_nn : (0 : ℝ) ≤ (paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA := Nat.cast_nonneg _
    have hB_nn : (0 : ℝ) ≤ (paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hc_nn, hc_le⟩ := coeffC_sub_le hM₀ hM₀_le
  rw [hM_diff] at hc_le
  have hc_sub_bd : (coeffC M₀ - coeffC M₁) *
      |((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
        ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ)| ≤
      2 * (h : ℝ) * coeffC M₀ := by
    have h1 := mul_le_mul hc_le hvol0 (abs_nonneg _)
      (div_nonneg (mul_nonneg (by positivity) (coeffC_nonneg M₀)) (by positivity))
    have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
    exact h1.trans_eq (by field_simp [hM₀_pos.ne'])
  have hc_step_bd : coeffC M₁ * |(((paTree M₁ ω₁).volume mA : ℝ) - ((paTree M₁ ω₁).volume mB : ℝ)) -
      (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
        ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ))| ≤
      2 * (h : ℝ) * coeffC M₀ := by
    have h1 := mul_le_mul (coeffC_antitone hM₀_le) hdiff_v (abs_nonneg _) (coeffC_nonneg M₀)
    linarith
  have hdelta_eq : greedyDelta h n k ω =
      coeffC M₁ * ((((paTree M₁ ω₁).volume mA : ℝ) - ((paTree M₁ ω₁).volume mB : ℝ)) -
        (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
          ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ))) -
      (coeffC M₀ - coeffC M₁) * (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
        ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ)) := by
    simp only [greedyDelta, hk1, ↓reduceDIte, greedyVdiff, hk_rng]
    change coeffC M₁ * _ - coeffC M₀ * _ = _; ring
  have hc0_le := coeffC_le_inv_two_sqrt_mul hh hk
  have hmain : 4 * (h : ℝ) * coeffC M₀ ≤ 2 * Real.sqrt h / Real.sqrt k := by
    have hh_pos : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    have hk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    refine (mul_le_mul_of_nonneg_left hc0_le (by positivity)).trans_eq ?_
    rw [mul_one_div, div_eq_div_iff (by positivity) hk_pos.ne']
    have hsq : Real.sqrt h ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
    calc 4 * (h : ℝ) * Real.sqrt k
        = 4 * (Real.sqrt h ^ 2) * Real.sqrt k := by rw [hsq]
      _ = 2 * Real.sqrt h * (2 * Real.sqrt h * Real.sqrt k) := by ring
  calc |greedyDelta h n k ω|
      ≤ |coeffC M₁ * ((((paTree M₁ ω₁).volume mA : ℝ) - ((paTree M₁ ω₁).volume mB : ℝ)) -
          (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
            ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ)))| +
        |(coeffC M₀ - coeffC M₁) * (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
          ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ))| := by
        rw [hdelta_eq]; exact abs_sub _ _
    _ = coeffC M₁ * |(((paTree M₁ ω₁).volume mA : ℝ) - ((paTree M₁ ω₁).volume mB : ℝ)) -
          (((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
            ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ))| +
        (coeffC M₀ - coeffC M₁) * |((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mA : ℝ) -
          ((paTree M₀ (paPrefixProj M₀ hM₀M ω)).volume mB : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (coeffC_nonneg M₁), abs_of_nonneg hc_nn]
    _ ≤ 4 * (h : ℝ) * coeffC M₀ := by linarith
    _ ≤ 2 * Real.sqrt h / Real.sqrt k := hmain

/-- Azuma–Hoeffding concentration bound for `greedyMartingale h n (n / 2)`. -/
theorem greedyMartingale_azuma_tail {h n : ℕ} (hh : 1 ≤ h) (hn : 2 ≤ n) :
    (paTreeMeasure (h * n)).real {ω |
      Real.sqrt h * Real.sqrt (Real.sqrt n) ≤ |greedyMartingale h n (n / 2) ω|} ≤
      2 * Real.exp (-Real.sqrt (Real.sqrt n) / 32) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (PATrajectory (h * n))) :=
    { seq := fun j ↦ paFiltration (h * n) (2 * h * j)
      mono' := fun _ _ hij ↦ (paFiltration (h * n)).mono (Nat.mul_le_mul_left (2 * h) hij)
      le' := fun j ↦ (paFiltration (h * n)).le (2 * h * j) }
  have hmg : Martingale (greedyMartingale h n) 𝒢 (paTreeMeasure (h * n)) :=
    martingale_greedyMartingale h n
  let b : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else 2 * Real.sqrt h / Real.sqrt (j - 1 : ℕ)
  have hb : ∀ j ∈ Set.Icc 1 (n / 2), ∀ᵐ ω ∂(paTreeMeasure (h * n)),
      |greedyMartingale h n j ω - greedyMartingale h n (j - 1) ω| ≤ b j := by
    intro j hj
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsub : greedyMartingale h n j ω - greedyMartingale h n (j - 1) ω =
        greedyDelta h n (j - 1) ω := by
      rw [show j = j - 1 + 1 by have := hj.1; omega]
      simp [greedyMartingale, Finset.sum_range_succ]
    rw [hsub]
    rcases eq_or_lt_of_le hj.1 with rfl | hj2
    · simp [b, greedyDelta_zero]
    · have hj_not : ¬ j ≤ 1 := by omega
      have hkm1 : 1 ≤ j - 1 := by omega
      have hk1 : 2 * (j - 1 + 1) ≤ n := by have := hj.2; omega
      simp only [b, hj_not, ↓reduceIte]
      exact abs_greedyDelta_le hh hkm1 hk1 ω
  have hsum_sq : ∑ j ∈ Finset.Icc 1 (n / 2), b j ^ 2 ≤ 4 * (h : ℝ) * (1 + Real.log n) := by
    have hsplit : ∑ j ∈ Finset.Icc 1 (n / 2), b j ^ 2 =
        b 1 ^ 2 + ∑ j ∈ Finset.Icc 2 (n / 2), b j ^ 2 := by
      have hm1 : 1 ≤ n / 2 := by omega
      have hu : insert 1 (Finset.Icc 2 (n / 2)) = Finset.Icc 1 (n / 2) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [← hu, Finset.sum_insert (by simp)]
    have hb1 : b 1 ^ 2 = 0 := by simp [b]
    have htail : ∑ j ∈ Finset.Icc 2 (n / 2), b j ^ 2 =
        4 * (h : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2 - 1), (1 / (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hnot : ¬ j ≤ 1 := by omega
        have hk_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ j - 1)
        simp only [b, hnot, ↓reduceIte, div_pow, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ (h : ℝ)), Real.sq_sqrt hk_pos.le]
        ring
    have hharm : ∑ k ∈ Finset.Icc 1 (n / 2 - 1), (1 / (k : ℝ)) ≤ 1 + Real.log n := by
      calc ∑ k ∈ Finset.Icc 1 (n / 2 - 1), (1 / (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              fun _ _ _ ↦ by positivity
        _ ≤ 1 + Real.log n := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n
    rw [hsplit, hb1, zero_add, htail]
    exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB_pos : 0 < 4 * (h : ℝ) * (1 + Real.log n) := by positivity
  have hx_pos : 0 < Real.sqrt h * Real.sqrt (Real.sqrt n) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
    positivity
  have haz := azuma_hoeffding_abs_inequality_Icc hmg (Nat.zero_le (n / 2)) hb hB_pos hsum_sq hx_pos
  have hmg0 : ∀ ω, greedyMartingale h n 0 ω = 0 := fun ω ↦ by simp [greedyMartingale]
  simp_rw [hmg0, sub_zero] at haz
  refine haz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  let r : ℝ := Real.sqrt (Real.sqrt n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hr4 : r ^ 4 = (n : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlog_le : 1 + Real.log n ≤ 4 * r := by
    have hr_log : Real.log n = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]; ring
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hx2 : (Real.sqrt h * r) ^ 2 = (h : ℝ) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh_pos.le]
  have hratio : r / 32 ≤ (Real.sqrt h * r) ^ 2 / (2 * (4 * (h : ℝ) * (1 + Real.log n))) := by
    rw [hx2, div_le_div_iff₀ (by norm_num) (by positivity)]
    calc r * (2 * (4 * (h : ℝ) * (1 + Real.log n)))
        ≤ r * (2 * (4 * (h : ℝ) * (4 * r))) := by
          gcongr
      _ = ((h : ℝ) * r ^ 2) * 32 := by ring
  change -(Real.sqrt h * r) ^ 2 / (2 * (4 * (h : ℝ) * (1 + Real.log n))) ≤ -r / 32
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact hratio

private lemma abs_greedyResid_le {h n k : ℕ} (hh : 1 ≤ h) (hk1 : 2 * (k + 1) ≤ n)
    (ω : PATrajectory (h * n)) :
    |greedyResid h n k ω| ≤ coeffC (2 * h * (k + 1)) * (pairGreedyRecentCount ω (k + 1) : ℝ) := by
  let M₀ := 2 * h * k
  let M₁ := 2 * h * (k + 1)
  have hM₁ : M₁ ≤ h * n := by
    calc 2 * h * (k + 1) = h * (2 * (k + 1)) := by ring
      _ ≤ h * n := Nat.mul_le_mul_left h hk1
  have hk_rng : 2 * k ≤ n := by omega
  have hM₀ : M₀ ≤ h * n := by
    calc 2 * h * k = h * (2 * k) := by ring
      _ ≤ h * n := Nat.mul_le_mul_left h hk_rng
  obtain ⟨newA, newB, hmA1_eq, hmB1_eq, hdisjA, hdisjB, hdisj_new, hnewA_sub, hnewB_sub,
      hnewA_card, hnewB_card⟩ := greedyMini_step_split hh hk1 ω
  let ω₁ := paPrefixProj M₁ hM₁ ω
  let mA := paMiniVertices h (2 * k) (pairGreedyPrefix 0 ∅ ω k)
  let mB := paMiniVertices h (2 * k) (Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ ω k)
  have hvolA : ((paTree M₁ ω₁).volume (mA ∪ newA) : ℝ) =
      ((paTree M₁ ω₁).volume mA : ℝ) + ((paTree M₁ ω₁).volume newA : ℝ) := by
    exact_mod_cast (paTree M₁ ω₁).volume_union_disjoint hdisjA
  have hvolB : ((paTree M₁ ω₁).volume (mB ∪ newB) : ℝ) =
      ((paTree M₁ ω₁).volume mB : ℝ) + ((paTree M₁ ω₁).volume newB : ℝ) := by
    exact_mod_cast (paTree M₁ ω₁).volume_union_disjoint hdisjB
  have hres_eq : greedyResid h n k ω =
      coeffC M₁ * (((paTree M₁ ω₁).volume newA : ℝ) - ((paTree M₁ ω₁).volume newB : ℝ)) := by
    simp only [greedyResid, hk1, ↓reduceIte, greedyDelta, ↓reduceDIte, greedyVdiff, hk_rng]
    change coeffC M₁ * (((paTree M₁ ω₁).volume (paMiniVertices h (2 * (k + 1))
          (pairGreedyPrefix 0 ∅ ω (k + 1))) : ℝ) -
        ((paTree M₁ ω₁).volume (paMiniVertices h (2 * (k + 1))
          (Set.Icc 1 (2 * (k + 1)) \ pairGreedyPrefix 0 ∅ ω (k + 1))) : ℝ)) -
      coeffC M₀ * _ - (coeffC M₁ * (((paTree M₁ ω₁).volume mA : ℝ) -
        ((paTree M₁ ω₁).volume mB : ℝ)) - coeffC M₀ * _) = _
    rw [hmA1_eq, hmB1_eq, hvolA, hvolB]; ring
  rw [hres_eq, abs_mul, abs_of_nonneg (coeffC_nonneg M₁)]
  exact mul_le_mul_of_nonneg_left
    (abs_residual_block_le_recent hh hk1 ω hnewA_sub hnewB_sub hdisj_new hnewA_card hnewB_card)
    (coeffC_nonneg M₁)

private lemma pa_integral_sum {M : ℕ} (s : Finset ℕ) (f : ℕ → PATrajectory M → ℝ) :
    ∫ ω, (∑ k ∈ s, f k ω) ∂(paTreeMeasure M) =
      ∑ k ∈ s, ∫ ω, f k ω ∂(paTreeMeasure M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma sum_Icc_inv_mul_sqrt_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 / ((k : ℝ) * Real.sqrt k)) ≤ 3 - 2 / Real.sqrt m := by
  induction m, hm using Nat.le_induction with
  | base => simp; norm_num
  | succ r hr ihr =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    have hstep : 1 / (((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℕ)) ≤
        2 / Real.sqrt r - 2 / Real.sqrt (r + 1 : ℕ) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq :
          (Real.sqrt (r + 1 : ℕ) - Real.sqrt r) * (Real.sqrt (r + 1 : ℕ) + Real.sqrt r) = 1 := by
        have h1 : Real.sqrt (r + 1 : ℕ) ^ 2 = (r : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        nlinarith [Real.sq_sqrt hr_pos.le]
      have hdiff_ge :
          1 ≤ 2 * Real.sqrt (r + 1 : ℕ) * (Real.sqrt (r + 1 : ℕ) - Real.sqrt r) := by
        nlinarith [hsq,
          Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ r) : (r : ℝ) ≤ (r + 1 : ℕ))]
      nlinarith [Real.mul_self_sqrt hr1_pos.le,
        mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_pos.mpr hr_pos).le]
    linarith

/-- Markov tail bound for the cumulative residual volume sum `∑_{k < n/2} |greedyResid h n k|`. -/
theorem greedyResid_markov_tail {h n : ℕ} (hh : 1 ≤ h) (hn : 2 ≤ n) :
    (paTreeMeasure (h * n)).real {ω |
      Real.sqrt h * Real.sqrt (Real.sqrt n) ≤
        ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω|} ≤
      4 / Real.sqrt (Real.sqrt n) := by
  have hint_bd :
      ∫ ω, (∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω|) ∂(paTreeMeasure (h * n)) ≤
        4 * Real.sqrt h := by
    rw [pa_integral_sum]
    have hsplit : ∑ k ∈ Finset.range (n / 2),
          ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n)) =
        (∫ ω, |greedyResid h n 0 ω| ∂(paTreeMeasure (h * n))) +
          ∑ k ∈ Finset.Icc 1 (n / 2 - 1), ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n)) := by
      have hn2 : 1 ≤ n / 2 := by omega
      have hmem0 : (0 : ℕ) ∈ Finset.range (n / 2) := Finset.mem_range.mpr hn2
      have hsdiff : Finset.range (n / 2) \ {0} = Finset.Icc 1 (n / 2 - 1) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
        omega
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.sdiff_singleton_eq_erase, hsdiff]
    have hterm0 : ∫ ω, |greedyResid h n 0 ω| ∂(paTreeMeasure (h * n)) ≤ Real.sqrt h := by
      have hpt : ∀ ω, |greedyResid h n 0 ω| ≤ Real.sqrt h := fun ω ↦ by
        have h1 := abs_greedyResid_le hh (k := 0) (by omega) ω
        have hrec : (pairGreedyRecentCount ω 1 : ℝ) ≤ 2 * (h : ℝ) := by
          exact_mod_cast pairGreedyRecentCount_le ω 1
        have hc : coeffC (2 * h * (0 + 1)) ≤ 1 / (2 * Real.sqrt h) := by
          simpa using coeffC_le_inv_two_sqrt_mul hh le_rfl
        have hh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
        calc |greedyResid h n 0 ω|
            ≤ coeffC (2 * h * (0 + 1)) * (pairGreedyRecentCount ω 1 : ℝ) := h1
          _ ≤ (1 / (2 * Real.sqrt h)) * (2 * (h : ℝ)) :=
              mul_le_mul hc hrec (by positivity) (by positivity)
          _ = Real.sqrt h := by
              rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity),
                show Real.sqrt h * (2 * Real.sqrt h) = 2 * Real.sqrt h ^ 2 by ring,
                Real.sq_sqrt (by positivity)]
      calc ∫ ω, |greedyResid h n 0 ω| ∂(paTreeMeasure (h * n))
          ≤ ∫ _ω, Real.sqrt h ∂(paTreeMeasure (h * n)) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = Real.sqrt h := by simp [integral_const, probReal_univ]
    have hterm_k : ∀ k ∈ Finset.Icc 1 (n / 2 - 1),
        ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n)) ≤
          Real.sqrt h / ((k : ℝ) * Real.sqrt k) := fun k hk ↦ by
      have hk1_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 2 * (k + 1) ≤ n := by have := (Finset.mem_Icc.mp hk).2; omega
      let M₀ := 2 * h * k
      have hM₀_pos : 0 < M₀ := by dsimp [M₀]; nlinarith
      have hM₀_le : M₀ + 2 * h ≤ h * n := by
        calc M₀ + 2 * h = h * (2 * (k + 1)) := by dsimp [M₀]; ring
          _ ≤ h * n := Nat.mul_le_mul_left h hk1
      have hrng : 2 * (k + 1) ≤ n ∧ 1 ≤ k + 1 := ⟨hk1, Nat.succ_pos k⟩
      have hrec_eq : ∀ ω, (pairGreedyRecentCount ω (k + 1) : ℝ) =
          (pairGreedyBlockRecent M₀ hM₀_le ω : ℝ) := fun ω ↦ by
        simp only [pairGreedyRecentCount_def, dite_eq_left_of_eq_true (eq_true hrng)]
        rfl
      have hce_int : ∫ ω, (pairGreedyRecentCount ω (k + 1) : ℝ) ∂(paTreeMeasure (h * n)) ≤
          2 * (h : ℝ) / (k : ℝ) := by
        have heq_f : (fun ω ↦ (pairGreedyRecentCount ω (k + 1) : ℝ)) =
            fun ω ↦ (pairGreedyBlockRecent M₀ hM₀_le ω : ℝ) := funext hrec_eq
        rw [heq_f, ← integral_condExp ((paFiltration (h * n)).le M₀)]
        have hM₀_eq : (M₀ : ℝ) = 2 * (h : ℝ) * (k : ℝ) := by dsimp [M₀]; push_cast; ring
        have hbd_pt : ∀ ω, (paTreeMeasure (h * n))[fun ω' ↦
              (pairGreedyBlockRecent M₀ hM₀_le ω' : ℝ) | paFiltration (h * n) M₀] ω ≤
            2 * (h : ℝ) / (k : ℝ) := fun ω ↦ by
          refine (block_recent_condExp_le hM₀_le hM₀_pos ω).trans_eq ?_
          have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1_ge
          rw [hM₀_eq]; field_simp [hh_pos.ne', hk_pos.ne']; ring
        calc ∫ ω, (paTreeMeasure (h * n))[fun ω' ↦
                (pairGreedyBlockRecent M₀ hM₀_le ω' : ℝ) | paFiltration (h * n) M₀] ω
                ∂(paTreeMeasure (h * n))
            ≤ ∫ _ω, (2 * (h : ℝ) / (k : ℝ)) ∂(paTreeMeasure (h * n)) :=
              integral_mono Integrable.of_finite Integrable.of_finite hbd_pt
          _ = 2 * (h : ℝ) / (k : ℝ) := by simp [integral_const, probReal_univ]
      have hpt_le : ∀ ω, |greedyResid h n k ω| ≤
          coeffC M₀ * (pairGreedyRecentCount ω (k + 1) : ℝ) := fun ω ↦
        (abs_greedyResid_le hh hk1 ω).trans (mul_le_mul_of_nonneg_right
          (coeffC_antitone (Nat.mul_le_mul_left (2 * h) (Nat.le_succ k))) (by positivity))
      have hh_pos : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1_ge
      have hsk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
      calc ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n))
          ≤ ∫ ω, coeffC M₀ * (pairGreedyRecentCount ω (k + 1) : ℝ) ∂(paTreeMeasure (h * n)) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt_le
        _ = coeffC M₀ * ∫ ω, (pairGreedyRecentCount ω (k + 1) : ℝ) ∂(paTreeMeasure (h * n)) :=
            integral_const_mul _ _
        _ ≤ (1 / (2 * Real.sqrt h * Real.sqrt k)) * (2 * (h : ℝ) / (k : ℝ)) :=
            mul_le_mul (coeffC_le_inv_two_sqrt_mul hh hk1_ge) hce_int
              (integral_nonneg fun _ ↦ by positivity) (by positivity)
        _ = Real.sqrt h / ((k : ℝ) * Real.sqrt k) := by
            rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
            have hsq : Real.sqrt h ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
            calc 1 * (2 * (h : ℝ)) * ((k : ℝ) * Real.sqrt k)
                = 2 * Real.sqrt h ^ 2 * (k : ℝ) * Real.sqrt k := by rw [hsq]; ring
              _ = Real.sqrt h * (2 * Real.sqrt h * Real.sqrt k * (k : ℝ)) := by ring
    have hsum_k : ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
          ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n)) ≤ 3 * Real.sqrt h := by
      rcases eq_or_lt_of_le (Nat.zero_le (n / 2 - 1)) with heq0 | hpos
      · rw [← heq0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      · calc ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
              ∫ ω, |greedyResid h n k ω| ∂(paTreeMeasure (h * n))
            ≤ ∑ k ∈ Finset.Icc 1 (n / 2 - 1), Real.sqrt h / ((k : ℝ) * Real.sqrt k) :=
              Finset.sum_le_sum hterm_k
          _ = Real.sqrt h * ∑ k ∈ Finset.Icc 1 (n / 2 - 1), (1 / ((k : ℝ) * Real.sqrt k)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ Real.sqrt h * 3 := by
              have hnn : (0 : ℝ) ≤ 2 / Real.sqrt (n / 2 - 1 : ℕ) := by positivity
              have hle3 : ∑ k ∈ Finset.Icc 1 (n / 2 - 1), (1 / ((k : ℝ) * Real.sqrt k)) ≤ 3 :=
                (sum_Icc_inv_mul_sqrt_le hpos).trans (by linarith)
              exact mul_le_mul_of_nonneg_left hle3 (Real.sqrt_nonneg _)
          _ = 3 * Real.sqrt h := by ring
    rw [hsplit]; linarith
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hx_pos : 0 < Real.sqrt h * Real.sqrt (Real.sqrt n) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := paTreeMeasure (h * n))
    (f := fun ω ↦ ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω|)
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    Integrable.of_finite (Real.sqrt h * Real.sqrt (Real.sqrt n))
  have hdiv : (paTreeMeasure (h * n)).real {ω |
      Real.sqrt h * Real.sqrt (Real.sqrt n) ≤
        ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω|} ≤
      (Real.sqrt h * 4) / (Real.sqrt h * Real.sqrt (Real.sqrt n)) :=
    (le_div_iff₀ hx_pos).mpr (by linarith)
  exact hdiv.trans_eq (mul_div_mul_left _ _ (Real.sqrt_pos.mpr hh_pos).ne')

end Papers.arxiv_2501_06771
