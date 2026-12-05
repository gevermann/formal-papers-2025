/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.Policy

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Martingale Bernstein Bounds, Minimum Exploration Counts, and Empirical Mean Concentration

Formalizes the finite-horizon martingale Bernstein inequalities and source-selection concentration
bounds of `arXiv:2512.22403` (`arXiv_v0.tex`, Section IV-B and Sections VI-C1, VI-C2, and VI-F)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22403.martingale_bernstein_one_sided`,
  `Papers.arxiv_2512_22403.martingale_bernstein_lower_tail`,
  `Papers.arxiv_2512_22403.martingale_bernstein_two_sided`
- `Papers.arxiv_2512_22403.exploreThresholdT1`,
  `Papers.arxiv_2512_22403.sourceCount_lt_log_le`,
  `Papers.arxiv_2512_22403.sourceCount_lt_log_le_proposed`
- `Papers.arxiv_2512_22403.optDevThresholdT21`,
  `Papers.arxiv_2512_22403.optimal_empiricalMean_lower_tail`,
  `Papers.arxiv_2512_22403.subopt_empiricalMean_upper_tail`,
  `Papers.arxiv_2512_22403.empiricalMeanThresholdT2`,
  `Papers.arxiv_2512_22403.empiricalMean_misordering_prob_le`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Lemma 1 (`\label{le:at_least_logt}`,
  `\label{a:proof_of_at_least_logt}`), Lemma 2 (`\label{le:empirical_mean_error}`,
  `\label{sec:proof_of_empirical_mean_error}`), Lemma 5 (`\label{le:bernstein}`), Lemma 6
  (`\label{le:deviation_of_esti_source1}`), and Lemma 7 (`\label{le:deviation_of_esti_source2}`).

## Formalization notes

- Lemma 5 (`\label{le:bernstein}`) states a two-sided tail bound under the one-sided hypothesis
  `X_t ≤ a`; we prove `martingale_bernstein_one_sided` under `d s ≤ a` and
  `martingale_bernstein_two_sided` under `|d s| ≤ a` (see `README.md#formalization-notes` Item 2).
- Lemma 1 (`\label{le:at_least_logt}`) states its `2 / t^5` bound for arbitrary `c₁ > 0` without
  the proof's exploration-constant condition `C ≥ K (c₁ + 40 K) + 4 K √(5 K (c₁ + 20 K))` from
  Section VI-C1 (`\label{a:proof_of_at_least_logt}`); `sourceCount_lt_log_le` states this
  condition explicitly, and `exploreThresholdT1` uses `B = C / K * (log (C + 1) - 1) + 1 / K`
  valid for all real `C > 2` (see `README.md#formalization-notes` Item 3).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_22403

/-! ### Finite-Horizon Martingale Bernstein Inequalities -/

section MartingaleBernstein

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- One-sided finite-horizon martingale Bernstein inequality for a square-integrable martingale
difference sequence with `d s ≤ a` (`0 ≤ a`) and predictable quadratic variation sum `≤ v` a.s. -/
theorem martingale_bernstein_one_sided [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} {t : ℕ}
    (hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s)) (hd_int : ∀ s < t, Integrable (d s) P)
    (hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0) (hd_L2 : ∀ s < t, MemLp (d s) 2 P)
    {a : ℝ} (ha : 0 ≤ a) (hd_le : ∀ s < t, ∀ᵐ ω ∂P, d s ω ≤ a) {v : ℝ} (hv : 0 < v)
    (hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ∑ s ∈ Finset.range t, d s ω} ≤ Real.exp (-δ ^ 2 / (2 * (v + a * δ / 3))) := by
  let M : ℕ → Ω → ℝ := fun m ↦ ∑ s ∈ Finset.range (min m t), d s
  have hM_succ : ∀ m, M (m + 1) = if m < t then M m + d m else M m := fun m ↦ by
    dsimp only [M]; split_ifs with hm
    · rw [min_eq_left (Nat.succ_le_of_lt hm), min_eq_left hm.le, Finset.sum_range_succ]
    · have hge := not_lt.mp hm
      rw [min_eq_right (hge.trans (Nat.le_succ m)), min_eq_right hge]
  have hadp : StronglyAdapted ℱ M := fun m ↦ Finset.stronglyMeasurable_sum _ fun s hs ↦
    (hd_meas s (lt_of_lt_of_le (Finset.mem_range.mp hs) (min_le_right m t))).mono
      (ℱ.mono (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hs) (min_le_left m t))))
  have hint : ∀ m, Integrable (M m) P := fun m ↦ integrable_finsetSum' _ fun s hs ↦
    hd_int s (lt_of_lt_of_le (Finset.mem_range.mp hs) (min_le_right m t))
  have hmg : Martingale M ℱ P := martingale_nat hadp hint fun m ↦ by
    rw [hM_succ m]; split_ifs with hm
    · have hceM := condExp_of_stronglyMeasurable (ℱ.le m) (hadp m) (hint m)
      filter_upwards [condExp_add (hint m) (hd_int m hm) (ℱ m), hd_zero m hm] with ω h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, hceM, h2, add_zero]
    · rw [condExp_of_stronglyMeasurable (ℱ.le m) (hadp m) (hint m)]
  have hL2 : ∀ m, MemLp (M m) 2 P := fun m ↦ by
    induction m with
    | zero => simp [M]
    | succ k ih => rw [hM_succ k]; split_ifs with hk; exacts [ih.add (hd_L2 k hk), ih]
  have hb : ∀ m, ∀ᵐ ω ∂P, M (m + 1) ω - M m ω ≤ a := fun m ↦ by
    rw [hM_succ m]; split_ifs with hm
    · filter_upwards [hd_le m hm] with ω hω using by simpa only [Pi.add_apply,
        add_sub_cancel_left] using hω
    · exact ae_of_all _ fun ω ↦ by simpa only [sub_self] using ha
  have hV_eq : ∀ ω, predictableQuadVariation M ℱ P t ω =
      ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω := fun ω ↦
    (predictableQuadVariation_def ..).trans <| Finset.sum_congr rfl fun s hs ↦ by
      rw [show (fun ω' ↦ ‖M (s + 1) ω' - M s ω'‖ ^ 2) = fun ω' ↦ (d s ω') ^ 2 by
        ext ω'; rw [hM_succ s]
        simp only [Finset.mem_range.mp hs, ↓reduceIte, Pi.add_apply, add_sub_cancel_left,
          Real.norm_eq_abs, sq_abs]]
  have hae : ({ω | δ ≤ ∑ s ∈ Finset.range t, d s ω} : Set Ω) =ᵐ[P]
      {ω | δ ≤ ∑ s ∈ Finset.range t, d s ω ∧ predictableQuadVariation M ℱ P t ω ≤ v} :=
    hvar.mono fun ω hω ↦ ⟨fun h ↦ ⟨h, (hV_eq ω).symm ▸ hω⟩, fun h ↦ h.1⟩
  rw [measureReal_congr hae]
  have hsub : {ω | δ ≤ ∑ s ∈ Finset.range t, d s ω ∧ predictableQuadVariation M ℱ P t ω ≤ v} ⊆
      {ω | ∃ n : ℕ, δ ≤ M n ω ∧ predictableQuadVariation M ℱ P n ω ≤ v} :=
    fun ω ⟨hS, hV⟩ ↦ ⟨t, by simpa only [M, min_self, Finset.sum_apply] using hS, hV⟩
  exact (measureReal_mono hsub).trans
    (hmg.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
      (ae_of_all _ fun ω ↦ by simp [M]) hL2 ha hb hδ hv)

/-- Lower-tail finite-horizon martingale Bernstein inequality, obtained by negating `d`. -/
theorem martingale_bernstein_lower_tail [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} {t : ℕ}
    (hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s)) (hd_int : ∀ s < t, Integrable (d s) P)
    (hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0) (hd_L2 : ∀ s < t, MemLp (d s) 2 P)
    {a : ℝ} (ha : 0 ≤ a) (hd_ge : ∀ s < t, ∀ᵐ ω ∂P, -a ≤ d s ω) {v : ℝ} (hv : 0 < v)
    (hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ∑ s ∈ Finset.range t, d s ω ≤ -δ} ≤ Real.exp (-δ ^ 2 / (2 * (v + a * δ / 3))) := by
  rw [show {ω | ∑ s ∈ Finset.range t, d s ω ≤ -δ} = {ω | δ ≤ ∑ s ∈ Finset.range t, (-d s) ω} by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  refine martingale_bernstein_one_sided (fun s hs ↦ (hd_meas s hs).neg)
    (fun s hs ↦ (hd_int s hs).neg) (fun s hs ↦ ?_) (fun s hs ↦ (hd_L2 s hs).neg)
    ha (fun s hs ↦ by filter_upwards [hd_ge s hs] with ω hω; simp only [Pi.neg_apply]; linarith)
    hv (by filter_upwards [hvar] with ω hω; simpa only [Pi.neg_apply, neg_sq] using hω) hδ
  filter_upwards [condExp_neg (d s) (ℱ s), hd_zero s hs] with ω h1 h2
  simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, neg_zero]

/-- Two-sided finite-horizon martingale Bernstein inequality under `|d s| ≤ a` (`0 ≤ a`) and
predictable quadratic variation sum bounded almost surely by `v > 0`. -/
theorem martingale_bernstein_two_sided [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} {t : ℕ}
    (hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s))
    (hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0) {a : ℝ} (ha : 0 ≤ a)
    (hd_abs : ∀ s < t, ∀ᵐ ω ∂P, |d s ω| ≤ a) {v : ℝ} (hv : 0 < v)
    (hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |∑ s ∈ Finset.range t, d s ω|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * (v + a * δ / 3))) := by
  have hd_L2 : ∀ s < t, MemLp (d s) 2 P := fun s hs ↦
    MemLp.of_bound ((hd_meas s hs).mono (ℱ.le (s + 1))).aestronglyMeasurable a
      (by filter_upwards [hd_abs s hs] with ω hω; simpa only [Real.norm_eq_abs] using hω)
  have hd_int : ∀ s < t, Integrable (d s) P := fun s hs ↦ (hd_L2 s hs).integrable one_le_two
  have hsub : {ω | δ ≤ |∑ s ∈ Finset.range t, d s ω|} ⊆
      {ω | δ ≤ ∑ s ∈ Finset.range t, d s ω} ∪ {ω | ∑ s ∈ Finset.range t, d s ω ≤ -δ} :=
    fun ω hω ↦ (le_abs.mp (show δ ≤ |∑ s ∈ Finset.range t, d s ω| from hω)).imp id
      (fun h ↦ show ∑ s ∈ Finset.range t, d s ω ≤ -δ by linarith)
  have hup := martingale_bernstein_one_sided hd_meas hd_int hd_zero hd_L2 ha
    (fun s hs ↦ by filter_upwards [hd_abs s hs] with ω hω using (le_abs_self _).trans hω)
    hv hvar hδ
  have hlo := martingale_bernstein_lower_tail hd_meas hd_int hd_zero hd_L2 ha
    (fun s hs ↦ by filter_upwards [hd_abs s hs] with ω hω using (abs_le.mp hω).1)
    hv hvar hδ
  linarith [(measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)]

end MartingaleBernstein

/-! ### Harmonic Exploration Bounds and Logarithmic Minimum Sampling -/

section MinSampling

/-- Explicit finite horizon threshold `T₁` beyond which every data source is sampled at least
`c₁ * log t` times with probability at least `1 - 2 / t ^ 5`. -/
noncomputable def exploreThresholdT1 (K : ℕ) (c₁ C : ℝ) : ℝ :=
  let A : ℝ := C / (K : ℝ) - c₁
  let B : ℝ := C / (K : ℝ) * (Real.log (C + 1) - 1) + 1 / (K : ℝ)
  max (C + 1) (Real.exp (2 * B / A))

lemma exploreThresholdT1_def (K : ℕ) (c₁ C : ℝ) :
    exploreThresholdT1 K c₁ C =
      let A : ℝ := C / (K : ℝ) - c₁
      let B : ℝ := C / (K : ℝ) * (Real.log (C + 1) - 1) + 1 / (K : ℝ)
      max (C + 1) (Real.exp (2 * B / A)) := by rfl

private lemma one_lt_log_of_three_lt {x : ℝ} (hx : 3 < x) : 1 < Real.log x :=
  (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma exp_neg_five_log {x : ℝ} (hx : 0 < x) : Real.exp (-(5 * Real.log x)) = 1 / x ^ 5 := by
  rw [Real.exp_neg, show 5 * Real.log x = ((5 : ℕ) : ℝ) * Real.log x by norm_num,
    Real.exp_nat_mul, Real.exp_log hx, one_div]

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (f (s + 1) - f s) = f n - f m := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [add_assoc, add_zero, Nat.add_sub_of_le hmn] using
    Finset.sum_range_sub (fun j ↦ f (m + j)) (n - m)

/-- Upper bound on the cumulative vanishing exploration budget: for `1 ≤ C` and `1 ≤ t`,
`∑ s < t, exploreRate C s ≤ C * log t + C`. -/
lemma sum_exploreRate_le {C : ℝ} (hC : 1 ≤ C) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.range t, exploreRate C s ≤ C * Real.log t + C := by
  let m : ℕ := Nat.floor C
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hC)
  have hmC : (m : ℝ) ≤ C := Nat.floor_le (by linarith)
  by_cases htm : t ≤ m
  · have hsum := (Finset.sum_le_sum fun s _ ↦ exploreRate_le_one C s).trans_eq
      (by simp : ∑ _s ∈ Finset.range t, (1 : ℝ) = (t : ℝ))
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast ht),
      show (t : ℝ) ≤ m by exact_mod_cast htm]
  · have hmt : m ≤ t := (not_le.mp htm).le
    rw [← Finset.sum_range_add_sum_Ico _ hmt]
    have h1 : ∑ s ∈ Finset.range m, exploreRate C s ≤ C :=
      ((Finset.sum_le_sum fun s _ ↦ exploreRate_le_one C s).trans_eq (by simp)).trans hmC
    have hterm : ∀ s ∈ Finset.Ico m t,
        exploreRate C s ≤ C * (Real.log ((s + 1 : ℕ) : ℝ) - Real.log (s : ℝ)) := fun s hs ↦ by
      have hs0 : (0 : ℝ) < s := by
        have := hm1.trans (Finset.mem_Ico.mp hs).1; exact_mod_cast (by omega : 0 < s)
      have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hs1 hs0)
      rw [Real.log_div hs1.ne' hs0.ne', inv_div] at h
      have hlog : 1 / ((s : ℝ) + 1) ≤ Real.log ((s : ℝ) + 1) - Real.log s := by
        have hfrac : 1 - (s : ℝ) / ((s : ℝ) + 1) = 1 / ((s : ℝ) + 1) := by
          field_simp [hs1.ne']; ring
        linarith
      exact (exploreRate_le_div C s).trans <| by
        rw [← mul_one_div]; push_cast; exact mul_le_mul_of_nonneg_left hlog (by linarith)
    have hsum := (Finset.sum_le_sum hterm).trans_eq
      (by rw [← Finset.mul_sum, sum_Ico_sub_succ (fun n : ℕ ↦ Real.log n) hmt])
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm1)]

/-- Lower bound on the cumulative vanishing exploration budget: for `1 ≤ C` and `C + 1 ≤ t`,
`C * log t - C * (log (C + 1) - 1) - 1 ≤ ∑ s < t, exploreRate C s`. -/
lemma sum_exploreRate_ge {C : ℝ} (hC : 1 ≤ C) {t : ℕ} (ht : C + 1 ≤ (t : ℝ)) :
    C * Real.log t - C * (Real.log (C + 1) - 1) - 1 ≤ ∑ s ∈ Finset.range t, exploreRate C s := by
  let m : ℕ := Nat.floor C
  have hmC : (m : ℝ) ≤ C := Nat.floor_le (by linarith)
  have hCm1 : C < (m : ℝ) + 1 := Nat.lt_floor_add_one C
  have hmt : m ≤ t := by exact_mod_cast (by linarith : (m : ℝ) ≤ t)
  rw [← Finset.sum_range_add_sum_Ico _ hmt]
  have h1 : ∑ s ∈ Finset.range m, exploreRate C s = m :=
    (Finset.sum_congr rfl fun s hs ↦ exploreRate_eq_one_of_le <| by
      have : ((s + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.mp hs
      push_cast at this; linarith).trans (by simp)
  have hterm : ∀ s ∈ Finset.Ico m t,
      C * (Real.log ((s + 1 + 1 : ℕ) : ℝ) - Real.log ((s + 1 : ℕ) : ℝ)) ≤
        exploreRate C s := fun s hs ↦ by
    have hms : (m : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Ico.mp hs).1
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
    have hlog : Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) := by
      rw [← Real.log_div hs2.ne' hs1.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hs2 hs1),
        show ((s : ℝ) + 2) / ((s : ℝ) + 1) - 1 = 1 / ((s : ℝ) + 1) by field_simp [hs1.ne']; ring]
    rw [exploreRate_eq_div_of_le (by linarith : C ≤ (s : ℝ) + 1), ← mul_one_div,
      show Real.log ((s + 1 + 1 : ℕ) : ℝ) - Real.log ((s + 1 : ℕ) : ℝ) =
        Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) by push_cast; ring_nf]
    exact mul_le_mul_of_nonneg_left hlog (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, sum_Ico_sub_succ (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) hmt] at hsum
  have hdiff : Real.log t - Real.log (C + 1) ≤
      Real.log ((t + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
    have hlt := Real.log_le_log (by linarith : (0 : ℝ) < t)
      (by push_cast; linarith : (t : ℝ) ≤ ↑(t + 1))
    have hlm := Real.log_le_log (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
      (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) ≤ C + 1)
    linarith
  linarith [(mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ C)).trans hsum]

private lemma exploreConst_bounds {K : ℕ} (hK : 2 ≤ K) {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    (K : ℝ) * c₁ < C ∧ 2 < C ∧ 80 * C ≤ (C / (K : ℝ) - c₁) ^ 2 := by
  have hL : 2560 / (Real.sqrt (2560 / c₁)) ^ 2 = c₁ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hc₁.ne']
  exact proposedExploreConst_ge hK (Real.sqrt_pos.mpr (by positivity)) (le_of_eq hL.symm)
    (by rw [proposedExploreConst_def, hL]; exact hC)

private lemma condExp_indicator_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[mΩ] S) :
    ∀ᵐ ω ∂P, 0 ≤ P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∧
      P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 := by
  have h0 : 0 ≤ᵐ[P] P[S.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
    simpa only [condExp_const hm (1 : ℝ)] using
      condExp_mono (μ := P) ((integrable_const (1 : ℝ)).indicator hS) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]) (m := m)
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨by simpa only [Pi.zero_apply] using hω0, hω1⟩

private lemma condExp_indicator_sub_sq_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[mΩ] S) :
    let ind : Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    let p : Ω → ℝ := P[ind | m]
    P[fun ω ↦ (p ω - ind ω) ^ 2 | m] =ᵐ[P] fun ω ↦ p ω * (1 - p ω) := by
  intro ind p
  have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hS
  have hp_mem := condExp_indicator_mem_Icc (P := P) hm hS
  have hp2_int : Integrable (fun ω ↦ (p ω) ^ 2) P :=
    Integrable.of_bound ((stronglyMeasurable_condExp.pow 2).mono hm).aestronglyMeasurable 1
      (by filter_upwards [hp_mem] with ω ⟨h0, h1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hpi_int : Integrable (p * ind) P := Integrable.of_bound
    ((stronglyMeasurable_condExp.mono hm).mul
      (stronglyMeasurable_const.indicator hS)).aestronglyMeasurable 1
    (by filter_upwards [hp_mem] with ω ⟨h0, h1⟩
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        dsimp only [ind]; by_cases hω : ω ∈ S <;> simp [hω, h1])
  have hce_p2 : P[fun ω ↦ (p ω) ^ 2 | m] = fun ω ↦ (p ω) ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hp2_int
  have hce_pi : P[p * ind | m] =ᵐ[P] fun ω ↦ (p ω) ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      hpi_int hind_int] with ω hω using by simpa only [Pi.mul_apply, sq] using hω
  rw [show (fun ω ↦ (p ω - ind ω) ^ 2) = ((fun ω ↦ (p ω) ^ 2) - (2 : ℝ) • (p * ind)) + ind by
    ext ω; simp only [ind, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    by_cases hω : ω ∈ S <;> [ (simp [hω]; ring) ; simp [hω] ]]
  filter_upwards [condExp_add (hp2_int.sub (hpi_int.smul (2 : ℝ))) hind_int m,
    condExp_sub hp2_int (hpi_int.smul (2 : ℝ)) m, condExp_smul (2 : ℝ) (p * ind) m, hce_pi]
    with ω ha hs hsm hpi
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm ⊢
  rw [ha, hs, hce_p2, hsm, hpi]; change (p ω) ^ 2 - 2 * (p ω) ^ 2 + p ω = p ω * (1 - p ω); ring

private lemma bernstein_exponent_bound {K : ℕ} (hK : 2 ≤ K) {c₁ C L : ℝ} (hc₁ : 0 < c₁)
    (h2C : 2 < C) (h80 : 80 * C ≤ (C / (K : ℝ) - c₁) ^ 2) (hL : 1 < L)
    {B : ℝ} (hB : 0 < B) (h2B : 2 * B < (C / (K : ℝ) - c₁) * L) :
    let A := C / (K : ℝ) - c₁; let Δ := A * L - B
    let v := ((K : ℝ) - 1) / (K : ℝ) * C * L + C
    0 < Δ ∧ 0 < v ∧ 5 * L ≤ Δ ^ 2 / (2 * (v + 1 * Δ / 3)) := by
  intro A Δ v
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hA_pos : 0 < A := pos_of_mul_pos_left (by linarith : 0 < A * L) (by linarith)
  have hΔ_ge : A / 2 * L ≤ Δ := by dsimp only [Δ]; linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge
  have hv_pos : 0 < v := by
    have : 0 ≤ ((K : ℝ) - 1) / K :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))) hK_pos.le
    dsimp only [v]; linarith [show 0 ≤ ((K : ℝ) - 1) / K * C * L by positivity]
  have hden_le : v + 1 * Δ / 3 ≤ 2 * C * L := by
    have hcoeff : ((K : ℝ) - 1) / K * C + A / 3 ≤ C := by
      rw [show ((K : ℝ) - 1) / K * C + A / 3 = C - (2 * C / (3 * K) + c₁ / 3) by
        dsimp only [A]; field_simp [hK_pos.ne']; ring]
      linarith [show 0 ≤ 2 * C / (3 * (K : ℝ)) + c₁ / 3 by positivity]
    dsimp only [v, Δ]; nlinarith only [hcoeff, show C ≤ C * L by nlinarith only [h2C, hL], hB, hL]
  have hstep1 : (A / 2 * L) ^ 2 / (2 * (2 * C * L)) ≤ Δ ^ 2 / (2 * (v + 1 * Δ / 3)) :=
    div_le_div₀ (sq_nonneg _) (by nlinarith only [hΔ_ge, show 0 ≤ A / 2 * L by positivity])
      (by positivity) (by linarith)
  have hstep2 : 5 * L ≤ (A / 2 * L) ^ 2 / (2 * (2 * C * L)) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * (2 * C * L))]
    have h := mul_le_mul_of_nonneg_right (by linarith only [h80] : 20 * C ≤ A ^ 2 / 4) (sq_nonneg L)
    linarith only [h]
  exact ⟨hΔ_pos, hv_pos, hstep2.trans hstep1⟩

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳}
  {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
  {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}

/-- Logarithmic minimum sampling bound under the vanishing greedy exploration policy: every source
`k` is sampled fewer than `c₁ * log t` times with probability at most `2 / t ^ 5` once
`exploreThresholdT1 K c₁ C < t`. -/
theorem sourceCount_lt_log_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (k : Fin K) {t : ℕ} (ht : exploreThresholdT1 K c₁ C < (t : ℝ)) :
    P.real {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t} ≤ 2 / (t : ℝ) ^ 5 := by
  obtain ⟨hKc₁, h2C, h80⟩ := exploreConst_bounds hK hc₁ hC
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let A : ℝ := C / K - c₁
  let B : ℝ := C / K * (Real.log (C + 1) - 1) + 1 / K
  have hA_pos : 0 < A := by dsimp only [A]; rw [sub_pos, lt_div_iff₀ hK_pos]; linarith
  have hB_pos : 0 < B := add_pos
    (mul_pos (div_pos (by linarith) hK_pos) (sub_pos.mpr (one_lt_log_of_three_lt (by linarith))))
    (by positivity)
  rw [exploreThresholdT1_def] at ht
  have htC1 : C + 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have h2B_lt : 2 * B < A * Real.log t := by
    have h := Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) ht)
    rw [Real.log_exp, div_lt_iff₀ hA_pos] at h; linarith
  obtain ⟨hΔ_pos, hv_pos, hexp_le⟩ := bernstein_exponent_bound hK hc₁ h2C h80
    (one_lt_log_of_three_lt (by linarith)) hB_pos h2B_lt
  let Δ : ℝ := A * Real.log t - B
  let v : ℝ := ((K : ℝ) - 1) / K * C * Real.log t + C
  let ind : ℕ → Ω → ℝ := fun s ↦ {ω | δ s ω = k}.indicator (fun _ ↦ 1)
  let p : ℕ → Ω → ℝ := fun s ↦ P[ind s | ℱ s]
  let d : ℕ → Ω → ℝ := fun s ω ↦ p s ω - ind s ω
  have hsel : ∀ s, MeasurableSet[mΩ] {ω | δ s ω = k} :=
    fun s ↦ ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k)
  have hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s _ ↦
    (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s))).sub
      (stronglyMeasurable_const.indicator (hSrc.measurableSet_selection s k))
  have hd_abs : ∀ s < t, ∀ᵐ ω ∂P, |d s ω| ≤ 1 := fun s _ ↦ by
    filter_upwards [condExp_indicator_mem_Icc (ℱ.le s) (hsel s)] with ω ⟨hω0, hω1⟩
    dsimp only [d, ind]
    by_cases hω : δ s ω = k <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω,
      ↓reduceIte, abs_le] <;> constructor <;> linarith
  have hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0 := fun s _ ↦ by
    have hce := condExp_of_stronglyMeasurable (ℱ.le s)
      (stronglyMeasurable_condExp (μ := P) (m := ℱ s) (f := ind s)) integrable_condExp
    filter_upwards [condExp_sub (integrable_condExp (μ := P) (m := ℱ s) (f := ind s))
      ((integrable_const (1 : ℝ)).indicator (hsel s)) (ℱ s)] with ω hω
    change P[p s - ind s | ℱ s] ω = 0; rw [hω, Pi.sub_apply, hce, sub_self]
  have hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v := by
    filter_upwards [ae_all_iff.mpr fun s ↦
      (condExp_indicator_sub_sq_ae_eq (ℱ.le s) (hsel s)).trans_le
        (hPol.condExp_selection_mul_sub_le hK (by linarith) s k)] with ω hω
    have hKm1_nn : 0 ≤ ((K : ℝ) - 1) / K :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))) hK_pos.le
    have hKm1_le1 : ((K : ℝ) - 1) / K ≤ 1 := by rw [div_le_one hK_pos]; linarith
    have ht1 : 1 ≤ t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ t)
    have hsum_le : ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤
        ((K : ℝ) - 1) / K * (C * Real.log t + C) :=
      ((Finset.sum_le_sum fun s _ ↦ hω s).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left (sum_exploreRate_le (by linarith) ht1) hKm1_nn)
    dsimp only [v]; nlinarith only [hsum_le, hKm1_le1, h2C]
  have hge_ae : ∀ᵐ ω ∂P, C / K * Real.log t - B ≤ ∑ s ∈ Finset.range t, p s ω := by
    filter_upwards [ae_all_iff.mpr fun s ↦ hPol.condExp_selection_ge_explore_div s k] with ω hω
    rw [show C / K * Real.log t - B = (C * Real.log t - C * (Real.log (C + 1) - 1) - 1) / K by
      dsimp only [B]; field_simp [hK_pos.ne']; ring]
    exact (div_le_div_of_nonneg_right (sum_exploreRate_ge (by linarith) htC1.le) hK_pos.le).trans
      (by rw [Finset.sum_div]; exact Finset.sum_le_sum fun s _ ↦ hω s)
  have hae_sub_set : {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t} =ᵐ[P]
      {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t ∧
        C / K * Real.log t - B ≤ ∑ s ∈ Finset.range t, p s ω} :=
    hge_ae.mono fun ω hω ↦ ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  have hae_sub : P.real {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t} ≤
      P.real {ω | Δ ≤ |∑ s ∈ Finset.range t, d s ω|} := by
    rw [measureReal_congr hae_sub_set]
    refine measureReal_mono fun ω ⟨hlt, hp_ge⟩ ↦ ?_
    have hsum_ind : ∑ s ∈ Finset.range t, ind s ω = sourceCount δ k t ω := by
      rw [sourceCount_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [ind]; by_cases hω : δ s ω = k <;> simp [hω]
    refine le_trans ?_ (le_abs_self (∑ s ∈ Finset.range t, d s ω))
    simp only [d, Finset.sum_sub_distrib, hsum_ind]; dsimp only [Δ, A]; linarith
  calc P.real {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t}
      ≤ 2 * Real.exp (-Δ ^ 2 / (2 * (v + 1 * Δ / 3))) :=
        hae_sub.trans (martingale_bernstein_two_sided hd_meas hd_zero zero_le_one hd_abs hv_pos hvar
          hΔ_pos.le)
    _ ≤ 2 * Real.exp (-(5 * Real.log t)) := by gcongr; rw [neg_div]; linarith
    _ = 2 / (t : ℝ) ^ 5 := by rw [exp_neg_five_log (by linarith)]; ring

/-- Specialization of `sourceCount_lt_log_le` to exploration constants dominating
`proposedExploreConst K L` and any `0 < c₁ ≤ 2560 / L ^ 2`. -/
theorem sourceCount_lt_log_le_proposed [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {L c₁ : ℝ} (hc₁_pos : 0 < c₁) (hc₁ : c₁ ≤ 2560 / L ^ 2) (hC : proposedExploreConst K L ≤ C)
    (k : Fin K) {t : ℕ} (ht : exploreThresholdT1 K c₁ C < (t : ℝ)) :
    P.real {ω | (sourceCount δ k t ω : ℝ) < c₁ * Real.log t} ≤ 2 / (t : ℝ) ^ 5 := by
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  exact sourceCount_lt_log_le hK hSrc hPol hc₁_pos
    ((show _ ≤ proposedExploreConst K L by rw [proposedExploreConst_def]; gcongr).trans hC) k ht

end MinSampling

/-! ### Empirical Mean Concentration and Mis-Ordering Bounds -/

section EmpiricalMeanBounds

/-- Horizon threshold `T_{2,1} = exp (16 * M ^ 2 / (r ^ 2 * c₁))` ensuring `M / √N_{a*,t} < r / 4`
once `N_{a*,t} ≥ c₁ * log t`. -/
noncomputable def optDevThresholdT21 (M r c₁ : ℝ) : ℝ :=
  Real.exp (16 * M ^ 2 / (r ^ 2 * c₁))

lemma optDevThresholdT21_def (M r c₁ : ℝ) :
    optDevThresholdT21 M r c₁ = Real.exp (16 * M ^ 2 / (r ^ 2 * c₁)) := by rfl

/-- Horizon threshold `T₂ = max T₁ T_{2,1}` beyond which the empirical mean mis-ordering
probability decays as `O(K / (r ^ 2 * t ^ 5))`. -/
noncomputable def empiricalMeanThresholdT2 (K : ℕ) (M r c₁ C : ℝ) : ℝ :=
  max (exploreThresholdT1 K c₁ C) (optDevThresholdT21 M r c₁)

lemma empiricalMeanThresholdT2_def (K : ℕ) (M r c₁ C : ℝ) :
    empiricalMeanThresholdT2 K M r c₁ C =
      max (exploreThresholdT1 K c₁ C) (optDevThresholdT21 M r c₁) := by rfl

private lemma sum_Icc_pow_le_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m₀ t : ℕ) :
    ∑ m ∈ Finset.Icc m₀ t, q ^ m ≤ q ^ m₀ / (1 - q) := by
  rw [show Finset.Icc m₀ t = Finset.Ico m₀ (t + 1) by ext x; simp [Finset.mem_Icc, Finset.mem_Ico],
    Finset.sum_Ico_eq_sum_range, le_div_iff₀ (sub_pos.mpr hq1), Finset.sum_mul,
    show ∑ j ∈ Finset.range (t + 1 - m₀), q ^ (m₀ + j) * (1 - q) =
      ∑ j ∈ Finset.range (t + 1 - m₀), (q ^ (m₀ + j) - q ^ (m₀ + (j + 1))) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show m₀ + (j + 1) = (m₀ + j) + 1 by omega, pow_succ]; ring,
    Finset.sum_range_sub' (fun j ↦ q ^ (m₀ + j)) (t + 1 - m₀), add_zero]
  linarith [pow_nonneg hq0 (m₀ + (t + 1 - m₀))]

private lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have hprod : (1 + x) * Real.exp (-x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x)
      (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  rw [div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),
    show (1 + 1 / x) * (1 - Real.exp (-x)) = 1 + (1 - (1 + x) * Real.exp (-x)) / x by
      field_simp [hx.ne']; ring]
  linarith [div_nonneg (sub_nonneg.mpr hprod) hx.le]

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}
  {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
  {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}

private lemma abs_discrepancy_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    |discrepancy P₁ P₂ 𝒢 k| ≤ 1 := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  exact abs_le.mpr ⟨((abs_le.mp (abs_pairMean_le_one hP₁ hP₂ h𝒢 hg₀ k)).1).trans
    (pairMean_le_discrepancy hP₁ hP₂ h𝒢 hg₀ k), discrepancy_le_one hP₁ hP₂ h𝒢 k⟩

private lemma sum_ite_const_eq_sourceCount_mul (δ : ℕ → Ω → Fin K) (k : Fin K) (t : ℕ) (ω : Ω)
    (c : ℝ) :
    (∑ s ∈ Finset.range t, if δ s ω = k then c else 0) = (sourceCount δ k t ω : ℝ) * c := by
  rw [sourceCount_def, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma integral_pair_sub_const_eq (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) (c : ℝ) :
    ∫ p : 𝒳 × 𝒳, ((g p.1 - g p.2) - c) ∂((P₁ k).prod (P₂ k)) = pairMean P₁ P₂ k g - c := by
  have : IsProbabilityMeasure (P₁ k) := hP₁ k
  have : IsProbabilityMeasure (P₂ k) := hP₂ k
  have hint : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 - g p.2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound (((h𝒢.measurable_of_mem hg).comp measurable_fst).sub
      ((h𝒢.measurable_of_mem hg).comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using h𝒢.abs_sub_le_one hg p.1 p.2)
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← pairMean_eq_integral_prod hP₁ hP₂ h𝒢 hg k]

private lemma empiricalMean_tail_of_hoeffding [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) (k : Fin K) {F : ℕ → Ω → 𝒳 × 𝒳 → ℝ}
    (hF_m : ∀ s, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ (F s).uncurry)
    (hF_bdd : ∀ s ω p, |F s ω p| ≤ 2) (hF_osc : ∀ s ω p₁ p₂, |F s ω p₁ - F s ω p₂| ≤ 2)
    (hF_mean : ∀ s ω, ∫ p : 𝒳 × 𝒳, F s ω p ∂((P₁ k).prod (P₂ k)) ≤ 0)
    {γ α c₁ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hαγ : α ≤ γ ^ 2 / 2) (hc₁ : 5 / α ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {t : ℕ} (ht : exploreThresholdT1 K c₁ C < (t : ℝ)) {Ev : Set Ω}
    (hEv_ae : ∀ᵐ ω ∂P, ω ∈ Ev → c₁ * Real.log (t : ℝ) ≤ (sourceCount δ k t ω : ℝ) →
      0 < sourceCount δ k t ω → (sourceCount δ k t ω : ℝ) * γ ≤
        ∑ s ∈ Finset.range t, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) :
    P.real Ev ≤ (1 / (1 - Real.exp (-α))) * (1 / (t : ℝ) ^ 5) + 2 / (t : ℝ) ^ 5 := by
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  obtain ⟨_, h2C, _⟩ := exploreConst_bounds hK hc₁_pos hC
  have htC1 : C + 1 < t := by
    have ht' := ht; rw [exploreThresholdT1_def] at ht'; exact lt_of_le_of_lt (le_max_left _ _) ht'
  have ht_log : 0 < Real.log t := Real.log_pos (by linarith)
  let m₀ : ℕ := Nat.ceil (c₁ * Real.log t)
  let Good : Set Ω := {ω | c₁ * Real.log t ≤ sourceCount δ k t ω}
  let Am : ℕ → Set Ω := fun m ↦ {ω | sourceCount δ k t ω = m ∧ (m : ℝ) * γ ≤
    ∑ s ∈ Finset.range t, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0}
  let UnionEv : Set Ω := ⋃ m ∈ Finset.Icc m₀ t, Am m
  obtain ⟨hE_sup, hE_int⟩ :=
    hSrc.supermartingale_indicator_exp_hoeffding hP₁ hP₂ k hF_m hF_bdd hF_osc hF_mean hγ.le
  let E : ℕ → Ω → ℝ := fun n ω ↦ Real.exp
    (γ * (∑ s ∈ Finset.range n, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) -
      (γ ^ 2 * (2 : ℝ) ^ 2 / 8) * (∑ s ∈ Finset.range n, if δ s ω = k then (1 : ℝ) else 0))
  have hterm : ∀ m ∈ Finset.Icc m₀ t, P.real (Am m) ≤ (Real.exp (-α)) ^ m := fun m _ ↦ by
    let c : ℝ := Real.exp ((m : ℝ) * α)
    have hsub : Am m ⊆ {ω | c ≤ E t ω} := by
      rintro ω ⟨hcnt, hsum⟩
      have hcnt' : (∑ s ∈ Finset.range t, if δ s ω = k then (1 : ℝ) else 0) = m := by
        rw [sum_ite_const_eq_sourceCount_mul, mul_one]; exact_mod_cast hcnt
      change Real.exp ((m : ℝ) * α) ≤ E t ω; dsimp only [E]; rw [hcnt', Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hsum hγ.le,
        mul_le_mul_of_nonneg_left hαγ (Nat.cast_nonneg m)]
    have hle_div : P.real {ω | c ≤ E t ω} ≤ 1 / c := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (hE_sup.integrable t) c).trans (hE_int t)
    exact ((measureReal_mono hsub).trans hle_div).trans_eq <| by
      dsimp only [c]; rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow_le : (Real.exp (-α)) ^ m₀ ≤ 1 / (t : ℝ) ^ 5 := by
    have h5 : 5 * Real.log t ≤ (m₀ : ℝ) * α := by
      nlinarith only [(div_le_iff₀ hα).mp hc₁, Nat.le_ceil (c₁ * Real.log t), hα, ht_log]
    rw [← Real.exp_nat_mul, ← exp_neg_five_log (by linarith), Real.exp_le_exp]; linarith
  have hUnion_le : P.real UnionEv ≤ (1 / (1 - Real.exp (-α))) * (1 / (t : ℝ) ^ 5) :=
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hterm)).trans <|
      ((sum_Icc_pow_le_div (Real.exp_pos _).le hq1 m₀ t).trans_eq
        (one_div_mul_eq_div ..).symm).trans
        (mul_le_mul_of_nonneg_left hpow_le (div_nonneg zero_le_one (sub_pos.mpr hq1).le))
  have hae_good : (Ev ∩ Good : Set Ω) =ᵐ[P] (Ev ∩ Good ∩ UnionEv : Set Ω) :=
    hEv_ae.mono fun ω hω ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, Set.mem_biUnion
        (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h2, sourceCount_le δ k t ω⟩)
        ⟨rfl, hω h1 h2 (by exact_mod_cast lt_of_lt_of_le (mul_pos hc₁_pos ht_log) h2)⟩⟩,
       fun h ↦ h.1⟩
  have hGood_le : P.real (Ev ∩ Good) ≤ P.real UnionEv := by
    rw [measureReal_congr hae_good]
    exact measureReal_mono Set.inter_subset_right (measure_ne_top P UnionEv)
  exact ((measureReal_mono fun ω hω ↦
    if h : (sourceCount δ k t ω : ℝ) < c₁ * Real.log t then Or.inr h
    else Or.inl ⟨hω, not_lt.mp h⟩).trans (measureReal_union_le _ _)).trans
    (add_le_add (hGood_le.trans hUnion_le) (sourceCount_lt_log_le hK hSrc hPol hc₁_pos hC k ht))

/-- Lower-tail deviation bound for the optimal data source `aStar` under the vanishing greedy
policy and an `O(√N_{a*,t})` individual regret bound. -/
theorem optimal_empiricalMean_lower_tail [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} {gStar : 𝒳 → ℝ} (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    {r : ℝ} (hr : 0 < r) {M : ℝ} (hM : 0 < M) {t : ℕ}
    (hReg : ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar t ω ≤ M * Real.sqrt (sourceCount δ aStar t ω))
    {c₁ : ℝ} (hc₁ : 2560 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (ht : max (exploreThresholdT1 K c₁ C) (optDevThresholdT21 M r c₁) < (t : ℝ)) :
    P.real {ω | sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤
        ((discrepancy P₁ P₂ 𝒢 aStar - r / 2 : ℝ) : WithBot ℝ)} ≤
      (1 / (1 - Real.exp (-(r ^ 2 / 512)))) * (1 / (t : ℝ) ^ 5) + 2 / (t : ℝ) ^ 5 := by
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  have hlog_t_gt : 16 * M ^ 2 / (r ^ 2 * c₁) < Real.log t := by
    have ht21 : Real.exp (16 * M ^ 2 / (r ^ 2 * c₁)) < t := by
      rw [← optDevThresholdT21_def]; exact lt_of_le_of_lt (le_max_right _ _) ht
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) ht21
  let D : ℝ := discrepancy P₁ P₂ 𝒢 aStar
  let F : ℕ → Ω → 𝒳 × 𝒳 → ℝ := fun _ _ p ↦ D - (gStar p.1 - gStar p.2)
  refine empiricalMean_tail_of_hoeffding hK hSrc hP₁ hP₂ hPol aStar (F := F) ?_ ?_ ?_ ?_
    (γ := r / 4) (α := r ^ 2 / 512) (by positivity) (by positivity)
    (by nlinarith only [sq_nonneg r]) (by linarith [show 5 / (r ^ 2 / 512) = 2560 / r ^ 2 by ring])
    hC (lt_of_le_of_lt (le_max_left _ _) ht) ?_
  · intro s; let : MeasurableSpace Ω := ℱ s; have hg := h𝒢.measurable_of_mem hgStar.1
    exact measurable_const.sub ((hg.comp (measurable_fst.comp measurable_snd)).sub
      (hg.comp (measurable_snd.comp measurable_snd)))
  · intro _ _ p
    linarith [abs_sub D (gStar p.1 - gStar p.2), abs_discrepancy_le_one hP₁ hP₂ h𝒢 aStar,
      h𝒢.abs_sub_le_one hgStar.1 p.1 p.2]
  · intro s ω p₁ p₂
    rw [show F s ω p₁ - F s ω p₂ = (gStar p₂.1 - gStar p₂.2) - (gStar p₁.1 - gStar p₁.2) by
      dsimp only [F]; ring]
    linarith [abs_sub (gStar p₂.1 - gStar p₂.2) (gStar p₁.1 - gStar p₁.2),
      h𝒢.abs_sub_le_one hgStar.1 p₁.1 p₁.2, h𝒢.abs_sub_le_one hgStar.1 p₂.1 p₂.2]
  · intro s ω
    rw [show (fun p : 𝒳 × 𝒳 ↦ F s ω p) = fun p ↦ -((gStar p.1 - gStar p.2) - D) by
      ext p; dsimp only [F]; ring, integral_neg,
      integral_pair_sub_const_eq hP₁ hP₂ h𝒢 hgStar.1 aStar D, hgStar.2, sub_self, neg_zero]
  · filter_upwards [hReg] with ω hreg hEv hGood hm_pos
    set m : ℕ := sourceCount δ aStar t ω
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hmean_le : (∑ s ∈ Finset.range t, if δ s ω = aStar then
        roundDiff pred X₁ X₂ s aStar ω else 0) ≤ (m : ℝ) * (D - r / 2) := by
      have hEv' : sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤ ((D - r / 2 : ℝ) : WithBot ℝ) := hEv
      rw [sourceEmpiricalMean_eq_coe_of_pos hm_pos, WithBot.coe_le_coe,
        div_le_iff₀ hm_pos_r] at hEv'
      linarith
    have hsum_F : ∑ s ∈ Finset.range t,
          (if δ s ω = aStar then F s ω (X₁ s aStar ω, X₂ s aStar ω) else 0) = (m : ℝ) * D -
        ∑ s ∈ Finset.range t,
          if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0 := by
      rw [← sum_ite_const_eq_sourceCount_mul δ aStar t ω D, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F]; split_ifs <;> ring
    have hm_gt : 16 * M ^ 2 / r ^ 2 < m := by
      rw [show 16 * M ^ 2 / r ^ 2 = c₁ * (16 * M ^ 2 / (r ^ 2 * c₁)) by
        field_simp [hr.ne', hc₁_pos.ne']]
      exact (mul_lt_mul_of_pos_left hlog_t_gt hc₁_pos).trans_le hGood
    have hM_le : M * Real.sqrt m ≤ (m : ℝ) * (r / 4) := by
      have hsq : (4 * M) ^ 2 < (r * Real.sqrt m) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos_r.le]
        nlinarith only [(div_lt_iff₀ (sq_pos_of_pos hr)).mp hm_gt]
      have hmul := mul_le_mul_of_nonneg_right (show 4 * M ≤ r * Real.sqrt m by
        nlinarith only [hsq, mul_nonneg hr.le (Real.sqrt_nonneg m)]) (Real.sqrt_nonneg m)
      rw [mul_assoc r, Real.mul_self_sqrt hm_pos_r.le] at hmul; linarith only [hmul]
    rw [hsum_F]; linarith [sub_sum_le_indivRegret h𝒢 δ hpred X₁ X₂ aStar t ω hgStar.1]

/-- Upper-tail deviation bound for any data source `k` under the vanishing greedy policy. -/
theorem subopt_empiricalMean_upper_tail [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    (k : Fin K) {r : ℝ} (hr : 0 < r) {c₁ : ℝ} (hc₁ : 160 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {t : ℕ} (ht : exploreThresholdT1 K c₁ C < (t : ℝ)) :
    P.real {ω | ((discrepancy P₁ P₂ 𝒢 k + r / 2 : ℝ) : WithBot ℝ) ≤
        sourceEmpiricalMean δ pred X₁ X₂ k t ω} ≤
      (1 / (1 - Real.exp (-(r ^ 2 / 32)))) * (1 / (t : ℝ) ^ 5) + 2 / (t : ℝ) ^ 5 := by
  let D : ℝ := discrepancy P₁ P₂ 𝒢 k
  let F : ℕ → Ω → 𝒳 × 𝒳 → ℝ := fun s ω p ↦ (pred s k ω p.1 - pred s k ω p.2) - D
  refine empiricalMean_tail_of_hoeffding hK hSrc hP₁ hP₂ hPol k (F := F) ?_ ?_ ?_ ?_
    (γ := r / 2) (α := r ^ 2 / 32) (by positivity) (by positivity)
    (by nlinarith only [sq_nonneg r]) (by linarith [show 5 / (r ^ 2 / 32) = 160 / r ^ 2 by ring])
    hC ht (ae_of_all _ fun ω hEv _ hm_pos ↦ ?_)
  · intro s; let : MeasurableSpace Ω := ℱ s; have hm := (hpred s k).2
    exact ((hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).sub measurable_const
  · intro s ω p
    linarith [abs_sub (pred s k ω p.1 - pred s k ω p.2) D, abs_discrepancy_le_one hP₁ hP₂ h𝒢 k,
      h𝒢.abs_sub_le_one ((hpred s k).1 ω) p.1 p.2]
  · intro s ω p₁ p₂
    rw [show F s ω p₁ - F s ω p₂ =
        (pred s k ω p₁.1 - pred s k ω p₁.2) - (pred s k ω p₂.1 - pred s k ω p₂.2) by
      dsimp only [F]; ring]
    linarith [abs_sub (pred s k ω p₁.1 - pred s k ω p₁.2) (pred s k ω p₂.1 - pred s k ω p₂.2),
      h𝒢.abs_sub_le_one ((hpred s k).1 ω) p₁.1 p₁.2, h𝒢.abs_sub_le_one ((hpred s k).1 ω) p₂.1 p₂.2]
  · intro s ω
    rw [integral_pair_sub_const_eq hP₁ hP₂ h𝒢 ((hpred s k).1 ω) k D]
    linarith [pairMean_le_discrepancy hP₁ hP₂ h𝒢 ((hpred s k).1 ω) k]
  · set m : ℕ := sourceCount δ k t ω
    have hmean_ge : (m : ℝ) * (D + r / 2) ≤
        ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
      have hEv' : ((D + r / 2 : ℝ) : WithBot ℝ) ≤ sourceEmpiricalMean δ pred X₁ X₂ k t ω := hEv
      rw [sourceEmpiricalMean_eq_coe_of_pos hm_pos, WithBot.coe_le_coe,
        le_div_iff₀ (by exact_mod_cast hm_pos)] at hEv'
      linarith
    have hsum_F : ∑ s ∈ Finset.range t, (if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) =
        (∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) -
          (m : ℝ) * D := by
      rw [← sum_ite_const_eq_sourceCount_mul δ k t ω D, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F]; rw [roundDiff_def]; split_ifs <;> ring
    rw [hsum_F]; linarith

/-- Empirical mean mis-ordering probability bound: under the vanishing greedy policy, positive
sub-optimality gap `r > 0`, and `O(√N_{a*,t})` individual regret on `aStar`, the probability that
some suboptimal source achieves empirical mean at least `μ̂_{a*,t}` is at most
`K / (1 - exp (-r ^ 2 / 512)) * (1 / t ^ 5) + 2 * K / t ^ 5 ≤ K / t ^ 5 * (3 + 512 / r ^ 2)`. -/
theorem empiricalMean_misordering_prob_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} {gStar : 𝒳 → ℝ} (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ} (hM : 0 < M) {t : ℕ}
    (hReg : ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar t ω ≤ M * Real.sqrt (sourceCount δ aStar t ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (ht : empiricalMeanThresholdT2 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C < (t : ℝ)) :
    let r := suboptGap P₁ P₂ 𝒢 aStar
    P.real {ω | ∃ k : Fin K, k ≠ aStar ∧
        sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤
          sourceEmpiricalMean δ pred X₁ X₂ k t ω} ≤
      (K : ℝ) / (1 - Real.exp (-(r ^ 2 / 512))) * (1 / (t : ℝ) ^ 5) +
        2 * (K : ℝ) / (t : ℝ) ^ 5 ∧
    P.real {ω | ∃ k : Fin K, k ≠ aStar ∧
        sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤
          sourceEmpiricalMean δ pred X₁ X₂ k t ω} ≤
      (K : ℝ) / (t : ℝ) ^ 5 * (3 + 512 / r ^ 2) := by
  intro r
  rw [empiricalMeanThresholdT2_def] at ht
  let Mis : Set Ω := {ω | ∃ k : Fin K, k ≠ aStar ∧
    sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k t ω}
  let Ea : Set Ω := {ω | sourceEmpiricalMean δ pred X₁ X₂ aStar t ω ≤
    ((discrepancy P₁ P₂ 𝒢 aStar - r / 2 : ℝ) : WithBot ℝ)}
  let Ek : Fin K → Set Ω := fun k ↦ {ω | ((discrepancy P₁ P₂ 𝒢 k + r / 2 : ℝ) : WithBot ℝ) ≤
    sourceEmpiricalMean δ pred X₁ X₂ k t ω}
  let q : ℝ := (1 / (1 - Real.exp (-(r ^ 2 / 512)))) * (1 / (t : ℝ) ^ 5) + 2 / (t : ℝ) ^ 5
  have hsub : Mis ⊆ Ea ∪ ⋃ k ∈ Finset.univ.erase aStar, Ek k := by
    rintro ω ⟨k, hk, hle⟩
    by_cases ha : ω ∈ Ea
    · exact Or.inl ha
    · refine Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) ?_)
      have hmid : ((discrepancy P₁ P₂ 𝒢 k + r / 2 : ℝ) : WithBot ℝ) ≤
          ((discrepancy P₁ P₂ 𝒢 aStar - r / 2 : ℝ) : WithBot ℝ) := by
        rw [WithBot.coe_le_coe]; dsimp only [r]
        linarith [suboptGap_eq_sub_sup' (P₁ := P₁) (P₂ := P₂) (𝒢 := 𝒢) hK aStar,
          Finset.le_sup' (discrepancy P₁ P₂ 𝒢) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
      exact hmid.trans ((not_le.mp ha).le.trans hle)
  have hcoeff : 1 / (1 - Real.exp (-(r ^ 2 / 32))) ≤ 1 / (1 - Real.exp (-(r ^ 2 / 512))) :=
    one_div_le_one_div_of_le
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))))
      (by linarith [Real.exp_le_exp.mpr (show -(r ^ 2 / 32) ≤ -(r ^ 2 / 512) by
        nlinarith only [sq_pos_of_pos hr])])
  have hsubopt : ∀ k ∈ Finset.univ.erase aStar, P.real (Ek k) ≤ q := fun k _ ↦
    (subopt_empiricalMean_upper_tail hK hSrc hP₁ hP₂ h𝒢 hpred hPol k hr
      (le_trans (by gcongr; norm_num) hc₁) hC (lt_of_le_of_lt (le_max_left _ _) ht)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hcoeff (by positivity)) le_rfl)
  have hcard : ((Finset.univ.erase aStar : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have h1 : P.real Mis ≤ (K : ℝ) / (1 - Real.exp (-(r ^ 2 / 512))) * (1 / (t : ℝ) ^ 5) +
      2 * (K : ℝ) / (t : ℝ) ^ 5 :=
    ((((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))).trans
      (add_le_add (optimal_empiricalMean_lower_tail hK hSrc hP₁ hP₂ h𝒢 hpred hPol hgStar hr hM
        hReg hc₁ hC ht) (Finset.sum_le_sum hsubopt))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; dsimp only [q]; ring)
  have h2 : (K : ℝ) / (1 - Real.exp (-(r ^ 2 / 512))) * (1 / (t : ℝ) ^ 5) +
        2 * (K : ℝ) / (t : ℝ) ^ 5 ≤ (K : ℝ) / (t : ℝ) ^ 5 * (3 + 512 / r ^ 2) := by
    have hinv := inv_one_sub_exp_neg_le (x := r ^ 2 / 512) (by positivity)
    rw [show 1 + 1 / (r ^ 2 / 512) = 1 + 512 / r ^ 2 by ring] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (K : ℝ) * (1 / (t : ℝ) ^ 5))
    linarith [show (K : ℝ) / (1 - Real.exp (-(r ^ 2 / 512))) * (1 / (t : ℝ) ^ 5) =
        (K : ℝ) * (1 / (t : ℝ) ^ 5) * (1 / (1 - Real.exp (-(r ^ 2 / 512)))) by ring,
      show (K : ℝ) / (t : ℝ) ^ 5 * (3 + 512 / r ^ 2) =
        (K : ℝ) * (1 / (t : ℝ) ^ 5) * (1 + 512 / r ^ 2) + 2 * (K : ℝ) / (t : ℝ) ^ 5 by ring]
  exact ⟨h1, h1.trans h2⟩

end EmpiricalMeanBounds

end Papers.arxiv_2512_22403

end
