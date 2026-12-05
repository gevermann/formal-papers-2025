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

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Azuma–Hoeffding and Warnke–Freedman Martingale Concentration Inequalities

This module formalizes the discrete-time Azuma–Hoeffding bounded-difference martingale tail
inequalities and the pathwise Warnke–Freedman predictable-variance martingale concentration
inequalities used for volume and edge-count concentration in preferential attachment graphs,
proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».azuma_hoeffding_inequality`,
  `Papers.«arxiv-2501.06771».azuma_hoeffding_inequality_of_le`,
  `Papers.«arxiv-2501.06771».azuma_hoeffding_inequality_Icc`,
  `Papers.«arxiv-2501.06771».azuma_hoeffding_inequality_Icc_of_le`,
  `Papers.«arxiv-2501.06771».azuma_hoeffding_abs_inequality_Icc`:
  one-sided, shifted-horizon, variance-proxy-bounded, and two-sided Azuma–Hoeffding tail bounds.
* `Papers.«arxiv-2501.06771».maxMartingaleInc`, `Papers.«arxiv-2501.06771».cumCondVar`,
  `Papers.«arxiv-2501.06771».cumCondVar_neg_ae_eq`:
  running maximum increment `A_k = \max_{i \in [k]} (X_i - X_{i-1})` and cumulative conditional
  variance `W_k = \sum_{i=1}^k \mathrm{Var}[X_i - X_{i-1} \mid \mathcal{F}_{i-1}]`.
* `Papers.«arxiv-2501.06771».freedman_inequality`,
  `Papers.«arxiv-2501.06771».freedman_inequality_Icc`,
  `Papers.«arxiv-2501.06771».freedman_neg_inequality_Icc`,
  `Papers.«arxiv-2501.06771».freedman_abs_inequality_Icc`:
  pathwise Warnke–Freedman martingale concentration inequality and shifted-horizon corollaries.
* `Papers.«arxiv-2501.06771».exists_martingale_azuma_freedman_witness`:
  concrete non-vacuity witness on the fair-coin probability space `Bool` with crossing probability
  `1 / 2`.

## Source correspondence

Source file: `modularity_PA.tex`:

* `\label{lemma:Azuma}` (Lemma 6, lines 371--381) and `\label{lemma:XM_as_Zis}` (lines 980--1017):
  `azuma_hoeffding_inequality`, `azuma_hoeffding_inequality_of_le`,
  `azuma_hoeffding_inequality_Icc`, `azuma_hoeffding_inequality_Icc_of_le`,
  `azuma_hoeffding_abs_inequality_Icc`.
* `\label{lemma:Freedman}` (Lemma 7, lines 385--390) and `\label{thm:vol_concentration_all}`
  (lines 648--753): `maxMartingaleInc`, `cumCondVar`, `freedman_inequality`,
  `freedman_inequality_Icc`, `freedman_neg_inequality_Icc`, `freedman_abs_inequality_Icc`.
-/

public section

namespace Papers.arxiv_2501_06771

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Filtration shift and index-translation helpers -/

private def shiftFiltration {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (t₀ : ℕ) : Filtration ℕ m₀ where
  seq k := ℱ (t₀ + k)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h t₀)
  le' k := ℱ.le (t₀ + k)

private lemma martingale_shift {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (t₀ : ℕ) :
    Martingale (fun k ω ↦ X (t₀ + k) ω) (shiftFiltration ℱ t₀) μ :=
  ⟨fun k ↦ hX.stronglyAdapted (t₀ + k), fun _ _ hij ↦
    hX.condExp_ae_eq (Nat.add_le_add_left hij t₀)⟩

private lemma sum_Icc_shift (f : ℕ → ℝ) {t₀ M : ℕ} (hle : t₀ ≤ M) :
    ∑ k ∈ Finset.Icc 1 (M - t₀), f (t₀ + k) = ∑ j ∈ Finset.Icc (t₀ + 1) M, f j := by
  have h1 := Finset.sum_Ico_add' f 1 (M - t₀ + 1) t₀
  rw [Finset.Ico_add_one_right_eq_Icc] at h1
  rw [show M - t₀ + 1 + t₀ = M + 1 by omega, show 1 + t₀ = t₀ + 1 by omega,
    Finset.Ico_add_one_right_eq_Icc] at h1
  simpa [Nat.add_comm] using h1

private lemma exists_nnreal_inc_bound {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc 1 n, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j) :
    ∃ bNN : ℕ → ℝ≥0,
      (∀ k < n, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (bNN k : ℝ)) ∧
      ∑ k ∈ Finset.range n, (bNN k : ℝ) ^ 2 = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 := by
  have hb_nn : ∀ k < n, 0 ≤ b (k + 1) := fun k hk ↦ by
    obtain ⟨ω, hω⟩ := (hb (k + 1) ⟨by omega, by omega⟩).exists
    exact (abs_nonneg _).trans hω
  let bNN : ℕ → ℝ≥0 := fun k ↦ ⟨max (b (k + 1)) 0, le_max_right _ _⟩
  have hbNN : ∀ k < n, (bNN k : ℝ) = b (k + 1) := fun k hk ↦ max_eq_left (hb_nn k hk)
  refine ⟨bNN, fun k hk ↦ ?_, ?_⟩
  · filter_upwards [hb (k + 1) ⟨by omega, by omega⟩] with ω hω
    rw [hbNN k hk]; simpa only [Nat.add_sub_cancel] using hω
  · have h1 : ∑ k ∈ Finset.range n, (bNN k : ℝ) ^ 2 = ∑ k ∈ Finset.range n, b (k + 1) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hbNN k (Finset.mem_range.mp hk)]
    rw [h1, Finset.range_eq_Ico]
    simpa [Finset.Ico_add_one_right_eq_Icc] using Finset.sum_Ico_add' (fun j ↦ b j ^ 2) 0 n 1

/-! ### Azuma–Hoeffding martingale concentration inequalities -/

/-- One-sided Azuma–Hoeffding inequality for martingales indexed on `1 ≤ j ≤ n`: if `X` is a
martingale on a probability space with `|X j - X (j - 1)| ≤ b j` almost surely for all
`j ∈ {1, …, n}`, then for every `x > 0`,
`μ.real {ω | X 0 ω + x ≤ X n ω} ≤ exp(-x^2 / (2 ∑_{j=1}^n b_j^2))`. -/
theorem azuma_hoeffding_inequality {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc 1 n, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | X 0 ω + x ≤ X n ω} ≤
      Real.exp (-x ^ 2 / (2 * ∑ j ∈ Finset.Icc 1 n, b j ^ 2)) := by
  obtain ⟨bNN, hbound, hsum⟩ := exists_nnreal_inc_bound (μ := μ) hb
  have haz := hX.supermartingale.measureReal_sub_ge_le_exp (b := bNN) n hbound hx.le
  have hset : {ω | X 0 ω + x ≤ X n ω} = {ω | x ≤ X n ω - X 0 ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rwa [hset, ← hsum]

/-- One-sided Azuma–Hoeffding inequality under a positive deterministic upper bound
`∑_{j=1}^n b_j^2 ≤ B` (`0 < B`), proved directly via Chernoff optimization at `λ = x / B` so no
degenerate `0 / 0` case arises even when `∑_{j=1}^n b_j^2 = 0`. -/
theorem azuma_hoeffding_inequality_of_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc 1 n, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j)
    {B : ℝ} (hB : 0 < B) (hsum : ∑ j ∈ Finset.Icc 1 n, b j ^ 2 ≤ B) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | X 0 ω + x ≤ X n ω} ≤ Real.exp (-x ^ 2 / (2 * B)) := by
  obtain ⟨bNN, hbound, hsum_eq⟩ := exists_nnreal_inc_bound (μ := μ) hb
  set lam : ℝ := x / B
  have hlam : 0 ≤ lam := div_nonneg hx.le hB.le
  have hmgf_B : ∫ ω, Real.exp (lam * (X n ω - X 0 ω)) ∂μ ≤ Real.exp (lam ^ 2 * B / 2) := by
    refine (hX.supermartingale.integral_exp_mul_sub_le (b := bNN) n hbound hlam).trans ?_
    rw [hsum_eq]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg lam)) (by norm_num))
  have hint : Integrable (fun ω ↦ Real.exp (lam * (X n ω - X 0 ω))) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * (X n ω - X 0 ω))) μ := by
      let : MeasurableSpace Ω := ℱ n
      have hdiff : @StronglyMeasurable Ω ℝ _ (ℱ n) (fun ω ↦ X n ω - X 0 ω) :=
        (hX.stronglyMeasurable n).sub
          ((hX.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)))
      exact ((Real.continuous_exp.comp_stronglyMeasurable
        (hdiff.const_mul lam)).mono (ℱ.le n)).aestronglyMeasurable
    have htel : ∀ (m : ℕ) (ω : Ω),
        X m ω - X 0 ω = ∑ k ∈ Finset.range m, (X (k + 1) ω - X k ω) := fun m ω ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hae := (MeasureTheory.ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
      fun k hk ↦ hbound k (Finset.mem_range.mp hk)
    refine Integrable.of_bound hmeas (Real.exp (lam * ∑ k ∈ Finset.range n, (bNN k : ℝ))) ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, htel n ω]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans (hω k hk)) hlam
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * x))
  have hsub : {ω | X 0 ω + x ≤ X n ω} ⊆
      {ω | Real.exp (lam * x) ≤ Real.exp (lam * (X n ω - X 0 ω))} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam)
  have hdiv : μ.real {ω | X 0 ω + x ≤ X n ω} ≤ Real.exp (lam ^ 2 * B / 2 - lam * x) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (Real.exp_pos _).le).trans (hmarkov.trans hmgf_B)
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [lam]; field_simp [hB.ne']; ring

/-- Shifted-horizon one-sided Azuma–Hoeffding inequality on `{t₀ + 1, …, M}` for `t₀ ≤ M`. -/
theorem azuma_hoeffding_inequality_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ M : ℕ} (hle : t₀ ≤ M) {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc (t₀ + 1) M, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | X t₀ ω + x ≤ X M ω} ≤
      Real.exp (-x ^ 2 / (2 * ∑ j ∈ Finset.Icc (t₀ + 1) M, b j ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (t₀ + k) ω
  have hbY : ∀ k ∈ Set.Icc 1 (M - t₀), ∀ᵐ ω ∂μ, |Y k ω - Y (k - 1) ω| ≤ b (t₀ + k) := by
    rintro k ⟨hk1, hkM⟩
    simpa [Y, show t₀ + (k - 1) = (t₀ + k) - 1 by omega] using hb (t₀ + k) ⟨by omega, by omega⟩
  simpa [Y, Nat.add_sub_of_le hle, sum_Icc_shift (fun j ↦ b j ^ 2) hle] using
    azuma_hoeffding_inequality (martingale_shift hX t₀) hbY hx

/-- Shifted-horizon one-sided Azuma–Hoeffding inequality on `{t₀ + 1, …, M}` under a positive
deterministic upper bound `∑_{j=t₀+1}^M b_j^2 ≤ B` (`0 < B`). -/
theorem azuma_hoeffding_inequality_Icc_of_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ M : ℕ} (hle : t₀ ≤ M) {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc (t₀ + 1) M, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j)
    {B : ℝ} (hB : 0 < B) (hsum : ∑ j ∈ Finset.Icc (t₀ + 1) M, b j ^ 2 ≤ B)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | X t₀ ω + x ≤ X M ω} ≤ Real.exp (-x ^ 2 / (2 * B)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (t₀ + k) ω
  have hbY : ∀ k ∈ Set.Icc 1 (M - t₀), ∀ᵐ ω ∂μ, |Y k ω - Y (k - 1) ω| ≤ b (t₀ + k) := by
    rintro k ⟨hk1, hkM⟩
    simpa [Y, show t₀ + (k - 1) = (t₀ + k) - 1 by omega] using hb (t₀ + k) ⟨by omega, by omega⟩
  have hsumY := (sum_Icc_shift (fun j ↦ b j ^ 2) hle).trans_le hsum
  simpa [Y, Nat.add_sub_of_le hle] using
    azuma_hoeffding_inequality_of_le (martingale_shift hX t₀) hbY hB hsumY hx

/-- Two-sided shifted-horizon Azuma–Hoeffding inequality on `{t₀ + 1, …, M}` (`t₀ ≤ M`): if
`|X j - X (j - 1)| ≤ b j` almost surely for `j ∈ {t₀ + 1, …, M}` and
`∑_{j=t₀+1}^M b_j^2 ≤ B` with `0 < B`, then for every `x > 0`,
`μ.real {ω | x ≤ |X M ω - X t₀ ω|} ≤ 2 * exp(-x^2 / (2B))`. -/
theorem azuma_hoeffding_abs_inequality_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ M : ℕ} (hle : t₀ ≤ M) {b : ℕ → ℝ}
    (hb : ∀ j ∈ Set.Icc (t₀ + 1) M, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ b j)
    {B : ℝ} (hB : 0 < B) (hsum : ∑ j ∈ Finset.Icc (t₀ + 1) M, b j ^ 2 ≤ B)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ |X M ω - X t₀ ω|} ≤ 2 * Real.exp (-x ^ 2 / (2 * B)) := by
  have hb_neg : ∀ j ∈ Set.Icc (t₀ + 1) M, ∀ᵐ ω ∂μ, |(-X) j ω - (-X) (j - 1) ω| ≤ b j :=
    fun j hj ↦ (hb j hj).mono fun _ hω ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have hup := azuma_hoeffding_inequality_Icc_of_le hX hle hb hB hsum hx
  have hdn := azuma_hoeffding_inequality_Icc_of_le hX.neg hle hb_neg hB hsum hx
  have hsub : {ω | x ≤ |X M ω - X t₀ ω|} ⊆
      {ω | X t₀ ω + x ≤ X M ω} ∪ {ω | (-X) t₀ ω + x ≤ (-X) M ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases le_abs.mp hω with h1 | h1 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-! ### Running maximum increment and cumulative conditional variance -/

/-- Running maximum of one-step increments `A_k(ω) = sup_{i ∈ {1, …, k}} (X_i(ω) - X_{i-1}(ω))`.
-/
noncomputable def maxMartingaleInc {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun i : ℕ ↦ X i ω - X (i - 1) ω) '' Set.Icc 1 k)

/-- Definitional unfolding of `maxMartingaleInc`. -/
theorem maxMartingaleInc_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    maxMartingaleInc X k ω = sSup ((fun i : ℕ ↦ X i ω - X (i - 1) ω) '' Set.Icc 1 k) := by
  rw [maxMartingaleInc]

/-- At `k = 0`, `maxMartingaleInc` vanishes identically. -/
@[simp, grind =]
theorem maxMartingaleInc_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    maxMartingaleInc X 0 ω = 0 := by simp [maxMartingaleInc]

/-- For `1 ≤ k`, `maxMartingaleInc X k ω ≤ A` iff every increment on `{1, …, k}` is `≤ A`. -/
theorem maxMartingaleInc_le_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) {ω : Ω}
    {A : ℝ} :
    maxMartingaleInc X k ω ≤ A ↔ ∀ i ∈ Set.Icc 1 k, X i ω - X (i - 1) ω ≤ A := by
  rw [maxMartingaleInc, csSup_le_iff (((Set.finite_Icc 1 k).image _).bddAbove)
    ((Set.nonempty_Icc.mpr hk).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Cumulative conditional variance `W_k(ω) = ∑_{i=1}^k Var(X_i - X_{i-1} | ℱ_{i-1})(ω)`. -/
noncomputable def cumCondVar {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, condVar (ℱ (i - 1)) (fun ω' ↦ X i ω' - X (i - 1) ω') μ ω

/-- Definitional unfolding of `cumCondVar`. -/
theorem cumCondVar_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) (k : ℕ) (ω : Ω) :
    cumCondVar X ℱ μ k ω =
      ∑ i ∈ Finset.Icc 1 k, condVar (ℱ (i - 1)) (fun ω' ↦ X i ω' - X (i - 1) ω') μ ω := by
  rw [cumCondVar]

/-- At `k = 0`, `cumCondVar` vanishes identically. -/
@[simp, grind =]
theorem cumCondVar_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) (ω : Ω) :
    cumCondVar X ℱ μ 0 ω = 0 := by simp [cumCondVar]

private lemma sum_condVar_neg_ae_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) (s : Finset ℕ) :
    (fun ω ↦ ∑ i ∈ s, condVar (ℱ (i - 1)) (fun ω' ↦ (-X) i ω' - (-X) (i - 1) ω') μ ω) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, condVar (ℱ (i - 1)) (fun ω' ↦ X i ω' - X (i - 1) ω') μ ω := by
  have hterm : ∀ i ∈ s,
      condVar (ℱ (i - 1)) (fun ω' ↦ (-X) i ω' - (-X) (i - 1) ω') μ =ᵐ[μ]
        condVar (ℱ (i - 1)) (fun ω' ↦ X i ω' - X (i - 1) ω') μ := fun i _ ↦ by
    rw [show (fun ω' ↦ (-X) i ω' - (-X) (i - 1) ω') = -(fun ω' ↦ X i ω' - X (i - 1) ω') by
      ext ω'; simp only [Pi.neg_apply]; ring]
    exact condVar_neg _
  filter_upwards [(MeasureTheory.ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ hω i hi

/-- Cumulative conditional variance is almost everywhere invariant under negating `X`. -/
theorem cumCondVar_neg_ae_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) (k : ℕ) :
    cumCondVar (-X) ℱ μ k =ᵐ[μ] cumCondVar X ℱ μ k := by
  filter_upwards [sum_condVar_neg_ae_eq X ℱ μ (Finset.Icc 1 k)] with ω hω
  simpa only [cumCondVar_def] using hω

/-! ### Warnke–Freedman martingale concentration inequalities -/

/-- Pathwise Warnke–Freedman martingale concentration inequality: for a square-integrable
martingale `X_0, …, X_n` on a probability space and positive thresholds `lam, W, A > 0`,
`μ.real {ω | ∃ k ∈ {1, …, n}, X_0(ω) + lam ≤ X_k(ω) ∧ W_k(ω) ≤ W ∧ A_k(ω) ≤ A} ≤
exp(-lam^2 / (2W + 2A lam / 3))`. -/
theorem freedman_inequality {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {n : ℕ} (hL2 : ∀ i ≤ n, MemLp (X i) 2 μ)
    {lam W A : ℝ} (hlam : 0 < lam) (hW : 0 < W) (hA : 0 < A) :
    μ.real {ω | ∃ k ∈ Set.Icc 1 n,
        X 0 ω + lam ≤ X k ω ∧ cumCondVar X ℱ μ k ω ≤ W ∧ maxMartingaleInc X k ω ≤ A} ≤
      Real.exp (-lam ^ 2 / (2 * W + 2 * A * lam / 3)) := by
  let Δ : ℕ → Ω → ℝ := fun i ω ↦ X (i + 1) ω - X i ω
  let d : ℕ → Ω → ℝ := fun i ω ↦ if i < n then min (Δ i ω) A else 0
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, d i ω
  have hd_meas : ∀ i, @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ (i + 1)) (d i) := fun i ↦ by
    by_cases hi : i < n
    · rw [show d i = fun ω ↦ min (Δ i ω) A by ext ω; simp [d, hi]]
      let : MeasurableSpace Ω := ℱ (i + 1)
      exact ((hX.stronglyMeasurable (i + 1)).sub
        ((hX.stronglyMeasurable i).mono (ℱ.mono (Nat.le_succ i)))).inf stronglyMeasurable_const
    · rw [show d i = 0 by ext ω; simp [d, hi]]; exact stronglyMeasurable_zero
  have hadpM : StronglyAdapted ℱ M := fun k ↦ by
    rw [show M k = ∑ i ∈ Finset.range k, d i by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦
      (hd_meas i).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hd_L2 : ∀ i, MemLp (d i) 2 μ := fun i ↦ by
    by_cases hi : i < n
    · have hΔ_L2 : MemLp (Δ i) 2 μ := (hL2 (i + 1) (by omega)).sub (hL2 i (by omega))
      refine (hΔ_L2.norm.add (memLp_const A)).mono
        ((hd_meas i).mono (ℱ.le (i + 1))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [d, hi, ↓reduceIte, Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [abs_nonneg (Δ i ω), hA] : 0 ≤ |Δ i ω| + A)]
      rcases le_total (Δ i ω) A with h1 | h1
      · rw [min_eq_left h1]; linarith [hA]
      · rw [min_eq_right h1, abs_of_pos hA]; linarith [abs_nonneg (Δ i ω)]
    · rw [show d i = 0 by ext ω; simp [d, hi]]; exact MemLp.zero
  have hM_L2 : ∀ k, MemLp (M k) 2 μ := fun k ↦ by
    induction k with
    | zero => rw [show M 0 = 0 by ext ω; simp [M]]; exact MemLp.zero
    | succ k ih =>
      rw [show M (k + 1) = M k + d k by ext ω; simp [M, Finset.sum_range_succ]]
      exact ih.add (hd_L2 k)
  have hM_step : ∀ k ω, M (k + 1) ω - M k ω = d k ω := fun k ω ↦ by
    simp [M, Finset.sum_range_succ]
  have hbM : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ A := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [hM_step]; by_cases hk : k < n <;> simp [d, hk, hA.le]
  have hΔ_ce_zero : ∀ i, μ[Δ i | ℱ i] =ᵐ[μ] 0 := fun i ↦ by
    refine (condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (ℱ i)).trans ?_
    filter_upwards [hX.condExp_ae_eq (Nat.le_succ i),
      (condExp_of_stronglyMeasurable (ℱ.le i)
        (hX.stronglyMeasurable i) (hX.integrable i)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  have hM_super : Supermartingale M ℱ μ := by
    refine supermartingale_nat hadpM (fun k ↦ (hM_L2 k).integrable one_le_two) fun k ↦ ?_
    have hMk_int : Integrable (M k) μ := (hM_L2 k).integrable one_le_two
    have hdk_int : Integrable (d k) μ := (hd_L2 k).integrable one_le_two
    rw [show M (k + 1) = M k + d k by ext ω; simp [M, Finset.sum_range_succ]]
    have hce_Mk : μ[M k | ℱ k] = M k := condExp_of_stronglyMeasurable (ℱ.le k) (hadpM k) hMk_int
    have hce_dk : μ[d k | ℱ k] ≤ᵐ[μ] 0 := by
      by_cases hk : k < n
      · have hle_Δ : d k ≤ᵐ[μ] Δ k := Filter.Eventually.of_forall fun ω ↦ by simp [d, hk]
        exact (condExp_mono hdk_int ((hX.integrable (k + 1)).sub (hX.integrable k))
          hle_Δ).trans_eq (hΔ_ce_zero k)
      · rw [show d k = 0 by ext ω; simp [d, hk], condExp_zero]
    filter_upwards [condExp_add hMk_int hdk_int (ℱ k), hce_dk] with ω hadd hd0
    rw [hadd, Pi.add_apply, hce_Mk]; simp only [Pi.zero_apply] at hd0; linarith
  have hM0 : M 0 =ᵐ[μ] 0 := Filter.Eventually.of_forall fun ω ↦ by simp [M]
  have hqv_le : ∀ k ≤ n, ∀ᵐ ω ∂μ,
      predictableQuadVariation M ℱ μ k ω ≤ cumCondVar X ℱ μ k ω := fun k hk ↦ by
    have hterm_le : ∀ i ∈ Finset.range k,
        μ[fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2 | ℱ i] ≤ᵐ[μ] condVar (ℱ i) (Δ i) μ := fun i hi ↦ by
      have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
      have hΔ_L2 : MemLp (Δ i) 2 μ := (hL2 (i + 1) (by omega)).sub (hL2 i (by omega))
      have hpt_sq : (fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2) ≤ᵐ[μ] (Δ i) ^ 2 :=
        Filter.Eventually.of_forall fun ω' ↦ by
          simp only [hM_step, Real.norm_eq_abs, sq_abs, d, hin, ↓reduceIte, Pi.pow_apply]
          rcases le_total (Δ i ω') A with h1 | h1
          · rw [min_eq_left h1]
          · rw [min_eq_right h1]; nlinarith [hA]
      have hmono := condExp_mono (m := ℱ i)
        (((hM_L2 (i + 1)).sub (hM_L2 i)).integrable_norm_pow (by norm_num))
        hΔ_L2.integrable_sq hpt_sq
      filter_upwards [hmono, condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le i) hΔ_L2,
        hΔ_ce_zero i] with ω hm hv hz
      simp only [Pi.sub_apply, Pi.pow_apply, Pi.zero_apply] at hv hz
      rw [hz, zero_pow two_ne_zero, sub_zero] at hv; exact hm.trans_eq hv.symm
    filter_upwards [(MeasureTheory.ae_ball_iff (Finset.countable_toSet _)).mpr hterm_le] with ω hω
    rw [predictableQuadVariation_def, cumCondVar_def]
    refine (Finset.sum_le_sum hω).trans_eq ?_
    rw [Finset.range_eq_Ico]
    simpa [Finset.Ico_add_one_right_eq_Icc, Δ] using Finset.sum_Ico_add'
      (fun j ↦ condVar (ℱ (j - 1)) (fun ω' ↦ X j ω' - X (j - 1) ω') μ ω) 0 k 1
  let G : Set Ω := {ω | ∀ k ≤ n, predictableQuadVariation M ℱ μ k ω ≤ cumCondVar X ℱ μ k ω}
  have hGc_null : μ Gᶜ = 0 :=
    ae_iff.mp ((MeasureTheory.ae_ball_iff (Set.finite_le_nat n).countable).mpr hqv_le)
  let E : Set Ω := {ω | ∃ k ∈ Set.Icc 1 n,
    X 0 ω + lam ≤ X k ω ∧ cumCondVar X ℱ μ k ω ≤ W ∧ maxMartingaleInc X k ω ≤ A}
  let F : Set Ω := {ω | ∃ k : ℕ, lam ≤ M k ω ∧ predictableQuadVariation M ℱ μ k ω ≤ W}
  have hsub : E ⊆ F ∪ Gᶜ := fun ω hω ↦ by
    by_cases hG : ω ∈ G
    · left
      rcases hω with ⟨k, ⟨hk1, hkn⟩, hXk, hWk, hAk⟩
      rw [maxMartingaleInc_le_iff hk1] at hAk
      have hMk_eq : M k ω = X k ω - X 0 ω := by
        have hcongr : ∑ i ∈ Finset.range k, d i ω = ∑ i ∈ Finset.range k, Δ i ω :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hkn
            have hleA : Δ i ω ≤ A := by
              simpa only [Δ, Nat.add_sub_cancel] using
                hAk (i + 1) ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩
            simp only [d, hin, ↓reduceIte, min_eq_left hleA]
        have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m, Δ i ω = X m ω - X 0 ω := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm]; simp only [Δ]; ring
        simpa only [M, htel k] using hcongr
      exact ⟨k, by linarith, (hG k hkn).trans hWk⟩
    · exact Or.inr hG
  have hμ_le : μ E ≤ μ F := by
    calc μ E ≤ μ (F ∪ Gᶜ) := measure_mono hsub
      _ ≤ μ F + μ Gᶜ := measure_union_le F Gᶜ
      _ = μ F := by rw [hGc_null, add_zero]
  have hfreed := hM_super.measureReal_exists_ge_and_predictableQuadVariation_le
    hM0 hM_L2 hA.le hbM hlam.le hW
  refine (ENNReal.toReal_mono (measure_ne_top μ F) hμ_le).trans
    (hfreed.trans_eq (congrArg Real.exp ?_))
  ring

/-- Shifted-horizon upper-tail Freedman inequality on `{t₀ + 1, …, t}` (`t₀ ≤ t`) under
deterministic almost-everywhere bounds on increments and cumulative conditional variance. -/
theorem freedman_inequality_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ t : ℕ} (hle : t₀ ≤ t)
    (hL2 : ∀ j ∈ Set.Icc t₀ t, MemLp (X j) 2 μ)
    {lam W A : ℝ} (hlam : 0 < lam) (hW : 0 < W) (hA : 0 < A)
    (hinc : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, X j ω - X (j - 1) ω ≤ A)
    (hvar : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.Icc (t₀ + 1) t,
      condVar (ℱ (j - 1)) (fun ω' ↦ X j ω' - X (j - 1) ω') μ ω ≤ W) :
    μ.real {ω | X t₀ ω + lam ≤ X t ω} ≤ Real.exp (-lam ^ 2 / (2 * W + 2 * A * lam / 3)) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hemp : {ω | X t₀ ω + lam ≤ X t₀ ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; linarith
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  · let Y : ℕ → Ω → ℝ := fun k ω ↦ X (t₀ + k) ω
    let 𝒢 := shiftFiltration ℱ t₀
    have hY : Martingale Y 𝒢 μ := martingale_shift hX t₀
    have hYL2 : ∀ k ≤ t - t₀, MemLp (Y k) 2 μ := fun k hk ↦ hL2 (t₀ + k) ⟨by omega, by omega⟩
    have hpos : 1 ≤ t - t₀ := by omega
    have hinc_ae : ∀ᵐ ω ∂μ, maxMartingaleInc Y (t - t₀) ω ≤ A := by
      have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 (t - t₀), Y k ω - Y (k - 1) ω ≤ A :=
        (MeasureTheory.ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt⟩
          simpa [Y, show t₀ + (k - 1) = (t₀ + k) - 1 by omega] using
            hinc (t₀ + k) ⟨by omega, by omega⟩
      filter_upwards [hall] with ω hω
      exact (maxMartingaleInc_le_iff hpos).mpr fun k hk ↦ hω k (Finset.mem_Icc.mpr hk)
    have hvar_ae : ∀ᵐ ω ∂μ, cumCondVar Y 𝒢 μ (t - t₀) ω ≤ W := by
      filter_upwards [hvar] with ω hω
      refine le_trans (le_of_eq ?_) hω
      rw [cumCondVar_def, ← sum_Icc_shift
        (fun j ↦ condVar (ℱ (j - 1)) (fun ω' ↦ X j ω' - X (j - 1) ω') μ ω) hle]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub1 : t₀ + (k - 1) = (t₀ + k) - 1 := by omega
      have hfn : (fun ω' ↦ Y k ω' - Y (k - 1) ω') =
          fun ω' ↦ X (t₀ + k) ω' - X ((t₀ + k) - 1) ω' := by ext ω'; simp [Y, hsub1]
      simp [𝒢, shiftFiltration, hsub1, hfn]
    let Good : Set Ω :=
      {ω | maxMartingaleInc Y (t - t₀) ω ≤ A ∧ cumCondVar Y 𝒢 μ (t - t₀) ω ≤ W}
    have hGood_null : μ Goodᶜ = 0 := ae_iff.mp (hinc_ae.and hvar_ae)
    let Target : Set Ω := {ω | ∃ k ∈ Set.Icc 1 (t - t₀),
      Y 0 ω + lam ≤ Y k ω ∧ cumCondVar Y 𝒢 μ k ω ≤ W ∧ maxMartingaleInc Y k ω ≤ A}
    have hsub : {ω | X t₀ ω + lam ≤ X t ω} ⊆ Target ∪ Goodᶜ := fun ω hω ↦ by
      by_cases hG : ω ∈ Good
      · exact Or.inl ⟨t - t₀, ⟨hpos, le_rfl⟩,
          by simpa [Y, Nat.add_sub_of_le hle] using hω, hG.2, hG.1⟩
      · exact Or.inr hG
    have hμ : μ {ω | X t₀ ω + lam ≤ X t ω} ≤ μ Target := by
      calc μ {ω | X t₀ ω + lam ≤ X t ω} ≤ μ (Target ∪ Goodᶜ) := measure_mono hsub
        _ ≤ μ Target + μ Goodᶜ := measure_union_le Target Goodᶜ
        _ = μ Target := by rw [hGood_null, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top μ Target) hμ).trans
      (freedman_inequality hY hYL2 hlam hW hA)

/-- Shifted-horizon lower-tail Freedman inequality on `{t₀ + 1, …, t}` (`t₀ ≤ t`): applying
`freedman_inequality_Icc` to `-X` bounds `{ω | X t ω ≤ X t₀ ω - lam}`. -/
theorem freedman_neg_inequality_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ t : ℕ} (hle : t₀ ≤ t)
    (hL2 : ∀ j ∈ Set.Icc t₀ t, MemLp (X j) 2 μ)
    {lam W A : ℝ} (hlam : 0 < lam) (hW : 0 < W) (hA : 0 < A)
    (hinc : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, X (j - 1) ω - X j ω ≤ A)
    (hvar : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.Icc (t₀ + 1) t,
      condVar (ℱ (j - 1)) (fun ω' ↦ X j ω' - X (j - 1) ω') μ ω ≤ W) :
    μ.real {ω | X t ω ≤ X t₀ ω - lam} ≤ Real.exp (-lam ^ 2 / (2 * W + 2 * A * lam / 3)) := by
  have hinc_neg : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, (-X) j ω - (-X) (j - 1) ω ≤ A :=
    fun j hj ↦ (hinc j hj).mono fun _ hω ↦ by simp only [Pi.neg_apply]; linarith
  have hvar_neg : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.Icc (t₀ + 1) t,
      condVar (ℱ (j - 1)) (fun ω' ↦ (-X) j ω' - (-X) (j - 1) ω') μ ω ≤ W := by
    filter_upwards [hvar, sum_condVar_neg_ae_eq X ℱ μ (Finset.Icc (t₀ + 1) t)] with ω hWω heq
    exact heq.trans_le hWω
  have hres := freedman_inequality_Icc hX.neg hle (fun j hj ↦ (hL2 j hj).neg)
    hlam hW hA hinc_neg hvar_neg
  have hset : {ω | X t ω ≤ X t₀ ω - lam} = {ω | (-X) t₀ ω + lam ≤ (-X) t ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro h <;> linarith
  rwa [hset]

/-- Symmetric two-sided shifted-horizon Freedman inequality on `{t₀ + 1, …, t}` (`t₀ ≤ t`): if
`|X j - X (j - 1)| ≤ A` almost surely for all `j ∈ {t₀ + 1, …, t}` and the cumulative conditional
variance over `{t₀ + 1, …, t}` is at most `W` almost surely, then
`μ.real {ω | lam ≤ |X t ω - X t₀ ω|} ≤ 2 * exp(-lam^2 / (2W + 2A lam / 3))`. -/
theorem freedman_abs_inequality_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {t₀ t : ℕ} (hle : t₀ ≤ t)
    (hL2 : ∀ j ∈ Set.Icc t₀ t, MemLp (X j) 2 μ)
    {lam W A : ℝ} (hlam : 0 < lam) (hW : 0 < W) (hA : 0 < A)
    (hinc : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ A)
    (hvar : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.Icc (t₀ + 1) t,
      condVar (ℱ (j - 1)) (fun ω' ↦ X j ω' - X (j - 1) ω') μ ω ≤ W) :
    μ.real {ω | lam ≤ |X t ω - X t₀ ω|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * W + 2 * A * lam / 3)) := by
  have hinc_pos : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, X j ω - X (j - 1) ω ≤ A :=
    fun j hj ↦ (hinc j hj).mono fun _ hω ↦ (le_abs_self _).trans hω
  have hinc_neg : ∀ j ∈ Set.Icc (t₀ + 1) t, ∀ᵐ ω ∂μ, X (j - 1) ω - X j ω ≤ A :=
    fun j hj ↦ (hinc j hj).mono fun _ hω ↦ by linarith [(neg_le_abs _).trans hω]
  have hup := freedman_inequality_Icc hX hle hL2 hlam hW hA hinc_pos hvar
  have hdn := freedman_neg_inequality_Icc hX hle hL2 hlam hW hA hinc_neg hvar
  have hsub : {ω | lam ≤ |X t ω - X t₀ ω|} ⊆
      {ω | X t₀ ω + lam ≤ X t ω} ∪ {ω | X t ω ≤ X t₀ ω - lam} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h1 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-! ### Non-vacuity witness on a nontrivial probability space -/

/-- Concrete non-vacuity witness on the fair-coin probability space `Bool`: the stopped fair-coin
martingale jointly satisfies all hypotheses of both `azuma_hoeffding_inequality` and
`freedman_inequality` at horizon `n = 1` with `X 1 true ≠ X 1 false` and positive crossing
probability `1 / 2`. -/
theorem exists_martingale_azuma_freedman_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale X ℱ μ ∧ X 1 true ≠ X 1 false ∧
      (∀ i ≤ 1, MemLp (X i) 2 μ) ∧
      (∀ j ∈ Set.Icc 1 1, ∀ᵐ ω ∂μ, |X j ω - X (j - 1) ω| ≤ (1 : ℝ)) ∧
      μ.real {ω | X 0 ω + 1 ≤ X 1 ω} = 1 / 2 ∧
      μ.real {ω | ∃ k ∈ Set.Icc 1 1,
          X 0 ω + 1 ≤ X k ω ∧ cumCondVar X ℱ μ k ω ≤ 1 ∧ maxMartingaleInc X k ω ≤ 1} = 1 / 2 := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hmg : Martingale fairCoinWalk fairCoinFiltration μ := martingale_fairCoinWalk
  have hL2 : ∀ i ≤ 1, MemLp (fairCoinWalk i) 2 μ := fun i _ ↦
    MemLp.of_bound
      ((hmg.stronglyMeasurable i).mono (fairCoinFiltration.le i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b ↦ by cases i <;> cases b <;> simp)
  have hb : ∀ j ∈ Set.Icc 1 1, ∀ᵐ ω ∂μ,
      |fairCoinWalk j ω - fairCoinWalk (j - 1) ω| ≤ (1 : ℝ) := by
    intro j hj; obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    exact Filter.Eventually.of_forall fun b ↦ by cases b <;> simp
  have hμ_true : μ.real {true} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]
  have hset_az : {ω : Bool | fairCoinWalk 0 ω + 1 ≤ fairCoinWalk 1 ω} = {true} := by
    ext b; cases b <;> simp [fairCoinWalk_apply]
  have hcvar1 : ∀ b : Bool, cumCondVar fairCoinWalk fairCoinFiltration μ 1 b = 1 := fun b ↦ by
    rw [cumCondVar_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      fairCoinFiltration_zero, show (fun ω' : Bool ↦ fairCoinWalk 1 ω' - fairCoinWalk 0 ω') =
        fun ω' ↦ if ω' then (1 : ℝ) else -1 by ext ω'; cases ω' <;> simp, condVar_bot']
    simp only [μ, average_eq, probReal_univ, integral_bernoulliMeasure]; norm_num
  have hinc1 : ∀ b : Bool, maxMartingaleInc fairCoinWalk 1 b ≤ 1 := fun b ↦ by
    rw [maxMartingaleInc_le_iff le_rfl]
    intro i hi; obtain rfl : i = 1 := le_antisymm hi.2 hi.1
    cases b <;> simp [fairCoinWalk_apply]
  have hset_fr : {ω : Bool | ∃ k ∈ Set.Icc 1 1, fairCoinWalk 0 ω + 1 ≤ fairCoinWalk k ω ∧
      cumCondVar fairCoinWalk fairCoinFiltration μ k ω ≤ 1 ∧
        maxMartingaleInc fairCoinWalk k ω ≤ 1} = {true} := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hbk, _, _⟩
      obtain rfl : k = 1 := le_antisymm hk2 hk1
      cases b <;> [norm_num [fairCoinWalk_apply] at hbk; rfl]
    · rintro rfl
      exact ⟨1, ⟨le_rfl, le_rfl⟩, by simp [fairCoinWalk_apply], (hcvar1 true).le, hinc1 true⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, hmg,
    by norm_num [fairCoinWalk_apply], hL2, hb, ?_, ?_⟩
  · rw [hset_az, hμ_true]
  · rw [hset_fr, hμ_true]

end Papers.arxiv_2501_06771
