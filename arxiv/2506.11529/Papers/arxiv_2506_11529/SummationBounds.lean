module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Series, Integral Comparison, and Hölder Summation Bounds

Establishes integral comparison bounds for $p$-series, weighted Wiener tail estimates via
Hölder's inequality, finite-sum perturbation bounds for $\ell_p$ sequences ($1 \le p \le \infty$),
and asymptotic balancing estimates for the optimal truncation parameter $N$.

## Main declarations

* `Papers.arxiv_2506_11529.summable_nat_rpow_of_lt_neg_one`: convergence of $\sum k^\alpha$ for
  $\alpha < -1$.
* `Papers.arxiv_2506_11529.sum_Icc_rpow_le_of_lt_neg_one`,
  `Papers.arxiv_2506_11529.tsum_Ioi_nat_rpow_le`: tail $p$-series integral comparison bound
  $\sum_{k=M+1}^\infty k^\alpha \le M^{\alpha+1} / (-(\alpha+1))$ for $\alpha < -1$ and $M \ge 1$.
* `Papers.arxiv_2506_11529.sum_Icc_nat_rpow_le`: partial $p$-series bound
  $\sum_{k=a}^b k^\alpha \le \max\{1, (\alpha+1)^{-1}\} b^{\alpha+1}$ for $\alpha > -1$ and
  $1 \le a \le b$.
* `Papers.arxiv_2506_11529.weightedTailConst`,
  `Papers.arxiv_2506_11529.weighted_tail_sum_le`: weighted Hölder tail bound for
  $1 \le s < \infty$ and $\beta - \mu < 1/s - 1$.
* `Papers.arxiv_2506_11529.pertSumConst`,
  `Papers.arxiv_2506_11529.perturbation_Icc_sum_le`: finite-sum Hölder perturbation bound for
  $1 \le p \le \infty$.
* `Papers.arxiv_2506_11529.optimalTruncation_rpow_balance`: two-term error balancing under
  $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$.
* `Papers.arxiv_2506_11529.card_Icc_asymptotic`: asymptotic cardinality
  $\mathrm{card}([r, N]) \asymp N$ for $N \ge 2r \ge 2$.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 2 (lines 262–359, proofs of
  `\label{lemma_BoundErrHCC}`),
  Section 3 (lines 433–509, proofs of `\label{lemma_BoundErrHC}`), and Section 4 (lines 646–719,
  proofs of
  `\label{lemma_Bound1_L_q}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real ENNReal

namespace Papers.arxiv_2506_11529

/-! ### Integral Comparison Bounds for $p$-Series -/

/-- For $\alpha < -1$, the $p$-series $\sum_{k=0}^\infty k^\alpha$ is summable. -/
theorem summable_nat_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ α) :=
  Real.summable_nat_rpow.mpr hα

/-- Single-step integral comparison $(k : \mathbb{R})^\alpha \le \int_{k-1}^k x^\alpha\, dx$ for
$k \ge 2$ and $\alpha \le 0$. -/
private lemma nat_rpow_le_integral_sub_one {α : ℝ} (hα : α ≤ 0) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ α ≤ ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ((k : ℝ) - 1) (k : ℝ) := by
    rw [Set.uIcc_of_le hle]
    intro h0
    linarith [h0.1]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (k : ℝ) ^ α) MeasureTheory.volume
      ((k : ℝ) - 1) (k : ℝ) := intervalIntegrable_const
  have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ α) MeasureTheory.volume
      ((k : ℝ) - 1) (k : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not_mem)
  have hmono : ∫ _ in ((k : ℝ) - 1)..(k : ℝ), (k : ℝ) ^ α ≤
      ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := by
    refine intervalIntegral.integral_mono_on hle hint_const hint_rpow fun x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 hα
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Finite tail $p$-series bound: for $\alpha < -1$ and $M \ge 1$,
$\sum_{k=M+1}^K k^\alpha \le M^{\alpha+1} / (-(\alpha+1))$. -/
theorem sum_Icc_rpow_le_of_lt_neg_one {α : ℝ} (hα : α < -1) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ α ≤ (M : ℝ) ^ (α + 1) / (-(α + 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg_pos : 0 < -(α + 1) := by linarith
  by_cases hMK : M + 1 ≤ K
  · have hstep : ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ α ≤
        ∑ k ∈ Finset.Icc (M + 1) K, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      exact nat_rpow_le_integral_sub_one (by linarith) hk2
    have hreindex : ∑ k ∈ Finset.Icc (M + 1) K, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α =
        ∑ j ∈ Finset.Ico M K, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have hsucc : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
          congr 1
          omega
        rw [hcast, hsucc]
    have htelescope : ∑ j ∈ Finset.Ico M K, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α =
        ∫ x in (M : ℝ)..(K : ℝ), x ^ α := by
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega) fun j hj ↦ ?_
      rw [Set.mem_Ico] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
      rw [Set.uIcc_of_le hj_le]
      intro h0
      linarith [h0.1]
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (M : ℝ) (K : ℝ) := by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega))]
      intro h0
      linarith [h0.1]
    have hint_eval : ∫ x in (M : ℝ)..(K : ℝ), x ^ α =
        ((K : ℝ) ^ (α + 1) - (M : ℝ) ^ (α + 1)) / (α + 1) :=
      integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)
    have hdiv_eq : ((K : ℝ) ^ (α + 1) - (M : ℝ) ^ (α + 1)) / (α + 1) =
        ((M : ℝ) ^ (α + 1) - (K : ℝ) ^ (α + 1)) / (-(α + 1)) := by
      have ha1 : α + 1 ≠ 0 := by linarith
      have ha2 : -(α + 1) ≠ 0 := by linarith
      field_simp [ha1, ha2]
      ring
    calc ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ α
        ≤ ∑ k ∈ Finset.Icc (M + 1) K, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := hstep
      _ = ∫ x in (M : ℝ)..(K : ℝ), x ^ α := hreindex.trans htelescope
      _ = ((K : ℝ) ^ (α + 1) - (M : ℝ) ^ (α + 1)) / (α + 1) := hint_eval
      _ = ((M : ℝ) ^ (α + 1) - (K : ℝ) ^ (α + 1)) / (-(α + 1)) := hdiv_eq
      _ ≤ (M : ℝ) ^ (α + 1) / (-(α + 1)) := by
          gcongr
          linarith [Real.rpow_nonneg (Nat.cast_nonneg K) (α + 1)]
  · have hemp : Finset.Icc (M + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hM_pos.le _) hneg_pos.le

/-- Infinite tail $p$-series bound: for $\alpha < -1$ and $M \ge 1$,
$\sum_{k=M+1}^\infty k^\alpha \le M^{\alpha+1} / (-(\alpha+1))$. -/
theorem tsum_Ioi_nat_rpow_le {α : ℝ} (hα : α < -1) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, (if M < k then (k : ℝ) ^ α else 0) ≤ (M : ℝ) ^ (α + 1) / (-(α + 1)) := by
  refine Real.tsum_le_of_sum_le (fun k ↦ ?_) (fun u ↦ ?_)
  · split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    · exact le_rfl
  · let K := u.sup id
    have hsub : ∀ k ∈ u,
        (if M < k then (k : ℝ) ^ α else 0) ≤
          if k ∈ Finset.Icc (M + 1) K then (k : ℝ) ^ α else 0 := by
      intro k hk
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        apply h2
        refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
        exact Finset.le_sup (f := id) hk
      · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
      · exact le_rfl
    calc ∑ k ∈ u, (if M < k then (k : ℝ) ^ α else 0)
        ≤ ∑ k ∈ u, (if k ∈ Finset.Icc (M + 1) K then (k : ℝ) ^ α else 0) :=
          Finset.sum_le_sum hsub
      _ = ∑ k ∈ u ∩ Finset.Icc (M + 1) K, (k : ℝ) ^ α := Finset.sum_ite_mem _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ α :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
      _ ≤ (M : ℝ) ^ (α + 1) / (-(α + 1)) := sum_Icc_rpow_le_of_lt_neg_one hα hM K

/-- Partial $p$-series bound: for $\alpha > -1$ and $1 \le a \le b$,
$\sum_{k=a}^b k^\alpha \le \max\{1, (\alpha + 1)^{-1}\} b^{\alpha+1}$. -/
theorem sum_Icc_nat_rpow_le {α : ℝ} (hα : -1 < α) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤ max 1 (1 / (α + 1)) * (b : ℝ) ^ (α + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_rpow_nonneg : 0 ≤ (b : ℝ) ^ (α + 1) := Real.rpow_nonneg hb_pos.le _
  by_cases hα0 : 0 ≤ α
  · have hterm : ∀ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤ (b : ℝ) ^ α := by
      intro k hk
      have hkb : (k : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      exact Real.rpow_le_rpow (Nat.cast_nonneg k) hkb hα0
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ (b : ℝ) := by
      rw [Nat.card_Icc]
      exact Nat.cast_le.mpr (by omega)
    calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α
        ≤ ∑ _ ∈ Finset.Icc a b, (b : ℝ) ^ α := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a b).card : ℝ) * (b : ℝ) ^ α := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (b : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hb_pos.le _)
      _ = (b : ℝ) ^ (α + 1) := by
          rw [Real.rpow_add_one hb_pos.ne', mul_comm]
      _ = 1 * (b : ℝ) ^ (α + 1) := (one_mul _).symm
      _ ≤ max 1 (1 / (α + 1)) * (b : ℝ) ^ (α + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hb_rpow_nonneg
  · push Not at hα0
    have hstep : ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤
        ∑ k ∈ Finset.Icc a b, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        linarith
      have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
      have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (k : ℝ) ^ α) MeasureTheory.volume
          ((k : ℝ) - 1) (k : ℝ) := intervalIntegrable_const
      have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ α) MeasureTheory.volume
          ((k : ℝ) - 1) (k : ℝ) := intervalIntegral.intervalIntegrable_rpow' hα
      have hmono : ∫ _ in ((k : ℝ) - 1)..(k : ℝ), (k : ℝ) ^ α ≤
          ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hle hint_const hint_rpow fun x hx ↦ ?_
        have hx_pos : 0 < x := lt_of_le_of_lt hk_nonneg hx.1
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le hα0.le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hreindex : ∑ k ∈ Finset.Icc a b, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α =
        ∑ j ∈ Finset.Ico (a - 1) b, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have hsucc : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
          congr 1
          omega
        rw [hcast, hsucc]
    have htelescope : ∑ j ∈ Finset.Ico (a - 1) b, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α =
        ∫ x in ((a - 1 : ℕ) : ℝ)..(b : ℝ), x ^ α :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega) fun _ _ ↦
        intervalIntegral.intervalIntegrable_rpow' hα
    have hint_eval : ∫ x in ((a - 1 : ℕ) : ℝ)..(b : ℝ), x ^ α =
        ((b : ℝ) ^ (α + 1) - ((a - 1 : ℕ) : ℝ) ^ (α + 1)) / (α + 1) :=
      integral_rpow (Or.inl hα)
    have hα1_pos : 0 < α + 1 := by linarith
    calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α
        ≤ ∑ k ∈ Finset.Icc a b, ∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ α := hstep
      _ = ∫ x in ((a - 1 : ℕ) : ℝ)..(b : ℝ), x ^ α := hreindex.trans htelescope
      _ = ((b : ℝ) ^ (α + 1) - ((a - 1 : ℕ) : ℝ) ^ (α + 1)) / (α + 1) := hint_eval
      _ ≤ (b : ℝ) ^ (α + 1) / (α + 1) := by
          gcongr
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (a - 1)) (α + 1)]
      _ = (1 / (α + 1)) * (b : ℝ) ^ (α + 1) := by ring
      _ ≤ max 1 (1 / (α + 1)) * (b : ℝ) ^ (α + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hb_rpow_nonneg

/-! ### Weighted Hölder Tail Bound ($1 \le s < \infty$) -/

/-- Explicit constant in the weighted Wiener Hölder tail bound for $1 \le s < \infty$ and
$\beta - \mu < 1/s - 1$. -/
@[expose] def weightedTailConst (s μ β : ℝ) : ℝ :=
  if s = 1 then 1 else ((-(β - μ) * (s / (s - 1)) - 1)⁻¹) ^ ((s - 1) / s)

/-- Definitional unfolding of `weightedTailConst`. -/
lemma weightedTailConst_def (s μ β : ℝ) :
    weightedTailConst s μ β =
      if s = 1 then 1 else ((-(β - μ) * (s / (s - 1)) - 1)⁻¹) ^ ((s - 1) / s) := rfl

/-- At $s = 1$, `weightedTailConst 1 μ β = 1`. -/
@[simp, grind =]
theorem weightedTailConst_one (μ β : ℝ) : weightedTailConst 1 μ β = 1 := by
  simp [weightedTailConst_def]

/-- For $1 < s$, `weightedTailConst` unfolds to the conjugate-exponent integral constant. -/
@[simp]
theorem weightedTailConst_of_one_lt {s : ℝ} (hs : 1 < s) (μ β : ℝ) :
    weightedTailConst s μ β = ((-(β - μ) * (s / (s - 1)) - 1)⁻¹) ^ ((s - 1) / s) := by
  rw [weightedTailConst_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne'

/-- Positivity of `weightedTailConst` when $1 \le s$ and $\beta - \mu < 1/s - 1$. -/
theorem weightedTailConst_pos {s μ β : ℝ} (hs : 1 ≤ s) (hβ : β - μ < 1 / s - 1) :
    0 < weightedTailConst s μ β := by
  by_cases hs1 : s = 1
  · simp [hs1]
  · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s - 1 := by linarith
    have hq_pos : 0 < s / (s - 1) := div_pos hs_pos hs1_pos
    have hprod : (β - μ) * (s / (s - 1)) < -1 := by
      have h1 : (β - μ) * (s / (s - 1)) < (1 / s - 1) * (s / (s - 1)) :=
        mul_lt_mul_of_pos_right hβ hq_pos
      have h2 : (1 / s - 1) * (s / (s - 1)) = -1 := by
        field_simp [hs_pos.ne', hs1_pos.ne']
        ring
      linarith
    rw [weightedTailConst_of_one_lt hs_gt]
    exact Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _

/-- Factorization of $k^\beta |x_k|$ into the weighted Wiener term and $k^{\beta - \mu}$ for
$k \ge 1$ and $s > 0$. -/
private lemma rpow_mul_abs_eq_wiener_factor {s μ β : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k)
    (y : ℝ) :
    (k : ℝ) ^ β * |y| =
      ((wienerWeight s μ k * |y| ^ s) ^ (1 / s)) * (k : ℝ) ^ (β - μ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmax : max (1 : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (Nat.one_le_cast.mpr hk)
  rw [wienerWeight_def, hmax,
    Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg (abs_nonneg y) _),
    ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul (abs_nonneg y)]
  have h1 : s * μ * (1 / s) = μ := by field_simp [hs.ne']
  have h2 : s * (1 / s) = 1 := by field_simp [hs.ne']
  rw [h1, h2, Real.rpow_one, mul_right_comm, ← Real.rpow_add hk_pos]
  congr 2
  ring

/-- Partial-sum weighted Hölder tail estimate for $1 \le s < \infty$ and
$\beta - \mu < 1/s - 1$. -/
private lemma sum_Icc_weighted_tail_le {s μ β : ℝ} (hs : 1 ≤ s) (hβ : β - μ < 1 / s - 1)
    {x : ℕ → ℝ} (hx : Summable (fun k : ℕ ↦ wienerWeight s μ k * |x k| ^ s))
    {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k| ≤
      weightedTailConst s μ β *
        (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
        (M : ℝ) ^ (β - μ + 1 - 1 / s) := by
  have hs_pos : 0 < s := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hwiener_nonneg : ∀ k : ℕ, 0 ≤ wienerWeight s μ k * |x k| ^ s := fun k ↦
    mul_nonneg (wienerWeight_pos s μ k).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_part_le : ∑ k ∈ Finset.Icc (M + 1) K, wienerWeight s μ k * |x k| ^ s ≤
      ∑' k : ℕ, wienerWeight s μ k * |x k| ^ s :=
    hx.sum_le_tsum (Finset.Icc (M + 1) K) fun k _ ↦ hwiener_nonneg k
  by_cases hs1 : s = 1
  · subst hs1
    rw [weightedTailConst_one, one_mul]
    have hβ0 : β - μ ≤ 0 := by linarith
    have hexp : β - μ + 1 - 1 / (1 : ℝ) = β - μ := by ring
    rw [hexp, div_one, Real.rpow_one]
    have hterm : ∀ k ∈ Finset.Icc (M + 1) K,
        (k : ℝ) ^ β * |x k| ≤
          (M : ℝ) ^ (β - μ) * (wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) := by
      intro k hk
      have hkM : M + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hle_M : (k : ℝ) ^ (β - μ) ≤ (M : ℝ) ^ (β - μ) :=
        Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr (by omega)) hβ0
      calc (k : ℝ) ^ β * |x k|
          = ((wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) * (k : ℝ) ^ (β - μ) :=
            rpow_mul_abs_eq_wiener_factor zero_lt_one hk1 (x k)
        _ = (k : ℝ) ^ (β - μ) * (wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) := by
            rw [div_one, Real.rpow_one, mul_comm]
        _ ≤ (M : ℝ) ^ (β - μ) * (wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_M (hwiener_nonneg k)
    calc ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k|
        ≤ ∑ k ∈ Finset.Icc (M + 1) K,
            (M : ℝ) ^ (β - μ) * (wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (M : ℝ) ^ (β - μ) *
            ∑ k ∈ Finset.Icc (M + 1) K, wienerWeight 1 μ k * |x k| ^ (1 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) ^ (β - μ) * ∑' k : ℕ, wienerWeight 1 μ k * |x k| ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_part_le (Real.rpow_nonneg hM_pos.le _)
      _ = (∑' k : ℕ, wienerWeight 1 μ k * |x k| ^ (1 : ℝ)) * (M : ℝ) ^ (β - μ) :=
          mul_comm _ _
  · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have hs1_pos : 0 < s - 1 := by linarith
    set s' : ℝ := s / (s - 1)
    have hs'_pos : 0 < s' := div_pos hs_pos hs1_pos
    have hconj : Real.HolderConjugate s s' :=
      (Real.holderConjugate_iff_eq_conjExponent hs_gt).mpr rfl
    have hα'_lt : (β - μ) * s' < -1 := by
      have h1 : (β - μ) * s' < (1 / s - 1) * s' := mul_lt_mul_of_pos_right hβ hs'_pos
      have h2 : (1 / s - 1) * s' = -1 := by
        dsimp [s']
        field_simp [hs_pos.ne', hs1_pos.ne']
        ring
      linarith
    have hfactor : ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k| =
        ∑ k ∈ Finset.Icc (M + 1) K,
          ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) * (k : ℝ) ^ (β - μ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      exact rpow_mul_abs_eq_wiener_factor hs_pos hk1 (x k)
    have hholder : ∑ k ∈ Finset.Icc (M + 1) K,
          ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) * (k : ℝ) ^ (β - μ) ≤
        (∑ k ∈ Finset.Icc (M + 1) K, ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) ^ s) ^ (1 / s) *
          (∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s') ^ (1 / s') :=
      Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc (M + 1) K) hconj
        (fun k _ ↦ Real.rpow_nonneg (hwiener_nonneg k) _)
        (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
    have hfirst_simp :
        (∑ k ∈ Finset.Icc (M + 1) K, ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) ^ s) ^ (1 / s) ≤
          (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) := by
      have heq : ∑ k ∈ Finset.Icc (M + 1) K, ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) ^ s =
          ∑ k ∈ Finset.Icc (M + 1) K, wienerWeight s μ k * |x k| ^ s := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.rpow_mul (hwiener_nonneg k), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ ↦ hwiener_nonneg k) hsum_part_le (by positivity)
    have hsecond_simp :
        (∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s') ^ (1 / s') ≤
          weightedTailConst s μ β * (M : ℝ) ^ (β - μ + 1 - 1 / s) := by
      have heq : ∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s' =
          ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ ((β - μ) * s') := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.rpow_mul (Nat.cast_nonneg k)]
      rw [heq]
      have htail := sum_Icc_rpow_le_of_lt_neg_one hα'_lt hM K
      have hrpow : (∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ ((β - μ) * s')) ^ (1 / s') ≤
          ((M : ℝ) ^ ((β - μ) * s' + 1) / (-((β - μ) * s' + 1))) ^ (1 / s') :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) htail (by positivity)
      refine hrpow.trans_eq ?_
      rw [div_eq_mul_inv, mul_comm,
        Real.mul_rpow (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hM_pos.le _),
        ← Real.rpow_mul hM_pos.le, weightedTailConst_of_one_lt hs_gt]
      have h1s' : 1 / s' = (s - 1) / s := by
        dsimp [s']
        field_simp [hs_pos.ne', hs1_pos.ne']
      have hneg_eq : -((β - μ) * s' + 1) = -(β - μ) * (s / (s - 1)) - 1 := by
        dsimp [s']
        ring
      have hexp_eq : ((β - μ) * s' + 1) * (1 / s') = β - μ + 1 - 1 / s := by
        rw [h1s']
        dsimp [s']
        field_simp [hs_pos.ne', hs1_pos.ne']
        ring
      rw [hneg_eq, hexp_eq, h1s']
    have hnonneg2 : 0 ≤ (∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s') ^ (1 / s') :=
      Real.rpow_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) _)
        _
    have hnonneg1 : 0 ≤ (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) :=
      Real.rpow_nonneg (tsum_nonneg hwiener_nonneg) _
    have hprod_le :
        (∑ k ∈ Finset.Icc (M + 1) K, ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) ^ s) ^ (1 / s) *
          (∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s') ^ (1 / s') ≤
        (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
          (weightedTailConst s μ β * (M : ℝ) ^ (β - μ + 1 - 1 / s)) :=
      mul_le_mul hfirst_simp hsecond_simp hnonneg2 hnonneg1
    calc ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k|
        = ∑ k ∈ Finset.Icc (M + 1) K,
            ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) * (k : ℝ) ^ (β - μ) := hfactor
      _ ≤ (∑ k ∈ Finset.Icc (M + 1) K, ((wienerWeight s μ k * |x k| ^ s) ^ (1 / s)) ^ s) ^ (1 / s) *
            (∑ k ∈ Finset.Icc (M + 1) K, ((k : ℝ) ^ (β - μ)) ^ s') ^ (1 / s') := hholder
      _ ≤ (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
            (weightedTailConst s μ β * (M : ℝ) ^ (β - μ + 1 - 1 / s)) := hprod_le
      _ = weightedTailConst s μ β *
            (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
            (M : ℝ) ^ (β - μ + 1 - 1 / s) := by ring

/-- Weighted Hölder tail bound for $1 \le s < \infty$ and $\beta - \mu < 1/s - 1$:
both summability and the explicit tail bound
$\sum_{k=M+1}^\infty k^\beta |x_k| \le
C(s, \mu, \beta) (\sum_{k=0}^\infty \max\{1, k\}^{s\mu} |x_k|^s)^{1/s} M^{\beta - \mu + 1 - 1/s}$
for any $M \ge 1$. -/
theorem weighted_tail_sum_le {s μ β : ℝ} (hs : 1 ≤ s) (hβ : β - μ < 1 / s - 1)
    {x : ℕ → ℝ} (hx : Summable (fun k : ℕ ↦ wienerWeight s μ k * |x k| ^ s))
    {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ (if M < k then (k : ℝ) ^ β * |x k| else 0)) ∧
      ∑' k : ℕ, (if M < k then (k : ℝ) ^ β * |x k| else 0) ≤
        weightedTailConst s μ β *
          (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
          (M : ℝ) ^ (β - μ + 1 - 1 / s) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (if M < k then (k : ℝ) ^ β * |x k| else 0) := by
    intro k
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _)
    · exact le_rfl
  have hfin : ∀ u : Finset ℕ,
      ∑ k ∈ u, (if M < k then (k : ℝ) ^ β * |x k| else 0) ≤
        weightedTailConst s μ β *
          (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
          (M : ℝ) ^ (β - μ + 1 - 1 / s) := by
    intro u
    let K := u.sup id
    have hsub : ∀ k ∈ u,
        (if M < k then (k : ℝ) ^ β * |x k| else 0) ≤
          if k ∈ Finset.Icc (M + 1) K then (k : ℝ) ^ β * |x k| else 0 := by
      intro k hk
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        apply h2
        refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
        exact Finset.le_sup (f := id) hk
      · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _)
      · exact le_rfl
    calc ∑ k ∈ u, (if M < k then (k : ℝ) ^ β * |x k| else 0)
        ≤ ∑ k ∈ u, (if k ∈ Finset.Icc (M + 1) K then (k : ℝ) ^ β * |x k| else 0) :=
          Finset.sum_le_sum hsub
      _ = ∑ k ∈ u ∩ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k| := Finset.sum_ite_mem _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (M + 1) K, (k : ℝ) ^ β * |x k| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _)
      _ ≤ weightedTailConst s μ β *
            (∑' k : ℕ, wienerWeight s μ k * |x k| ^ s) ^ (1 / s) *
            (M : ℝ) ^ (β - μ + 1 - 1 / s) := sum_Icc_weighted_tail_le hs hβ hx hM K
  exact ⟨summable_of_sum_le hnonneg hfin, Real.tsum_le_of_sum_le hnonneg hfin⟩

/-! ### Perturbation Hölder Finite-Sum Bound ($1 \le p \le \infty$) -/

/-- Explicit constant in the finite-sum $\ell_p$ perturbation bound for $1 \le p \le \infty$ and
$\gamma \ge 0$. -/
@[expose] def pertSumConst (p : ℝ≥0∞) (γ : ℝ) : ℝ :=
  if p = 1 then 1
  else if p = ⊤ then max 1 (1 / (γ + 1))
  else (max 1 (1 / (γ * (p.toReal / (p.toReal - 1)) + 1))) ^ ((p.toReal - 1) / p.toReal)

/-- Definitional unfolding of `pertSumConst`. -/
lemma pertSumConst_def (p : ℝ≥0∞) (γ : ℝ) :
    pertSumConst p γ =
      if p = 1 then 1
      else if p = ⊤ then max 1 (1 / (γ + 1))
      else (max 1 (1 / (γ * (p.toReal / (p.toReal - 1)) + 1))) ^ ((p.toReal - 1) / p.toReal) := rfl

/-- At $p = 1$, `pertSumConst 1 γ = 1`. -/
@[simp, grind =]
theorem pertSumConst_one (γ : ℝ) : pertSumConst 1 γ = 1 := by
  simp [pertSumConst_def]

/-- At $p = \infty$, `pertSumConst ⊤ γ = max 1 (1 / (γ + 1))`. -/
@[simp, grind =]
theorem pertSumConst_top (γ : ℝ) : pertSumConst ⊤ γ = max 1 (1 / (γ + 1)) := by
  simp [pertSumConst_def]

/-- For finite $1 < p < \infty$, `pertSumConst` unfolds to the conjugate-exponent constant. -/
@[simp]
theorem pertSumConst_of_one_lt_of_ne_top {p : ℝ≥0∞} (hp1 : p ≠ 1) (hptop : p ≠ ⊤) (γ : ℝ) :
    pertSumConst p γ =
      (max 1 (1 / (γ * (p.toReal / (p.toReal - 1)) + 1))) ^ ((p.toReal - 1) / p.toReal) := by
  rw [pertSumConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hptop]

/-- Positivity of `pertSumConst` for all $p \in [0, \infty]$ and $\gamma \in \mathbb{R}$. -/
theorem pertSumConst_pos (p : ℝ≥0∞) (γ : ℝ) : 0 < pertSumConst p γ := by
  by_cases hp1 : p = 1
  · simp [hp1]
  · by_cases hptop : p = ⊤
    · rw [hptop, pertSumConst_top]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · rw [pertSumConst_of_one_lt_of_ne_top hp1 hptop]
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

/-- Finite-sum perturbation bound for $1 \le p \le \infty$, $\gamma \ge 0$, and $1 \le a \le b$:
$\sum_{k=a}^b k^\gamma |\langle f, \varphi_k \rangle - c_k| \le
C(p, \gamma)\, \delta\, b^{\gamma + 1 - 1/p}$. -/
theorem perturbation_Icc_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 ≤ γ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : ℝ → ℝ} {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff) :
    ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k| ≤
      pertSumConst p γ * δ * (b : ℝ) ^ (γ + 1 - invExp p) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    rw [pertSumConst_one, one_mul, invExp_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one,
      div_one, add_sub_cancel_right]
    have hterm : ∀ k ∈ Finset.Icc a b,
        (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k| ≤
          (b : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k| := by
      intro k hk
      have hkb : (k : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg k) hkb hγ) (abs_nonneg _)
    have hsum_ξ : ∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| ≤ δ := by
      have h := rpow_sum_abs_coeff_sub_le_of_perturbationBound le_rfl ENNReal.one_ne_top
        hpert (Finset.Icc a b)
      simpa using h
    calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k|
        ≤ ∑ k ∈ Finset.Icc a b, (b : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k| :=
          Finset.sum_le_sum hterm
      _ = (b : ℝ) ^ γ * ∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (b : ℝ) ^ γ * δ :=
          mul_le_mul_of_nonneg_left hsum_ξ (Real.rpow_nonneg hb_pos.le _)
      _ = δ * (b : ℝ) ^ γ := mul_comm _ _
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [pertSumConst_top, invExp_top, sub_zero]
      have hp0 : (⊤ : ℝ≥0∞) ≠ 0 := ENNReal.top_ne_zero
      have hterm : ∀ k ∈ Finset.Icc a b,
          (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k| ≤ (k : ℝ) ^ γ * δ := by
        intro k _
        exact mul_le_mul_of_nonneg_left
          (abs_coeff_sub_le_of_perturbationBound hp0 hpert k)
          (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k|
          ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ * δ := Finset.sum_le_sum hterm
        _ = δ * ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ δ * (max 1 (1 / (γ + 1)) * (b : ℝ) ^ (γ + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_nat_rpow_le (by linarith) ha hab) hδ
        _ = max 1 (1 / (γ + 1)) * δ * (b : ℝ) ^ (γ + 1) := by ring
    · have hp_gt : (1 : ℝ) < p.toReal := by
        have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
        refine lt_of_le_of_ne h1 fun h ↦ hp1 ?_
        exact (ENNReal.toReal_eq_one_iff p).mp h.symm
      have hp_pos : 0 < p.toReal := by linarith
      have hp1_pos : 0 < p.toReal - 1 := by linarith
      set q' : ℝ := p.toReal / (p.toReal - 1)
      have hq'_pos : 0 < q' := div_pos hp_pos hp1_pos
      have hconj : Real.HolderConjugate p.toReal q' :=
        (Real.holderConjugate_iff_eq_conjExponent hp_gt).mpr rfl
      have hholder : ∑ k ∈ Finset.Icc a b,
            |fourierLegendreCoeff f k - fDeltaCoeff k| * (k : ℝ) ^ γ ≤
          (∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^
              (1 / p.toReal) *
            (∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q') ^ (1 / q') :=
        Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc a b) hconj
          (fun k _ ↦ abs_nonneg _)
          (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
      have hfirst : (∑ k ∈ Finset.Icc a b,
            |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^ (1 / p.toReal) ≤ δ :=
        rpow_sum_abs_coeff_sub_le_of_perturbationBound hp hptop hpert (Finset.Icc a b)
      have hsecond : (∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q') ^ (1 / q') ≤
          pertSumConst p γ * (b : ℝ) ^ (γ + 1 - invExp p) := by
        have heq : ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q' =
            ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (γ * q') := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Real.rpow_mul (Nat.cast_nonneg k)]
        rw [heq]
        have hγq'_nonneg : 0 ≤ γ * q' := mul_nonneg hγ hq'_pos.le
        have hsum : ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (γ * q') ≤
            max 1 (1 / (γ * q' + 1)) * (b : ℝ) ^ (γ * q' + 1) :=
          sum_Icc_nat_rpow_le (by linarith) ha hab
        have hrpow : (∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (γ * q')) ^ (1 / q') ≤
            (max 1 (1 / (γ * q' + 1)) * (b : ℝ) ^ (γ * q' + 1)) ^ (1 / q') :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
            hsum (by positivity)
        refine hrpow.trans_eq ?_
        rw [Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hb_pos.le _),
          ← Real.rpow_mul hb_pos.le, pertSumConst_of_one_lt_of_ne_top hp1 hptop,
          invExp_of_ne_top hptop]
        have h1q' : 1 / q' = (p.toReal - 1) / p.toReal := by
          dsimp [q']
          field_simp [hp_pos.ne', hp1_pos.ne']
        have hexp_eq : (γ * q' + 1) * (1 / q') = γ + 1 - 1 / p.toReal := by
          rw [h1q']
          dsimp [q']
          field_simp [hp_pos.ne', hp1_pos.ne']
          ring
        rw [hexp_eq, h1q']
      have hnonneg2 : 0 ≤ (∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q') ^ (1 / q') :=
        Real.rpow_nonneg
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) _)
          _
      have hprod_le :
          (∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^
              (1 / p.toReal) *
            (∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q') ^ (1 / q') ≤
          δ * (pertSumConst p γ * (b : ℝ) ^ (γ + 1 - invExp p)) :=
        mul_le_mul hfirst hsecond hnonneg2 hδ
      calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ γ * |fourierLegendreCoeff f k - fDeltaCoeff k|
          = ∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| * (k : ℝ) ^ γ := by
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ ≤ (∑ k ∈ Finset.Icc a b, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^
                (1 / p.toReal) *
              (∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ γ) ^ q') ^ (1 / q') := hholder
        _ ≤ δ * (pertSumConst p γ * (b : ℝ) ^ (γ + 1 - invExp p)) := hprod_le
        _ = pertSumConst p γ * δ * (b : ℝ) ^ (γ + 1 - invExp p) := by ring

/-! ### Optimal Truncation Parameter Balance & Index Cardinality -/

/-- Optimal truncation parameter balancing: for $0 < \delta < 1$ and
$N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ (with $c_1, c_2$), we have $N \ge 1$ and
$N^{-\mu + \alpha - 1/s} + \delta N^{\alpha - 1/p} \le
(c_1^{-\mu + \alpha - 1/s} + c_2^{\alpha - 1/p})
\delta^{(\mu - \alpha + 1/s)/(\mu - 1/p + 1/s)}$. -/
theorem optimalTruncation_rpow_balance {δ s μ α c₁ c₂ : ℝ} {p : ℝ≥0∞} {N : ℕ}
    (hδ0 : 0 < δ) (hdenom : 0 < μ - invExp p + 1 / s)
    (hα₁ : -μ + α - 1 / s ≤ 0) (hα₂ : 0 ≤ α - invExp p)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    1 ≤ N ∧
      (N : ℝ) ^ (-μ + α - 1 / s) + δ * (N : ℝ) ^ (α - invExp p) ≤
        (c₁ ^ (-μ + α - 1 / s) + c₂ ^ (α - invExp p)) *
          δ ^ ((μ - α + 1 / s) / (μ - invExp p + 1 / s)) := by
  rw [asymptoticEquiv_iff] at hN
  obtain ⟨hc₁, hc₁c₂, hlow, hhigh⟩ := hN
  set D : ℝ := μ - invExp p + 1 / s
  set B : ℝ := δ ^ (-(1 / D))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hδ0 _
  have hc₁B_pos : 0 < c₁ * B := mul_pos hc₁ hB_pos
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁c₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hc₁B_pos hlow
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hN_pos.ne')
  have hterm1 : (N : ℝ) ^ (-μ + α - 1 / s) ≤
      c₁ ^ (-μ + α - 1 / s) * δ ^ ((μ - α + 1 / s) / D) := by
    calc (N : ℝ) ^ (-μ + α - 1 / s)
        ≤ (c₁ * B) ^ (-μ + α - 1 / s) := Real.rpow_le_rpow_of_nonpos hc₁B_pos hlow hα₁
      _ = c₁ ^ (-μ + α - 1 / s) * B ^ (-μ + α - 1 / s) :=
          Real.mul_rpow hc₁.le hB_pos.le
      _ = c₁ ^ (-μ + α - 1 / s) * δ ^ ((μ - α + 1 / s) / D) := by
          congr 1
          dsimp [B]
          rw [← Real.rpow_mul hδ0.le]
          congr 1
          ring
  have hterm2 : δ * (N : ℝ) ^ (α - invExp p) ≤
      c₂ ^ (α - invExp p) * δ ^ ((μ - α + 1 / s) / D) := by
    calc δ * (N : ℝ) ^ (α - invExp p)
        ≤ δ * (c₂ * B) ^ (α - invExp p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hhigh hα₂) hδ0.le
      _ = c₂ ^ (α - invExp p) * (δ * B ^ (α - invExp p)) := by
          rw [Real.mul_rpow hc₂_pos.le hB_pos.le]
          ring
      _ = c₂ ^ (α - invExp p) * δ ^ ((μ - α + 1 / s) / D) := by
          congr 1
          calc δ * B ^ (α - invExp p)
              = δ ^ (1 : ℝ) * δ ^ (-(1 / D) * (α - invExp p)) := by
                  dsimp [B]
                  rw [Real.rpow_one, ← Real.rpow_mul hδ0.le]
            _ = δ ^ (1 + -(1 / D) * (α - invExp p)) := (Real.rpow_add hδ0 _ _).symm
            _ = δ ^ ((μ - α + 1 / s) / D) := by
                  congr 1
                  have hdiv : 1 + -(1 / D) * (α - invExp p) = (D - (α - invExp p)) / D := by
                    field_simp [hdenom.ne']
                    ring
                  rw [hdiv]
                  dsimp [D]
                  ring
  refine ⟨hN1, ?_⟩
  calc (N : ℝ) ^ (-μ + α - 1 / s) + δ * (N : ℝ) ^ (α - invExp p)
      ≤ c₁ ^ (-μ + α - 1 / s) * δ ^ ((μ - α + 1 / s) / D) +
          c₂ ^ (α - invExp p) * δ ^ ((μ - α + 1 / s) / D) := add_le_add hterm1 hterm2
    _ = (c₁ ^ (-μ + α - 1 / s) + c₂ ^ (α - invExp p)) *
          δ ^ ((μ - α + 1 / s) / (μ - invExp p + 1 / s)) := by
        dsimp [D]
        ring

/-- Asymptotic cardinality of the active index interval $[r, N]$: for $1 \le r$ and $2r \le N$,
$\mathrm{card}([r, N]) \asymp N$ with constants $1/2$ and $1$. -/
theorem card_Icc_asymptotic {r N : ℕ} (hr : 1 ≤ r) (hN : 2 * r ≤ N) :
    AsymptoticEquiv (((Finset.Icc r N).card : ℕ) : ℝ) (N : ℝ) (1 / 2) 1 := by
  rw [asymptoticEquiv_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Nat.card_Icc]
    have h1 : N ≤ 2 * (N + 1 - r) := by omega
    have h2 : (N : ℝ) ≤ 2 * ((N + 1 - r : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  · rw [Nat.card_Icc, one_mul]
    exact Nat.cast_le.mpr (by omega)

end Papers.arxiv_2506_11529
