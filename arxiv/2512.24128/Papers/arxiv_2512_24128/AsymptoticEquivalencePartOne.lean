module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.BahadurRepresentation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance

/-!
# Probability-Convergence Calculus and Lemma 2.1, Part 1 (`arXiv:2512.24128v1`)

Formalizes `o_{\mathbb{P}}(1)` and `O_{\mathbb{P}}(1)` calculus helpers together with Part 1 of
Lemma 2.1 (`\label{lem:asy_equiv}`, `main.tex`, lines 294–370) of
Bruno Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
parameter* (`arXiv:2512.24128v1`), under standard Lean axioms:

* `tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_centered`:
  `‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` unconditionally
  along any triangular array `s_n → s_0 > 1`.
* `tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_tendsto_sqrt_mul_sq` &
  `tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_fixed_center_iff`:
  `‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s_0)‖_{L^2_w} = o_{\mathbb{P}}(1)` holds under (and,
  for any a.e. positive weight `w`, if and only if) `√n (s_n - s_0)^2 → 0`.
* `lemma_asy_equiv_partOne_fixed_center_counterexample`: explicit slow-drift triangular-array
  counterexample `s_n = 4 + (n + 1)^(-1/5) → 4` (`w = 1`) under which
  `‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; 4)‖_{L^2_w} → +∞` in probability
  (`README.md#formalization-notes`, §3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Probability-Convergence (`o_P(1)` and `O_P(1)`) Calculus Helpers -/

section ProbCalculus

/-- If `h_n ≤ f_n + g_n` eventually and `f_n = o_P(1)`, `g_n = o_P(1)`, then `h_n = o_P(1)`. -/
lemma tendsto_prob_add_of_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} (f g h : (n : ℕ) → Ω n → ℝ)
    (hf : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤ f n ω}) atTop (𝓝 0))
    (hg : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤ g n ω}) atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ ω, h n ω ≤ f n ω + g n ω) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤ h n ω}) atTop (𝓝 0) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ (P n) {ω | ε / 2 ≤ f n ω} + (P n) {ω | ε / 2 ≤ g n ω})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with n hn
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  linarith [hn ω, hlt.1, hlt.2]

/-- A deterministic sequence converging below every `δ > 0` converges to `0` in probability. -/
lemma tendsto_prob_of_eventually_lt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} (f : (n : ℕ) → Ω n → ℝ)
    (hlt : ∀ δ > 0, ∀ᶠ n in atTop, ∀ ω, f n ω < δ) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤ f n ω}) atTop (𝓝 0) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hlt δ hδ] with n hn
  have hemp : {ω : Ω n | δ ≤ f n ω} = ∅ := by ext ω; simp [not_le.mpr (hn ω)]
  simp [hemp]

/-- Product of an `o_P(1)` nonnegative sequence and an `O_P(1)` nonnegative sequence is `o_P(1)`. -/
lemma tendsto_prob_mul_of_tendsto_zero_of_bounded {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (f g : (n : ℕ) → Ω n → ℝ)
    (hf_nn : ∀ n ω, 0 ≤ f n ω) (hg_nn : ∀ n ω, 0 ≤ g n ω)
    (hf : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤ f n ω}) atTop (𝓝 0))
    (hg : ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M ≤ g n ω} ≤ η) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤ f n ω * g n ω}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  let r' : ℝ := if r = ⊤ then 1 else min r.toReal 1
  have hr' : 0 < r' := by
    dsimp [r']; split_ifs with h
    · exact zero_lt_one
    · exact lt_min (ENNReal.toReal_pos hr.ne' h) zero_lt_one
  let η : ℝ := r' / 2
  have hη : 0 < η := half_pos hr'
  obtain ⟨M, hM, hM_ev⟩ := hg η hη
  have hf_ev := (hf (ε / M) (div_pos hε hM)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [hM_ev, hf_ev] with n hnM hnf
  have hsub : {ω | ε ≤ f n ω * g n ω} ⊆ {ω | ε / M ≤ f n ω} ∪ {ω | M ≤ g n ω} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hprod : f n ω * g n ω < (ε / M) * M := mul_lt_mul'' hlt.1 hlt.2 (hf_nn n ω) (hg_nn n ω)
    rw [div_mul_cancel₀ _ hM.ne'] at hprod; linarith
  have hm1 : (P n) {ω | M ≤ g n ω} ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]; exact ENNReal.ofReal_le_ofReal hnM
  have h2η : ENNReal.ofReal η + ENNReal.ofReal η ≤ r := by
    rw [← ENNReal.ofReal_add hη.le hη.le, add_halves]
    dsimp [r']; split_ifs with h
    · subst h; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal h)
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hnf.le hm1))).trans h2η

/-- If `|f_n - g_n| = o_P(1)` and `|g_n| = O_P(1)`, then `|f_n| = O_P(1)`. -/
lemma bounded_prob_of_tendsto_zero_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {f g : (n : ℕ) → Ω n → ℝ}
    (hdiff : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤ |f n ω - g n ω|}) atTop (𝓝 0))
    (hg : ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M ≤ |g n ω|} ≤ η) :
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M ≤ |f n ω|} ≤ η := by
  intro η hη
  obtain ⟨M₁, hM₁, hM₁_ev⟩ := hg (η / 2) (half_pos hη)
  refine ⟨M₁ + 1, by linarith, ?_⟩
  have hd_ev := (hdiff 1 zero_lt_one).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))
  filter_upwards [hM₁_ev, hd_ev] with n hn1 hnd
  have hsub : {ω | M₁ + 1 ≤ |f n ω|} ⊆ {ω | 1 ≤ |f n ω - g n ω|} ∪ {ω | M₁ ≤ |g n ω|} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have htri : |f n ω| ≤ |f n ω - g n ω| + |g n ω| := by
      simpa using abs_add_le (f n ω - g n ω) (g n ω)
    linarith [hlt.1, hlt.2]
  have hm1 : (P n).real {ω | 1 ≤ |f n ω - g n ω|} ≤ η / 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (half_pos hη).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hnd.le
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Multiplying an `O_P(1)` sequence by an eventually bounded deterministic sequence preserves
`O_P(1)`. -/
lemma bounded_prob_const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {c : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hc : ∀ᶠ n in atTop, |c n| ≤ C)
    {g : (n : ℕ) → Ω n → ℝ}
    (hg : ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M ≤ |g n ω|} ≤ η) :
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M ≤ |c n * g n ω|} ≤ η := by
  intro η hη
  obtain ⟨M₁, hM₁, hM₁_ev⟩ := hg η hη
  refine ⟨C * M₁, mul_pos hC hM₁, ?_⟩
  filter_upwards [hc, hM₁_ev] with n hcn hgn
  refine (measureReal_mono fun ω hω ↦ ?_).trans hgn
  simp only [Set.mem_ofPred_eq, abs_mul] at hω ⊢
  by_contra! hlt
  have h1 : C * |g n ω| < C * M₁ := mul_lt_mul_of_pos_left hlt hC
  have h2 : |c n| * |g n ω| ≤ C * |g n ω| := mul_le_mul_of_nonneg_right hcn (abs_nonneg _)
  linarith

/-- Normalized score sums `n^(-1/2) ∑_{j=1}^n u(X_{n,j}; s_n)` are stochastically bounded
(`O_P(1)`). -/
lemma bounded_prob_normalized_zetaScore_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} ≤ η := by
  obtain ⟨B, hB_pos, hB⟩ := tendsto_prob_sum_zetaScore_sq_bound hs_gt hs_lim hs₀ hindep hX_law
  intro η hη
  let M : ℝ := √(B / η) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hB] with n hnB
  refine (hnB M hM_pos).trans ?_
  have hsq : B / η ≤ M ^ 2 := by
    calc B / η = √(B / η) ^ 2 := (Real.sq_sqrt (div_nonneg hB_pos.le hη.le)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [M]; linarith) 2
  rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
  calc B = η * (B / η) := by field_simp [hη.ne']
    _ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le

end ProbCalculus

/-! ### 2. Part 1: Asymptotic Equivalence `Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s_c) = o_P(1)`
-/

section PartOne

private lemma tendsto_prob_sqrt_mul_zetaMLE_sub_sq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2}) atTop (𝓝 0) := by
  have hcons := tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law
  have hbah := (bahadur_zetaMLE_centered hs_gt hs_lim hs₀ hindep hX_law).1
  have hscore_bdd := bounded_prob_normalized_zetaScore_sum hs_gt hs_lim hs₀ hindep hX_law
  have hI_lim : Tendsto (fun n ↦ (zetaFisherInfo (s n))⁻¹) atTop
      (𝓝 (zetaFisherInfo s₀)⁻¹) :=
    ((contDiffOn_zetaFisherInfo.continuousOn.continuousAt
      (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim).inv₀ (zetaFisherInfo_pos hs₀).ne'
  have hI_bdd : ∀ᶠ n in atTop, |(zetaFisherInfo (s n))⁻¹| ≤ (zetaFisherInfo s₀)⁻¹ + 1 := by
    filter_upwards [hI_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_of_nonneg (inv_nonneg.mpr (zetaFisherInfo_pos (hs_gt n)).le)]
    linarith [hn.2]
  have hI₀_pos : 0 < (zetaFisherInfo s₀)⁻¹ + 1 := by
    linarith [inv_nonneg.mpr (zetaFisherInfo_pos hs₀).le]
  have hlin_bdd := bounded_prob_of_tendsto_zero_sub
    (fun δ hδ ↦ by simpa only [mul_assoc] using hbah δ hδ)
    (bounded_prob_const_mul hI₀_pos hI_bdd hscore_bdd)
  intro ε hε
  refine (tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n ω ↦ |zetaMLE n (fun j ↦ X n j.1 ω) - s n|)
    (fun n ω ↦ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n)|)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) hcons hlin_bdd ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  rw [mul_comm (√(n : ℝ)), ← mul_assoc, ← sq, sq_abs, mul_comm]

private lemma tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_rate
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    (X : (n : ℕ) → ℕ → Ω n → ℕ) (s_c : ℕ → ℝ) {B : ℝ}
    (hs_bdd : ∀ᶠ n in atTop, s_c n ≤ B)
    (hcons : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
        |zetaMLE n (fun j ↦ X n j.1 ω) - s_c n|}) atTop (𝓝 0))
    (hsq : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
        √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s_c n) ^ 2}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          tildeSteinLp w hw_int n (s_c n) (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) := by
  let K : ℝ := max (√((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 ^ 2 * 2 ^ max (B + 1) 0)) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε hε
  have hsum : Tendsto (fun n ↦
      (P n) {ω | 1 ≤ |zetaMLE n (fun j ↦ X n j.1 ω) - s_c n|} +
        (P n) {ω | ε / K ≤ √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s_c n) ^ 2})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hcons 1 zero_lt_one).add (hsq (ε / K) (div_pos hε hK))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hs_bdd] with n hsn_le
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hshat_le : zetaMLE n (fun j ↦ X n j.1 ω) ≤ B + 1 := by
    rw [abs_lt] at hlt; linarith [hlt.1]
  have hpow_le : (2 : ℝ) ^ max (max (s_c n) (zetaMLE n (fun j ↦ X n j.1 ω))) 0 ≤
      (2 : ℝ) ^ max (B + 1) 0 :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (max_le_max_right 0 (sup_le (by linarith) hshat_le))
  have hconst_le : √((unitIntervalWeightMeasure w).real Set.univ) *
      (Real.log 2 ^ 2 * 2 ^ max (max (s_c n) (zetaMLE n (fun j ↦ X n j.1 ω))) 0) ≤ K :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
      (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  have hnorm := norm_empiricalSteinLp_sub_tildeSteinLp_le hw_int n (s_c n)
    (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)
  have hbound : ε ≤ K * (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s_c n) ^ 2) :=
    hω.trans (hnorm.trans ((by ring :
      √((unitIntervalWeightMeasure w).real Set.univ) *
        (Real.log 2 ^ 2 * 2 ^ max (max (s_c n) (zetaMLE n (fun j ↦ X n j.1 ω))) 0) *
        √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s_c n) ^ 2 =
      (√((unitIntervalWeightMeasure w).real Set.univ) *
        (Real.log 2 ^ 2 * 2 ^ max (max (s_c n) (zetaMLE n (fun j ↦ X n j.1 ω))) 0)) *
        (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s_c n) ^ 2)).le.trans
      (mul_le_mul_of_nonneg_right hconst_le (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))))
  exact not_le_of_gt hlt.2 ((div_le_iff₀' hK).mpr hbound)

/-- **Lemma 2.1, Part 1 (`s_n`-centered)**:
`‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s_n)‖_{L^2_w} = o_{\mathbb{P}}(1)` unconditionally
along any triangular array `s_n → s_0 > 1`. -/
theorem tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_centered
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          tildeSteinLp w hw_int n (s n) (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) :=
  tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_rate hw_int X s (B := s₀ + 1)
    (by
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ zero_lt_one)] with n hsn
      rw [Real.dist_eq, abs_lt] at hsn; linarith [hsn.2])
    (tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law)
    (tendsto_prob_sqrt_mul_zetaMLE_sub_sq hs_gt hs_lim hs₀ hindep hX_law)

/-- **Lemma 2.1, Part 1 (`s_0`-centered)**:
`‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s_0)‖_{L^2_w} = o_{\mathbb{P}}(1)` under
`√n (s_n - s_0)^2 → 0` (in particular when `s_n = s_0`). -/
theorem tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_tendsto_sqrt_mul_sq
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) (hsqrt_sq : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0))
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) :=
  tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_rate hw_int X (fun _ ↦ s₀)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (tendsto_prob_add_of_tendsto_zero
      (fun n ω ↦ |zetaMLE n (fun j ↦ X n j.1 ω) - s n|) (fun n _ ↦ |s n - s₀|)
      (fun n ω ↦ |zetaMLE n (fun j ↦ X n j.1 ω) - s₀|)
      (tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law)
      (tendsto_prob_of_eventually_lt _ fun δ hδ ↦ by
        filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ hδ)] with n hsn _
        simpa only [Real.dist_eq] using hsn)
      (Eventually.of_forall fun n ω ↦ by
        simpa using abs_add_le (zetaMLE n (fun j ↦ X n j.1 ω) - s n) (s n - s₀)))
    (tendsto_prob_add_of_tendsto_zero
      (fun n ω ↦ 2 * (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2))
      (fun n _ ↦ 2 * (√(n : ℝ) * (s n - s₀) ^ 2))
      (fun n ω ↦ √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2)
      (fun δ hδ ↦ (tendsto_prob_sqrt_mul_zetaMLE_sub_sq hs_gt hs_lim hs₀ hindep hX_law
          (δ / 2) (half_pos hδ)).congr fun n ↦ by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq]; exact div_le_iff₀' two_pos)
      (tendsto_prob_of_eventually_lt _ fun δ hδ ↦ by
        filter_upwards [(hsqrt_sq.const_mul 2).eventually (gt_mem_nhds (by simpa using hδ))]
          with n hn _
        exact hn)
      (Eventually.of_forall fun n ω ↦ by
        have hsq_ineq : (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2 ≤
            2 * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2 + 2 * (s n - s₀) ^ 2 := by
          nlinarith [sq_nonneg ((zetaMLE n (fun j ↦ X n j.1 ω) - s n) - (s n - s₀))]
        exact (mul_le_mul_of_nonneg_left hsq_ineq (Real.sqrt_nonneg _)).trans_eq (by ring)))

private lemma steinKernel_sub_taylor_nonneg (s₀ s₁ : ℝ) (x : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ steinKernel s₁ x t - steinKernel s₀ x t - steinKernelDeriv s₀ x t * (s₁ - s₀) := by
  let g : ℝ → ℝ := fun u ↦ steinKernelDeriv u x t - steinKernelDeriv s₀ x t
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (steinKernelSecondDeriv u x t) u := fun u ↦
    (hasDerivAt_steinKernelDeriv u x t).sub_const _
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun u ↦ (hg_deriv u).differentiableAt)
    (fun u ↦ by rw [(hg_deriv u).deriv]; exact steinKernelSecondDeriv_nonneg u x ht)
  let φ : ℝ → ℝ := fun u ↦
    steinKernel u x t - steinKernel s₀ x t - steinKernelDeriv s₀ x t * (u - s₀)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (g u) u := fun u ↦ by
    have h1 := hasDerivAt_steinKernel u x t
    have h2 : HasDerivAt (fun w ↦ steinKernelDeriv s₀ x t * (w - s₀))
        (steinKernelDeriv s₀ x t) u := by
      simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (steinKernelDeriv s₀ x t)
    exact (h1.sub_const _).sub h2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt
  have hφ_diff : Differentiable ℝ φ := fun u ↦ (hφ_deriv u).differentiableAt
  have hφ0 : φ s₀ = 0 := by simp [φ]
  have hg0 : g s₀ = 0 := by simp [g]
  rcases le_total s₀ s₁ with hle | hle
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hφ_cont.continuousOn
      hφ_diff.differentiableOn fun u hu ↦ by
        rw [(hφ_deriv u).deriv, ← hg0]
        exact hg_mono (interior_subset hu).1
    exact hφ0 ▸ hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₀) hφ_cont.continuousOn
      hφ_diff.differentiableOn fun u hu ↦ by
        rw [(hφ_deriv u).deriv, ← hg0]
        exact hg_mono (interior_subset hu).2
    exact hφ0 ▸ hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

private lemma steinKernel_two_sub_taylor_ge {s₀ s₁ : ℝ} (hs₀0 : 0 ≤ s₀) (hs₁0 : 0 ≤ s₁) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Real.log 2 ^ 2 / 2) * (t * (1 - t))) * (s₁ - s₀) ^ 2 ≤
      steinKernel s₁ 2 t - steinKernel s₀ 2 t - steinKernelDeriv s₀ 2 t * (s₁ - s₀) := by
  let a : ℝ := min s₀ s₁
  let b : ℝ := max s₀ s₁
  have ha0 : 0 ≤ a := le_min hs₀0 hs₁0
  let c : ℝ := Real.log 2 ^ 2 * (t * (1 - t))
  let g₂ : ℝ → ℝ := fun u ↦ steinKernelDeriv u 2 t - steinKernelDeriv s₀ 2 t - c * (u - s₀)
  have hg₂_deriv : ∀ u : ℝ, HasDerivAt g₂ (steinKernelSecondDeriv u 2 t - c) u := fun u ↦ by
    have hlin : HasDerivAt (fun w ↦ c * (w - s₀)) c u := by
      simpa using ((hasDerivAt_id u).sub_const s₀).const_mul c
    exact ((hasDerivAt_steinKernelDeriv u 2 t).sub_const _).sub hlin
  have hg₂_cont : Continuous g₂ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hg₂_deriv u).continuousAt
  have hg₂_diff : Differentiable ℝ g₂ := fun u ↦ (hg₂_deriv u).differentiableAt
  have hg₂_mono : MonotoneOn g₂ (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hg₂_cont.continuousOn hg₂_diff.differentiableOn
      fun u hu ↦ by
        rw [(hg₂_deriv u).deriv, steinKernelSecondDeriv_of_two_le u le_rfl t]
        have hu0 : 0 ≤ u := ha0.trans (interior_subset hu).1
        have h2u : (1 : ℝ) ≤ (2 : ℝ) ^ u := Real.one_le_rpow one_le_two hu0
        have hdiv2 : (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 2 := by norm_num
        rw [hdiv2]
        simp only [Nat.reduceSub, pow_one]
        have hunit : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
        have hc_le : c ≤ (1 - t) * t * (2 : ℝ) ^ u * Real.log 2 ^ 2 := by
          calc c = (Real.log 2 ^ 2 * (t * (1 - t))) * 1 := (mul_one _).symm
            _ ≤ (Real.log 2 ^ 2 * (t * (1 - t))) * (2 : ℝ) ^ u :=
                mul_le_mul_of_nonneg_left h2u (mul_nonneg (sq_nonneg _) hunit)
            _ = (1 - t) * t * (2 : ℝ) ^ u * Real.log 2 ^ 2 := by ring
        linarith
  let ψ : ℝ → ℝ := fun u ↦
    steinKernel u 2 t - steinKernel s₀ 2 t - steinKernelDeriv s₀ 2 t * (u - s₀) -
      (c / 2) * (u - s₀) ^ 2
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (g₂ u) u := fun u ↦ by
    have h1 := hasDerivAt_steinKernel u 2 t
    have h2 : HasDerivAt (fun w ↦ steinKernelDeriv s₀ 2 t * (w - s₀))
        (steinKernelDeriv s₀ 2 t) u := by
      simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (steinKernelDeriv s₀ 2 t)
    have h3 : HasDerivAt (fun w ↦ (c / 2) * (w - s₀) ^ 2) (c * (u - s₀)) u := by
      refine (((hasDerivAt_id u).sub_const s₀).pow 2 |>.const_mul (c / 2)).congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]; ring
    exact (((h1.sub_const _).sub h2).sub h3).congr_deriv (by dsimp [g₂])
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun u ↦ (hψ_deriv u).continuousAt
  have hψ_diff : Differentiable ℝ ψ := fun u ↦ (hψ_deriv u).differentiableAt
  have hψ0 : ψ s₀ = 0 := by simp [ψ]
  have hg₂0 : g₂ s₀ = 0 := by simp [g₂]
  have hψ_nn : 0 ≤ ψ s₁ := by
    rcases le_total s₀ s₁ with hle | hle
    · have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
      have hsub : Set.Icc s₀ s₁ ⊆ Set.Icc a b :=
        fun u hu ↦ ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hψ_cont.continuousOn
        hψ_diff.differentiableOn fun u hu ↦ by
          rw [(hψ_deriv u).deriv, ← hg₂0]
          exact hg₂_mono hs₀_ab (hsub (interior_subset hu)) (interior_subset hu).1
      exact hψ0 ▸ hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    · have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
      have hsub : Set.Icc s₁ s₀ ⊆ Set.Icc a b :=
        fun u hu ↦ ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₀) hψ_cont.continuousOn
        hψ_diff.differentiableOn fun u hu ↦ by
          rw [(hψ_deriv u).deriv, ← hg₂0]
          exact hg₂_mono (hsub (interior_subset hu)) hs₀_ab (interior_subset hu).2
      exact hψ0 ▸ hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  dsimp only [ψ, c] at hψ_nn
  linarith [show (Real.log 2 ^ 2 * (t * (1 - t))) / 2 =
    (Real.log 2 ^ 2 / 2) * (t * (1 - t)) by ring]

private lemma integral_mul_one_sub_unitIntervalWeightMeasure_pos {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t) :
    0 < ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure w ∧
      0 < (unitIntervalWeightMeasure w).real Set.univ := by
  have hw_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t := hw_pos.mono fun _ h ↦ h.le
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have hpos_int : 0 < ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure w := by
    rw [integral_unitIntervalWeightMeasure hw_int hw_nn]
    have hcont : ContinuousOn (fun t : ℝ ↦ t * (1 - t)) (Set.Icc (0 : ℝ) 1) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    have hint : IntegrableOn (fun t ↦ t * (1 - t) * w t) (Set.Icc (0 : ℝ) 1) volume :=
      hw_int.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
          exact (mul_le_mul ht.2 (sub_le_self 1 ht.1) (sub_nonneg.mpr ht.2) zero_le_one).trans_eq
            (one_mul 1))
    have hae_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ t * (1 - t) * w t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hw_nn] with t ht hwt
      exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hwt
    rw [integral_pos_iff_support_of_nonneg_ae hae_nn hint]
    set I : Set ℝ := Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)
    have hI_sub : I ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hae_sub : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        t ∈ I → t ∈ Function.support (fun u ↦ u * (1 - u) * w u) := by
      filter_upwards [hw_pos] with t hwt htI
      exact (mul_pos (mul_pos (by linarith [htI.1]) (by linarith [htI.2])) hwt).ne'
    calc (0 : ℝ≥0∞) < volume I :=
            Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (by norm_num)
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1)) I := by
            rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hI_sub]
      _ ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)) (Function.support (fun u ↦ u * (1 - u) * w u)) :=
            measure_mono_ae hae_sub
  refine ⟨hpos_int, hpos_int.trans_le ?_⟩
  have hint_prod : Integrable (fun t : ℝ ↦ t * (1 - t)) (unitIntervalWeightMeasure w) :=
    Integrable.of_bound
      (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable 1
      (by
        filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
        exact (mul_le_mul ht.2 (sub_le_self 1 ht.1) (sub_nonneg.mpr ht.2) zero_le_one).trans_eq
          (one_mul 1))
  calc ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure w
      ≤ ∫ _t, (1 : ℝ) ∂unitIntervalWeightMeasure w :=
        integral_mono_ae hint_prod (integrable_const _) (by
          filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
          exact (mul_le_mul ht.2 (sub_le_self 1 ht.1) (sub_nonneg.mpr ht.2) zero_le_one).trans_eq
            (one_mul 1))
    _ = (unitIntervalWeightMeasure w).real Set.univ := by simp

private lemma norm_empiricalSteinLp_sub_tildeSteinLp_ge {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {n : ℕ} (hn : 1 ≤ n) {s₀ s_hat : ℝ} (hs₀0 : 0 ≤ s₀) (hsh0 : 0 ≤ s_hat)
    (X : Fin n → ℕ) :
    (((Real.log 2 ^ 2 / 2) * ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure w) /
        √((unitIntervalWeightMeasure w).real Set.univ)) *
      ((n : ℝ)⁻¹ * ∑ j : Fin n, if X j = 2 then (1 : ℝ) else 0) *
      (√(n : ℝ) * (s_hat - s₀) ^ 2) ≤
      ‖empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X‖ := by
  let ν := unitIntervalWeightMeasure w
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  obtain ⟨hI_pos, hν_pos⟩ := integral_mul_one_sub_unitIntervalWeightMeasure_pos hw_int hw_pos
  have hsqrt_ν : 0 < √(ν.real Set.univ) := Real.sqrt_pos.mpr hν_pos
  let oneLp : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hone_norm : ‖oneLp‖ ≤ √(ν.real Set.univ) :=
    (norm_toLp_le_of_bound hw_int (memLp_const (1 : ℝ)) zero_le_one
      fun _ _ ↦ by norm_num).trans_eq (mul_one _)
  have hdiff_eq : empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X =
      (√(n : ℝ))⁻¹ • ∑ j : Fin n,
        (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)) := by
    rw [empiricalSteinLp_def, tildeSteinLp_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by abel
  have hterm_inner (j : Fin n) :
      ((if X j = 2 then (1 : ℝ) else 0) *
          (((Real.log 2 ^ 2 / 2) * ∫ t, t * (1 - t) ∂ν) * (s_hat - s₀) ^ 2)) ≤
        ⟪steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j), oneLp⟫ := by
    let f : ℝ → ℝ := fun t ↦
      steinKernel s_hat (X j) t - steinKernel s₀ (X j) t -
        steinKernelDeriv s₀ (X j) t * (s_hat - s₀)
    have hf_int : Integrable f ν :=
      (((memLp_steinKernel w hw_int s_hat (X j)).sub
        (memLp_steinKernel w hw_int s₀ (X j))).sub
        ((memLp_steinKernelDeriv w hw_int s₀ (X j)).mul_const (s_hat - s₀))).integrable one_le_two
    have hinner_eq :
        ⟪steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j), oneLp⟫ = ∫ t, f t ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [
        Lp.coeFn_sub (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j))
          ((s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)),
        Lp.coeFn_sub (steinKernelLp w hw_int s_hat (X j)) (steinKernelLp w hw_int s₀ (X j)),
        Lp.coeFn_smul (s_hat - s₀) (steinKernelDerivLp w hw_int s₀ (X j)),
        coeFn_steinKernelLp w hw_int s_hat (X j), coeFn_steinKernelLp w hw_int s₀ (X j),
        coeFn_steinKernelDerivLp w hw_int s₀ (X j),
        (memLp_const (1 : ℝ) (μ := ν)).coeFn_toLp] with t ht1 ht2 ht3 ht4 ht5 ht6 ht7
      simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ⊢
      rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]; dsimp [f]; ring
    rw [hinner_eq]
    by_cases hXj : X j = 2
    · simp only [hXj, ↓reduceIte, one_mul]
      have hint_base : Integrable (fun t : ℝ ↦ t * (1 - t)) ν :=
        Integrable.of_bound
          (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable 1
          (by
            filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
            exact (mul_le_mul ht.2 (sub_le_self 1 ht.1) (sub_nonneg.mpr ht.2) zero_le_one).trans_eq
              (one_mul 1))
      have hint_low : Integrable
          (fun t : ℝ ↦ ((Real.log 2 ^ 2 / 2) * (t * (1 - t))) * (s_hat - s₀) ^ 2) ν := by
        simpa only [mul_assoc] using
          (hint_base.const_mul (Real.log 2 ^ 2 / 2)).mul_const ((s_hat - s₀) ^ 2)
      calc (((Real.log 2 ^ 2 / 2) * ∫ t, t * (1 - t) ∂ν) * (s_hat - s₀) ^ 2)
          = ∫ t, ((Real.log 2 ^ 2 / 2) * (t * (1 - t))) * (s_hat - s₀) ^ 2 ∂ν := by
              rw [integral_mul_const, ← integral_const_mul]
        _ ≤ ∫ t, f t ∂ν :=
            integral_mono_ae hint_low hf_int (by
              filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
              dsimp only [f]; rw [hXj]
              exact steinKernel_two_sub_taylor_ge hs₀0 hsh0 ht)
    · simp only [hXj, ↓reduceIte, zero_mul]
      exact integral_nonneg_of_ae (by
        filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
        exact steinKernel_sub_taylor_nonneg s₀ s_hat (X j) ht)
  have hinner_ge :
      (((Real.log 2 ^ 2 / 2) * ∫ t, t * (1 - t) ∂ν) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, if X j = 2 then (1 : ℝ) else 0) *
        (√(n : ℝ) * (s_hat - s₀) ^ 2)) ≤
      ⟪empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X, oneLp⟫ := by
    rw [hdiff_eq, inner_smul_left, RCLike.conj_to_real, sum_inner]
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_inner j
    rw [← Finset.sum_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
    have hsq_n : (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ * √(n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      nth_rw 2 [← Real.sq_sqrt hn_pos.le]
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
    refine le_trans ?_ hmul
    rw [hsq_n]; ring_nf; exact le_rfl
  have hcs : ⟪empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X, oneLp⟫ ≤
      ‖empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X‖ *
        √(ν.real Set.univ) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hone_norm (norm_nonneg _)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hsqrt_ν]
  exact hinner_ge.trans hcs

private lemma tendsto_prob_sampleMean_eq_two {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    0 < zipfWeightReal s₀ 2 ∧
      Tendsto (fun n ↦ (P n).real {ω |
        (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) <
          zipfWeightReal s₀ 2 / 2}) atTop (𝓝 0) := by
  let p₂ := zipfWeightReal s₀ 2
  have hp₂_pos : 0 < p₂ := by
    dsimp [p₂]; rw [zipfWeightReal_def, ← riemannZetaReal_def]
    exact div_pos (Real.rpow_pos_of_pos zero_lt_two _) (riemannZetaReal_pos hs₀)
  refine ⟨hp₂_pos, ?_⟩
  have hp_cont : ContinuousAt (fun r ↦ zipfWeightReal r 2) s₀ := by
    have hev : (fun r ↦ zipfWeightReal r 2) =ᶠ[𝓝 s₀]
        fun r ↦ (2 : ℝ) ^ (-r) / riemannZetaReal r := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hs₀)] with r _
      rw [zipfWeightReal_def, ← riemannZetaReal_def]
      push_cast; rfl
    refine ContinuousAt.congr ?_ hev.symm
    exact ((continuous_const.rpow continuous_neg (fun _ ↦ Or.inl two_ne_zero)).continuousAt).div
      (hasDerivAt_riemannZetaReal hs₀).continuousAt (riemannZetaReal_pos hs₀).ne'
  have hp_lim : Tendsto (fun n ↦ zipfWeightReal (s n) 2) atTop (𝓝 p₂) :=
    hp_cont.tendsto.comp hs_lim
  have hp_ev : ∀ᶠ n in atTop, 3 * p₂ / 4 ≤ zipfWeightReal (s n) 2 := by
    filter_upwards [hp_lim.eventually (Metric.ball_mem_nhds p₂ (by positivity : 0 < p₂ / 4))]
      with n hn
    rw [Real.dist_eq, abs_lt] at hn; linarith [hn.1]
  let δ : ℝ := p₂ / 4
  have hδ : 0 < δ := by positivity
  have hg_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ)).inv_tendsto_atTop).congr
      fun n ↦ (one_div _).symm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg_zero
  filter_upwards [hp_ev, eventually_ge_atTop 1] with n hpn hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge
  let ind2 : ℕ → ℝ := fun x ↦ if x = 2 then 1 else 0
  let Y : ℕ → Ω n → ℝ := fun j ω ↦ (n : ℝ)⁻¹ * ind2 (X n j ω)
  have hY_lp (j : ℕ) (hj : j ∈ Finset.range n) : MemLp (Y j) 2 (P n) := by
    have hmeas : Measurable fun x : ℕ ↦ (n : ℝ)⁻¹ * ind2 x := Measurable.of_discrete
    have hae := hmeas.comp_aemeasurable (hX_law n j (Finset.mem_range.mp hj)).aemeasurable
    refine MemLp.of_bound hae.aestronglyMeasurable (n : ℝ)⁻¹ ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [Y, ind2]
    split_ifs <;> simp [abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_nonneg.mpr hn_pos.le]
  have hY_indep : Set.Pairwise ↑(Finset.range n) fun i j ↦ Y i ⟂ᵢ[P n] Y j :=
    fun i hi j hj hij ↦
      ((hindep n).indepFun (show (⟨i, hi⟩ : Finset.range n) ≠ ⟨j, hj⟩ from
        fun h ↦ hij (congrArg Subtype.val h))).comp
        (Measurable.of_discrete (f := fun x : ℕ ↦ (n : ℝ)⁻¹ * ind2 x))
        (Measurable.of_discrete (f := fun x : ℕ ↦ (n : ℝ)⁻¹ * ind2 x))
  have hsum_mem : MemLp (∑ j ∈ Finset.range n, Y j) 2 (P n) := memLp_finsetSum' _ hY_lp
  have hmean : (P n)[∑ j ∈ Finset.range n, Y j] = zipfWeightReal (s n) 2 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun j hj ↦ (hY_lp j hj).integrable one_le_two]
    have ht (j : ℕ) (hj : j ∈ Finset.range n) :
        ∫ ω, Y j ω ∂P n = (n : ℝ)⁻¹ * zipfWeightReal (s n) 2 := by
      dsimp only [Y]
      rw [integral_const_mul]
      change (n : ℝ)⁻¹ * ∫ ω, (ind2 ∘ X n j) ω ∂P n = _
      rw [(hX_law n j (Finset.mem_range.mp hj)).integral_comp
        Measurable.of_discrete.aestronglyMeasurable,
        zipfMeasure_eq_sum_dirac (hs_gt n), integral_sum_dirac (zipfWeight_ne_top (s n))]
      simp_rw [smul_eq_mul, zipfWeight_toReal (hs_gt n), ind2, mul_ite, mul_one, mul_zero,
        tsum_ite_eq]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hvar : variance (∑ j ∈ Finset.range n, Y j) (P n) ≤ 1 / (n : ℝ) := by
    rw [IndepFun.variance_sum hY_lp hY_indep]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) : variance (Y j) (P n) ≤ ((n : ℝ)⁻¹) ^ 2 := by
      rw [show Y j = fun ω ↦ (n : ℝ)⁻¹ * ind2 (X n j ω) from rfl, variance_const_mul]
      have hZ_meas : AEMeasurable (fun ω ↦ ind2 (X n j ω)) (P n) :=
        (Measurable.of_discrete (f := ind2)).comp_aemeasurable
          (hX_law n j (Finset.mem_range.mp hj)).aemeasurable
      have hZ_var : variance (fun ω ↦ ind2 (X n j ω)) (P n) ≤ 1 := by
        rw [variance_eq_integral hZ_meas]
        have hmean_Z0 : 0 ≤ (P n)[fun ω ↦ ind2 (X n j ω)] :=
          integral_nonneg fun ω ↦ by dsimp [ind2]; split_ifs <;> norm_num
        have hmean_Z1 : (P n)[fun ω ↦ ind2 (X n j ω)] ≤ 1 := by
          calc (P n)[fun ω ↦ ind2 (X n j ω)]
              ≤ ∫ _ : Ω n, (1 : ℝ) ∂P n :=
                integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ by
                  dsimp [ind2]; split_ifs <;> norm_num) (integrable_const _)
                  (Eventually.of_forall fun ω ↦ by dsimp [ind2]; split_ifs <;> norm_num)
            _ = 1 := by simp
        calc ∫ ω, (ind2 (X n j ω) - (P n)[fun ω ↦ ind2 (X n j ω)]) ^ 2 ∂P n
            ≤ ∫ _ : Ω n, (1 : ℝ) ∂P n :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ by
                  have h01 : 0 ≤ ind2 (X n j ω) ∧ ind2 (X n j ω) ≤ 1 := by
                    dsimp [ind2]; split_ifs <;> constructor <;> norm_num
                  nlinarith [h01.1, h01.2, hmean_Z0, hmean_Z1])
          _ = 1 := by simp
      exact (mul_le_mul_of_nonneg_left hZ_var (sq_nonneg _)).trans_eq (mul_one _)
    calc ∑ j ∈ Finset.range n, variance (Y j) (P n)
        ≤ ∑ _j ∈ Finset.range n, ((n : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum hterm
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hsub : {ω | (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) < p₂ / 2} ⊆
      {ω | δ ≤ |(∑ j ∈ Finset.range n, Y j) ω - (P n)[∑ j ∈ Finset.range n, Y j]|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq, hmean]
    simp only [Finset.sum_apply, Y, ind2, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    have hle : δ ≤ zipfWeightReal (s n) 2 -
        (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) := by
      dsimp [δ]; linarith
    exact hle.trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _))
  have hcheb := meas_ge_le_variance_div_sq hsum_mem hδ
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top, ← Measure.real,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg δ))] at hcheb
  exact (measureReal_mono hsub).trans (hcheb.trans
    ((div_le_div_of_nonneg_right hvar (sq_nonneg δ)).trans_eq (by ring)))

/-- **Sharpness of `hsqrt_sq` for Lemma 2.1, Part 1 (`s₀`-centered)**:
for any integrable, a.e. positive weight `w` on `[0, 1]` and any triangular array `s_n → s₀ > 1`,
`‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; s₀)‖_{L^2_w} = o_{\mathbb{P}}(1)` holds **if and only
if** `√n (s_n - s₀)^2 → 0`. -/
theorem tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_fixed_center_iff
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    (∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0)) ↔
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun hfix ↦ ?_, fun hsqrt_sq ↦
    tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_tendsto_sqrt_mul_sq hw_int hs_gt
      hs_lim hs₀ hsqrt_sq hindep hX_law⟩
  obtain ⟨hI_pos, hν_pos⟩ := integral_mul_one_sub_unitIntervalWeightMeasure_pos hw_int hw_pos
  obtain ⟨hp₂_pos, hp₂_lln⟩ := tendsto_prob_sampleMean_eq_two hs_gt hs_lim hs₀ hindep hX_law
  let cw : ℝ := (((Real.log 2 ^ 2 / 2) * ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure w) /
    √((unitIntervalWeightMeasure w).real Set.univ))
  have hcw_pos : 0 < cw :=
    div_pos (mul_pos (div_pos (sq_pos_of_pos (Real.log_pos one_lt_two)) two_pos) hI_pos)
      (Real.sqrt_pos.mpr hν_pos)
  have hcons := tendsto_prob_zetaMLE hs_gt hs_lim hs₀ hindep hX_law
  have hsq_cen := tendsto_prob_sqrt_mul_zetaMLE_sub_sq hs_gt hs_lim hs₀ hindep hX_law
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  let ε₀ : ℝ := cw * (zipfWeightReal s₀ 2 / 2) * δ
  have hε₀ : 0 < ε₀ := mul_pos (mul_pos hcw_pos (half_pos hp₂_pos)) hδ
  have hp₂_enn : Tendsto (fun n ↦ (P n) {ω |
      (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) <
        zipfWeightReal s₀ 2 / 2}) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hp₂_lln
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hsum : Tendsto (fun n ↦
      ((P n) {ω | 1 ≤ |zetaMLE n (fun j ↦ X n j.1 ω) - s n|} +
        (P n) {ω | (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) <
          zipfWeightReal s₀ 2 / 2}) +
      ((P n) {ω | δ ≤ √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2} +
        (P n) {ω | ε₀ ≤ ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω) - tildeSteinLp w hw_int n s₀
            (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)‖})) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((hcons 1 zero_lt_one).add hp₂_enn).add ((hsq_cen δ hδ).add (hfix ε₀ hε₀))
  filter_upwards [hsum.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)),
    eventually_ge_atTop 1] with n hn_lt hn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  by_contra! hge
  have huniv : (Set.univ : Set (Ω n)) ⊆
      ({ω | 1 ≤ |zetaMLE n (fun j ↦ X n j.1 ω) - s n|} ∪
        {ω | (n : ℝ)⁻¹ * ∑ j : Fin n, (if X n j.1 ω = 2 then (1 : ℝ) else 0) <
          zipfWeightReal s₀ 2 / 2}) ∪
      ({ω | δ ≤ √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2} ∪
        {ω | ε₀ ≤ ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω))
            (fun j ↦ X n j.1 ω) - tildeSteinLp w hw_int n s₀
            (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω)‖}) := by
    intro ω _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hall
    rcases hall with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hsh0 : 0 ≤ zetaMLE n (fun j ↦ X n j.1 ω) := by
      rw [abs_lt] at h1; linarith [h1.1, hs_gt n]
    have hlo := norm_empiricalSteinLp_sub_tildeSteinLp_ge hw_int hw_pos hn_ge
      (by linarith : 0 ≤ s₀) hsh0 (fun j ↦ X n j.1 ω)
    have hsq_ineq : (s n - s₀) ^ 2 ≤
        2 * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2 +
          2 * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2 := by
      nlinarith [sq_nonneg ((zetaMLE n (fun j ↦ X n j.1 ω) - s₀) +
        (zetaMLE n (fun j ↦ X n j.1 ω) - s n))]
    have hsq_n := (mul_le_mul_of_nonneg_left hsq_ineq (Real.sqrt_nonneg (n : ℝ))).trans_eq
      (by ring : √(n : ℝ) * (2 * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2 +
        2 * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2) =
        2 * (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2) +
        2 * (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) ^ 2))
    have hδ_le : δ ≤ √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2 := by
      dsimp only [δ] at h3 ⊢; linarith [hge, hsq_n]
    have hprod_ge : ε₀ ≤ cw *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, if X n j.1 ω = 2 then (1 : ℝ) else 0) *
        (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) ^ 2) := by
      dsimp only [ε₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hcw_pos.le) hδ_le hδ.le
        (mul_nonneg hcw_pos.le (by linarith [hp₂_pos, h2]))
    exact not_le_of_gt h4 (hprod_ge.trans hlo)
  have h1 := (measure_mono (μ := P n) huniv).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
  rw [measure_univ] at h1
  exact not_le_of_gt hn_lt h1

/-- **Erratum 3 counterexample (Lemma 2.1, Part 1, `main.tex:294–299`)**:
for `w = 1`, `s₀ = 4`, and `s_n = 4 + (n + 1)^(-1/5)`, the standing triangular-array hypotheses
`1 < s_n` and `s_n → 4 > 1` hold on `Measure.pi (fun _ : Fin n ↦ zipfMeasure (s_n))`, yet
`‖Z_n(·; \widehat{s}_n) - \widetilde{Z}_n(·; 4)‖_{L^2_w}` diverges to `+∞` in probability (and
in particular does not converge to `0` in probability). -/
theorem lemma_asy_equiv_partOne_fixed_center_counterexample :
    have hw1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    (∀ n, 1 < slowDriftParam 4 n) ∧
      Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) ∧
      (∀ M : ℝ, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | M ≤
            ‖empiricalSteinLp (fun _ ↦ 1) hw1 n (zetaMLE n x) x -
              tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x‖}) atTop (𝓝 1)) ∧
      ¬ (∀ ε > 0, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n))
          {x : Fin n → ℕ | ε ≤
            ‖empiricalSteinLp (fun _ ↦ 1) hw1 n (zetaMLE n x) x -
              tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x‖}) atTop (𝓝 0)) := by
  let hw1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hw1_pos : ∀ᵐ _t ∂volume.restrict (Set.Icc (0 : ℝ) 1), (0 : ℝ) < 1 :=
    Eventually.of_forall fun _ ↦ zero_lt_one
  have hs4 : (1 : ℝ) < 4 := by norm_num
  have hs_gt : ∀ n, 1 < slowDriftParam 4 n := one_lt_slowDriftParam hs4
  have hs_lim : Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) := tendsto_slowDriftParam 4
  have : ∀ n, IsProbabilityMeasure
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) := fun n ↦ by
    have := isProbabilityMeasure_zipfMeasure (hs_gt n); infer_instance
  let X : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ :=
    fun n j x ↦ if hj : j < n then x ⟨j, hj⟩ else 0
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n ↦ iIndepFun_restrict_zipfPi (hs_gt n)
  have hlaw : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (slowDriftParam 4 n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n _ hj ↦ hasLaw_eval_zipfPi (hs_gt n) hj
  have heq_app (n : ℕ) (x : Fin n → ℕ) (j : Fin n) : X n j.1 x = x j := by simp [X, j.2]
  obtain ⟨hI_pos, hν_pos⟩ := integral_mul_one_sub_unitIntervalWeightMeasure_pos hw1 hw1_pos
  obtain ⟨hp₂_pos, hp₂_lln⟩ := tendsto_prob_sampleMean_eq_two hs_gt hs_lim hs4 hindep hlaw
  let cw : ℝ := (((Real.log 2 ^ 2 / 2) *
      ∫ t, t * (1 - t) ∂unitIntervalWeightMeasure (fun _ ↦ 1)) /
    √((unitIntervalWeightMeasure (fun _ ↦ 1)).real Set.univ))
  have hcw_pos : 0 < cw :=
    div_pos (mul_pos (div_pos (sq_pos_of_pos (Real.log_pos one_lt_two)) two_pos) hI_pos)
      (Real.sqrt_pos.mpr hν_pos)
  have hcons := tendsto_prob_zetaMLE hs_gt hs_lim hs4 hindep hlaw
  have hsq_cen := tendsto_prob_sqrt_mul_zetaMLE_sub_sq hs_gt hs_lim hs4 hindep hlaw
  refine ⟨hs_gt, hs_lim, fun M ↦ ?_, fun h0 ↦ ?_⟩
  · have hbad1 : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 ≤ |zetaMLE n x - slowDriftParam 4 n|}) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcons 1 zero_lt_one)
      exact h.congr fun n ↦ by simp only [Function.comp_apply, Measure.real, heq_app]
    have hbad2 : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | (n : ℝ)⁻¹ * ∑ j : Fin n, (if x j = 2 then (1 : ℝ) else 0) <
            zipfWeightReal 4 2 / 2}) atTop (𝓝 0) :=
      hp₂_lln.congr fun n ↦ by simp only [heq_app]
    have hbad3 : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 ≤ √(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) ^ 2}) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsq_cen 1 zero_lt_one)
      exact h.congr fun n ↦ by simp only [Function.comp_apply, Measure.real, heq_app]
    have hbad_sum : Tendsto (fun n ↦
        ((Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 ≤ |zetaMLE n x - slowDriftParam 4 n|} +
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | (n : ℝ)⁻¹ * ∑ j : Fin n, (if x j = 2 then (1 : ℝ) else 0) <
            zipfWeightReal 4 2 / 2}) +
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 ≤ √(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) ^ 2}) atTop (𝓝 0) := by
      simpa using (hbad1.add hbad2).add hbad3
    let K₀ : ℝ := max M 0 / (cw * (zipfWeightReal 4 2 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_sum)
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [(tendsto_sqrt_mul_sub_sq_slowDriftParam 4).eventually_ge_atTop (2 * K₀ + 2),
      eventually_ge_atTop 1] with n hdiv_n hn_ge
    let μn := Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)
    let E : Set (Fin n → ℕ) :=
      {x | M ≤ ‖empiricalSteinLp (fun _ ↦ 1) hw1 n (zetaMLE n x) x -
        tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x‖}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const (measurable_of_countable _)
    have hcompl_sub : Eᶜ ⊆
        ({x : Fin n → ℕ | 1 ≤ |zetaMLE n x - slowDriftParam 4 n|} ∪
          {x : Fin n → ℕ | (n : ℝ)⁻¹ * ∑ j : Fin n, (if x j = 2 then (1 : ℝ) else 0) <
            zipfWeightReal 4 2 / 2}) ∪
        {x : Fin n → ℕ | 1 ≤ √(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) ^ 2} := by
      intro x hx
      simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_le] at hx ⊢
      by_contra! hall
      rcases hall with ⟨⟨h1, h2⟩, h3⟩
      have hsh0 : 0 ≤ zetaMLE n x := by
        rw [abs_lt] at h1; linarith [h1.1, hs_gt n]
      have hlo := norm_empiricalSteinLp_sub_tildeSteinLp_ge hw1 hw1_pos hn_ge
        (by norm_num : (0 : ℝ) ≤ 4) hsh0 x
      have hsq_ineq : (slowDriftParam 4 n - 4) ^ 2 ≤
          2 * (zetaMLE n x - 4) ^ 2 + 2 * (zetaMLE n x - slowDriftParam 4 n) ^ 2 := by
        nlinarith [sq_nonneg ((zetaMLE n x - 4) + (zetaMLE n x - slowDriftParam 4 n))]
      have hsq_n := (mul_le_mul_of_nonneg_left hsq_ineq (Real.sqrt_nonneg (n : ℝ))).trans_eq
        (by ring : √(n : ℝ) * (2 * (zetaMLE n x - 4) ^ 2 +
          2 * (zetaMLE n x - slowDriftParam 4 n) ^ 2) =
          2 * (√(n : ℝ) * (zetaMLE n x - 4) ^ 2) +
          2 * (√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) ^ 2))
      have hK_le : K₀ ≤ √(n : ℝ) * (zetaMLE n x - 4) ^ 2 := by
        linarith [hdiv_n, hsq_n, h3]
      have hK_nn : 0 ≤ K₀ := div_nonneg (le_max_right M 0)
        (mul_nonneg hcw_pos.le (half_pos hp₂_pos).le)
      have hprod_ge : max M 0 ≤ cw *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, if x j = 2 then (1 : ℝ) else 0) *
          (√(n : ℝ) * (zetaMLE n x - 4) ^ 2) := by
        calc max M 0
            = cw * (zipfWeightReal 4 2 / 2) * K₀ := by
                dsimp [K₀]
                exact (mul_div_cancel₀ _ (mul_pos hcw_pos (half_pos hp₂_pos)).ne').symm
          _ ≤ cw * ((n : ℝ)⁻¹ * ∑ j : Fin n, if x j = 2 then (1 : ℝ) else 0) *
                (√(n : ℝ) * (zetaMLE n x - 4) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 hcw_pos.le) hK_le hK_nn
                (mul_nonneg hcw_pos.le (by linarith [hp₂_pos, h2]))
      linarith [le_max_left M 0, hprod_ge, hlo, hx]
    have hE_eq : μn.real E = 1 - μn.real Eᶜ := by
      rw [probReal_compl_eq_one_sub hE_meas, sub_sub_cancel]
    have hEc_le : μn.real Eᶜ ≤ _ :=
      (measureReal_mono hcompl_sub).trans ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
    change 1 - _ ≤ μn.real E
    linarith [hE_eq, hEc_le]
  · have hiff := (tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_fixed_center_iff hw1 hw1_pos
      hs_gt hs_lim hs4 hindep hlaw).mp fun ε hε ↦
        (h0 ε hε).congr fun n ↦ by simp only [heq_app]
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_sqrt_mul_sub_sq_slowDriftParam 4) 0 hiff

end PartOne

end Papers.arxiv_2512_24128
