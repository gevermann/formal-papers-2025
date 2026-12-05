module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.BranchingTreeMGF
public import Papers.arxiv_2505_15253.GelfandMatrix

/-!
# Exponential Moments of Multitype Poisson Galton–Watson Trees

This module proves the Gelfand-norm exponential moment bound on finite and total tree
cardinalities (`gwLogMGFDiff_le_of_mulVec_iterate_le`,
`gwLogMGF_le_of_mulVec_iterate_le`,
`ae_finite_of_isPoissonGWTree`,
`integrable_exp_mul_ncard_of_isPoissonGWTree`,
`integral_exp_mul_ncard_le_of_isPoissonGWTree`,
`log_integral_exp_mul_ncard_le_of_isPoissonGWTree`), and the univariate
fixed-point characterization of exponential moment finiteness
(`lintegral_exp_mul_ulamHarrisClippedCard_lt_top_iff_exists_fixedPoint`,
`integrable_exp_mul_ncard_iff_exists_fixedPoint`,
`log_integral_exp_mul_ncard_eq_sInf_fixedPoint`).

## Main declarations

- `gwLogMGFDiff_le_of_mulVec_iterate_le`,
  `gwLogMGF_le_of_mulVec_iterate_le`,
  `ae_finite_of_isPoissonGWTree`,
  `integrable_exp_mul_ncard_of_isPoissonGWTree`,
  `integral_exp_mul_ncard_le_of_isPoissonGWTree`,
  `log_integral_exp_mul_ncard_le_of_isPoissonGWTree`: uniform depth-independent
  log-MGF bound, almost-sure finiteness, and total-cardinality exponential moment bounds under
  subcritical matrix power decay.
- `lintegral_exp_mul_ulamHarrisClippedCard_lt_top_iff_exists_fixedPoint`,
  `integrable_exp_mul_ncard_iff_exists_fixedPoint`,
  `log_integral_exp_mul_ncard_eq_sInf_fixedPoint`: univariate fixed-point
  criterion and exact log-MGF identification.

## Source correspondence

- `moment_exp_ECP_post_print.tex`:
  - Section 1.3 (univariate remark), line 171:
    `lintegral_exp_mul_ulamHarrisClippedCard_lt_top_iff_exists_fixedPoint`,
    `integrable_exp_mul_ncard_iff_exists_fixedPoint`,
    `log_integral_exp_mul_ncard_eq_sInf_fixedPoint`.
  - , lines 458–499:
    `gwLogMGFDiff_le_of_mulVec_iterate_le`,
    `gwLogMGF_le_of_mulVec_iterate_le`,
    `ae_finite_of_isPoissonGWTree`,
    `integrable_exp_mul_ncard_of_isPoissonGWTree`,
    `integral_exp_mul_ncard_le_of_isPoissonGWTree`,
    `log_integral_exp_mul_ncard_le_of_isPoissonGWTree`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Gelfand-norm exponential moment bounds -/

section GelfandBounds

private lemma exp_sub_exp_le_exp_mul_sub {a b : ℝ} :
    Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h1 : Real.exp (a - b) ≥ 1 + (a - b) := by
    simpa [add_comm] using Real.add_one_le_exp (a - b)
  have h2 : 1 - Real.exp (a - b) ≤ b - a := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
  calc
    Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp b * (b - a) := hmul

private lemma exp_sub_one_le_div_mul {t r : ℝ} (hr0 : 0 < r) (ht0 : 0 ≤ t)
    (htr : t ≤ Real.log (1 / r)) :
    Real.exp t - 1 ≤ t / r := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have hlog_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le ht_pos htr
    have hsec : (Real.exp t - Real.exp 0) / (t - 0) ≤
        (Real.exp (Real.log (1 / r)) - Real.exp 0) / (Real.log (1 / r) - 0) :=
      convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ t) (Set.mem_univ (Real.log (1 / r)))
        ht_pos.ne' hlog_pos.ne' htr
    simp only [Real.exp_zero, sub_zero, Real.exp_log (one_div_pos.mpr hr0)] at hsec
    have hrate : (1 / r - 1) / Real.log (1 / r) ≤ 1 / r := by
      have hdiff := exp_sub_exp_le_exp_mul_sub (a := 0) (b := Real.log (1 / r))
      rw [Real.exp_zero, Real.exp_log (one_div_pos.mpr hr0), sub_zero] at hdiff
      exact (div_le_iff₀ hlog_pos).mpr (by simpa [mul_comm] using hdiff)
    have hle : (Real.exp t - 1) / t ≤ 1 / r := hsec.trans hrate
    have hmul := mul_le_mul_of_nonneg_right hle ht0
    rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
    linarith [show (1 / r) * t = t / r by ring]

private lemma gwLogMGFDiff_zero_eq {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) (m : M) :
    gwLogMGFDiff H t 0 m = (Real.exp t - 1) * (Matrix.mulVec H (fun _ ↦ 1)) m := by
  rw [gwLogMGFDiff_def, gwLogMGF_succ, gwLogMGF_zero, Matrix.mulVec_apply]
  simp only [add_sub_cancel_left]
  change ∑ m' : M, H m m' * (Real.exp t - 1) = (Real.exp t - 1) * ∑ m' : M, H m m' * 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ ↦ by ring

private lemma gwLogMGFDiff_succ_le {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (m : M) :
    gwLogMGFDiff H t (n + 1) m ≤
      Real.exp (t + ∑ j ∈ Finset.range (n + 1),
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun m' ↦ gwLogMGFDiff H t j m')) *
        (Matrix.mulVec H (gwLogMGFDiff H t n)) m := by
  classical
  rw [gwLogMGFDiff_def, gwLogMGF_succ, gwLogMGF_succ, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  have h1 : ∑ m' : M, (H m m' * (Real.exp (gwLogMGF H t (n + 1) m') - 1) -
        H m m' * (Real.exp (gwLogMGF H t n m') - 1)) =
      ∑ m' : M, H m m' * (Real.exp (gwLogMGF H t (n + 1) m') - Real.exp (gwLogMGF H t n m')) := by
    refine Finset.sum_congr rfl fun m' _ ↦ by ring
  rw [h1, Matrix.mulVec_apply]
  change _ ≤ Real.exp _ * ∑ m' : M, H m m' * gwLogMGFDiff H t n m'
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m' _ ↦ ?_
  have hexp_diff : Real.exp (gwLogMGF H t (n + 1) m') - Real.exp (gwLogMGF H t n m') ≤
      Real.exp (gwLogMGF H t (n + 1) m') * gwLogMGFDiff H t n m' := by
    rw [gwLogMGFDiff_def]
    exact exp_sub_exp_le_exp_mul_sub
  have hbd : gwLogMGF H t (n + 1) m' ≤
      t + ∑ j ∈ Finset.range (n + 1),
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun m'' ↦ gwLogMGFDiff H t j m'') := by
    rw [gwLogMGF_eq_add_sum_gwLogMGFDiff]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    exact Finset.le_sup' (fun m'' ↦ gwLogMGFDiff H t j m'') (Finset.mem_univ m')
  have hexp_bd : Real.exp (gwLogMGF H t (n + 1) m') ≤
      Real.exp (t + ∑ j ∈ Finset.range (n + 1),
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun m'' ↦ gwLogMGFDiff H t j m'')) :=
    Real.exp_le_exp.mpr hbd
  have hmul1 : H m m' * (Real.exp (gwLogMGF H t (n + 1) m') - Real.exp (gwLogMGF H t n m')) ≤
      H m m' * (Real.exp (gwLogMGF H t (n + 1) m') * gwLogMGFDiff H t n m') :=
    mul_le_mul_of_nonneg_left hexp_diff (hH m m')
  have hmul2 : H m m' * (Real.exp (gwLogMGF H t (n + 1) m') * gwLogMGFDiff H t n m') ≤
      Real.exp (t + ∑ j ∈ Finset.range (n + 1),
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun m'' ↦ gwLogMGFDiff H t j m'')) *
      (H m m' * gwLogMGFDiff H t n m') := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hexp_bd
      (mul_nonneg (hH m m') (gwLogMGFDiff_nonneg hH ht n m'))
  exact hmul1.trans hmul2

private lemma gwLogMGFDiff_le_iterate {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (m : M) :
    gwLogMGFDiff H t n m ≤
      (Real.exp t - 1) *
        Real.exp (∑ i ∈ Finset.range n, (t + ∑ j ∈ Finset.range (i + 1),
          Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun m' ↦ gwLogMGFDiff H t j m'))) *
        (fun w ↦ Matrix.mulVec H w)^[n + 1] (fun _ ↦ 1) m := by
  induction n generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
    exact (gwLogMGFDiff_zero_eq H t m).le
  | succ n ih =>
    have hm_ne : (Finset.univ : Finset M).Nonempty := ⟨m, Finset.mem_univ m⟩
    let B (k : ℕ) : ℝ := t + ∑ j ∈ Finset.range (k + 1),
      Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m')
    have hstep : gwLogMGFDiff H t (n + 1) m ≤
        Real.exp (B n) * (Matrix.mulVec H (gwLogMGFDiff H t n)) m :=
      gwLogMGFDiff_succ_le hH ht n m
    have hvec : (Matrix.mulVec H (gwLogMGFDiff H t n)) m ≤
        (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
          (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m := by
      rw [Matrix.mulVec_apply, Function.iterate_succ_apply' (fun w ↦ Matrix.mulVec H w) (n + 1),
        Matrix.mulVec_apply]
      change ∑ m' : M, H m m' * gwLogMGFDiff H t n m' ≤
        (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
          ∑ m' : M, H m m' * (fun w ↦ Matrix.mulVec H w)^[n + 1] (fun _ ↦ 1) m'
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m' _ ↦ ?_
      have ihm' := ih m'
      have hsup_eq : ∀ j : ℕ, Finset.univ.sup' ⟨m', Finset.mem_univ m'⟩
          (fun m'' ↦ gwLogMGFDiff H t j m'') =
          Finset.univ.sup' hm_ne (fun m'' ↦ gwLogMGFDiff H t j m'') := fun _ ↦ rfl
      simp_rw [hsup_eq] at ihm'
      have hmul := mul_le_mul_of_nonneg_left ihm' (hH m m')
      linarith [show H m m' * ((Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
          (fun w ↦ Matrix.mulVec H w)^[n + 1] (fun _ ↦ 1) m') =
        (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
          (H m m' * (fun w ↦ Matrix.mulVec H w)^[n + 1] (fun _ ↦ 1) m') by ring]
    have hB_eq : Real.exp (B n) * ((Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
        (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m) =
        (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range (n + 1), B i) *
          (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m := by
      have hexp_sum : Real.exp (∑ i ∈ Finset.range (n + 1), B i) =
          Real.exp (B n) * Real.exp (∑ i ∈ Finset.range n, B i) := by
        rw [Finset.sum_range_succ, Real.exp_add, mul_comm]
      rw [hexp_sum]
      ring
    calc
      gwLogMGFDiff H t (n + 1) m ≤
          Real.exp (B n) * (Matrix.mulVec H (gwLogMGFDiff H t n)) m := hstep
      _ ≤ Real.exp (B n) * ((Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range n, B i) *
          (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m) :=
        mul_le_mul_of_nonneg_left hvec (Real.exp_pos _).le
      _ = (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range (n + 1), B i) *
          (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m := hB_eq

/-- Uniform exponential decay of consecutive finite-depth log-MGF differences
`gwLogMGFDiff H t n m` under subcritical Gelfand-class power decay `InGelfandClass H r K`. -/
theorem gwLogMGFDiff_le_of_mulVec_iterate_le {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : InGelfandClass H r K) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    ∀ n : ℕ, ∀ m : M, gwLogMGFDiff H t n m ≤ t * K * ((1 + r) / 2) ^ n := by
  have hK0 : 0 ≤ K := hGe.K_nonneg
  have hxi_le_log : t ≤ Real.log (1 / r) := ht_le.trans (hawkesXi_lt_log_inv hr0 hr1 hK0).le
  have hexp_le : Real.exp t - 1 ≤ t / r := exp_sub_one_le_div_mul hr0 ht0 hxi_le_log
  set r₁ : ℝ := (1 + r) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; linarith
  have h1mr₁_ne : 1 - r₁ ≠ 0 := (sub_pos.mpr hr₁_lt_one).ne'
  have h1mr_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hC_eq : hawkesC r K = 1 + K / (1 - r₁) := by
    rw [hawkesC_def]
    have h1mr₁ : 1 - r₁ = (1 - r) / 2 := by dsimp [r₁]; ring
    rw [h1mr₁, div_div_eq_mul_div, mul_comm K 2]
  have hlog_bd : Real.log r + t * hawkesC r K ≤ Real.log r₁ := by
    have h1 : t * hawkesC r K ≤ Real.log (r₁ / r) := by
      have hrat : (1 + r) / (2 * r) = r₁ / r := by dsimp [r₁]; ring
      have hC_pos : 0 < hawkesC r K := hawkesC_pos hr1 hK0
      have hmul := mul_le_mul_of_nonneg_right ht_le hC_pos.le
      rw [hawkesXi_def, div_mul_cancel₀ _ hC_pos.ne', hrat] at hmul
      exact hmul
    have hlog_div : Real.log (r₁ / r) = Real.log r₁ - Real.log r :=
      Real.log_div hr₁_pos.ne' hr0.ne'
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    rcases n with _ | n
    · simp only [pow_zero, mul_one]
      have h0 : gwLogMGFDiff H t 0 m = (Real.exp t - 1) * (Matrix.mulVec H (fun _ ↦ 1)) m :=
        gwLogMGFDiff_zero_eq H t m
      have hH1 : (Matrix.mulVec H (fun _ ↦ 1)) m ≤ K * r := by
        simpa [Function.iterate_one, pow_one] using
          hGe.mulVec_iterate_ones_apply_le (n := 1) le_rfl m
      have hnonneg : 0 ≤ (Matrix.mulVec H (fun _ ↦ 1)) m := by
        simpa [Function.iterate_one] using mulVec_iterate_ones_nonneg hH 1 m
      calc
        gwLogMGFDiff H t 0 m = (Real.exp t - 1) * (Matrix.mulVec H (fun _ ↦ 1)) m := h0
        _ ≤ (t / r) * (K * r) :=
          mul_le_mul hexp_le hH1 hnonneg (div_nonneg ht0 hr0.le)
        _ = t * K := by field_simp [hr0.ne']
    · have hm_ne : (Finset.univ : Finset M).Nonempty := ⟨m, Finset.mem_univ m⟩
      have hiter := gwLogMGFDiff_le_iterate hH ht0 (n + 1) m
      have hsum_bd : ∑ i ∈ Finset.range (n + 1), (t + ∑ j ∈ Finset.range (i + 1),
            Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m')) ≤
          ((n + 1 : ℕ) : ℝ) * (t * hawkesC r K) := by
        have hterm : ∀ i ∈ Finset.range (n + 1),
            t + ∑ j ∈ Finset.range (i + 1),
              Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m') ≤ t * hawkesC r K := by
          intro i hi
          have hi_lt : i < n + 1 := Finset.mem_range.mp hi
          have hinner : ∑ j ∈ Finset.range (i + 1),
              Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m') ≤
              ∑ j ∈ Finset.range (i + 1), t * K * r₁ ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < n + 1 := (Finset.mem_range.mp hj).trans_le hi_lt
            exact Finset.sup'_le _ _ fun m' _ ↦ ih j hj_lt m'
          have hgeom : ∑ j ∈ Finset.range (i + 1), t * K * r₁ ^ j ≤ t * K / (1 - r₁) := by
            rw [← Finset.mul_sum]
            have hsum_r₁ : ∑ j ∈ Finset.range (i + 1), r₁ ^ j = (1 - r₁ ^ (i + 1)) / (1 - r₁) := by
              rw [geom_sum_eq hr₁_lt_one.ne (i + 1)]
              have h_ne : r₁ - 1 ≠ 0 := sub_ne_zero.mpr hr₁_lt_one.ne
              field_simp [h_ne, h1mr₁_ne]
              ring
            have hle_inv : (1 - r₁ ^ (i + 1)) / (1 - r₁) ≤ 1 / (1 - r₁) := by
              refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr₁_lt_one).le
              linarith [pow_nonneg hr₁_pos.le (i + 1)]
            calc
              t * K * ∑ j ∈ Finset.range (i + 1), r₁ ^ j
                  ≤ t * K * (1 / (1 - r₁)) := by
                    rw [hsum_r₁]
                    exact mul_le_mul_of_nonneg_left hle_inv (mul_nonneg ht0 hK0)
              _ = t * K / (1 - r₁) := by ring
          calc
            t + ∑ j ∈ Finset.range (i + 1),
                Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m')
                ≤ t + t * K / (1 - r₁) := add_le_add le_rfl (hinner.trans hgeom)
            _ = t * hawkesC r K := by rw [hC_eq]; ring
        calc
          ∑ i ∈ Finset.range (n + 1), (t + ∑ j ∈ Finset.range (i + 1),
              Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m'))
              ≤ ∑ _i ∈ Finset.range (n + 1), (t * hawkesC r K) := Finset.sum_le_sum hterm
          _ = ((n + 1 : ℕ) : ℝ) * (t * hawkesC r K) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hexp_sum_bd : Real.exp (∑ i ∈ Finset.range (n + 1), (t + ∑ j ∈ Finset.range (i + 1),
            Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m'))) ≤
          Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) :=
        Real.exp_le_exp.mpr hsum_bd
      have hmat_bd : (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m ≤ K * r ^ (n + 2) :=
        hGe.mulVec_iterate_ones_apply_le (n := n + 2) (by omega) m
      have hmat_nonneg : 0 ≤ (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m :=
        mulVec_iterate_ones_nonneg hH (n + 2) m
      have hprod1 : (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range (n + 1),
            (t + ∑ j ∈ Finset.range (i + 1),
              Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m'))) *
            (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m ≤
          (t / r) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) * (K * r ^ (n + 2)) := by
        refine mul_le_mul ?_ hmat_bd hmat_nonneg
          (mul_nonneg (div_nonneg ht0 hr0.le) (Real.exp_pos _).le)
        exact mul_le_mul hexp_le hexp_sum_bd (Real.exp_pos _).le (div_nonneg ht0 hr0.le)
      have hr_pow_eq : r ^ (n + 2) = r * r ^ (n + 1) := by rw [pow_succ']
      have hpow_r : (t / r) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) * (K * r ^ (n + 2)) =
          t * K * (r ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K))) := by
        rw [hr_pow_eq]
        field_simp [hr0.ne']
      have hr_exp_eq : r ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) =
          Real.exp (((n + 1 : ℕ) : ℝ) * (Real.log r + t * hawkesC r K)) := by
        have hr_pow : r ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r) := by
          rw [Real.exp_nat_mul, Real.exp_log hr0]
        rw [hr_pow, ← Real.exp_add, ← mul_add]
      have hr₁_exp_eq : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r₁) = r₁ ^ (n + 1) := by
        rw [Real.exp_nat_mul, Real.exp_log hr₁_pos]
      have hle_r₁ : r ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) ≤
          r₁ ^ (n + 1) := by
        rw [hr_exp_eq, ← hr₁_exp_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg (n + 1)))
      calc
        gwLogMGFDiff H t (n + 1) m
            ≤ (Real.exp t - 1) * Real.exp (∑ i ∈ Finset.range (n + 1),
                (t + ∑ j ∈ Finset.range (i + 1),
                  Finset.univ.sup' hm_ne (fun m' ↦ gwLogMGFDiff H t j m'))) *
                (fun w ↦ Matrix.mulVec H w)^[n + 2] (fun _ ↦ 1) m := hiter
        _ ≤ (t / r) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K)) * (K * r ^ (n + 2)) := hprod1
        _ = t * K * (r ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (t * hawkesC r K))) := hpow_r
        _ ≤ t * K * r₁ ^ (n + 1) := mul_le_mul_of_nonneg_left hle_r₁ (mul_nonneg ht0 hK0)

/-- Depth-independent upper bound `gwLogMGF H t n m ≤ t * hawkesC r K` for `0 ≤ t ≤ hawkesXi r K`
under `InGelfandClass H r K` (`0 < r < 1`). -/
theorem gwLogMGF_le_of_mulVec_iterate_le {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : InGelfandClass H r K) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K)
    (n : ℕ) (m : M) :
    gwLogMGF H t n m ≤ t * hawkesC r K := by
  have hK0 : 0 ≤ K := hGe.K_nonneg
  set r₁ : ℝ := (1 + r) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; linarith
  have h1mr₁_ne : 1 - r₁ ≠ 0 := (sub_pos.mpr hr₁_lt_one).ne'
  have hC_eq : hawkesC r K = 1 + K / (1 - r₁) := by
    rw [hawkesC_def]
    have h1mr₁ : 1 - r₁ = (1 - r) / 2 := by dsimp [r₁]; ring
    rw [h1mr₁, div_div_eq_mul_div, mul_comm K 2]
  rw [gwLogMGF_eq_add_sum_gwLogMGFDiff]
  have hsum : ∑ j ∈ Finset.range n, gwLogMGFDiff H t j m ≤
      ∑ j ∈ Finset.range n, t * K * r₁ ^ j :=
    Finset.sum_le_sum fun j _ ↦ gwLogMGFDiff_le_of_mulVec_iterate_le hH hr0 hr1 hGe ht0 ht_le j m
  have hgeom : ∑ j ∈ Finset.range n, t * K * r₁ ^ j ≤ t * K / (1 - r₁) := by
    rw [← Finset.mul_sum]
    have hsum_r₁ : ∑ j ∈ Finset.range n, r₁ ^ j = (1 - r₁ ^ n) / (1 - r₁) := by
      rw [geom_sum_eq hr₁_lt_one.ne n]
      have h_ne : r₁ - 1 ≠ 0 := sub_ne_zero.mpr hr₁_lt_one.ne
      field_simp [h_ne, h1mr₁_ne]
      ring
    rw [hsum_r₁]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht0 hK0)
    calc
      (1 - r₁ ^ n) / (1 - r₁) ≤ 1 / (1 - r₁) := by
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr₁_lt_one).le
        linarith [pow_nonneg hr₁_pos.le n]
      _ = (1 - r₁)⁻¹ := one_div _
  calc
    t + ∑ j ∈ Finset.range n, gwLogMGFDiff H t j m
        ≤ t + t * K / (1 - r₁) := add_le_add le_rfl (hsum.trans hgeom)
    _ = t * hawkesC r K := by rw [hC_eq]; ring

/-- Almost-sure finiteness of `T ω` under `IsPoissonGWTree` when `H ∈ Ge(r, K)` with
`0 < r < 1`. -/
theorem ae_finite_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass H r K) :
    ∀ᵐ ω ∂P, (T ω).Finite := by
  have hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂ := hGW.1
  have hK0 : 0 ≤ K := hGe.K_nonneg
  let t : ℝ := hawkesXi r K
  have ht_pos : 0 < t := hawkesXi_pos hr0 hr1 hK0
  have hae := hGW.2.2.2.1
  have htree_level_fin : ∀ᵐ ω ∂P, ∀ k : ℕ, {u ∈ T ω | u.length = k}.Finite := by
    filter_upwards [hae] with ω ⟨_, _, hpre, hfin⟩ k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) fun u ⟨_, hu⟩ ↦
        List.length_eq_zero_iff.mp hu
    | succ k ih =>
      have hsub : {u ∈ T ω | u.length = k + 1} ⊆
          ⋃ u ∈ {u ∈ T ω | u.length = k},
            (fun i : ℕ ↦ u ++ [i]) '' {i : ℕ | u ++ [i] ∈ T ω} := by
        intro w ⟨hwT, hwlen⟩
        have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdrop : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        have hpar : w.dropLast ∈ T ω := hpre ⟨[w.getLast hne], hdrop⟩ hwT
        have hpar_len : w.dropLast.length = k := by
          rw [List.length_dropLast, hwlen]; omega
        refine mem_iUnion₂.mpr ⟨w.dropLast, ⟨hpar, hpar_len⟩, w.getLast hne, ?_, hdrop⟩
        change w.dropLast ++ [w.getLast hne] ∈ T ω
        rw [hdrop]; exact hwT
      exact Set.Finite.subset (ih.biUnion fun u hu ↦ (hfin u hu.1).image _) hsub
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) P := fun n ↦
    (measurable_of_countable (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (t * (k : ℝ))))).comp_aemeasurable
        (aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree hGW n)
  have hf_mono : ∀ᵐ ω ∂P, Monotone (fun n ↦ f n ω) := by
    filter_upwards [htree_level_fin] with ω hfin_lvl m n hmn
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ht_pos.le
    exact ulamHarrisClippedCard_mono hmn (finite_ulamHarrisClippedSet_of_levels hfin_lvl n)
  have hsup_lt : ∫⁻ ω, (⨆ n : ℕ, f n ω) ∂P < ⊤ := by
    rw [lintegral_iSup' hf_meas hf_mono]
    refine iSup_lt_iff.mpr ⟨ENNReal.ofReal (Real.exp (t * hawkesC r K)), ENNReal.ofReal_lt_top, ?_⟩
    intro n
    rw [lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (gwLogMGF_le_of_mulVec_iterate_le hH hr0 hr1 hGe ht_pos.le le_rfl n m₀))
  have hsup_ae_lt : ∀ᵐ ω ∂P, (⨆ n : ℕ, f n ω) < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup hf_meas) hsup_lt.ne
  filter_upwards [htree_level_fin, hsup_ae_lt] with ω hfin_lvl hsupω
  by_contra hinf
  have hinf' : (T ω).Infinite := hinf
  have htend : Tendsto (fun n ↦ ulamHarrisClippedCard n (T ω)) atTop atTop :=
    tendsto_ulamHarrisClippedCard_atTop_of_infinite hinf' hfin_lvl
  have htend_top : Tendsto (fun n ↦ f n ω) atTop (𝓝 ⊤) := by
    have hmul : Tendsto (fun n ↦ t * (ulamHarrisClippedCard n (T ω) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop ht_pos (tendsto_natCast_atTop_atTop.comp htend)
    exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hmul)
  have hsup_eq_top : (⨆ n : ℕ, f n ω) = ⊤ :=
    iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (ulamHarrisClippedCard_mono hmn (finite_ulamHarrisClippedSet_of_levels hfin_lvl n)))
        ht_pos.le))) htend_top
  exact hsupω.ne hsup_eq_top

/-- Measurability of `ω ↦ (T ω).ncard` modulo a `P`-null set when `(T ω).Finite` a.e. -/
theorem aemeasurable_ncard_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} {H : Matrix M M ℝ} {m₀ : M} {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M}
    (hGW : IsPoissonGWTree P H m₀ T tp) (hfin_ae : ∀ᵐ ω ∂P, (T ω).Finite) :
    AEMeasurable (fun ω ↦ (T ω).ncard) P := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ulamHarrisClippedCard n (T ω)) P :=
    fun n ↦ aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree hGW n
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ) hmeas ?_
  filter_upwards [hfin_ae] with ω hfinω
  obtain ⟨N, hN⟩ := ulamHarrisClippedCard_eq_ncard_of_finite hfinω
  exact tendsto_atTop_of_eventually_const fun n hn ↦ hN n hn

private lemma lintegral_exp_mul_ncard_le_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass H r K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp (t * hawkesC r K)) := by
  have hH := hGW.1
  have hfin_ae : ∀ᵐ ω ∂P, (T ω).Finite := ae_finite_of_isPoissonGWTree hGW hr0 hr1 hGe
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))) P :=
    fun n ↦ (measurable_of_countable (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (t * (k : ℝ))))).comp_aemeasurable
        (aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree hGW n)
  have htend : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))))) := by
    filter_upwards [hfin_ae] with ω hfinω
    obtain ⟨N, hN⟩ := ulamHarrisClippedCard_eq_ncard_of_finite hfinω
    exact tendsto_atTop_of_eventually_const fun n hn ↦ by rw [hN n hn]
  have hliminf := lintegral_liminf_le' (u := (atTop : Filter ℕ)) hmeas
  have hlim_eq : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) =
        Filter.liminf (fun n ↦
          ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))) atTop := by
    filter_upwards [htend] with ω htendω
    exact htendω.liminf_eq.symm
  calc
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ∂P
        = ∫⁻ ω, Filter.liminf (fun n ↦
            ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))) atTop ∂P :=
          lintegral_congr_ae hlim_eq
    _ ≤ Filter.liminf (fun n ↦
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P) atTop :=
        hliminf
    _ ≤ ENNReal.ofReal (Real.exp (t * hawkesC r K)) := by
        refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
        rw [lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (gwLogMGF_le_of_mulVec_iterate_le hH hr0 hr1 hGe ht0 ht_le n m₀))

/-- Integrability of `exp (t * (T ω).ncard)` under `IsPoissonGWTree` for `t ≤ hawkesXi r K`
when `H ∈ Ge(r, K)` with `0 < r < 1`. -/
theorem integrable_exp_mul_ncard_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass H r K)
    {t : ℝ} (ht_le : t ≤ hawkesXi r K) :
    Integrable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P := by
  have hfin_ae := ae_finite_of_isPoissonGWTree hGW hr0 hr1 hGe
  have hmeas : AEMeasurable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P :=
    (measurable_of_countable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))).comp_aemeasurable
      (aemeasurable_ncard_of_isPoissonGWTree hGW hfin_ae)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hEq : (fun ω ↦ ‖Real.exp (t * ((T ω).ncard : ℝ))‖ₑ) =
      fun ω ↦ ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) := by
    ext ω
    exact Real.eNorm_eq_ofReal (Real.exp_pos _).le
  rw [hEq]
  by_cases ht0 : 0 ≤ t
  · calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ∂P
          ≤ ENNReal.ofReal (Real.exp (t * hawkesC r K)) :=
        lintegral_exp_mul_ncard_le_of_isPoissonGWTree hGW hr0 hr1 hGe ht0 ht_le
      _ < ⊤ := ENNReal.ofReal_lt_top
  · push Not at ht0
    have hle1 : ∀ ω : Ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ≤ 1 := fun ω ↦
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg ht0.le (Nat.cast_nonneg _)))
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ∂P
          ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hle1
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top

/-- Exponential moment bound `∫ exp (t * (T ω).ncard) ∂P ≤ exp (t * hawkesC r K)` for
`0 ≤ t ≤ hawkesXi r K` under `IsPoissonGWTree` and `H ∈ Ge(r, K)` (`0 < r < 1`). -/
theorem integral_exp_mul_ncard_le_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass H r K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    ∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P ≤ Real.exp (t * hawkesC r K) := by
  have hint := integrable_exp_mul_ncard_of_isPoissonGWTree hGW hr0 hr1 hGe ht_le
  have hofReal : ENNReal.ofReal (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P) ≤
      ENNReal.ofReal (Real.exp (t * hawkesC r K)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lintegral_exp_mul_ncard_le_of_isPoissonGWTree hGW hr0 hr1 hGe ht0 ht_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hofReal

/-- Logarithmic exponential moment bound `log (∫ exp (t * (T ω).ncard) ∂P) ≤ t * hawkesC r K`
for `0 ≤ t ≤ hawkesXi r K` under `IsPoissonGWTree` and `H ∈ Ge(r, K)` (`0 < r < 1`). -/
theorem log_integral_exp_mul_ncard_le_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass H r K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    Real.log (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P) ≤ t * hawkesC r K := by
  have hint := integrable_exp_mul_ncard_of_isPoissonGWTree hGW hr0 hr1 hGe ht_le
  have hpos : 0 < ∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (IsProbabilityMeasure.ne_zero P)
  calc
    Real.log (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P)
        ≤ Real.log (Real.exp (t * hawkesC r K)) :=
      Real.log_le_log hpos
        (integral_exp_mul_ncard_le_of_isPoissonGWTree hGW hr0 hr1 hGe ht0 ht_le)
    _ = t * hawkesC r K := Real.log_exp _

end GelfandBounds

/-! ### 2. Univariate fixed-point characterization -/

section UnivariateFixedPoint

private lemma gwLogMGF_univariate_succ {M : Type*} [Fintype M] [Subsingleton M]
    (H : Matrix M M ℝ) (m₀ : M) (t : ℝ) (n : ℕ) :
    gwLogMGF H t (n + 1) m₀ = t + H m₀ m₀ * (Real.exp (gwLogMGF H t n m₀) - 1) := by
  rw [gwLogMGF_succ]
  have huniv : (Finset.univ : Finset M) = {m₀} := by
    ext m; simp [Subsingleton.elim m m₀]
  rw [huniv, Finset.sum_singleton]

private lemma ae_finite_of_subsingleton {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    [Subsingleton M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (hH_lt : H m₀ m₀ < 1) :
    ∀ᵐ ω ∂P, (T ω).Finite := by
  have hGe : InGelfandClass H (H m₀ m₀) 1 :=
    inGelfandClass_of_subsingleton_of_nonneg (hGW.1 m₀ m₀)
  rcases eq_or_lt_of_le (hGW.1 m₀ m₀) with h0 | hr0
  · exact ae_finite_of_isPoissonGWTree hGW (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (hGe.mono (by linarith) le_rfl)
  · exact ae_finite_of_isPoissonGWTree hGW hr0 hH_lt hGe

private lemma lintegral_exp_mul_ncard_eq_iSup_of_subsingleton {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] [Subsingleton M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ}
    {m₀ : M} {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (hH_lt : H m₀ m₀ < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) ∂P =
      ⨆ n : ℕ, ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀)) := by
  have hfin_ae := ae_finite_of_subsingleton hGW hH_lt
  have htree_level_fin : ∀ᵐ ω ∂P, ∀ k : ℕ, {u ∈ T ω | u.length = k}.Finite := by
    filter_upwards [hGW.2.2.2.1] with ω ⟨_, _, hpre, hfin⟩ k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) fun u ⟨_, hu⟩ ↦
        List.length_eq_zero_iff.mp hu
    | succ k ih =>
      have hsub : {u ∈ T ω | u.length = k + 1} ⊆
          ⋃ u ∈ {u ∈ T ω | u.length = k},
            (fun i : ℕ ↦ u ++ [i]) '' {i : ℕ | u ++ [i] ∈ T ω} := by
        intro w ⟨hwT, hwlen⟩
        have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdrop : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        have hpar : w.dropLast ∈ T ω := hpre ⟨[w.getLast hne], hdrop⟩ hwT
        have hpar_len : w.dropLast.length = k := by
          rw [List.length_dropLast, hwlen]; omega
        refine mem_iUnion₂.mpr ⟨w.dropLast, ⟨hpar, hpar_len⟩, w.getLast hne, ?_, hdrop⟩
        change w.dropLast ++ [w.getLast hne] ∈ T ω
        rw [hdrop]; exact hwT
      exact Set.Finite.subset (ih.biUnion fun u hu ↦ (hfin u hu.1).image _) hsub
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)))
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) P := fun n ↦
    (measurable_of_countable (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (t * (k : ℝ))))).comp_aemeasurable
        (aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree hGW n)
  have hf_mono : ∀ᵐ ω ∂P, Monotone (fun n ↦ f n ω) := by
    filter_upwards [htree_level_fin] with ω hfin_lvl m n hmn
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (ulamHarrisClippedCard_mono hmn
        (finite_ulamHarrisClippedSet_of_levels hfin_lvl n))) ht))
  have hsup_eq : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))) = ⨆ n : ℕ, f n ω := by
    filter_upwards [hfin_ae, htree_level_fin] with ω hfinω hfin_lvl
    obtain ⟨N, hN⟩ := ulamHarrisClippedCard_eq_ncard_of_finite hfinω
    have htend : Tendsto (fun n ↦ f n ω) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (t * ((T ω).ncard : ℝ))))) :=
      tendsto_atTop_of_eventually_const fun n hn ↦ by dsimp only [f]; rw [hN n hn]
    exact (iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (ulamHarrisClippedCard_mono hmn (finite_ulamHarrisClippedSet_of_levels hfin_lvl n)))
        ht))) htend).symm
  rw [lintegral_congr_ae hsup_eq, lintegral_iSup' hf_meas hf_mono]
  refine iSup_congr fun n ↦ ?_
  exact lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n

/-- On a `Subsingleton` type space with `0 < t`, the clipped exponential moment supremum
`⨆ n, ∫⁻ ω, ofReal (exp (t * ulamHarrisClippedCard n (T ω))) ∂P` is finite if and only if there
exists `x > 0` solving `x = t + α * (exp x - 1)`. -/
theorem lintegral_exp_mul_ulamHarrisClippedCard_lt_top_iff_exists_fixedPoint
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Subsingleton M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    {t : ℝ} (ht : 0 < t) :
    (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal
        (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P) < ⊤ ↔
      ∃ x > 0, x = t + H m₀ m₀ * (Real.exp x - 1) := by
  set α : ℝ := H m₀ m₀
  have hα0 : 0 ≤ α := hGW.1 m₀ m₀
  have hH_nonneg : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂ := hGW.1
  have hlint_eq : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P =
        ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀)) :=
    fun n ↦ lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n
  simp_rw [hlint_eq]
  have hg_mono : Monotone (fun n ↦ gwLogMGF H t n m₀) :=
    fun m n hmn ↦ gwLogMGF_mono_depth hH_nonneg ht.le hmn m₀
  constructor
  · intro hlt
    have hbdd_exp : BddAbove (Set.range fun n ↦ Real.exp (gwLogMGF H t n m₀)) := by
      obtain ⟨b, hb_lt, hb_le⟩ := iSup_lt_iff.mp hlt
      refine ⟨b.toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hb_lt.ne).mp (hb_le n)
    have hbdd : BddAbove (Set.range fun n ↦ gwLogMGF H t n m₀) := by
      obtain ⟨C, hC⟩ := hbdd_exp
      refine ⟨Real.log (max C 1), ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 : Real.exp (gwLogMGF H t n m₀) ≤ max C 1 :=
        (hC ⟨n, rfl⟩).trans (le_max_left _ _)
      calc
        gwLogMGF H t n m₀ = Real.log (Real.exp (gwLogMGF H t n m₀)) := (Real.log_exp _).symm
        _ ≤ Real.log (max C 1) := Real.log_le_log (Real.exp_pos _) h1
    set L : ℝ := ⨆ n : ℕ, gwLogMGF H t n m₀
    have hL_pos : 0 < L := by
      calc
        0 < t := ht
        _ = gwLogMGF H t 0 m₀ := (gwLogMGF_zero H t m₀).symm
        _ ≤ L := le_ciSup hbdd 0
    have htend : Tendsto (fun n ↦ gwLogMGF H t n m₀) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hg_mono hbdd
    have htend_rhs : Tendsto (fun n ↦ t + α * (Real.exp (gwLogMGF H t n m₀) - 1)) atTop
        (𝓝 (t + α * (Real.exp L - 1))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((Real.continuous_exp.continuousAt.tendsto.comp htend).sub tendsto_const_nhds))
    have htend_lhs : Tendsto (fun n ↦ gwLogMGF H t (n + 1) m₀) atTop (𝓝 L) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have hrec : (fun n ↦ gwLogMGF H t (n + 1) m₀) =
        fun n ↦ t + α * (Real.exp (gwLogMGF H t n m₀) - 1) :=
      funext fun n ↦ gwLogMGF_univariate_succ H m₀ t n
    rw [hrec] at htend_lhs
    exact ⟨L, hL_pos, tendsto_nhds_unique htend_lhs htend_rhs⟩
  · rintro ⟨x, hx_pos, hx_eq⟩
    have hle : ∀ n : ℕ, gwLogMGF H t n m₀ ≤ x := by
      intro n
      induction n with
      | zero =>
        rw [gwLogMGF_zero, hx_eq]
        have hexp : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx_pos.le)
        linarith [mul_nonneg hα0 hexp]
      | succ n ih =>
        rw [gwLogMGF_univariate_succ, hx_eq]
        have hexp : Real.exp (gwLogMGF H t n m₀) - 1 ≤ Real.exp x - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr ih) 1
        linarith [mul_le_mul_of_nonneg_left hexp hα0]
    refine iSup_lt_iff.mpr ⟨ENNReal.ofReal (Real.exp x), ENNReal.ofReal_lt_top, fun n ↦ ?_⟩
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hle n))

/-- On a `Subsingleton` type space with `0 ≤ α < 1` and `0 < t`, `exp (t * (T ω).ncard)` is
`P`-integrable if and only if there exists `x > 0` solving `x = t + α * (exp x - 1)`. -/
theorem integrable_exp_mul_ncard_iff_exists_fixedPoint
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Subsingleton M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (hH_lt : H m₀ m₀ < 1) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P ↔
      ∃ x > 0, x = t + H m₀ m₀ * (Real.exp x - 1) := by
  have hfin_ae := ae_finite_of_subsingleton hGW hH_lt
  have hlint_eq := lintegral_exp_mul_ncard_eq_iSup_of_subsingleton hGW hH_lt ht.le
  have hmeas_ncard : AEMeasurable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P :=
    (measurable_of_countable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))).comp_aemeasurable
      (aemeasurable_ncard_of_isPoissonGWTree hGW hfin_ae)
  have hint_iff : Integrable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P ↔
      (⨆ n : ℕ, ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀))) < ⊤ := by
    rw [← hlint_eq]
    constructor
    · intro h
      have hfint := h.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfint
      simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hfint
    · intro hlt
      refine ⟨hmeas_ncard.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlt
  have hsub : (⨆ n : ℕ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P) =
      ⨆ n : ℕ, ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀)) :=
    iSup_congr fun n ↦ lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n
  rw [hint_iff, ← hsub]
  exact lintegral_exp_mul_ulamHarrisClippedCard_lt_top_iff_exists_fixedPoint hGW ht

/-- On a `Subsingleton` type space with `0 ≤ α < 1` and `0 < t`, whenever `x = t + α * (exp x - 1)`
has a positive solution, `log (∫ exp (t * (T ω).ncard) ∂P)` equals the smallest positive solution
`sInf {x : ℝ | 0 < x ∧ x = t + α * (exp x - 1)}`. -/
theorem log_integral_exp_mul_ncard_eq_sInf_fixedPoint
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Subsingleton M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (hH_lt : H m₀ m₀ < 1) {t : ℝ} (ht : 0 < t)
    (hex : ∃ x > 0, x = t + H m₀ m₀ * (Real.exp x - 1)) :
    Real.log (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P) =
      sInf {x : ℝ | 0 < x ∧ x = t + H m₀ m₀ * (Real.exp x - 1)} := by
  have hint : Integrable (fun ω ↦ Real.exp (t * ((T ω).ncard : ℝ))) P :=
    (integrable_exp_mul_ncard_iff_exists_fixedPoint hGW hH_lt ht).mpr hex
  have hα0 : 0 ≤ H m₀ m₀ := hGW.1 m₀ m₀
  have hS_ne : {x : ℝ | 0 < x ∧ x = t + H m₀ m₀ * (Real.exp x - 1)}.Nonempty := by
    rcases hex with ⟨x, hx0, hxeq⟩
    exact ⟨x, hx0, hxeq⟩
  have hS_bdd : BddBelow {x : ℝ | 0 < x ∧ x = t + H m₀ m₀ * (Real.exp x - 1)} :=
    ⟨0, fun x hx ↦ hx.1.le⟩
  have hle_all : ∀ x ∈ {x : ℝ | 0 < x ∧ x = t + H m₀ m₀ * (Real.exp x - 1)},
      ∀ n : ℕ, gwLogMGF H t n m₀ ≤ x := by
    intro x ⟨hx_pos, hx_eq⟩ n
    induction n with
    | zero =>
      rw [gwLogMGF_zero, hx_eq]
      linarith [mul_nonneg hα0 (sub_nonneg.mpr (Real.one_le_exp hx_pos.le))]
    | succ n ih =>
      rw [gwLogMGF_univariate_succ, hx_eq]
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr ih) 1) hα0]
  have hbdd_g : BddAbove (Set.range fun n ↦ gwLogMGF H t n m₀) := by
    rcases hex with ⟨x, hx0, hxeq⟩
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hle_all x ⟨hx0, hxeq⟩ n
  set L : ℝ := ⨆ n : ℕ, gwLogMGF H t n m₀
  have hg_mono : Monotone (fun n ↦ gwLogMGF H t n m₀) :=
    fun m n hmn ↦ gwLogMGF_mono_depth hGW.1 ht.le hmn m₀
  have hL_pos : 0 < L := lt_of_lt_of_le ht (by rw [← gwLogMGF_zero H t m₀]; exact le_ciSup hbdd_g 0)
  have htend : Tendsto (fun n ↦ gwLogMGF H t n m₀) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hg_mono hbdd_g
  have htend_rhs : Tendsto (fun n ↦ t + H m₀ m₀ * (Real.exp (gwLogMGF H t n m₀) - 1)) atTop
      (𝓝 (t + H m₀ m₀ * (Real.exp L - 1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((Real.continuous_exp.continuousAt.tendsto.comp htend).sub tendsto_const_nhds))
  have htend_lhs : Tendsto (fun n ↦ gwLogMGF H t (n + 1) m₀) atTop (𝓝 L) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hrec : (fun n ↦ gwLogMGF H t (n + 1) m₀) =
      fun n ↦ t + H m₀ m₀ * (Real.exp (gwLogMGF H t n m₀) - 1) :=
    funext fun n ↦ gwLogMGF_univariate_succ H m₀ t n
  rw [hrec] at htend_lhs
  have hL_eq : L = t + H m₀ m₀ * (Real.exp L - 1) := tendsto_nhds_unique htend_lhs htend_rhs
  have hL_sInf : L = sInf {x : ℝ | 0 < x ∧ x = t + H m₀ m₀ * (Real.exp x - 1)} :=
    le_antisymm (le_csInf hS_ne fun x hx ↦ ciSup_le fun n ↦ hle_all x hx n)
      (csInf_le hS_bdd ⟨hL_pos, hL_eq⟩)
  have hlint := lintegral_exp_mul_ncard_eq_iSup_of_subsingleton hGW hH_lt ht.le
  have hofReal_int : ENNReal.ofReal (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P) =
      ENNReal.ofReal (Real.exp L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      hlint]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_ciSup hbdd_g n))
    · have htend_exp : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp L))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp htend)
      have hsup_eq : (⨆ n : ℕ, ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀))) =
          ENNReal.ofReal (Real.exp L) :=
        iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (hg_mono hmn))) htend_exp
      rw [hsup_eq]
  have hint_eq : ∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P = Real.exp L :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp hofReal_int
  rw [hint_eq, Real.log_exp, hL_sInf]

end UnivariateFixedPoint

end Papers.arxiv_2505_15253


