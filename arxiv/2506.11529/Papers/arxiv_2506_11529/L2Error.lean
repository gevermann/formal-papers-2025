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

public import Papers.arxiv_2506_11529.LegendreConvergence

/-!
# Error Estimates for the Truncated Legendre Method in the $L^2$ Metric (Section 3)

Formalizes Section 3 of Kyselov (2025): the $L^2([-1, 1])$ truncation error bound, the $\ell_p$
data-perturbation error bound in $L^2([-1, 1])$, the combined $L^2([-1, 1])$ error bound under
optimal truncation
parameter selection $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$, and the accuracy /
information-complexity summary on $W_s^\mu$.

## Main declarations

* `Papers.arxiv_2506_11529.l2TruncConst`,
  `Papers.arxiv_2506_11529.l2PertConst`,
  `Papers.arxiv_2506_11529.l2TotalConst`: explicit positive constants in the $L^2([-1, 1])$
  error estimates.
* `Papers.arxiv_2506_11529.l2_truncation_error_bound`: Lemma `\label{lemma_BoundErrHC}`.
* `Papers.arxiv_2506_11529.l2_perturbation_error_bound`: Lemma `\label{lemma_BoundPertHC}`.
* `Papers.arxiv_2506_11529.l2_total_error_bound`: Theorem `\label{Th1}`.
* `Papers.arxiv_2506_11529.l2_truncation_accuracy_and_complexity`: Corollary `\label{Cor1}`.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 3 (lines 366–510).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_11529

open scoped ENNReal
open Filter MeasureTheory

public section

noncomputable section

/-- Explicit constant in Lemma `\label{lemma_BoundErrHC}` for $1 \le s < \infty$ and
$\mu > 2r - 1/s + 1/2$. -/
@[expose] def l2TruncConst (r : ℕ) (s μ : ℝ) : ℝ :=
  2 ^ (r + 1) * weightedTailConst s μ (2 * (r : ℝ) - 3 / 2) *
    Real.sqrt (4 + 1 / (μ - 2 * (r : ℝ) + 1 / s - 1 / 2))

/-- Definitional unfolding of `l2TruncConst`. -/
lemma l2TruncConst_def (r : ℕ) (s μ : ℝ) :
    l2TruncConst r s μ =
      2 ^ (r + 1) * weightedTailConst s μ (2 * (r : ℝ) - 3 / 2) *
        Real.sqrt (4 + 1 / (μ - 2 * (r : ℝ) + 1 / s - 1 / 2)) := rfl

/-- Positivity of `l2TruncConst` when $1 \le s$ and $\mu > 2r - 1/s + 1/2$. -/
theorem l2TruncConst_pos (r : ℕ) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) : 0 < l2TruncConst r s μ := by
  rw [l2TruncConst_def]
  have h1 : 0 < weightedTailConst s μ (2 * (r : ℝ) - 3 / 2) :=
    weightedTailConst_pos hs (by linarith)
  have h2 : 0 < 4 + 1 / (μ - 2 * (r : ℝ) + 1 / s - 1 / 2) := by
    have : 0 < μ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
    positivity
  exact mul_pos (mul_pos (by positivity) h1) (Real.sqrt_pos.mpr h2)

/-- Explicit constant $2^{r + 2} C_{\mathrm{pert}}(p, 2r - 3/2)$ in Lemma
`\label{lemma_BoundPertHC}`. -/
@[expose] def l2PertConst (r : ℕ) (p : ℝ≥0∞) : ℝ :=
  2 ^ (r + 2) * pertSumConst p (2 * (r : ℝ) - 3 / 2)

/-- Definitional unfolding of `l2PertConst`. -/
lemma l2PertConst_def (r : ℕ) (p : ℝ≥0∞) :
    l2PertConst r p = 2 ^ (r + 2) * pertSumConst p (2 * (r : ℝ) - 3 / 2) := rfl

/-- Positivity of `l2PertConst`. -/
theorem l2PertConst_pos (r : ℕ) (p : ℝ≥0∞) : 0 < l2PertConst r p := by
  rw [l2PertConst_def]
  exact mul_pos (by positivity) (pertSumConst_pos p _)

/-- Explicit constant in Theorem `\label{Th1}` for $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ with
asymptotic constants $c_1, c_2$. -/
@[expose] def l2TotalConst (r : ℕ) (s μ c₁ c₂ : ℝ) (p : ℝ≥0∞) : ℝ :=
  max (l2TruncConst r s μ) (l2PertConst r p) *
    (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 1 / 2))

/-- Definitional unfolding of `l2TotalConst`. -/
lemma l2TotalConst_def (r : ℕ) (s μ c₁ c₂ : ℝ) (p : ℝ≥0∞) :
    l2TotalConst r s μ c₁ c₂ p =
      max (l2TruncConst r s μ) (l2PertConst r p) *
        (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 1 / 2)) := rfl

/-- Positivity of `l2TotalConst`. -/
theorem l2TotalConst_pos (r : ℕ) {s μ c₁ c₂ : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < l2TotalConst r s μ c₁ c₂ p := by
  rw [l2TotalConst_def]
  exact mul_pos (lt_of_lt_of_le (l2TruncConst_pos r hs hμ) (le_max_left _ _))
    (add_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _))

private lemma iteratedLegendreCoeff_le_rpow {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    iteratedLegendreCoeff r k l ≤
      2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
  by_cases hkl : k < l + r
  · rw [iteratedLegendreCoeff_eq_zero_of_gt hkl]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedLegendreCoeff_succ_eq_weight]
  have hsqrt_k : Real.sqrt ((k : ℝ) + 1 / 2) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
  have hw_le : iteratedLegendreWeight (s + 1) k l ≤ (k : ℝ) ^ (2 * s) := by
    simpa [show 2 * (s + 1) - 2 = 2 * s by omega] using
      iteratedLegendreWeight_le_pow (by omega : 1 ≤ s + 1) k l
  calc 2 ^ (s + 1) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
        iteratedLegendreWeight (s + 1) k l
      ≤ 2 ^ (s + 1) * (2 * (k : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt ((l : ℝ) + 1 / 2) *
          (k : ℝ) ^ (2 * s) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_k
          (by positivity)) (Real.sqrt_nonneg _)) hw_le
          (iteratedLegendreWeight_nonneg _ _ _) (by positivity)
    _ = 2 ^ (s + 1 + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
          ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ ((2 * s : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, pow_succ (2 : ℝ) (s + 1)]; ring
    _ = 2 ^ (s + 1 + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
          (k : ℝ) ^ (2 * ((s + 1 : ℕ) : ℝ) - 3 / 2) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < k)]
        congr 2; push_cast; ring

private lemma eLpNormReal_two_sq_eq_intervalIntegral {g : ℝ → ℝ}
    (hg : MemLp g 2 intervalMeasure) :
    (eLpNormReal g 2) ^ 2 = ∫ t in (-1 : ℝ)..1, (g t) ^ 2 := by
  rw [eLpNormReal_def]
  have hnorm := hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hnn : 0 ≤ ∫ t, ‖g t‖ ^ (2 : ℝ≥0∞).toReal ∂intervalMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hnorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn, ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma l2_partial_diff_bound {r N M : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (hNM : N ≤ M)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r M f).eval t -
          (truncationLegendreDerivExact r N f).eval t) 2 ≤
      l2TruncConst r s μ * weightedWienerNorm s μ f *
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  let g_NM : ℝ → ℝ := fun t ↦
    (truncationLegendreDerivExact r M f).eval t - (truncationLegendreDerivExact r N f).eval t
  have hg_cont : Continuous g_NM :=
    ((truncationLegendreDerivExact r M f).continuous).sub
      (truncationLegendreDerivExact r N f).continuous
  have hg_mem2 : MemLp g_NM 2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    exact (memLp_top_of_bound (hg_cont.aestronglyMeasurable) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent (by norm_num)
  have hg_eq_sum : ∀ t : ℝ, g_NM t =
      ∑ k ∈ Finset.Ioc N M, fourierLegendreCoeff f k *
        ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) := by
    intro t
    dsimp [g_NM]
    rw [truncationLegendreDerivExact_def, truncationLegendreDerivExact_def,
      truncationLegendreDeriv_eval, truncationLegendreDeriv_eval]
    have hsplit : Finset.Icc r M = Finset.Icc r N ∪ Finset.Ioc (max (r - 1) N) M := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, max_lt_iff]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega), add_sub_cancel_left]
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt (le_max_right (r - 1) N) (Finset.mem_Ioc.mp hk).1,
        (Finset.mem_Ioc.mp hk).2⟩) fun k hk1 hk2 ↦ ?_
    have hkr : k < r := by rw [Finset.mem_Ioc] at hk1 hk2; omega
    simp [Polynomial.iterate_derivative_eq_zero (by rw [natDegree_orthonormalLegendre]; exact hkr)]
  let α : ℝ := -μ + 2 * (r : ℝ) - 1 / s + 1 / 2
  have hα_neg : α < 0 := by dsimp [α]; linarith
  let C_tail : ℝ := weightedTailConst s μ (2 * (r : ℝ) - 3 / 2)
  have hC_tail_pos : 0 < C_tail := weightedTailConst_pos hs (by linarith)
  let W : ℝ := weightedWienerNorm s μ f
  have hW_nn : 0 ≤ W := weightedWienerNorm_nonneg s μ f
  have hinner_sq : ∀ l ∈ Finset.range (M + 1),
      (∑ k ∈ Finset.Ioc N M, fourierLegendreCoeff f k * iteratedLegendreCoeff r k l) ^ 2 ≤
        2 ^ (2 * r + 2) * C_tail ^ 2 * W ^ 2 *
          (((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))) := by
    intro l _
    let K_l : ℕ := max N (l + r - 1)
    have hKl_ge1 : 1 ≤ K_l := le_trans hN (le_max_left _ _)
    have hsum_le : |∑ k ∈ Finset.Ioc N M,
        fourierLegendreCoeff f k * iteratedLegendreCoeff r k l| ≤
        2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
          ∑' k : ℕ, (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) *
            |fourierLegendreCoeff f k| else 0) := by
      have hsumm_if : Summable (fun k : ℕ ↦
          if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * |fourierLegendreCoeff f k| else 0) :=
        (weighted_tail_sum_le hs (β := 2 * (r : ℝ) - 3 / 2) (by linarith)
          ((memWeightedWiener_iff s μ f).mp hf).2 hKl_ge1).1
      have hfin_le : ∑ k ∈ Finset.Ioc N M,
          |fourierLegendreCoeff f k| * iteratedLegendreCoeff r k l ≤
          2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
            ∑ k ∈ Finset.Ioc N M,
              (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) *
                |fourierLegendreCoeff f k| else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkN : N < k := (Finset.mem_Ioc.mp hk).1
        by_cases hkl : k < l + r
        · rw [iteratedLegendreCoeff_eq_zero_of_gt hkl, mul_zero]
          split_ifs
          · exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _))
          · exact mul_nonneg (by positivity) le_rfl
        · have hKl_lt : K_l < k := by dsimp [K_l]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hKl_lt h]
          calc |fourierLegendreCoeff f k| * iteratedLegendreCoeff r k l
              ≤ |fourierLegendreCoeff f k| *
                  (2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
                    (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) :=
                mul_le_mul_of_nonneg_left (iteratedLegendreCoeff_le_rpow hr k l) (abs_nonneg _)
            _ = 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
                  ((k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * |fourierLegendreCoeff f k|) := by ring
      have htsum_ge : ∑ k ∈ Finset.Ioc N M,
          (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * |fourierLegendreCoeff f k| else 0) ≤
          ∑' k : ℕ, (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) *
            |fourierLegendreCoeff f k| else 0) :=
        hsumm_if.sum_le_tsum (Finset.Ioc N M) fun k _ ↦ by
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _)
          · exact le_rfl
      calc |∑ k ∈ Finset.Ioc N M, fourierLegendreCoeff f k * iteratedLegendreCoeff r k l|
          ≤ ∑ k ∈ Finset.Ioc N M, |fourierLegendreCoeff f k * iteratedLegendreCoeff r k l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Ioc N M, |fourierLegendreCoeff f k| * iteratedLegendreCoeff r k l := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (iteratedLegendreCoeff_nonneg r k l)]
        _ ≤ 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              ∑ k ∈ Finset.Ioc N M, (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) *
                |fourierLegendreCoeff f k| else 0) := hfin_le
        _ ≤ 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              ∑' k : ℕ, (if K_l < k then (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) *
                |fourierLegendreCoeff f k| else 0) :=
            mul_le_mul_of_nonneg_left htsum_ge (by positivity)
    have htail_Kl := (weighted_tail_sum_le hs (β := 2 * (r : ℝ) - 3 / 2) (by linarith)
      ((memWeightedWiener_iff s μ f).mp hf).2 hKl_ge1).2
    rw [← weightedWienerNorm_def] at htail_Kl
    have hexp_Kl : (2 * (r : ℝ) - 3 / 2) - μ + 1 - 1 / s = α - 1 := by dsimp [α]; ring
    rw [hexp_Kl] at htail_Kl
    have habs_bd : |∑ k ∈ Finset.Ioc N M,
        fourierLegendreCoeff f k * iteratedLegendreCoeff r k l| ≤
        2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * C_tail * W * (K_l : ℝ) ^ (α - 1) := by
      calc _ ≤ 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              (C_tail * W * (K_l : ℝ) ^ (α - 1)) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left htail_Kl (by positivity))
        _ = _ := by ring
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs_bd 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega,
      ← Real.rpow_natCast ((K_l : ℝ) ^ (α - 1)) 2, ← Real.rpow_mul (Nat.cast_nonneg K_l),
      show (α - 1) * ((2 : ℕ) : ℝ) = 2 * (α - 1) by push_cast; ring]
    ring
  have hrange_split : Finset.range (M + 1) = Finset.range (N + 1) ∪ Finset.Icc (N + 1) M := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hpart1 : ∑ l ∈ Finset.range (N + 1),
      ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
      4 * (N : ℝ) ^ (2 * α) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hterm : ∀ l ∈ Finset.range (N + 1),
        ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
          2 * (N : ℝ) * (N : ℝ) ^ (2 * (α - 1)) := by
      intro l hl
      have hlN : (l : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by have := Finset.mem_range.mp hl; omega)
      have hl_bd : (l : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) := by linarith
      have hK_ge : (N : ℝ) ≤ ((max N (l + r - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      have hrpow_le : ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
          (N : ℝ) ^ (2 * (α - 1)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hK_ge (by linarith)
      exact mul_le_mul hl_bd hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc ∑ l ∈ Finset.range (N + 1),
            ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))
        ≤ ∑ _ ∈ Finset.range (N + 1), 2 * (N : ℝ) * (N : ℝ) ^ (2 * (α - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((N + 1 : ℕ) : ℝ) * (2 * (N : ℝ) * (N : ℝ) ^ (2 * (α - 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ) * (N : ℝ) ^ (2 * (α - 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; linarith
      _ = 4 * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (2 * (α - 1))) := by
          rw [Real.rpow_two]; ring
      _ = 4 * (N : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hpart2 : ∑ l ∈ Finset.Icc (N + 1) M,
      ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
      (1 / (-α)) * (N : ℝ) ^ (2 * α) := by
    have hterm : ∀ l ∈ Finset.Icc (N + 1) M,
        ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
          2 * (l : ℝ) ^ (2 * α - 1) := by
      intro l hl
      have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) :=
        Nat.one_le_cast.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
      have hl_bd : (l : ℝ) + 1 / 2 ≤ 2 * (l : ℝ) := by linarith
      have hK_ge : (l : ℝ) ≤ ((max N (l + r - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans (by omega : l ≤ l + r - 1) (le_max_right _ _))
      have hrpow_le : ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) ≤
          (l : ℝ) ^ (2 * (α - 1)) :=
        Real.rpow_le_rpow_of_nonpos hl_pos hK_ge (by linarith)
      calc ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))
          ≤ (2 * (l : ℝ)) * (l : ℝ) ^ (2 * (α - 1)) :=
            mul_le_mul hl_bd hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = 2 * ((l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (2 * (α - 1))) := by rw [Real.rpow_one]; ring
        _ = 2 * (l : ℝ) ^ (2 * α - 1) := by
            rw [← Real.rpow_add hl_pos]; congr 2; ring
    have htail_l := sum_Icc_rpow_le_of_lt_neg_one (α := 2 * α - 1) (by linarith) hN M
    have hexp_l : 2 * α - 1 + 1 = 2 * α := by ring
    have hden_l : -(2 * α) = 2 * (-α) := by ring
    rw [hexp_l, hden_l] at htail_l
    calc ∑ l ∈ Finset.Icc (N + 1) M,
            ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))
        ≤ ∑ l ∈ Finset.Icc (N + 1) M, 2 * (l : ℝ) ^ (2 * α - 1) := Finset.sum_le_sum hterm
      _ = 2 * ∑ l ∈ Finset.Icc (N + 1) M, (l : ℝ) ^ (2 * α - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((N : ℝ) ^ (2 * α) / (2 * (-α))) :=
          mul_le_mul_of_nonneg_left htail_l (by norm_num)
      _ = (1 / (-α)) * (N : ℝ) ^ (2 * α) := by
          have hα_ne : -α ≠ 0 := by linarith
          field_simp [hα_ne]
  have hsq_bd : (eLpNormReal g_NM 2) ^ 2 ≤
      (l2TruncConst r s μ * W * (N : ℝ) ^ α) ^ 2 := by
    rw [eLpNormReal_two_sq_eq_intervalIntegral hg_mem2]
    simp_rw [hg_eq_sum]
    rw [integral_sq_sum_iterate_derivative_orthonormalLegendre r (Finset.Ioc N M)
      (fourierLegendreCoeff f) M (fun k hk ↦ (Finset.mem_Ioc.mp hk).2)]
    calc ∑ l ∈ Finset.range (M + 1),
            (∑ k ∈ Finset.Ioc N M, fourierLegendreCoeff f k * iteratedLegendreCoeff r k l) ^ 2
        ≤ ∑ l ∈ Finset.range (M + 1),
            2 ^ (2 * r + 2) * C_tail ^ 2 * W ^ 2 *
              (((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))) :=
          Finset.sum_le_sum hinner_sq
      _ = 2 ^ (2 * r + 2) * C_tail ^ 2 * W ^ 2 *
            ∑ l ∈ Finset.range (M + 1),
              ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 ^ (2 * r + 2) * C_tail ^ 2 * W ^ 2 *
            ((∑ l ∈ Finset.range (N + 1),
                ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))) +
              ∑ l ∈ Finset.Icc (N + 1) M,
                ((l : ℝ) + 1 / 2) * ((max N (l + r - 1) : ℕ) : ℝ) ^ (2 * (α - 1))) := by
          rw [hrange_split, Finset.sum_union (Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
            rw [Finset.mem_range] at hl1; rw [Finset.mem_Icc] at hl2; omega)]
      _ ≤ 2 ^ (2 * r + 2) * C_tail ^ 2 * W ^ 2 *
            (4 * (N : ℝ) ^ (2 * α) + (1 / (-α)) * (N : ℝ) ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
      _ = (l2TruncConst r s μ * W * (N : ℝ) ^ α) ^ 2 := by
          have hden_pos : 0 < μ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
          rw [l2TruncConst_def, mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity),
            ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega,
            ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
            show α * ((2 : ℕ) : ℝ) = 2 * α by push_cast; ring]
          have hα_eq : μ - 2 * (r : ℝ) + 1 / s - 1 / 2 = -α := by dsimp [α]; ring
          rw [hα_eq]; ring
  exact le_of_sq_le_sq hsq_bd (mul_nonneg
    (mul_nonneg (l2TruncConst_pos r hs hμ).le hW_nn) (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- **Lemma `\label{lemma_BoundErrHC}` ($L^2([-1, 1])$ truncation error)**: for $r \ge 1$,
$N \ge 1$, $1 \le s < \infty$, $\mu > 2r - 1/s + 1/2$, and $f \in W_s^\mu$,
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f \Vert_2 \le
C_{\mathrm{trunc}, 2}\, \Vert f \Vert_{s,\mu}\, N^{-\mu + 2r - 1/s + 1/2}$. -/
theorem l2_truncation_error_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) 2 ≤
      l2TruncConst r s μ * weightedWienerNorm s μ f *
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  let B := l2TruncConst r s μ * weightedWienerNorm s μ f *
    (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend0 := tendsto_eLpNorm_truncationLegendreDerivExact_sub_legendreDerivL2Fun hr hs hμ hf
  have htend : Tendsto
      (fun M : ℕ ↦ eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r M f).eval t) 2)
      atTop (nhds 0) := by
    simp_rw [eLpNormReal_def]
    exact (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).comp htend0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend (gt_mem_nhds hε))
  let M := max M₀ N
  have hM_eps : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r M f).eval t) 2 < ε :=
    hM₀ M (le_max_left _ _)
  have hpart := l2_partial_diff_bound hr hN (le_max_right M₀ N) hs hμ hf
  have hmem1 : MemLp
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r M f).eval t)
      2 intervalMeasure := by
    have hcont : MemLp (fun t ↦ (truncationLegendreDerivExact r M f).eval t) 2 intervalMeasure := by
      have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (truncationLegendreDerivExact r M f).continuous.continuousOn
      exact (memLp_top_of_bound (truncationLegendreDerivExact r M f).continuous.aestronglyMeasurable
        C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
        (by norm_num)
    exact (memLp_legendreDerivL2Fun r f).sub hcont
  have hmem2 : MemLp
      (fun t ↦ (truncationLegendreDerivExact r M f).eval t -
        (truncationLegendreDerivExact r N f).eval t)
      2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((truncationLegendreDerivExact r M f).continuous.sub
        (truncationLegendreDerivExact r N f).continuous).continuousOn
    exact (memLp_top_of_bound
      ((truncationLegendreDerivExact r M f).continuous.sub
        (truncationLegendreDerivExact r N f).continuous).aestronglyMeasurable
      C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
      (by norm_num)
  have htri : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) 2 ≤
      eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r M f).eval t) 2 +
      eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r M f).eval t -
          (truncationLegendreDerivExact r N f).eval t) 2 := by
    rw [eLpNormReal_def, eLpNormReal_def, eLpNormReal_def]
    have hfun : (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) =
        (fun t ↦ (legendreDerivL2Fun r f t - (truncationLegendreDerivExact r M f).eval t) +
          ((truncationLegendreDerivExact r M f).eval t -
            (truncationLegendreDerivExact r N f).eval t)) := by ext t; ring
    rw [hfun]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem1.eLpNorm_ne_top, hmem2.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (p := 2) (by norm_num))).trans_eq
      (ENNReal.toReal_add hmem1.eLpNorm_ne_top hmem2.eLpNorm_ne_top)
  linarith

/-- **Lemma `\label{lemma_BoundPertHC}` ($L^2([-1, 1])$ perturbation bound)**: for $r \ge 1$,
$N \ge 1$, $1 \le p \le \infty$, and perturbed coefficients satisfying $\Vert \overline{\xi}
\Vert_{\ell_p} \le \delta$ with $0 \le \delta$,
$\Vert \mathcal{D}_N^{(r)} f - \mathcal{D}_N^{(r)} f^\delta \Vert_2 \le
C_{\mathrm{pert}, 2}\, \delta\, N^{2r - 1/p + 1/2}$. -/
theorem l2_perturbation_error_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff) :
    eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 ≤
      l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2) := by
  let g_err : ℝ → ℝ := fun t ↦
    (truncationLegendreDerivExact r N f - truncationLegendreDeriv r N fDeltaCoeff).eval t
  have hg_cont : Continuous g_err :=
    (truncationLegendreDerivExact r N f - truncationLegendreDeriv r N fDeltaCoeff).continuous
  have hg_mem2 : MemLp g_err 2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    exact (memLp_top_of_bound hg_cont.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent (by norm_num)
  rcases lt_or_ge N r with hNr | hrN
  · have hzero : g_err = 0 := by
      ext t; dsimp [g_err]
      rw [truncationLegendreDerivExact_sub, truncationLegendreDeriv_eval,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    change eLpNormReal g_err 2 ≤ _
    rw [hzero, eLpNormReal_def, eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (l2PertConst_pos r p).le hδ)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hg_eq : ∀ t : ℝ, g_err t =
      ∑ k ∈ Finset.Icc r N, (fourierLegendreCoeff f k - fDeltaCoeff k) *
        ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) := fun t ↦ by
    dsimp [g_err]; rw [truncationLegendreDerivExact_sub, truncationLegendreDeriv_eval]
  let C_pert : ℝ := pertSumConst p (2 * (r : ℝ) - 3 / 2)
  have hC_pert_pos : 0 < C_pert := pertSumConst_pos p _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ_nn : 0 ≤ 2 * (r : ℝ) - 3 / 2 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have hinner_sq : ∀ l ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.Icc r N,
        (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l) ^ 2 ≤
        2 ^ (2 * r + 2) * C_pert ^ 2 * δ ^ 2 *
          (((l : ℝ) + 1 / 2) * (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2))) := by
    intro l _
    by_cases hlNr : N < l + r
    · have hsum0 : ∑ k ∈ Finset.Icc r N,
          (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkN := (Finset.mem_Icc.mp hk).2
          rw [iteratedLegendreCoeff_eq_zero_of_gt (by omega), mul_zero]
      rw [hsum0, zero_pow two_ne_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have hsum_le : |∑ k ∈ Finset.Icc r N,
        (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l| ≤
        2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
          ∑ k ∈ Finset.Icc (l + r) N,
            (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * |fourierLegendreCoeff f k - fDeltaCoeff k| := by
      have hsplit_Icc : Finset.Icc r N = Finset.Icc r (l + r - 1) ∪ Finset.Icc (l + r) N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hsplit_Icc, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_Icc] at hk1 hk2; omega)]
      have hfirst0 : ∑ k ∈ Finset.Icc r (l + r - 1),
          (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk1 := (Finset.mem_Icc.mp hk).2
          rw [iteratedLegendreCoeff_eq_zero_of_gt (by omega), mul_zero]
      rw [hfirst0, zero_add, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (iteratedLegendreCoeff_nonneg r k l)]
      calc |fourierLegendreCoeff f k - fDeltaCoeff k| * iteratedLegendreCoeff r k l
          ≤ |fourierLegendreCoeff f k - fDeltaCoeff k| *
              (2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
                (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) :=
            mul_le_mul_of_nonneg_left (iteratedLegendreCoeff_le_rpow hr k l) (abs_nonneg _)
        _ = 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              ((k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * |fourierLegendreCoeff f k - fDeltaCoeff k|) := by
            ring
    have hpert_sum := perturbation_Icc_sum_le hp (γ := 2 * (r : ℝ) - 3 / 2) hγ_nn
      (by omega : 1 ≤ l + r) (by omega : l + r ≤ N) hδ hpert
    have hexp_p : (2 * (r : ℝ) - 3 / 2) + 1 - invExp p = 2 * (r : ℝ) - invExp p - 1 / 2 := by ring
    rw [hexp_p] at hpert_sum
    have habs_bd : |∑ k ∈ Finset.Icc r N,
        (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l| ≤
        2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * C_pert * δ *
          (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 1 / 2) := by
      calc _ ≤ 2 ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              (C_pert * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 1 / 2)) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hpert_sum (by positivity))
        _ = _ := by ring
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs_bd 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega,
      ← Real.rpow_natCast ((N : ℝ) ^ (2 * (r : ℝ) - invExp p - 1 / 2)) 2,
      ← Real.rpow_mul hN_pos.le,
      show (2 * (r : ℝ) - invExp p - 1 / 2) * ((2 : ℕ) : ℝ) =
        2 * (2 * (r : ℝ) - invExp p - 1 / 2) by push_cast; ring]
    ring
  have hsq_bd : (eLpNormReal g_err 2) ^ 2 ≤
      (l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) ^ 2 := by
    rw [eLpNormReal_two_sq_eq_intervalIntegral hg_mem2]
    simp_rw [hg_eq]
    rw [integral_sq_sum_iterate_derivative_orthonormalLegendre r (Finset.Icc r N)
      (fun k ↦ fourierLegendreCoeff f k - fDeltaCoeff k) N (fun k hk ↦ (Finset.mem_Icc.mp hk).2)]
    have hsum_l : ∑ l ∈ Finset.range (N + 1), ((l : ℝ) + 1 / 2) ≤ 4 * (N : ℝ) ^ 2 := by
      have hterm : ∀ l ∈ Finset.range (N + 1), ((l : ℝ) + 1 / 2) ≤ 2 * (N : ℝ) := by
        intro l hl
        have hlN : (l : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by have := Finset.mem_range.mp hl; omega)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        linarith
      calc ∑ l ∈ Finset.range (N + 1), ((l : ℝ) + 1 / 2)
          ≤ ∑ _ ∈ Finset.range (N + 1), 2 * (N : ℝ) := Finset.sum_le_sum hterm
        _ = ((N + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
            push_cast; linarith
        _ = 4 * (N : ℝ) ^ 2 := by ring
    calc ∑ l ∈ Finset.range (N + 1),
            (∑ k ∈ Finset.Icc r N,
              (fourierLegendreCoeff f k - fDeltaCoeff k) * iteratedLegendreCoeff r k l) ^ 2
        ≤ ∑ l ∈ Finset.range (N + 1),
            2 ^ (2 * r + 2) * C_pert ^ 2 * δ ^ 2 *
              (((l : ℝ) + 1 / 2) * (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2))) :=
          Finset.sum_le_sum hinner_sq
      _ = 2 ^ (2 * r + 2) * C_pert ^ 2 * δ ^ 2 *
            (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2)) *
            ∑ l ∈ Finset.range (N + 1), ((l : ℝ) + 1 / 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ 2 ^ (2 * r + 2) * C_pert ^ 2 * δ ^ 2 *
            (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2)) * (4 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_l (by positivity)
      _ = (l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) ^ 2 := by
          have hexp2 : 2 * (2 * (r : ℝ) - invExp p - 1 / 2) + ((2 : ℕ) : ℝ) =
              (2 * (r : ℝ) - invExp p + 1 / 2) * ((2 : ℕ) : ℝ) := by push_cast; ring
          have hrpow_N : (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2)) * (N : ℝ) ^ 2 =
              ((N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) ^ 2 := by
            rw [← Real.rpow_natCast (N : ℝ) 2,
              ← Real.rpow_natCast ((N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) 2,
              ← Real.rpow_add hN_pos, ← Real.rpow_mul hN_pos.le, hexp2]
          have hpow2 : (2 : ℝ) ^ (2 * r + 2) * 4 = (2 ^ (r + 2) : ℝ) ^ 2 := by
            calc (2 : ℝ) ^ (2 * r + 2) * 4 = (2 : ℝ) ^ (2 * r + 2) * (2 : ℝ) ^ 2 := by norm_num
              _ = (2 : ℝ) ^ ((2 * r + 2) + 2) := (pow_add (2 : ℝ) (2 * r + 2) 2).symm
              _ = (2 : ℝ) ^ ((r + 2) * 2) := by congr 1; omega
              _ = (2 ^ (r + 2) : ℝ) ^ 2 := pow_mul (2 : ℝ) (r + 2) 2
          calc 2 ^ (2 * r + 2) * C_pert ^ 2 * δ ^ 2 *
                  (N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2)) * (4 * (N : ℝ) ^ 2)
              = (2 ^ (2 * r + 2) * 4) * C_pert ^ 2 * δ ^ 2 *
                  ((N : ℝ) ^ (2 * (2 * (r : ℝ) - invExp p - 1 / 2)) * (N : ℝ) ^ 2) := by ring
            _ = (2 ^ (r + 2) : ℝ) ^ 2 * C_pert ^ 2 * δ ^ 2 *
                  ((N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) ^ 2 := by rw [hpow2, hrpow_N]
            _ = (l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) ^ 2 := by
                  rw [l2PertConst_def]; dsimp [C_pert]; ring
  exact le_of_sq_le_sq hsq_bd
    (mul_nonneg (mul_nonneg (l2PertConst_pos r p).le hδ) (Real.rpow_nonneg hN_pos.le _))

/-- **Theorem `\label{Th1}` ($L^2([-1, 1])$ error bound under optimal truncation)**: for $r \ge 1$,
$1 \le s < \infty$, $\mu > 2r - 1/s + 1/2$, $1 \le p \le \infty$, $0 < \delta < 1$, $f \in W_s^\mu$
with $\Vert f \Vert_{s,\mu} \le 1$, $\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$, and
$N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$,
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f^\delta \Vert_2 \le
C\, \delta^{(\mu - 2r + 1/s - 1/2) / (\mu - 1/p + 1/s)}$. -/
theorem l2_total_error_bound {r N : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ0 : 0 < δ) {f : ℝ → ℝ} (hf : MemWeightedWienerBall s μ f)
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 ≤
      l2TotalConst r s μ c₁ c₂ p *
        δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s)) := by
  have hp_le := invExp_le_one hp
  have hs_pos : 0 < s := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hdenom : 0 < μ - invExp p + 1 / s := by linarith
  obtain ⟨hN1, hbal⟩ := optimalTruncation_rpow_balance (α := 2 * (r : ℝ) + 1 / 2)
    hδ0 hdenom (by linarith) (by linarith) hN
  have htrunc := l2_truncation_error_bound hr hN1 hs hμ ((memWeightedWienerBall_iff s μ f).mp hf).1
  have hpert_bd := l2_perturbation_error_bound hr hN1 hp hδ0.le hpert
  let C0 := max (l2TruncConst r s μ) (l2PertConst r p)
  have hC0_nn : 0 ≤ C0 := le_trans (l2TruncConst_pos r hs hμ).le (le_max_left _ _)
  have hmem1 : MemLp
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t)
      2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (truncationLegendreDerivExact r N f).continuous.continuousOn
    exact (memLp_legendreDerivL2Fun r f).sub
      ((memLp_top_of_bound (truncationLegendreDerivExact r N f).continuous.aestronglyMeasurable
        C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
        (by norm_num))
  have hmem2 : MemLp
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t)
      2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn
    exact (memLp_top_of_bound
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.aestronglyMeasurable
      C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
      (by norm_num)
  have htri : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 ≤
      eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) 2 +
      eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 := by
    rw [eLpNormReal_def, eLpNormReal_def, eLpNormReal_def]
    have hfun : (fun t ↦ legendreDerivL2Fun r f t -
          (truncationLegendreDeriv r N fDeltaCoeff).eval t) =
        (fun t ↦ (legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) +
          (truncationLegendreDerivExact r N f -
            truncationLegendreDeriv r N fDeltaCoeff).eval t) := by
      ext t; simp only [Polynomial.eval_sub]; ring
    rw [hfun]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem1.eLpNorm_ne_top, hmem2.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (p := 2) (by norm_num))).trans_eq
      (ENNReal.toReal_add hmem1.eLpNorm_ne_top hmem2.eLpNorm_ne_top)
  have htrunc' : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) 2 ≤
      C0 * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
    have h1 : l2TruncConst r s μ * weightedWienerNorm s μ f ≤ C0 := by
      calc l2TruncConst r s μ * weightedWienerNorm s μ f
          ≤ l2TruncConst r s μ * 1 :=
            mul_le_mul_of_nonneg_left ((memWeightedWienerBall_iff s μ f).mp hf).2
              (l2TruncConst_pos r hs hμ).le
        _ = l2TruncConst r s μ := mul_one _
        _ ≤ C0 := le_max_left _ _
    exact htrunc.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hpert' : eLpNormReal
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 ≤
      C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) := by
    calc _ ≤ l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2) := hpert_bd
      _ = l2PertConst r p * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) := by ring
      _ ≤ C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg hδ0.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hexp1 : -μ + (2 * (r : ℝ) + 1 / 2) - 1 / s = -μ + 2 * (r : ℝ) - 1 / s + 1 / 2 := by ring
  have hexp2 : (2 * (r : ℝ) + 1 / 2) - invExp p = 2 * (r : ℝ) - invExp p + 1 / 2 := by ring
  have hexp3 : (μ - (2 * (r : ℝ) + 1 / 2) + 1 / s) / (μ - invExp p + 1 / s) =
      (μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s) := by ring
  rw [hexp1, hexp2, hexp3] at hbal
  calc eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) 2
      ≤ C0 * ((N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) +
          δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) := by linarith
    _ ≤ C0 * ((c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 1 / 2)) *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s))) :=
        mul_le_mul_of_nonneg_left hbal hC0_nn
    _ = l2TotalConst r s μ c₁ c₂ p *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s)) := by
        rw [l2TotalConst_def]; dsimp [C0]; ring

/-- **Corollary `\label{Cor1}` ($L^2([-1, 1])$ accuracy and information complexity on $W_s^\mu$)**:
on the unit ball $W_s^\mu$ ($\mu > 2r - 1/s + 1/2$), $\mathcal{D}_N^{(r)}$ achieves $L^2([-1, 1])$
accuracy $O(\delta^{(\mu - 2r + 1/s - 1/2)/(\mu - 1/p + 1/s)})$ using
$\mathrm{card}([r, N]) \asymp N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ perturbed
Fourier–Legendre coefficients. -/
theorem l2_truncation_accuracy_and_complexity {r N : ℕ} (hr : 1 ≤ r) (hN2r : 2 * r ≤ N)
    {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    AsymptoticEquiv (((Finset.Icc r N).card : ℕ) : ℝ) (N : ℝ) (1 / 2) 1 ∧
      ∀ {f : ℝ → ℝ} {fDeltaCoeff : ℕ → ℝ},
        MemWeightedWienerBall s μ f → PerturbationBound p δ f fDeltaCoeff →
        eLpNormReal
            (fun t ↦ legendreDerivL2Fun r f t -
              (truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 ≤
          l2TotalConst r s μ c₁ c₂ p *
            δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s)) :=
  ⟨card_Icc_asymptotic hr hN2r, fun hf hpert ↦
    l2_total_error_bound hr hs hμ hp hδ0 hf hpert hN⟩

end

end

end Papers.arxiv_2506_11529
