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

public import PaperLib.Analysis.Approximation.NikolskiiUlyanov
public import Papers.arxiv_2506_11529.L2Error
public import Papers.arxiv_2506_11529.UniformError

/-!
# Error Estimates in the $L^q([-1, 1])$ Metrics ($2 \le q \le \infty$) and Special Cases (Section 4)

Formalizes Section 4 of Kyselov (2025): the algebraic Nikol'skii $L^2 \to L^q$ inequality, the
$L^q([-1, 1])$ truncation error bound via the Ditzian–Tikhonov / Ul'yanov
inequality, the $L^q([-1, 1])$ perturbation error bound, the combined $L^q([-1, 1])$ error bound
under optimal truncation
$N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$, the accuracy / information-complexity
summary on $W_s^\mu$, the specialization to the classical Lu–Naumova–Pereverzev
regime $r = 1$, $p = s = 2$, and an explicit intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_2506_11529.nikolskii_lq_l2`: Nikol'skii inequality `\label{P_N}`.
* `Papers.arxiv_2506_11529.lqTruncConst`,
  `Papers.arxiv_2506_11529.lqPertConst`,
  `Papers.arxiv_2506_11529.lqTotalConst`: explicit positive constants in the $L^q([-1, 1])$
  error estimates.
* `Papers.arxiv_2506_11529.lq_truncation_error_bound`: Lemma `\label{lemma_Bound1_L_q}`.
* `Papers.arxiv_2506_11529.lq_perturbation_error_bound`: Lemma `\label{lemma_Bound2_L_q}`.
* `Papers.arxiv_2506_11529.lq_total_error_bound`: Theorem `\label{Th1_L_q}`.
* `Papers.arxiv_2506_11529.lq_truncation_accuracy_and_complexity`: Corollary `\label{Cor3}`.
* `Papers.arxiv_2506_11529.first_deriv_l2_and_uniform_special_case`: Remark `\label{comp1}`.
* `Papers.arxiv_2506_11529.exists_joint_domain_witness`: intended-domain non-vacuity witness
  jointly satisfying all hypotheses of Theorems `\label{Th2}`, and `\label{Th1_L_q}`.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 4 (lines 516–728).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_11529

open scoped Polynomial ENNReal
open Filter MeasureTheory

public section

noncomputable section

/-- **Inequality `\label{P_N}` (Nikol'skii $L^2([-1, 1]) \to L^q([-1, 1])$ inequality)**:
for $2 \le q \le \infty$, $N \ge 1$, and any polynomial $P \in \mathbb{R}[X]$ of degree $\le N$,
$\Vert P \Vert_q \le \sqrt{2}\, N^{1 - 2/q} \Vert P \Vert_2$. -/
theorem nikolskii_lq_l2 {q : ℝ≥0∞} (hq : 2 ≤ q) {P : ℝ[X]} {N : ℕ} (hN : 1 ≤ N)
    (hP : P.natDegree ≤ N) :
    eLpNormReal (fun t ↦ P.eval t) q ≤
      Real.sqrt 2 * (N : ℝ) ^ (1 - 2 * invExp q) * eLpNormReal (fun t ↦ P.eval t) 2 := by
  rw [eLpNormReal_def, eLpNormReal_def, invExp_def]
  exact Approximation.nikolskii_poly_eLpNorm_le hq hN hP

/-- Explicit constant in Lemma `\label{lemma_Bound1_L_q}` for $2 \le q \le \infty$, $1 \le s <
\infty$, and $\mu > 2r - 1/s - 2/q + 3/2$. -/
@[expose] def lqTruncConst (r : ℕ) (s μ : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = 2 then
    l2TruncConst r s μ
  else
    let q₁ := Approximation.ulyanovExp q
    let γ := (1 - 2 * invExp q) * q₁ - 1
    let ρ := μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2
    Approximation.ulyanovConst q * l2TruncConst r s μ *
      ((max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) + 1)

/-- Definitional unfolding of `lqTruncConst`. -/
lemma lqTruncConst_def (r : ℕ) (s μ : ℝ) (q : ℝ≥0∞) :
    lqTruncConst r s μ q =
      if q = 2 then
        l2TruncConst r s μ
      else
        let q₁ := Approximation.ulyanovExp q
        let γ := (1 - 2 * invExp q) * q₁ - 1
        let ρ := μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2
        Approximation.ulyanovConst q * l2TruncConst r s μ *
          ((max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) + 1) := rfl

/-- Positivity of `lqTruncConst` when $2 \le q \le \infty$, $1 \le s$, and
$\mu > 2r - 1/s - 2/q + 3/2$. -/
theorem lqTruncConst_pos (r : ℕ) {s μ : ℝ} {q : ℝ≥0∞} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hμ : 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 < μ) :
    0 < lqTruncConst r s μ q := by
  have h2q : 2 * invExp q ≤ 1 := by
    by_cases htop : q = ⊤
    · simp [htop]
    · rw [invExp_of_ne_top htop]
      have hq2 : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
      have hdiv : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
  have hμ2 : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ := by linarith
  rw [lqTruncConst_def]; split_ifs with hq2_eq
  · exact l2TruncConst_pos r hs hμ2
  · dsimp only
    have hq₁_pos : 0 < Approximation.ulyanovExp q := by
      by_cases htop : q = ⊤
      · simp [htop]
      · rw [Approximation.ulyanovExp_of_ne_top htop]
        exact ENNReal.toReal_pos (zero_lt_one.trans_le (le_trans one_le_two hq)).ne' htop
    have hρ_pos : 0 < μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2 := by linarith
    have hsum_pos : 0 < max 1 (1 / (((1 - 2 * invExp q) * Approximation.ulyanovExp q - 1) + 1)) +
        1 / ((μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) * Approximation.ulyanovExp q) :=
      add_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by positivity)
    exact mul_pos (mul_pos (Approximation.ulyanovConst_pos q) (l2TruncConst_pos r hs hμ2))
      (add_pos (Real.rpow_pos_of_pos hsum_pos _) zero_lt_one)

/-- Explicit constant $\sqrt{2}\, C_{\mathrm{pert}, 2}(r, p)$ in Lemma
`\label{lemma_Bound2_L_q}`. -/
@[expose] def lqPertConst (r : ℕ) (p : ℝ≥0∞) : ℝ :=
  Real.sqrt 2 * l2PertConst r p

/-- Definitional unfolding of `lqPertConst`. -/
lemma lqPertConst_def (r : ℕ) (p : ℝ≥0∞) :
    lqPertConst r p = Real.sqrt 2 * l2PertConst r p := rfl

/-- Positivity of `lqPertConst`. -/
theorem lqPertConst_pos (r : ℕ) (p : ℝ≥0∞) : 0 < lqPertConst r p := by
  rw [lqPertConst_def]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (l2PertConst_pos r p)

/-- Explicit constant in Theorem `\label{Th1_L_q}` for $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$
with asymptotic constants $c_1, c_2$. -/
@[expose] def lqTotalConst (r : ℕ) (s μ c₁ c₂ : ℝ) (p q : ℝ≥0∞) : ℝ :=
  max (lqTruncConst r s μ q) (lqPertConst r p) *
    (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) +
      c₂ ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2))

/-- Definitional unfolding of `lqTotalConst`. -/
lemma lqTotalConst_def (r : ℕ) (s μ c₁ c₂ : ℝ) (p q : ℝ≥0∞) :
    lqTotalConst r s μ c₁ c₂ p q =
      max (lqTruncConst r s μ q) (lqPertConst r p) *
        (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) +
          c₂ ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) := rfl

/-- Positivity of `lqTotalConst`. -/
theorem lqTotalConst_pos (r : ℕ) {s μ c₁ c₂ : ℝ} {p q : ℝ≥0∞} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hμ : 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < lqTotalConst r s μ c₁ c₂ p q := by
  rw [lqTotalConst_def]
  exact mul_pos (lt_of_lt_of_le (lqTruncConst_pos r hs hq hμ) (le_max_left _ _))
    (add_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _))

/-- **Lemma `\label{lemma_Bound1_L_q}` ($L^q([-1, 1])$ truncation error, $2 \le q \le \infty$)**:
for $r \ge 1$, $N \ge 1$, $1 \le s < \infty$, $2 \le q \le \infty$,
$\mu > 2r - 1/s - 2/q + 3/2$, and $f \in W_s^\mu$, we have $f^{(r)} - \mathcal{D}_N^{(r)} f \in
L^q([-1, 1])$ and
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f \Vert_q \le
C_{\mathrm{trunc}, q}\, \Vert f \Vert_{s,\mu}\, N^{-\mu + 2r - 1/s - 2/q + 3/2}$. -/
theorem lq_truncation_error_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} {q : ℝ≥0∞} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hμ : 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    MemLp (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t)
        q intervalMeasure ∧
      eLpNormReal
          (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) q ≤
        lqTruncConst r s μ q * weightedWienerNorm s μ f *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) := by
  have h2q : 2 * invExp q ≤ 1 := by
    by_cases htop : q = ⊤
    · simp [htop]
    · rw [invExp_of_ne_top htop]
      have hq2 : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
      have hdiv : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
  have hμ2 : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ := by linarith
  let g : ℝ → ℝ := fun t ↦
    legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t
  have hg_mem2 : MemLp g 2 intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (truncationLegendreDerivExact r N f).continuous.continuousOn
    exact (memLp_legendreDerivL2Fun r f).sub
      ((memLp_top_of_bound (truncationLegendreDerivExact r N f).continuous.aestronglyMeasurable
        C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
        (by norm_num))
  by_cases hq2_eq : q = 2
  · subst hq2_eq
    refine ⟨hg_mem2, ?_⟩
    rw [lqTruncConst_def, ite_eq_left rfl,
      invExp_of_ne_top (by norm_num), ENNReal.toReal_ofNat]
    have hexp : -μ + 2 * (r : ℝ) - 1 / s - 2 * (1 / 2) + 3 / 2 =
        -μ + 2 * (r : ℝ) - 1 / s + 1 / 2 := by ring
    rw [hexp]
    exact l2_truncation_error_bound hr hN hs hμ2 hf
  have hq_gt : 2 < q := lt_of_le_of_ne hq (Ne.symm hq2_eq)
  let q₁ : ℝ := Approximation.ulyanovExp q
  have hq₁_ge1 : 1 ≤ q₁ := by
    dsimp [q₁]
    by_cases htop : q = ⊤
    · simp [htop]
    · rw [Approximation.ulyanovExp_of_ne_top htop]
      have hq2 : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
      linarith
  have hq₁_pos : 0 < q₁ := by linarith
  let α₂ : ℝ := -μ + 2 * (r : ℝ) - 1 / s + 1 / 2
  have hα₂_neg : α₂ < 0 := by dsimp [α₂]; linarith
  let C₂ : ℝ := l2TruncConst r s μ
  have hC₂_pos : 0 < C₂ := l2TruncConst_pos r hs hμ2
  let W : ℝ := weightedWienerNorm s μ f
  have hW_nn : 0 ≤ W := weightedWienerNorm_nonneg s μ f
  have hbest_le1 : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      Approximation.bestL2ApproxIcc g k ≤ C₂ * W * (N : ℝ) ^ α₂ := by
    intro k _ _
    have h0 := Approximation.bestL2ApproxIcc_le_eLpNorm_sub (g := g) (P := 0) (N := k) (by simp)
    simp only [Polynomial.eval_zero, sub_zero] at h0
    rw [← eLpNormReal_def] at h0
    exact h0.trans (l2_truncation_error_bound hr hN hs hμ2 hf)
  have hbest_le2 : ∀ k : ℕ, N < k →
      Approximation.bestL2ApproxIcc g k ≤ C₂ * W * (k : ℝ) ^ α₂ := by
    intro k hkN
    let P : ℝ[X] := truncationLegendreDerivExact r k f - truncationLegendreDerivExact r N f
    have hP_deg : P.natDegree ≤ k :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        (natDegree_truncationLegendreDeriv_le r k _)
        ((natDegree_truncationLegendreDeriv_le r N _).trans (by omega)))
    have h0 := Approximation.bestL2ApproxIcc_le_eLpNorm_sub (g := g) hP_deg
    have hsub_eq : (fun t ↦ g t - P.eval t) =
        fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r k f).eval t := by
      ext t; dsimp [g, P]; rw [Polynomial.eval_sub]; ring
    rw [hsub_eq, ← eLpNormReal_def] at h0
    exact h0.trans (l2_truncation_error_bound hr (by omega : 1 ≤ k) hs hμ2 hf)
  let γ : ℝ := (1 - 2 * invExp q) * q₁ - 1
  have hγ_gt : -1 < γ := by
    dsimp [γ, q₁]
    by_cases htop : q = ⊤
    · simp [htop]
    · rw [invExp_of_ne_top htop, Approximation.ulyanovExp_of_ne_top htop]
      have hq2 : 2 < q.toReal := by
        rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp]
        exact ENNReal.toReal_strict_mono htop hq_gt
      have hq_ne : q.toReal ≠ 0 := by linarith
      have h1 : (1 - 2 * (1 / q.toReal)) * q.toReal - 1 = q.toReal - 3 := by
        field_simp [hq_ne]; ring
      linarith
  let ρ : ℝ := μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let term : ℕ → ℝ := fun k ↦ if k = 0 then (0 : ℝ) else
    (k : ℝ) ^ ((1 - 2 * invExp q) * Approximation.ulyanovExp q - 1) *
      (Approximation.bestL2ApproxIcc g k) ^ Approximation.ulyanovExp q
  have hterm_eq : ∀ k : ℕ, 1 ≤ k →
      term k = (k : ℝ) ^ γ * (Approximation.bestL2ApproxIcc g k) ^ q₁ := fun k hk ↦ by
    dsimp [term, γ, q₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hfin_bd : ∑ k ∈ Finset.Icc 1 N, term k ≤
      max 1 (1 / (γ + 1)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) := by
    have hstep : ∀ k ∈ Finset.Icc 1 N,
        term k ≤ (k : ℝ) ^ γ * ((C₂ * W) ^ q₁ * (N : ℝ) ^ (α₂ * q₁)) := by
      intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      rw [hterm_eq k hk1]
      have hb := Real.rpow_le_rpow (Approximation.bestL2ApproxIcc_nonneg g k)
        (hbest_le1 k hk1 hkN) (le_of_lt hq₁_pos)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le] at hb
      exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    calc ∑ k ∈ Finset.Icc 1 N, term k
        ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ γ * ((C₂ * W) ^ q₁ * (N : ℝ) ^ (α₂ * q₁)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ γ) * ((C₂ * W) ^ q₁ * (N : ℝ) ^ (α₂ * q₁)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (max 1 (1 / (γ + 1)) * (N : ℝ) ^ (γ + 1)) *
            ((C₂ * W) ^ q₁ * (N : ℝ) ^ (α₂ * q₁)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_nat_rpow_le hγ_gt le_rfl hN) (by positivity)
      _ = max 1 (1 / (γ + 1)) * (C₂ * W) ^ q₁ *
            ((N : ℝ) ^ (γ + 1) * (N : ℝ) ^ (α₂ * q₁)) := by ring
      _ = max 1 (1 / (γ + 1)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) := by
          rw [← Real.rpow_add hN_pos]
          congr 2; dsimp [γ, α₂, ρ]; ring
  have htail_step : ∀ k : ℕ, N < k →
      term k ≤ (C₂ * W) ^ q₁ * (k : ℝ) ^ (-(ρ * q₁) - 1) := by
    intro k hkN
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hterm_eq k (by omega)]
    have hb := Real.rpow_le_rpow (Approximation.bestL2ApproxIcc_nonneg g k)
      (hbest_le2 k hkN) (le_of_lt hq₁_pos)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le] at hb
    calc (k : ℝ) ^ γ * (Approximation.bestL2ApproxIcc g k) ^ q₁
        ≤ (k : ℝ) ^ γ * ((C₂ * W) ^ q₁ * (k : ℝ) ^ (α₂ * q₁)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hk_pos.le _)
      _ = (C₂ * W) ^ q₁ * ((k : ℝ) ^ γ * (k : ℝ) ^ (α₂ * q₁)) := by ring
      _ = (C₂ * W) ^ q₁ * (k : ℝ) ^ (-(ρ * q₁) - 1) := by
          rw [← Real.rpow_add hk_pos]
          congr 2; dsimp [γ, α₂, ρ]; ring
  have htail_summ_base := summable_nat_rpow_of_lt_neg_one (α := -(ρ * q₁) - 1) (by nlinarith)
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp [term]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (Real.rpow_nonneg (Approximation.bestL2ApproxIcc_nonneg g k) _)
  have hterm_summ : Summable term := by
    rw [← summable_nat_add_iff (N + 1)]
    refine ((htail_summ_base.comp_injective (add_left_injective (N + 1))).mul_left
      ((C₂ * W) ^ q₁)).of_nonneg_of_le (fun _ ↦ hterm_nonneg _) fun k ↦
        htail_step (k + (N + 1)) (by omega)
  have htail_bd : ∑' k : ℕ, term (k + (N + 1)) ≤
      (1 / (ρ * q₁)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) := by
    have htsum_k := tsum_Ioi_nat_rpow_le (α := -(ρ * q₁) - 1) (by nlinarith) hN
    have hexp_k : -(ρ * q₁) - 1 + 1 = -(ρ * q₁) := by ring
    have hden_k : -(-(ρ * q₁)) = ρ * q₁ := by ring
    rw [hexp_k, hden_k] at htsum_k
    have htsum_shift :
        (∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (-(ρ * q₁) - 1)) =
        ∑' k : ℕ, if N < k then (k : ℝ) ^ (-(ρ * q₁) - 1) else 0 := by
      have hsumm_ite : Summable (fun k : ℕ ↦ if N < k then (k : ℝ) ^ (-(ρ * q₁) - 1) else 0) :=
        htail_summ_base.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> simp [Real.rpow_nonneg])
      rw [← hsumm_ite.sum_add_tsum_nat_add (N + 1)]
      have hzero : ∑ k ∈ Finset.range (N + 1),
          (if N < k then (k : ℝ) ^ (-(ρ * q₁) - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          ite_eq_right (by simp only [Finset.mem_range] at hk; omega)
      rw [hzero, zero_add]
      refine tsum_congr fun k ↦ ?_
      rw [ite_eq_left (by omega)]
    rw [← htsum_shift] at htsum_k
    calc ∑' k : ℕ, term (k + (N + 1))
        ≤ ∑' k : ℕ, (C₂ * W) ^ q₁ * ((k + (N + 1) : ℕ) : ℝ) ^ (-(ρ * q₁) - 1) :=
          (hterm_summ.comp_injective (add_left_injective (N + 1))).tsum_le_tsum
            (fun k ↦ htail_step (k + (N + 1)) (by omega))
            ((htail_summ_base.comp_injective (add_left_injective (N + 1))).mul_left _)
      _ = (C₂ * W) ^ q₁ * ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (-(ρ * q₁) - 1) := tsum_mul_left
      _ ≤ (C₂ * W) ^ q₁ * ((N : ℝ) ^ (-(ρ * q₁)) / (ρ * q₁)) :=
          mul_le_mul_of_nonneg_left htsum_k (by positivity)
      _ = (1 / (ρ * q₁)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) := by ring
  have htsum_bd : ∑' k : ℕ, term k ≤
      (max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) := by
    rw [← hterm_summ.sum_add_tsum_nat_add (N + 1)]
    have hrange_eq : ∑ k ∈ Finset.range (N + 1), term k = ∑ k ∈ Finset.Icc 1 N, term k := by
      have hsplit : Finset.range (N + 1) = {0} ∪ Finset.Icc 1 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton]
      simp [term]
    rw [hrange_eq]
    calc ∑ k ∈ Finset.Icc 1 N, term k + ∑' k : ℕ, term (k + (N + 1))
        ≤ max 1 (1 / (γ + 1)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) +
            (1 / (ρ * q₁)) * (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁)) :=
          add_le_add hfin_bd htail_bd
      _ = _ := by ring
  have hulyanov := Approximation.memLp_and_eLpNorm_le_of_bestL2ApproxIcc_summable hq_gt
    hg_mem2 hterm_summ
  refine ⟨hulyanov.1, ?_⟩
  have hsum_nn : 0 ≤ ∑' k : ℕ, term k := tsum_nonneg hterm_nonneg
  have hconst_nn : 0 ≤ max 1 (1 / (γ + 1)) + 1 / (ρ * q₁) :=
    add_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)
  have hrpow_tsum : (∑' k : ℕ, term k) ^ (1 / q₁) ≤
      (max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) * (C₂ * W * (N : ℝ) ^ (-ρ)) := by
    calc (∑' k : ℕ, term k) ^ (1 / q₁)
        ≤ ((max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) *
            (C₂ * W) ^ q₁ * (N : ℝ) ^ (-(ρ * q₁))) ^ (1 / q₁) :=
          Real.rpow_le_rpow hsum_nn htsum_bd (by positivity)
      _ = (max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) *
            (((C₂ * W) ^ q₁) ^ (1 / q₁) * ((N : ℝ) ^ (-(ρ * q₁))) ^ (1 / q₁)) := by
          rw [Real.mul_rpow (mul_nonneg hconst_nn (by positivity))
                (Real.rpow_nonneg hN_pos.le _),
              Real.mul_rpow hconst_nn (by positivity)]; ring
      _ = (max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) * (C₂ * W * (N : ℝ) ^ (-ρ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hN_pos.le,
            show -(ρ * q₁) * (1 / q₁) = -ρ by field_simp [hq₁_pos.ne']]
  have hl2_bd : ENNReal.toReal (eLpNorm g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
      C₂ * W * (N : ℝ) ^ (-ρ) := by
    have h0 := l2_truncation_error_bound hr hN hs hμ2 hf
    rw [eLpNormReal_def] at h0
    have hexp_le : α₂ ≤ -ρ := by dsimp [α₂, ρ]; linarith
    exact h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le) (by positivity))
  have h_neg_ρ : -ρ = -μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 := by dsimp [ρ]; ring
  calc ENNReal.toReal (eLpNorm g q (volume.restrict (Set.Icc (-1 : ℝ) 1)))
      ≤ Approximation.ulyanovConst q *
          ((∑' k : ℕ, term k) ^ (1 / q₁) +
            ENNReal.toReal (eLpNorm g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))) := hulyanov.2
    _ ≤ Approximation.ulyanovConst q *
          ((max 1 (1 / (γ + 1)) + 1 / (ρ * q₁)) ^ (1 / q₁) * (C₂ * W * (N : ℝ) ^ (-ρ)) +
            C₂ * W * (N : ℝ) ^ (-ρ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hrpow_tsum hl2_bd)
          (Approximation.ulyanovConst_pos q).le
    _ = lqTruncConst r s μ q * weightedWienerNorm s μ f *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) := by
        rw [lqTruncConst_def, ite_eq_right hq2_eq, ← h_neg_ρ]
        dsimp [C₂, W, γ, ρ, q₁]; ring

/-- **Lemma `\label{lemma_Bound2_L_q}` ($L^q([-1, 1])$ perturbation error, $2 \le q \le \infty$)**:
for $r \ge 1$, $N \ge 1$, $1 \le p \le \infty$, $2 \le q \le \infty$, and
$\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$ with $0 \le \delta$,
$\Vert \mathcal{D}_N^{(r)} f - \mathcal{D}_N^{(r)} f^\delta \Vert_q \le
C_{\mathrm{pert}, q}\, \delta\, N^{2r - 1/p - 2/q + 3/2}$. -/
theorem lq_perturbation_error_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff) :
    eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) q ≤
      lqPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnik := nikolskii_lq_l2 hq hN
    (P := truncationLegendreDerivExact r N f - truncationLegendreDeriv r N fDeltaCoeff)
    ((Polynomial.natDegree_sub_le _ _).trans (max_le
      (natDegree_truncationLegendreDeriv_le r N _) (natDegree_truncationLegendreDeriv_le r N _)))
  have hl2 := l2_perturbation_error_bound hr hN hp hδ hpert
  calc eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) q
      ≤ Real.sqrt 2 * (N : ℝ) ^ (1 - 2 * invExp q) *
          eLpNormReal
            (fun t ↦ (truncationLegendreDerivExact r N f -
              truncationLegendreDeriv r N fDeltaCoeff).eval t) 2 := hnik
    _ ≤ Real.sqrt 2 * (N : ℝ) ^ (1 - 2 * invExp q) *
          (l2PertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = Real.sqrt 2 * l2PertConst r p * δ *
          ((N : ℝ) ^ (1 - 2 * invExp q) * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2)) := by ring
    _ = lqPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2) := by
        rw [lqPertConst_def, ← Real.rpow_add hN_pos]; congr 2; ring

/-- **Theorem `\label{Th1_L_q}` ($L^q([-1, 1])$ error bound under optimal truncation)**:
for $r \ge 1$, $1 \le s < \infty$, $2 \le q \le \infty$, $\mu > 2r - 1/s - 2/q + 3/2$,
$1 \le p \le \infty$, $0 < \delta < 1$, $f \in W_s^\mu$ with $\Vert f \Vert_{s,\mu} \le 1$,
$\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$, and $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$,
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f^\delta \Vert_q \le
C\, \delta^{(\mu - 2r + 1/s + 2/q - 3/2) / (\mu - 1/p + 1/s)}$. -/
theorem lq_total_error_bound {r N : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} {p q : ℝ≥0∞}
    (hs : 1 ≤ s) (hq : 2 ≤ q) (hμ : 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 < μ)
    (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ) {f : ℝ → ℝ} (hf : MemWeightedWienerBall s μ f)
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    MemLp (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t)
        q intervalMeasure ∧
      eLpNormReal
          (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) q ≤
        lqTotalConst r s μ c₁ c₂ p q *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) / (μ - invExp p + 1 / s)) := by
  have hp_le := invExp_le_one hp
  have h2q : 2 * invExp q ≤ 1 := by
    by_cases htop : q = ⊤
    · simp [htop]
    · rw [invExp_of_ne_top htop]
      have hq2 : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
      have hdiv : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
  have hs_pos : 0 < s := by linarith
  have hdenom : 0 < μ - invExp p + 1 / s := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  have hα₂_nn : 0 ≤ (2 * (r : ℝ) - 2 * invExp q + 3 / 2) - invExp p := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  obtain ⟨hN1, hbal⟩ := optimalTruncation_rpow_balance (α := 2 * (r : ℝ) - 2 * invExp q + 3 / 2)
    hδ0 hdenom (by linarith) hα₂_nn hN
  obtain ⟨hmem1, htrunc⟩ := lq_truncation_error_bound hr hN1 hs hq hμ
    ((memWeightedWienerBall_iff s μ f).mp hf).1
  have hpert_bd := lq_perturbation_error_bound hr hN1 hp hq hδ0.le hpert
  have hmem2 : MemLp
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t)
      q intervalMeasure := by
    have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn
    exact (memLp_top_of_bound
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.aestronglyMeasurable
      C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent le_top
  have hfun : (fun t ↦ legendreDerivL2Fun r f t -
      (truncationLegendreDeriv r N fDeltaCoeff).eval t) =
      (fun t ↦ (legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) +
        (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) := by
    ext t; simp only [Polynomial.eval_sub]; ring
  refine ⟨by rw [hfun]; exact hmem1.add hmem2, ?_⟩
  let C0 := max (lqTruncConst r s μ q) (lqPertConst r p)
  have hC0_nn : 0 ≤ C0 := le_trans (lqTruncConst_pos r hs hq hμ).le (le_max_left _ _)
  have htri : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) q ≤
      eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) q +
      eLpNormReal
        (fun t ↦ (truncationLegendreDerivExact r N f -
          truncationLegendreDeriv r N fDeltaCoeff).eval t) q := by
    rw [eLpNormReal_def, eLpNormReal_def, eLpNormReal_def, hfun]
    have hq1 : 1 ≤ q := le_trans one_le_two hq
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem1.eLpNorm_ne_top, hmem2.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hq1)).trans_eq
      (ENNReal.toReal_add hmem1.eLpNorm_ne_top hmem2.eLpNorm_ne_top)
  have htrunc' : eLpNormReal
      (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDerivExact r N f).eval t) q ≤
      C0 * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) := by
    have h1 : lqTruncConst r s μ q * weightedWienerNorm s μ f ≤ C0 := by
      calc lqTruncConst r s μ q * weightedWienerNorm s μ f
          ≤ lqTruncConst r s μ q * 1 :=
            mul_le_mul_of_nonneg_left ((memWeightedWienerBall_iff s μ f).mp hf).2
              (lqTruncConst_pos r hs hq hμ).le
        _ = lqTruncConst r s μ q := mul_one _
        _ ≤ C0 := le_max_left _ _
    exact htrunc.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hpert' : eLpNormReal
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t) q ≤
      C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) := by
    calc _ ≤ lqPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2) :=
          hpert_bd
      _ = lqPertConst r p * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) := by
          ring
      _ ≤ C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg hδ0.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hexp1 : -μ + (2 * (r : ℝ) - 2 * invExp q + 3 / 2) - 1 / s =
      -μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 := by ring
  have hexp2 : (2 * (r : ℝ) - 2 * invExp q + 3 / 2) - invExp p =
      2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2 := by ring
  have hexp3 : (μ - (2 * (r : ℝ) - 2 * invExp q + 3 / 2) + 1 / s) / (μ - invExp p + 1 / s) =
      (μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) / (μ - invExp p + 1 / s) := by ring
  rw [hexp1, hexp2, hexp3] at hbal
  calc eLpNormReal
        (fun t ↦ legendreDerivL2Fun r f t - (truncationLegendreDeriv r N fDeltaCoeff).eval t) q
      ≤ C0 * ((N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) +
          δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) := by linarith
    _ ≤ C0 * ((c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2) +
            c₂ ^ (2 * (r : ℝ) - invExp p - 2 * invExp q + 3 / 2)) *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) / (μ - invExp p + 1 / s))) :=
        mul_le_mul_of_nonneg_left hbal hC0_nn
    _ = lqTotalConst r s μ c₁ c₂ p q *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) / (μ - invExp p + 1 / s)) := by
        rw [lqTotalConst_def]; dsimp [C0]; ring

/-- **Corollary `\label{Cor3}` ($L^q([-1, 1])$ accuracy and information complexity on $W_s^\mu$)**:
on the unit ball $W_s^\mu$ ($\mu > 2r - 1/s - 2/q + 3/2$, $2 \le q \le \infty$),
$\mathcal{D}_N^{(r)}$ achieves $L^q([-1, 1])$ accuracy
$O(\delta^{(\mu - 2r + 1/s + 2/q - 3/2)/(\mu - 1/p + 1/s)})$ using
$\mathrm{card}([r, N]) \asymp N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ perturbed
Fourier–Legendre coefficients. -/
theorem lq_truncation_accuracy_and_complexity {r N : ℕ} (hr : 1 ≤ r) (hN2r : 2 * r ≤ N)
    {s μ c₁ c₂ : ℝ} {p q : ℝ≥0∞} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hμ : 2 * (r : ℝ) - 1 / s - 2 * invExp q + 3 / 2 < μ)
    (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    AsymptoticEquiv (((Finset.Icc r N).card : ℕ) : ℝ) (N : ℝ) (1 / 2) 1 ∧
      ∀ {f : ℝ → ℝ} {fDeltaCoeff : ℕ → ℝ},
        MemWeightedWienerBall s μ f → PerturbationBound p δ f fDeltaCoeff →
        MemLp (fun t ↦ legendreDerivL2Fun r f t -
              (truncationLegendreDeriv r N fDeltaCoeff).eval t) q intervalMeasure ∧
          eLpNormReal
              (fun t ↦ legendreDerivL2Fun r f t -
                (truncationLegendreDeriv r N fDeltaCoeff).eval t) q ≤
            lqTotalConst r s μ c₁ c₂ p q *
              δ ^ ((μ - 2 * (r : ℝ) + 1 / s + 2 * invExp q - 3 / 2) / (μ - invExp p + 1 / s)) :=
  ⟨card_Icc_asymptotic hr hN2r, fun hf hpert ↦
    lq_total_error_bound hr hs hq hμ hp hδ0 hf hpert hN⟩

/-- **Remark `\label{comp1}` (specialization to $r = 1$, $p = s = 2$, and $C / L^2 / L^\infty$)**:
recovers the classical Lu–Naumova–Pereverzev regime $r = 1$, $p = s = 2$ with convergence rates
$O(\delta^{(\mu - 3)/\mu})$ in $C([-1, 1])$ and $L^\infty([-1, 1])$ ($\mu > 3$) and
$O(\delta^{(\mu - 2)/\mu})$ in $L^2([-1, 1])$ ($\mu > 2$) for first-order derivative
reconstruction with $N \asymp \delta^{-1/\mu}$. -/
theorem first_deriv_l2_and_uniform_special_case {N : ℕ} {μ c₁ c₂ δ : ℝ} (hμ : 3 < μ)
    (hδ0 : 0 < δ) {f : ℝ → ℝ} (hf : MemWeightedWienerBall 2 μ f)
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound 2 δ f fDeltaCoeff)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / μ))) c₁ c₂) :
    (∃ (fRep : ℝ → ℝ)
        (_ : fRep =ᵐ[intervalMeasure] f ∧ ContDiffOn ℝ 1 fRep (Set.Icc (-1 : ℝ) 1))
        (hErrCont : ContinuousOn
          (fun t ↦ iteratedDerivWithin 1 fRep (Set.Icc (-1 : ℝ) 1) t -
            (truncationLegendreDeriv 1 N fDeltaCoeff).eval t)
          (Set.Icc (-1 : ℝ) 1)),
        ‖toContinuousMapIcc _ hErrCont‖ ≤
          uniformTotalConst 1 2 μ c₁ c₂ 2 * δ ^ ((μ - 3) / μ)) ∧
      eLpNormReal
          (fun t ↦ legendreDerivL2Fun 1 f t - (truncationLegendreDeriv 1 N fDeltaCoeff).eval t)
          2 ≤
        l2TotalConst 1 2 μ c₁ c₂ 2 * δ ^ ((μ - 2) / μ) ∧
      eLpNormReal
          (fun t ↦ legendreDerivL2Fun 1 f t - (truncationLegendreDeriv 1 N fDeltaCoeff).eval t)
          ⊤ ≤
        lqTotalConst 1 2 μ c₁ c₂ 2 ⊤ * δ ^ ((μ - 3) / μ) := by
  have hinv2 : invExp 2 = 1 / 2 := by
    rw [invExp_of_ne_top (by norm_num), ENNReal.toReal_ofNat]
  have hN' : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp 2 + 1 / 2)))) c₁ c₂ := by
    simpa [hinv2] using hN
  have hunif := uniform_total_error_bound (r := 1) le_rfl (s := 2) (by norm_num)
    (by norm_num; linarith) (p := 2) (by norm_num) hδ0 hf hpert hN'
  have hl2 := l2_total_error_bound (r := 1) le_rfl (s := 2) (by norm_num)
    (by norm_num; linarith) (p := 2) (by norm_num) hδ0 hf hpert hN'
  have hltop := (lq_total_error_bound (r := 1) le_rfl (s := 2) (p := 2) (q := ⊤)
    (by norm_num) le_top (by simp; linarith) (by norm_num) hδ0 hf hpert hN').2
  have hμ_ne : μ ≠ 0 := by linarith
  have hexp_c : (μ - 2 * ((1 : ℕ) : ℝ) + 1 / 2 - 3 / 2) / (μ - invExp 2 + 1 / 2) =
      (μ - 3) / μ := by rw [hinv2]; push_cast; field_simp [hμ_ne]; ring
  have hexp_2 : (μ - 2 * ((1 : ℕ) : ℝ) + 1 / 2 - 1 / 2) / (μ - invExp 2 + 1 / 2) =
      (μ - 2) / μ := by rw [hinv2]; push_cast; field_simp [hμ_ne]; ring
  have hexp_top : (μ - 2 * ((1 : ℕ) : ℝ) + 1 / 2 + 2 * invExp ⊤ - 3 / 2) /
      (μ - invExp 2 + 1 / 2) = (μ - 3) / μ := by
    rw [hinv2, invExp_top]; push_cast; field_simp [hμ_ne]; ring
  rw [hexp_c] at hunif
  rw [hexp_2] at hl2
  rw [hexp_top] at hltop
  exact ⟨hunif, hl2, hltop⟩

/-- **Intended-domain non-vacuity witness**: exhibits a non-constant smooth function
$f(t) = \varphi_1(t) = \sqrt{3/2}\, t \in W_2^4$ ($f' \equiv \sqrt{3/2} \ne 0$) and noisy
coefficients $c_k = \langle f, \varphi_k \rangle + (\delta / 2) \cdot 2^{-k}$ at $\delta = 1/16$,
$N = 2$ jointly satisfying all hypotheses of Theorems `\label{Th2}`, and
`\label{Th1_L_q}`. -/
theorem exists_joint_domain_witness :
    ∃ (r N : ℕ) (s μ c₁ c₂ δ : ℝ) (p q : ℝ≥0∞) (f : ℝ → ℝ) (fDeltaCoeff : ℕ → ℝ),
      1 ≤ r ∧ 2 * r ≤ N ∧ 1 ≤ s ∧ 2 * (r : ℝ) - 1 / s + 3 / 2 < μ ∧
      1 ≤ p ∧ 2 ≤ q ∧ 0 < δ ∧ δ < 1 ∧
      MemWeightedWienerBall s μ f ∧
      PerturbationBound p δ f fDeltaCoeff ∧
      AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂ ∧
      f 1 ≠ 0 := by
  let f : ℝ → ℝ := fun t ↦ (orthonormalLegendre 1).eval t
  let δ : ℝ := 1 / 16
  let fDeltaCoeff : ℕ → ℝ := fun k ↦ fourierLegendreCoeff f k + (δ / 2) * (1 / 2 : ℝ) ^ k
  refine ⟨1, 2, 2, 4, 1 / 4, 1, δ, 2, ⊤, f, fDeltaCoeff,
    le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, le_top,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hmem2 : MemLp f 2 intervalMeasure := by
      have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (orthonormalLegendre 1).continuous.continuousOn
      exact (memLp_top_of_bound (orthonormalLegendre 1).continuous.aestronglyMeasurable
        C ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent
        (by norm_num)
    have hcoeff : ∀ k : ℕ, fourierLegendreCoeff f k = if 1 = k then 1 else 0 := fun k ↦
      fourierLegendreCoeff_orthonormalLegendre 1 k
    have hterm : ∀ k : ℕ, wienerWeight 2 4 k * |fourierLegendreCoeff f k| ^ (2 : ℝ) =
        if k = 1 then 1 else 0 := fun k ↦ by
      rw [hcoeff k]
      by_cases hk : k = 1
      · subst hk; simp [wienerWeight_def]
      · have h1k : 1 ≠ k := Ne.symm hk
        simp [hk, h1k]
    have hsumm : Summable
        (fun k : ℕ ↦ wienerWeight 2 4 k * |fourierLegendreCoeff f k| ^ (2 : ℝ)) := by
      simp_rw [hterm]
      exact summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk]
    rw [memWeightedWienerBall_iff, memWeightedWiener_iff, weightedWienerNorm_def]
    refine ⟨⟨hmem2, hsumm⟩, ?_⟩
    simp_rw [hterm]
    rw [tsum_eq_single 1 (fun k hk ↦ by simp [hk])]
    simp
  · let ξ : ℕ → ℝ := fun k ↦ fourierLegendreCoeff f k - fDeltaCoeff k
    have hξ_eq : ∀ k : ℕ, ξ k = -(δ / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp [ξ, fDeltaCoeff]; ring
    have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hterm : ∀ k : ℕ, ‖ξ k‖ ^ (2 : ℝ≥0∞).toReal = (δ / 2) ^ 2 * (1 / 4 : ℝ) ^ k := by
      intro k
      rw [hξ_eq k, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ / 2),
        abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ k), ENNReal.toReal_ofNat,
        Real.rpow_two, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hsumm_p : Summable (fun k : ℕ ↦ ‖ξ k‖ ^ (2 : ℝ≥0∞).toReal) := by
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hmem_lp : Memℓp ξ 2 := by
      rw [memℓp_gen_iff hp_pos]; exact hsumm_p
    rw [perturbationBound_iff]
    refine ⟨hmem_lp, ?_⟩
    rw [lp.norm_eq_tsum_rpow hp_pos]
    change (∑' k : ℕ, ‖ξ k‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ δ
    simp_rw [hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
    rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
    have hcalc : (δ / 2) ^ 2 * (1 - 1 / 4 : ℝ)⁻¹ ≤ δ ^ 2 := by
      dsimp [δ]; norm_num
    exact (Real.sqrt_le_sqrt hcalc).trans_eq (Real.sqrt_sq (by positivity))
  · have hinv2 : invExp 2 = 1 / 2 := by
      rw [invExp_of_ne_top (by norm_num), ENNReal.toReal_ofNat]
    rw [asymptoticEquiv_iff, hinv2]
    have hexp : -(1 / ((4 : ℝ) - 1 / 2 + 1 / 2)) = -(1 / 4 : ℝ) := by norm_num
    rw [hexp]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · have h1 : (1 / 16 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 8 := by
        have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
        have hpow : ((1 / 16 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℝ) ≤ (8 : ℝ) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hlt; push Not at hlt
        have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 8) hlt (by norm_num : (0 : ℝ) < 4)
        linarith
      dsimp [δ]; linarith
    · have h2 : (1 : ℝ) ≤ (1 / 16 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      dsimp [δ]; linarith
  · dsimp [f]
    rw [orthonormalLegendre_eval]
    simp only [Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X, mul_one]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

end

end

end Papers.arxiv_2506_11529
