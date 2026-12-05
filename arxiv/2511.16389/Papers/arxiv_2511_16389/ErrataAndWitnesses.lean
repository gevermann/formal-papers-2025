module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2511_16389.EntropyConcentration
public import Papers.arxiv_2511_16389.FunctionalKernelDefs
public import Papers.arxiv_2511_16389.GeneralBiasReduction
public import Papers.arxiv_2511_16389.UniformJointRates

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mathematical Errata Counterexamples and Infinite-Dimensional $\ell^2(\mathbb{N})$ Witness

This module formalizes in Lean with standard axioms:
1. Compiling genuine-carrier counterexamples for the six mathematical discrepancies in Melanie Birke
   and Tim Greger, *Bias Reduction for nonparametric Estimators applied to functional Data
   Analysis* (`arXiv:2511.16389v1`):
   - `erratum1_unbounded_ols_weights_blowup` (Theorem 2.1, line 245): unbounded OLS weights
     $g_0(n) = 1 + n^2$ cause the weighted bias error to diverge as $n^{1/2} + n^{-3/2} \to \infty$
     even when pilot biases are $o(\max_i h_i(n))$.
   - `erratum2_momentThree_sign_and_boundary` (lines 397 and 743): for
     $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$ and $\tau_0(s) = s$, the corrected third moment equals
     $5/12$, whereas the displayed integral without $K(1)$ and sign reversal equals $7/12$.
   - `erratum3_crossMomentTwo_support_and_product_rule` (lines 461 and 839--849): for
     $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$, $C_1 = 1$, $C_2 = 2$, and $\tau_0(s) = s$, the true
     cross-moment equals $4/3$, whereas integrating over $[0,1]$ without the second factor's
     derivative gives $5/24$.
   - `erratum4_H2_linear_b_fails_quadratic_annihilation` (lines 375--379): for $B = 3$,
     $C = (1, 2, 3)$, and $C' = (1, 2, 4)$, the linear-$b$ matrix $H_2$ fails to annihilate
     $C'_i{}^2$ (giving $-2 \ne 0$), whereas `twoParamSqDesignMatrix C C'` annihilates $C'_i{}^2$.
   - `erratum5_sum_g_mul_h_sq_negative` (line 752): for $B = 2$ and $h = (1, 2)$,
     $\sum_{i=1}^B g_{i,1} h_i^2 = -2 < 0$, refuting the claimed strict positivity $> 0$.
   - `erratum6_global_fourth_moment_insufficient` (line 476): for conditional density estimation
     with $b_n = (n + 1)^{-2}$ and $L_n = (n + 1)^{-1/2}$, $\mathbb{E}[|\Phi_n(Y)|^4] < \infty$
     for every $n$, yet $n b_n L_n \to 0$ so the density Lyapunov ratio diverges.
2. `l2_joint_intended_domain_witness`: a joint intended-domain witness on the infinite-dimensional
   Hilbert space $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) simultaneously instantiating the
   kernel, OLS weight, small-ball, conditional mean, radial difference, and conditional variance
   predicates.

## Main declarations

* `Papers.«arxiv-2511.16389».erratum1_unbounded_ols_weights_blowup`
* `Papers.«arxiv-2511.16389».erratum2_momentThree_sign_and_boundary`
* `Papers.«arxiv-2511.16389».erratum3_crossMomentTwo_support_and_product_rule`
* `Papers.«arxiv-2511.16389».erratum4_H2_linear_b_fails_quadratic_annihilation`
* `Papers.«arxiv-2511.16389».erratum5_sum_g_mul_h_sq_negative`
* `Papers.«arxiv-2511.16389».erratum6_global_fourth_moment_insufficient`
* `Papers.«arxiv-2511.16389».l2_joint_intended_domain_witness`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Matrix NNReal

namespace Papers.arxiv_2511_16389

/-! ### Private Helpers for Kernels, Integrals, and Asymptotic Algebraic Identities -/

private noncomputable def triKernel (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0

private noncomputable def boxKernel (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0

private lemma isOneSidedKernel_triKernel : IsOneSidedKernel triKernel := by
  refine ⟨fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    fun t ht ↦ by dsimp [triKernel]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; linarith [ht.2],
    by norm_num [triKernel], (continuousOn_const.sub continuousOn_id).congr
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    -2, -1 / 2, by norm_num, fun t ht ↦ ?_⟩
  have h_eq : Set.EqOn triKernel (fun s ↦ 2 - s) (Set.Ico 0 1) :=
    fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1, hs.2.le⟩ h
  have hd : HasDerivWithinAt triKernel (-1) (Set.Ico 0 1) t := by
    simpa using (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt
      (s := Set.Ico 0 1)).congr h_eq (h_eq ht)
  rw [hd.derivWithin (uniqueDiffOn_Ico 0 1 t ht)]
  exact ⟨hd, by norm_num, by norm_num⟩

private lemma deriv_triKernel_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv triKernel t = -1 := by
  have hev : triKernel =ᶠ[𝓝 t] fun s ↦ 2 - s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h
  rw [hev.deriv_eq]
  simp

private lemma deriv_triKernel_Ioi {t : ℝ} (ht : 1 < t) :
    deriv triKernel t = 0 := by
  have hev : triKernel =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hs)
  rw [hev.deriv_eq, deriv_const]

private lemma isSecondOrderSymmKernel_boxKernel : IsSecondOrderSymmKernel boxKernel := by
  refine ⟨fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    fun t ↦ by dsimp [boxKernel]; split_ifs <;> norm_num,
    fun t ↦ ?_, ?_, 0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · have hiff : -t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · dsimp [boxKernel]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ht) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · dsimp [boxKernel]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) ht,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  · have heq : Set.EqOn boxKernel (fun _ ↦ (1 / 2 : ℝ)) (Set.Icc (-1) 1) :=
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  · dsimp [boxKernel]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; simp

private lemma integral_Icc_eq_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Set.Icc a b, f s) = ∫ s in a..b, f s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma nat_mul_rpow_neg_half (n : ℕ) :
    (n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
      ((n : ℝ) + 1) ^ (1 / 2 : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
      = (((n : ℝ) + 1) - 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by ring
    _ = ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) -
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hpos]; norm_num

private lemma nat_mul_rpow_neg_two_mul_neg_half (n : ℕ) :
    (n : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
      ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) - ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (n : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
      = (((n : ℝ) + 1) - 1) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by ring
    _ = ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) -
          ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) - ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num

/-! ### 1. Erratum 1: Unbounded OLS Weights in Theorem 2.1 -/

/-- Counterexample to Theorem 2.1 (`arXiv:2511.16389v1`, line 245) without uniform weight
boundedness: for $B = 2$, $p = 1$, $\ell_1(h) = h$, and $h(n) = (n^{-1}, n^{-1} + n^{-3})$
($n \ge 1$), the Gram matrix is invertible, the first OLS weight equals $1 + n^2 \to \infty$,
and pilot biases $\delta_1(n) = n^{-3/2}$, $\delta_2(n) = 0$ satisfy
$\delta_i(n) = o(\max_j h_j(n))$ while the OLS-weighted bias error equals
$n^{1/2} + n^{-3/2} \to \infty$. -/
theorem erratum1_unbounded_ols_weights_blowup (m β₀ : ℝ) :
    let h : ℕ → Fin 2 → ℝ := fun n ↦ ![(n : ℝ)⁻¹, (n : ℝ)⁻¹ + ((n : ℝ) ^ 3)⁻¹]
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun n ↦ biasDesignMatrix (fun _ x ↦ x) (fun i _ ↦ h n i)
    let δ : ℕ → Fin 2 → ℝ := fun n ↦ ![(n : ℝ) ^ (-(3 / 2 : ℝ)), 0]
    let mHat : ℕ → Fin 2 → Unit → ℝ := fun n i _ ↦ m + h n i * β₀ + δ n i
    (∀ n : ℕ, 1 ≤ n → IsUnit ((H n)ᵀ * H n)) ∧
    (∀ n : ℕ, 1 ≤ n → olsBiasWeight (H n) 0 = 1 + (n : ℝ) ^ 2) ∧
    Tendsto (fun n ↦ olsBiasWeight (H n) 0) atTop atTop ∧
    (∀ i : Fin 2, (fun n ↦ δ n i) =o[atTop] (fun n ↦ max (h n 0) (h n 1))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∫ ω, biasReducedEstimator (H n) (mHat n) ω ∂(Measure.dirac ())) - m =
        (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    Tendsto
      (fun n ↦ (∫ ω, biasReducedEstimator (H n) (mHat n) ω ∂(Measure.dirac ())) - m)
      atTop atTop := by
  intro h H δ mHat
  have hHeq : ∀ n : ℕ, H n = oneParamDesignMatrix (h n) :=
    fun n ↦ (oneParamDesignMatrix_def (h n)).symm
  have hne : ∀ n : ℕ, 1 ≤ n → h n 0 ≠ h n 1 := fun n hn heq ↦ by
    have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith [inv_pos.mpr (pow_pos hx 3)]
  have hUnit : ∀ n : ℕ, 1 ≤ n → IsUnit ((H n)ᵀ * H n) := fun n hn ↦ by
    rw [hHeq n]
    exact isUnit_oneParamDesignMatrix_transpose_mul ⟨0, 1, hne n hn⟩
  have hw0 : ∀ n : ℕ, 1 ≤ n → olsBiasWeight (H n) 0 = 1 + (n : ℝ) ^ 2 := fun n hn ↦ by
    have hx : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hHeq n, olsBiasWeight_oneParamDesignMatrix_eq, oneParamWeight_def]
    simp only [Fin.sum_univ_two, h, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnum : ((n : ℝ)⁻¹ ^ 2 + ((n : ℝ)⁻¹ + ((n : ℝ) ^ 3)⁻¹) ^ 2) -
        (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ + ((n : ℝ)⁻¹ + ((n : ℝ) ^ 3)⁻¹)) =
        (1 + (n : ℝ) ^ 2) * (((n : ℝ) ^ 3)⁻¹) ^ 2 := by field_simp; ring
    have hden : (2 : ℝ) * ((n : ℝ)⁻¹ ^ 2 + ((n : ℝ)⁻¹ + ((n : ℝ) ^ 3)⁻¹) ^ 2) -
        ((n : ℝ)⁻¹ + ((n : ℝ)⁻¹ + ((n : ℝ) ^ 3)⁻¹)) ^ 2 =
        (((n : ℝ) ^ 3)⁻¹) ^ 2 := by ring
    push_cast
    rw [hnum, hden, mul_div_cancel_right₀ _ (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 3 hx)))]
  have hw_top : Tendsto (fun n ↦ olsBiasWeight (H n) 0) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop)
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (hw0 n hn).symm
  have h_littleO : ∀ i : Fin 2, (fun n ↦ δ n i) =o[atTop] (fun n ↦ max (h n 0) (h n 1)) := by
    intro i; fin_cases i
    · have h1 : (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) =o[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hc)] with n hn hlt
        have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
        have hfac : (n : ℝ) ^ (-(3 / 2 : ℝ)) =
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hx]; norm_num
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hx.le _)
      have h2 : (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) =O[atTop] (fun n ↦ max (h n 0) (h n 1)) := by
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos3 : 0 ≤ ((n : ℝ) ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hx.le 3)
        have hmax : (n : ℝ)⁻¹ ≤ max (h n 0) (h n 1) := by
          simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact le_max_of_le_right (by linarith)
        rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), one_mul,
          Real.norm_of_nonneg ((inv_nonneg.mpr hx.le).trans hmax)]
        exact hmax
      exact h1.trans_isBigO h2
    · simp [δ]
  have herr_eq : ∀ n : ℕ, 1 ≤ n →
      (∫ ω, biasReducedEstimator (H n) (mHat n) ω ∂(Measure.dirac ())) - m =
        (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (-(3 / 2 : ℝ)) := fun n hn ↦ by
    have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm0 : mHat n 0 () - m - ∑ k : Fin 1, h n 0 * ![β₀] k = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      simp only [Fin.sum_univ_one, mHat, δ, Matrix.cons_val_zero]; ring
    have hδ1 : δ n 1 = 0 := rfl
    have hterm1 : mHat n 1 () - m - ∑ k : Fin 1, h n 1 * ![β₀] k = 0 := by
      simp only [Fin.sum_univ_one, mHat, hδ1, Matrix.cons_val_zero]; ring
    rw [integral_dirac, biasReducedEstimator_sub (hUnit n hn) (mHat n) m ![β₀] (),
      Fin.sum_univ_two, hterm0, hterm1, mul_zero, add_zero, hw0 n hn]
    have hpow2 : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (n : ℝ) 2).symm
    rw [add_mul, one_mul, hpow2, ← Real.rpow_add hx, add_comm]
    norm_num
  have herr_top : Tendsto
      (fun n ↦ (∫ ω, biasReducedEstimator (H n) (mHat n) ω ∂(Measure.dirac ())) - m)
      atTop atTop := by
    have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [herr_eq n hn]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-(3 / 2 : ℝ))]
  exact ⟨hUnit, hw0, hw_top, h_littleO, herr_eq, herr_top⟩

/-! ### 2. Erratum 2: Boundary Term and Sign in $M_{3,\chi}$ -/

/-- Counterexample to the formula for $M_{3,\chi}$ in `arXiv:2511.16389v1` (lines 397 and 743):
for the one-sided kernel $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$ and $\tau_0(s) = s$, the true
corrected moment equals $5/12$, whereas omitting $K(1)$ and negating the integral yields $7/12$. -/
theorem erratum2_momentThree_sign_and_boundary :
    let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0
    IsOneSidedKernel K ∧
    kernelMomentThree K (fun s ↦ s) = 5 / 12 ∧
    (∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv K s + 2 * s * K s) * s) = 7 / 12 ∧
    (∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv K s + 2 * s * K s) * s) ≠
      kernelMomentThree K (fun s ↦ s) := by
  change IsOneSidedKernel triKernel ∧
    kernelMomentThree triKernel (fun s ↦ s) = 5 / 12 ∧
    (∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv triKernel s + 2 * s * triKernel s) * s) = 7 / 12 ∧
    (∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv triKernel s + 2 * s * triKernel s) * s) ≠
      kernelMomentThree triKernel (fun s ↦ s)
  have hint_paper :
      (∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv triKernel s + 2 * s * triKernel s) * s) =
        7 / 12 := by
    rw [integral_Icc_eq_interval zero_le_one]
    have hcongr : (∫ s in (0 : ℝ)..1, (s ^ 2 * deriv triKernel s + 2 * s * triKernel s) * s) =
        ∫ s in (0 : ℝ)..1, (4 * s ^ 2 - 3 * s ^ 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs1 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hs.1, lt_of_le_of_ne hs.2 fun h ↦ hs1 (by simp [h])⟩
      have hKs : triKernel s = 2 - s :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2⟩ h
      rw [deriv_triKernel_Ioo hs_Ioo, hKs]; ring
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ 3 - (3 / 4 : ℝ) * s ^ 4)
      (f' := fun s : ℝ ↦ 4 * s ^ 2 - 3 * s ^ 3)
      (fun s _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (4 / 3 : ℝ) * x ^ 3 - (3 / 4 : ℝ) * x ^ 4)
            ((4 / 3 : ℝ) * (3 * s ^ 2 * 1) - (3 / 4 : ℝ) * (4 * s ^ 3 * 1)) s :=
          (((hasDerivAt_id s).pow 3).const_mul (4 / 3 : ℝ)).sub
            (((hasDerivAt_id s).pow 4).const_mul (3 / 4 : ℝ))
        exact hd.congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * s ^ 2 - 3 * s ^ 3).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hm3 : kernelMomentThree triKernel (fun s ↦ s) = 5 / 12 := by
    rw [kernelMomentThree_apply, hint_paper]
    have hK1 : triKernel 1 = 1 := by norm_num [triKernel]
    linarith
  refine ⟨isOneSidedKernel_triKernel, hm3, hint_paper, ?_⟩
  rw [hint_paper, hm3]; norm_num

/-! ### 3. Erratum 3: Support Truncation and Product Rule in $M_{2,i_1,i_2,\chi}$ -/

/-- Counterexample to the formula for $M_{2,i_1,i_2,\chi}$ in `arXiv:2511.16389v1` (lines 461
and 839--849): for $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$, $C_1 = 1$, $C_2 = 2$, and
$\tau_0(s) = s$, the true cross-moment equals $4/3$, whereas integrating over $[0,1]$ without the
second factor's derivative gives $5/24$. -/
theorem erratum3_crossMomentTwo_support_and_product_rule :
    let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0
    IsOneSidedKernel K ∧
    kernelCrossMomentTwo K (fun s ↦ s) 1 2 = 4 / 3 ∧
    K 1 * K 2 - (∫ s in Set.Icc (0 : ℝ) 1, K s * deriv K (s * 2) * s) = 5 / 24 ∧
    K 1 * K 2 - (∫ s in Set.Icc (0 : ℝ) 1, K s * deriv K (s * 2) * s) ≠
      kernelCrossMomentTwo K (fun s ↦ s) 1 2 := by
  change IsOneSidedKernel triKernel ∧
    kernelCrossMomentTwo triKernel (fun s ↦ s) 1 2 = 4 / 3 ∧
    triKernel 1 * triKernel 2 -
      (∫ s in Set.Icc (0 : ℝ) 1, triKernel s * deriv triKernel (s * 2) * s) = 5 / 24 ∧
    triKernel 1 * triKernel 2 -
      (∫ s in Set.Icc (0 : ℝ) 1, triKernel s * deriv triKernel (s * 2) * s) ≠
        kernelCrossMomentTwo triKernel (fun s ↦ s) 1 2
  have h1 : ({(1 / 2 : ℝ)} : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr (measure_singleton (1 / 2))
  have hm2 : kernelCrossMomentTwo triKernel (fun s ↦ s) 1 2 = 4 / 3 := by
    rw [kernelCrossMomentTwo_apply]
    have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    have hdiv : (2 : ℝ) / 1 = 2 := by norm_num
    rw [hmin, hdiv]
    dsimp only
    rw [integral_Icc_eq_interval (by norm_num)]
    have hcongr : (∫ s in (0 : ℝ)..(1 / 2),
        (deriv triKernel s * triKernel (s * 2) + 2 * triKernel s * deriv triKernel (s * 2)) * s) =
        ∫ s in (0 : ℝ)..(1 / 2), (4 * s ^ 2 - 6 * s) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num)]
      filter_upwards [h1] with s hs1 hs
      have hs_half : s < 1 / 2 := lt_of_le_of_ne hs.2 fun h ↦ hs1 (by simp [h])
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith⟩
      have h2s_Ioo : s * 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      have hKs : triKernel s = 2 - s :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs_Ioo.2.le⟩ h
      have hK2s : triKernel (s * 2) = 2 - s * 2 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h2s_Ioo.1.le, h2s_Ioo.2.le⟩ h
      rw [deriv_triKernel_Ioo hs_Ioo, deriv_triKernel_Ioo h2s_Ioo, hKs, hK2s]; ring
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ 3 - 3 * s ^ 2)
      (f' := fun s : ℝ ↦ 4 * s ^ 2 - 6 * s)
      (fun s _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (4 / 3 : ℝ) * x ^ 3 - 3 * x ^ 2)
            ((4 / 3 : ℝ) * (3 * s ^ 2 * 1) - 3 * (2 * s ^ 1 * 1)) s :=
          (((hasDerivAt_id s).pow 3).const_mul (4 / 3 : ℝ)).sub
            (((hasDerivAt_id s).pow 2).const_mul (3 : ℝ))
        exact hd.congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * s ^ 2 - 6 * s).intervalIntegrable 0 (1 / 2))
    have hKhalf : triKernel (1 / 2) = 3 / 2 := by norm_num [triKernel]
    have hK1 : triKernel ((1 / 2) * 2) = 1 := by norm_num [triKernel]
    rw [hftc, hKhalf, hK1]; norm_num
  have hpaper : triKernel 1 * triKernel 2 -
      (∫ s in Set.Icc (0 : ℝ) 1, triKernel s * deriv triKernel (s * 2) * s) = 5 / 24 := by
    rw [integral_Icc_eq_interval zero_le_one]
    have hint_left : IntervalIntegrable (fun s ↦ triKernel s * deriv triKernel (s * 2) * s)
        volume 0 (1 / 2) := by
      refine IntervalIntegrable.congr_ae
        ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 - 2 * s).intervalIntegrable 0 (1 / 2)) ?_
      rw [Set.uIoc_of_le (by norm_num), EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [h1] with s hs1 hs
      have hs_half : s < 1 / 2 := lt_of_le_of_ne hs.2 fun h ↦ hs1 (by simp [h])
      have hKs : triKernel s = 2 - s :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, by linarith⟩ h
      rw [hKs, deriv_triKernel_Ioo ⟨by linarith [hs.1], by linarith⟩]; ring
    have hint_right : IntervalIntegrable (fun s ↦ triKernel s * deriv triKernel (s * 2) * s)
        volume (1 / 2) 1 := by
      refine IntervalIntegrable.congr_ae (intervalIntegrable_const (c := (0 : ℝ))) ?_
      rw [Set.uIoc_of_le (by norm_num), EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [deriv_triKernel_Ioi (by linarith [hs.1])]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hval_left : (∫ s in (0 : ℝ)..(1 / 2), triKernel s * deriv triKernel (s * 2) * s) =
        -5 / 24 := by
      have hcongr : (∫ s in (0 : ℝ)..(1 / 2), triKernel s * deriv triKernel (s * 2) * s) =
          ∫ s in (0 : ℝ)..(1 / 2), (s ^ 2 - 2 * s) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        filter_upwards [h1] with s hs1 hs
        have hs_half : s < 1 / 2 := lt_of_le_of_ne hs.2 fun h ↦ hs1 (by simp [h])
        have hKs : triKernel s = 2 - s :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, by linarith⟩ h
        rw [hKs, deriv_triKernel_Ioo ⟨by linarith [hs.1], by linarith⟩]; ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3 - s ^ 2)
        (f' := fun s : ℝ ↦ s ^ 2 - 2 * s)
        (fun s _ ↦ by
          have hd : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 3 - x ^ 2)
              ((1 / 3 : ℝ) * (3 * s ^ 2 * 1) - (2 * s ^ 1 * 1)) s :=
            (((hasDerivAt_id s).pow 3).const_mul (1 / 3 : ℝ)).sub ((hasDerivAt_id s).pow 2)
          exact hd.congr_deriv (by ring))
        ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 - 2 * s).intervalIntegrable 0 (1 / 2))
      rw [hftc]; norm_num
    have hval_right : (∫ s in (1 / 2 : ℝ)..1, triKernel s * deriv triKernel (s * 2) * s) = 0 := by
      have hcongr : (∫ s in (1 / 2 : ℝ)..1, triKernel s * deriv triKernel (s * 2) * s) =
          ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        refine Eventually.of_forall fun s hs ↦ ?_
        rw [deriv_triKernel_Ioi (by linarith [hs.1])]; ring
      rw [hcongr, intervalIntegral.integral_zero]
    have hK2 : triKernel 2 = 0 := by norm_num [triKernel]
    rw [hval_left, hval_right, hK2]; norm_num
  refine ⟨isOneSidedKernel_triKernel, hm2, hpaper, ?_⟩
  rw [hpaper, hm2]; norm_num

/-! ### 4. Erratum 4: Linear-$b$ Third Column in $H_2$ -/

/-- Counterexample to the linear-$b$ design matrix $H_2$ in `arXiv:2511.16389v1` (lines 375--379):
for $B = 3$, $C = (1, 2, 3)$, and $C' = (1, 2, 4)$, the linear-$b$ matrix has invertible Gram
matrix, yet its OLS weights fail to annihilate $C'_i{}^2$ (giving $-2 \ne 0$), whereas the
quadratic-$b$ design matrix `twoParamSqDesignMatrix C C'` annihilates $C'_i{}^2$. -/
theorem erratum4_H2_linear_b_fails_quadratic_annihilation :
    let C : Fin 3 → ℝ := ![1, 2, 3]
    let C' : Fin 3 → ℝ := ![1, 2, 4]
    let H2Paper : Matrix (Fin 3) (Fin 3) ℝ :=
      biasDesignMatrix (Fin.cases id (fun _ ↦ id)) (fun i j ↦ Fin.cases (C i) (fun _ ↦ C' i) j)
    IsUnit (H2Paperᵀ * H2Paper) ∧
    (∑ i : Fin 3, olsBiasWeight H2Paper i * C' i ^ 2) = -2 ∧
    (∑ i : Fin 3, olsBiasWeight H2Paper i * C' i ^ 2) ≠ 0 ∧
    IsUnit ((twoParamSqDesignMatrix C C')ᵀ * twoParamSqDesignMatrix C C') ∧
    (∑ i : Fin 3, twoParamWeight C C' i * C' i ^ 2) = 0 := by
  intro C C' H2Paper
  have h1_2 : (1 : Fin 2) = Fin.succ 0 := rfl
  have h1_3 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2_3 : (2 : Fin 3) = Fin.succ 1 := rfl
  have hUnitPaper : IsUnit (H2Paperᵀ * H2Paper) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    have hdet : H2Paper.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp only [H2Paper, biasDesignMatrix_zero, h1_3, h2_3, biasDesignMatrix_succ, h1_2,
        Fin.cases_zero, Fin.cases_succ, id_eq, C, C', Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    exact IsUnit.mk0 _ (mul_ne_zero hdet hdet)
  let w := olsBiasWeight H2Paper
  have hb00 :
      Fin.cases id (fun _ ↦ id) (0 : Fin 2)
        (Fin.cases (C 0) (fun _ ↦ C' 0) (0 : Fin 2)) = (1 : ℝ) := by
    norm_num [C]
  have hb10 :
      Fin.cases id (fun _ ↦ id) (0 : Fin 2)
        (Fin.cases (C 1) (fun _ ↦ C' 1) (0 : Fin 2)) = (2 : ℝ) := by
    norm_num [C]
  have hb20 :
      Fin.cases id (fun _ ↦ id) (0 : Fin 2)
        (Fin.cases (C 2) (fun _ ↦ C' 2) (0 : Fin 2)) = (3 : ℝ) := by
    norm_num [C]
  have hb01 :
      Fin.cases id (fun _ ↦ id) (1 : Fin 2)
        (Fin.cases (C 0) (fun _ ↦ C' 0) (1 : Fin 2)) = (1 : ℝ) := by
    rw [h1_2, Fin.cases_succ, Fin.cases_succ]; norm_num [C']
  have hb11 :
      Fin.cases id (fun _ ↦ id) (1 : Fin 2)
        (Fin.cases (C 1) (fun _ ↦ C' 1) (1 : Fin 2)) = (2 : ℝ) := by
    rw [h1_2, Fin.cases_succ, Fin.cases_succ]; norm_num [C']
  have hb21 :
      Fin.cases id (fun _ ↦ id) (1 : Fin 2)
        (Fin.cases (C 2) (fun _ ↦ C' 2) (1 : Fin 2)) = (4 : ℝ) := by
    rw [h1_2, Fin.cases_succ, Fin.cases_succ]; norm_num [C']
  have hc'0 : C' 0 = 1 := by norm_num [C']
  have hc'1 : C' 1 = 2 := by norm_num [C']
  have hc'2 : C' 2 = 4 := by norm_num [C']
  have hsum1 : w 0 + w 1 + w 2 = 1 := by
    simpa only [Fin.sum_univ_three] using
      sum_olsBiasWeight_biasDesignMatrix_eq_one hUnitPaper
  have hsumC : w 0 * 1 + w 1 * 2 + w 2 * 3 = 0 := by
    simpa only [Fin.sum_univ_three, hb00, hb10, hb20] using
      sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero hUnitPaper 0
  have hsumC' : w 0 * 1 + w 1 * 2 + w 2 * 4 = 0 := by
    simpa only [Fin.sum_univ_three, hb01, hb11, hb21] using
      sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero hUnitPaper 1
  have hquad_paper : (∑ i : Fin 3, olsBiasWeight H2Paper i * C' i ^ 2) = -2 := by
    change ∑ i : Fin 3, w i * C' i ^ 2 = -2
    simp only [Fin.sum_univ_three, hc'0, hc'1, hc'2]
    linarith
  have hUnitSq : IsUnit ((twoParamSqDesignMatrix C C')ᵀ * twoParamSqDesignMatrix C C') := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    have hdet : (twoParamSqDesignMatrix C C').det ≠ 0 := by
      rw [Matrix.det_fin_three]
      norm_num [twoParamSqDesignMatrix_zero, twoParamSqDesignMatrix_one,
        twoParamSqDesignMatrix_two, C, C']
    exact IsUnit.mk0 _ (mul_ne_zero hdet hdet)
  refine ⟨hUnitPaper, hquad_paper, ?_, hUnitSq, sum_twoParamWeight_mul_snd_sq_eq_zero hUnitSq⟩
  rw [hquad_paper]; norm_num

/-! ### 5. Erratum 5: Negative Quadratic Bandwidth Moment $\sum g_{i,1} h_i^2 < 0$ -/

/-- Counterexample to the claimed strict positivity $\sum_{i=1}^B g_{i,1} h_i^2 > 0$ in
`arXiv:2511.16389v1` (line 752): for $B = 2$ and $h = (1, 2)$, the weighted second moment equals
$-2 < 0$. -/
theorem erratum5_sum_g_mul_h_sq_negative :
    let h : Fin 2 → ℝ := ![1, 2]
    (∑ i : Fin 2, oneParamWeight h i * h i ^ 2) = -2 ∧
    (∑ i : Fin 2, oneParamWeight h i * h i ^ 2) < 0 := by
  intro h
  have heq : (∑ i : Fin 2, oneParamWeight h i * h i ^ 2) = -2 := by
    norm_num [Fin.sum_univ_two, oneParamWeight_def, h]
  exact ⟨heq, by linarith⟩

/-! ### 6. Erratum 6: Unconditional Fourth-Moment Insufficiency in Theorem 3.9 -/

/-- Counterexample to the unconditional fourth-moment assumption
$\mathbb{E}[|\Phi_n(Y_1)|^4] < \infty$ in Theorem 3.9 (`TheoAsymNorm`, `arXiv:2511.16389v1`,
line 476): for
conditional density estimation $\Phi_n(y) = b_n^{-1} K_0((y - y_0)/b_n)$ with uniform kernel
$K_0(t) = \frac{1}{2}\mathbf{1}_{[-1,1]}(t)$, $b_n = (n + 1)^{-2}$, and $L_n = (n + 1)^{-1/2}$,
each $\Phi_n$ has finite $L^4$ norm (with $\int |\Phi_n|^4 = \frac{1}{8}(n + 1)^6$), while
$n b_n L_n \to 0$, so the density Lyapunov ratio $(n b_n L_n)^{-1} \to \infty$. -/
theorem erratum6_global_fourth_moment_insufficient (y₀ : ℝ) :
    let K₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0
    let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)
    let L : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    let Φ : ℕ → ℝ → ℝ := fun n y ↦ (b n)⁻¹ * K₀ ((y - y₀) / b n)
    IsSecondOrderSymmKernel K₀ ∧
    (∀ n : ℕ, MemLp (Φ n) 4 volume) ∧
    (∀ n : ℕ, (∫ y, |Φ n y| ^ 4) = (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ 6) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * L n) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * b n * L n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * b n * L n)⁻¹) atTop atTop := by
  change IsSecondOrderSymmKernel boxKernel ∧
    (∀ n : ℕ, MemLp (fun y ↦ (((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹ *
      boxKernel ((y - y₀) / ((n : ℝ) + 1) ^ (-2 : ℝ))) 4 volume) ∧
    (∀ n : ℕ, (∫ y, |(((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹ *
      boxKernel ((y - y₀) / ((n : ℝ) + 1) ^ (-2 : ℝ))| ^ 4) = (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ 6) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))⁻¹)
      atTop atTop
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)
  let L : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  let Φ : ℕ → ℝ → ℝ := fun n y ↦ (b n)⁻¹ * boxKernel ((y - y₀) / b n)
  have hb_pos : ∀ n : ℕ, 0 < b n := fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hΦ_ind : ∀ n : ℕ, Φ n =
      (Set.Icc (y₀ - b n) (y₀ + b n)).indicator (fun _ ↦ (b n)⁻¹ * (1 / 2 : ℝ)) := fun n ↦ by
    ext y; dsimp [Φ, boxKernel]
    have hiff : (y - y₀) / b n ∈ Set.Icc (-1 : ℝ) 1 ↔ y ∈ Set.Icc (y₀ - b n) (y₀ + b n) := by
      rw [Set.mem_Icc, Set.mem_Icc, le_div_iff₀ (hb_pos n), div_le_iff₀ (hb_pos n)]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases hy : y ∈ Set.Icc (y₀ - b n) (y₀ + b n)
    · rw [Set.indicator_of_mem hy, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hy) h]
    · rw [Set.indicator_of_notMem hy, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hy, mul_zero]
  have hMemLp : ∀ n : ℕ, MemLp (Φ n) 4 volume := fun n ↦ by
    rw [hΦ_ind n]
    exact memLp_indicator_const 4 measurableSet_Icc.nullMeasurableSet ((b n)⁻¹ * (1 / 2 : ℝ))
      (Or.inr measure_Icc_lt_top.ne)
  have hint4 : ∀ n : ℕ, (∫ y, |Φ n y| ^ 4) = (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ 6 := fun n ↦ by
    have hab : y₀ - b n ≤ y₀ + b n := by linarith [hb_pos n]
    have heq : (fun y ↦ |Φ n y| ^ 4) =
        (Set.Icc (y₀ - b n) (y₀ + b n)).indicator (fun _ ↦ ((b n)⁻¹ * (1 / 2 : ℝ)) ^ 4) := by
      ext y; rw [hΦ_ind n]
      by_cases hy : y ∈ Set.Icc (y₀ - b n) (y₀ + b n)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hb_pos n).le) (by norm_num))]
      · simp [hy]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hab]
    have hb_inv : (b n)⁻¹ = ((n : ℝ) + 1) ^ (2 : ℝ) := by
      dsimp [b]; rw [← Real.rpow_neg (by positivity), neg_neg]
    have hpow6 : (((n : ℝ) + 1) ^ (2 : ℝ)) ^ 3 = ((n : ℝ) + 1) ^ 6 := by
      rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ (2 : ℝ)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 6]
      norm_num
    calc ((y₀ + b n) - (y₀ - b n)) * ((b n)⁻¹ * (1 / 2 : ℝ)) ^ 4
        = (1 / 8 : ℝ) * (b n * (b n)⁻¹) * ((b n)⁻¹) ^ 3 := by ring
      _ = (1 / 8 : ℝ) * 1 * ((b n)⁻¹) ^ 3 := by rw [mul_inv_cancel₀ (hb_pos n).ne']
      _ = (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ 6 := by rw [mul_one, hb_inv, hpow6]
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hnL_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * L n) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
        atTop atTop :=
      Tendsto.atTop_add
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hshift)
        (Tendsto.neg ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hshift))
    exact h1.congr fun n ↦ (nat_mul_rpow_neg_half n).symm
  have hnbL_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * b n * L n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) - ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hshift).sub
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp hshift)
    exact h1.congr fun n ↦ (nat_mul_rpow_neg_two_mul_neg_half n).symm
  have hlyap_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) * b n * L n)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnbL_zero ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (hb_pos n))
      (Real.rpow_pos_of_pos (by positivity) _)
  exact ⟨isSecondOrderSymmKernel_boxKernel, hMemLp, hint4, hnL_top, hnbL_zero, hlyap_top⟩

/-! ### 7. Joint Infinite-Dimensional $\ell^2(\mathbb{N})$ Intended-Domain Witness -/

private lemma not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ)) := by
    refine linearIndependent_iff.mpr fun g hg ↦ Finsupp.ext fun k ↦ ?_
    have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f k) hg
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, lp.coeFn_zero, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbk.symm)
      (fun hk_not ↦ by simp [Finsupp.notMem_support_iff.mp hk_not])] at hk
    simpa using hk
  intro hfin
  have hcard := (hli.comp (fun i : Fin (Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1) ↦ (i : ℕ))
    Fin.val_injective).fintype_card_le_finrank
  simp at hcard

/-- Joint intended-domain witness on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), simultaneously instantiating the kernel regularity
conditions, positive first small-ball moment, OLS weight normalization/cancellation/negativity,
and the small-ball, conditional mean, conditional radial difference, and conditional variance
predicates on a concrete probability space. -/
theorem l2_joint_intended_domain_witness :
    let mE : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    let χ : lp (fun _ : ℕ ↦ ℝ) 2 := 0
    let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0
    let K₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0
    let C : Fin 2 → ℝ := ![2, 3]
    let h₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let hBw : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    let ℓ : ℝ → ℝ := fun t ↦ t ^ 2
    let r : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ ‖x‖
    let φ : ℝ → ℝ := fun s ↦ s
    let τ₀ : ℝ → ℝ := fun s ↦ s ^ 2
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let X₀ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun ω ↦ (max 0 (min 1 ω)) • lp.single (2 : ℝ≥0∞) 0 (1 : ℝ)
    let Y₀ : ℝ → ℝ := fun ω ↦ r (X₀ ω)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    IsOneSidedKernel K ∧
    IsSecondOrderSymmKernel K₀ ∧
    0 < kernelMomentOne K τ₀ ∧
    (∀ n : ℕ, ∑ i : Fin 2, oneParamWeight (fun k ↦ C k * h₀ n) i = 1) ∧
    (∀ n : ℕ, ∑ i : Fin 2, oneParamWeight (fun k ↦ C k * h₀ n) i * (C i * h₀ n) = 0) ∧
    (∑ i : Fin 2, oneParamWeight C i * C i ^ 2) < 0 ∧
    (∀ t, 0 ≤ t → 0 ≤ ℓ t) ∧
    IsProbabilityMeasure P ∧
    BandwidthSmallBallCond P X₀ χ hBw ∧
    UniformSmallBallControl P X₀ {χ} (fun t ↦ min t 1) (fun s ↦ s) (1 / 2) 2 ∧
    @IsCondMeanVersion (lp (fun _ : ℕ ↦ ℝ) 2) ℝ mE _ P X₀ Y₀ r ∧
    @IsCondRadialDiff (lp (fun _ : ℕ ↦ ℝ) 2) ℝ _ _ P X₀ r χ φ ∧
    @IsCondVarVersion (lp (fun _ : ℕ ↦ ℝ) 2) ℝ mE _ P X₀ Y₀ r (fun _ ↦ 0) := by
  intro mE χ K K₀ C h₀ hBw ℓ r φ τ₀ P X₀ Y₀
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := mE
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have hProb : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hC_ne : ∃ i j : Fin 2, C i ≠ C j := ⟨0, 1, by simp [C]⟩
  have hC_pos : ∀ k : Fin 2, 0 < C k := fun k ↦ by fin_cases k <;> norm_num [C]
  have hh₀_ne : ∀ n : ℕ, h₀ n ≠ 0 := fun _ ↦ inv_ne_zero (by positivity)
  have hX₀_norm : ∀ ω : ℝ, ‖X₀ ω‖ = max 0 (min 1 ω) := fun ω ↦ by
    dsimp [X₀]
    rw [norm_smul, Real.norm_of_nonneg (le_max_left 0 _), lp.norm_single (by norm_num),
      Real.norm_of_nonneg zero_le_one, mul_one]
  have hball_eq : ∀ {t : ℝ}, 0 ≤ t → smallBallProb P X₀ χ t = min t 1 := fun {t} ht ↦ by
    rw [smallBallProb_apply]
    have hset : {ω : ℝ | ‖X₀ ω - χ‖ ≤ t} ∩ Set.Icc 0 1 = Set.Icc 0 (min t 1) := by
      ext ω; simp only [χ, sub_zero, hX₀_norm, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hle, h0, h1⟩
        rw [min_eq_right h1, max_eq_right h0] at hle
        exact ⟨h0, le_min hle h1⟩
      · rintro ⟨h0, hle⟩
        have h1 : ω ≤ 1 := hle.trans (min_le_right t 1)
        rw [min_eq_right h1, max_eq_right h0]
        exact ⟨hle.trans (min_le_left t 1), h0, h1⟩
    have h1 : P.real {ω | ‖X₀ ω - χ‖ ≤ t} = (volume (Set.Icc 0 (min t 1))).toReal := by
      simp only [P, Measure.real, Measure.restrict_apply' measurableSet_Icc, hset]
    rw [h1, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min ht zero_le_one)]
  have hbw : BandwidthSmallBallCond P X₀ χ hBw := by
    refine ⟨fun _ ↦ Real.rpow_pos_of_pos (by positivity) _, ?_, ?_, ?_⟩
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    · rw [hball_eq le_rfl]; norm_num
    · have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
          atTop atTop :=
        Tendsto.atTop_add
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hshift)
          (Tendsto.neg ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hshift))
      refine h1.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle1 : hBw n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
      rw [hball_eq (Real.rpow_nonneg hpos.le _), min_eq_left hle1]
      exact (nat_mul_rpow_neg_half n).symm
  have hB1 : UniformSmallBallControl P X₀ {χ} (fun t ↦ min t 1) (fun s ↦ s) (1 / 2) 2 := by
    rw [uniformSmallBallControl_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun h hh ↦ le_min hh zero_le_one,
      ⟨1, zero_lt_one, 1, zero_le_one, fun t ht ↦ ?_⟩, ?_, ?_⟩
    · have heq : Set.EqOn (fun x : ℝ ↦ min x 1) id (Set.Ico 0 1) :=
        fun x hx ↦ min_eq_left hx.2.le
      have hd : HasDerivWithinAt (fun x : ℝ ↦ min x 1) 1 (Set.Ico 0 1) t :=
        ((hasDerivAt_id t).hasDerivWithinAt (s := Set.Ico 0 1)).congr heq (heq ht)
      rw [hd.derivWithin (uniqueDiffOn_Ico 0 1 t ht)]
      exact ⟨hd, by norm_num⟩
    · intro x hx h hh
      rw [Set.mem_singleton_iff.mp hx, ← smallBallProb_apply, hball_eq hh.le]
      have hm_pos : 0 < min h 1 := lt_min hh zero_lt_one
      exact ⟨by linarith, by linarith⟩
    · intro s hs
      have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, min (h * s) 1 / min h 1 = s := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        have hhs : h * s ≤ 1 := by nlinarith [hh.1, hh.2, hs.1, hs.2]
        rw [min_eq_left hhs, min_eq_left hh.2.le, mul_div_cancel_left₀ s hh.1.ne']
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hX₀_cont : Continuous X₀ :=
    ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const)
  have hY₀_int : Integrable Y₀ P :=
    Continuous.integrableOn_Icc (continuous_norm.comp hX₀_cont)
  have hmean : IsCondMeanVersion P X₀ Y₀ r := by
    have hY0_eq : Y₀ = r ∘ X₀ := rfl
    refine ⟨hY₀_int, continuous_norm.measurable, ?_⟩
    rw [hY0_eq, condExp_of_stronglyMeasurable hX₀_cont.measurable.comap_le
      (continuous_norm.stronglyMeasurable.comp_measurable
        (measurable_iff_comap_le.mpr le_rfl)) (hY0_eq ▸ hY₀_int)]
  have hrad : IsCondRadialDiff P X₀ r χ φ := by
    refine ⟨rfl, measurable_id, fun w hw ⟨M, hM⟩ _ h _ ↦ ?_⟩
    have heq : (fun ω ↦ (r (X₀ ω) - r χ) * w (‖X₀ ω - χ‖ / h)) =
        fun ω ↦ φ ‖X₀ ω - χ‖ * w (‖X₀ ω - χ‖ / h) := by
      ext ω; simp [r, χ, φ]
    rw [← heq]
    have hw_div : Measurable (fun t : ℝ ↦ w (t / h)) :=
      hw.comp ((measurable_id : Measurable (id : ℝ → ℝ)).div_const h)
    have hg_meas : Measurable (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w (‖x - χ‖ / h)) :=
      hw_div.comp (continuous_sub_right χ).norm.measurable
    have hr0 : r χ = 0 := norm_zero
    simp only [hr0, sub_zero]
    exact ⟨(hmean.integrable_mul_comp hX₀_cont.measurable hg_meas
      ⟨M, fun x ↦ hM (‖x - χ‖ / h)⟩).2, trivial⟩
  have hvar : IsCondVarVersion P X₀ Y₀ r (fun _ ↦ 0) := by
    have hzero : (fun ω ↦ (Y₀ ω - r (X₀ ω)) ^ 2) = 0 := by ext ω; simp [Y₀]
    refine ⟨hmean, ?_, ?_⟩
    · refine MemLp.mono' (memLp_const (1 : ℝ))
        (continuous_norm.comp hX₀_cont).measurable.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      simp only [Y₀, r, Real.norm_eq_abs, hX₀_norm]
      rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 ω)
    · rw [hzero]
      refine ⟨integrable_zero _ _ _, measurable_const, ?_⟩
      rw [condExp_zero]; rfl
  exact ⟨not_finiteDimensional_l2_nat, isOneSidedKernel_triKernel,
    isSecondOrderSymmKernel_boxKernel,
    kernelMomentOne_pos isOneSidedKernel_triKernel fun s _ ↦ sq_nonneg s,
    fun n ↦ by
      simp_rw [oneParamWeight_mul_const C (hh₀_ne n)]
      exact sum_oneParamWeight_eq_one hC_ne,
    fun n ↦ sum_oneParamWeight_mul_eq_zero
      ⟨0, 1, fun h ↦ by simp [C, hh₀_ne n] at h⟩,
    sum_oneParamWeight_mul_sq_neg hC_ne hC_pos,
    fun t _ ↦ sq_nonneg t, hProb, hbw, hB1, hmean, hrad, hvar⟩

/-- Concrete infinite-dimensional $\ell^2(\mathbb{N})$ producer witness simultaneously
instantiating `UniformSmallBallRegularity`, `UniformFunctionalBiasExpansion`, and
`UniformJointBiasExpansion` on the unit-interval probability space `volume.restrict [0, 1]`. -/
theorem l2_uniform_predicates_witness :
    let χ : lp (fun _ : ℕ ↦ ℝ) 2 := 0
    let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let X₀ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun ω ↦ (max 0 (min 1 ω)) • lp.single (2 : ℝ≥0∞) 0 (1 : ℝ)
    let m_func : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ min ‖x‖ 1
    let m_joint : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ → ℝ := fun x y ↦ max 0 (min 1 y) * min ‖x‖ 1
    UniformSmallBallRegularity P X₀ {χ} (fun t ↦ min t 1) (fun s ↦ s) (1 / 2) 2 ∧
    @UniformFunctionalBiasExpansion (lp (fun _ : ℕ ↦ ℝ) 2) ℝ _ _ P X₀ K {χ} m_func ∧
    @UniformJointBiasExpansion (lp (fun _ : ℕ ↦ ℝ) 2) ℝ _ _ P X₀ K {χ} (Set.Icc 0 1) m_joint := by
  intro χ K P X₀ m_func m_joint
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have hProb : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hK : IsOneSidedKernel K := isOneSidedKernel_triKernel
  have hX₀_cont : Continuous X₀ :=
    (continuous_const.max (continuous_const.min continuous_id)).smul continuous_const
  have hX₀_norm : ∀ ω : ℝ, ‖X₀ ω‖ = max 0 (min 1 ω) := fun ω ↦ by
    dsimp [X₀]
    rw [norm_smul, Real.norm_of_nonneg (le_max_left 0 _), lp.norm_single (by norm_num),
      Real.norm_of_nonneg zero_le_one, mul_one]
  have hball_eq : ∀ {t : ℝ}, 0 ≤ t → smallBallProb P X₀ χ t = min t 1 := fun {t} ht ↦ by
    rw [smallBallProb_apply]
    have hset : {ω : ℝ | ‖X₀ ω - χ‖ ≤ t} ∩ Set.Icc 0 1 = Set.Icc 0 (min t 1) := by
      ext ω; simp only [χ, sub_zero, hX₀_norm, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hle, h0, h1⟩
        rw [min_eq_right h1, max_eq_right h0] at hle
        exact ⟨h0, le_min hle h1⟩
      · rintro ⟨h0, hle⟩
        have h1 : ω ≤ 1 := hle.trans (min_le_right t 1)
        rw [min_eq_right h1, max_eq_right h0]
        exact ⟨hle.trans (min_le_left t 1), h0, h1⟩
    have h1 : P.real {ω | ‖X₀ ω - χ‖ ≤ t} = (volume (Set.Icc 0 (min t 1))).toReal := by
      simp only [P, Measure.real, Measure.restrict_apply' measurableSet_Icc, hset]
    rw [h1, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min ht zero_le_one)]
  have hB1_ctrl : UniformSmallBallControl P X₀ {χ} (fun t ↦ min t 1) (fun s ↦ s) (1 / 2) 2 :=
    l2_joint_intended_domain_witness.2.2.2.2.2.2.2.2.2.2.1
  have hB1_reg : UniformSmallBallRegularity P X₀ {χ} (fun t ↦ min t 1) (fun s ↦ s) (1 / 2) 2 := by
    rw [uniformSmallBallRegularity_iff]
    refine ⟨hB1_ctrl, ⟨1 / 2, by norm_num, 2, by norm_num, ?_⟩, fun c hc ↦ ?_⟩
    · intro x hx h hh δ hδ
      rw [Set.mem_singleton_iff.mp hx]
      have h_add : 0 ≤ h + δ := by linarith [hh.1, hδ.1]
      have h_sub : 0 ≤ h - δ := by linarith [hh.1, hδ.2]
      have h_add_le : h + δ ≤ 1 := by linarith [hh.2, hδ.2]
      have h_sub_le : h - δ ≤ 1 := by linarith [hh.2, hδ.1]
      have hh_le : h ≤ 1 := by linarith [hh.2]
      rw [hball_eq h_add, hball_eq h_sub, min_eq_left h_add_le, min_eq_left h_sub_le,
        min_eq_left hh_le]
      have hh_ne : h ≠ 0 := hh.1.ne'
      have heq : 2 * (δ / h) * h = (h + δ) - (h - δ) := by field_simp; ring
      linarith
    · refine ⟨c, hc, c, hc, min 1 c⁻¹, lt_min zero_lt_one (inv_pos.mpr hc), fun h hh ↦ ?_⟩
      have hh1 : h ≤ 1 := (hh.2.trans_le (min_le_left 1 c⁻¹)).le
      have hch1 : c * h ≤ 1 :=
        (mul_lt_mul_of_pos_left (hh.2.trans_le (min_le_right 1 c⁻¹)) hc).le.trans_eq
          (mul_inv_cancel₀ hc.ne')
      rw [min_eq_left hh1, min_eq_left hch1]
      exact ⟨le_rfl, le_rfl⟩
  have hmom_eq : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
        kernelMomentZero K id / kernelMomentOne K id| ≤ 0 * h := fun h hh ↦ by
    have hL : 0 < smallBallProb P X₀ χ h := by
      rw [hball_eq hh.1.le, min_eq_left hh.2.le]; exact hh.1
    have hrat : ∀ s ∈ Set.Icc (0 : ℝ) 1, smallBallRatio P X₀ χ h s = s := fun s hs ↦ by
      rw [smallBallRatio_apply, hball_eq (mul_nonneg hh.1.le hs.1), hball_eq hh.1.le,
        min_eq_left (by nlinarith [hh.1, hh.2, hs.1, hs.2]), min_eq_left hh.2.le,
        mul_div_cancel_left₀ s hh.1.ne']
    have hm0 : kernelMomentZero K (smallBallRatio P X₀ χ h) = kernelMomentZero K id := by
      rw [kernelMomentZero_apply, kernelMomentZero_apply]
      exact congrArg (K 1 - ·) (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hrat s hs, id_eq])
    have hm1 : kernelMomentOne K (smallBallRatio P X₀ χ h) = kernelMomentOne K id := by
      rw [kernelMomentOne_apply, kernelMomentOne_apply]
      exact congrArg (K 1 - ·) (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hrat s hs, id_eq])
    have hi0 := integral_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ)
      hX₀_cont.measurable hK hh.1 hL
    have hi1 := integral_kernel_div_smallBallProb (P := P) (χ := χ)
      hX₀_cont.measurable hK hh.1 hL
    rw [hm0, div_eq_iff hL.ne'] at hi0
    rw [hm1, div_eq_iff hL.ne'] at hi1
    rw [hi0, hi1, mul_div_mul_right _ _ hL.ne', sub_self, abs_zero, zero_mul]
  have hB0_func : UniformFunctionalBiasExpansion P X₀ K {χ} m_func := by
    rw [uniformFunctionalBiasExpansion_iff]
    refine ⟨⟨1, zero_le_one, fun x ↦ by
      dsimp only [m_func]
      rw [abs_of_nonneg (le_min (norm_nonneg x) zero_le_one)]
      exact min_le_right _ _⟩,
      fun _ s ↦ min s 1, fun _ ↦ 1, fun _ ↦ id, 1, 1, 0, 0, 1,
      zero_lt_one, zero_le_one, le_rfl, le_rfl, zero_lt_one, fun x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    refine ⟨⟨by norm_num, measurable_id.min measurable_const, fun w hw ⟨M, hM⟩ _ h _ ↦ ?_⟩,
      by norm_num, fun s hs ↦ ?_, hmom_eq⟩
    · have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
        (continuous_sub_right χ).norm.measurable.comp hX₀_cont.measurable
      have heq : (fun ω ↦ (m_func (X₀ ω) - m_func χ) * w (‖X₀ ω - χ‖ / h)) =
          fun ω ↦ min ‖X₀ ω - χ‖ 1 * w (‖X₀ ω - χ‖ / h) := by
        ext ω; simp [m_func, χ]
      rw [heq]
      refine ⟨Integrable.of_bound
        (((measurable_id.min measurable_const).comp hN).mul
          (hw.comp (hN.div_const h))).aestronglyMeasurable
        |M| (.of_forall fun ω ↦ ?_), rfl⟩
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)).trans
        ((hM _).trans (le_abs_self M))
    · dsimp only; rw [min_eq_left hs.2, one_mul, sub_self, abs_zero, zero_mul]
  have hB0_joint : UniformJointBiasExpansion P X₀ K {χ} (Set.Icc 0 1) m_joint := by
    rw [uniformJointBiasExpansion_iff]
    refine ⟨⟨1, zero_le_one, fun x y ↦ by
      dsimp only [m_joint]
      rw [abs_mul, abs_of_nonneg (le_max_left 0 _),
        abs_of_nonneg (le_min (norm_nonneg x) zero_le_one)]
      exact (mul_le_of_le_one_left (le_min (norm_nonneg x) zero_le_one)
        (max_le zero_le_one (min_le_left 1 y))).trans (min_le_right _ _)⟩,
      fun y _ s ↦ max 0 (min 1 y) * min s 1, fun y _ ↦ max 0 (min 1 y), fun _ ↦ id,
      1, 1, 0, 0, 1, zero_lt_one, zero_le_one, le_rfl, le_rfl, zero_lt_one,
      fun y _ x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    set cy : ℝ := max 0 (min 1 y)
    have hcy_nn : 0 ≤ cy := le_max_left 0 _
    have hcy_le1 : cy ≤ 1 := max_le zero_le_one (min_le_left 1 y)
    refine ⟨⟨by simp, measurable_const.mul (measurable_id.min measurable_const),
      fun w hw ⟨M, hM⟩ _ h _ ↦ ?_⟩,
      by rw [abs_of_nonneg hcy_nn]; exact hcy_le1, fun s hs ↦ ?_, hmom_eq⟩
    · have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
        (continuous_sub_right χ).norm.measurable.comp hX₀_cont.measurable
      have heq : (fun ω ↦ (m_joint (X₀ ω) y - m_joint χ y) * w (‖X₀ ω - χ‖ / h)) =
          fun ω ↦ (cy * min ‖X₀ ω - χ‖ 1) * w (‖X₀ ω - χ‖ / h) := by
        ext ω; simp [m_joint, χ, cy]
      rw [heq]
      refine ⟨Integrable.of_bound
        ((measurable_const.mul ((measurable_id.min measurable_const).comp hN)).mul
          (hw.comp (hN.div_const h))).aestronglyMeasurable
        |M| (.of_forall fun ω ↦ ?_), rfl⟩
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hcy_nn (le_min (norm_nonneg _) zero_le_one))]
      have hprod_le1 : cy * min ‖X₀ ω - χ‖ 1 ≤ 1 :=
        (mul_le_of_le_one_left (le_min (norm_nonneg _) zero_le_one) hcy_le1).trans
          (min_le_right _ _)
      exact (mul_le_of_le_one_left (abs_nonneg _) hprod_le1).trans
        ((hM _).trans (le_abs_self M))
    · dsimp only; rw [min_eq_left hs.2, sub_self, abs_zero, zero_mul]
  exact ⟨hB1_reg, hB0_func, hB0_joint⟩

end Papers.arxiv_2511_16389
