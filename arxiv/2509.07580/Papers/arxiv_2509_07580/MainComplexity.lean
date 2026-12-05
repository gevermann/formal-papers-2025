module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07580.SigmaAndStepBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Global Complexity Bounds for `ARp-approx` (`arXiv:2509.07580`, Section 3.2)

Formalization of Theorem 3.1 (`complexbound`), the joint $(\varepsilon_1, \varepsilon_2)$
second-order stationarity bound, Corollaries 3.1 (`caseptwo`) and 3.2 (`casepthree`), and a
non-degenerate strict-saddle trajectory witness on `EuclideanSpace ℝ (Fin 2)`, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.07580».gradRateCoeff`, `Papers.«arxiv-2509.07580».curvRateCoeff`,
  `Papers.«arxiv-2509.07580».sospIterFactor`.
- `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_norm_grad_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_trueNegCurv_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.exists_joint_sosp_iterate` (and `Trajectory`
  wrappers): Theorem 3.1 (`complexbound`).
- `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_norm_grad_two_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_trueNegCurv_two_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.exists_joint_sosp_iterate_two`,
  `Papers.«arxiv-2509.07580».IsARpApproxTrajectory.exists_joint_sosp_iterate_two`: Corollary 3.1.
- `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_norm_grad_three_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.min_trueNegCurv_three_le`,
  `Papers.«arxiv-2509.07580».IsARpApproxPrefix.exists_joint_sosp_iterate_three`,
  `Papers.«arxiv-2509.07580».IsARpApproxTrajectory.exists_joint_sosp_iterate_three`: Corollary 3.2.
- `Papers.«arxiv-2509.07580».exists_nondegenerate_saddle_trajectory_witness`: non-degenerate
  witness on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses of Theorem 3.1 and
  Corollary 3.1.

## Source correspondence (`lazytensor.tex`)

- Theorem 3.1 (`\label{complexbound}`, `\label{gkbound}`, `\label{betakbound}`, L778–804):
  `gradRateCoeff`, `curvRateCoeff`, `sospIterFactor`, `min_norm_grad_le`, `min_trueNegCurv_le`,
  `exists_joint_sosp_iterate`.
- Corollaries 3.1 (`\label{caseptwo}`, L811–818) & 3.2 (`\label{casepthree}`, L825–831):
  `min_norm_grad_two_le`, `min_trueNegCurv_two_le`, `exists_joint_sosp_iterate_two`,
  `min_norm_grad_three_le`, `min_trueNegCurv_three_le`, `exists_joint_sosp_iterate_three`.
-/

public section

namespace Papers.arxiv_2509_07580

open Finset Matrix Optimization
open scoped RealInnerProductSpace

private lemma pfx_iff_mc {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) :
    1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
      ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
        IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
        IsTensorApproxStep f p m κ_A κ_B κ_C x s T k :=
  (isARpApproxPrefix_iff f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K).mp h

private lemma double_sum_extSigma_diff_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K) :
    ∑ j ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
          (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) ≤
      ((2 * m - 1 : ℕ) : ℝ) * σ (k + 1) := by
  have hm := (pfx_iff_mc h).1
  have hswap : (∑ j ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
          (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i)) =
      ∑ r ∈ Finset.Icc 1 (2 * m - 1), ∑ j ∈ Finset.range (k + 1),
        (extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) - extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_nbij' (fun i ↦ ((j : ℤ) - i).toNat) (fun r ↦ (j : ℤ) - (r : ℤ))
      (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega)
      (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega)
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; congr 2 <;> omega)
  rw [hswap]
  have hr_bd : ∀ r ∈ Finset.Icc 1 (2 * m - 1), ∑ j ∈ Finset.range (k + 1),
        (extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) - extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) ≤
      σ (k + 1) := by
    intro r hr; have hr1 := (Finset.mem_Icc.mp hr).1
    have htel : ∑ j ∈ Finset.range (k + 1),
        (extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) - extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) =
        extSigma σ₀ σ (((k + 1 : ℕ) : ℤ) - (r : ℤ)) - extSigma σ₀ σ ((0 : ℤ) - (r : ℤ)) := by
      have heq : ∀ j : ℕ, ((j : ℤ) - (r : ℤ)) + 1 = ((j + 1 : ℕ) : ℤ) - (r : ℤ) := by
        intro j; push_cast; ring
      simp_rw [heq]
      exact Finset.sum_range_sub (fun j ↦ extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) (k + 1)
    rw [htel]
    have htop : extSigma σ₀ σ (((k + 1 : ℕ) : ℤ) - (r : ℤ)) ≤ σ (k + 1) := by
      have hmono := h.extSigma_mono (i := ((k + 1 : ℕ) : ℤ) - (r : ℤ))
        (j := ((k + 1 : ℕ) : ℤ)) (by omega) (by exact_mod_cast Nat.succ_le_succ hk)
      rwa [extSigma_natCast] at hmono
    linarith [h.extSigma_pos (j := (0 : ℤ) - (r : ℤ)) (by omega)]
  exact (Finset.sum_le_sum hr_bd).trans_eq (by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega])

/-! ### Section 1: Rate Coefficients and Theorem 3.1 (`complexbound`) -/

/-- Gradient-rate multiplier `M_g` in Theorem 3.1 (`\label{gkbound}`):
`∑_{j=0}^k ‖g_{j+1}‖^{(p+1)/p} / σ_{j+1}^{1/p} ≤ M_g * σ_max`. -/
noncomputable def gradRateCoeff (p m : ℕ) (L_p σ₀ θ₁ κ_A κ_C : ℝ) : ℝ :=
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let κ_D : ℝ := kappaD p m L_p κ_A κ_C
  let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
    (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ / σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
  let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
  C₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((2 * m - 1 : ℕ) : ℝ)

theorem gradRateCoeff_def (p m : ℕ) (L_p σ₀ θ₁ κ_A κ_C : ℝ) :
    gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C =
      let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let κ_D : ℝ := kappaD p m L_p κ_A κ_C
      let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ /
        σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
      let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
      C₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((2 * m - 1 : ℕ) : ℝ) := by rfl

theorem gradRateCoeff_nonneg {p m : ℕ} (hp : 2 ≤ p) {L_p σ₀ θ₁ κ_A κ_C : ℝ} (hL : 0 ≤ L_p)
    (hσ₀ : 0 ≤ σ₀) (hθ₁ : 0 ≤ θ₁) (hA : 0 ≤ κ_A) (hC : 0 ≤ κ_C) :
    0 ≤ gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C := by
  rw [gradRateCoeff_def]
  have hL1 : 0 ≤ L_p + ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hκD := kappaD_nonneg p m L_p hA hC; positivity

/-- Curvature-rate multiplier `M_β = κ_3 + (2m - 1) κ_4` in Theorem 3.1 (`\label{betakbound}`). -/
noncomputable def curvRateCoeff (p m : ℕ) (L_p σ₀ θ₂ κ_A κ_C : ℝ) : ℝ :=
  kappaThree p L_p σ₀ θ₂ + ((2 * m - 1 : ℕ) : ℝ) * kappaFour p m L_p σ₀ κ_A κ_C

theorem curvRateCoeff_def (p m : ℕ) (L_p σ₀ θ₂ κ_A κ_C : ℝ) :
    curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C =
      kappaThree p L_p σ₀ θ₂ + ((2 * m - 1 : ℕ) : ℝ) * kappaFour p m L_p σ₀ κ_A κ_C := by rfl

theorem curvRateCoeff_nonneg (p m : ℕ) {L_p σ₀ θ₂ κ_A κ_C : ℝ} (hL : 0 ≤ L_p) (hσ₀ : 0 ≤ σ₀)
    (hθ₂ : 0 ≤ θ₂) (hA : 0 ≤ κ_A) (hC : 0 ≤ κ_C) :
    0 ≤ curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C := by
  rw [curvRateCoeff_def]
  have h3 := kappaThree_nonneg p hL hσ₀ hθ₂; have h4 := kappaFour_nonneg p m L_p hσ₀ hA hC
  positivity

/-- Joint SOSP iteration constant `C_SOSP` for L804
(`k + 1 ≥ C_SOSP * max ε₁^{-(p+1)/p} ε₂^{-(p+1)/(p-1)}`). -/
noncomputable def sospIterFactor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C x0
  gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max ^ (((p : ℝ) + 1) / (p : ℝ)) +
    curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))

theorem sospIterFactor_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C x0 =
      let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C x0
      gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max ^ (((p : ℝ) + 1) / (p : ℝ)) +
        curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) := by rfl

private lemma IsARpApproxPrefix.sum_grad_div_sigma_inv_pow_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 2 ≤ p)
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    ∑ j ∈ Finset.range (k + 1),
        ‖fderiv ℝ f (x (j + 1))‖ ^ (((p : ℝ) + 1) / (p : ℝ)) / σ (j + 1) ^ (1 / (p : ℝ)) ≤
      gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max := by
  intro σ_max
  have hpfx := pfx_iff_mc h; have hm := hpfx.1; have hσ₀ := hpfx.2.1
  have hσ0 := hpfx.2.2.2.2.2.2.2.1
  have hθ₁ : 0 ≤ θ₁ := by linarith [hpfx.2.2.1]
  have hA := hpfx.2.2.2.2.1; have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let κ_D : ℝ := kappaD p m L_p κ_A κ_C
  let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
    (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ / σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
  let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
  have hL1 : 0 ≤ L_p + ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [hlip.1]
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  have hκD := kappaD_nonneg p m L_p hA hC
  have hσ_max := h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.succ_le_succ hk)
  have hstep : ∀ j ∈ Finset.range (k + 1),
      ‖fderiv ℝ f (x (j + 1))‖ ^ q₁ / σ (j + 1) ^ (1 / (p : ℝ)) ≤
        C₁ * (σ (j + 1) - σ j) + C₂ * (‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) /
          σ j ^ (1 / (p : ℝ))) := fun j hj ↦ by
    have hjK : j ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    have hst := hpfx.2.2.2.2.2.2.2.2 j hjK
    rw [hst.1]
    exact grad_next_rpow_div_sigma_le_inv_pow (by omega : 1 ≤ p) hθ₁ hσ₀
      (h.sigma_ge_init (by omega)) hf hlip (T j) (x j) (s j) hst.2.1
      ((isARpStep_iff _ _ _ _ _ _ _ _).mp hst.2.2.1).2.1
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub σ (k + 1), hσ0] at hsum
  have hT_bd : ∀ j ∈ Finset.range (k + 1),
      ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ (1 / (p : ℝ)) ≤
        (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) *
          ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
            (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) := fun j hj ↦ by
    have hjK : j ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    have hσj_ge := h.sigma_ge_init (by omega : j ≤ K + 1); have hσj_pos := hσ₀.trans_le hσj_ge
    have hT := div_le_div_of_nonneg_right (h.norm_tensor_sub_pow_le_xiSeq hf hlip hjK)
      (Real.rpow_pos_of_pos hσj_pos (1 / (p : ℝ))).le
    rw [mul_div_assoc] at hT
    have hxi_div : xiSeq m p s j / σ j ^ (1 / (p : ℝ)) ≤
        ((2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) *
          ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
            (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) := by
      rw [h.xiSeq_eq_sum_Icc_extSigma (by omega : j ≤ K + 1), Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi; have hi_pos := h.extSigma_pos (j := i) (by omega)
      have hi_mono := h.extSigma_mono (i := i) (j := i + 1) (by omega) (by omega)
      have hden : σ₀ ^ q₁ / (2 : ℝ) ^ (2 * m - 1) ≤ extSigma σ₀ σ i * σ j ^ (1 / (p : ℝ)) := by
        have hq1_eq : q₁ = 1 + 1 / (p : ℝ) := by dsimp [q₁]; field_simp [hp_pos.ne']
        rw [hq1_eq, Real.rpow_add hσ₀, Real.rpow_one, mul_div_right_comm]
        exact mul_le_mul (h.extSigma_ge_div_two_pow (by omega) (by omega))
          (Real.rpow_le_rpow hσ₀.le hσj_ge (by positivity)) (Real.rpow_nonneg hσ₀.le _) hi_pos.le
      rw [div_div]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hi_mono) (by positivity) hden).trans_eq (by
        field_simp [(Real.rpow_pos_of_pos hσ₀ q₁).ne', (by positivity : (2 : ℝ) ^ (2 * m - 1) ≠ 0)])
    exact hT.trans ((mul_le_mul_of_nonneg_left hxi_div hκD).trans_eq (by ring))
  have hdbl := (double_sum_extSigma_diff_le h hk).trans
    (mul_le_mul_of_nonneg_left hσ_max (Nat.cast_nonneg _))
  have hsum_T : ∑ j ∈ Finset.range (k + 1),
      ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ (1 / (p : ℝ)) ≤
      (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * (((2 * m - 1 : ℕ) : ℝ) * σ_max) :=
    (Finset.sum_le_sum hT_bd).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hdbl (by positivity))
  have h1 : C₁ * (σ (k + 1) - σ₀) ≤ C₁ * σ_max := mul_le_mul_of_nonneg_left (by linarith) hC1
  have h2' := mul_le_mul_of_nonneg_left hsum_T hC2
  refine hsum.trans ((add_le_add h1 h2').trans_eq ?_)
  rw [gradRateCoeff_def]; dsimp only [q₁, κ_D, C₁, C₂]; ring

private lemma IsARpApproxPrefix.sum_trueNegCurv_div_sigma_two_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 2 ≤ p)
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    ∑ j ∈ Finset.range (k + 1), trueNegCurv f (x (j + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ (j + 1) ^ ((2 : ℝ) / ((p : ℝ) - 1)) ≤
      curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max := by
  intro σ_max
  have hpfx := pfx_iff_mc h; have hσ₀ := hpfx.2.1; have hσ0 := hpfx.2.2.2.2.2.2.2.1
  have hA := hpfx.2.2.2.2.1; have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hθ₂ : 0 ≤ θ₂ := by linarith [hpfx.2.2.2.1]
  have hκ3 := kappaThree_nonneg p hlip.1 hσ₀.le hθ₂
  have hκ4 := kappaFour_nonneg p m L_p hσ₀.le hA hC
  have hσ_max := h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.succ_le_succ hk)
  have hsum := Finset.sum_le_sum fun j hj ↦ h.trueNegCurv_next_rpow_div_sigma_two_le hp hf hlip
    ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub σ (k + 1), hσ0] at hsum
  have hdbl := (double_sum_extSigma_diff_le h hk).trans
    (mul_le_mul_of_nonneg_left hσ_max (Nat.cast_nonneg _))
  have h1 : kappaThree p L_p σ₀ θ₂ * (σ (k + 1) - σ₀) ≤ kappaThree p L_p σ₀ θ₂ * σ_max :=
    mul_le_mul_of_nonneg_left (by linarith) hκ3
  have h2' := mul_le_mul_of_nonneg_left hdbl hκ4
  rw [curvRateCoeff_def]; linarith

/-- Theorem 3.1, first-order bound (`complexbound`, `\label{gkbound}`, L781) on a prefix `k ≤ K`. -/
theorem IsARpApproxPrefix.min_norm_grad_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ ‖fderiv ℝ f (x j)‖) ≤
      (gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C ^ ((p : ℝ) / ((p : ℝ) + 1)) * σ_max) /
        (((k : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by
  intro σ_max
  have hpfx := pfx_iff_mc h; have hσ₀ := hpfx.2.1; have hθ₁ : 0 ≤ θ₁ := by linarith [hpfx.2.2.1]
  have hA := hpfx.2.2.2.2.1; have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le (h.sigma_pos (Nat.succ_le_succ hk))
    (h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.succ_le_succ hk))
  exact Optimization.complexity_inf_norm_le_of_sum_div_le (by omega)
    (gradRateCoeff_nonneg hp hlip.1 hσ₀.le hθ₁ hA hC) hσ_max_pos (fun j ↦ fderiv ℝ f (x j)) σ
    (fun j hj ↦ ⟨h.sigma_pos (by have := Finset.mem_range.mp hj; omega),
      h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (by have := Finset.mem_range.mp hj; omega)⟩)
    (h.sum_grad_div_sigma_inv_pow_le hp hf h2 hlip h4 h5 hk)

/-- Theorem 3.1, second-order bound (`complexbound`, `\label{betakbound}`, L785) for `k ≤ K`. -/
theorem IsARpApproxPrefix.min_trueNegCurv_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ trueNegCurv f (x j)) ≤
      (curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C ^ (((p : ℝ) - 1) / ((p : ℝ) + 1)) * σ_max) /
        (((k : ℝ) + 1) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
  intro σ_max
  have hpfx := pfx_iff_mc h; have hσ₀ := hpfx.2.1
  have hθ₂ : 0 ≤ θ₂ := by linarith [hpfx.2.2.2.1]
  have hA := hpfx.2.2.2.2.1; have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le (h.sigma_pos (Nat.succ_le_succ hk))
    (h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.succ_le_succ hk))
  have hab : 1 + (2 : ℝ) / ((p : ℝ) - 1) = ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    field_simp [hp1_pos.ne']; ring
  obtain ⟨j, hj, hbd⟩ := Optimization.exists_le_of_sum_rpow_div_rpow_le
    (by positivity : (0 : ℝ) < ((p : ℝ) + 1) / ((p : ℝ) - 1)) (by positivity) hab
    (curvRateCoeff_nonneg p m hlip.1 hσ₀.le hθ₂ hA hC) hσ_max_pos (fun j ↦ trueNegCurv f (x j)) σ
    (fun j _ ↦ trueNegCurv_nonneg f (x j))
    (fun j hj ↦ ⟨h.sigma_pos (by have := Finset.mem_range.mp hj; omega),
      h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (by have := Finset.mem_range.mp hj; omega)⟩)
    (h.sum_trueNegCurv_div_sigma_two_le hp hf h2 hlip h4 h5 hk)
  rw [one_div_div] at hbd
  exact (Finset.inf'_le (fun i ↦ trueNegCurv f (x i)) hj).trans hbd

/-- Joint single-iterate $(\varepsilon_1, \varepsilon_2)$ second-order stationarity bound
(`lazytensor.tex`, L804) on a finite prefix `k ≤ K`. -/
theorem IsARpApproxPrefix.exists_joint_sosp_iterate {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K)
    (hk_ge : sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(((p : ℝ) + 1) / (p : ℝ)))) (ε₂ ^ (-(((p : ℝ) + 1) / ((p : ℝ) - 1)))) ≤
      (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  have hpfx := pfx_iff_mc h; have hσ₀ := hpfx.2.1; have hθ₁ : 0 ≤ θ₁ := by linarith [hpfx.2.2.1]
  have hθ₂ : 0 ≤ θ₂ := by linarith [hpfx.2.2.2.1]
  have hA := hpfx.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  have hq₁_pos : 0 < q₁ := by positivity
  have hq₂_pos : 0 < q₂ := by positivity
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le (h.sigma_pos (Nat.succ_le_succ hk))
    (h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.succ_le_succ hk))
  have hshift_eq : ∀ g : ℕ → ℝ,
      ∑ j ∈ Finset.Icc 1 (k + 1), g j = ∑ j ∈ Finset.range (k + 1), g (j + 1) := fun g ↦
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
      (fun _ _ ↦ by omega)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact congrArg g (by omega))
  have hg_sum : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fderiv ℝ f (x j)‖ ^ q₁ ≤
      gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max ^ q₁ := by
    have hq1_split : q₁ = 1 + 1 / (p : ℝ) := by
      dsimp [q₁]; field_simp [(by positivity : (p : ℝ) ≠ 0)]
    have hdiv := h.sum_grad_div_sigma_inv_pow_le hp hf h2 hlip h4 h5 hk
    have hlow : ∑ j ∈ Finset.range (k + 1), ‖fderiv ℝ f (x (j + 1))‖ ^ q₁ / σ_max ^ (1 / (p : ℝ)) ≤
        gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max :=
      (Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_pos_of_pos (h.sigma_pos (by have := Finset.mem_range.mp hj; omega)) _)
        (Real.rpow_le_rpow (h.sigma_pos (by have := Finset.mem_range.mp hj; omega)).le
          (h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (by have := Finset.mem_range.mp hj; omega))
          (by positivity))).trans hdiv
    rw [← Finset.sum_div, div_le_iff₀ (Real.rpow_pos_of_pos hσ_max_pos (1 / (p : ℝ))), mul_assoc,
      ← Real.rpow_one_add' hσ_max_pos.le (by positivity : (1 + 1 / (p : ℝ)) ≠ 0), ← hq1_split]
      at hlow
    simpa only [hshift_eq (fun j ↦ ‖fderiv ℝ f (x j)‖ ^ q₁)] using hlow
  have hb_sum : ∑ j ∈ Finset.Icc 1 (k + 1), trueNegCurv f (x j) ^ q₂ ≤
      curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max ^ q₂ := by
    have hq2_split : q₂ = 1 + (2 : ℝ) / ((p : ℝ) - 1) := by
      dsimp [q₂]; field_simp [hp1_pos.ne']; ring
    have hdiv := h.sum_trueNegCurv_div_sigma_two_le hp hf h2 hlip h4 h5 hk
    have hlow : ∑ j ∈ Finset.range (k + 1),
        trueNegCurv f (x (j + 1)) ^ q₂ / σ_max ^ ((2 : ℝ) / ((p : ℝ) - 1)) ≤
        curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max :=
      (Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left
        (Real.rpow_nonneg (trueNegCurv_nonneg f _) _)
        (Real.rpow_pos_of_pos (h.sigma_pos (by have := Finset.mem_range.mp hj; omega)) _)
        (Real.rpow_le_rpow (h.sigma_pos (by have := Finset.mem_range.mp hj; omega)).le
          (h.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (by have := Finset.mem_range.mp hj; omega))
          (by positivity))).trans hdiv
    rw [← Finset.sum_div, div_le_iff₀ (Real.rpow_pos_of_pos hσ_max_pos ((2 : ℝ) / ((p : ℝ) - 1))),
      mul_assoc, ← Real.rpow_one_add' hσ_max_pos.le
        (by positivity : (1 + (2 : ℝ) / ((p : ℝ) - 1)) ≠ 0), ← hq2_split] at hlow
    simpa only [hshift_eq (fun j ↦ trueNegCurv f (x j) ^ q₂)] using hlow
  by_contra hnone; push Not at hnone
  have hgt1 : ∀ j ∈ Finset.Icc 1 (k + 1),
      (1 : ℝ) < ‖fderiv ℝ f (x j)‖ ^ q₁ / ε₁ ^ q₁ + trueNegCurv f (x j) ^ q₂ / ε₂ ^ q₂ := by
    intro j hj; have hj_bad := hnone j hj
    have hg_nn : 0 ≤ ‖fderiv ℝ f (x j)‖ ^ q₁ / ε₁ ^ q₁ := by positivity
    have hb_nn : 0 ≤ trueNegCurv f (x j) ^ q₂ / ε₂ ^ q₂ :=
      div_nonneg (Real.rpow_nonneg (trueNegCurv_nonneg f _) _) (Real.rpow_pos_of_pos hε₂ _).le
    by_cases hg1 : ε₁ < ‖fderiv ℝ f (x j)‖
    · have : 1 < ‖fderiv ℝ f (x j)‖ ^ q₁ / ε₁ ^ q₁ :=
        (one_lt_div (Real.rpow_pos_of_pos hε₁ _)).mpr
          (Real.rpow_lt_rpow hε₁.le hg1 hq₁_pos)
      linarith
    · have hlt : Matrix.minEigenvalue (hessianMatrix f (x j)) < -ε₂ := hj_bad (le_of_not_gt hg1)
      have hβ_gt : ε₂ < trueNegCurv f (x j) := by
        rw [trueNegCurv_def]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have : 1 < trueNegCurv f (x j) ^ q₂ / ε₂ ^ q₂ :=
        (one_lt_div (Real.rpow_pos_of_pos hε₂ _)).mpr
          (Real.rpow_lt_rpow hε₂.le hβ_gt hq₂_pos)
      linarith
  have hsum_gt : ((k : ℝ) + 1) < ∑ j ∈ Finset.Icc 1 (k + 1),
      (‖fderiv ℝ f (x j)‖ ^ q₁ / ε₁ ^ q₁ + trueNegCurv f (x j) ^ q₂ / ε₂ ^ q₂) := by
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ hgt1
    simpa [Nat.card_Icc] using hlt
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum_gt
  have hm1 := div_le_div_of_nonneg_right hg_sum (Real.rpow_pos_of_pos hε₁ q₁).le
  have hm2 := div_le_div_of_nonneg_right hb_sum (Real.rpow_pos_of_pos hε₂ q₂).le
  have hM_nn1 : 0 ≤ gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max ^ q₁ :=
    mul_nonneg (gradRateCoeff_nonneg hp hlip.1 hσ₀.le hθ₁ hA hC)
      (Real.rpow_nonneg hσ_max_pos.le _)
  have hM_nn2 : 0 ≤ curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max ^ q₂ :=
    mul_nonneg (curvRateCoeff_nonneg p m hlip.1 hσ₀.le hθ₂ hA hC)
      (Real.rpow_nonneg hσ_max_pos.le _)
  have he1 : (ε₁ ^ q₁)⁻¹ = ε₁ ^ (-q₁) := (Real.rpow_neg hε₁.le q₁).symm
  have he2 : (ε₂ ^ q₂)⁻¹ = ε₂ ^ (-q₂) := (Real.rpow_neg hε₂.le q₂).symm
  have hcomb : gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C * σ_max ^ q₁ / ε₁ ^ q₁ +
      curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C * σ_max ^ q₂ / ε₂ ^ q₂ ≤
      sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, he1, he2, sospIterFactor_def, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hM_nn1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_nn2)
  linarith

theorem IsARpApproxTrajectory.min_norm_grad_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ)
    (k : ℕ) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ ‖fderiv ℝ f (x j)‖) ≤
      (gradRateCoeff p m L_p σ₀ θ₁ κ_A κ_C ^ ((p : ℝ) / ((p : ℝ) + 1)) * σ_max) /
        (((k : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by
  exact (h.isARpApproxPrefix k).min_norm_grad_le hp hf h2 hlip h4 h5 le_rfl

theorem IsARpApproxTrajectory.min_trueNegCurv_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ)
    (k : ℕ) :
    let σ_max := sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ trueNegCurv f (x j)) ≤
      (curvRateCoeff p m L_p σ₀ θ₂ κ_A κ_C ^ (((p : ℝ) - 1) / ((p : ℝ) + 1)) * σ_max) /
        (((k : ℝ) + 1) ^ (((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
  exact (h.isARpApproxPrefix k).min_trueNegCurv_le hp hf h2 hlip h4 h5 le_rfl

theorem IsARpApproxTrajectory.exists_joint_sosp_iterate {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ)
    (k : ℕ)
    (hk_ge : sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(((p : ℝ) + 1) / (p : ℝ)))) (ε₂ ^ (-(((p : ℝ) + 1) / ((p : ℝ) - 1)))) ≤
      (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  exact (h.isARpApproxPrefix k).exists_joint_sosp_iterate hp hε₁ hε₂ hf h2 hlip h4 h5 le_rfl hk_ge

/-! ### Section 2: Corollaries 3.1 (`caseptwo`) and 3.2 (`casepthree`) -/

/-- Corollary 3.1 (`caseptwo`, L811–818), gradient rate for `p = 2` under Assumptions 1–3 only. -/
theorem IsARpApproxPrefix.min_norm_grad_two_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {f_low L_2 σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    (h : IsARpApproxPrefix f 2 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ ‖fderiv ℝ f (x j)‖) ≤
      (gradRateCoeff 2 m L_2 σ₀ θ₁ κ_A κ_C ^ ((2 : ℝ) / 3) * σ_max) /
        (((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
  simpa only [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = (2 : ℝ) / 3 by norm_num] using
    h.min_norm_grad_le (p := 2) le_rfl hf h2 hlip
      (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0) hk

/-- Corollary 3.1 (`caseptwo`, L811–818), curvature rate for `p = 2` under Assumptions 1–3 only. -/
theorem IsARpApproxPrefix.min_trueNegCurv_two_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℕ} {f_low L_2 σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    (h : IsARpApproxPrefix f 2 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ trueNegCurv f (x j)) ≤
      (curvRateCoeff 2 m L_2 σ₀ θ₂ κ_A κ_C ^ ((1 : ℝ) / 3) * σ_max) /
        (((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  simpa only [show (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1) = (1 : ℝ) / 3 by norm_num] using
    h.min_trueNegCurv_le (p := 2) le_rfl hf h2 hlip
      (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0) hk

/-- Corollary 3.1 (`caseptwo`, L811–818), joint SOSP bound for `p = 2` under Assumptions 1–3. -/
theorem IsARpApproxPrefix.exists_joint_sosp_iterate_two {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℕ} {f_low L_2 σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    (h : IsARpApproxPrefix f 2 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K)
    (hk_ge : sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) ≤ (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  have hk_ge' : sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
      max (ε₁ ^ (-((((2 : ℕ) : ℝ) + 1) / (2 : ℕ))))
        (ε₂ ^ (-((((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1)))) ≤ (k : ℝ) + 1 := by
    simpa only [show -((((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = -(3 / 2 : ℝ) by norm_num,
      show -((((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1)) = (-3 : ℝ) by norm_num] using hk_ge
  exact h.exists_joint_sosp_iterate (p := 2) le_rfl hε₁ hε₂ hf h2 hlip
    (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0) hk hk_ge'

theorem IsARpApproxTrajectory.exists_joint_sosp_iterate_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ} {f_low L_2 σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    (h : IsARpApproxTrajectory f 2 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ)
    (hk_ge : sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) ≤ (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  exact (h.isARpApproxPrefix k).exists_joint_sosp_iterate_two hε₁ hε₂ hf h2 hlip le_rfl hk_ge

/-- Corollary 3.2 (`casepthree`, L825–831), gradient rate for `p = 3`. -/
theorem IsARpApproxPrefix.min_norm_grad_three_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3)
    (h : IsARpApproxPrefix f 3 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ ‖fderiv ℝ f (x j)‖) ≤
      (gradRateCoeff 3 m L_3 σ₀ θ₁ κ_A κ_C ^ ((3 : ℝ) / 4) * σ_max) /
        (((k : ℝ) + 1) ^ ((3 : ℝ) / 4)) := by
  simpa only [show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = (3 : ℝ) / 4 by norm_num] using
    h.min_norm_grad_le (p := 3) (by decide : 2 ≤ 3) hf h2 hlip h4 h5 hk

/-- Corollary 3.2 (`casepthree`, L825–831), curvature rate for `p = 3`. -/
theorem IsARpApproxPrefix.min_trueNegCurv_three_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℕ} {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3)
    (h : IsARpApproxPrefix f 3 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let σ_max := sigmaMax f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j ↦ trueNegCurv f (x j)) ≤
      (curvRateCoeff 3 m L_3 σ₀ θ₂ κ_A κ_C ^ ((1 : ℝ) / 2) * σ_max) /
        (((k : ℝ) + 1) ^ ((1 : ℝ) / 2)) := by
  simpa only [show (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) + 1) = (1 : ℝ) / 2 by norm_num] using
    h.min_trueNegCurv_le (p := 3) (by decide : 2 ≤ 3) hf h2 hlip h4 h5 hk

/-- Corollary 3.2 (`casepthree`, L825–831), joint SOSP bound for `p = 3`. -/
theorem IsARpApproxPrefix.exists_joint_sosp_iterate_three {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℕ} {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3)
    (h : IsARpApproxPrefix f 3 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K)
    (hk_ge : sospIterFactor f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(4 / 3 : ℝ))) (ε₂ ^ (-2 : ℝ)) ≤ (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  have hk_ge' : sospIterFactor f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
      max (ε₁ ^ (-((((3 : ℕ) : ℝ) + 1) / (3 : ℕ))))
        (ε₂ ^ (-((((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1)))) ≤ (k : ℝ) + 1 := by
    simpa only [show -((((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ)) = -(4 / 3 : ℝ) by norm_num,
      show -((((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1)) = (-2 : ℝ) by norm_num] using hk_ge
  exact h.exists_joint_sosp_iterate (p := 3) (by decide : 2 ≤ 3) hε₁ hε₂ hf h2 hlip h4 h5 hk hk_ge'

theorem IsARpApproxTrajectory.exists_joint_sosp_iterate_three {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ} {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3)
    (h : IsARpApproxTrajectory f 3 m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ)
    (hk_ge : sospIterFactor f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) *
        max (ε₁ ^ (-(4 / 3 : ℝ))) (ε₂ ^ (-2 : ℝ)) ≤ (k : ℝ) + 1) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  exact (h.isARpApproxPrefix k).exists_joint_sosp_iterate_three
    hε₁ hε₂ hf h2 hlip h4 h5 le_rfl hk_ge

/-! ### Section 3: Genuine Non-Degenerate Strict-Saddle Trajectory Witness -/

private noncomputable def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordCLM2_apply (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    coordCLM2 i y = y.ofLp i := by simp [coordCLM2, EuclideanSpace.inner_single_left]

private lemma iteratedFDeriv_two_cos_comp (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (y.ofLp i)) x v =
      -(a * Real.cos (x.ofLp i)) * ((v 0).ofLp i * (v 1).ofLp i) := by
  let g : ℝ → ℝ := fun t ↦ a * Real.cos t
  have hg_cd : ContDiff ℝ 2 g := (contDiff_const.mul Real.contDiff_cos).of_le le_top
  have hd1 : deriv g = fun t ↦ -a * Real.sin t := funext fun t ↦
    (((Real.hasDerivAt_cos t).const_mul a).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun t ↦ -(a * Real.cos t) := by
    change iteratedDeriv (1 + 1) g = _; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact funext fun t ↦ (((Real.hasDerivAt_sin t).const_mul (-a)).congr_deriv (by ring)).deriv
  rw [show (fun y ↦ a * Real.cos (y.ofLp i)) = g ∘ coordCLM2 i by ext y; simp [g, coordCLM2_apply],
    (coordCLM2 i).iteratedFDeriv_comp_right hg_cd x (by norm_num)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hd2, coordCLM2_apply, Fin.prod_univ_two,
    smul_eq_mul]; ring

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` (`p = 2`, `m = 1`):
for `f(y) = -cos(y₀) + cos(y₁)` starting at the strict saddle `x 0 = 0` (`λ_min(∇²f(0)) = -1`),
all hypotheses of Theorem 3.1 and Corollary 3.1 hold jointly (`f_low = -2`, `L_2 = 3`), an exact
infinite `IsARpApproxTrajectory` exists via `exists_isARpStep`, `s 0 ≠ 0`, `x 1 ≠ x 0`, and
joint `(1 / 10, 1 / 10)`-SOSP guarantees apply. -/
theorem exists_nondegenerate_saddle_trajectory_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -Real.cos (y.ofLp 0) + Real.cos (y.ofLp 1)
    ContDiff ℝ 2 f ∧ (∀ y, -2 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 3 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ HasBoundedPthDeriv f 2 0 ∧
      Matrix.minEigenvalue (hessianMatrix f 0) ≤ -1 ∧
      ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2))
        (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
        (σ : ℕ → ℝ), x 0 = 0 ∧ s 0 ≠ 0 ∧ x 1 ≠ x 0 ∧
        IsARpApproxTrajectory f 2 1 1 2 2 0 0 1 x s T σ ∧
        ∀ k : ℕ, sospIterFactor f 2 1 (-2) 3 0 0 1 2 2 0 0 1 (x 0) *
            max ((1 / 10 : ℝ) ^ (-(3 / 2 : ℝ))) ((1 / 10 : ℝ) ^ (-3 : ℝ)) ≤ (k : ℝ) + 1 →
          ∃ j ∈ Finset.Icc 1 (k + 1),
            ‖fderiv ℝ f (x j)‖ ≤ 1 / 10 ∧
              -(1 / 10) ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  intro f
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (-1 : ℝ) * Real.cos (y.ofLp 0)
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 : ℝ) * Real.cos (y.ofLp 1)
  have hf_eq : f = f₀ + f₁ := funext fun y ↦ by dsimp [f, f₀, f₁]; ring
  have hf0_cd : ContDiff ℝ 2 f₀ := by
    have h0 : f₀ = fun y ↦ (-1 : ℝ) * Real.cos (coordCLM2 0 y) :=
      funext fun y ↦ by dsimp [f₀]; rw [coordCLM2_apply]
    exact h0 ▸ (contDiff_const.mul (Real.contDiff_cos.comp (coordCLM2 0).contDiff)).of_le le_top
  have hf1_cd : ContDiff ℝ 2 f₁ := by
    have h1 : f₁ = fun y ↦ (1 : ℝ) * Real.cos (coordCLM2 1 y) :=
      funext fun y ↦ by dsimp [f₁]; rw [coordCLM2_apply]
    exact h1 ▸ (contDiff_const.mul (Real.contDiff_cos.comp (coordCLM2 1).contDiff)).of_le le_top
  have hf_cd : ContDiff ℝ 2 f := hf_eq ▸ hf0_cd.add hf1_cd
  have hf_low : ∀ y, -2 ≤ f y := fun y ↦ by
    linarith [Real.cos_le_one (y.ofLp 0), Real.neg_one_le_cos (y.ofLp 1)]
  have hf2_eq (z : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
      iteratedFDeriv ℝ 2 f z v =
        Real.cos (z.ofLp 0) * ((v 0).ofLp 0 * (v 1).ofLp 0) -
          Real.cos (z.ofLp 1) * ((v 0).ofLp 1 * (v 1).ofLp 1) := by
    rw [hf_eq, iteratedFDeriv_add hf0_cd hf1_cd,
      Pi.add_apply, add_apply, iteratedFDeriv_two_cos_comp 0 (-1) z v,
      iteratedFDeriv_two_cos_comp 1 1 z v]; ring
  have hf_lip : HasLipschitzIteratedFDeriv f 2 3 := by
    refine ⟨by norm_num, fun x y ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_⟩
    intro v
    rw [sub_apply, hf2_eq x v, hf2_eq y v, Real.norm_eq_abs,
      Fin.prod_univ_two, show Real.cos (x.ofLp 0) * ((v 0).ofLp 0 * (v 1).ofLp 0) -
          Real.cos (x.ofLp 1) * ((v 0).ofLp 1 * (v 1).ofLp 1) -
        (Real.cos (y.ofLp 0) * ((v 0).ofLp 0 * (v 1).ofLp 0) -
          Real.cos (y.ofLp 1) * ((v 0).ofLp 1 * (v 1).ofLp 1)) =
        (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) * ((v 0).ofLp 0 * (v 1).ofLp 0) -
          (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) * ((v 0).ofLp 1 * (v 1).ofLp 1) by ring]
    have hle_coord (k : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : |w.ofLp k| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k
    have hc0 : |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| ≤ ‖x - y‖ :=
      (Real.abs_cos_sub_cos_le _ _).trans (by simpa [PiLp.sub_apply] using hle_coord 0 (x - y))
    have hc1 : |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| ≤ ‖x - y‖ :=
      (Real.abs_cos_sub_cos_le _ _).trans (by simpa [PiLp.sub_apply] using hle_coord 1 (x - y))
    have hp0 : |(v 0).ofLp 0 * (v 1).ofLp 0| ≤ ‖v 0‖ * ‖v 1‖ := by
      rw [abs_mul]
      exact mul_le_mul (hle_coord 0 (v 0)) (hle_coord 0 (v 1)) (abs_nonneg _) (norm_nonneg _)
    have hp1 : |(v 0).ofLp 1 * (v 1).ofLp 1| ≤ ‖v 0‖ * ‖v 1‖ := by
      rw [abs_mul]
      exact mul_le_mul (hle_coord 1 (v 0)) (hle_coord 1 (v 1)) (abs_nonneg _) (norm_nonneg _)
    have hmul_nn : 0 ≤ ‖x - y‖ * (‖v 0‖ * ‖v 1‖) := by positivity
    calc |(Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) * ((v 0).ofLp 0 * (v 1).ofLp 0) -
          (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) * ((v 0).ofLp 1 * (v 1).ofLp 1)|
        ≤ |(Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) * ((v 0).ofLp 0 * (v 1).ofLp 0)| +
            |(Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) * ((v 0).ofLp 1 * (v 1).ofLp 1)| :=
          abs_sub _ _
      _ = |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| * |(v 0).ofLp 0 * (v 1).ofLp 0| +
            |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| * |(v 0).ofLp 1 * (v 1).ofLp 1| := by
          rw [abs_mul ((Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))) ((v 0).ofLp 0 * (v 1).ofLp 0),
            abs_mul ((Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1))) ((v 0).ofLp 1 * (v 1).ofLp 1)]
      _ ≤ ‖x - y‖ * (‖v 0‖ * ‖v 1‖) + ‖x - y‖ * (‖v 0‖ * ‖v 1‖) :=
          add_le_add (mul_le_mul hc0 hp0 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hc1 hp1 (abs_nonneg _) (norm_nonneg _))
      _ ≤ 3 * ‖x - y‖ * (‖v 0‖ * ‖v 1‖) := by linarith
  have hmin0 : Matrix.minEigenvalue (hessianMatrix f 0) ≤ -1 := by
    have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (hessianMatrix f 0 *ᵥ ![0, 1]) = -1 := by
      let u1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      have hu : (![0, 1] : Fin 2 → ℝ) = u1.ofLp := by
        ext i; fin_cases i <;> simp [u1, EuclideanSpace.single]
      rw [hu, ← fderiv_fderiv_eq_dotProduct_mulVec]
      have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) f 0
        ![u1, u1]
      change iteratedFDeriv ℝ 2 f 0 ![u1, u1] = fderiv ℝ (fderiv ℝ f) 0 u1 u1 at h2
      rw [← h2, hf2_eq]; simp [u1, EuclideanSpace.single]
    exact hdot ▸ Matrix.minEigenvalue_le_dotProduct (hessianMatrix f 0) (v := ![0, 1])
      (by simp [dotProduct, Fin.sum_univ_two])
  let stepDir : (z : EuclideanSpace ℝ (Fin 2)) → {r : ℝ // 0 < r} → EuclideanSpace ℝ (Fin 2) :=
    fun z ⟨_, hr⟩ ↦ Classical.choose (exists_isARpStep (n := 2) (p := 2) le_rfl f
      (θ₁ := 2) (θ₂ := 2) hr one_le_two one_le_two (iteratedFDeriv ℝ 2 f z) z)
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) × {r : ℝ // 0 < r} := fun k ↦
    Nat.rec (0, ⟨1, one_pos⟩)
      (fun _ ⟨z, r⟩ ↦ let s₀ := stepDir z r; (z + s₀, ⟨r.1 + r.1 * ‖s₀‖ ^ 3,
        by linarith [r.2, mul_nonneg r.2.le (pow_nonneg (norm_nonneg s₀) 3)]⟩)) k
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1
  let σ : ℕ → ℝ := fun k ↦ (seq k).2.1
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ stepDir (x k) (seq k).2
  let T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    fun k ↦ iteratedFDeriv ℝ 2 f (x k)
  have htraj : IsARpApproxTrajectory f 2 1 1 2 2 0 0 1 x s T σ := by
    rw [isARpApproxTrajectory_def]
    refine ⟨le_rfl, zero_lt_one, one_lt_two, one_lt_two, le_rfl, le_rfl, le_rfl, rfl, fun k ↦ ?_⟩
    have hx_eq : x (k + 1) = x k + s k := rfl
    have hσ_eq : σ (k + 1) = σ k + σ k * ‖s k‖ ^ (2 + 1) := rfl
    have hstep : IsARpStep f 2 2 2 (T k) (σ k) (x k) (s k) :=
      Classical.choose_spec (exists_isARpStep (n := 2) (p := 2) le_rfl f
        (θ₁ := 2) (θ₂ := 2) (seq k).2.2 one_le_two one_le_two (iteratedFDeriv ℝ 2 f (x k)) (x k))
    have hT : IsTensorApproxStep f 2 1 0 0 1 x s T k := by
      simp [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one k), T]
    exact ⟨hx_eq, hσ_eq, hstep, hT⟩
  have hs0_ne : s 0 ≠ 0 := by
    intro hs0
    have hstep0 := (isARpStep_iff _ _ _ _ _ _ _ _).mp
      (((isARpApproxTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj).2.2.2.2.2.2.2.2 0).2.2.1
    have hc := hstep0.2.2
    rw [hs0, norm_zero, zero_pow (by omega : 2 - 1 ≠ 0), mul_zero,
      minEigenvalue_hessianMatrix_inexactTaylorPoly_two,
      show T 0 = iteratedFDeriv ℝ 2 f (x 0) from rfl,
      twoTensorMatrix_iteratedFDeriv_two, show x 0 = 0 from rfl] at hc
    linarith [le_max_right (0 : ℝ) (-Matrix.minEigenvalue (hessianMatrix f 0))]
  have hx1_ne : x 1 ≠ x 0 := by
    have hx1 :=
      ((isARpApproxTrajectory_def _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj).2.2.2.2.2.2.2.2 0 |>.1
    intro heq; apply hs0_ne; simpa [heq] using hx1.symm
  refine ⟨hf_cd, hf_low, hf_lip, hasLowerBoundedIntermDerivs_of_le_three f (by omega),
    hasBoundedPthDeriv_two f 0, hmin0, x, s, T, σ, rfl, hs0_ne, hx1_ne, htraj, fun k hk ↦ ?_⟩
  exact htraj.exists_joint_sosp_iterate_two (by norm_num) (by norm_num) hf_cd hf_low hf_lip k hk

end Papers.arxiv_2509_07580
