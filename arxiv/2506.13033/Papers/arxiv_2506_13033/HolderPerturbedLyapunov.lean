module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.HolderReachNeighborhood

import Papers.arxiv_2506_13033.HolderPerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Perturbed Lyapunov Bounds under Locally Hölder-Smooth Hessian

Formalization of perturbed mode Lyapunov contraction and unified local acceleration multiplier under
locally Hölder-smooth Hessian (`\alpha_H > 0`, `arXiv:2506.13033v3`) under standard Lean axioms
(re-exporting `HolderReachNeighborhood`):

- `modeState_perturbed_lyap_const_seg_holder` and
  `modeState_perturbed_lyap_at_most_one_switch_holder`: perturbed mode Lyapunov contraction.
- `localAccSigmaV3` and `two_mul_quadSigma_le_localAccSigmaV3`: unified multiplier for `1 < \gamma`.
-/

namespace Papers.arxiv_2506_13033

open Set

public section

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hsq_nonneg : ∀ f : ι → ℝ, 0 ≤ ∑ i ∈ s, f i ^ 2 :=
    fun f ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hrhs : 0 ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hcross : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul (hsq_nonneg a)]
    by_cases h0 : 0 ≤ ∑ i ∈ s, a i * b i
    · rw [← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt hcs
    · exact le_trans (le_of_not_ge h0) (Real.sqrt_nonneg _)
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt (hsq_nonneg a), Real.sq_sqrt (hsq_nonneg b)]
  linarith

private lemma lyap_step_holder {d : ℕ} {L m LBar L_H δ_H α_H r δ B_seg : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f)
    (hLBar : 0 < LBar) (hLH : 0 ≤ L_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - minimizer f‖ ≤ δ_H →
        DifferentiableAt ℝ (gradient f) z ∧
          ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤
            L_H * ‖z - minimizer f‖ ^ α_H)
    (hSym : (hessianOp f (minimizer f)).toLinearMap.IsSymmetric)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ LBar)
    (hρ : ∀ i : Fin d, nagSpectralRadius LBar s (hessianEigenvalues f (minimizer f) i) ≤ r)
    {k : ℕ} (hk1 : 1 ≤ k) (hmk : mEst k = s)
    (hRk_δ : √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i k)) ≤ δ_H)
    (hRk_B : √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i k)) ≤ B_seg) :
    let xStar := minimizer f
    let Φ := fun t ↦ √(∑ i : Fin d, modeLyapVal LBar s
      (hessianEigenvalues f xStar i) r δ (modeState f xStar x i t))
    Φ (k + 1) ≤ ((1 + δ) * r + 4 * L_H / LBar * √(1312 / δ ^ 3) * B_seg ^ α_H) * Φ k := by
  intro xStar Φ
  set M := 1312 / δ ^ 3
  set Rk := √(∑ i : Fin d, modeNormSq (modeState f xStar x i k))
  have hM_nonneg : 0 ≤ M := by positivity
  have hR_le_Φ : Rk ≤ Φ k := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    exact (modeLyapVal_properties_of_quarter_le (hρ i) hr_quarter hr_one hδ0 hδ1).1 _
  have hRk_sq : ‖x (k - 1) - xStar‖ ^ 2 + ‖x k - xStar‖ ^ 2 = Rk ^ 2 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    have hsum := sum_modeNormSq_modeState_succ f xStar x k'
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ modeNormSq_nonneg _))]
    simpa [Nat.succ_sub_one] using hsum.symm
  have hxk_le_R : ‖x k - xStar‖ ≤ Rk := by
    have hsq : ‖x k - xStar‖ ^ 2 ≤ Rk ^ 2 := by linarith [sq_nonneg ‖x (k - 1) - xStar‖]
    have hR_nn : 0 ≤ Rk := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (x k - xStar)]
  have hxkm_le_R : ‖x (k - 1) - xStar‖ ≤ Rk := by
    have hsq : ‖x (k - 1) - xStar‖ ^ 2 ≤ Rk ^ 2 := by linarith [sq_nonneg ‖x k - xStar‖]
    have hR_nn : 0 ≤ Rk := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (x (k - 1) - xStar)]
  have hδH_nn : 0 ≤ δ_H := le_trans (Real.sqrt_nonneg _) hRk_δ
  have hpert := norm_modePertVec_le_holder hf hLBar hLH hδH_nn (le_of_lt hαH) hhol
    (x := x) (mEst := mEst) (k := k) (by rw [hmk]; exact hs_pos) (by rw [hmk]; exact hs_le)
    (le_trans hxk_le_R hRk_δ) (le_trans hxkm_le_R hRk_δ)
  set pv : Fin d → Fin 2 → ℝ :=
    fun i ↦ ![0, eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i]
  have hpv_norm : ∑ i : Fin d, modeNormSq (pv i) = ‖modePertVec f LBar xStar x mEst k‖ ^ 2 := by
    simp only [pv, modeNormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    simpa [pow_two] using sum_eigenCoord_sq_eq_norm_sq f xStar (modePertVec f LBar xStar x mEst k)
  have hpv_sqrt : √(∑ i : Fin d, modeNormSq (pv i)) ≤ 4 * L_H / LBar * B_seg ^ α_H * Φ k := by
    rw [hpv_norm, Real.sqrt_sq (norm_nonneg _)]
    have hb1 : ‖x (k - 1) - xStar‖ ^ (1 + α_H) ≤ B_seg ^ α_H * Rk := by
      have hu_nn : 0 ≤ ‖x (k - 1) - xStar‖ := norm_nonneg _
      have hu_le : ‖x (k - 1) - xStar‖ ≤ B_seg := le_trans hxkm_le_R hRk_B
      rw [Real.rpow_add' hu_nn (by linarith), Real.rpow_one]
      have hrp : ‖x (k - 1) - xStar‖ ^ α_H ≤ B_seg ^ α_H :=
        Real.rpow_le_rpow hu_nn hu_le (le_of_lt hαH)
      calc ‖x (k - 1) - xStar‖ * ‖x (k - 1) - xStar‖ ^ α_H
          ≤ Rk * B_seg ^ α_H := by gcongr
        _ = B_seg ^ α_H * Rk := mul_comm _ _
    have hb2 : ‖x k - xStar‖ ^ (1 + α_H) ≤ B_seg ^ α_H * Rk := by
      have hu_nn : 0 ≤ ‖x k - xStar‖ := norm_nonneg _
      have hu_le : ‖x k - xStar‖ ≤ B_seg := le_trans hxk_le_R hRk_B
      rw [Real.rpow_add' hu_nn (by linarith), Real.rpow_one]
      have hrp : ‖x k - xStar‖ ^ α_H ≤ B_seg ^ α_H :=
        Real.rpow_le_rpow hu_nn hu_le (le_of_lt hαH)
      calc ‖x k - xStar‖ * ‖x k - xStar‖ ^ α_H
          ≤ Rk * B_seg ^ α_H := by gcongr
        _ = B_seg ^ α_H * Rk := mul_comm _ _
    calc ‖modePertVec f LBar xStar x mEst k‖
        ≤ 2 * L_H / LBar * (‖x (k - 1) - xStar‖ ^ (1 + α_H) + ‖x k - xStar‖ ^ (1 + α_H)) := hpert
      _ ≤ 2 * L_H / LBar * (B_seg ^ α_H * Rk + B_seg ^ α_H * Rk) := by gcongr
      _ = 4 * L_H / LBar * B_seg ^ α_H * Rk := by ring
      _ ≤ 4 * L_H / LBar * B_seg ^ α_H * Φ k := by
          have : 0 ≤ B_seg ^ α_H := Real.rpow_nonneg (le_trans (Real.sqrt_nonneg _) hRk_B) _
          gcongr
  set a : Fin d → ℝ := fun i ↦ √(modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
    ((companionMat LBar s (hessianEigenvalues f xStar i)).mulVec (modeState f xStar x i k)))
  set b : Fin d → ℝ := fun i ↦ √(modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ (pv i))
  have hΦ_le_sum : Φ (k + 1) ≤ √(∑ i : Fin d, (a i + b i) ^ 2) := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have hstep_i := modeState_succ_eq_companionMat_add hSym LBar hy_step hx_step i hk1
    rw [hmk] at hstep_i
    have hprop := modeLyapVal_properties_of_quarter_le (hρ i) hr_quarter hr_one hδ0 hδ1
    have htri := hprop.2.2.2.2
      ((companionMat LBar s (hessianEigenvalues f xStar i)).mulVec (modeState f xStar x i k)) (pv i)
    have hsqrt_nn : 0 ≤ √(modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
        (modeState f xStar x i (k + 1))) := Real.sqrt_nonneg _
    rw [hstep_i]
    calc modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
          ((companionMat LBar s (hessianEigenvalues f xStar i)).mulVec (modeState f xStar x i k) +
            pv i)
        = √(modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
            ((companionMat LBar s (hessianEigenvalues f xStar i)).mulVec
              (modeState f xStar x i k) + pv i)) ^ 2 := by
          rw [Real.sq_sqrt (le_trans (modeNormSq_nonneg _) (hprop.1 _))]
      _ ≤ (a i + b i) ^ 2 := by
          gcongr
  have ha_bound : √(∑ i : Fin d, a i ^ 2) ≤ (1 + δ) * r * Φ k := by
    have ha_sum : ∑ i : Fin d, a i ^ 2 ≤ ((1 + δ) * r) ^ 2 *
        ∑ i : Fin d, modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
          (modeState f xStar x i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hprop := modeLyapVal_properties_of_quarter_le (hρ i) hr_quarter hr_one hδ0 hδ1
      rw [Real.sq_sqrt (le_trans (modeNormSq_nonneg _) (hprop.1 _))]
      exact hprop.2.2.2.1 _
    calc √(∑ i : Fin d, a i ^ 2)
        ≤ √(((1 + δ) * r) ^ 2 * ∑ i : Fin d, modeLyapVal LBar s
            (hessianEigenvalues f xStar i) r δ (modeState f xStar x i k)) :=
          Real.sqrt_le_sqrt ha_sum
      _ = (1 + δ) * r * Φ k := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hb_bound : √(∑ i : Fin d, b i ^ 2) ≤ √M * (4 * L_H / LBar * B_seg ^ α_H * Φ k) := by
    have hb_sum : ∑ i : Fin d, b i ^ 2 ≤ M * ∑ i : Fin d, modeNormSq (pv i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hprop := modeLyapVal_properties_of_quarter_le (hρ i) hr_quarter hr_one hδ0 hδ1
      rw [Real.sq_sqrt (le_trans (modeNormSq_nonneg _) (hprop.1 _))]
      exact hprop.2.1 _
    calc √(∑ i : Fin d, b i ^ 2)
        ≤ √(M * ∑ i : Fin d, modeNormSq (pv i)) := Real.sqrt_le_sqrt hb_sum
      _ = √M * √(∑ i : Fin d, modeNormSq (pv i)) := Real.sqrt_mul hM_nonneg _
      _ ≤ √M * (4 * L_H / LBar * B_seg ^ α_H * Φ k) := by gcongr
  calc Φ (k + 1) ≤ √(∑ i : Fin d, (a i + b i) ^ 2) := hΦ_le_sum
    _ ≤ √(∑ i : Fin d, a i ^ 2) + √(∑ i : Fin d, b i ^ 2) :=
      sqrt_sum_sq_add_le Finset.univ a b
    _ ≤ (1 + δ) * r * Φ k + √M * (4 * L_H / LBar * B_seg ^ α_H * Φ k) := by gcongr
    _ = ((1 + δ) * r + 4 * L_H / LBar * √M * B_seg ^ α_H) * Φ k := by ring

/-- Perturbed Lyapunov contraction on a constant `mEst` segment `[p, q]` under locally Hölder
Hessian, automatically maintaining the neighborhood invariant `R k ≤ B_seg ≤ δ_H` inductively. -/
theorem modeState_perturbed_lyap_const_seg_holder {d : ℕ}
    {L m LBar L_H δ_H α_H r δ B_seg : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f)
    (hLBar : 0 < LBar) (hLH : 0 ≤ L_H) (hδH : 0 < δ_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - minimizer f‖ ≤ δ_H →
        DifferentiableAt ℝ (gradient f) z ∧
          ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤
            L_H * ‖z - minimizer f‖ ^ α_H)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hconst : ∀ k ∈ Finset.Ico p q, mEst k = mEst p)
    (hm_pos : p < q → 0 < mEst p) (hm_le : p < q → mEst p ≤ LBar)
    (hρ : p < q → ∀ i : Fin d,
      nagSpectralRadius LBar (mEst p) (hessianEigenvalues f (minimizer f) i) ≤ r)
    (hB_le : B_seg ≤ δ_H)
    (hinit_B : √(1312 / δ ^ 3) *
      √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i p)) ≤ B_seg)
    (hstep_rate : (1 + δ) * r +
      4 * L_H / LBar * √(1312 / δ ^ 3) * B_seg ^ α_H ≤ 1) :
    √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i q)) ≤
      √(1312 / δ ^ 3) *
        ((1 + δ) * r + 4 * L_H / LBar * √(1312 / δ ^ 3) * B_seg ^ α_H) ^ (q - p) *
          √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i p)) := by
  set xStar := minimizer f
  set M := 1312 / δ ^ 3
  have hM_ge1 : 1 ≤ M := by
    have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    have h1 : 1 ≤ 1 / δ ^ 3 := one_le_one_div (pow_pos hδ0 3) hδ3
    calc (1 : ℝ) ≤ 1 / δ ^ 3 := h1
      _ ≤ 1312 / δ ^ 3 := by gcongr; norm_num
  have hsqrtM_ge1 : 1 ≤ √M := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √M := Real.sqrt_le_sqrt hM_ge1
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    have hR_nn : 0 ≤ √(∑ i : Fin d, modeNormSq (modeState f xStar x i p)) := Real.sqrt_nonneg _
    nlinarith
  · set s := mEst p
    have hs_pos : 0 < s := hm_pos hpq_lt
    have hs_le : s ≤ LBar := hm_le hpq_lt
    have hρ' := hρ hpq_lt
    have hSym : (hessianOp f xStar).toLinearMap.IsSymmetric :=
      isSymmetric_hessianOp hf.differentiable (hhol xStar (by simpa using le_of_lt hδH)).1
    set Φ := fun t ↦ √(∑ i : Fin d, modeLyapVal LBar s
      (hessianEigenvalues f xStar i) r δ (modeState f xStar x i t))
    set ρ_seg := (1 + δ) * r + 4 * L_H / LBar * √M * B_seg ^ α_H
    have hB_nn : 0 ≤ B_seg :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hinit_B
    have hρ_nn : 0 ≤ ρ_seg := by
      have : 0 ≤ B_seg ^ α_H := Real.rpow_nonneg hB_nn _
      dsimp [ρ_seg]
      positivity
    have hΦp_le : Φ p ≤ √M * √(∑ i : Fin d, modeNormSq (modeState f xStar x i p)) := by
      have hsum : ∑ i : Fin d, modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ
          (modeState f xStar x i p) ≤ M * ∑ i : Fin d, modeNormSq (modeState f xStar x i p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        exact (modeLyapVal_properties_of_quarter_le (hρ' i) hr_quarter hr_one hδ0 hδ1).2.1 _
      calc Φ p ≤ √(M * ∑ i : Fin d, modeNormSq (modeState f xStar x i p)) :=
            Real.sqrt_le_sqrt hsum
        _ = √M * √(∑ i : Fin d, modeNormSq (modeState f xStar x i p)) :=
            Real.sqrt_mul (by linarith) _
    have hind : ∀ j : ℕ, j ≤ q - p → Φ (p + j) ≤ ρ_seg ^ j * Φ p := by
      intro j
      induction j with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj_le
        have hjp_lt : p + j < q := by omega
        have hj_prev : j ≤ q - p := Nat.le_of_succ_le hj_le
        have hΦ_prev : Φ (p + j) ≤ ρ_seg ^ j * Φ p := ih hj_prev
        have hρ_pow_le1 : ρ_seg ^ j ≤ 1 := pow_le_one₀ hρ_nn hstep_rate
        have hΦ_prev_B : Φ (p + j) ≤ B_seg := by
          calc Φ (p + j) ≤ 1 * Φ p := by nlinarith [Real.sqrt_nonneg (∑ i : Fin d,
                modeLyapVal LBar s (hessianEigenvalues f xStar i) r δ (modeState f xStar x i p))]
            _ = Φ p := one_mul _
            _ ≤ √M * √(∑ i : Fin d, modeNormSq (modeState f xStar x i p)) := hΦp_le
            _ ≤ B_seg := hinit_B
        have hR_le_Φ : √(∑ i : Fin d, modeNormSq (modeState f xStar x i (p + j))) ≤ Φ (p + j) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          exact (modeLyapVal_properties_of_quarter_le (hρ' i) hr_quarter hr_one hδ0 hδ1).1 _
        have hR_B : √(∑ i : Fin d, modeNormSq (modeState f xStar x i (p + j))) ≤ B_seg :=
          le_trans hR_le_Φ hΦ_prev_B
        have hR_δ : √(∑ i : Fin d, modeNormSq (modeState f xStar x i (p + j))) ≤ δ_H :=
          le_trans hR_B hB_le
        have hmk : mEst (p + j) = s :=
          hconst (p + j) (Finset.mem_Ico.mpr ⟨Nat.le_add_right p j, hjp_lt⟩)
        have hstep := lyap_step_holder hf hLBar hLH hαH hhol hSym hy_step hx_step
          hr_quarter hr_one hδ0 hδ1 hs_pos hs_le hρ' (by omega) hmk hR_δ hR_B
        have hstep' : Φ (p + (j + 1)) ≤ ρ_seg * Φ (p + j) := by
          simpa only [Nat.add_assoc] using hstep
        calc Φ (p + (j + 1)) ≤ ρ_seg * Φ (p + j) := hstep'
          _ ≤ ρ_seg * (ρ_seg ^ j * Φ p) := by gcongr
          _ = ρ_seg ^ (j + 1) * Φ p := by ring
    have hRq_le_Φq : √(∑ i : Fin d, modeNormSq (modeState f xStar x i q)) ≤ Φ q := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      exact (modeLyapVal_properties_of_quarter_le (hρ' i) hr_quarter hr_one hδ0 hδ1).1 _
    have hq_eq : p + (q - p) = q := Nat.add_sub_cancel' (le_of_lt hpq_lt)
    have hΦq := hind (q - p) le_rfl
    rw [hq_eq] at hΦq
    calc √(∑ i : Fin d, modeNormSq (modeState f xStar x i q)) ≤ Φ q := hRq_le_Φq
      _ ≤ ρ_seg ^ (q - p) * Φ p := hΦq
      _ ≤ ρ_seg ^ (q - p) * (√M * √(∑ i : Fin d, modeNormSq (modeState f xStar x i p))) := by
          gcongr
      _ = √M * ρ_seg ^ (q - p) * √(∑ i : Fin d, modeNormSq (modeState f xStar x i p)) := by ring

/-- Perturbed Lyapunov contraction across a segment `[a, b]` containing at most one downward
switch of `mEst` under locally Hölder Hessian. -/
theorem modeState_perturbed_lyap_at_most_one_switch_holder {d : ℕ}
    {L m LBar L_H δ_H α_H r δ B_seg : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f)
    (hLBar : 0 < LBar) (hLH : 0 ≤ L_H) (hδH : 0 < δ_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - minimizer f‖ ≤ δ_H →
        DifferentiableAt ℝ (gradient f) z ∧
          ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤
            L_H * ‖z - minimizer f‖ ^ α_H)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hant : Antitone mEst)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hm_pos : ∀ k ∈ Finset.Ico a b, 0 < mEst k)
    (hm_le : ∀ k ∈ Finset.Ico a b, mEst k ≤ LBar)
    (hρ : ∀ k ∈ Finset.Ico a b, ∀ i : Fin d,
      nagSpectralRadius LBar (mEst k) (hessianEigenvalues f (minimizer f) i) ≤ r)
    (hone_sw : ∀ k₁ k₂ : ℕ, a ≤ k₁ → k₁ < k₂ →
      mEst (k₁ + 1) < mEst k₁ → ¬ mEst (k₂ + 1) < mEst k₂)
    (hB_le : B_seg ≤ δ_H)
    (hinit_B : (1312 / δ ^ 3) *
      √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i a)) ≤ B_seg)
    (hstep_rate : (1 + δ) * r +
      4 * L_H / LBar * √(1312 / δ ^ 3) * B_seg ^ α_H ≤ 1) :
    √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i b)) ≤
      (1312 / δ ^ 3) *
        ((1 + δ) * r + 4 * L_H / LBar * √(1312 / δ ^ 3) * B_seg ^ α_H) ^ (b - a) *
          √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i a)) := by
  set M := 1312 / δ ^ 3
  set ρ_seg := (1 + δ) * r + 4 * L_H / LBar * √M * B_seg ^ α_H
  set R := fun t ↦ √(∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i t))
  have hM_ge1 : 1 ≤ M := by
    have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    have h1 : 1 ≤ 1 / δ ^ 3 := one_le_one_div (pow_pos hδ0 3) hδ3
    calc (1 : ℝ) ≤ 1 / δ ^ 3 := h1
      _ ≤ 1312 / δ ^ 3 := by gcongr; norm_num
  have hsqrtM_le_M : √M ≤ M := by
    calc √M ≤ √(M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  have hinit_sqrt : √M * R a ≤ B_seg := by
    have hR_nn : 0 ≤ R a := Real.sqrt_nonneg _
    exact le_trans (by gcongr) hinit_B
  by_cases hconst_all : ∀ k ∈ Finset.Ico a b, mEst k = mEst a
  · have hseg := modeState_perturbed_lyap_const_seg_holder hf hLBar hLH hδH hαH hhol
      hy_step hx_step hr_quarter hr_one hδ0 hδ1 ha1 hab hconst_all
      (fun hab' ↦ hm_pos a (Finset.mem_Ico.mpr ⟨le_rfl, hab'⟩))
      (fun hab' ↦ hm_le a (Finset.mem_Ico.mpr ⟨le_rfl, hab'⟩))
      (fun hab' ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, hab'⟩))
      hB_le hinit_sqrt hstep_rate
    have hB_nn : 0 ≤ B_seg :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hinit_sqrt
    have hρ_nn : 0 ≤ ρ_seg := by
      have : 0 ≤ B_seg ^ α_H := Real.rpow_nonneg hB_nn _
      dsimp [ρ_seg]; positivity
    have hpow_nn : 0 ≤ ρ_seg ^ (b - a) := pow_nonneg hρ_nn _
    have hR_nn : 0 ≤ R a := Real.sqrt_nonneg _
    calc R b ≤ √M * ρ_seg ^ (b - a) * R a := hseg
      _ ≤ M * ρ_seg ^ (b - a) * R a := by gcongr
  · push Not at hconst_all
    classical
    have hex_sw : ∃ k : ℕ, k ∈ Finset.Ico a b ∧ mEst k ≠ mEst a := hconst_all
    set k_sw := Nat.find hex_sw
    have hk_spec : k_sw ∈ Finset.Ico a b ∧ mEst k_sw ≠ mEst a := Nat.find_spec hex_sw
    have ha_lt_sw : a < k_sw := by
      rcases eq_or_lt_of_le (Finset.mem_Ico.mp hk_spec.1).1 with heq | hlt
      · exfalso; exact hk_spec.2 (by rw [← heq])
      · exact hlt
    have hk_sw_lt_b : k_sw < b := (Finset.mem_Ico.mp hk_spec.1).2
    set k₁ := k_sw - 1
    have ha_le_k₁ : a ≤ k₁ := Nat.le_sub_one_of_lt ha_lt_sw
    have hk₁_succ : k₁ + 1 = k_sw := Nat.sub_add_cancel (Nat.one_le_of_lt ha_lt_sw)
    have hconst₁ : ∀ k ∈ Finset.Ico a (k₁ + 1), mEst k = mEst a := by
      intro k hk
      by_contra hne
      have hlt : k < k_sw := by rw [← hk₁_succ]; exact (Finset.mem_Ico.mp hk).2
      have hk_in : k ∈ Finset.Ico a b :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, lt_trans hlt hk_sw_lt_b⟩
      exact absurd ⟨hk_in, hne⟩ (Nat.find_min hex_sw hlt)
    have hk₁_eq : mEst k₁ = mEst a :=
      hconst₁ k₁ (Finset.mem_Ico.mpr ⟨ha_le_k₁, Nat.lt_succ_self k₁⟩)
    have hdrop₁ : mEst (k₁ + 1) < mEst k₁ := by
      rw [hk₁_succ, hk₁_eq]
      exact lt_of_le_of_ne (hant (le_of_lt ha_lt_sw)) hk_spec.2
    have hconst₂ : ∀ k ∈ Finset.Ico (k₁ + 1) b, mEst k = mEst (k₁ + 1) := by
      intro k hk
      by_contra hne
      have hk_ge : k₁ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlt : mEst k < mEst (k₁ + 1) := lt_of_le_of_ne (hant hk_ge) hne
      have hex_drop : ∃ j, k₁ + 1 ≤ j ∧ j < k ∧ mEst (j + 1) < mEst j := by
        by_contra hno
        push Not at hno
        have hge_all : ∀ j, k₁ + 1 ≤ j → j ≤ k → mEst (k₁ + 1) ≤ mEst j := by
          intro j hj1 hjk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 : mEst (k₁ + 1) ≤ mEst (k₁ + 1 + d) := ih (by omega) (by omega)
            have h2 := hno (k₁ + 1 + d) (by omega) (by omega)
            have h_assoc : k₁ + 1 + (d + 1) = k₁ + 1 + d + 1 := by omega
            rw [h_assoc]
            linarith
        exact absurd (hge_all k hk_ge le_rfl) (not_le_of_gt hlt)
      rcases hex_drop with ⟨k₂, hk₂_ge, _, hdrop₂⟩
      exact hone_sw k₁ k₂ ha_le_k₁ hk₂_ge hdrop₁ hdrop₂
    have hseg₁ := modeState_perturbed_lyap_const_seg_holder hf hLBar hLH hδH hαH hhol
      hy_step hx_step hr_quarter hr_one hδ0 hδ1 ha1 (by omega : a ≤ k₁ + 1) hconst₁
      (fun _ ↦ hm_pos a (Finset.mem_Ico.mpr ⟨le_rfl, lt_trans ha_lt_sw hk_sw_lt_b⟩))
      (fun _ ↦ hm_le a (Finset.mem_Ico.mpr ⟨le_rfl, lt_trans ha_lt_sw hk_sw_lt_b⟩))
      (fun _ ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, lt_trans ha_lt_sw hk_sw_lt_b⟩))
      hB_le hinit_sqrt hstep_rate
    have hB_nn : 0 ≤ B_seg :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hinit_sqrt
    have hρ_nn : 0 ≤ ρ_seg := by
      have : 0 ≤ B_seg ^ α_H := Real.rpow_nonneg hB_nn _
      dsimp [ρ_seg]; positivity
    have hinit₂ : √M * R (k₁ + 1) ≤ B_seg := by
      have hpow_le1 : ρ_seg ^ (k₁ + 1 - a) ≤ 1 := pow_le_one₀ hρ_nn hstep_rate
      have hR_nn : 0 ≤ R a := Real.sqrt_nonneg _
      calc √M * R (k₁ + 1) ≤ √M * (√M * ρ_seg ^ (k₁ + 1 - a) * R a) := by gcongr
        _ = (√M * √M) * ρ_seg ^ (k₁ + 1 - a) * R a := by ring
        _ = M * ρ_seg ^ (k₁ + 1 - a) * R a := by rw [Real.mul_self_sqrt (by linarith)]
        _ ≤ M * 1 * R a := by gcongr
        _ = M * R a := by ring
        _ ≤ B_seg := hinit_B
    have hseg₂ := modeState_perturbed_lyap_const_seg_holder hf hLBar hLH hδH hαH hhol
      hy_step hx_step hr_quarter hr_one hδ0 hδ1 (by omega : 1 ≤ k₁ + 1) (by omega : k₁ + 1 ≤ b)
      hconst₂
      (fun _ ↦ hm_pos (k₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (fun _ ↦ hm_le (k₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (fun _ ↦ hρ (k₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      hB_le hinit₂ hstep_rate
    have hexp_eq : (b - (k₁ + 1)) + (k₁ + 1 - a) = b - a := by omega
    calc R b ≤ √M * ρ_seg ^ (b - (k₁ + 1)) * R (k₁ + 1) := hseg₂
      _ ≤ √M * ρ_seg ^ (b - (k₁ + 1)) * (√M * ρ_seg ^ (k₁ + 1 - a) * R a) := by gcongr
      _ = (√M * √M) * (ρ_seg ^ (b - (k₁ + 1)) * ρ_seg ^ (k₁ + 1 - a)) * R a := by ring
      _ = M * ρ_seg ^ ((b - (k₁ + 1)) + (k₁ + 1 - a)) * R a := by
          rw [Real.mul_self_sqrt (by linarith), ← pow_add]
      _ = M * ρ_seg ^ (b - a) * R a := by rw [hexp_eq]

end

/-- Local acceleration sigma constant for arbitrary `γ > 1`, choosing
`δm := min (1 / 2) ((γ - 1) / 2)` and `δu := δm / 2` so all neighborhood parameters stay
strictly positive for every `1 < γ`. -/
public noncomputable def localAccSigmaV3 (γ : ℝ) : ℝ :=
  let δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
  let δu := δm / 2
  let δl := (1 + δm) / (1 + δu) - 1
  2 * max γ (max (1 + 2 * δm + 2 * Real.sqrt (δm * (1 + δm)))
    (sSup (sigmaPhi δu δl '' Ici (1 + δl))))

public theorem localAccSigmaV3_def (γ : ℝ) :
    localAccSigmaV3 γ =
      let δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
      let δu := δm / 2
      let δl := (1 + δm) / (1 + δu) - 1
      2 * max γ (max (1 + 2 * δm + 2 * Real.sqrt (δm * (1 + δm)))
        (sSup (sigmaPhi δu δl '' Ici (1 + δl)))) := by
  unfold localAccSigmaV3
  rfl

/-- Upper bound `2 * quadSigma \gamma \delta_m \delta_u \bar{\kappa} ≤ localAccSigmaV3 \gamma`
for all `\gamma > 1` and `\bar{\kappa} ≥ 3 / 2`. -/
public theorem two_mul_quadSigma_le_localAccSigmaV3 {γ : ℝ} (hγ : 1 < γ) {κBar : ℝ}
    (hκ : 3 / 2 ≤ κBar) :
    let δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
    let δu := δm / 2
    2 * quadSigma γ δm δu κBar ≤ localAccSigmaV3 γ := by
  intro δm δu
  have hδm_pos : 0 < δm := lt_min (by norm_num) (by linarith)
  have hδm_le_half : δm ≤ 1 / 2 := min_le_left _ _
  have hδu_pos : 0 < δu := by dsimp [δu]; linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by
    dsimp [δl]
    rw [sub_pos, one_lt_div (by linarith)]
    dsimp [δu]; linarith
  have h1δl_le : 1 + δl ≤ κBar := by
    have h1 : 1 + δl ≤ 1 + δm := by
      dsimp [δl]
      have : (1 + δm) / (1 + δu) ≤ 1 + δm := div_le_self (by linarith) (by linarith)
      linarith
    linarith
  have hsup := le_csSup (bddAbove_sigmaPhi hδu_pos hδl_pos)
    (mem_image_of_mem (sigmaPhi δu δl) h1δl_le)
  rw [quadSigma_def, localAccSigmaV3_def]
  dsimp only
  exact mul_le_mul_of_nonneg_left (max_le_max_left _ (max_le_max_left _ hsup)) (by norm_num)

end Papers.arxiv_2506_13033
