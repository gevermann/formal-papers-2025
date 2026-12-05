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

public import PaperLib.Analysis.Polynomial.LagrangeBound
public import Papers.arxiv_2509_07580.TensorErrorBounds

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Hessian Error, Negative Curvature, and Step-Length Bounds (`arXiv:2509.07580`, Section 3.1)

Formalization of Lemmas 3.1–3.5 (`boundliphess`, `boundbetak`, `skbound` with Appendix A,
`chiklemma`, and `ajsum`) of `arXiv:2509.07580` for `IsARpApproxPrefix` and `IsARpApproxTrajectory`.

## Source correspondence (`lazytensor.tex`)
- Lemma 3.1 (`\label{boundliphess}`, `\label{Hessbounderror}`, L537–569): `kappaOne`, `kappaTwo`,
  `hessian_error_rpow_div_sigma_le`.
- Lemma 3.2 (`\label{boundbetak}`, `\label{usefulhess}`, `\label{crucialhess}`,
  `\label{crucialhesssecond}`, L573–625): `kappaThree`, `kappaFour`,
  `trueNegCurv_next_rpow_div_sigma_le_aux`, `trueNegCurv_next_div_sigma_rpow_le`,
  `trueNegCurv_next_rpow_div_sigma_two_le`.
- Lemma 3.3 & Appendix A (`\label{skbound}`, `\label{etadef}`, L629–646 & L1196–1234): `etaStep`,
  `norm_step_le`, `step_pow_le_of_le_two_mul`, `step_pow_mul_ind_le`.
- Lemma 3.4 (`\label{chiklemma}`, L651–682): `approxNegCurv_zero_rpow_div_sigma_le`,
  `approxNegCurv_rpow_div_sigma_le`.
- Lemma 3.5 (`\label{ajsum}`, L687–697): `sum_sub_div_le_log`, `sum_extSigma_sub_div_le_log`.

## Formalization notes
1. `\label{etadef}` (L636) omits the Lagrange root-bound factor $p + 1$ on
   $\kappa_E \mathbf{1}_{p \ge 3} / \sigma_0$ derived in Appendix A L1213 (which writes
   $(2m + 1)\kappa_p$ for $\kappa_E$, $\xi_k$/$\beta_k$ for $\chi_k$); `etaStep` includes $p + 1$.
-/

public section
namespace Papers.arxiv_2509_07580

open Finset Matrix Optimization
open scoped RealInnerProductSpace

/-! ### Algebraic & Convexity Preliminaries -/
private lemma pfx_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) :
    1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
      ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
        IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
        IsTensorApproxStep f p m κ_A κ_B κ_C x s T k :=
  (isARpApproxPrefix_iff f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K).mp h
private lemma minEigenvalue_fin_zero_sc (A : Matrix (Fin 0) (Fin 0) ℝ) :
    Matrix.minEigenvalue A = 0 := by
  rw [Matrix.minEigenvalue_def, show (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
      v.1 ⬝ᵥ (A *ᵥ v.1)) = ∅ by ext y; simp, Real.sInf_empty]
private lemma nat_young_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * a * b ^ m ≤ a ^ (m + 1) + (m : ℝ) * b ^ (m + 1) := by
  intro m; induction m with | zero => simp | succ m ih =>
    have hmul := mul_le_mul_of_nonneg_right ih hb
    have hdiff : 0 ≤ (a - b) * (a ^ (m + 1) - b ^ (m + 1)) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
          (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _))
      · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _))
    push_cast at hmul ⊢
    calc ((m : ℝ) + 1 + 1) * a * b ^ (m + 1)
        = ((m : ℝ) + 1) * a * b ^ m * b + a * b ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ (a ^ (m + 1) + (m : ℝ) * b ^ (m + 1)) * b + a * b ^ (m + 1) := by linarith
      _ = a ^ (m + 2) + ((m : ℝ) + 1) * b ^ (m + 2) - (a - b) * (a ^ (m + 1) - b ^ (m + 1)) := by
          rw [pow_succ a (m + 1), pow_succ b (m + 1)]; ring
      _ ≤ a ^ (m + 2) + ((m : ℝ) + 1) * b ^ (m + 2) := by linarith
private lemma rpow_sum_fin_le {m : ℕ} (hm : 1 ≤ m) {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i)
    {q : ℝ} (hq : 1 ≤ q) : (∑ i, u i) ^ q ≤ (m : ℝ) ^ (q - 1) * ∑ i, u i ^ q := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ ↦ (m : ℝ)⁻¹) u
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']) (fun i _ ↦ hu i) hq
  simp only [← Finset.mul_sum] at hmean
  rw [Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ hu i)] at hmean
  have hsplit : (m : ℝ) ^ q = (m : ℝ) ^ (q - 1) * (m : ℝ) := by
    simpa [sub_add_cancel] using Real.rpow_add_one hm_pos.ne' (q - 1)
  calc (∑ i, u i) ^ q = (m : ℝ) ^ q * (((m : ℝ)⁻¹) ^ q * (∑ i, u i) ^ q) := by
        rw [← mul_assoc, ← Real.mul_rpow hm_pos.le (inv_nonneg.mpr hm_pos.le),
          mul_inv_cancel₀ hm_pos.ne', Real.one_rpow, one_mul]
    _ ≤ (m : ℝ) ^ q * ((m : ℝ)⁻¹ * ∑ i, u i ^ q) :=
        mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hm_pos.le q)
    _ = (m : ℝ) ^ (q - 1) * ∑ i, u i ^ q := by
        rw [hsplit, mul_assoc, mul_inv_cancel_left₀ hm_pos.ne']
private lemma add2_rpow_le {u₀ u₁ q : ℝ} (h0 : 0 ≤ u₀) (h1 : 0 ≤ u₁) (hq : 1 ≤ q) :
    (u₀ + u₁) ^ q ≤ (2 : ℝ) ^ (q - 1) * (u₀ ^ q + u₁ ^ q) := by
  simpa [Fin.sum_univ_two] using rpow_sum_fin_le (by norm_num : 1 ≤ 2) (u := ![u₀, u₁])
    (fun i ↦ by fin_cases i <;> assumption) hq
private lemma add3_rpow_le {u₀ u₁ u₂ q : ℝ} (h0 : 0 ≤ u₀) (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂)
    (hq : 1 ≤ q) : (u₀ + u₁ + u₂) ^ q ≤ (3 : ℝ) ^ (q - 1) * (u₀ ^ q + u₁ ^ q + u₂ ^ q) := by
  simpa [Fin.sum_univ_three, add_assoc] using rpow_sum_fin_le (by norm_num : 1 ≤ 3)
    (u := ![u₀, u₁, u₂]) (fun i ↦ by fin_cases i <;> assumption) hq
private lemma pred_pos_of_two_le {p : ℕ} (hp : 2 ≤ p) : 0 < (p : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
private lemma rpow_split_one_add {p : ℕ} (hp : 2 ≤ p) {a : ℝ} (ha : 0 < a) :
    a ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) = a * a ^ ((2 : ℝ) / ((p : ℝ) - 1)) := by
  have hp1 := pred_pos_of_two_le hp
  rw [show ((p : ℝ) + 1) / ((p : ℝ) - 1) = 1 + (2 : ℝ) / ((p : ℝ) - 1) by
    field_simp [hp1.ne']; ring, Real.rpow_add ha, Real.rpow_one]
private lemma mul_pow_pred_rpow_eq {p : ℕ} (hp : 2 ≤ p) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (c * b ^ (p - 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) =
      c ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) * b ^ (p + 1) := by
  have hp1_ne := (pred_pos_of_two_le hp).ne'
  rw [Real.mul_rpow hc (pow_nonneg hb _), ← Real.rpow_natCast b (p - 1), ← Real.rpow_mul hb,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, mul_div_cancel₀ _ hp1_ne,
    show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

section TrajectoryBounds
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
  {L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
  {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ} {σ : ℕ → ℝ}

/-! ### Section 1: Hessian Error Bound (Lemma 3.1, `boundliphess`) -/
/-- Constant $\kappa_1$ in Lemma 3.1 (`\label{kappa1andtwodef}`, L545). -/
noncomputable def kappaOne (p : ℕ) (L_p : ℝ) : ℝ :=
  (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
    ((L_p / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) +
      (((p - 2 : ℕ) : ℝ) / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)))
theorem kappaOne_def (p : ℕ) (L_p : ℝ) : kappaOne p L_p = (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
    ((L_p / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) +
      (((p - 2 : ℕ) : ℝ) / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) := by rfl
theorem kappaOne_nonneg (p : ℕ) {L_p : ℝ} (hL : 0 ≤ L_p) : 0 ≤ kappaOne p L_p := by
  rw [kappaOne_def]; positivity
/-- Constant $\kappa_2$ in Lemma 3.1 (`\label{kappa1andtwodef}`, L545). -/
noncomputable def kappaTwo (p m : ℕ) (L_p κ_A κ_C : ℝ) : ℝ :=
  (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * kappaD p m L_p κ_A κ_C *
    (1 / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))
theorem kappaTwo_def (p m : ℕ) (L_p κ_A κ_C : ℝ) : kappaTwo p m L_p κ_A κ_C =
    (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * kappaD p m L_p κ_A κ_C *
      (1 / ((p - 1).factorial : ℝ)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) := by rfl
theorem kappaTwo_nonneg (p m : ℕ) (L_p : ℝ) {κ_A κ_C : ℝ} (hA : 0 ≤ κ_A) (hC : 0 ≤ κ_C) :
    0 ≤ kappaTwo p m L_p κ_A κ_C := by
  rw [kappaTwo_def]; have := kappaD_nonneg p m L_p hA hC; positivity
/-- Lemma 3.1 (`boundliphess`, `\label{Hessbounderror}`, L539–547) on a finite prefix. -/
theorem IsARpApproxPrefix.hessian_error_rpow_div_sigma_le (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : k ≤ K) :
    ‖fderiv ℝ (fderiv ℝ f) (x (k + 1)) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p (T k) (x k) s')) (s k)‖ ^
          (((p : ℝ) + 1) / ((p : ℝ) - 1)) / σ (k + 1) ^ α ≤
      kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α) +
        kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ α) := by
  have hpfx := pfx_iff h; have hLp : 0 ≤ L_p := hlip.1; have hp1_pos := pred_pos_of_two_le hp
  let q : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1); let δ : ℝ := ‖T k - iteratedFDeriv ℝ p f (x k)‖
  have hq_sub : q - 1 = (2 : ℝ) / ((p : ℝ) - 1) := by dsimp [q]; field_simp [hp1_pos.ne']; ring
  have hq_ge : 1 ≤ q := by linarith [show 0 ≤ (2 : ℝ) / ((p : ℝ) - 1) by positivity]
  have herr : ‖fderiv ℝ (fderiv ℝ f) (x (k + 1)) -
      fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p (T k) (x k) s')) (s k)‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖s k‖ ^ (p - 1) +
        (δ / ((p - 2).factorial : ℝ)) * ‖s k‖ ^ (p - 2) := by
    rw [(hpfx.2.2.2.2.2.2.2.2 k hk).1]
    exact hlip.norm_fderiv_fderiv_sub_inexactTaylorPoly_le_of_any hp hf (T k) (x k) (s k)
  have hyoung : (δ / ((p - 2).factorial : ℝ)) * ‖s k‖ ^ (p - 2) ≤
      (1 / ((p - 1).factorial : ℝ)) * δ ^ (p - 1) +
        (((p - 2 : ℕ) : ℝ) / ((p - 1).factorial : ℝ)) * ‖s k‖ ^ (p - 1) := by
    have hy := nat_young_pow (by positivity : 0 ≤ δ) (norm_nonneg (s k)) (p - 2)
    rw [show p - 2 + 1 = p - 1 by omega] at hy
    have hp1_c : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hfac : ((p - 1).factorial : ℝ) = ((p - 1 : ℕ) : ℝ) * ((p - 2).factorial : ℝ) := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ]
      rw [show p - 2 + 1 = p - 1 by omega]; push_cast; rfl
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ 1 / ((p - 1).factorial : ℝ))).trans_eq (by ring))
    rw [hfac]; field_simp [hp1_c.ne', (by positivity : ((p - 2).factorial : ℝ) ≠ 0)]
  let u₀ : ℝ := (L_p / ((p - 1).factorial : ℝ)) * ‖s k‖ ^ (p - 1)
  let u₁ : ℝ := (1 / ((p - 1).factorial : ℝ)) * δ ^ (p - 1)
  let u₂ : ℝ := (((p - 2 : ℕ) : ℝ) / ((p - 1).factorial : ℝ)) * ‖s k‖ ^ (p - 1)
  have hrpow := (Real.rpow_le_rpow (norm_nonneg _) (herr.trans
    (by linarith : u₀ + (δ / ((p - 2).factorial : ℝ)) * ‖s k‖ ^ (p - 2) ≤ u₀ + u₁ + u₂))
    (by linarith)).trans (add3_rpow_le (by positivity) (by positivity) (by positivity) hq_ge)
  rw [hq_sub, mul_pow_pred_rpow_eq hp (by positivity) (norm_nonneg _),
    mul_pow_pred_rpow_eq hp (by positivity) (norm_nonneg _),
    mul_pow_pred_rpow_eq hp (by positivity) (norm_nonneg _)] at hrpow
  have hσk_pos := h.sigma_pos (Nat.le_succ_of_le hk); have hσ1 := h.sigma_pos (Nat.succ_le_succ hk)
  have hσ_α := Real.rpow_le_rpow hσk_pos.le (h.sigma_mono k.le_succ (Nat.succ_le_succ hk)) hα
  refine (div_le_div_of_nonneg_right hrpow (Real.rpow_pos_of_pos hσ1 α).le).trans ?_
  have hterm2 : (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
      ((1 / ((p - 1).factorial : ℝ)) ^ q * δ ^ (p + 1)) / σ (k + 1) ^ α ≤
      kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ α) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hσk_pos α) hσ_α).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.norm_tensor_sub_pow_le_xiSeq hf hlip hk) (by positivity)) (by positivity))
        (Real.rpow_pos_of_pos hσk_pos α).le).trans_eq (by rw [kappaTwo_def]; dsimp [q]; ring))
  have hring : ((3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * ((L_p / ((p - 1).factorial : ℝ)) ^ q *
      ‖s k‖ ^ (p + 1) + (1 / ((p - 1).factorial : ℝ)) ^ q * δ ^ (p + 1) +
      (((p - 2 : ℕ) : ℝ) / ((p - 1).factorial : ℝ)) ^ q * ‖s k‖ ^ (p + 1))) / σ (k + 1) ^ α =
      kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α) + (3 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
        ((1 / ((p - 1).factorial : ℝ)) ^ q * δ ^ (p + 1)) / σ (k + 1) ^ α := by
    rw [kappaOne_def]; dsimp [q]; ring
  linarith [hring, hterm2]
theorem IsARpApproxTrajectory.hessian_error_rpow_div_sigma_le (hp : 2 ≤ p)
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    ‖fderiv ℝ (fderiv ℝ f) (x (k + 1)) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p (T k) (x k) s')) (s k)‖ ^
          (((p : ℝ) + 1) / ((p : ℝ) - 1)) / σ (k + 1) ^ α ≤
      kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α) +
        kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ α) := by
  exact (h.isARpApproxPrefix k).hessian_error_rpow_div_sigma_le hp hf hlip hα le_rfl

/-! ### Section 2: True Negative Curvature Bounds (Lemma 3.2, `boundbetak`) -/
/-- Constant $\kappa_3$ in Lemma 3.2 (`\label{kappa34def}`, L584). -/
noncomputable def kappaThree (p : ℕ) (L_p σ₀ θ₂ : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) / σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
    (kappaOne p L_p + (θ₂ * σ₀) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
      ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)))
theorem kappaThree_def (p : ℕ) (L_p σ₀ θ₂ : ℝ) : kappaThree p L_p σ₀ θ₂ =
    ((2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) / σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
      (kappaOne p L_p + (θ₂ * σ₀) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) := by rfl
theorem kappaThree_nonneg (p : ℕ) {L_p σ₀ θ₂ : ℝ} (hL : 0 ≤ L_p) (hσ₀ : 0 ≤ σ₀)
    (hθ₂ : 0 ≤ θ₂) : 0 ≤ kappaThree p L_p σ₀ θ₂ := by
  rw [kappaThree_def]; have := kappaOne_nonneg p hL; positivity
/-- Constant $\kappa_4$ in Lemma 3.2 (`\label{kappa34def}`, L584). -/
noncomputable def kappaFour (p m : ℕ) (L_p σ₀ κ_A κ_C : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((((2 * m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 2) / ((p : ℝ) - 1)) /
      σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) * kappaTwo p m L_p κ_A κ_C
theorem kappaFour_def (p m : ℕ) (L_p σ₀ κ_A κ_C : ℝ) : kappaFour p m L_p σ₀ κ_A κ_C =
    ((2 : ℝ) ^ ((((2 * m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 2) / ((p : ℝ) - 1)) /
        σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) * kappaTwo p m L_p κ_A κ_C := by rfl
theorem kappaFour_nonneg (p m : ℕ) (L_p : ℝ) {σ₀ κ_A κ_C : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hA : 0 ≤ κ_A) (hC : 0 ≤ κ_C) : 0 ≤ kappaFour p m L_p σ₀ κ_A κ_C := by
  rw [kappaFour_def]; have := kappaTwo_nonneg p m L_p hA hC; positivity
/-- Intermediate curvature inequality `\label{usefulhess}` (L601) in Lemma 3.2. -/
theorem IsARpApproxPrefix.trueNegCurv_next_rpow_div_sigma_le_aux (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : k ≤ K) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) / σ (k + 1) ^ α ≤
      (2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
        (kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α) +
          kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ α) +
          ((θ₂ * σ k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
              ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
            (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α)) := by
  have hpfx := pfx_iff h; have hp1_pos := pred_pos_of_two_le hp
  let q : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  have hq_sub : q - 1 = (2 : ℝ) / ((p : ℝ) - 1) := by dsimp [q]; field_simp [hp1_pos.ne']; ring
  have hq_ge : 1 ≤ q := by linarith [show 0 ≤ (2 : ℝ) / ((p : ℝ) - 1) by positivity]
  have hσk_pos := h.sigma_pos (Nat.le_succ_of_le hk); have hσ1 := h.sigma_pos (Nat.succ_le_succ hk)
  have hθ₂_pos : 0 < θ₂ := lt_trans zero_lt_one hpfx.2.2.2.1
  let E_H : ℝ := ‖fderiv ℝ (fderiv ℝ f) (x (k + 1)) -
    fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p (T k) (x k) s')) (s k)‖
  have hβ_le : trueNegCurv f (x (k + 1)) ≤
      E_H + (θ₂ * σ k / ((p - 1).factorial : ℝ)) * ‖s k‖ ^ (p - 1) := by
    rw [trueNegCurv_def]; refine max_le (by positivity) ?_
    rcases eq_zero_or_neZero n with rfl | _
    · rw [minEigenvalue_fin_zero_sc, neg_zero]; positivity
    · have heig := neg_minEigenvalue_hessianMatrix_le_opNorm_sub f
        (fun s' ↦ inexactTaylorPoly f p (T k) (x k) s') (x (k + 1)) (s k)
      have hstep := (hpfx.2.2.2.2.2.2.2.2 k hk).2.2.1; rw [isARpStep_iff] at hstep
      exact heig.trans (add_le_add_right ((le_max_right 0 _).trans hstep.2.2) _)
  have hrpow := (Real.rpow_le_rpow (trueNegCurv_nonneg f (x (k + 1))) hβ_le (by linarith)).trans
    (add2_rpow_le (norm_nonneg _) (by positivity) hq_ge)
  rw [hq_sub, mul_pow_pred_rpow_eq hp (by positivity) (norm_nonneg _),
    Real.div_rpow (by positivity) (by positivity)] at hrpow
  refine ((div_le_div_of_nonneg_right hrpow (Real.rpow_pos_of_pos hσ1 α).le).trans_eq
    (show ((2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * (E_H ^ q + ((θ₂ * σ k) ^ q /
        ((p - 1).factorial : ℝ) ^ q) * ‖s k‖ ^ (p + 1))) / σ (k + 1) ^ α =
      (2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * (E_H ^ q / σ (k + 1) ^ α + ((θ₂ * σ k) ^ q /
        ((p - 1).factorial : ℝ) ^ q) * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α)) by ring)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (h.hessian_error_rpow_div_sigma_le hp hf hlip hα hk) _) (by positivity))
private lemma two_rpow_kappaFour_eq {p m : ℕ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) * (2 : ℝ) ^ (2 * m - 1) =
      (2 : ℝ) ^ ((((2 * m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 2) / ((p : ℝ) - 1)) := by
  rw [← Real.rpow_natCast (2 : ℝ) (2 * m - 1), ← Real.rpow_add two_pos]
  exact congrArg ((2 : ℝ) ^ ·) (by field_simp [(pred_pos_of_two_le hp).ne']; ring)
private lemma IsARpApproxPrefix.xiSeq_div_sigma_rpow_le (hp : 2 ≤ p) {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    xiSeq m p s k / σ k ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      ((2 : ℝ) ^ (2 * m - 1) / σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
        ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
          (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
  have hpfx := pfx_iff h; have hm := hpfx.1; have hσ₀ := hpfx.2.1; have hp1 := pred_pos_of_two_le hp
  let q : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1); let r : ℝ := (2 : ℝ) / ((p : ℝ) - 1)
  have hσk_ge := h.sigma_ge_init (Nat.le_succ_of_le hk); have hσk_pos := lt_of_lt_of_le hσ₀ hσk_ge
  rw [h.xiSeq_eq_sum_Icc_extSigma (Nat.le_succ_of_le hk), Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj; have hj_pos := h.extSigma_pos (j := j) (by omega)
  have hj1_pos := h.extSigma_pos (j := j + 1) (by omega)
  have hj_mono := h.extSigma_mono (i := j) (j := j + 1) (by omega) (by omega)
  have hj1_le_k : extSigma σ₀ σ (j + 1) ≤ σ k := by
    simpa [extSigma_natCast] using h.extSigma_mono (j := (k : ℤ)) (by omega) (by omega)
  have hden : (σ₀ ^ q / (2 : ℝ) ^ (2 * m - 1)) * extSigma σ₀ σ (j + 1) ≤
      extSigma σ₀ σ j * σ k ^ q := by
    dsimp [q]; rw [rpow_split_one_add hp hσ₀, rpow_split_one_add hp hσk_pos,
      show σ₀ * σ₀ ^ r / (2 : ℝ) ^ (2 * m - 1) * extSigma σ₀ σ (j + 1) =
        (σ₀ / (2 : ℝ) ^ (2 * m - 1)) * (extSigma σ₀ σ (j + 1) * σ₀ ^ r) by ring]
    exact mul_le_mul (h.extSigma_ge_div_two_pow (by omega) (by omega))
      (mul_le_mul hj1_le_k (Real.rpow_le_rpow hσ₀.le hσk_ge (by positivity))
        (Real.rpow_nonneg hσ₀.le r) hσk_pos.le) (by positivity) hj_pos.le
  dsimp only [q] at hden ⊢; rw [div_div]
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hj_mono) (by positivity) hden).trans_eq (by
    field_simp [(Real.rpow_pos_of_pos hσ₀ q).ne', hj1_pos.ne',
      (by positivity : (2 : ℝ) ^ (2 * m - 1) ≠ 0)])
private lemma IsARpApproxPrefix.step_terms_div_sigma_two_le (hp : 2 ≤ p) {K : ℕ} (hL : 0 ≤ L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    (2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
        (kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ ((2 : ℝ) / ((p : ℝ) - 1))) +
          ((θ₂ * σ k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
              ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
            (‖s k‖ ^ (p + 1) / σ (k + 1) ^ ((2 : ℝ) / ((p : ℝ) - 1)))) ≤
      kappaThree p L_p σ₀ θ₂ * (σ (k + 1) - σ k) := by
  have hpfx := pfx_iff h; have hσ₀ := hpfx.2.1; have hθ₂ := lt_trans zero_lt_one hpfx.2.2.2.1
  have hp1 := pred_pos_of_two_le hp; let q := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  let r := (2 : ℝ) / ((p : ℝ) - 1); have hr_nn : 0 ≤ r := by positivity
  have hσk_ge := h.sigma_ge_init (Nat.le_succ_of_le hk); have hσk_pos := lt_of_lt_of_le hσ₀ hσk_ge
  have hσk1_ge := h.sigma_mono (Nat.le_succ k) (Nat.succ_le_succ hk)
  have hσk1_pos := lt_of_lt_of_le hσk_pos hσk1_ge; have hΔk_nn := sub_nonneg.mpr hσk1_ge
  have hs_eq : ‖s k‖ ^ (p + 1) = (σ (k + 1) - σ k) / σ k := by
    rw [(hpfx.2.2.2.2.2.2.2.2 k hk).2.1, add_sub_cancel_left, mul_div_cancel_left₀ _ hσk_pos.ne']
  have ht1 : ‖s k‖ ^ (p + 1) / σ (k + 1) ^ r ≤ (1 / σ₀ ^ q) * (σ (k + 1) - σ k) := by
    rw [hs_eq, div_div, one_div_mul_eq_div]; dsimp [q]; rw [rpow_split_one_add hp hσ₀]
    exact div_le_div_of_nonneg_left hΔk_nn (by positivity)
      (mul_le_mul hσk_ge (Real.rpow_le_rpow hσ₀.le (hσk_ge.trans hσk1_ge) hr_nn)
        (Real.rpow_nonneg hσ₀.le r) hσk_pos.le)
  have ht3 : ((θ₂ * σ k) ^ q / ((p - 1).factorial : ℝ) ^ q) * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ r) ≤
      (((θ₂ * σ₀) ^ q / ((p - 1).factorial : ℝ) ^ q) / σ₀ ^ q) * (σ (k + 1) - σ k) := by
    rw [Real.mul_rpow hθ₂.le hσk_pos.le, Real.mul_rpow hθ₂.le hσ₀.le, hs_eq,
      rpow_split_one_add hp hσk_pos, show (θ₂ ^ q * (σ k * σ k ^ r) / ((p - 1).factorial : ℝ) ^ q) *
        ((σ (k + 1) - σ k) / σ k / σ (k + 1) ^ r) = (θ₂ ^ q / ((p - 1).factorial : ℝ) ^ q) *
        (σ k ^ r / σ (k + 1) ^ r) * (σ (k + 1) - σ k) by
          field_simp [hσk_pos.ne', (Real.rpow_pos_of_pos hσk1_pos r).ne',
            (by positivity : ((p - 1).factorial : ℝ) ^ q ≠ 0)],
      show θ₂ ^ q * σ₀ ^ q / ((p - 1).factorial : ℝ) ^ q / σ₀ ^ q =
        θ₂ ^ q / ((p - 1).factorial : ℝ) ^ q by
          field_simp [(Real.rpow_pos_of_pos hσ₀ q).ne',
            (by positivity : ((p - 1).factorial : ℝ) ^ q ≠ 0)]]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one
      (Real.rpow_pos_of_pos hσk1_pos r)).mpr (Real.rpow_le_rpow hσk_pos.le hσk1_ge hr_nn))
      (by positivity)) hΔk_nn).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht1
    (kappaOne_nonneg p hL)) ht3) (by positivity : 0 ≤ (2 : ℝ) ^ r)).trans_eq ?_
  rw [kappaThree_def]; dsimp [q, r]; ring
/-- Lemma 3.2, Part 2 (`boundbetak`, `\label{crucialhesssecond}`, L579–581). -/
theorem IsARpApproxPrefix.trueNegCurv_next_rpow_div_sigma_two_le (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ (k + 1) ^ ((2 : ℝ) / ((p : ℝ) - 1)) ≤
      kappaThree p L_p σ₀ θ₂ * (σ (k + 1) - σ k) +
        kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) := by
  have hpfx := pfx_iff h; have hp1 := pred_pos_of_two_le hp; have hσ₀ := hpfx.2.1
  let q := ((p : ℝ) + 1) / ((p : ℝ) - 1); let r := (2 : ℝ) / ((p : ℝ) - 1)
  have hr_nn : 0 ≤ r := by positivity
  have hσk_ge := h.sigma_ge_init (Nat.le_succ_of_le hk)
  have haux := h.trueNegCurv_next_rpow_div_sigma_le_aux hp hf hlip hr_nn hk
  have ht2 : xiSeq m p s k / σ k ^ r ≤ ((2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q) *
      ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
        (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) := by
    rw [h.xiSeq_eq_sum_Icc_extSigma (Nat.le_succ_of_le hk), Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj; have hm := hpfx.1
    have hj_pos := h.extSigma_pos (j := j) (by omega)
    have hj_mono := h.extSigma_mono (i := j) (j := j + 1) (by omega) (by omega)
    have hden : σ₀ ^ q / (2 : ℝ) ^ (2 * m - 1) ≤ extSigma σ₀ σ j * σ k ^ r := by
      dsimp [q]; rw [rpow_split_one_add hp hσ₀, mul_div_right_comm]
      exact mul_le_mul (h.extSigma_ge_div_two_pow (by omega) (by omega))
        (Real.rpow_le_rpow hσ₀.le hσk_ge hr_nn) (Real.rpow_nonneg hσ₀.le r) hj_pos.le
    rw [div_div]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hj_mono) (by positivity) hden).trans_eq (by
      field_simp [(Real.rpow_pos_of_pos hσ₀ q).ne', (by positivity : (2 : ℝ) ^ (2 * m - 1) ≠ 0)])
  have hstep13 := h.step_terms_div_sigma_two_le hp hlip.1 hk
  have hstep2 : (2 : ℝ) ^ r * (kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ r)) ≤
      kappaFour p m L_p σ₀ κ_A κ_C * ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
        (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2
      (kappaTwo_nonneg p m L_p hpfx.2.2.2.2.1 (by linarith [hpfx.2.2.2.2.2.2.1])))
      (by positivity)).trans_eq (by
        rw [kappaFour_def, ← two_rpow_kappaFour_eq hp]; dsimp [q, r]; ring)
  dsimp [r] at hstep2; linarith
/-- Lemma 3.2, Part 1 (`boundbetak`, `\label{crucialhess}`, L575–577). -/
theorem IsARpApproxPrefix.trueNegCurv_next_div_sigma_rpow_le (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ (k + 1) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      kappaThree p L_p σ₀ θ₂ * ((σ (k + 1) - σ k) / σ (k + 1)) +
        kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
  have hpfx := pfx_iff h; have hp1 := pred_pos_of_two_le hp
  let q := ((p : ℝ) + 1) / ((p : ℝ) - 1); let r := (2 : ℝ) / ((p : ℝ) - 1)
  have hσk1_pos := h.sigma_pos (Nat.succ_le_succ hk)
  have haux := h.trueNegCurv_next_rpow_div_sigma_le_aux hp hf hlip (by positivity : 0 ≤ q) hk
  have hstep13 : (2 : ℝ) ^ r * (kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ q) +
      ((θ₂ * σ k) ^ q / ((p - 1).factorial : ℝ) ^ q) * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ q)) ≤
      kappaThree p L_p σ₀ θ₂ * ((σ (k + 1) - σ k) / σ (k + 1)) := by
    have hdiv := div_le_div_of_nonneg_right (h.step_terms_div_sigma_two_le hp hlip.1 hk) hσk1_pos.le
    refine (le_of_eq ?_).trans (hdiv.trans_eq (mul_div_assoc _ _ _))
    dsimp [q, r]; rw [rpow_split_one_add hp hσk1_pos]
    field_simp [hσk1_pos.ne', (Real.rpow_pos_of_pos hσk1_pos ((2 : ℝ) / ((p : ℝ) - 1))).ne',
      (by positivity : ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≠ 0)]
  have hstep2 : (2 : ℝ) ^ r * (kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ q)) ≤
      kappaFour p m L_p σ₀ κ_A κ_C * ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
        (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.xiSeq_div_sigma_rpow_le hp hk)
      (kappaTwo_nonneg p m L_p hpfx.2.2.2.2.1 (by linarith [hpfx.2.2.2.2.2.2.1])))
      (by positivity)).trans_eq (by
        rw [kappaFour_def, ← two_rpow_kappaFour_eq hp]; dsimp [q, r]; ring)
  dsimp [q, r] at haux hstep13 hstep2; linarith
theorem IsARpApproxTrajectory.trueNegCurv_next_rpow_div_sigma_le_aux (hp : 2 ≤ p)
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) / σ (k + 1) ^ α ≤
      (2 : ℝ) ^ ((2 : ℝ) / ((p : ℝ) - 1)) *
        (kappaOne p L_p * (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α) +
          kappaTwo p m L_p κ_A κ_C * (xiSeq m p s k / σ k ^ α) +
          ((θ₂ * σ k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
              ((p - 1).factorial : ℝ) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1))) *
            (‖s k‖ ^ (p + 1) / σ (k + 1) ^ α)) := by
  exact (h.isARpApproxPrefix k).trueNegCurv_next_rpow_div_sigma_le_aux hp hf hlip hα le_rfl
theorem IsARpApproxTrajectory.trueNegCurv_next_div_sigma_rpow_le (hp : 2 ≤ p)
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ (k + 1) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      kappaThree p L_p σ₀ θ₂ * ((σ (k + 1) - σ k) / σ (k + 1)) +
        kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
  exact (h.isARpApproxPrefix k).trueNegCurv_next_div_sigma_rpow_le hp hf hlip le_rfl
theorem IsARpApproxTrajectory.trueNegCurv_next_rpow_div_sigma_two_le (hp : 2 ≤ p)
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    trueNegCurv f (x (k + 1)) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ (k + 1) ^ ((2 : ℝ) / ((p : ℝ) - 1)) ≤
      kappaThree p L_p σ₀ θ₂ * (σ (k + 1) - σ k) +
        kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) := by
  exact (h.isARpApproxPrefix k).trueNegCurv_next_rpow_div_sigma_two_le hp hf hlip le_rfl

/-! ### Section 3: Step-Length Bound (Lemma 3.3, `skbound`, & Appendix A) -/
/-- Repaired step-length threshold constant $\eta$ in Lemma 3.3 (`\label{etadef}`, L636 &
Appendix A L1213), including the Lagrange root-bound factor $p + 1$ on $\kappa_E / \sigma_0$. -/
noncomputable def etaStep (p m : ℕ) (σ₀ κ_high κ_B κ_C κ_p : ℝ) : ℝ :=
  max (if h : 4 ≤ p then (Finset.Icc 3 (p - 1)).sup' ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      fun i ↦ (κ_high * ((p + 1).factorial : ℝ) / ((i.factorial : ℝ) * σ₀)) ^
        (1 / ((p - i + 1 : ℕ) : ℝ)) else 0)
    (if 3 ≤ p then ((p + 1 : ℕ) : ℝ) * kappaE m κ_B κ_C κ_p / σ₀ else 0)
theorem etaStep_def (p m : ℕ) (σ₀ κ_high κ_B κ_C κ_p : ℝ) : etaStep p m σ₀ κ_high κ_B κ_C κ_p =
    max (if h : 4 ≤ p then (Finset.Icc 3 (p - 1)).sup' ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        fun i ↦ (κ_high * ((p + 1).factorial : ℝ) / ((i.factorial : ℝ) * σ₀)) ^
          (1 / ((p - i + 1 : ℕ) : ℝ)) else 0)
      (if 3 ≤ p then ((p + 1 : ℕ) : ℝ) * kappaE m κ_B κ_C κ_p / σ₀ else 0) := by rfl
theorem etaStep_nonneg (p m : ℕ) {σ₀ κ_high : ℝ} (hσ₀ : 0 ≤ σ₀) (hhigh : 0 ≤ κ_high)
    (κ_B κ_C κ_p : ℝ) : 0 ≤ etaStep p m σ₀ κ_high κ_B κ_C κ_p := by
  rw [etaStep_def]; refine le_trans ?_ (le_max_left _ _); split_ifs with hp4
  · exact le_trans (by positivity) (Finset.le_sup'
      (fun i ↦ (κ_high * ((p + 1).factorial : ℝ) / ((i.factorial : ℝ) * σ₀)) ^
        (1 / ((p - i + 1 : ℕ) : ℝ))) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  · exact le_rfl
private lemma dotProduct_ofLp_self {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    s.ofLp ⬝ᵥ s.ofLp = ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, pow_two]
/-- Lemma 3.3, Part 1 (`skbound`, `\label{skboundneg}`, L631–638 & Appendix A L1197–1215). -/
theorem IsARpApproxPrefix.norm_step_le (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ‖s k‖ ≤ 2 * max (etaStep p m σ₀ κ_high κ_B κ_C κ_p)
      (max ((((p + 1).factorial : ℝ) * ‖fderiv ℝ f (x k)‖ / σ k) ^ (1 / (p : ℝ)))
        ((((p + 1).factorial : ℝ) * approxNegCurv f p (T k) (x k) / (2 * σ k)) ^
          (1 / ((p : ℝ) - 1)))) := by
  have hpfx := pfx_iff h; have hσ₀ := hpfx.2.1; have hB := hpfx.2.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hhigh : 0 ≤ κ_high := ((hasLowerBoundedIntermDerivs_iff f p κ_high).mp h4).1
  have hσk_ge := h.sigma_ge_init (Nat.le_succ_of_le hk); have hσk_pos := lt_of_lt_of_le hσ₀ hσk_ge
  let a : ℕ → ℝ := fun i ↦
    if i = 0 then 0 else if i = 1 then ‖fderiv ℝ f (x k)‖
    else if i = 2 then (1 / 2 : ℝ) * approxNegCurv f p (T k) (x k)
    else if i ≤ p - 1 then κ_high / (i.factorial : ℝ)
    else if i = p then (if 3 ≤ p then kappaE m κ_B κ_C κ_p / (p.factorial : ℝ) else 0)
    else σ k / ((p + 1).factorial : ℝ)
  have han_eq : a (p + 1) = σ k / ((p + 1).factorial : ℝ) := by
    dsimp only [a]
    rw [ite_eq_right (by omega : p + 1 ≠ 0), ite_eq_right (by omega : p + 1 ≠ 1),
      ite_eq_right (by omega : p + 1 ≠ 2), ite_eq_right (by omega : ¬ p + 1 ≤ p - 1),
      ite_eq_right (by omega : p + 1 ≠ p)]
  have han : 0 < a (p + 1) := by rw [han_eq]; positivity
  have hai_nn : ∀ i < p + 1, 0 ≤ a i := fun i hi ↦ by
    simp only [a]; split_ifs with h0 h1 h2 hip hp_eq hp3
    · exact le_rfl
    · exact norm_nonneg _
    · exact mul_nonneg (by positivity) (approxNegCurv_nonneg f p (T k) (x k))
    · positivity
    · exact div_nonneg (kappaE_nonneg m hB hC (hasBoundedPthDeriv_nonneg hp3 h5)) (by positivity)
    all_goals first | exact le_rfl | omega
  have hstep := (hpfx.2.2.2.2.2.2.2.2 k hk).2.2.1; rw [isARpStep_iff] at hstep; have hdec := hstep.1
  rw [regularizedModel_zero_right f (by omega) (T k) (σ k) (x k), regularizedModel_def,
    inexactTaylorPoly_def, highOrderTaylorPoly_def, add_sub_cancel_left] at hdec
  have hpoly_sum : a (p + 1) * ‖s k‖ ^ (p + 1) ≤ ∑ i ∈ Finset.range (p + 1), a i * ‖s k‖ ^ i := by
    rw [han_eq]
    have hg1 : -(1 / ((1 : ℕ).factorial : ℝ)) * iteratedDirectionalDeriv f 1 (x k) (s k) ≤
        a 1 * ‖s k‖ ^ 1 := by
      simp only [a, one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, div_one, neg_one_mul,
        iteratedDirectionalDeriv_one, pow_one]
      exact (neg_le_abs _).trans ((fderiv ℝ f (x k)).le_opNorm (s k))
    rcases eq_or_lt_of_le hp with rfl | hp3
    · have hB2 : -(1 / ((2 : ℕ).factorial : ℝ)) * T k (fun _ ↦ s k) ≤ a 2 * ‖s k‖ ^ 2 := by
        have harg : (fun _ : Fin 2 ↦ s k) = ![s k, s k] := by ext j; fin_cases j <;> rfl
        have hquad := Matrix.minEigenvalue_mul_dotProduct_le (twoTensorMatrix (T k)) (s k).ofLp
        rw [dotProduct_twoTensorMatrix_mulVec, dotProduct_ofLp_self] at hquad
        have hneg : -T k ![s k, s k] ≤ approxNegCurv f 2 (T k) (x k) * ‖s k‖ ^ 2 := by
          rw [approxNegCurv_two]; exact (by linarith : -T k ![s k, s k] ≤
            (-Matrix.minEigenvalue (twoTensorMatrix (T k))) * ‖s k‖ ^ 2).trans
            (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg _))
        simp only [a, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, harg]
        norm_num at hneg ⊢; linarith
      rw [show ∑ i ∈ Finset.Icc 1 (2 - 1), (1 / (i.factorial : ℝ)) *
          iteratedDirectionalDeriv f i (x k) (s k) =
          (1 / ((1 : ℕ).factorial : ℝ)) * iteratedDirectionalDeriv f 1 (x k) (s k) by simp] at hdec
      rw [show Finset.range 3 = {0, 1, 2} from rfl, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, show a 0 = 0 by simp [a]]; linarith
    · rw [show Finset.Icc 1 (p - 1) = insert 1 (insert 2 (Finset.Icc 3 (p - 1))) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hdec
      have hg2 : -(1 / ((2 : ℕ).factorial : ℝ)) * iteratedDirectionalDeriv f 2 (x k) (s k) ≤
          a 2 * ‖s k‖ ^ 2 := by
        have hquad := Matrix.minEigenvalue_mul_dotProduct_le (hessianMatrix f (x k)) (s k).ofLp
        rw [← fderiv_fderiv_eq_dotProduct_mulVec, dotProduct_ofLp_self] at hquad
        rw [iteratedDirectionalDeriv_def, show (fun _ : Fin 2 ↦ s k) = ![s k, s k] by
          ext j; fin_cases j <;> rfl, iteratedFDeriv_two_apply]
        have hneg : -fderiv ℝ (fderiv ℝ f) (x k) (s k) (s k) ≤
            approxNegCurv f p (T k) (x k) * ‖s k‖ ^ 2 := by
          rw [approxNegCurv_of_three_le hp3, trueNegCurv_def]
          exact (by linarith : -fderiv ℝ (fderiv ℝ f) (x k) (s k) (s k) ≤
            (-Matrix.minEigenvalue (hessianMatrix f (x k))) * ‖s k‖ ^ 2).trans
            (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg _))
        simp only [a, OfNat.ofNat_ne_zero, (by decide : 2 ≠ 1), ↓reduceIte]; norm_num; linarith
      have hmid : -(∑ i ∈ Finset.Icc 3 (p - 1),
          (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv f i (x k) (s k)) ≤
          ∑ i ∈ Finset.Icc 3 (p - 1), a i * ‖s k‖ ^ i := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        rw [show a i = κ_high / i.factorial by simp only [a]; split_ifs <;> first | rfl | omega,
          iteratedDirectionalDeriv_def, ← mul_neg]
        exact (mul_le_mul_of_nonneg_left
          (neg_iteratedFDeriv_le_of_hasLowerBoundedIntermDerivs h4 (x k) (s k) hi)
          (by positivity)).trans_eq (by ring)
      have hTp : -(1 / (p.factorial : ℝ)) * T k (fun _ ↦ s k) ≤ a p * ‖s k‖ ^ p := by
        have hTk_app : -T k (fun _ ↦ s k) ≤ ‖T k‖ * ‖s k‖ ^ p := (neg_le_abs _).trans (by
          rw [← Real.norm_eq_abs]; exact ((T k).le_opNorm _).trans_eq
            (by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
        rw [show a p = kappaE m κ_B κ_C κ_p / (p.factorial : ℝ) by
            simp only [a]; split_ifs <;> first | rfl | omega, neg_mul, ← mul_neg]
        exact (mul_le_mul_of_nonneg_left (hTk_app.trans (mul_le_mul_of_nonneg_right
          (h.norm_tensor_le_kappaE hp3 hf h5 hk) (pow_nonneg (norm_nonneg (s k)) p)))
          (by positivity)).trans_eq (by ring)
      rw [Finset.sum_range_succ, show Finset.range p =
          insert 0 (insert 1 (insert 2 (Finset.Icc 3 (p - 1)))) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        show a 0 = 0 by simp [a]]; linarith
  refine (Polynomial.le_lagrangeRootBound_of_le_sum (by omega : 1 ≤ p + 1) han hai_nn
    (norm_nonneg (s k)) hpoly_sum).trans
    ((Polynomial.lagrangeRootBound_le_iff (by omega : 1 ≤ p + 1)).mpr fun i hi ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [max_eq_left (div_nonneg (hai_nn i hi) han.le), han_eq]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [show a 0 = 0 by simp [a], zero_div,
      Real.zero_rpow (inv_ne_zero (by exact_mod_cast (by omega : p + 1 - 0 ≠ 0)))]
    exact (etaStep_nonneg p m hσ₀.le hhigh κ_B κ_C κ_p).trans (le_max_left _ _)
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [show a 1 = ‖fderiv ℝ f (x k)‖ by simp [a], show p + 1 - 1 = p by omega, ← one_div,
      show ‖fderiv ℝ f (x k)‖ / (σ k / ((p + 1).factorial : ℝ)) =
        ((p + 1).factorial : ℝ) * ‖fderiv ℝ f (x k)‖ / σ k by
        field_simp [hσk_pos.ne', (by positivity : ((p + 1).factorial : ℝ) ≠ 0)]]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rcases eq_or_ne i 2 with rfl | hi2
  · rw [show a 2 = (1 / 2 : ℝ) * approxNegCurv f p (T k) (x k) by simp [a],
      show ((p + 1 - 2 : ℕ) : ℝ)⁻¹ = 1 / ((p : ℝ) - 1) by
        rw [show p + 1 - 2 = p - 1 by omega, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        exact inv_eq_one_div _,
      show (1 / 2 : ℝ) * approxNegCurv f p (T k) (x k) / (σ k / ((p + 1).factorial : ℝ)) =
        ((p + 1).factorial : ℝ) * approxNegCurv f p (T k) (x k) / (2 * σ k) by
        field_simp [hσk_pos.ne', (by positivity : ((p + 1).factorial : ℝ) ≠ 0)]]
    exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases hip : i ≤ p - 1
  · have hp4 : 4 ≤ p := by omega
    rw [show a i = κ_high / (i.factorial : ℝ) by simp [a, hi0, hi1, hi2, hip],
      show p + 1 - i = p - i + 1 by omega, ← one_div]
    have hdiv_le : (κ_high / (i.factorial : ℝ)) / (σ k / ((p + 1).factorial : ℝ)) ≤
        κ_high * ((p + 1).factorial : ℝ) / ((i.factorial : ℝ) * σ₀) := by
      rw [show (κ_high / (i.factorial : ℝ)) / (σ k / ((p + 1).factorial : ℝ)) = κ_high *
          ((p + 1).factorial : ℝ) / ((i.factorial : ℝ) * σ k) by
        field_simp [hσk_pos.ne', (by positivity : (i.factorial : ℝ) ≠ 0),
          (by positivity : ((p + 1).factorial : ℝ) ≠ 0)]]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hσk_ge (by positivity))
    refine ((Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)).trans ?_).trans
      (le_max_left _ _)
    rw [etaStep_def]; refine le_trans ?_ (le_max_left _ _); simp only [hp4, ↓reduceDIte]
    exact Finset.le_sup' (fun j ↦ (κ_high * ((p + 1).factorial : ℝ) / ((j.factorial : ℝ) * σ₀)) ^
      (1 / ((p - j + 1 : ℕ) : ℝ))) (Finset.mem_Icc.mpr ⟨by omega, hip⟩)
  · obtain rfl : i = p := by omega
    have hp3 : 3 ≤ i := by omega
    have hκE_nn := kappaE_nonneg m hB hC (hasBoundedPthDeriv_nonneg hp3 h5)
    rw [show a i = kappaE m κ_B κ_C κ_p / (i.factorial : ℝ) by simp [a, hi0, hi1, hi2, hip, hp3],
      show i + 1 - i = 1 by omega, Nat.cast_one, inv_one, Real.rpow_one,
      show (kappaE m κ_B κ_C κ_p / (i.factorial : ℝ)) / (σ k / ((i + 1).factorial : ℝ)) =
        ((i + 1 : ℕ) : ℝ) * kappaE m κ_B κ_C κ_p / σ k by
        rw [Nat.factorial_succ]; push_cast; field_simp [hσk_pos.ne',
          (by positivity : (i.factorial : ℝ) ≠ 0), (by positivity : ((i : ℝ) + 1) ≠ 0)]]
    refine ((div_le_div_of_nonneg_left (by positivity) hσ₀ hσk_ge).trans ?_).trans (le_max_left _ _)
    rw [etaStep_def]; refine le_trans ?_ (le_max_right _ _); simp [hp3]
/-- Lemma 3.3, Part 2 (`\label{skboundizycase}`, L641 & Appendix A L1216–1233), implication form. -/
theorem IsARpApproxPrefix.step_pow_le_of_le_two_mul {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K)
    {η : ℝ} (hs : ‖s k‖ ≤ 2 * η) :
    ‖s k‖ ^ (p + 1) ≤ (1 + (2 * η) ^ (p + 1)) * ((σ (k + 1) - σ k) / σ (k + 1)) := by
  have hpfx := pfx_iff h; have hσk_pos := h.sigma_pos (Nat.le_succ_of_le hk)
  have hσk1_pos := h.sigma_pos (Nat.succ_le_succ hk); have hup := (hpfx.2.2.2.2.2.2.2.2 k hk).2.1
  have := pow_le_pow_left₀ (norm_nonneg _) hs (p + 1); rw [mul_div_assoc', le_div_iff₀ hσk1_pos]
  exact (mul_le_mul_of_nonneg_left (by nlinarith : σ (k + 1) ≤ σ k * (1 + (2 * η) ^ (p + 1)))
    (pow_nonneg (norm_nonneg _) _)).trans_eq (by rw [hup]; ring)
/-- Lemma 3.3, Part 2 (`\label{skboundizycase}`, L641), indicator form with `etaStep`. -/
theorem IsARpApproxPrefix.step_pow_mul_ind_le {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    (κ_high κ_p : ℝ) {k : ℕ} (hk : k ≤ K) :
    ‖s k‖ ^ (p + 1) * (if ‖s k‖ ≤ 2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p then (1 : ℝ) else 0) ≤
      (1 + (2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p) ^ (p + 1)) * ((σ (k + 1) - σ k) / σ (k + 1)) *
        (if ‖s k‖ ≤ 2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p then (1 : ℝ) else 0) := by
  split_ifs with hs; · simpa using h.step_pow_le_of_le_two_mul hk hs
  simp
theorem IsARpApproxTrajectory.norm_step_le (hp : 2 ≤ p) (hf : ContDiff ℝ p f)
    (h4 : HasLowerBoundedIntermDerivs f p κ_high) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ‖s k‖ ≤ 2 * max (etaStep p m σ₀ κ_high κ_B κ_C κ_p)
      (max ((((p + 1).factorial : ℝ) * ‖fderiv ℝ f (x k)‖ / σ k) ^ (1 / (p : ℝ)))
        ((((p + 1).factorial : ℝ) * approxNegCurv f p (T k) (x k) / (2 * σ k)) ^
          (1 / ((p : ℝ) - 1)))) := by
  exact (h.isARpApproxPrefix k).norm_step_le hp hf h4 h5 le_rfl
theorem IsARpApproxTrajectory.step_pow_le_of_le_two_mul
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ)
    {η : ℝ} (hs : ‖s k‖ ≤ 2 * η) :
    ‖s k‖ ^ (p + 1) ≤ (1 + (2 * η) ^ (p + 1)) * ((σ (k + 1) - σ k) / σ (k + 1)) := by
  exact (h.isARpApproxPrefix k).step_pow_le_of_le_two_mul le_rfl hs
theorem IsARpApproxTrajectory.step_pow_mul_ind_le
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (κ_high κ_p : ℝ) (k : ℕ) :
    ‖s k‖ ^ (p + 1) * (if ‖s k‖ ≤ 2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p then (1 : ℝ) else 0) ≤
      (1 + (2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p) ^ (p + 1)) * ((σ (k + 1) - σ k) / σ (k + 1)) *
        (if ‖s k‖ ≤ 2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p then (1 : ℝ) else 0) := by
  exact (h.isARpApproxPrefix k).step_pow_mul_ind_le κ_high κ_p le_rfl

/-! ### Section 4: Approximate Negative Curvature Bounds (Lemma 3.4, `chiklemma`) -/
private lemma approxNegCurv_two_cubed_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    approxNegCurv f 2 B x ^ 3 ≤ 4 * ‖B - iteratedFDeriv ℝ 2 f x‖ ^ 3 + 4 * trueNegCurv f x ^ 3 := by
  have hle : approxNegCurv f 2 B x ≤ ‖B - iteratedFDeriv ℝ 2 f x‖ + trueNegCurv f x := by
    rw [approxNegCurv_two]; refine max_le (add_nonneg (norm_nonneg _) (trueNegCurv_nonneg f x)) ?_
    rcases eq_zero_or_neZero n with rfl | _
    · rw [minEigenvalue_fin_zero_sc, neg_zero]; have := trueNegCurv_nonneg f x; positivity
    · rw [trueNegCurv_def]; exact (neg_minEigenvalue_twoTensorMatrix_le f B x).trans
        (add_le_add_right (le_max_right 0 _) _)
  have hpow := pow_le_pow_left₀ (approxNegCurv_nonneg f 2 B x) hle 3
  nlinarith [sq_nonneg (‖B - iteratedFDeriv ℝ 2 f x‖ - trueNegCurv f x),
    mul_nonneg (add_nonneg (norm_nonneg (B - iteratedFDeriv ℝ 2 f x)) (trueNegCurv_nonneg f x))
      (sq_nonneg (‖B - iteratedFDeriv ℝ 2 f x‖ - trueNegCurv f x))]
/-- Lemma 3.4 at `k = 0` (`chiklemma`, `\label{xikzero}`, L659–661; Assumptions 4–5 unused). -/
theorem IsARpApproxPrefix.approxNegCurv_zero_rpow_div_sigma_le (hp : 2 ≤ p) {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) :
    approxNegCurv f p (T 0) (x 0) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ 0 ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      4 * (trueNegCurv f (x 0) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
          σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) +
        if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) := by
  have hpfx := pfx_iff h; have hσ₀ := hpfx.2.1; have hA := hpfx.2.2.2.2.1; rw [hpfx.2.2.2.2.2.2.2.1]
  rcases eq_or_lt_of_le hp with rfl | hp3
  · simp only [↓reduceIte, show (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) by norm_num,
      Real.rpow_ofNat]
    have h0_step := ((isTensorApproxStep_of_mod_eq_zero (Nat.zero_mod m)).mp
      (hpfx.2.2.2.2.2.2.2.2 0 (Nat.zero_le K)).2.2.2).trans (min_le_left _ _)
    have hsum_m : ∑ i ∈ Finset.Icc 1 m, extStepNorm s (((0 : ℕ) : ℤ) - (i : ℤ)) = (m : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ extStepNorm_of_neg s
        (by have := Finset.mem_Icc.mp hi; omega), Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hnorm0 : ‖T 0 - iteratedFDeriv ℝ 2 f (x 0)‖ ≤ (m : ℝ) * κ_A := by
      rw [hsum_m] at h0_step; linarith
    have hcub := (approxNegCurv_two_cubed_le f (T 0) (x 0)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hnorm0 3).trans_eq (mul_pow _ _ 3)) (by norm_num)) _)
    exact (div_le_div_of_nonneg_right hcub (by positivity)).trans_eq (by ring)
  · rw [ite_eq_right (by omega : p ≠ 2), add_zero, approxNegCurv_of_three_le hp3]
    have := trueNegCurv_nonneg f (x 0)
    linarith [show 0 ≤ trueNegCurv f (x 0) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) by positivity]
/-- Lemma 3.4 for `1 ≤ k` (`chiklemma`, `\label{xikbound}`, L653–657). -/
theorem IsARpApproxPrefix.approxNegCurv_rpow_div_sigma_le (hp : 2 ≤ p) {K : ℕ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ K) :
    approxNegCurv f p (T k) (x k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ k ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      (if p = 2 then (2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3 else 0) *
          (∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1)) +
        4 * kappaThree p L_p σ₀ θ₂ * ((σ k - σ (k - 1)) / σ k) +
        4 * kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ)) ((k : ℤ) - 2),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
  have hpfx := pfx_iff h; have hσk_pos := h.sigma_pos (Nat.le_succ_of_le hk)
  have hβk : trueNegCurv f (x k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ k ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      kappaThree p L_p σ₀ θ₂ * ((σ k - σ (k - 1)) / σ k) +
        kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ)) ((k : ℤ) - 2),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
    simpa [Nat.sub_add_cancel hk1,
      show ((k - 1 : ℕ) : ℤ) - 2 * (m : ℤ) + 1 = (k : ℤ) - 2 * (m : ℤ) by omega,
      show ((k - 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 2 by omega] using
      h.trueNegCurv_next_div_sigma_rpow_le hp hf hlip (k := k - 1) (by omega)
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have h3_eq : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) := by norm_num
    have hxi_div := h.xiSeq_div_sigma_rpow_le (le_rfl : 2 ≤ 2) hk
    rw [h3_eq, Real.rpow_ofNat, Real.rpow_ofNat] at hxi_div
    simp only [↓reduceIte, h3_eq, Real.rpow_ofNat] at hβk ⊢
    have hcub := div_le_div_of_nonneg_right (approxNegCurv_two_cubed_le f (T k) (x k))
      (by positivity : 0 ≤ σ k ^ 3); rw [add_div, mul_div_assoc, mul_div_assoc] at hcub
    have hpow2 : (4 : ℝ) * (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (2 * m + 1) := by
      have hm := hpfx.1; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add,
        show 2 + (2 * m - 1) = 2 * m + 1 by omega]
    have hκD_nn := kappaD_nonneg 2 m L_p hpfx.2.2.2.2.1 (zero_le_one.trans hpfx.2.2.2.2.2.2.1)
    have herr1 : 4 * (‖T k - iteratedFDeriv ℝ 2 f (x k)‖ ^ 3 / σ k ^ 3) ≤
        (4 * kappaD 2 m L_p κ_A κ_C) * (xiSeq m 2 s k / σ k ^ 3) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (h.norm_tensor_sub_pow_le_xiSeq hf hlip hk) (by positivity))
        (by norm_num)).trans_eq (by ring)
    have herr : 4 * (‖T k - iteratedFDeriv ℝ 2 f (x k)‖ ^ 3 / σ k ^ 3) ≤
        ((2 : ℝ) ^ (2 * m + 1) * kappaD 2 m L_p κ_A κ_C / σ₀ ^ 3) *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) :=
      (herr1.trans (mul_le_mul_of_nonneg_left hxi_div
        (by positivity : 0 ≤ 4 * kappaD 2 m L_p κ_A κ_C))).trans_eq (by rw [← hpow2]; ring)
    linarith [mul_le_mul_of_nonneg_left hβk (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [ite_eq_right (by omega : p ≠ 2), zero_mul, zero_add, approxNegCurv_of_three_le hp3]
    have := trueNegCurv_nonneg f (x k)
    linarith [hβk, show 0 ≤ trueNegCurv f (x k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ k ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) by positivity]
theorem IsARpApproxTrajectory.approxNegCurv_zero_rpow_div_sigma_le (hp : 2 ≤ p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) :
    approxNegCurv f p (T 0) (x 0) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ 0 ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      4 * (trueNegCurv f (x 0) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
          σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) +
        if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) := by
  exact (h.isARpApproxPrefix 0).approxNegCurv_zero_rpow_div_sigma_le hp
theorem IsARpApproxTrajectory.approxNegCurv_rpow_div_sigma_le (hp : 2 ≤ p) (hf : ContDiff ℝ p f)
    (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {k : ℕ} (hk1 : 1 ≤ k) :
    approxNegCurv f p (T k) (x k) ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ k ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      (if p = 2 then (2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3 else 0) *
          (∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ) + 1) ((k : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1)) +
        4 * kappaThree p L_p σ₀ θ₂ * ((σ k - σ (k - 1)) / σ k) +
        4 * kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ)) ((k : ℤ) - 2),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) := by
  exact (h.isARpApproxPrefix k).approxNegCurv_rpow_div_sigma_le hp hf hlip hk1 le_rfl
/-! ### Section 5: Discrete Logarithmic Telescoping Bound (Lemma 3.5, `ajsum`) -/
/-- Specialization of Lemma 3.5 to `extSigma σ₀ σ` on `[a, b]` with `a ≤ b ≤ K + 1`. -/
theorem IsARpApproxPrefix.sum_extSigma_sub_div_le_log {K : ℕ}
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {a b : ℤ} (hab : a ≤ b) (hb : b ≤ (K : ℤ) + 1) :
    ∑ j ∈ Finset.Icc (a + 1) b, (extSigma σ₀ σ j - extSigma σ₀ σ (j - 1)) / extSigma σ₀ σ j ≤
      Real.log (extSigma σ₀ σ b) - Real.log (extSigma σ₀ σ a) := by
  exact Optimization.sum_Icc_int_sub_div_le_log_of_le hab (extSigma σ₀ σ) fun j hj ↦
    h.extSigma_pos (by have := Finset.mem_Icc.mp hj; omega)
theorem IsARpApproxTrajectory.sum_extSigma_sub_div_le_log
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (extSigma σ₀ σ j - extSigma σ₀ σ (j - 1)) / extSigma σ₀ σ j ≤
      Real.log (extSigma σ₀ σ b) - Real.log (extSigma σ₀ σ a) := by
  exact (h.isARpApproxPrefix b.toNat).sum_extSigma_sub_div_le_log hab (by omega)
end TrajectoryBounds
/-- Lemma 3.5 (`ajsum`, `\label{logsumbound}`, L687–697): for `0 < a j` on `[m, n]` (`m < n`),
`∑_{j = m + 1}^n (a j - a (j - 1)) / a j ≤ log (a n) - log (a m)`. -/
theorem sum_sub_div_le_log {m n : ℤ} (hmn : m < n) (a : ℤ → ℝ)
    (ha_pos : ∀ j ∈ Finset.Icc m n, 0 < a j) :
    ∑ j ∈ Finset.Icc (m + 1) n, (a j - a (j - 1)) / a j ≤ Real.log (a n) - Real.log (a m) := by
  exact Optimization.sum_Icc_int_sub_div_le_log hmn a ha_pos
end Papers.arxiv_2509_07580
