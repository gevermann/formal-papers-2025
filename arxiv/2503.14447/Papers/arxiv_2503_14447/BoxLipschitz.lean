module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.ScoreJacobian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Compact-Box Polynomial-Logarithmic Lipschitz Bounds for the Log-Logistic Score Jacobian

This module builds a composable `LogLip` algebra of functions on `(0, ∞)` with polynomial
`1 + |log x|` growth and Lipschitz parameter dependence on compact convex boxes in `(0, ∞)²`,
establishing uniform integrable envelopes for the log-logistic density power, log-likelihood, and
raw score Jacobian `llRawScoreDerivMat`.

## Main declarations

- **Compact-box uniform & Lipschitz bounds**: `rawScoreDerivMat_box_lip`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 205–215): local $L^1$ Lipschitz regularity of the log-logistic DPD criterion and score
  Jacobian underpinning MDPDE consistency and asymptotic normality.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

/-! ### 4. Local compact-ball envelopes and exact population Jacobian `-J_τ(θ₀)` -/

private structure LogLip (B : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (k : ℕ) where
  cM : ℝ
  cL : ℝ
  hcM : 0 ≤ cM
  hcL : 0 ≤ cL
  bound : ∀ x > 0, ∀ θ ∈ B, |g θ x| ≤ cM * (1 + |Real.log x|) ^ k
  lip : ∀ x > 0, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
    |g θ₁ x - g θ₂ x| ≤ cL * (1 + |Real.log x|) ^ (k + 1) * dist θ₁ θ₂

private def LogLip.lift {B g k k'} (h : LogLip B g k) (hk : k ≤ k') : LogLip B g k' where
  cM := h.cM; cL := h.cL; hcM := h.hcM; hcL := h.hcL
  bound x hx θ hθ := (h.bound x hx θ hθ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log x)]) hk) h.hcM)
  lip x hx θ₁ h₁ θ₂ h₂ := (h.lip x hx θ₁ h₁ θ₂ h₂).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log x)])
      (Nat.add_le_add_right hk 1)) h.hcL) dist_nonneg)

private def LogLip.const (B : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    LogLip B (fun _ _ ↦ c) 0 where
  cM := |c|; cL := 0; hcM := abs_nonneg c; hcL := le_rfl
  bound _ _ _ _ := by simp
  lip _ _ _ _ _ _ := by simp

private def LogLip.add {B g₁ g₂ k} (h₁ : LogLip B g₁ k) (h₂ : LogLip B g₂ k) :
    LogLip B (fun θ x ↦ g₁ θ x + g₂ θ x) k where
  cM := h₁.cM + h₂.cM; cL := h₁.cL + h₂.cL
  hcM := add_nonneg h₁.hcM h₂.hcM; hcL := add_nonneg h₁.hcL h₂.hcL
  bound x hx θ hθ := (abs_add_le _ _).trans <| by linarith [h₁.bound x hx θ hθ, h₂.bound x hx θ hθ]
  lip x hx θ₁ h₁' θ₂ h₂' := by
    have h := (abs_add_le (g₁ θ₁ x - g₁ θ₂ x) (g₂ θ₁ x - g₂ θ₂ x)).trans
      (add_le_add (h₁.lip x hx θ₁ h₁' θ₂ h₂') (h₂.lip x hx θ₁ h₁' θ₂ h₂'))
    simpa [add_sub_add_comm, add_mul] using h

private def LogLip.neg {B g k} (h : LogLip B g k) : LogLip B (fun θ x ↦ -g θ x) k where
  cM := h.cM; cL := h.cL; hcM := h.hcM; hcL := h.hcL
  bound x hx θ hθ := by simpa [abs_neg] using h.bound x hx θ hθ
  lip x hx θ₁ h₁ θ₂ h₂ := by
    rw [show -g θ₁ x - -g θ₂ x = -(g θ₁ x - g θ₂ x) by ring, abs_neg]; exact h.lip x hx θ₁ h₁ θ₂ h₂

private def LogLip.sub {B g₁ g₂ k} (h₁ : LogLip B g₁ k) (h₂ : LogLip B g₂ k) :
    LogLip B (fun θ x ↦ g₁ θ x - g₂ θ x) k := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

private def LogLip.mul {B g₁ g₂ k₁ k₂} (h₁ : LogLip B g₁ k₁) (h₂ : LogLip B g₂ k₂) :
    LogLip B (fun θ x ↦ g₁ θ x * g₂ θ x) (k₁ + k₂) where
  cM := h₁.cM * h₂.cM; cL := h₁.cM * h₂.cL + h₁.cL * h₂.cM
  hcM := mul_nonneg h₁.hcM h₂.hcM
  hcL := add_nonneg (mul_nonneg h₁.hcM h₂.hcL) (mul_nonneg h₁.hcL h₂.hcM)
  bound x hx θ hθ := by
    have := h₁.hcM; rw [abs_mul, pow_add]
    calc |g₁ θ x| * |g₂ θ x|
        ≤ (h₁.cM * (1 + |Real.log x|) ^ k₁) * (h₂.cM * (1 + |Real.log x|) ^ k₂) :=
          mul_le_mul (h₁.bound x hx θ hθ) (h₂.bound x hx θ hθ) (abs_nonneg _) (by positivity)
      _ = h₁.cM * h₂.cM * ((1 + |Real.log x|) ^ k₁ * (1 + |Real.log x|) ^ k₂) := by ring
  lip x hx θ₁ hθ₁ θ₂ hθ₂ := by
    set A : ℝ := 1 + |Real.log x|
    have hcM1 := h₁.hcM; have hcL1 := h₁.hcL
    have hsplit : g₁ θ₁ x * g₂ θ₁ x - g₁ θ₂ x * g₂ θ₂ x =
        g₁ θ₁ x * (g₂ θ₁ x - g₂ θ₂ x) + (g₁ θ₁ x - g₁ θ₂ x) * g₂ θ₂ x := by ring
    rw [hsplit]
    have t1 : |g₁ θ₁ x * (g₂ θ₁ x - g₂ θ₂ x)| ≤ h₁.cM * h₂.cL * A ^ (k₁ + k₂ + 1) * dist θ₁ θ₂ := by
      rw [abs_mul]
      calc |g₁ θ₁ x| * |g₂ θ₁ x - g₂ θ₂ x|
          ≤ (h₁.cM * A ^ k₁) * (h₂.cL * A ^ (k₂ + 1) * dist θ₁ θ₂) :=
            mul_le_mul (h₁.bound x hx θ₁ hθ₁) (h₂.lip x hx θ₁ hθ₁ θ₂ hθ₂) (abs_nonneg _)
              (by positivity)
        _ = h₁.cM * h₂.cL * A ^ (k₁ + k₂ + 1) * dist θ₁ θ₂ := by
            rw [show k₁ + k₂ + 1 = k₁ + (k₂ + 1) by omega, pow_add]; ring
    have t2 : |(g₁ θ₁ x - g₁ θ₂ x) * g₂ θ₂ x| ≤ h₁.cL * h₂.cM * A ^ (k₁ + k₂ + 1) * dist θ₁ θ₂ := by
      rw [abs_mul]
      calc |g₁ θ₁ x - g₁ θ₂ x| * |g₂ θ₂ x|
          ≤ (h₁.cL * A ^ (k₁ + 1) * dist θ₁ θ₂) * (h₂.cM * A ^ k₂) :=
            mul_le_mul (h₁.lip x hx θ₁ hθ₁ θ₂ hθ₂) (h₂.bound x hx θ₂ hθ₂) (abs_nonneg _)
              (by positivity)
        _ = h₁.cL * h₂.cM * A ^ (k₁ + k₂ + 1) * dist θ₁ θ₂ := by
            rw [show k₁ + k₂ + 1 = (k₁ + 1) + k₂ by omega, pow_add]; ring
    linarith [abs_add_le (g₁ θ₁ x * (g₂ θ₁ x - g₂ θ₂ x)) ((g₁ θ₁ x - g₁ θ₂ x) * g₂ θ₂ x)]

private def LogLip.congr {B g₁ g₂ k} (h : LogLip B g₁ k) (heq : ∀ x > 0, ∀ θ ∈ B, g₁ θ x = g₂ θ x) :
    LogLip B g₂ k where
  cM := h.cM; cL := h.cL; hcM := h.hcM; hcL := h.hcL
  bound x hx θ hθ := by rw [← heq x hx θ hθ]; exact h.bound x hx θ hθ
  lip x hx θ₁ h₁ θ₂ h₂ := by
    rw [← heq x hx θ₁ h₁, ← heq x hx θ₂ h₂]; exact h.lip x hx θ₁ h₁ θ₂ h₂

private lemma abs_sigmoid_sub_le (y₁ y₂ : ℝ) : |Real.sigmoid y₁ - Real.sigmoid y₂| ≤ |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sigmoid) (C := 1) (fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt)
    (fun y _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sigmoid_nonneg y)
        (sub_nonneg.mpr (Real.sigmoid_le_one y)))]
      nlinarith [Real.sigmoid_nonneg y, Real.sigmoid_le_one y]) (Set.mem_univ y₂) (Set.mem_univ y₁)

private lemma abs_log_sub_le_inv_mul {a₁ x y : ℝ} (ha₁ : 0 < a₁) (hx : a₁ ≤ x) (hy : a₁ ≤ y) :
    |Real.log x - Real.log y| ≤ a₁⁻¹ * |x - y| := by
  simpa [Real.norm_eq_abs] using (convex_Ici a₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (C := a₁⁻¹)
    (fun z hz ↦ (Real.hasDerivAt_log (ha₁.trans_le hz).ne').hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha₁.trans_le hz).le)]; exact inv_anti₀ ha₁ hz) hy hx

/-- Uniform polynomial-logarithmic envelope and Lipschitz bounds on a compact convex box for
the log-logistic density, score, and raw score Jacobian `llRawScoreDerivMat`. -/
theorem rawScoreDerivMat_box_lip {B : Set (EuclideanSpace ℝ (Fin 2))}
    {a₁ a₂ b₁ b₂ τ : ℝ} (ha₁ : 0 < a₁) (ha12 : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb12 : b₁ ≤ b₂)
    (hτ : 0 ≤ τ) (hconv : Convex ℝ B)
    (hbox : ∀ θ ∈ B, a₁ ≤ θ 0 ∧ θ 0 ≤ a₂ ∧ b₁ ≤ θ 1 ∧ θ 1 ≤ b₂) :
    let C₁ : ℝ := b₂ / min 1 a₁ ^ b₂; let C₂ : ℝ := b₂ * max 1 a₂ ^ b₂
    let Mf : ℝ → ℝ := fun x ↦ C₁ ^ τ * x ^ (τ * min 0 (b₁ - 1)) + C₂ ^ τ
    ∃ C_u ≥ 0, ∃ C_raw ≥ 0,
      (∀ x > 0, ∀ θ ∈ B,
        TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ≤
          (if x ≤ 1 then C₁ * x ^ (b₁ - 1) else C₂ * x ^ (-b₁ - 1)) ∧
        (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ ≤ Mf x ∧
        |logPdfDerivAlpha (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|) ∧
        |logPdfDerivBeta (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|)) ∧
      (∀ x > 0, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
        |Real.log (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) -
          Real.log (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x)| ≤
            2 * C_u * (1 + |Real.log x|) * dist θ₁ θ₂ ∧
        |(TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ -
          (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ| ≤
            2 * τ * C_u * (1 + |Real.log x|) * Mf x * dist θ₁ θ₂) ∧
      (∀ x > 0, ∀ i j : Fin 2,
        (∀ θ ∈ B, |llRawScoreDerivMat τ (θ 0) (θ 1) x i j| ≤
          C_raw * (1 + |Real.log x|) ^ 3 * Mf x) ∧
        (∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
          |llRawScoreDerivMat τ (θ₁ 0) (θ₁ 1) x i j -
            llRawScoreDerivMat τ (θ₂ 0) (θ₂ 1) x i j| ≤
              C_raw * (1 + |Real.log x|) ^ 3 * Mf x * dist θ₁ θ₂)) := by
  intro C₁ C₂ Mf
  have ha₂ := ha₁.trans_le ha12; have hb₂ := hb₁.trans_le hb12
  have hC₁ : 0 < C₁ := div_pos hb₂ (Real.rpow_pos_of_pos (lt_min one_pos ha₁) b₂)
  have hC₂ : 0 < C₂ := mul_pos hb₂ (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) b₂)
  have hMf_nn : ∀ x > 0, 0 ≤ Mf x := fun x hx ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hx.le _))
      (Real.rpow_nonneg hC₂.le _)
  have hpdf_bd : ∀ x > 0, ∀ θ ∈ B, TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ≤
      (if x ≤ 1 then C₁ * x ^ (b₁ - 1) else C₂ * x ^ (-b₁ - 1)) := fun x hx θ hθ ↦ by
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hbox θ hθ
    have hα := ha₁.trans_le h0l; have hβ := hb₁.trans_le h1l
    split_ifs with hx1
    · have hpowα : min 1 a₁ ^ b₂ ≤ θ 0 ^ θ 1 :=
        (Real.rpow_le_rpow_of_exponent_ge (lt_min one_pos ha₁) (min_le_left _ _) h1u).trans
          (Real.rpow_le_rpow (lt_min one_pos ha₁).le ((min_le_right _ _).trans h0l) hβ.le)
      exact (logLogisticPDFReal_le_near_zero hα hβ hx).trans (mul_le_mul
        (div_le_div₀ hb₂.le h1u (Real.rpow_pos_of_pos (lt_min one_pos ha₁) b₂) hpowα)
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)) (Real.rpow_nonneg hx.le _) hC₁.le)
    · have hpowα : θ 0 ^ θ 1 ≤ max 1 a₂ ^ b₂ :=
        (Real.rpow_le_rpow hα.le (h0u.trans (le_max_right _ _)) hβ.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) h1u)
      exact (logLogisticPDFReal_le_near_top hα hβ hx).trans (mul_le_mul
        (mul_le_mul h1u hpowα (Real.rpow_pos_of_pos hα _).le hb₂.le)
        (Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le (by linarith))
        (Real.rpow_nonneg hx.le _) hC₂.le)
  have hfτ_bd : ∀ x > 0, ∀ θ ∈ B,
      (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ ≤ Mf x := fun x hx θ hθ ↦ by
    have h1 := Real.rpow_le_rpow (TauCeti.Probability.logLogisticPDFReal_nonneg _ _ _)
      (hpdf_bd x hx θ hθ) hτ
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [ite_eq_left hx1, Real.mul_rpow hC₁.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        mul_comm (b₁ - 1) τ] at h1
      have h2 := Real.rpow_le_rpow_of_exponent_ge hx hx1
        (mul_le_mul_of_nonneg_left (min_le_right 0 (b₁ - 1)) hτ)
      linarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hC₁.le τ), Real.rpow_nonneg hC₂.le τ]
    · rw [ite_eq_right hx1.not_ge, Real.mul_rpow hC₂.le (Real.rpow_nonneg hx.le _),
        ← Real.rpow_mul hx.le] at h1
      have h2 : x ^ ((-b₁ - 1) * τ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by nlinarith)
      have h3 : C₂ ^ τ * x ^ ((-b₁ - 1) * τ) ≤ C₂ ^ τ := by
        simpa using mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hC₂.le _)
      linarith [mul_nonneg (Real.rpow_nonneg hC₁.le τ)
        (Real.rpow_nonneg hx.le (τ * min 0 (b₁ - 1)))]
  have hdist : ∀ (i : Fin 2) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)), |θ₁ i - θ₂ i| ≤ dist θ₁ θ₂ :=
    fun i θ₁ θ₂ ↦ by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) i
  have hinv_lip : ∀ {c : ℝ} (hc : 0 < c) {i : Fin 2}, (∀ θ ∈ B, c ≤ θ i) →
      LogLip B (fun θ _ ↦ (θ i)⁻¹) 0 := by
    intro c hc i hge
    refine ⟨c⁻¹, (c ^ 2)⁻¹, by positivity, by positivity, ?_, ?_⟩
    · intro x _ θ hθ
      rw [pow_zero, mul_one, abs_of_pos (inv_pos_of_pos (hc.trans_le (hge θ hθ)))]
      exact inv_anti₀ hc (hge θ hθ)
    · intro x _ θ₁ h₁ θ₂ h₂
      have hx₁ := hc.trans_le (hge θ₁ h₁); have hx₂ := hc.trans_le (hge θ₂ h₂)
      rw [inv_sub_inv hx₁.ne' hx₂.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hx₁ hx₂),
        div_eq_mul_inv, pow_one]
      have hsq : c ^ 2 ≤ θ₁ i * θ₂ i := by
        rw [sq]; exact mul_le_mul (hge θ₁ h₁) (hge θ₂ h₂) hc.le hx₁.le
      have hA : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
      have hstep : (θ₁ i * θ₂ i)⁻¹ * |θ₁ i - θ₂ i| ≤ (c ^ 2)⁻¹ * dist θ₁ θ₂ :=
        mul_le_mul (inv_anti₀ (sq_pos_of_pos hc) hsq) (hdist i θ₁ θ₂) (abs_nonneg _)
          (by positivity)
      calc |θ₁ i - θ₂ i| * (θ₁ i * θ₂ i)⁻¹
          = (θ₁ i * θ₂ i)⁻¹ * |θ₁ i - θ₂ i| := mul_comm _ _
        _ ≤ (c ^ 2)⁻¹ * dist θ₁ θ₂ := hstep
        _ ≤ (c ^ 2)⁻¹ * (1 + |Real.log x|) * dist θ₁ θ₂ := by
            nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ (c ^ 2)⁻¹ by positivity),
              dist_nonneg (x := θ₁) (y := θ₂)]
  let ll_b : LogLip B (fun θ _ ↦ θ 1) 0 :=
    ⟨b₂, 1, hb₂.le, zero_le_one,
      fun _ _ θ hθ ↦ by simpa [abs_of_pos (hb₁.trans_le (hbox θ hθ).2.2.1)] using (hbox θ hθ).2.2.2,
      fun x _ θ₁ _ θ₂ _ ↦ by
        have hA : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
        simpa [pow_one] using (hdist 1 θ₁ θ₂).trans (le_mul_of_one_le_left dist_nonneg hA)⟩
  let ll_inva := hinv_lip ha₁ (fun θ hθ ↦ (hbox θ hθ).1)
  let ll_invb := hinv_lip hb₁ (fun θ hθ ↦ (hbox θ hθ).2.2.1)
  let C_log : ℝ := 1 + max |Real.log a₁| |Real.log a₂|
  let ll_L : LogLip B (fun θ x ↦ Real.log (x / θ 0)) 1 :=
    ⟨C_log, a₁⁻¹, by positivity, by positivity,
      fun x hx θ hθ ↦ by
        have hα := ha₁.trans_le (hbox θ hθ).1
        have hlogα : |Real.log (θ 0)| ≤ max |Real.log a₁| |Real.log a₂| := abs_le.mpr
          ⟨by linarith [Real.log_le_log ha₁ (hbox θ hθ).1, neg_abs_le (Real.log a₁),
              le_max_left |Real.log a₁| |Real.log a₂|],
           by linarith [Real.log_le_log hα (hbox θ hθ).2.1, le_abs_self (Real.log a₂),
              le_max_right |Real.log a₁| |Real.log a₂|]⟩
        rw [Real.log_div hx.ne' hα.ne', pow_one]
        have := abs_sub (Real.log x) (Real.log (θ 0))
        dsimp only [C_log]; nlinarith [abs_nonneg (Real.log x),
          le_max_left |Real.log a₁| |Real.log a₂|, abs_nonneg (Real.log a₁)],
      fun x hx θ₁ h₁ θ₂ h₂ ↦ by
        have hα₁ := ha₁.trans_le (hbox θ₁ h₁).1; have hα₂ := ha₁.trans_le (hbox θ₂ h₂).1
        have hA : 1 ≤ (1 + |Real.log x|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (Real.log x)])
        rw [Real.log_div hx.ne' hα₁.ne', Real.log_div hx.ne' hα₂.ne',
          show Real.log x - Real.log (θ₁ 0) - (Real.log x - Real.log (θ₂ 0)) =
            -(Real.log (θ₁ 0) - Real.log (θ₂ 0)) by ring, abs_neg]
        calc |Real.log (θ₁ 0) - Real.log (θ₂ 0)| ≤ a₁⁻¹ * dist θ₁ θ₂ :=
              (abs_log_sub_le_inv_mul ha₁ (hbox θ₁ h₁).1 (hbox θ₂ h₂).1).trans
                (mul_le_mul_of_nonneg_left (hdist 0 θ₁ θ₂) (by positivity))
          _ ≤ a₁⁻¹ * (1 + |Real.log x|) ^ 2 * dist θ₁ θ₂ := by
              nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ a₁⁻¹ by positivity),
                dist_nonneg (x := θ₁) (y := θ₂)]⟩
  let ll_t : LogLip B (fun θ x ↦ Real.sigmoid (θ 1 * Real.log (x / θ 0))) 0 :=
    ⟨1, ll_b.cM * a₁⁻¹ + 1 * C_log, zero_le_one, by have := ll_b.hcM; positivity,
      fun _ _ _ _ ↦ by simpa [abs_of_nonneg (Real.sigmoid_nonneg _)] using Real.sigmoid_le_one _,
      fun x hx θ₁ h₁ θ₂ h₂ ↦ by
        have hL1 := ll_L.bound x hx θ₁ h₁; rw [pow_one] at hL1
        have hA : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
        have hα₁ := ha₁.trans_le (hbox θ₁ h₁).1; have hα₂ := ha₁.trans_le (hbox θ₂ h₂).1
        have hLlip : |Real.log (x / θ₁ 0) - Real.log (x / θ₂ 0)| ≤ a₁⁻¹ * dist θ₁ θ₂ := by
          rw [Real.log_div hx.ne' hα₁.ne', Real.log_div hx.ne' hα₂.ne',
            show Real.log x - Real.log (θ₁ 0) - (Real.log x - Real.log (θ₂ 0)) =
              -(Real.log (θ₁ 0) - Real.log (θ₂ 0)) by ring, abs_neg]
          exact (abs_log_sub_le_inv_mul ha₁ (hbox θ₁ h₁).1 (hbox θ₂ h₂).1).trans
            (mul_le_mul_of_nonneg_left (hdist 0 θ₁ θ₂) (by positivity))
        have hsplit : θ₁ 1 * Real.log (x / θ₁ 0) - θ₂ 1 * Real.log (x / θ₂ 0) =
            θ₁ 1 * (Real.log (x / θ₁ 0) - Real.log (x / θ₂ 0)) +
              (θ₁ 1 - θ₂ 1) * Real.log (x / θ₂ 0) := by ring
        refine (abs_sigmoid_sub_le _ _).trans ?_
        rw [hsplit, pow_one]
        have hb1 := ll_b.bound x hx θ₁ h₁; rw [pow_zero, mul_one] at hb1
        have hL2 := ll_L.bound x hx θ₂ h₂; rw [pow_one] at hL2
        have t1 : |θ₁ 1 * (Real.log (x / θ₁ 0) - Real.log (x / θ₂ 0))| ≤
            ll_b.cM * a₁⁻¹ * (1 + |Real.log x|) * dist θ₁ θ₂ := by
          rw [abs_mul]
          have h1 := mul_le_mul hb1 hLlip (abs_nonneg _) ll_b.hcM
          nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ ll_b.cM * a₁⁻¹ by
            exact mul_nonneg ll_b.hcM (by positivity)), dist_nonneg (x := θ₁) (y := θ₂)]
        have t2 : |(θ₁ 1 - θ₂ 1) * Real.log (x / θ₂ 0)| ≤
            C_log * (1 + |Real.log x|) * dist θ₁ θ₂ := by
          rw [abs_mul]
          have := mul_le_mul (hdist 1 θ₁ θ₂) hL2 (abs_nonneg _) dist_nonneg
          linarith
        linarith [abs_add_le (θ₁ 1 * (Real.log (x / θ₁ 0) - Real.log (x / θ₂ 0)))
          ((θ₁ 1 - θ₂ 1) * Real.log (x / θ₂ 0))]⟩
  let ll_ba := (ll_b.mul ll_inva).congr fun _ _ _ _ ↦ (div_eq_mul_inv _ _).symm
  let ll_2t1 := ((LogLip.const B 2).mul ll_t).sub (LogLip.const B 1)
  let ll_12t := (LogLip.const B 1).sub ((LogLip.const B 2).mul ll_t)
  let ll_t1t := ll_t.mul ((LogLip.const B 1).sub ll_t)
  let ll_u1 := ll_ba.mul ll_2t1
  let ll_u2 := ((ll_invb.lift (by omega)).congr fun _ _ _ _ ↦ (one_div _).symm).add
    (ll_L.mul ll_12t)
  let C_u : ℝ := max ll_u1.cM ll_u2.cM
  have hC_u : 0 ≤ C_u := le_trans ll_u1.hcM (le_max_left _ _)
  have hu_bd : ∀ x > 0, ∀ θ ∈ B,
      |logPdfDerivAlpha (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|) ∧
      |logPdfDerivBeta (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|) := fun x hx θ hθ ↦ by
    have hα := ha₁.trans_le (hbox θ hθ).1
    rw [logPdfDerivAlpha_eq_sigmoid hα hx, logPdfDerivBeta_eq_sigmoid hα hx]
    have hA : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
    have h1 := ll_u1.bound x hx θ hθ; rw [pow_zero, mul_one] at h1
    have h2 := ll_u2.bound x hx θ hθ; rw [pow_one] at h2
    exact ⟨h1.trans ((le_mul_of_one_le_right ll_u1.hcM hA).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩
  have hlogf_lip : ∀ x > 0, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
      |Real.log (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) -
        Real.log (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x)| ≤
          2 * C_u * (1 + |Real.log x|) * dist θ₁ θ₂ := fun x hx θ₁ h₁ θ₂ h₂ ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.log (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x))
      (C := 2 * C_u * (1 + |Real.log x|))
      (fun θ hθ ↦ (hasFDerivAt_log_logLogisticPDFReal (ha₁.trans_le (hbox θ hθ).1)
        (hb₁.trans_le (hbox θ hθ).2.2.1) hx).hasFDerivWithinAt)
      (fun θ hθ ↦ (norm_smul_llEProj_add_le _ _).trans (by
        obtain ⟨h1, h2⟩ := hu_bd x hx θ hθ; linarith)) h₂ h₁
  have hfτ_lip : ∀ x > 0, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
      |(TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ -
        (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ| ≤
          2 * τ * C_u * (1 + |Real.log x|) * Mf x * dist θ₁ θ₂ := fun x hx θ₁ h₁ θ₂ h₂ ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun p : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x) ^ τ)
      (C := 2 * τ * C_u * (1 + |Real.log x|) * Mf x)
      (fun θ hθ ↦ (hasFDerivAt_logLogisticPDFReal_rpow (τ := τ) (ha₁.trans_le (hbox θ hθ).1)
        (hb₁.trans_le (hbox θ hθ).2.2.1) hx).hasFDerivWithinAt)
      (fun θ hθ ↦ (norm_smul_llEProj_add_le _ _).trans (by
        obtain ⟨h1, h2⟩ := hu_bd x hx θ hθ
        have hfnn :=
          Real.rpow_nonneg (TauCeti.Probability.logLogisticPDFReal_nonneg (θ 0) (θ 1) x) τ
        simp only [llRawScoreAlpha_def, llRawScoreBeta_def, abs_mul, abs_of_nonneg hτ,
          abs_of_nonneg hfnn]
        nlinarith [mul_le_mul h1 (hfτ_bd x hx θ hθ) hfnn (by positivity),
          mul_le_mul h2 (hfτ_bd x hx θ hθ) hfnn (by positivity)])) h₂ h₁
  let ll_h11 : LogLip B (fun θ x ↦
      let t := Real.sigmoid (θ 1 * Real.log (x / θ 0));
      -(θ 1 / θ 0 ^ 2) * (2 * t - 1) - 2 * (θ 1 / θ 0) ^ 2 * t * (1 - t) +
        τ * ((θ 1 / θ 0) * (2 * t - 1)) ^ 2) 2 :=
    (((((((ll_ba.mul ll_inva).neg).mul ll_2t1).sub
      (((LogLip.const B 2).mul (ll_ba.mul ll_ba)).mul ll_t1t)).add
      ((LogLip.const B τ).mul (ll_u1.mul ll_u1))).lift (by omega)).congr fun _ _ _ _ ↦ by
        simp only [div_eq_mul_inv, sq]; ring)
  let ll_h12 : LogLip B (fun θ x ↦
      let L := Real.log (x / θ 0); let t := Real.sigmoid (θ 1 * L);
      (1 / θ 0) * (2 * t - 1) + 2 * (θ 1 / θ 0) * L * t * (1 - t) +
        τ * ((θ 1 / θ 0) * (2 * t - 1)) * (1 / θ 1 + L * (1 - 2 * t))) 2 :=
    ((((((ll_inva.mul ll_2t1).lift (by omega)).add
      ((((LogLip.const B 2).mul ll_ba).mul ll_L).mul ll_t1t)).add
      (((LogLip.const B τ).mul ll_u1).mul ll_u2)).lift (by omega)).congr fun _ _ _ _ ↦ by
        simp only [one_div]; ring)
  let ll_h22 : LogLip B (fun θ x ↦
      let L := Real.log (x / θ 0); let t := Real.sigmoid (θ 1 * L);
      -(1 / θ 1 ^ 2) - 2 * L ^ 2 * t * (1 - t) + τ * (1 / θ 1 + L * (1 - 2 * t)) ^ 2) 2 :=
    (((((ll_invb.mul ll_invb).neg.lift (by omega)).sub
      (((LogLip.const B 2).mul (ll_L.mul ll_L)).mul ll_t1t)).add
      ((LogLip.const B τ).mul (ll_u2.mul ll_u2))).congr fun _ _ _ _ ↦ by
        simp only [one_div, sq]; ring)
  let M_h := max ll_h11.cM (max ll_h12.cM ll_h22.cM)
  let L_h := max ll_h11.cL (max ll_h12.cL ll_h22.cL)
  let C_raw := max M_h (M_h * (2 * τ * C_u) + L_h)
  have hM_h : 0 ≤ M_h := le_trans ll_h11.hcM (le_max_left _ _)
  have hL_h : 0 ≤ L_h := le_trans ll_h11.hcL (le_max_left _ _)
  have hC_raw : 0 ≤ C_raw := le_trans hM_h (le_max_left _ _)
  have hprod : ∀ {h} (hh : LogLip B h 2), hh.cM ≤ M_h → hh.cL ≤ L_h → ∀ x > 0,
      (∀ θ ∈ B, |h θ x * (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ| ≤
        C_raw * (1 + |Real.log x|) ^ 3 * Mf x) ∧
      (∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
        |h θ₁ x * (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ -
          h θ₂ x * (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ| ≤
            C_raw * (1 + |Real.log x|) ^ 3 * Mf x * dist θ₁ θ₂) := by
    intro h hh hcM_le hcL_le x hx
    set A : ℝ := 1 + |Real.log x|; have hA : 1 ≤ A := by linarith [abs_nonneg (Real.log x)]
    have hMf0 := hMf_nn x hx; have := hh.hcM; have := hh.hcL
    refine ⟨fun θ hθ ↦ ?_, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
    · have hfnn := Real.rpow_nonneg (TauCeti.Probability.logLogisticPDFReal_nonneg (θ 0) (θ 1) x) τ
      rw [abs_mul, abs_of_nonneg hfnn]
      have h1 := mul_le_mul (hh.bound x hx θ hθ) (hfτ_bd x hx θ hθ) hfnn (by positivity)
      have h2 := mul_le_mul (hcM_le.trans (le_max_left _ _))
        (pow_le_pow_right₀ hA (show 2 ≤ 3 by norm_num)) (sq_nonneg A) hC_raw
      nlinarith
    · set f₁ := (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ
      set f₂ := (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ
      have hf₂nn :=
        Real.rpow_nonneg (TauCeti.Probability.logLogisticPDFReal_nonneg (θ₂ 0) (θ₂ 1) x) τ
      rw [show h θ₁ x * f₁ - h θ₂ x * f₂ = h θ₁ x * (f₁ - f₂) + (h θ₁ x - h θ₂ x) * f₂ by ring]
      have t1 : |h θ₁ x * (f₁ - f₂)| ≤ M_h * (2 * τ * C_u) * A ^ 3 * Mf x * dist θ₁ θ₂ := by
        rw [abs_mul]
        calc |h θ₁ x| * |f₁ - f₂|
            ≤ (hh.cM * A ^ 2) * (2 * τ * C_u * A * Mf x * dist θ₁ θ₂) :=
              mul_le_mul (hh.bound x hx θ₁ h₁) (hfτ_lip x hx θ₁ h₁ θ₂ h₂) (abs_nonneg _)
                (by positivity)
          _ = hh.cM * (2 * τ * C_u) * A ^ 3 * Mf x * dist θ₁ θ₂ := by ring
          _ ≤ M_h * (2 * τ * C_u) * A ^ 3 * Mf x * dist θ₁ θ₂ := by gcongr
      have t2 : |(h θ₁ x - h θ₂ x) * f₂| ≤ L_h * A ^ 3 * Mf x * dist θ₁ θ₂ := by
        rw [abs_mul, abs_of_nonneg hf₂nn]
        calc |h θ₁ x - h θ₂ x| * f₂ ≤ (hh.cL * A ^ 3 * dist θ₁ θ₂) * Mf x :=
              mul_le_mul (hh.lip x hx θ₁ h₁ θ₂ h₂) (hfτ_bd x hx θ₂ h₂) hf₂nn (by positivity)
          _ = hh.cL * A ^ 3 * Mf x * dist θ₁ θ₂ := by ring
          _ ≤ L_h * A ^ 3 * Mf x * dist θ₁ θ₂ := by gcongr
      have h3 : (M_h * (2 * τ * C_u) + L_h) * A ^ 3 * Mf x * dist θ₁ θ₂ ≤
          C_raw * A ^ 3 * Mf x * dist θ₁ θ₂ := by gcongr; exact le_max_right _ _
      linarith [abs_add_le (h θ₁ x * (f₁ - f₂)) ((h θ₁ x - h θ₂ x) * f₂)]
  refine ⟨C_u, hC_u, C_raw, hC_raw, fun x hx θ hθ ↦ ⟨hpdf_bd x hx θ hθ, hfτ_bd x hx θ hθ,
      (hu_bd x hx θ hθ).1, (hu_bd x hx θ hθ).2⟩,
    fun x hx θ₁ h₁ θ₂ h₂ ↦ ⟨hlogf_lip x hx θ₁ h₁ θ₂ h₂, hfτ_lip x hx θ₁ h₁ θ₂ h₂⟩,
    fun x hx i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simpa [llRawScoreDerivMat_def] using hprod ll_h11 (le_max_left _ _) (le_max_left _ _) x hx
  · simpa [llRawScoreDerivMat_def] using
      hprod ll_h12 (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)) x hx
  · simpa [llRawScoreDerivMat_def] using
      hprod ll_h12 (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)) x hx
  · simpa [llRawScoreDerivMat_def] using hprod ll_h22
      (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) x hx


end Papers.arxiv_2503_14447

end
