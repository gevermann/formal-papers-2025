module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy dissipation law and maximum bound principle-preserving linear BDF2
   schemes with variable steps for the Allen-Cahn equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.StepEnergyREstimate

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $H^1$ Phase Error and Auxiliary-Variable Error Estimates (Theorem `thm:ErrR`)

This module establishes Theorem `thm:ErrR` (\eqref{thmErrR:1} and \eqref{thmErrR:2},
Section 4 and Appendix \ref{App:C}) for the variable-step BDF2-sESAV-I scheme on the exact
maximum stepsize $\tau = \max_{1 \le k \le N} \tau_k$ for `arXiv:2502.04616`.

## Main declarations

- `thm_ErrR`: first-order convergence in $e_R^n$ with $H^1$ error estimate \eqref{thmErrR:1} and
  sharpened second-order $H^1$ phase-field estimate \eqref{thmErrR:2}.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:810-823, 1397-1446`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

private theorem sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private theorem sum_Icc_two_sub_pred (W : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (W k - W (k - 1)) = W n - W 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

private theorem step_absorb_one_step {W_prev W_curr a b : ℝ}
    (hW_curr : 0 ≤ W_curr) (hb : 0 ≤ b) (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2)
    (hineq : W_curr - W_prev ≤ a * W_curr + b) :
    W_curr - W_prev ≤ 2 * a * W_prev + 2 * b := by
  have h1a : 1 ≤ (1 + 2 * a) * (1 - a) := by
    have h0 : 0 ≤ a * (1 - 2 * a) := mul_nonneg ha0 (by linarith only [ha_half])
    linarith only [h0, show (1 + 2 * a) * (1 - a) = 1 + a * (1 - 2 * a) by ring]
  have hw1 : W_curr ≤ (1 + 2 * a) * (1 - a) * W_curr :=
    le_mul_of_one_le_left hW_curr h1a
  have hdiv : (1 - a) * W_curr ≤ W_prev + b := by linarith only [hineq]
  have hm := mul_le_mul_of_nonneg_left hdiv (by linarith only [ha0] : 0 ≤ 1 + 2 * a)
  have h2b : (1 + 2 * a) * b ≤ 2 * b :=
    mul_le_mul_of_nonneg_right (by linarith only [ha_half]) hb
  have hexp : (1 + 2 * a) * (W_prev + b) = W_prev + 2 * a * W_prev + (1 + 2 * a) * b := by
    ring
  have hre : (1 + 2 * a) * (1 - a) * W_curr = (1 + 2 * a) * ((1 - a) * W_curr) := by ring
  linarith only [hw1, hm, h2b, hexp, hre]

private theorem estigVarsigma_sq_le (P : TemporalPartition) (h : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) (k : ℕ) :
    estigVarsigma P h ϕExact RExact ϕHat R k ^ 2 ≤
      4 * (discreteL2Norm h (ePhiHat P h ϕExact ϕHat k) ^ 2 +
        |eR P RExact R (k - 1)| ^ 2 + P.τ k ^ 2 + h ^ 4) := by
  rw [estigVarsigma_def]
  set a := discreteL2Norm h (ePhiHat P h ϕExact ϕHat k)
  set b := |eR P RExact R (k - 1)|
  set c := P.τ k
  set d := h ^ 2
  have h4 := sq_add_four_le a b c d
  exact h4.trans_eq (by dsimp [d]; ring)

private theorem truncErr2_sq_bounds {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h tau : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    (hτ_max : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ tau) :
    let C_T2_t : ℝ := max (D.M_t2 / 2) (4 * (D.M_t3 / 6))
    let C_T2_h : ℝ := ε ^ 2 * D.M_x4 / 6
    ∀ n, 1 ≤ n → n ≤ N →
      (n = 1 → discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1) ^ 2 ≤
        2 * L ^ 2 * (C_T2_t ^ 2 * P.τ 1 ^ 2 + C_T2_h ^ 2 * h ^ 4)) ∧
      (2 ≤ n → discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ n) ^ 2 ≤
        2 * L ^ 2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4)) := by
  intro C_T2_t C_T2_h n hn1 hnN
  have ht2 := truncErr2_linfty_le D P hh hLM hTN hn1 hnN
  have hτn := P.τ_pos n hn1
  have hC_T2_h_nn : 0 ≤ C_T2_h :=
    div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num)
  constructor
  · intro hn_eq
    subst hn_eq
    have hinf := ht2.1 rfl
    have hl2 : discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1) ≤
        L * (C_T2_t * P.τ 1 + C_T2_h * h ^ 2) := by
      calc discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1)
          ≤ (M : ℝ) * h * linftyNorm (truncErr2 (M := M) P ε h f D.ϕ 1) :=
            discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm (truncErr2 (M := M) P ε h f D.ϕ 1) := by rw [← hLM]
        _ ≤ L * ((D.M_t2 / 2) * P.τ 1 + C_T2_h * h ^ 2) :=
            mul_le_mul_of_nonneg_left hinf D.hL.le
        _ ≤ L * (C_T2_t * P.τ 1 + C_T2_h * h ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
              (le_max_left _ _) hτn.le) le_rfl) D.hL.le
    have hsq := pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hl2 2
    have h2 := sq_add_two_le (C_T2_t * P.τ 1) (C_T2_h * h ^ 2)
    have h2' : (C_T2_t * P.τ 1 + C_T2_h * h ^ 2) ^ 2 ≤
        2 * (C_T2_t ^ 2 * P.τ 1 ^ 2 + C_T2_h ^ 2 * h ^ 4) :=
      h2.trans_eq (by ring)
    calc discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1) ^ 2
        ≤ L ^ 2 * (C_T2_t * P.τ 1 + C_T2_h * h ^ 2) ^ 2 := hsq.trans_eq (by ring)
      _ ≤ L ^ 2 * (2 * (C_T2_t ^ 2 * P.τ 1 ^ 2 + C_T2_h ^ 2 * h ^ 4)) :=
          mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
      _ = 2 * L ^ 2 * (C_T2_t ^ 2 * P.τ 1 ^ 2 + C_T2_h ^ 2 * h ^ 4) := by ring
  · intro hn2
    have hinf := ht2.2 hn2
    have h1 : P.τ (n - 1) ≤ tau := hτ_max (n - 1) (by omega) (by omega)
    have h2 : P.τ n ≤ tau := hτ_max n hn1 hnN
    have hp1 := (P.τ_pos (n - 1) (by omega)).le
    have hsum_tau : (P.τ (n - 1) + P.τ n) ^ 2 ≤ 4 * tau ^ 2 := by
      have hm := sq_add_two_le (P.τ (n - 1)) (P.τ n)
      have hp1_sq : P.τ (n - 1) ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hp1 h1 2
      have hp2_sq : P.τ n ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hτn.le h2 2
      linarith only [hm, hp1_sq, hp2_sq]
    have hlin : linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) ≤
        C_T2_t * tau ^ 2 + C_T2_h * h ^ 2 := by
      have hs : (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2 ≤ C_T2_t * tau ^ 2 :=
        calc (D.M_t3 / 6) * (P.τ (n - 1) + P.τ n) ^ 2
            ≤ (D.M_t3 / 6) * (4 * tau ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_tau (div_nonneg D.M_t3_nonneg (by norm_num))
          _ = (4 * (D.M_t3 / 6)) * tau ^ 2 := by ring
          _ ≤ C_T2_t * tau ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      exact hinf.trans (add_le_add hs le_rfl)
    have hl2 : discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ n) ≤
        L * (C_T2_t * tau ^ 2 + C_T2_h * h ^ 2) := by
      calc discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ n)
          ≤ (M : ℝ) * h * linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) :=
            discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) := by rw [← hLM]
        _ ≤ L * (C_T2_t * tau ^ 2 + C_T2_h * h ^ 2) :=
            mul_le_mul_of_nonneg_left hlin D.hL.le
    have hsq := pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hl2 2
    have h2 := sq_add_two_le (C_T2_t * tau ^ 2) (C_T2_h * h ^ 2)
    have h2' : (C_T2_t * tau ^ 2 + C_T2_h * h ^ 2) ^ 2 ≤
        2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4) :=
      h2.trans_eq (by ring)
    calc discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ n) ^ 2
        ≤ L ^ 2 * (C_T2_t * tau ^ 2 + C_T2_h * h ^ 2) ^ 2 := hsq.trans_eq (by ring)
      _ ≤ L ^ 2 * (2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4)) :=
          mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
      _ = 2 * L ^ 2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4) := by ring

private theorem truncErr3_sq_bound {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let C_T3_t : ℝ :=
      L ^ 2 * (Kbar * D.M_t2 + Kbar * D.M_t1 ^ 2) / 2 + L ^ 2 * Kbar * (D.M_t2 / 2)
    let C_T3_h : ℝ := L ^ 2 * D.M_ft2 / 6
    |truncErr3 P h M f D.ϕ D.RExact n| ^ 2 ≤
      2 * (C_T3_t ^ 2 * P.τ n ^ 2 + C_T3_h ^ 2 * h ^ 4) := by
  intro C_T3_t C_T3_h
  have h3 := truncErr3_abs_le D P hh hLM hTN hn1 hnN
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
  exact hsq.trans ((sq_add_two_le (C_T3_t * P.τ n) (C_T3_h * h ^ 2)).trans_eq (by ring))

private noncomputable def errU (P : TemporalPartition) (δ ε h κ : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ : ℕ → GridFunc M) (n : ℕ) : ℝ :=
  bdf2GridEnergyAux P (4.864 - δ) h (nablaTau (ePhi P h ϕExact ϕ)) n +
    (κ / 4) * discreteL2Norm h (ePhi P h ϕExact ϕ n) ^ 2 +
    (ε ^ 2 / 2) *
      discreteVecInner h (discreteGrad2D M h (ePhi P h ϕExact ϕ n))
        (discreteGrad2D M h (ePhi P h ϕExact ϕ n))

private noncomputable def errW (P : TemporalPartition) (δ ε h κ : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  errU P δ ε h κ ϕExact ϕ n + |eR P RExact R n| ^ 2

private lemma errU_nonneg (P : TemporalPartition) {δ ε h κ : ℝ}
    (hrmax_nn : 0 ≤ 4.864 - δ) (hκ : 0 ≤ κ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ : ℕ → GridFunc M) {n : ℕ} (hn1 : 1 ≤ n) :
    0 ≤ errU P δ ε h κ ϕExact ϕ n := by
  dsimp [errU]
  have h1 := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau (ePhi P h ϕExact ϕ)) hn1
  have h2 : 0 ≤ (κ / 4) * discreteL2Norm h (ePhi P h ϕExact ϕ n) ^ 2 := by positivity
  have h3 : 0 ≤ (ε ^ 2 / 2) *
      discreteVecInner h (discreteGrad2D M h (ePhi P h ϕExact ϕ n))
        (discreteGrad2D M h (ePhi P h ϕExact ϕ n)) :=
    mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
  linarith only [h1, h2, h3]

private lemma errW_nonneg (P : TemporalPartition) {δ ε h κ : ℝ}
    (hrmax_nn : 0 ≤ 4.864 - δ) (hκ : 0 ≤ κ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ)
    {n : ℕ} (hn1 : 1 ≤ n) :
    0 ≤ errW P δ ε h κ ϕExact RExact ϕ R n :=
  add_nonneg (errU_nonneg P hrmax_nn hκ ϕExact ϕ hn1) (sq_nonneg _)

private theorem thm_ErrR_step1 {τ₁ tau h B_hat C_V C_phi C_R C_hat C_0h : ℝ}
    {C_T2_t C_T2_h C_T3_t C_T3_h eH1_sq eR0_sq eR1_sq dV1_sq T2_1_sq T3_1_sq U1 D : ℝ}
    (hτ₁_pos : 0 < τ₁) (hτ₁_le1 : τ₁ ≤ 1) (htau_pos : 0 < tau)
    (hτ_1 : τ₁ ^ 3 ≤ tau ^ 4)
    (hB_hat_nn : 0 ≤ B_hat) (hC_phi_nn : 0 ≤ C_phi) (hC_R_nn : 0 ≤ C_R)
    (hChat_nn : 0 ≤ C_hat) (hC_0h_nn : 0 ≤ C_0h)
    (hτ_hat_2 : (C_hat + 1) * τ₁ ≤ 1 / 2)
    (hU1_nn : 0 ≤ U1) (heR0_nn : 0 ≤ eR0_sq) (heR1_nn : 0 ≤ eR1_sq)
    (heH1 : eH1_sq ≤ B_hat * τ₁ ^ 2 * (τ₁ + h ^ 2) ^ 2)
    (heR0 : eR0_sq ≤ C_0h * h ^ 4)
    (hdV1 : dV1_sq ≤ C_V ^ 2 * 4 * (eH1_sq + eR0_sq + τ₁ ^ 2 + h ^ 4))
    (hT2_1 : T2_1_sq ≤ 2 * (C_T2_t ^ 2 * τ₁ ^ 2 + C_T2_h ^ 2 * h ^ 4))
    (hT3_1 : T3_1_sq ≤ 2 * (C_T3_t ^ 2 * τ₁ ^ 2 + C_T3_h ^ 2 * h ^ 4))
    (hP1 : U1 + D ≤ C_phi * τ₁ * (eH1_sq + dV1_sq + T2_1_sq))
    (hR1 : eR1_sq - eR0_sq ≤
      (C_hat + 1) * τ₁ * eR1_sq + D +
        C_R * τ₁ * (eH1_sq + eR0_sq + T3_1_sq + τ₁ ^ 2 + h ^ 4)) :
    let C_dV1 := C_V ^ 2 * 4 * (2 * B_hat + C_0h + 1 + 1)
    let C_phi_rhs1 := C_phi * (2 * B_hat + C_dV1 + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2))
    let C_R_rhs1 := C_R * (2 * B_hat + C_0h + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1)
    let K_W1 := 2 * (C_0h + C_phi_rhs1 + C_R_rhs1 + 1)
    0 < K_W1 ∧ U1 + eR1_sq ≤ K_W1 * (tau ^ 4 + h ^ 4) := by
  intro C_dV1 C_phi_rhs1 C_R_rhs1 K_W1
  have hτ₁_2 : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ₁_pos.le, hτ₁_le1]
  have hτ₁_3 : τ₁ ^ 3 ≤ 1 := by nlinarith only [hτ₁_pos.le, hτ₁_le1, hτ₁_2]
  have heH1_tau : τ₁ * eH1_sq ≤ 2 * B_hat * (tau ^ 4 + h ^ 4) := by
    have h2 := sq_add_two_le τ₁ (h ^ 2)
    have hprod : τ₁ ^ 3 * (τ₁ + h ^ 2) ^ 2 ≤ 2 * (tau ^ 4 + h ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left h2 (pow_nonneg hτ₁_pos.le 3)
      have h_1 : τ₁ ^ 3 * τ₁ ^ 2 ≤ τ₁ ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hτ₁_2 (pow_nonneg hτ₁_pos.le 3)
      have h_2 : τ₁ ^ 3 * (h ^ 2) ^ 2 ≤ 1 * h ^ 4 :=
        mul_le_mul hτ₁_3 (le_of_eq (by ring)) (by positivity) zero_le_one
      linarith only [hm, h_1, h_2, hτ_1]
    calc τ₁ * eH1_sq ≤ τ₁ * (B_hat * τ₁ ^ 2 * (τ₁ + h ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left heH1 hτ₁_pos.le
      _ = B_hat * (τ₁ ^ 3 * (τ₁ + h ^ 2) ^ 2) := by ring
      _ ≤ B_hat * (2 * (tau ^ 4 + h ^ 4)) := mul_le_mul_of_nonneg_left hprod hB_hat_nn
      _ = 2 * B_hat * (tau ^ 4 + h ^ 4) := by ring
  have hR0_term : eR0_sq ≤ C_0h * (tau ^ 4 + h ^ 4) := by
    have : 0 ≤ C_0h * tau ^ 4 := mul_nonneg hC_0h_nn (pow_nonneg htau_pos.le 4)
    linarith only [heR0, this]
  have hR0_tau : τ₁ * eR0_sq ≤ C_0h * (tau ^ 4 + h ^ 4) :=
    (mul_le_mul_of_nonneg_right hτ₁_le1 heR0_nn).trans (by linarith only [hR0_term])
  have hτ3 : τ₁ * τ₁ ^ 2 ≤ tau ^ 4 + h ^ 4 := by
    have : τ₁ * τ₁ ^ 2 = τ₁ ^ 3 := by ring
    linarith only [this, hτ_1, show (0 : ℝ) ≤ h ^ 4 by positivity]
  have hτh4 : τ₁ * h ^ 4 ≤ tau ^ 4 + h ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right hτ₁_le1 (by positivity : 0 ≤ h ^ 4)
    linarith only [hm, pow_nonneg htau_pos.le 4]
  have hdV1_tau : τ₁ * dV1_sq ≤
      C_V ^ 2 * 4 * (2 * B_hat + C_0h + 1 + 1) * (tau ^ 4 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left hdV1 hτ₁_pos.le
    have h_lin : τ₁ * eH1_sq + τ₁ * eR0_sq + τ₁ * τ₁ ^ 2 + τ₁ * h ^ 4 ≤
        (2 * B_hat + C_0h + 1 + 1) * (tau ^ 4 + h ^ 4) := by
      linarith only [heH1_tau, hR0_tau, hτ3, hτh4]
    have h_mul := mul_le_mul_of_nonneg_left h_lin (by positivity : 0 ≤ C_V ^ 2 * 4)
    linarith only [hm, h_mul,
      show τ₁ * (C_V ^ 2 * 4 * (eH1_sq + eR0_sq + τ₁ ^ 2 + h ^ 4)) =
        C_V ^ 2 * 4 * (τ₁ * eH1_sq + τ₁ * eR0_sq + τ₁ * τ₁ ^ 2 + τ₁ * h ^ 4) by ring,
      show C_V ^ 2 * 4 * ((2 * B_hat + C_0h + 1 + 1) * (tau ^ 4 + h ^ 4)) =
        C_V ^ 2 * 4 * (2 * B_hat + C_0h + 1 + 1) * (tau ^ 4 + h ^ 4) by ring]
  have hT2_1_tau : τ₁ * T2_1_sq ≤ 2 * (C_T2_t ^ 2 + C_T2_h ^ 2) * (tau ^ 4 + h ^ 4) := by
    have ht := mul_le_mul_of_nonneg_left hT2_1 hτ₁_pos.le
    have hc1 := mul_le_mul_of_nonneg_left hτ3 (sq_nonneg C_T2_t)
    have hc2 := mul_le_mul_of_nonneg_left hτh4 (sq_nonneg C_T2_h)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) two_pos.le
    linarith only [ht, hmul,
      show τ₁ * (2 * (C_T2_t ^ 2 * τ₁ ^ 2 + C_T2_h ^ 2 * h ^ 4)) =
        2 * (C_T2_t ^ 2 * (τ₁ * τ₁ ^ 2) + C_T2_h ^ 2 * (τ₁ * h ^ 4)) by ring,
      show 2 * (C_T2_t ^ 2 * (tau ^ 4 + h ^ 4) + C_T2_h ^ 2 * (tau ^ 4 + h ^ 4)) =
        2 * (C_T2_t ^ 2 + C_T2_h ^ 2) * (tau ^ 4 + h ^ 4) by ring]
  have hT3_1_tau : τ₁ * T3_1_sq ≤ 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) * (tau ^ 4 + h ^ 4) := by
    have ht := mul_le_mul_of_nonneg_left hT3_1 hτ₁_pos.le
    have hc1 := mul_le_mul_of_nonneg_left hτ3 (sq_nonneg C_T3_t)
    have hc2 := mul_le_mul_of_nonneg_left hτh4 (sq_nonneg C_T3_h)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) two_pos.le
    linarith only [ht, hmul,
      show τ₁ * (2 * (C_T3_t ^ 2 * τ₁ ^ 2 + C_T3_h ^ 2 * h ^ 4)) =
        2 * (C_T3_t ^ 2 * (τ₁ * τ₁ ^ 2) + C_T3_h ^ 2 * (τ₁ * h ^ 4)) by ring,
      show 2 * (C_T3_t ^ 2 * (tau ^ 4 + h ^ 4) + C_T3_h ^ 2 * (tau ^ 4 + h ^ 4)) =
        2 * (C_T3_t ^ 2 + C_T3_h ^ 2) * (tau ^ 4 + h ^ 4) by ring]
  refine ⟨by dsimp [K_W1, C_phi_rhs1, C_R_rhs1, C_dV1]; positivity, ?_⟩
  have hP1_rhs : C_phi * τ₁ * (eH1_sq + dV1_sq + T2_1_sq) ≤ C_phi_rhs1 * (tau ^ 4 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [heH1_tau, hdV1_tau, hT2_1_tau] :
        τ₁ * eH1_sq + τ₁ * dV1_sq + τ₁ * T2_1_sq ≤
          (2 * B_hat + C_dV1 + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) * (tau ^ 4 + h ^ 4))
      hC_phi_nn
    linarith only [hm,
      show C_phi * τ₁ * (eH1_sq + dV1_sq + T2_1_sq) =
        C_phi * (τ₁ * eH1_sq + τ₁ * dV1_sq + τ₁ * T2_1_sq) by ring,
      show C_phi * ((2 * B_hat + C_dV1 + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) * (tau ^ 4 + h ^ 4)) =
        C_phi_rhs1 * (tau ^ 4 + h ^ 4) by dsimp [C_phi_rhs1]; ring]
  have hR1_rhs :
      C_R * τ₁ * (eH1_sq + eR0_sq + T3_1_sq + τ₁ ^ 2 + h ^ 4) ≤ C_R_rhs1 * (tau ^ 4 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [heH1_tau, hR0_tau, hT3_1_tau, hτ3, hτh4] :
        τ₁ * eH1_sq + τ₁ * eR0_sq + τ₁ * T3_1_sq + τ₁ * τ₁ ^ 2 + τ₁ * h ^ 4 ≤
          (2 * B_hat + C_0h + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) * (tau ^ 4 + h ^ 4))
      hC_R_nn
    linarith only [hm,
      show C_R * τ₁ * (eH1_sq + eR0_sq + T3_1_sq + τ₁ ^ 2 + h ^ 4) =
        C_R * (τ₁ * eH1_sq + τ₁ * eR0_sq + τ₁ * T3_1_sq + τ₁ * τ₁ ^ 2 + τ₁ * h ^ 4) by ring,
      show C_R * ((2 * B_hat + C_0h + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) *
          (tau ^ 4 + h ^ 4)) = C_R_rhs1 * (tau ^ 4 + h ^ 4) by dsimp [C_R_rhs1]; ring]
  have hW1_nn : 0 ≤ U1 + eR1_sq := add_nonneg hU1_nn heR1_nn
  have hhalf : (1 / 2 : ℝ) * (U1 + eR1_sq) ≤ (1 - (C_hat + 1) * τ₁) * (U1 + eR1_sq) :=
    mul_le_mul_of_nonneg_right (by linarith only [hτ_hat_2]) hW1_nn
  have heR_le_W1 : (C_hat + 1) * τ₁ * eR1_sq ≤ (C_hat + 1) * τ₁ * (U1 + eR1_sq) :=
    mul_le_mul_of_nonneg_left (by linarith only [hU1_nn]) (by positivity)
  have hpad : 0 ≤ 2 * (tau ^ 4 + h ^ 4) := by positivity
  linarith only [hP1, hR1, hP1_rhs, hR1_rhs, hR0_term, hhalf, heR_le_W1, hpad,
    show (1 - (C_hat + 1) * τ₁) * (U1 + eR1_sq) =
      (U1 + eR1_sq) - (C_hat + 1) * τ₁ * (U1 + eR1_sq) by ring,
    show K_W1 * (tau ^ 4 + h ^ 4) =
      2 * ((C_0h + C_phi_rhs1 + C_R_rhs1 + 1) * (tau ^ 4 + h ^ 4)) by dsimp [K_W1]; ring]

private theorem thm_ErrR_step2_one {τk tau h κ A_hat B_hat C_V C_phi C_R C_hat : ℝ}
    {C_T2_t C_T2_h C_T3_t C_T3_h U_prev U_curr eR_prev_sq eR_curr_sq : ℝ}
    {e_prev_sq eHk_sq dVk_sq T2_k_sq T3_k_sq D : ℝ}
    (hτk_pos : 0 < τk) (hτk_le1 : τk ≤ 1) (hτk_tau : τk ≤ tau)
    (htau_pos : 0 < tau) (htau_le1 : tau ≤ 1)
    (hκ : 0 < κ) (hA_hat_nn : 0 ≤ A_hat) (hB_hat_nn : 0 ≤ B_hat)
    (hC_phi_nn : 0 ≤ C_phi) (hC_R_nn : 0 ≤ C_R) (hChat_nn : 0 ≤ C_hat)
    (hτ_hat_2 : (C_hat + 1) * τk ≤ 1 / 2)
    (hU_prev_nn : 0 ≤ U_prev) (hU_curr_nn : 0 ≤ U_curr)
    (heR_prev_nn : 0 ≤ eR_prev_sq) (heR_curr_nn : 0 ≤ eR_curr_sq)
    (he_prev_W : e_prev_sq ≤ (4 / κ) * (U_prev + eR_prev_sq))
    (heHk : eHk_sq ≤ A_hat * e_prev_sq + B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2)
    (hdVk : dVk_sq ≤ C_V ^ 2 * 4 * (eHk_sq + eR_prev_sq + τk ^ 2 + h ^ 4))
    (hT2_k : T2_k_sq ≤ 2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4))
    (hT3_k : T3_k_sq ≤ 2 * (C_T3_t ^ 2 * τk ^ 2 + C_T3_h ^ 2 * h ^ 4))
    (hPk : U_curr - U_prev + D ≤ C_phi * τk * (eHk_sq + e_prev_sq + dVk_sq + T2_k_sq))
    (hRk : eR_curr_sq - eR_prev_sq ≤
      (C_hat + 1) * τk * eR_curr_sq + D +
        C_R * τk * (eHk_sq + e_prev_sq + eR_prev_sq + T3_k_sq + τk ^ 2 + h ^ 4)) :
    let K_step :=
      C_phi * (A_hat * (4 / κ) + 4 / κ + C_V ^ 2 * 4 * (A_hat * (4 / κ) + 1)) +
        C_R * (A_hat * (4 / κ) + 4 / κ + 1)
    let C_src1 :=
      C_phi * (B_hat * 2 + C_V ^ 2 * 4 * (B_hat * 2 + 1 + 1) + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) +
        C_R * (B_hat * 2 + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1)
    (U_curr + eR_curr_sq) - (U_prev + eR_prev_sq) ≤
      2 * (C_hat + 1 + K_step) * τk * (U_prev + eR_prev_sq) +
        2 * C_src1 * τk * (tau ^ 2 + h ^ 4) := by
  intro K_step C_src1
  let W_prev := U_prev + eR_prev_sq
  let W_curr := U_curr + eR_curr_sq
  have hW_prev_nn : 0 ≤ W_prev := add_nonneg hU_prev_nn heR_prev_nn
  have hW_curr_nn : 0 ≤ W_curr := add_nonneg hU_curr_nn heR_curr_nn
  have heR_prev_W : eR_prev_sq ≤ W_prev := by dsimp [W_prev]; linarith only [hU_prev_nn]
  have heR_curr_W : eR_curr_sq ≤ W_curr := by dsimp [W_curr]; linarith only [hU_curr_nn]
  have heHk_bound : eHk_sq ≤ A_hat * (4 / κ) * W_prev + B_hat * 2 * (tau ^ 2 + h ^ 4) := by
    have h2 := sq_add_two_le τk (h ^ 2)
    have hsq1 : τk ^ 2 ≤ 1 := by nlinarith only [hτk_pos.le, hτk_le1]
    have htau2 : τk ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hτk_pos.le hτk_tau 2
    have h_t : τk ^ 2 * (τk + h ^ 2) ^ 2 ≤ 2 * (tau ^ 2 + h ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg τk)
      have h_1 : τk ^ 2 * τk ^ 2 ≤ 1 * tau ^ 2 := mul_le_mul hsq1 htau2 (sq_nonneg _) zero_le_one
      have h_2 : τk ^ 2 * (h ^ 2) ^ 2 ≤ 1 * h ^ 4 :=
        mul_le_mul hsq1 (le_of_eq (by ring)) (by positivity) zero_le_one
      linarith only [hm, h_1, h_2]
    have h1 : A_hat * e_prev_sq ≤ A_hat * (4 / κ) * W_prev :=
      (mul_le_mul_of_nonneg_left he_prev_W hA_hat_nn).trans_eq (by ring)
    have h2' : B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2 ≤ B_hat * 2 * (tau ^ 2 + h ^ 4) :=
      calc B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2 = B_hat * (τk ^ 2 * (τk + h ^ 2) ^ 2) := by ring
        _ ≤ B_hat * (2 * (tau ^ 2 + h ^ 4)) := mul_le_mul_of_nonneg_left h_t hB_hat_nn
        _ = B_hat * 2 * (tau ^ 2 + h ^ 4) := by ring
    linarith only [heHk, h1, h2']
  have hτk_sq : τk ^ 2 ≤ tau ^ 2 + h ^ 4 :=
    (pow_le_pow_left₀ hτk_pos.le hτk_tau 2).trans
      (by linarith only [show (0 : ℝ) ≤ h ^ 4 by positivity])
  have hh4_le : h ^ 4 ≤ tau ^ 2 + h ^ 4 := by linarith only [sq_nonneg tau]
  have hdVk_bound : dVk_sq ≤
      C_V ^ 2 * 4 * ((A_hat * (4 / κ) + 1) * W_prev + (B_hat * 2 + 1 + 1) * (tau ^ 2 + h ^ 4)) :=
    hdVk.trans (mul_le_mul_of_nonneg_left
      (by linarith only [heHk_bound, heR_prev_W, hτk_sq, hh4_le]) (by positivity))
  have htau4_2 : tau ^ 4 ≤ tau ^ 2 := by
    have hsq : tau ^ 2 ≤ 1 := by nlinarith only [htau_pos.le, htau_le1]
    nlinarith only [hsq, sq_nonneg tau]
  have hT2_k' : T2_k_sq ≤ 2 * (C_T2_t ^ 2 + C_T2_h ^ 2) * (tau ^ 2 + h ^ 4) := by
    have hm1 : C_T2_t ^ 2 * tau ^ 4 ≤ C_T2_t ^ 2 * (tau ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [htau4_2, show (0 : ℝ) ≤ h ^ 4 by positivity])
        (sq_nonneg _)
    have hm2 : C_T2_h ^ 2 * h ^ 4 ≤ C_T2_h ^ 2 * (tau ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left hh4_le (sq_nonneg _)
    have hsum := add_le_add hm1 hm2
    exact hT2_k.trans ((mul_le_mul_of_nonneg_left hsum two_pos.le).trans_eq (by ring))
  have hT3_k' : T3_k_sq ≤ 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) * (tau ^ 2 + h ^ 4) := by
    have hm1 : C_T3_t ^ 2 * τk ^ 2 ≤ C_T3_t ^ 2 * (tau ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left hτk_sq (sq_nonneg _)
    have hm2 : C_T3_h ^ 2 * h ^ 4 ≤ C_T3_h ^ 2 * (tau ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left hh4_le (sq_nonneg _)
    have hsum := add_le_add hm1 hm2
    exact hT3_k.trans ((mul_le_mul_of_nonneg_left hsum two_pos.le).trans_eq (by ring))
  have hphi_rhs :
      C_phi * τk * (eHk_sq + e_prev_sq + dVk_sq + T2_k_sq) ≤
        C_phi * (A_hat * (4 / κ) + 4 / κ + C_V ^ 2 * 4 * (A_hat * (4 / κ) + 1)) * τk * W_prev +
          C_phi * (B_hat * 2 + C_V ^ 2 * 4 * (B_hat * 2 + 1 + 1) + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) *
            τk * (tau ^ 2 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [heHk_bound, he_prev_W, hdVk_bound, hT2_k'] :
        eHk_sq + e_prev_sq + dVk_sq + T2_k_sq ≤
          (A_hat * (4 / κ) + 4 / κ + C_V ^ 2 * 4 * (A_hat * (4 / κ) + 1)) * W_prev +
            (B_hat * 2 + C_V ^ 2 * 4 * (B_hat * 2 + 1 + 1) + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) *
              (tau ^ 2 + h ^ 4))
      (mul_nonneg hC_phi_nn hτk_pos.le)
    exact hm.trans_eq (by ring)
  have hR_rhs :
      C_R * τk * (eHk_sq + e_prev_sq + eR_prev_sq + T3_k_sq + τk ^ 2 + h ^ 4) ≤
        C_R * (A_hat * (4 / κ) + 4 / κ + 1) * τk * W_prev +
          C_R * (B_hat * 2 + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) * τk * (tau ^ 2 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [heHk_bound, he_prev_W, heR_prev_W, hT3_k', hτk_sq, hh4_le] :
        eHk_sq + e_prev_sq + eR_prev_sq + T3_k_sq + τk ^ 2 + h ^ 4 ≤
          (A_hat * (4 / κ) + 4 / κ + 1) * W_prev +
            (B_hat * 2 + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) * (tau ^ 2 + h ^ 4))
      (mul_nonneg hC_R_nn hτk_pos.le)
    exact hm.trans_eq (by ring)
  have hChat_match : (C_hat + 1) * τk * eR_curr_sq ≤ (C_hat + 1) * τk * W_curr :=
    mul_le_mul_of_nonneg_left heR_curr_W (by positivity)
  have hK_step_nn : 0 ≤ K_step := by dsimp [K_step]; positivity
  have hC_src1_nn : 0 ≤ C_src1 := by dsimp [C_src1]; positivity
  have hcomb : W_curr - W_prev ≤
      (C_hat + 1) * τk * W_curr + (K_step * τk * W_prev + C_src1 * τk * (tau ^ 2 + h ^ 4)) := by
    dsimp [W_curr, W_prev, K_step, C_src1]
    linarith only [hPk, hRk, hphi_rhs, hR_rhs, hChat_match]
  have habs := step_absorb_one_step hW_curr_nn
    (add_nonneg (mul_nonneg (mul_nonneg hK_step_nn hτk_pos.le) hW_prev_nn)
      (mul_nonneg (mul_nonneg hC_src1_nn hτk_pos.le) (by positivity)))
    (by positivity) hτ_hat_2 hcomb
  linarith only [habs, show 2 * ((C_hat + 1) * τk) * W_prev +
      2 * (K_step * τk * W_prev + C_src1 * τk * (tau ^ 2 + h ^ 4)) =
    2 * (C_hat + 1 + K_step) * τk * W_prev + 2 * C_src1 * τk * (tau ^ 2 + h ^ 4) by ring]

private theorem thm_ErrR_step3_one {τk tau h L κ A_hat B_hat C_V C_phi C₁ : ℝ}
    {C_T2_t C_T2_h U_prev U_curr eR_prev_sq e_prev_sq eHk_sq dVk ς_sq T2_k_sq : ℝ}
    (hτk_pos : 0 < τk) (hτk_le1 : τk ≤ 1) (hτk_tau : τk ≤ tau)
    (htau_pos : 0 < tau) (htau_le1 : tau ≤ 1)
    (hh_nn : 0 ≤ h) (hh_le_L : h ≤ L)
    (hA_hat_nn : 0 ≤ A_hat) (hB_hat_nn : 0 ≤ B_hat) (hC_V_nn : 0 ≤ C_V) (hC_phi_nn : 0 ≤ C_phi)
    (hU_prev_nn : 0 ≤ U_prev) (heR_prev_nn : 0 ≤ eR_prev_sq) (hκ_pos : 0 < κ)
    (he_prev_U : e_prev_sq ≤ (4 / κ) * U_prev)
    (heHk : eHk_sq ≤ A_hat * e_prev_sq + B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2)
    (hW_prev : U_prev + eR_prev_sq ≤ C₁ * (tau ^ 2 + h ^ 4))
    (hς_sq : ς_sq ≤ 4 * (eHk_sq + eR_prev_sq + τk ^ 2 + h ^ 4))
    (hdVk : |dVk| ≤ C_V * ς_sq)
    (hT2_k : T2_k_sq ≤ 2 * (C_T2_t ^ 2 * tau ^ 4 + C_T2_h ^ 2 * h ^ 4))
    (hPk_drop : U_curr - U_prev ≤ C_phi * τk * (eHk_sq + e_prev_sq + |dVk| ^ 2 + T2_k_sq)) :
    let C_ς := 4 * (A_hat * (4 / κ) * C₁ + B_hat * 2 + C₁ + 1 + 1)
    let C_dV2 := 2 * (C_V * C_ς) ^ 2 * (1 + L ^ 4)
    let C_src2 := C_phi * (B_hat * 2 + C_dV2 + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2))
    U_curr - U_prev ≤ C_phi * (A_hat * (4 / κ) + 4 / κ) * τk * U_prev +
      C_src2 * τk * (tau ^ 4 + h ^ 4) := by
  intro C_ς C_dV2 C_src2
  have hτk_4 : τk ^ 2 * (τk + h ^ 2) ^ 2 ≤ 2 * (tau ^ 4 + h ^ 4) := by
    have h2 := sq_add_two_le τk (h ^ 2)
    have hsq1 : τk ^ 2 ≤ 1 := by nlinarith only [hτk_pos.le, hτk_le1]
    have htau2 : τk ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hτk_pos.le hτk_tau 2
    have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg τk)
    have h_1 : τk ^ 2 * τk ^ 2 ≤ tau ^ 2 * tau ^ 2 :=
      mul_le_mul htau2 htau2 (sq_nonneg _) (sq_nonneg tau)
    have h_2 : τk ^ 2 * (h ^ 2) ^ 2 ≤ 1 * h ^ 4 :=
      mul_le_mul hsq1 (le_of_eq (by ring)) (by positivity) zero_le_one
    linarith only [hm, h_1, h_2, show tau ^ 2 * tau ^ 2 = tau ^ 4 by ring]
  have heHk_U : eHk_sq ≤ A_hat * (4 / κ) * U_prev + B_hat * 2 * (tau ^ 4 + h ^ 4) := by
    have h1 : A_hat * e_prev_sq ≤ A_hat * (4 / κ) * U_prev :=
      (mul_le_mul_of_nonneg_left he_prev_U hA_hat_nn).trans_eq (by ring)
    have h2' : B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2 ≤ B_hat * 2 * (tau ^ 4 + h ^ 4) :=
      calc B_hat * τk ^ 2 * (τk + h ^ 2) ^ 2 = B_hat * (τk ^ 2 * (τk + h ^ 2) ^ 2) := by ring
        _ ≤ B_hat * (2 * (tau ^ 4 + h ^ 4)) := mul_le_mul_of_nonneg_left hτk_4 hB_hat_nn
        _ = B_hat * 2 * (tau ^ 4 + h ^ 4) := by ring
    linarith only [heHk, h1, h2']
  have hdVk_sq : |dVk| ^ 2 ≤ C_dV2 * (tau ^ 4 + h ^ 4) := by
    have hU_le_W : U_prev ≤ U_prev + eR_prev_sq := by linarith only [heR_prev_nn]
    have heR_prev : eR_prev_sq ≤ C₁ * (tau ^ 2 + h ^ 4) := by linarith only [hU_prev_nn, hW_prev]
    have htau4_2 : tau ^ 4 ≤ tau ^ 2 := by
      have hsq : tau ^ 2 ≤ 1 := by nlinarith only [htau_pos.le, htau_le1]
      nlinarith only [hsq, sq_nonneg tau]
    have hτk_sq : τk ^ 2 ≤ tau ^ 2 + h ^ 4 :=
      (pow_le_pow_left₀ hτk_pos.le hτk_tau 2).trans
        (by linarith only [show (0 : ℝ) ≤ h ^ 4 by positivity])
    have hh4_le : h ^ 4 ≤ tau ^ 2 + h ^ 4 := by linarith only [sq_nonneg tau]
    have heHk_1 : eHk_sq ≤ (A_hat * (4 / κ) * C₁ + B_hat * 2) * (tau ^ 2 + h ^ 4) := by
      have h1 : A_hat * (4 / κ) * U_prev ≤ A_hat * (4 / κ) * (C₁ * (tau ^ 2 + h ^ 4)) :=
        mul_le_mul_of_nonneg_left (hU_le_W.trans hW_prev) (by positivity)
      have h2 : B_hat * 2 * (tau ^ 4 + h ^ 4) ≤ B_hat * 2 * (tau ^ 2 + h ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [htau4_2]) (by positivity)
      linarith only [heHk_U, h1, h2]
    have hς2 : ς_sq ≤ C_ς * (tau ^ 2 + h ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith only [heHk_1, heR_prev, hτk_sq, hh4_le] :
          eHk_sq + eR_prev_sq + τk ^ 2 + h ^ 4 ≤
            (A_hat * (4 / κ) * C₁ + B_hat * 2 + C₁ + 1 + 1) * (tau ^ 2 + h ^ 4))
        (by norm_num : (0 : ℝ) ≤ 4)
      dsimp [C_ς]; linarith only [hς_sq, hm]
    have hv1 : |dVk| ≤ (C_V * C_ς) * (tau ^ 2 + h ^ 4) :=
      hdVk.trans ((mul_le_mul_of_nonneg_left hς2 hC_V_nn).trans_eq (by ring))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hv1 2
    have h2 := sq_add_two_le (tau ^ 2) (h ^ 4)
    have hh8 : h ^ 8 ≤ L ^ 4 * h ^ 4 := by
      have h4 : h ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hh_nn hh_le_L 4
      have hm := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ h ^ 4)
      linarith only [hm, show h ^ 4 * h ^ 4 = h ^ 8 by ring]
    have hsum8 : (tau ^ 2 + h ^ 4) ^ 2 ≤ 2 * (1 + L ^ 4) * (tau ^ 4 + h ^ 4) := by
      have hp1 : 0 ≤ 2 * h ^ 4 := by positivity
      have hp2 : 0 ≤ 2 * L ^ 4 * tau ^ 4 := by positivity
      linarith only [h2, hh8, hp1, hp2, show (tau ^ 2) ^ 2 = tau ^ 4 by ring,
        show (h ^ 4) ^ 2 = h ^ 8 by ring, show 2 * (1 + L ^ 4) * (tau ^ 4 + h ^ 4) =
          2 * tau ^ 4 + 2 * L ^ 4 * tau ^ 4 + 2 * (L ^ 4 * h ^ 4 + h ^ 4) by ring]
    calc |dVk| ^ 2 ≤ ((C_V * C_ς) * (tau ^ 2 + h ^ 4)) ^ 2 := hsq
      _ = (C_V * C_ς) ^ 2 * (tau ^ 2 + h ^ 4) ^ 2 := by ring
      _ ≤ (C_V * C_ς) ^ 2 * (2 * (1 + L ^ 4) * (tau ^ 4 + h ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum8 (sq_nonneg _)
      _ = C_dV2 * (tau ^ 4 + h ^ 4) := by dsimp [C_dV2]; ring
  have hT2_2 : T2_k_sq ≤ 2 * (C_T2_t ^ 2 + C_T2_h ^ 2) * (tau ^ 4 + h ^ 4) := by
    have hm1 : C_T2_t ^ 2 * tau ^ 4 ≤ C_T2_t ^ 2 * (tau ^ 4 + h ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [show (0 : ℝ) ≤ h ^ 4 by positivity])
        (sq_nonneg _)
    have hm2 : C_T2_h ^ 2 * h ^ 4 ≤ C_T2_h ^ 2 * (tau ^ 4 + h ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [show (0 : ℝ) ≤ tau ^ 4 by positivity])
        (sq_nonneg _)
    exact hT2_k.trans ((mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) two_pos.le).trans_eq
      (by ring))
  have h_in : eHk_sq + e_prev_sq + |dVk| ^ 2 + T2_k_sq ≤
      (A_hat * (4 / κ) + 4 / κ) * U_prev +
        (B_hat * 2 + C_dV2 + 2 * (C_T2_t ^ 2 + C_T2_h ^ 2)) * (tau ^ 4 + h ^ 4) := by
    linarith only [heHk_U, he_prev_U, hdVk_sq, hT2_2]
  have hm := mul_le_mul_of_nonneg_left h_in (mul_nonneg hC_phi_nn hτk_pos.le)
  refine hPk_drop.trans (hm.trans_eq ?_)
  dsimp [C_src2]; ring

private theorem thm_ErrR_step2_gronwall (P : TemporalPartition) {N : ℕ} (h1N : 1 ≤ N)
    {tau h K_W1 cCoeff C_src1 : ℝ} (htau_pos : 0 < tau) (htau_le1 : tau ≤ 1)
    (hK_W1_pos : 0 < K_W1) (hc_nn : 0 ≤ cCoeff) (hC_src1_nn : 0 ≤ C_src1)
    {W : ℕ → ℝ} (hW1 : W 1 ≤ K_W1 * (tau ^ 4 + h ^ 4))
    (hW_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ W n)
    (hstep : ∀ k, 2 ≤ k → k ≤ N →
      W k - W (k - 1) ≤ cCoeff * P.τ k * W (k - 1) + C_src1 * P.τ k * (tau ^ 2 + h ^ 4)) :
    let C₁ := (K_W1 + C_src1 * P.time N) * Real.exp (cCoeff * P.time N) + 1
    0 < C₁ ∧ ∀ n, 1 ≤ n → n ≤ N → W n ≤ C₁ * (tau ^ 2 + h ^ 4) := by
  intro C₁
  let A₁ : ℕ → ℝ := fun n ↦ W 1 + C_src1 * P.time n * (tau ^ 2 + h ^ 4)
  let c₁ : ℕ → ℝ := fun k ↦ cCoeff * P.τ k
  have hA₁_nn : 0 ≤ A₁ 1 := by
    have := hW_nn 1 le_rfl h1N; have := P.time_nonneg 1; dsimp [A₁]; positivity
  have hA₁_mono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ N → A₁ m ≤ A₁ n := fun m n _ hmn _ ↦ by
    dsimp [A₁]
    have htm : P.time m ≤ P.time n := by
      rw [TemporalPartition.time_def, TemporalPartition.time_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun k hk _ ↦
        (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htm hC_src1_nn)
      (by positivity : 0 ≤ tau ^ 2 + h ^ 4)]
  have hc₁_nn : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ c₁ k := fun k hk2 _ ↦
    mul_nonneg hc_nn (P.τ_pos k (by omega)).le
  have hW_gron : ∀ n, 1 ≤ n → n ≤ N →
      W n ≤ A₁ n + ∑ k ∈ Finset.Icc 2 n, c₁ k * W (k - 1) := fun n hn1 hnN ↦ by
    have hsum : W n - W 1 ≤ ∑ k ∈ Finset.Icc 2 n, (c₁ k * W (k - 1) +
        C_src1 * P.τ k * (tau ^ 2 + h ^ 4)) := by
      rw [← sum_Icc_two_sub_pred W hn1]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).1
      have hkN := (Finset.mem_Icc.mp hk).2.trans hnN
      exact hstep k hk2 hkN
    rw [Finset.sum_add_distrib] at hsum
    have htime : ∑ k ∈ Finset.Icc 2 n, C_src1 * P.τ k * (tau ^ 2 + h ^ 4) ≤
        C_src1 * P.time n * (tau ^ 2 + h ^ 4) := by
      have hsub : ∑ k ∈ Finset.Icc 2 n, P.τ k ≤ P.time n := by
        rw [TemporalPartition.time_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun k hk _ ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
      have heq : ∑ k ∈ Finset.Icc 2 n, C_src1 * P.τ k * (tau ^ 2 + h ^ 4) =
          C_src1 * (∑ k ∈ Finset.Icc 2 n, P.τ k) * (tau ^ 2 + h ^ 4) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hC_src1_nn) (by positivity)
    dsimp [A₁]; linarith only [hsum, htime]
  have hgron := variable_step_explicit_gronwall hc₁_nn hA₁_nn hA₁_mono hW_gron
  have hTimeN := P.time_nonneg N
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨hC₁_pos, fun n hn1 hnN ↦ ?_⟩
  have htau4_2 : tau ^ 4 ≤ tau ^ 2 := by
    have hsq : tau ^ 2 ≤ 1 := by nlinarith only [htau_pos.le, htau_le1]
    nlinarith only [hsq, sq_nonneg tau]
  have htn : P.time n ≤ P.time N := by
    rw [TemporalPartition.time_def, TemporalPartition.time_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN) fun k hk _ ↦
      (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
  have hAn : A₁ n ≤ (K_W1 + C_src1 * P.time N) * (tau ^ 2 + h ^ 4) := by
    have hw1 : W 1 ≤ K_W1 * (tau ^ 2 + h ^ 4) :=
      hW1.trans (mul_le_mul_of_nonneg_left (by linarith only [htau4_2]) hK_W1_pos.le)
    have hm : C_src1 * P.time n * (tau ^ 2 + h ^ 4) ≤
        C_src1 * P.time N * (tau ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htn hC_src1_nn) (by positivity)
    dsimp [A₁]; linarith only [hw1, hm]
  have hexp : Real.exp (∑ k ∈ Finset.Icc 2 n, c₁ k) ≤ Real.exp (cCoeff * P.time N) := by
    refine Real.exp_le_exp.mpr ?_
    have hsub : ∑ k ∈ Finset.Icc 2 n, P.τ k ≤ P.time N := by
      rw [TemporalPartition.time_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) hnN)
        fun k hk _ ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
    have heq : ∑ k ∈ Finset.Icc 2 n, c₁ k = cCoeff * ∑ k ∈ Finset.Icc 2 n, P.τ k := by
      dsimp [c₁]; rw [Finset.mul_sum]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsub hc_nn
  have hmul := mul_le_mul hAn hexp (Real.exp_pos _).le (by positivity)
  have hpad : 0 ≤ tau ^ 2 + h ^ 4 := by positivity
  calc W n ≤ A₁ n * Real.exp (∑ k ∈ Finset.Icc 2 n, c₁ k) := hgron n hn1 hnN
    _ ≤ (K_W1 + C_src1 * P.time N) * (tau ^ 2 + h ^ 4) * Real.exp (cCoeff * P.time N) := hmul
    _ ≤ C₁ * (tau ^ 2 + h ^ 4) := by dsimp [C₁]; nlinarith only [hpad]

private theorem thm_ErrR_step3_gronwall (P : TemporalPartition) {N : ℕ}
    {tau h K_W1 cCoeff C_src2 : ℝ}
    (hK_W1_nn : 0 ≤ K_W1) (hc_nn : 0 ≤ cCoeff) (hC_src2_nn : 0 ≤ C_src2)
    {U : ℕ → ℝ} (hU1 : U 1 ≤ K_W1 * (tau ^ 4 + h ^ 4))
    (hstep : ∀ k, 2 ≤ k → k ≤ N →
      U k - U (k - 1) ≤ cCoeff * P.τ k * U (k - 1) + C_src2 * P.τ k * (tau ^ 4 + h ^ 4)) :
    let C₂ := (K_W1 + C_src2 * P.time N) * Real.exp (cCoeff * P.time N) + 1
    0 < C₂ ∧ ∀ n, 1 ≤ n → n ≤ N → U n ≤ C₂ * (tau ^ 4 + h ^ 4) := by
  intro C₂
  let A₂ : ℕ → ℝ := fun n ↦ K_W1 * (tau ^ 4 + h ^ 4) + C_src2 * P.time n * (tau ^ 4 + h ^ 4)
  let c₂ : ℕ → ℝ := fun k ↦ cCoeff * P.τ k
  have hA₂_nn : 0 ≤ A₂ 1 := by have := P.time_nonneg 1; dsimp [A₂]; positivity
  have hA₂_mono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ N → A₂ m ≤ A₂ n := fun m n _ hmn _ ↦ by
    dsimp [A₂]
    have htm : P.time m ≤ P.time n := by
      rw [TemporalPartition.time_def, TemporalPartition.time_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun k hk _ ↦
        (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htm hC_src2_nn)
      (by positivity : 0 ≤ tau ^ 4 + h ^ 4)]
  have hc₂_nn : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ c₂ k := fun k hk2 _ ↦
    mul_nonneg hc_nn (P.τ_pos k (by omega)).le
  have hU_gron : ∀ n, 1 ≤ n → n ≤ N →
      U n ≤ A₂ n + ∑ k ∈ Finset.Icc 2 n, c₂ k * U (k - 1) := fun n hn1 hnN ↦ by
    have hsum : U n - U 1 ≤ ∑ k ∈ Finset.Icc 2 n, (c₂ k * U (k - 1) +
        C_src2 * P.τ k * (tau ^ 4 + h ^ 4)) := by
      rw [← sum_Icc_two_sub_pred U hn1]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).1
      have hkN := (Finset.mem_Icc.mp hk).2.trans hnN
      exact hstep k hk2 hkN
    rw [Finset.sum_add_distrib] at hsum
    have htime : ∑ k ∈ Finset.Icc 2 n, C_src2 * P.τ k * (tau ^ 4 + h ^ 4) ≤
        C_src2 * P.time n * (tau ^ 4 + h ^ 4) := by
      have hsub : ∑ k ∈ Finset.Icc 2 n, P.τ k ≤ P.time n := by
        rw [TemporalPartition.time_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun k hk _ ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
      have heq : ∑ k ∈ Finset.Icc 2 n, C_src2 * P.τ k * (tau ^ 4 + h ^ 4) =
          C_src2 * (∑ k ∈ Finset.Icc 2 n, P.τ k) * (tau ^ 4 + h ^ 4) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hC_src2_nn) (by positivity)
    dsimp [A₂]; linarith only [hU1, hsum, htime]
  have hgron := variable_step_explicit_gronwall hc₂_nn hA₂_nn hA₂_mono hU_gron
  have hTimeN := P.time_nonneg N
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨hC₂_pos, fun n hn1 hnN ↦ ?_⟩
  have htn : P.time n ≤ P.time N := by
    rw [TemporalPartition.time_def, TemporalPartition.time_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN) fun k hk _ ↦
      (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
  have hAn : A₂ n ≤ (K_W1 + C_src2 * P.time N) * (tau ^ 4 + h ^ 4) := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htn hC_src2_nn)
      (by positivity : 0 ≤ tau ^ 4 + h ^ 4)
    dsimp [A₂]; linarith only [hm]
  have hexp : Real.exp (∑ k ∈ Finset.Icc 2 n, c₂ k) ≤ Real.exp (cCoeff * P.time N) := by
    refine Real.exp_le_exp.mpr ?_
    have hsub : ∑ k ∈ Finset.Icc 2 n, P.τ k ≤ P.time N := by
      rw [TemporalPartition.time_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) hnN)
        fun k hk _ ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
    have heq : ∑ k ∈ Finset.Icc 2 n, c₂ k = cCoeff * ∑ k ∈ Finset.Icc 2 n, P.τ k := by
      dsimp [c₂]; rw [Finset.mul_sum]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsub hc_nn
  have hmul := mul_le_mul hAn hexp (Real.exp_pos _).le (by positivity)
  have hpad : 0 ≤ tau ^ 4 + h ^ 4 := by positivity
  calc U n ≤ A₂ n * Real.exp (∑ k ∈ Finset.Icc 2 n, c₂ k) := hgron n hn1 hnN
    _ ≤ (K_W1 + C_src2 * P.time N) * (tau ^ 4 + h ^ 4) * Real.exp (cCoeff * P.time N) := hmul
    _ ≤ C₂ * (tau ^ 4 + h ^ 4) := by dsimp [C₂]; nlinarith only [hpad]

/-- **Theorem `thm:ErrR` (Appendix `App:C`, \eqref{thmErrR:1} and \eqref{thmErrR:2})**:
Under the conditions of Theorems `thm:MBP_2`--`thm:energy_2`, assumptions (**A1**)--(**A2**),
smooth exact solution regularity `D : ContinuousAllenCahnData`, and temporal stepsize conditions
$\tau_1^3 \le \tau^4$ ($\tau_1 \le \tau^{4/3}$) and $\tau_n \le \hat{\tau}$ (with
$\tau = \max_{1 \le k \le N} \tau_k$), the variable-step BDF2-sESAV-I scheme with
$\phi^0 = \phi_{\mathrm{init}}$ admits constants $C_1, C_2 > 0$ independent of
$(P, M, N, h, \phi, \hat{\phi}, R)$ (depending only on continuous/domain/scheme parameters
and $T$) satisfying:
1. First-order convergence in $R$ together with $H^1$ error estimate \eqref{thmErrR:1}:
   $\langle G[\nabla_\tau e_\phi^n], 1 \rangle + \frac{\kappa}{4} \|e_\phi^n\|^2 +
   \frac{\varepsilon^2}{2} \|\nabla_h e_\phi^n\|^2 + |e_R^n|^2 \le C_1 (\tau^2 + h^4)$;
2. Second-order $H^1$-norm error estimate \eqref{thmErrR:2}:
   $\langle G[\nabla_\tau e_\phi^n], 1 \rangle + \frac{\kappa}{4} \|e_\phi^n\|^2 +
   \frac{\varepsilon^2}{2} \|\nabla_h e_\phi^n\|^2 \le C_2 (\tau^4 + h^4)$. -/
theorem thm_ErrR {L T δ η ε κ β Kbar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864)
    (hη0 : 0 < η) (hη1 : η < 1)
    {F f f' V : ℝ → ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (hMBP : HasSignMBP f β) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ)
    (hκ : 0 < κ) (hV1 : AuxCutoffA1 V) (hV2 : AuxCutoffA2 V) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      1 ≤ N → 0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      (∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ) →
      (∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η) →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
        (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
          ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) →
      P.τ 1 ^ 3 ≤ P.maxTau N ^ 4 →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ thm_ErrR_threshold L β κ Kbar D.M_t1 δ) →
      ∀ {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ},
      IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R →
      ϕ 0 = gridSample h D.ϕ 0 →
      ∀ n, 1 ≤ n → n ≤ N →
        (bdf2GridEnergyAux P (4.864 - δ) h (nablaTau (ePhi P h D.ϕ ϕ)) n +
            (κ / 4) * discreteL2Norm h (ePhi P h D.ϕ ϕ n) ^ 2 +
            (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ePhi P h D.ϕ ϕ n))
              (discreteGrad2D M h (ePhi P h D.ϕ ϕ n)) +
            |eR P D.RExact R n| ^ 2 ≤
          C₁ * (P.maxTau N ^ 2 + h ^ 4)) ∧
        (bdf2GridEnergyAux P (4.864 - δ) h (nablaTau (ePhi P h D.ϕ ϕ)) n +
            (κ / 4) * discreteL2Norm h (ePhi P h D.ϕ ϕ n) ^ 2 +
            (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ePhi P h D.ϕ ϕ n))
              (discreteGrad2D M h (ePhi P h D.ϕ ϕ n)) ≤
          C₂ * (P.maxTau N ^ 4 + h ^ 4)) := by
  have hL_pos := D.hL
  have hT_nn := D.hT
  have hε_pos := D.hε
  have hKbar_nn := D.hKbar
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (D.mbp_bound 0 ⟨le_rfl, hT_nn⟩ 0 0)
  obtain ⟨M_R, hM_R_eq⟩ : ∃ x : ℝ,
      x = ε ^ 2 * L ^ 2 * (L ^ 3 * D.M_x4) ^ 2 + L ^ 2 * Kbar := ⟨_, rfl⟩
  obtain ⟨C_V, hC_V_pos, hV_raw⟩ := estig_bound (M_R := M_R) D.toEstigData hV1
  obtain ⟨C_phi, hC_phi_pos, hEst_phi⟩ := step_energy_phi_estimate hδ0 hδ1 hκ D
  obtain ⟨C_R, hC_R_pos, hEst_R⟩ := step_energy_R_estimate hδ0 hκ D hV2 hC_V_pos
  obtain ⟨C_T1, hC_T1_eq⟩ : ∃ x : ℝ,
      x = max (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) (ε ^ 2 * D.M_x4 / 6) := ⟨_, rfl⟩
  have hC_T1_nn : 0 ≤ C_T1 := by
    have := D.M_x4_nonneg
    rw [hC_T1_eq]
    exact le_max_of_le_right (by positivity)
  obtain ⟨C_hat1, hC_hat1_eq⟩ : ∃ x : ℝ,
      x = 1 + (κ + Kbar) * thm_ErrR_threshold L β κ Kbar D.M_t1 δ := ⟨_, rfl⟩
  obtain ⟨A_hat, hA_hat_eq⟩ : ∃ x : ℝ, x = C_hat1 ^ 2 * 2 := ⟨_, rfl⟩
  obtain ⟨B_hat, hB_hat_eq⟩ : ∃ x : ℝ, x = 2 * L ^ 2 * C_T1 ^ 2 := ⟨_, rfl⟩
  have hA_hat_nn : 0 ≤ A_hat := by rw [hA_hat_eq]; positivity
  have hB_hat_nn : 0 ≤ B_hat := by rw [hB_hat_eq]; positivity
  obtain ⟨C_hat, hC_hat_eq⟩ : ∃ x : ℝ,
      x = (128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ := ⟨_, rfl⟩
  have hChat_nn : 0 ≤ C_hat := by rw [hC_hat_eq]; positivity
  obtain ⟨C_0h, hC_0h_eq⟩ : ∃ x : ℝ, x = (L ^ 2 * D.M_F2 / 6) ^ 2 := ⟨_, rfl⟩
  have hC_0h_nn : 0 ≤ C_0h := by rw [hC_0h_eq]; positivity
  obtain ⟨C_T2_tL, hC_T2_tL_eq⟩ : ∃ x : ℝ,
      x = L * max (D.M_t2 / 2) (4 * (D.M_t3 / 6)) := ⟨_, rfl⟩
  obtain ⟨C_T2_hL, hC_T2_hL_eq⟩ : ∃ x : ℝ, x = L * (ε ^ 2 * D.M_x4 / 6) := ⟨_, rfl⟩
  obtain ⟨C_T3_t, hC_T3_t_eq⟩ : ∃ x : ℝ,
      x = L ^ 2 * (Kbar * D.M_t2 + Kbar * D.M_t1 ^ 2) / 2 + L ^ 2 * Kbar * (D.M_t2 / 2) :=
    ⟨_, rfl⟩
  obtain ⟨C_T3_h, hC_T3_h_eq⟩ : ∃ x : ℝ, x = L ^ 2 * D.M_ft2 / 6 := ⟨_, rfl⟩
  obtain ⟨C_dV1, hC_dV1_eq⟩ : ∃ x : ℝ,
      x = C_V ^ 2 * 4 * (2 * B_hat + C_0h + 1 + 1) := ⟨_, rfl⟩
  have hC_dV1_nn : 0 ≤ C_dV1 := by rw [hC_dV1_eq]; positivity
  obtain ⟨C_phi_rhs1, hC_phi_rhs1_eq⟩ : ∃ x : ℝ,
      x = C_phi * (2 * B_hat + C_dV1 + 2 * (C_T2_tL ^ 2 + C_T2_hL ^ 2)) := ⟨_, rfl⟩
  have hC_phi_rhs1_nn : 0 ≤ C_phi_rhs1 := by rw [hC_phi_rhs1_eq]; positivity
  obtain ⟨C_R_rhs1, hC_R_rhs1_eq⟩ : ∃ x : ℝ,
      x = C_R * (2 * B_hat + C_0h + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) := ⟨_, rfl⟩
  have hC_R_rhs1_nn : 0 ≤ C_R_rhs1 := by rw [hC_R_rhs1_eq]; positivity
  obtain ⟨K_W1, hK_W1_eq⟩ : ∃ x : ℝ,
      x = 2 * (C_0h + C_phi_rhs1 + C_R_rhs1 + 1) := ⟨_, rfl⟩
  have hK_W1_pos : 0 < K_W1 := by rw [hK_W1_eq]; positivity
  obtain ⟨K_step, hK_step_eq⟩ : ∃ x : ℝ,
      x = C_phi * (A_hat * (4 / κ) + 4 / κ + C_V ^ 2 * 4 * (A_hat * (4 / κ) + 1)) +
        C_R * (A_hat * (4 / κ) + 4 / κ + 1) := ⟨_, rfl⟩
  obtain ⟨C_src1, hC_src1_eq⟩ : ∃ x : ℝ,
      x = C_phi * (B_hat * 2 + C_V ^ 2 * 4 * (B_hat * 2 + 1 + 1) +
          2 * (C_T2_tL ^ 2 + C_T2_hL ^ 2)) +
        C_R * (B_hat * 2 + 2 * (C_T3_t ^ 2 + C_T3_h ^ 2) + 1 + 1) := ⟨_, rfl⟩
  have hK_step_nn : 0 ≤ K_step := by rw [hK_step_eq]; positivity
  have hC_src1_nn : 0 ≤ C_src1 := by rw [hC_src1_eq]; positivity
  obtain ⟨C₁, hC₁_eq⟩ : ∃ x : ℝ,
      x = (K_W1 + 2 * C_src1 * T) * Real.exp (2 * (C_hat + 1 + K_step) * T) + 1 := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; positivity
  obtain ⟨C_ς, hC_ς_eq⟩ : ∃ x : ℝ,
      x = 4 * (A_hat * (4 / κ) * C₁ + B_hat * 2 + C₁ + 1 + 1) := ⟨_, rfl⟩
  obtain ⟨C_dV2, hC_dV2_eq⟩ : ∃ x : ℝ,
      x = 2 * (C_V * C_ς) ^ 2 * (1 + L ^ 4) := ⟨_, rfl⟩
  have hC_dV2_nn : 0 ≤ C_dV2 := by rw [hC_dV2_eq]; positivity
  obtain ⟨C_src2, hC_src2_eq⟩ : ∃ x : ℝ,
      x = C_phi * (B_hat * 2 + C_dV2 + 2 * (C_T2_tL ^ 2 + C_T2_hL ^ 2)) := ⟨_, rfl⟩
  have hC_src2_nn : 0 ≤ C_src2 := by rw [hC_src2_eq]; positivity
  obtain ⟨C₂, hC₂_eq⟩ : ∃ x : ℝ,
      x = (K_W1 + C_src2 * T) * Real.exp (C_phi * (A_hat * (4 / κ) + 4 / κ) * T) + 1 := ⟨_, rfl⟩
  have hC₂_pos : 0 < C₂ := by rw [hC₂_eq]; positivity
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, ?_⟩
  intro P M N _ h h1N hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat ϕ ϕHat R hsol hinit
  let tau : ℝ := P.maxTau N
  have htau_pos : 0 < tau := P.maxTau_pos h1N
  have htau_le1 : tau ≤ 1 := (P.maxTau_le h1N hτ_hat).trans (thm_ErrR_threshold_le_one hκ.le)
  have hτ_max : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ tau := fun n hn1 hnN ↦ P.le_maxTau hn1 hnN
  have hh_le_L : h ≤ L := calc
    h ≤ (M : ℝ) * h := le_mul_of_one_le_left hh.le (by exact_mod_cast NeZero.pos M)
    _ = L := hLM.symm
  have hrmax_nn : 0 ≤ 4.864 - δ := by linarith only [hδ1]
  have hinit_mbp : linftyNorm (ϕ 0) ≤ β := by
    rw [hinit, ← P.time_zero]
    exact D.gridSample_mbp h (time_mem_Icc_T P (Nat.zero_le N) hTN)
  have hmbp := bdf2_sESAV1_mbp P hη0 hη1 hMBP D.f_cont
    (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) hκ hbound hV2 hε_pos hh hη_lb
    hτ_mbp hsol hinit_mbp
  have hphi_mbp : ∀ k, k ≤ N → linftyNorm (ϕ k) ≤ β := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hinit_mbp
    · exact (hmbp k hk1 hk).1
  have hhat_mbp : ∀ k, 1 ≤ k → k ≤ N → linftyNorm (ϕHat k) ≤ β := fun k hk1 hkN ↦ by
    have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 k hk1 hkN
    rw [isBDF2sESAV1AtStep_def] at hstep
    exact bdf1_predictor_mbp hMBP D.f_cont
      (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) hκ hbound (P.τ_pos k hk1)
      hstep.1 (hphi_mbp (k - 1) (by omega))
  have hed := bdf2_sESAV1_R_and_grad_bounded P hδ0 hδ1 hκ.le F f V hr_ed hsol
  have hE0_le : discreteOrigEnergy M ε h F (ϕ 0) ≤ M_R := by
    rw [hinit, hM_R_eq]
    exact D.discreteOrigEnergy_gridSample_zero_le hh hLM
  have hV_est : ∀ n, 1 ≤ n → n ≤ N →
      |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1| ≤
        C_V * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
          (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2) := fun n hn1 hnN ↦
    hV_raw P hh hLM hTN ϕHat R hn1 hnN
      ((hed (n - 1) (by omega)).2.trans hE0_le) (hhat_mbp n hn1 hnN)
  have hEst_phi_P := hEst_phi P hh hLM hTN hr_ed hsol hphi_mbp hhat_mbp
  have hEst_R_P := hEst_R P hh hLM hTN hsol hphi_mbp hhat_mbp hV_est
  let e := ePhi P h D.ϕ ϕ
  have he0 : e 0 = 0 := by
    simp only [e, ePhi_def, P.time_zero, hinit, sub_self]
  have heR0 : |eR P D.RExact R 0| ≤ (L ^ 2 * D.M_F2 / 6) * h ^ 2 := by
    rw [eR_def, P.time_zero, (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.1,
      hinit, abs_sub_comm]
    exact D.quad_potential_error_le hh hLM (time_mem_Icc_T P (Nat.zero_le N) hTN)
  have heR0_sq : |eR P D.RExact R 0| ^ 2 ≤ C_0h * h ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg _) heR0 2).trans_eq (by rw [hC_0h_eq]; ring)
  have heH_sq : ∀ n, 1 ≤ n → n ≤ N →
      discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) ^ 2 ≤
        A_hat * discreteL2Norm h (e (n - 1)) ^ 2 +
          B_hat * P.τ n ^ 2 * (P.τ n + h ^ 2) ^ 2 := fun n hn1 hnN ↦ by
    have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 n hn1 hnN
    rw [isBDF2sESAV1AtStep_def] at hstep
    have hl2 := estihat_l2_bound D.toPredData P hh hLM hTN hκ.le ϕ ϕHat hn1 hnN hstep.1
      (hphi_mbp (n - 1) (by omega))
    dsimp only at hl2
    have hτn : 0 < P.τ n := P.τ_pos n hn1
    have h1κ : 1 ≤ 1 + κ * P.τ n := by linarith only [mul_nonneg hκ.le hτn.le]
    have hfrac : (1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n) ≤ C_hat1 := by
      refine (div_le_self (by positivity) h1κ).trans ?_
      rw [hC_hat1_eq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hτ_hat n hn1 hnN)
        (add_nonneg hκ.le hKbar_nn))
    have hnorm_le : discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) ≤
        C_hat1 * discreteL2Norm h (e (n - 1)) + L * C_T1 * P.τ n * (P.τ n + h ^ 2) :=
      hl2.trans (add_le_add (mul_le_mul_of_nonneg_right hfrac (discreteL2Norm_nonneg _ _))
        (by rw [hC_T1_eq]; exact le_rfl))
    have hsq := pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hnorm_le 2
    have h2 := sq_add_two_le (C_hat1 * discreteL2Norm h (e (n - 1)))
      (L * C_T1 * P.τ n * (P.τ n + h ^ 2))
    exact (hsq.trans h2).trans_eq (by rw [hA_hat_eq, hB_hat_eq]; ring)
  let U : ℕ → ℝ := errU P δ ε h κ D.ϕ ϕ
  let W : ℕ → ℝ := errW P δ ε h κ D.ϕ D.RExact ϕ R
  have hU_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ U n := fun n hn1 _ ↦
    errU_nonneg P hrmax_nn hκ.le D.ϕ ϕ hn1
  have hW_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ W n := fun n hn1 _ ↦
    errW_nonneg P hrmax_nn hκ.le D.ϕ D.RExact ϕ R hn1
  have hW_zero_terms :
      discreteL2Norm h (e 0) ^ 2 = 0 ∧
        discreteVecInner h (discreteGrad2D M h (e 0)) (discreteGrad2D M h (e 0)) = 0 := by
    rw [he0, discreteL2Norm_zero, sq, mul_zero, discreteGrad2D_def]
    have hgx : discreteGradX2D M h (0 : GridFunc M) = 0 := by
      ext ⟨i, j⟩; simp [discreteGradX2D_apply]
    have hgy : discreteGradY2D M h (0 : GridFunc M) = 0 := by
      ext ⟨i, j⟩; simp [discreteGradY2D_apply]
    rw [hgx, hgy, discreteVecInner_def, discreteInner_zero_left, add_zero]
    exact ⟨rfl, rfl⟩
  have hτ_hat_1 : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ 1 / (8 * κ * (L * D.M_t1) ^ 2 + 1) :=
    fun n hn1 hnN ↦ (hτ_hat n hn1 hnN).trans (thm_ErrR_threshold_le_left L β κ Kbar D.M_t1 δ)
  have hτ_hat_2 : ∀ n, 1 ≤ n → n ≤ N → (C_hat + 1) * P.τ n ≤ 1 / 2 := fun n hn1 hnN ↦ by
    have hle := (hτ_hat n hn1 hnN).trans (thm_ErrR_threshold_le_right L β κ Kbar D.M_t1 δ)
    rw [hC_hat_eq]
    have hc_pos : 0 < 2 * ((128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ + 1) := by
      positivity
    rw [le_div_iff₀ hc_pos] at hle
    linarith only [hle]
  have hτ_le1 : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ 1 :=
    fun n hn1 hnN ↦ (hτ_max n hn1 hnN).trans htau_le1
  have hT2_sq := truncErr2_sq_bounds D P hh hLM hTN hτ_max
  dsimp only at hT2_sq
  have hT2_1 : discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1) ^ 2 ≤
      2 * (C_T2_tL ^ 2 * P.τ 1 ^ 2 + C_T2_hL ^ 2 * h ^ 4) :=
    ((hT2_sq 1 le_rfl h1N).1 rfl).trans_eq (by rw [hC_T2_tL_eq, hC_T2_hL_eq]; ring)
  have hT2_k : ∀ k, 2 ≤ k → k ≤ N →
      discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ k) ^ 2 ≤
        2 * (C_T2_tL ^ 2 * tau ^ 4 + C_T2_hL ^ 2 * h ^ 4) := fun k hk2 hkN ↦
    ((hT2_sq k (by omega) hkN).2 hk2).trans_eq (by rw [hC_T2_tL_eq, hC_T2_hL_eq]; ring)
  have hV_sq_raw : ∀ n, 1 ≤ n → n ≤ N →
      |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1| ^ 2 ≤
        C_V ^ 2 * 4 * (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := fun n hn1 hnN ↦ by
    have h1 := (hV_est n hn1 hnN).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_V_pos.le)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hς := estigVarsigma_sq_le P h D.ϕ D.RExact ϕHat R n
    exact (hsq.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hς (sq_nonneg C_V)).trans_eq (by ring))
  -- Step 1: Bound W 1 <= K_W1 * (tau ^ 4 + h ^ 4)
  have hW1 : W 1 ≤ K_W1 * (tau ^ 4 + h ^ 4) := by
    have hP1 := hEst_phi_P 1 le_rfl h1N
    have hR1 := hEst_R_P 1 le_rfl h1N (hτ_hat_1 1 le_rfl h1N)
    dsimp only at hP1 hR1
    simp only [Nat.sub_self, ↓reduceIte] at hP1 hR1
    have hw0_1 : discreteL2Norm h (ePhi P h D.ϕ ϕ 0) ^ 2 = 0 := hW_zero_terms.1
    have hw0_2 :
        discreteVecInner h (discreteGrad2D M h (ePhi P h D.ϕ ϕ 0))
          (discreteGrad2D M h (ePhi P h D.ϕ ϕ 0)) = 0 := hW_zero_terms.2
    have hP1' : U 1 +
        ((δ / (64 * P.τ 1)) * discreteL2Norm h (nablaTau e 1) ^ 2 +
          (κ / 2) * discreteL2Norm h (nablaTau e 1) ^ 2) ≤
        C_phi * P.τ 1 *
          (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat 1) ^ 2 +
            |V (gDiscrete h F (ϕHat 1) (R 0)) - 1| ^ 2 +
            discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ 1) ^ 2) := by
      rw [hw0_1, hw0_2] at hP1
      exact (le_of_eq (by dsimp [U, errU, e]; ring)).trans
        (hP1.trans_eq (by ring))
    have hR1' : |eR P D.RExact R 1| ^ 2 - |eR P D.RExact R 0| ^ 2 ≤
        (C_hat + 1) * P.τ 1 * |eR P D.RExact R 1| ^ 2 +
          ((δ / (64 * P.τ 1)) * discreteL2Norm h (nablaTau e 1) ^ 2 +
            (κ / 2) * discreteL2Norm h (nablaTau e 1) ^ 2) +
          C_R * P.τ 1 *
            (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat 1) ^ 2 + |eR P D.RExact R 0| ^ 2 +
              |truncErr3 P h M f D.ϕ D.RExact 1| ^ 2 + P.τ 1 ^ 2 + h ^ 4) := by
      rw [hw0_1] at hR1
      exact hR1.trans_eq (by rw [hC_hat_eq]; dsimp [e]; ring)
    have heH1 := heH_sq 1 le_rfl h1N
    rw [Nat.sub_self, hW_zero_terms.1, mul_zero, zero_add] at heH1
    have hV1 := hV_sq_raw 1 le_rfl h1N
    simp only [Nat.sub_self] at hV1
    have hT3_1 := truncErr3_sq_bound D P hh hLM hTN le_rfl h1N
    dsimp only at hT3_1
    rw [← hC_T3_t_eq, ← hC_T3_h_eq] at hT3_1
    have hStep1 := (thm_ErrR_step1 (C_0h := C_0h) (C_T2_t := C_T2_tL) (C_T2_h := C_T2_hL)
      (C_T3_t := C_T3_t) (C_T3_h := C_T3_h) (P.τ_pos 1 le_rfl) (hτ_le1 1 le_rfl h1N)
      htau_pos hτ_1 hB_hat_nn hC_phi_pos.le hC_R_pos.le hChat_nn hC_0h_nn
      (hτ_hat_2 1 le_rfl h1N) (hU_nn 1 le_rfl h1N) (sq_nonneg _) (sq_nonneg _)
      heH1 heR0_sq hV1 hT2_1 hT3_1 hP1' hR1').2
    rwa [← hC_dV1_eq, ← hC_phi_rhs1_eq, ← hC_R_rhs1_eq, ← hK_W1_eq] at hStep1
  -- Step 2: First-order bound for W n (\eqref{thmErrR:1})
  have hW_step1 : ∀ k, 2 ≤ k → k ≤ N →
      W k - W (k - 1) ≤ 2 * (C_hat + 1 + K_step) * P.τ k * W (k - 1) +
        2 * C_src1 * P.τ k * (tau ^ 2 + h ^ 4) := fun k hk2 hkN ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_prev1 : 1 ≤ k - 1 := by omega
    have hk_ne1 : k ≠ 1 := by omega
    have hPk := hEst_phi_P k hk1 hkN
    have hRk := hEst_R_P k hk1 hkN (hτ_hat_1 k hk1 hkN)
    dsimp only at hPk hRk
    simp only [hk_ne1, ↓reduceIte] at hPk
    have hPk' : U k - U (k - 1) +
        ((δ / (64 * P.τ k)) * discreteL2Norm h (nablaTau e k) ^ 2 +
          (κ / 2) * discreteL2Norm h (nablaTau e k) ^ 2) ≤
        C_phi * P.τ k *
          (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat k) ^ 2 + discreteL2Norm h (e (k - 1)) ^ 2 +
            |V (gDiscrete h F (ϕHat k) (R (k - 1))) - 1| ^ 2 +
            discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ k) ^ 2) :=
      (le_of_eq (by dsimp [U, errU, e]; ring)).trans hPk
    have hRk' : |eR P D.RExact R k| ^ 2 - |eR P D.RExact R (k - 1)| ^ 2 ≤
        (C_hat + 1) * P.τ k * |eR P D.RExact R k| ^ 2 +
          ((δ / (64 * P.τ k)) * discreteL2Norm h (nablaTau e k) ^ 2 +
            (κ / 2) * discreteL2Norm h (nablaTau e k) ^ 2) +
          C_R * P.τ k *
            (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat k) ^ 2 + discreteL2Norm h (e (k - 1)) ^ 2 +
              |eR P D.RExact R (k - 1)| ^ 2 + |truncErr3 P h M f D.ϕ D.RExact k| ^ 2 +
              P.τ k ^ 2 + h ^ 4) :=
      hRk.trans_eq (by rw [hC_hat_eq]; dsimp [e]; ring)
    have he_prev_W : discreteL2Norm h (e (k - 1)) ^ 2 ≤ (4 / κ) * W (k - 1) := by
      have ha := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau e) hk_prev1
      have hc : 0 ≤ (ε ^ 2 / 2) *
          discreteVecInner h (discreteGrad2D M h (e (k - 1))) (discreteGrad2D M h (e (k - 1))) :=
        mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
      have hd : 0 ≤ |eR P D.RExact R (k - 1)| ^ 2 := sq_nonneg _
      have heq : discreteL2Norm h (e (k - 1)) ^ 2 =
          (4 / κ) * ((κ / 4) * discreteL2Norm h (e (k - 1)) ^ 2) := by field_simp [hκ.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [W, errW, U, errU, e]; linarith only [ha, hc, hd]
    have hT3_k := truncErr3_sq_bound D P hh hLM hTN hk1 hkN
    dsimp only at hT3_k
    rw [← hC_T3_t_eq, ← hC_T3_h_eq] at hT3_k
    have hStep2 := thm_ErrR_step2_one (P.τ_pos k hk1) (hτ_le1 k hk1 hkN) (hτ_max k hk1 hkN)
      htau_pos htau_le1 hκ hA_hat_nn hB_hat_nn hC_phi_pos.le hC_R_pos.le hChat_nn
      (hτ_hat_2 k hk1 hkN) (hU_nn (k - 1) hk_prev1 (by omega)) (hU_nn k hk1 hkN)
      (sq_nonneg _) (sq_nonneg _) he_prev_W (heH_sq k hk1 hkN)
      (hV_sq_raw k hk1 hkN) (hT2_k k hk2 hkN) hT3_k hPk' hRk'
    dsimp only at hStep2
    rwa [← hK_step_eq, ← hC_src1_eq] at hStep2
  have hgron1 := thm_ErrR_step2_gronwall P h1N (cCoeff := 2 * (C_hat + 1 + K_step))
    (C_src1 := 2 * C_src1) htau_pos htau_le1 hK_W1_pos
    (by positivity) (by positivity) hW1 hW_nn hW_step1
  dsimp only at hgron1
  have hC₁_le :
      (K_W1 + 2 * C_src1 * P.time N) * Real.exp (2 * (C_hat + 1 + K_step) * P.time N) + 1 ≤
        C₁ := by
    rw [hC₁_eq]
    have hm1 : K_W1 + 2 * C_src1 * P.time N ≤ K_W1 + 2 * C_src1 * T := by
      linarith only [mul_le_mul_of_nonneg_left hTN (by positivity : 0 ≤ 2 * C_src1)]
    have hm2 : Real.exp (2 * (C_hat + 1 + K_step) * P.time N) ≤
        Real.exp (2 * (C_hat + 1 + K_step) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTN (by positivity))
    have hmul := mul_le_mul hm1 hm2 (Real.exp_pos _).le (by positivity)
    linarith only [hmul]
  have hW_bound1 : ∀ n, 1 ≤ n → n ≤ N → W n ≤ C₁ * (tau ^ 2 + h ^ 4) := fun n hn1 hnN ↦
    (hgron1.2 n hn1 hnN).trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))
  -- Step 3: Second-order H^1 bound for U n (\eqref{thmErrR:2})
  have hU_step2 : ∀ k, 2 ≤ k → k ≤ N →
      U k - U (k - 1) ≤ C_phi * (A_hat * (4 / κ) + 4 / κ) * P.τ k * U (k - 1) +
        C_src2 * P.τ k * (tau ^ 4 + h ^ 4) := fun k hk2 hkN ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_prev1 : 1 ≤ k - 1 := by omega
    have hk_ne1 : k ≠ 1 := by omega
    have hPk := hEst_phi_P k hk1 hkN
    dsimp only at hPk
    simp only [hk_ne1, ↓reduceIte] at hPk
    have hτk := P.τ_pos k hk1
    have hdrop : 0 ≤ (δ / (64 * P.τ k)) * discreteL2Norm h (nablaTau e k) ^ 2 +
        (κ / 2) * discreteL2Norm h (nablaTau e k) ^ 2 := by positivity
    have hPk_drop : U k - U (k - 1) ≤
        C_phi * P.τ k *
          (discreteL2Norm h (ePhiHat P h D.ϕ ϕHat k) ^ 2 + discreteL2Norm h (e (k - 1)) ^ 2 +
            |V (gDiscrete h F (ϕHat k) (R (k - 1))) - 1| ^ 2 +
            discreteL2Norm h (truncErr2 (M := M) P ε h f D.ϕ k) ^ 2) := by
      refine le_trans ?_ hPk
      exact (le_add_of_nonneg_right hdrop).trans_eq (by dsimp [U, errU, e]; ring)
    have he_prev_U : discreteL2Norm h (e (k - 1)) ^ 2 ≤ (4 / κ) * U (k - 1) := by
      have ha := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau e) hk_prev1
      have hc : 0 ≤ (ε ^ 2 / 2) *
          discreteVecInner h (discreteGrad2D M h (e (k - 1))) (discreteGrad2D M h (e (k - 1))) :=
        mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
      have heq : discreteL2Norm h (e (k - 1)) ^ 2 =
          (4 / κ) * ((κ / 4) * discreteL2Norm h (e (k - 1)) ^ 2) := by field_simp [hκ.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [U, errU, e]; linarith only [ha, hc]
    have hdVk := (hV_est k hk1 hkN).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_V_pos.le)
    have hς_sq := estigVarsigma_sq_le P h D.ϕ D.RExact ϕHat R k
    have hStep3 := thm_ErrR_step3_one (P.τ_pos k hk1) (hτ_le1 k hk1 hkN) (hτ_max k hk1 hkN)
      htau_pos htau_le1 hh.le hh_le_L hA_hat_nn hB_hat_nn hC_V_pos.le hC_phi_pos.le
      (hU_nn (k - 1) hk_prev1 (by omega)) (sq_nonneg _) hκ he_prev_U
      (heH_sq k hk1 hkN) (hW_bound1 (k - 1) hk_prev1 (by omega)) hς_sq hdVk
      (hT2_k k hk2 hkN) hPk_drop
    dsimp only at hStep3
    rwa [← hC_ς_eq, ← hC_dV2_eq, ← hC_src2_eq] at hStep3
  have hU1 : U 1 ≤ K_W1 * (tau ^ 4 + h ^ 4) := by
    have : 0 ≤ |eR P D.RExact R 1| ^ 2 := sq_nonneg _
    dsimp [W, errW] at hW1; linarith only [hW1, this]
  have hgron2 := thm_ErrR_step3_gronwall P (cCoeff := C_phi * (A_hat * (4 / κ) + 4 / κ))
    (C_src2 := C_src2) hK_W1_pos.le (by positivity) hC_src2_nn hU1 hU_step2
  dsimp only at hgron2
  have hC₂_le :
      (K_W1 + C_src2 * P.time N) * Real.exp (C_phi * (A_hat * (4 / κ) + 4 / κ) * P.time N) + 1 ≤
        C₂ := by
    rw [hC₂_eq]
    have hm1 : K_W1 + C_src2 * P.time N ≤ K_W1 + C_src2 * T := by
      linarith only [mul_le_mul_of_nonneg_left hTN hC_src2_nn]
    have hm2 : Real.exp (C_phi * (A_hat * (4 / κ) + 4 / κ) * P.time N) ≤
        Real.exp (C_phi * (A_hat * (4 / κ) + 4 / κ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTN (by positivity))
    have hmul := mul_le_mul hm1 hm2 (Real.exp_pos _).le (by positivity)
    linarith only [hmul]
  refine fun n hn1 hnN ↦ ⟨hW_bound1 n hn1 hnN, ?_⟩
  exact (hgron2.2 n hn1 hnN).trans (mul_le_mul_of_nonneg_right hC₂_le (by positivity))

end Papers.arxiv_2502_04616
