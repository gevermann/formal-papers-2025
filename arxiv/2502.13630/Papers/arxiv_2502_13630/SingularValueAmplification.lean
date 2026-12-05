module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13630.QSP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2502_13630.ErfApprox
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform Singular Value Amplification (Lemma 7 / Gilyén et al. 2019 Theorem 30)

Self-contained proof on standard Lean axioms of Lemma 7 (`lemma: amp_amp`, lines 200–217 of
`main.tex`, originally Gilyén et al. 2019 Theorem 30):
uniform singular value amplification via polynomial approximation of the error function
(`ErfApprox.lean`) and Quantum Singular Value Transformation (`QSP.lean`).

## Main results

- `Papers.arxiv_2502_13630.uniform_linear_amplification_poly`: existence of an odd real
  polynomial `P_R` of degree `≤ 2 k + 1 ≤ 100 (γ / δ) log (γ / ε)` bounded by `1` on `[-1, 1]`
  satisfying `|P_R(x) / (γ x) - 1| ≤ ε` on `(0, (1 - δ) / γ]` and `P_R(0) = 0`.
- `Papers.arxiv_2502_13630.uniform_singular_value_amplification`: Lemma 7 (`lemma: amp_amp`,
  Gilyén et al. 2019 Theorem 30) proved constructively from `qsvt_odd_real_poly` and
  `uniform_linear_amplification_poly`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2502_13630

section AmplificationPolynomial

private lemma amp_poly_of_erf_approx
    {β γ δ ε : ℝ} {d : ℕ} {E_poly : ℝ[X]}
    (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hβ_pos : 0 < β)
    (hE_deg : E_poly.natDegree ≤ 2 * d + 1)
    (hE_odd : ∀ u : ℝ, E_poly.eval (-u) = -E_poly.eval u)
    (hE_err : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      |scaledErf β u - E_poly.eval u| ≤ (ε / (4 * γ)) / 4)
    (hF_tail : ∀ u : ℝ, δ / (2 * γ) ≤ u →
      1 - (ε / (4 * γ)) / 2 ≤ scaledErf β u) :
    ∃ P_R : ℝ[X],
      P_R.natDegree ≤ 2 * d + 1 ∧
      (∀ x : ℝ, P_R.eval (-x) = -P_R.eval x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 - δ) / γ → |P_R.eval x / (γ * x) - 1| ≤ ε) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ (1 - δ) / γ → |P_R.eval x - γ * x| ≤ ε * (γ * x)) := by
  have hγ_pos : 0 < γ := by linarith
  set w : ℝ := δ / (2 * γ)
  set c : ℝ := (1 - δ / 2) / γ
  set ξ : ℝ := ε / (4 * γ)
  have hc_pos : 0 < c := div_pos (by linarith) hγ_pos
  have hc_lt1 : c < 1 := (div_lt_one hγ_pos).2 (by linarith)
  have hξ_pos : 0 < ξ := by positivity
  let R_poly : ℝ[X] := C (1 / 2 : ℝ) * (E_poly.comp (X + C c) - E_poly.comp (X - C c))
  let P_R : ℝ[X] := C ((1 - ε / 2) * γ) * X * R_poly
  have hR_even : ∀ x : ℝ, R_poly.eval (-x) = R_poly.eval x := by
    intro x
    simp only [R_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    have h1 : -x + c = -(x - c) := by ring
    have h2 : -x - c = -(x + c) := by ring
    rw [h1, h2, hE_odd, hE_odd]
    ring
  have hR_deg : R_poly.natDegree ≤ 2 * d := by
    have hle1 : R_poly.natDegree ≤ 2 * d + 1 := by
      dsimp [R_poly]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_comp_le).trans ?_
        have hX : (X + C c).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        nlinarith
      · refine (Polynomial.natDegree_comp_le).trans ?_
        have hX : (X - C c).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        nlinarith
    have hodd_zero : R_poly.coeff (2 * d + 1) = 0 :=
      even_poly_odd_coeff_zero R_poly hR_even (2 * d + 1) ⟨d, rfl⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases eq_or_ne m (2 * d + 1) with rfl | hne
    · exact hodd_zero
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hP_deg : P_R.natDegree ≤ 2 * d + 1 := by
    dsimp [P_R]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (C ((1 - ε / 2) * γ) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  have hP_odd : ∀ x : ℝ, P_R.eval (-x) = -P_R.eval x := by
    intro x
    simp only [P_R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hR_even x]
    ring
  have hR_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |R_poly.eval x - (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c))| ≤ ξ / 4 := by
    intro x hx
    have h1 : |scaledErf β (x + c) - E_poly.eval (x + c)| ≤ ξ / 4 :=
      hE_err (x + c) ⟨by linarith [hx.1, hc_pos], by linarith [hx.2, hc_lt1]⟩
    have h2 : |scaledErf β (x - c) - E_poly.eval (x - c)| ≤ ξ / 4 :=
      hE_err (x - c) ⟨by linarith [hx.1, hc_lt1], by linarith [hx.2, hc_pos]⟩
    have hdiff : R_poly.eval x - (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c)) =
        (1 / 2 : ℝ) * ((E_poly.eval (x + c) - scaledErf β (x + c)) -
          (E_poly.eval (x - c) - scaledErf β (x - c))) := by
      simp only [R_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1' : |E_poly.eval (x + c) - scaledErf β (x + c)| ≤ ξ / 4 := by rwa [abs_sub_comm]
    have h2' : |E_poly.eval (x - c) - scaledErf β (x - c)| ≤ ξ / 4 := by rwa [abs_sub_comm]
    have htri : |(E_poly.eval (x + c) - scaledErf β (x + c)) -
        (E_poly.eval (x - c) - scaledErf β (x - c))| ≤ ξ / 4 + ξ / 4 :=
      (abs_sub _ _).trans (add_le_add h1' h2')
    linarith only [htri]
  have hF_rect_bounds : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c)) ∧
      (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c)) ≤ 1 := by
    intro x hx
    have h1 := scaledErf_range hβ_pos (add_nonneg hx hc_pos.le)
    have hmono : scaledErf β (x - c) ≤ scaledErf β (x + c) :=
      scaledErf_mono (by linarith only [hc_pos])
    rcases le_total c x with hcx | hxc
    · have h2 := scaledErf_range hβ_pos (sub_nonneg.2 hcx)
      exact ⟨by linarith only [hmono], by linarith only [h1.2, h2.1]⟩
    · have h2 := scaledErf_range hβ_pos (sub_nonneg.2 hxc)
      have hneg : scaledErf β (x - c) = -scaledErf β (c - x) := by
        rw [show x - c = -(c - x) by ring, scaledErf_odd]
      rw [hneg]
      exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hwc_le : w ≤ c := by
    dsimp [w, c]
    rw [div_le_div_iff₀ (by positivity) hγ_pos]
    nlinarith only [hγ_pos, hδ1]
  have hacc_R : ∀ x : ℝ, 0 ≤ x → x ≤ (1 - δ) / γ →
      1 - 3 * ξ / 4 ≤ R_poly.eval x ∧ R_poly.eval x ≤ 1 + ξ / 4 := by
    intro x hx0 hx1
    have hx_le1 : x ≤ 1 := hx1.trans ((div_le_one hγ_pos).2 (by linarith only [hγ, hδ0]))
    have herr := hR_err x ⟨by linarith only [hx0], hx_le1⟩
    have hxc_w : w ≤ x + c := by linarith only [hx0, hwc_le]
    have hcx_w : w ≤ c - x := by
      have hcw : c - w = (1 - δ) / γ := by
        dsimp [c, w]; field_simp [hγ_pos.ne']; ring
      linarith only [hx1, hcw]
    have h1 := hF_tail (x + c) hxc_w
    have h2 := hF_tail (c - x) hcx_w
    have hFrect_ge : 1 - ξ / 2 ≤ (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c)) := by
      have hneg : scaledErf β (x - c) = -scaledErf β (c - x) := by
        rw [show x - c = -(c - x) by ring, scaledErf_odd]
      rw [hneg]; linarith only [h1, h2]
    have hFrect_le := (hF_rect_bounds x hx0).2
    rw [abs_le] at herr
    exact ⟨by linarith only [herr.1, hFrect_ge], by linarith only [herr.2, hFrect_le]⟩
  have hξ_le_ε : ξ ≤ ε / 4 :=
    div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith only [hγ])
  have hP_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1 := by
    suffices hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P_R.eval x| ≤ 1 by
      intro x hx
      rcases le_total 0 x with hx0 | hx0
      · exact hnn x ⟨hx0, hx.2⟩
      · have := hnn (-x) ⟨by linarith only [hx0], by linarith only [hx.1]⟩
        rwa [hP_odd, abs_neg] at this
    intro x hx
    have hPeval : P_R.eval x = (1 - ε / 2) * γ * x * R_poly.eval x := by
      simp [P_R]
    have h1e_pos : 0 < 1 - ε / 2 := by linarith only [hε1]
    rw [hPeval, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h1e_pos.le hγ_pos.le) hx.1)]
    rcases le_total x (1 / γ) with hx_lo | hx_hi
    · have hγx_le1 : γ * x ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx_lo hγ_pos.le
        rwa [mul_one_div_cancel hγ_pos.ne'] at this
      have herr := hR_err x ⟨by linarith only [hx.1], hx.2⟩
      have hFr := hF_rect_bounds x hx.1
      rw [abs_le] at herr
      have hR_abs : |R_poly.eval x| ≤ 1 + ε / 16 := by
        rw [abs_le]
        exact ⟨by linarith only [herr.1, hFr.1, hξ_le_ε, hε0],
          by linarith only [herr.2, hFr.2, hξ_le_ε]⟩
      calc (1 - ε / 2) * γ * x * |R_poly.eval x|
          = (γ * x) * ((1 - ε / 2) * |R_poly.eval x|) := by ring
        _ ≤ 1 * ((1 - ε / 2) * (1 + ε / 16)) :=
            mul_le_mul hγx_le1
              (mul_le_mul_of_nonneg_left hR_abs h1e_pos.le)
              (mul_nonneg h1e_pos.le (abs_nonneg _)) (by norm_num)
        _ ≤ 1 := by nlinarith only [hε0, hε1]
    · have hxm_w : w ≤ x - c := by
        have hcw : c + w = 1 / γ := by dsimp [c, w]; field_simp [hγ_pos.ne']; ring
        linarith only [hx_hi, hcw]
      have h1 := scaledErf_range hβ_pos (add_nonneg hx.1 hc_pos.le)
      have h2 := hF_tail (x - c) hxm_w
      have hFr_le : (1 / 2 : ℝ) * (scaledErf β (x + c) - scaledErf β (x - c)) ≤ ξ / 4 := by
        linarith only [h1.2, h2]
      have hFr_nn := (hF_rect_bounds x hx.1).1
      have herr := hR_err x ⟨by linarith only [hx.1], hx.2⟩
      rw [abs_le] at herr
      have hR_abs : |R_poly.eval x| ≤ ξ / 2 := by
        rw [abs_le]
        exact ⟨by linarith only [herr.1, hFr_nn, hξ_pos],
          by linarith only [herr.2, hFr_le]⟩
      have hγξ : γ * (ξ / 2) = ε / 8 := by dsimp [ξ]; field_simp [hγ_pos.ne']; ring
      have hstep1 : (1 - ε / 2) * γ * x ≤ γ := by
        have h1e : 1 - ε / 2 ≤ 1 := by linarith only [hε0]
        calc (1 - ε / 2) * γ * x ≤ 1 * γ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1e hγ_pos.le) hx.2 hx.1
                (by linarith only [hγ_pos])
          _ = γ := by ring
      calc (1 - ε / 2) * γ * x * |R_poly.eval x|
          ≤ γ * (ξ / 2) := mul_le_mul hstep1 hR_abs (abs_nonneg _) hγ_pos.le
        _ = ε / 8 := hγξ
        _ ≤ 1 := by linarith only [hε1]
  have hrel : ∀ x : ℝ, 0 < x → x ≤ (1 - δ) / γ → |P_R.eval x / (γ * x) - 1| ≤ ε := by
    intro x hx0 hx1
    have hR := hacc_R x hx0.le hx1
    have hdiv : P_R.eval x / (γ * x) = (1 - ε / 2) * R_poly.eval x := by
      simp only [P_R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hγ_pos.ne', hx0.ne']
    rw [hdiv, abs_le]
    exact ⟨by nlinarith only [hR.1, hξ_le_ε, hε0, hε1],
      by nlinarith only [hR.2, hξ_le_ε, hε0, hε1]⟩
  have hmult : ∀ x : ℝ, 0 ≤ x → x ≤ (1 - δ) / γ → |P_R.eval x - γ * x| ≤ ε * (γ * x) := by
    intro x hx0 hx1
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · have h0 : P_R.eval 0 = 0 := by
        have := hP_odd 0; simp only [neg_zero] at this; linarith only [this]
      simp [h0]
    · have hr := hrel x hx_pos hx1
      have hpos : 0 < γ * x := mul_pos hγ_pos hx_pos
      have hmul : |P_R.eval x / (γ * x) - 1| * |γ * x| ≤ ε * (γ * x) := by
        rw [abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right hr hpos.le
      have heq : (P_R.eval x / (γ * x) - 1) * (γ * x) = P_R.eval x - γ * x := by
        field_simp [hpos.ne']
      rwa [← abs_mul, heq] at hmul
  exact ⟨P_R, hP_deg, hP_odd, hP_bdd, hrel, hmult⟩

private lemma amp_erf_params {γ δ ε : ℝ} (hγ : 1 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (β : ℝ) (R d : ℕ),
      0 < β ∧
      ((2 * d + 1 : ℕ) : ℝ) ≤ 100 * (γ / δ) * Real.log (γ / ε) ∧
      (∀ u ∈ Set.Icc (-2 : ℝ) 2,
        |scaledErf β u - (erfTruncPoly β R d).eval u| ≤ (ε / (4 * γ)) / 4) ∧
      (∀ u : ℝ, δ / (2 * γ) ≤ u →
        1 - (ε / (4 * γ)) / 2 ≤ scaledErf β u) := by
  have hγ_pos : 0 < γ := by linarith
  set w : ℝ := δ / (2 * γ)
  set ξ : ℝ := ε / (4 * γ)
  have hw_pos : 0 < w := by positivity
  have hξ_pos : 0 < ξ := by positivity
  have hγε_gt2 : 2 < γ / ε := (lt_div_iff₀ hε0).2 (by linarith)
  have hγδ_gt2 : 2 < γ / δ := (lt_div_iff₀ hδ0).2 (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_γε_gt : Real.log 2 < Real.log (γ / ε) :=
    Real.log_lt_log (by norm_num) hγε_gt2
  have hlog_γε_pos : 0 < Real.log (γ / ε) := lt_trans (by linarith) hlog_γε_gt
  have hlog_8γε_gt2 : 2 < Real.log (8 * γ / ε) := by
    have h16 : (16 : ℝ) < 8 * γ / ε := by
      have : 8 * γ / ε = 8 * (γ / ε) := by ring
      rw [this]; linarith
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (he2.trans h16)
  set β : ℝ := Real.log (8 * γ / ε) / (2 * w ^ 2)
  have hβ_pos : 0 < β := div_pos (by linarith) (by positivity)
  have h2βw2 : 2 * β * w ^ 2 = Real.log (8 * γ / ε) := by
    dsimp [β]; field_simp [hw_pos.ne']
  have hβ_gt16 : 16 < β := by
    have hw_lt : w < 1 / 4 := by
      dsimp [w]; rw [div_lt_iff₀ (by positivity : 0 < 2 * γ)]; linarith
    have hw2_lt : w ^ 2 < 1 / 16 := by nlinarith
    have h2w2 : 2 * w ^ 2 < 1 / 8 := by linarith
    have : 2 / (1 / 8 : ℝ) < β := by
      calc (2 : ℝ) / (1 / 8 : ℝ) < Real.log (8 * γ / ε) / (1 / 8 : ℝ) := by linarith
        _ < Real.log (8 * γ / ε) / (2 * w ^ 2) :=
            div_lt_div_of_pos_left (by linarith) (by positivity) h2w2
    linarith
  set α : ℝ := Real.sqrt (2 * β / Real.pi)
  have hα_lt_sqrtβ : α < Real.sqrt β := by
    dsimp [α]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have h16ξ_eq : 16 / ξ = 64 * γ / ε := by dsimp [ξ]; field_simp [hγ_pos.ne', hε0.ne']; ring
  have h64ξ_eq : 64 / ξ = 256 * γ / ε := by dsimp [ξ]; field_simp [hγ_pos.ne', hε0.ne']; ring
  have hlog_16ξ_pos : 0 < Real.log (16 / ξ) := by
    rw [h16ξ_eq]
    exact Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hlog_64ξ_gt4 : 4 < Real.log (64 / ξ) := by
    rw [h64ξ_eq]
    have h512 : (512 : ℝ) < 256 * γ / ε := by
      have : 256 * γ / ε = 256 * (γ / ε) := by ring
      rw [this]; linarith
    have he4 : Real.exp 4 < 512 := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        _ < 512 := by norm_num
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (Real.exp_pos 4) (he4.trans h512)
  set R : ℕ := Nat.ceil (9 * β + Real.log (16 / ξ) + 3)
  have hR_ge : 9 * β + Real.log (16 / ξ) + 3 ≤ (R : ℝ) := Nat.le_ceil _
  set d : ℕ := Nat.ceil (Real.sqrt (2 * (R : ℝ) * Real.log (64 / ξ)))
  have hd_ge : Real.sqrt (2 * (R : ℝ) * Real.log (64 / ξ)) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_ge_8sqrtβ : 8 * Real.sqrt β ≤ (d : ℝ) := by
    have h64β : 64 * β ≤ 2 * (R : ℝ) * Real.log (64 / ξ) := by
      have hR9β : 9 * β ≤ (R : ℝ) := by linarith
      nlinarith
    calc 8 * Real.sqrt β = Real.sqrt (64 * β) := by
          rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * (R : ℝ) * Real.log (64 / ξ)) := Real.sqrt_le_sqrt h64β
      _ ≤ (d : ℝ) := hd_ge
  have hd_pos : 1 ≤ d := by
    have h1 : (1 : ℝ) ≤ 8 * Real.sqrt β := by
      have h4 : (4 : ℝ) ≤ Real.sqrt β := by
        rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    exact_mod_cast (h1.trans hd_ge_8sqrtβ)
  have hE_err : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      |scaledErf β u - (erfTruncPoly β R d).eval u| ≤ ξ / 4 := by
    intro u hu
    have h1 : |scaledErf β u - (erfTruncPoly β R d).eval u| ≤
        4 * α * Real.exp (8 * β - (R : ℝ)) +
          (8 * α / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) :=
      erfTruncPoly_approx hβ_pos R hd_pos hu
    have htail1 : 4 * α * Real.exp (8 * β - (R : ℝ)) ≤ ξ / 16 := by
      have h4α : 4 * α ≤ Real.exp (β + 3) := by
        have hsqrt_le : Real.sqrt β ≤ β + 1 := by
          have hsq : Real.sqrt β ^ 2 ≤ (β + 1) ^ 2 := by
            rw [Real.sq_sqrt hβ_pos.le]; nlinarith
          exact (sq_le_sq₀ (Real.sqrt_nonneg β) (by linarith)).1 hsq
        have h4 : (4 : ℝ) ≤ Real.exp 3 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        calc 4 * α ≤ 4 * Real.sqrt β := by linarith
          _ ≤ 4 * (β + 1) := by linarith
          _ ≤ Real.exp 3 * Real.exp β :=
              mul_le_mul h4 (Real.add_one_le_exp β) (by positivity) (Real.exp_pos 3).le
          _ = Real.exp (β + 3) := by rw [← Real.exp_add]; congr 1; ring
      have hexp_le : Real.exp (8 * β - (R : ℝ)) ≤ Real.exp (-(β + 3) - Real.log (16 / ξ)) :=
        Real.exp_le_exp.2 (by linarith)
      calc 4 * α * Real.exp (8 * β - (R : ℝ))
          ≤ Real.exp (β + 3) * Real.exp (-(β + 3) - Real.log (16 / ξ)) :=
            mul_le_mul h4α hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-Real.log (16 / ξ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = ξ / 16 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htail2 : (8 * α / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) ≤ ξ / 64 := by
      have h8α_le : 8 * α / (d : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.2 hd_pos)]
        linarith
      have hd2_ge : 2 * (R : ℝ) * Real.log (64 / ξ) ≤ (d : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_ge 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hexp_le : Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) ≤ ξ / 64 := by
        have hdiv : Real.log (64 / ξ) ≤ (d : ℝ) ^ 2 / (2 * (R : ℝ)) :=
          (le_div_iff₀ (by positivity : 0 < 2 * (R : ℝ))).2 (by linarith)
        calc Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))
            ≤ Real.exp (-Real.log (64 / ξ)) := Real.exp_le_exp.2 (neg_le_neg hdiv)
          _ = ξ / 64 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc (8 * α / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))
          ≤ 1 * (ξ / 64) := mul_le_mul h8α_le hexp_le (Real.exp_pos _).le (by norm_num)
        _ = ξ / 64 := one_mul _
    exact h1.trans (by linarith)
  have hF_tail : ∀ u : ℝ, w ≤ u → 1 - ξ / 2 ≤ scaledErf β u := by
    intro u hu
    have hexp_w : Real.exp (-(2 * β) * w ^ 2) = ξ / 2 := by
      have : -(2 * β) * w ^ 2 = -Real.log (8 * γ / ε) := by linarith
      rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      dsimp [ξ]; field_simp [hγ_pos.ne', hε0.ne']; ring
    have h := scaledErf_tail hβ_pos hw_pos (by linarith) hu
    linarith
  have hdeg_bound : ((2 * d + 1 : ℕ) : ℝ) ≤ 100 * (γ / δ) * Real.log (γ / ε) := by
    have hlog8 : Real.log (8 * γ / ε) ≤ 4 * Real.log (γ / ε) := by
      have heq : 8 * γ / ε = (2 : ℝ) ^ 3 * (γ / ε) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; linarith only [hlog_γε_gt]
    have hlog64 : Real.log (16 / ξ) ≤ 7 * Real.log (γ / ε) := by
      rw [h16ξ_eq]
      have heq : 64 * γ / ε = (2 : ℝ) ^ 6 * (γ / ε) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; linarith only [hlog_γε_gt]
    have hlog256 : Real.log (64 / ξ) ≤ 9 * Real.log (γ / ε) := by
      rw [h64ξ_eq]
      have heq : 256 * γ / ε = (2 : ℝ) ^ 8 * (γ / ε) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; linarith only [hlog_γε_gt]
    have hβ_le : β ≤ 8 * (γ / δ) ^ 2 * Real.log (γ / ε) := by
      have hβeq : β = 2 * (γ / δ) ^ 2 * Real.log (8 * γ / ε) := by
        dsimp [β, w]; field_simp [hγ_pos.ne', hδ0.ne']
      rw [hβeq]
      have hsq_nn : 0 ≤ 2 * (γ / δ) ^ 2 := by positivity
      calc 2 * (γ / δ) ^ 2 * Real.log (8 * γ / ε)
          ≤ 2 * (γ / δ) ^ 2 * (4 * Real.log (γ / ε)) := mul_le_mul_of_nonneg_left hlog8 hsq_nn
        _ = 8 * (γ / δ) ^ 2 * Real.log (γ / ε) := by ring
    have hR_le : (R : ℝ) ≤ 100 * (γ / δ) ^ 2 * Real.log (γ / ε) := by
      have hceil : (R : ℝ) < (9 * β + Real.log (16 / ξ) + 3) + 1 :=
        Nat.ceil_lt_add_one (by linarith only [hβ_pos, hlog_16ξ_pos])
      have hγδ2 : 4 < (γ / δ) ^ 2 := by nlinarith only [hγδ_gt2]
      have hlog_half : (1 / 2 : ℝ) < Real.log (γ / ε) := lt_trans hlog2_gt hlog_γε_gt
      have h4_le : (4 : ℝ) ≤ 2 * (γ / δ) ^ 2 * Real.log (γ / ε) := by
        nlinarith only [hγδ2, hlog_half]
      have hlog64_le : Real.log (16 / ξ) ≤ 7 * (γ / δ) ^ 2 * Real.log (γ / ε) := by
        nlinarith only [hlog64, hγδ2, hlog_γε_pos]
      linarith only [hceil, hβ_le, hlog64_le, h4_le]
    have h2Rlog : 2 * (R : ℝ) * Real.log (64 / ξ) ≤
        (43 * (γ / δ) * Real.log (γ / ε)) ^ 2 := by
      have hprod : 2 * (R : ℝ) * Real.log (64 / ξ) ≤
          2 * (100 * (γ / δ) ^ 2 * Real.log (γ / ε)) * (9 * Real.log (γ / ε)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hlog256
          (by linarith only [hlog_64ξ_gt4]) (by positivity)
      have hsq : 2 * (100 * (γ / δ) ^ 2 * Real.log (γ / ε)) * (9 * Real.log (γ / ε)) ≤
          (43 * (γ / δ) * Real.log (γ / ε)) ^ 2 := by
        have hnn : 0 ≤ ((γ / δ) * Real.log (γ / ε)) ^ 2 := sq_nonneg _
        nlinarith only [hnn]
      exact hprod.trans hsq
    have hsqrt_le : Real.sqrt (2 * (R : ℝ) * Real.log (64 / ξ)) ≤
        43 * (γ / δ) * Real.log (γ / ε) := by
      calc Real.sqrt (2 * (R : ℝ) * Real.log (64 / ξ))
          ≤ Real.sqrt ((43 * (γ / δ) * Real.log (γ / ε)) ^ 2) := Real.sqrt_le_sqrt h2Rlog
        _ = 43 * (γ / δ) * Real.log (γ / ε) := Real.sqrt_sq (by positivity)
    have hd_lt : (d : ℝ) < 43 * (γ / δ) * Real.log (γ / ε) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).trans_le (by linarith only [hsqrt_le])
    have hprod_gt1 : 1 < (γ / δ) * Real.log (γ / ε) := by
      have hlog_half : (1 / 2 : ℝ) < Real.log (γ / ε) := lt_trans hlog2_gt hlog_γε_gt
      nlinarith only [hγδ_gt2, hlog_half]
    push_cast
    linarith only [hd_lt, hprod_gt1]
  exact ⟨β, R, d, hβ_pos, hdeg_bound, hE_err, hF_tail⟩

/-- **Uniform linear amplification polynomial** (Gilyén et al. 2019, Lemma 14 / Theorem 30
polynomial ingredient): for `γ > 1` and `δ, ε ∈ (0, 1/2)`, there exists an odd real polynomial
`P_R ∈ ℝ[X]` of degree `≤ 2 k + 1 ≤ 100 (γ / δ) log (γ / ε)` satisfying `|P_R(x)| ≤ 1` on
`[-1, 1]`, `P_R(0) = 0`, `|P_R(x) / (γ x) - 1| ≤ ε` on `(0, (1 - δ) / γ]`, and
`|P_R(x) - γ x| ≤ ε γ x` on `[0, (1 - δ) / γ]`. -/
theorem uniform_linear_amplification_poly {γ δ ε : ℝ} (hγ : 1 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (k : ℕ) (P_R : ℝ[X]),
      ((2 * k + 1 : ℕ) : ℝ) ≤ 100 * (γ / δ) * Real.log (γ / ε) ∧
      P_R.natDegree ≤ 2 * k + 1 ∧
      (∀ x : ℝ, P_R.eval (-x) = -P_R.eval x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 - δ) / γ → |P_R.eval x / (γ * x) - 1| ≤ ε) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ (1 - δ) / γ → |P_R.eval x - γ * x| ≤ ε * (γ * x)) := by
  obtain ⟨β, R, d, hβ_pos, hdeg_bound, hE_err, hF_tail⟩ :=
    amp_erf_params hγ hδ0 hδ1 hε0 hε1
  obtain ⟨P_R, hP_deg, hP_odd, hP_bdd, hrel, hmult⟩ :=
    amp_poly_of_erf_approx hγ hδ0 hδ1 hε0 hε1 hβ_pos
      (erfTruncPoly_natDegree_le β R d) (erfTruncPoly_odd β R d) hE_err hF_tail
  exact ⟨d, P_R, hdeg_bound, hP_deg, hP_odd, hP_bdd, hrel, hmult⟩

end AmplificationPolynomial

/-! ### Part 3: Lemma 7 (`lemma: amp_amp`, Gilyén et al. 2019 Theorem 30) -/

section Lemma7

/-- **Lemma 7 (`lemma: amp_amp`, `main.tex:200-217`, Gilyén et al. 2019 Theorem 30) — Uniform
Singular Value Amplification**: Given a unitary `U` and orthogonal projectors `P, Pt` on a
finite-dimensional Hilbert space `H` with SVD `Pt ∘ U ∘ P = ∑_i ς_i |w_i⟩⟨v_i|`, and parameters
`γ > 1`, `δ, ε ∈ (0, 1/2)`, there exist `k : ℕ` with `m = 2 k + 1 ≤ 100 (γ / δ) log (γ / ε)`,
phase angles `Φ : Fin (2 k + 1) → ℝ`, and amplified singular values `ς_tilde : ι → ℝ` such that
the single-ancilla alternating phase modulation sequence `altPhaseSeq U P Pt k Φ` satisfies
`(⟨+| ⊗ Pt_{≤ (1-δ)/γ}) U_Φ (|+⟩ ⊗ P_{≤ (1-δ)/γ}) = ∑_{ς_i ≤ (1-δ)/γ} ς_tilde_i |w_i⟩⟨v_i|`
with `|ς_tilde_i / (γ ς_i) - 1| ≤ ε` for every `0 < ς_i ≤ (1 - δ) / γ` (and
`|ς_tilde_i - γ ς_i| ≤ ε γ ς_i` for every `0 ≤ ς_i ≤ (1 - δ) / γ`). -/
theorem uniform_singular_value_amplification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι]
    (U P Pt : H →ₗ[ℂ] H)
    (hU_unit : LinearMap.adjoint U ∘ₗ U = 1 ∧ U ∘ₗ LinearMap.adjoint U = 1)
    (hP_idem : P ∘ₗ P = P) (hP_sa : LinearMap.adjoint P = P)
    (hPt_idem : Pt ∘ₗ Pt = Pt) (hPt_sa : LinearMap.adjoint Pt = Pt)
    (v w : ι → H) (ς : ι → ℝ)
    (hv_ortho : Orthonormal ℂ v) (hw_ortho : Orthonormal ℂ w)
    (hPv : ∀ i, P (v i) = v i) (hPtw : ∀ i, Pt (w i) = w i)
    (hς_nonneg : ∀ i, 0 ≤ ς i)
    (hsvd : Pt ∘ₗ U ∘ₗ P =
      ∑ i : ι, (ς i : ℂ) • (InnerProductSpace.rankOne ℂ (w i) (v i)).toLinearMap)
    {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ) (ς_tilde : ι → ℝ),
      ((2 * k + 1 : ℕ) : ℝ) ≤ 100 * (γ / δ) * Real.log (γ / ε) ∧
      (braPlus (svThresholdProj w ς ((1 - δ) / γ)) ∘ₗ altPhaseSeq U P Pt k Φ ∘ₗ
          ketPlus (svThresholdProj v ς ((1 - δ) / γ)) =
        ∑ i ∈ svThresholdFinset ς ((1 - δ) / γ),
          (ς_tilde i : ℂ) • (InnerProductSpace.rankOne ℂ (w i) (v i)).toLinearMap) ∧
      (∀ i, 0 < ς i → ς i ≤ (1 - δ) / γ → |ς_tilde i / (γ * ς i) - 1| ≤ ε) ∧
      (∀ i, ς i ≤ (1 - δ) / γ → |ς_tilde i - γ * ς i| ≤ ε * (γ * ς i)) := by
  obtain ⟨k, P_R, hdeg_bound, hP_deg, hP_odd, hP_bdd, hrel, hmult⟩ :=
    uniform_linear_amplification_poly hγ hδ0 hδ1 hε0 hε1
  obtain ⟨Φ, hΦ⟩ := qsvt_odd_real_poly U P Pt hU_unit hP_idem hP_sa hPt_idem hPt_sa
    v w ς hv_ortho hw_ortho hPv hPtw hς_nonneg hsvd k P_R hP_deg hP_odd hP_bdd
  refine ⟨k, Φ, fun i => P_R.eval (ς i), hdeg_bound, hΦ ((1 - δ) / γ),
    fun i hpos hle => hrel (ς i) hpos hle,
    fun i hle => hmult (ς i) (hς_nonneg i) hle⟩

end Lemma7

end Papers.arxiv_2502_13630
