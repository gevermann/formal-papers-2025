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

public import Papers.arxiv_2502_04616.DiscreteGronwallAndSteps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stepwise Auxiliary-Variable Estimate for Theorem `thm:ErrR`

This module formalizes the pointwise step estimate for the scalar auxiliary variable error
$e_R^n = R(t_n) - R^n$ (\eqref{ErrR_9}--\eqref{ErrR_13}, Appendix \ref{App:C}) for
`arXiv:2502.04616`.

## Main declarations

- `step_energy_R_estimate`: combines the inner-product bounds $J_1 + \cdots + J_5$ in
  Appendix \ref{App:C} to establish \eqref{ErrR_13}.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:1339-1396`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators

private theorem sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private theorem sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Pointwise auxiliary-variable estimate for $J_1 + \cdots + J_5$ in Appendix `App:C`
(\eqref{ErrR_9}--\eqref{ErrR_13}). -/
theorem step_energy_R_estimate {L T δ ε κ β Kbar : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ)
    {F f f' V : ℝ → ℝ} (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (hV2 : AuxCutoffA2 V) {C_V : ℝ} (hC_V_pos : 0 < C_V) :
    ∃ C_R > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      ∀ {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ},
      IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R →
      (∀ k, k ≤ N → linftyNorm (ϕ k) ≤ β) →
      (∀ k, 1 ≤ k → k ≤ N → linftyNorm (ϕHat k) ≤ β) →
      (∀ n, 1 ≤ n → n ≤ N →
        |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1| ≤
          C_V * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
            (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2)) →
      ∀ n, 1 ≤ n → n ≤ N →
      P.τ n ≤ 1 / (8 * κ * (L * D.M_t1) ^ 2 + 1) →
      (let C_hat := (128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ
       let e := ePhi P h D.ϕ ϕ
       let eH := ePhiHat P h D.ϕ ϕHat n
       let T3 := truncErr3 P h M f D.ϕ D.RExact n
       |eR P D.RExact R n| ^ 2 - |eR P D.RExact R (n - 1)| ^ 2 ≤
         (C_hat + 1) * P.τ n * |eR P D.RExact R n| ^ 2 +
           (κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 +
           (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 +
           C_R * P.τ n *
             (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
               |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4)) := by
  let C_hat := (128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (D.mbp_bound 0 ⟨le_rfl, D.hT⟩ 0 0)
  let C_f : ℝ := 2 * Kbar ^ 2 + 2 * Kbar ^ 2 * L ^ 2 * C_V ^ 2 * 4
  let C_J25 : ℝ := 4 * ((L * D.M_t1) ^ 2 * C_f + 1)
  let C_J4 : ℝ := 12 * κ ^ 2 * (L * D.M_t1) ^ 2 *
    (1 + 1 + L ^ 2 * β ^ 2 * C_V ^ 2 * 4)
  let C_R : ℝ := max (C_J25 + C_J4) 1
  refine ⟨C_R, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro P M N _ h hh hLM hTN ϕ ϕHat R hsol _hphi_mbp hhat_mbp hV_est n hn1 hnN hτn_small
  dsimp only
  have hτn : 0 < P.τ n := P.τ_pos n hn1
  have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 n hn1 hnN
  have heR_eq := eR_step_eq P F f V D.ϕ D.RExact ϕ ϕHat R n hstep
  let e := ePhi P h D.ϕ ϕ
  let eH := ePhiHat P h D.ϕ ϕHat n
  let T3 := truncErr3 P h M f D.ϕ D.RExact n
  let v := V (gDiscrete h F (ϕHat n) (R (n - 1)))
  let phiExactN := gridSample (M := M) h D.ϕ (P.time n)
  let phiExactDot := bdf1Diff P (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n
  let phiDot := bdf1Diff P ϕ n
  have hdot_split : phiDot = phiExactDot - bdf1Diff P e n := by
    ext p
    simp only [phiDot, phiExactDot, e, ePhi_def, bdf1Diff_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have heR_mul := congrArg (fun z ↦ 2 * P.τ n * eR P D.RExact R n * z) heR_eq
  have hLHS : 2 * P.τ n * eR P D.RExact R n *
      ((eR P D.RExact R n - eR P D.RExact R (n - 1)) / P.τ n) =
      |eR P D.RExact R n| ^ 2 - |eR P D.RExact R (n - 1)| ^ 2 +
        (eR P D.RExact R n - eR P D.RExact R (n - 1)) ^ 2 := by
    rw [sq_abs, sq_abs]
    field_simp [hτn.ne']
    ring
  have hτ_nabla_exact : P.τ n • phiExactDot =
      nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n := by
    ext p
    simp only [phiExactDot, bdf1Diff_apply, nablaTau_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτn.ne']
  have hτ_nabla_e : P.τ n • bdf1Diff P e n = nablaTau e n := by
    ext p
    simp only [bdf1Diff_apply, nablaTau_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτn.ne']
  have hRHS :
      2 * P.τ n * eR P D.RExact R n *
          (-discreteInner h (f ∘ phiExactN) phiExactDot +
            discreteInner h (v • (f ∘ ϕHat n)) phiDot -
            κ * discreteInner h (ϕ n - v • ϕHat n) phiDot + T3) =
        (-2 * eR P D.RExact R n *
            discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n)) +
          (2 * eR P D.RExact R n *
            discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)) +
          (2 * κ * eR P D.RExact R n *
            discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n)) +
          (-2 * κ * eR P D.RExact R n *
            discreteInner h (ϕ n - v • ϕHat n)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)) +
          2 * P.τ n * eR P D.RExact R n * T3 := by
    rw [hdot_split, discreteInner_sub_right, discreteInner_sub_right]
    have ha : P.τ n * discreteInner h (v • (f ∘ ϕHat n)) phiExactDot =
        discreteInner h (v • (f ∘ ϕHat n))
          (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) := by
      rw [← discreteInner_smul_right, hτ_nabla_exact]
    have hb : P.τ n * discreteInner h (v • (f ∘ ϕHat n)) (bdf1Diff P e n) =
        discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n) := by
      rw [← discreteInner_smul_right, hτ_nabla_e]
    have hc : P.τ n * discreteInner h (f ∘ phiExactN) phiExactDot =
        discreteInner h (f ∘ phiExactN)
          (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) := by
      rw [← discreteInner_smul_right, hτ_nabla_exact]
    have hd : P.τ n * discreteInner h (ϕ n - v • ϕHat n) phiExactDot =
        discreteInner h (ϕ n - v • ϕHat n)
          (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) := by
      rw [← discreteInner_smul_right, hτ_nabla_exact]
    have he : P.τ n * discreteInner h (ϕ n - v • ϕHat n) (bdf1Diff P e n) =
        discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n) := by
      rw [← discreteInner_smul_right, hτ_nabla_e]
    have hdiff_in :
        discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
            (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) =
          discreteInner h (v • (f ∘ ϕHat n))
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
            discreteInner h (f ∘ phiExactN)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) :=
      discreteInner_sub_left h _ _ _
    calc 2 * P.τ n * eR P D.RExact R n *
          (-discreteInner h (f ∘ phiExactN) phiExactDot +
            (discreteInner h (v • (f ∘ ϕHat n)) phiExactDot -
              discreteInner h (v • (f ∘ ϕHat n)) (bdf1Diff P e n)) -
            κ * (discreteInner h (ϕ n - v • ϕHat n) phiExactDot -
              discreteInner h (ϕ n - v • ϕHat n) (bdf1Diff P e n)) + T3)
        = 2 * eR P D.RExact R n * (-(P.τ n * discreteInner h (f ∘ phiExactN) phiExactDot) +
            P.τ n * discreteInner h (v • (f ∘ ϕHat n)) phiExactDot -
            P.τ n * discreteInner h (v • (f ∘ ϕHat n)) (bdf1Diff P e n) -
            κ * (P.τ n * discreteInner h (ϕ n - v • ϕHat n) phiExactDot) +
            κ * (P.τ n * discreteInner h (ϕ n - v • ϕHat n) (bdf1Diff P e n))) +
            2 * P.τ n * eR P D.RExact R n * T3 := by ring
      _ = 2 * eR P D.RExact R n *
            (-discreteInner h (f ∘ phiExactN)
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) +
              discreteInner h (v • (f ∘ ϕHat n))
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) -
              discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n) -
              κ * discreteInner h (ϕ n - v • ϕHat n)
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) +
              κ * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n)) +
            2 * P.τ n * eR P D.RExact R n * T3 := by
          rw [ha, hb, hc, hd, he]
      _ = _ := by rw [hdiff_in]; ring
  have hv0 : 0 ≤ v := hV2.nonneg _
  have hv1 : v ≤ 1 := hV2.le_one _
  have hv_abs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, hv1⟩
  have hf_hat_l2 : discreteL2Norm h (v • (f ∘ ϕHat n)) ≤ L * Kbar := by
    have hinf : linftyNorm (f ∘ ϕHat n) ≤ Kbar := linftyNorm_le_iff.mpr fun p ↦ by
      have hp := abs_le.mp ((abs_apply_le_linftyNorm (ϕHat n) p).trans (hhat_mbp n hn1 hnN))
      exact (D.f_bounds _ hp).2.1
    rw [discreteL2Norm_smul]
    calc |v| * discreteL2Norm h (f ∘ ϕHat n)
        ≤ 1 * ((M : ℝ) * h * linftyNorm (f ∘ ϕHat n)) :=
          mul_le_mul hv_abs (discreteL2Norm_le_mul_linftyNorm hh.le _)
            (discreteL2Norm_nonneg _ _) zero_le_one
      _ = L * linftyNorm (f ∘ ϕHat n) := by rw [one_mul, ← hLM]
      _ ≤ L * Kbar := mul_le_mul_of_nonneg_left hinf D.hL.le
  have hphi_sub_l2 : discreteL2Norm h (ϕ n - v • ϕHat n) ≤ 2 * L * β := by
    have htri := discreteL2Norm_sub_le h (ϕ n) (v • ϕHat n)
    have h1 : discreteL2Norm h (ϕ n) ≤ L * β := by
      calc discreteL2Norm h (ϕ n) ≤ (M : ℝ) * h * linftyNorm (ϕ n) :=
          discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm (ϕ n) := by rw [← hLM]
        _ ≤ L * β := mul_le_mul_of_nonneg_left (_hphi_mbp n hnN) D.hL.le
    have h2 : discreteL2Norm h (v • ϕHat n) ≤ L * β := by
      rw [discreteL2Norm_smul]
      calc |v| * discreteL2Norm h (ϕHat n)
          ≤ 1 * ((M : ℝ) * h * linftyNorm (ϕHat n)) :=
            mul_le_mul hv_abs (discreteL2Norm_le_mul_linftyNorm hh.le _)
              (discreteL2Norm_nonneg _ _) zero_le_one
        _ = L * linftyNorm (ϕHat n) := by rw [one_mul, ← hLM]
        _ ≤ L * β := mul_le_mul_of_nonneg_left (hhat_mbp n hn1 hnN) D.hL.le
    linarith only [htri, h1, h2]
  have hJ13_bound :
      -2 * eR P D.RExact R n * discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n) +
          2 * κ * eR P D.RExact R n * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n) ≤
        C_hat * P.τ n * |eR P D.RExact R n| ^ 2 +
          (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 := by
    have h1 := abs_discreteInner_le h (v • (f ∘ ϕHat n)) (nablaTau e n)
    have h3 := abs_discreteInner_le h (ϕ n - v • ϕHat n) (nablaTau e n)
    have hsum_abs :
        |-2 * eR P D.RExact R n * discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n) +
            2 * κ * eR P D.RExact R n * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n)| ≤
          2 * ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) *
            discreteL2Norm h (nablaTau e n) := by
      have ha1 :
          |-2 * eR P D.RExact R n * discreteInner h (v • (f ∘ ϕHat n)) (nablaTau e n)| ≤
            2 * (L * Kbar * |eR P D.RExact R n|) * discreteL2Norm h (nablaTau e n) := by
        rw [abs_mul, abs_mul, abs_neg, abs_two]
        have hc : 0 ≤ 2 * |eR P D.RExact R n| := by positivity
        have hle := mul_le_mul_of_nonneg_left h1 hc
        have hle2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hf_hat_l2 (discreteL2Norm_nonneg h (nablaTau e n))) hc
        exact (hle.trans hle2).trans_eq (by ring)
      have ha3 :
          |2 * κ * eR P D.RExact R n * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n)| ≤
            2 * (2 * κ * L * β * |eR P D.RExact R n|) * discreteL2Norm h (nablaTau e n) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hκ]
        have hc : 0 ≤ 2 * κ * |eR P D.RExact R n| := by positivity
        have hle := mul_le_mul_of_nonneg_left h3 hc
        have hle2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hphi_sub_l2 (discreteL2Norm_nonneg h (nablaTau e n))) hc
        exact (hle.trans hle2).trans_eq (by ring)
      have h_id :
          2 * (L * Kbar * |eR P D.RExact R n|) * discreteL2Norm h (nablaTau e n) +
            2 * (2 * κ * L * β * |eR P D.RExact R n|) * discreteL2Norm h (nablaTau e n) =
          2 * ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) *
            discreteL2Norm h (nablaTau e n) := by ring
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha3, h_id])
    have hsq : 0 ≤ (Real.sqrt (64 * P.τ n / δ) *
          ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) -
        Real.sqrt (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n)) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt (64 * P.τ n / δ) * Real.sqrt (δ / (64 * P.τ n)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (64 * P.τ n / δ) * (δ / (64 * P.τ n)) = 1 := by
        field_simp [hδ0.ne', hτn.ne']
      rw [this, Real.sqrt_one]
    have hsq' :
        (Real.sqrt (64 * P.τ n / δ) *
              ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) -
            Real.sqrt (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n)) ^ 2 =
          (64 * P.τ n / δ) * ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) ^ 2 +
            (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 -
            2 * (Real.sqrt (64 * P.τ n / δ) * Real.sqrt (δ / (64 * P.τ n))) *
              ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) *
              discreteL2Norm h (nablaTau e n) := by
      simp only [sub_sq, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    rw [hrt] at hsq'
    have hcoeff :
        (64 * P.τ n / δ) * ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) ^ 2 ≤
          C_hat * P.τ n * |eR P D.RExact R n| ^ 2 := by
      have h2sq : (L * Kbar + 2 * κ * L * β) ^ 2 ≤
          2 * (L * Kbar) ^ 2 + 2 * (2 * κ * L * β) ^ 2 := by
        nlinarith only [sq_nonneg (L * Kbar - 2 * κ * L * β)]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2sq (sq_nonneg |eR P D.RExact R n|))
        (by positivity : 0 ≤ 64 * P.τ n / δ)
      calc (64 * P.τ n / δ) *
            ((L * Kbar + 2 * κ * L * β) * |eR P D.RExact R n|) ^ 2
          = (64 * P.τ n / δ) *
              ((L * Kbar + 2 * κ * L * β) ^ 2 * |eR P D.RExact R n| ^ 2) := by ring
        _ ≤ (64 * P.τ n / δ) *
              ((2 * (L * Kbar) ^ 2 + 2 * (2 * κ * L * β) ^ 2) *
                |eR P D.RExact R n| ^ 2) := hm
        _ = C_hat * P.τ n * |eR P D.RExact R n| ^ 2 := by dsimp [C_hat]; ring
    exact (le_abs_self _).trans (hsum_abs.trans (by linarith only [hsq, hsq', hcoeff]))
  have hV_sq : |v - 1| ^ 2 ≤ C_V ^ 2 * 4 *
      (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
    have h1 := hV_est n hn1 hnN
    have hsq1 : |v - 1| ≤ C_V * estigVarsigma P h D.ϕ D.RExact ϕHat R n :=
      h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_V_pos.le)
    have hsq2 : |v - 1| ^ 2 ≤ C_V ^ 2 * estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 := by
      calc |v - 1| ^ 2 ≤ (C_V * estigVarsigma P h D.ϕ D.RExact ϕHat R n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsq1 2
        _ = C_V ^ 2 * estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 := by ring
    have hς_sq : estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 ≤
        4 * (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      rw [estigVarsigma_def]
      set a := discreteL2Norm h eH
      set b := |eR P D.RExact R (n - 1)|
      set c := P.τ n
      set d := h ^ 2
      have hsq_sum : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
        sq_add_four_le a b c d
      calc (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := hsq_sum
        _ = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + h ^ 4) := by dsimp [d]; ring
    exact (hsq2.trans (mul_le_mul_of_nonneg_left hς_sq (sq_nonneg C_V))).trans_eq (by ring)
  have hf_diff_sq :
      discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 ≤
        C_f * (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
    let gPhi := f ∘ phiExactN
    let gHat := f ∘ ϕHat n
    have hsplit : v • gHat - gPhi = (gHat - gPhi) + (v - 1) • gHat := by
      ext p; simp only [gPhi, gHat, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htri : discreteL2Norm h (v • gHat - gPhi) ≤
        discreteL2Norm h (gHat - gPhi) + discreteL2Norm h ((v - 1) • gHat) := by
      rw [hsplit]; exact discreteL2Norm_add_le h _ _
    have hsq_tri : discreteL2Norm h (v • gHat - gPhi) ^ 2 ≤
        2 * discreteL2Norm h (gHat - gPhi) ^ 2 + 2 * discreteL2Norm h ((v - 1) • gHat) ^ 2 :=
      (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) htri 2).trans (sq_add_two_le _ _)
    have h1 : discreteL2Norm h (gHat - gPhi) ^ 2 ≤ Kbar ^ 2 * discreteL2Norm h eH ^ 2 := by
      rw [show discreteL2Norm h (gHat - gPhi) = discreteL2Norm h (gPhi - gHat) by
        rw [← discreteL2Norm_neg, neg_sub]]
      simpa only [gPhi, gHat, phiExactN, eH, ePhiHat_def] using
        f_grid_diff_l2_sq_le (h := h) D.f_cont D.f_deriv (fun z hz ↦ (D.f_bounds z hz).2.2)
          D.hKbar (D.gridSample_mbp h (time_mem_Icc_T P hnN hTN)) (hhat_mbp n hn1 hnN)
    have hf_hat_linfty : linftyNorm gHat ≤ Kbar := linftyNorm_le_iff.mpr fun p ↦ by
      have hp := abs_le.mp ((abs_apply_le_linftyNorm (ϕHat n) p).trans (hhat_mbp n hn1 hnN))
      exact (D.f_bounds _ hp).2.1
    have hf_hat_l2 : discreteL2Norm h gHat ≤ L * Kbar := by
      calc discreteL2Norm h gHat ≤ (M : ℝ) * h * linftyNorm gHat :=
          discreteL2Norm_le_mul_linftyNorm hh.le gHat
        _ = L * linftyNorm gHat := by rw [← hLM]
        _ ≤ L * Kbar := mul_le_mul_of_nonneg_left hf_hat_linfty D.hL.le
    have h2 : discreteL2Norm h ((v - 1) • gHat) ^ 2 ≤
        Kbar ^ 2 * L ^ 2 * C_V ^ 2 * 4 *
          (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      rw [discreteL2Norm_smul, mul_pow]
      calc |v - 1| ^ 2 * discreteL2Norm h gHat ^ 2
          ≤ (C_V ^ 2 * 4 * (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
              P.τ n ^ 2 + h ^ 4)) * (L * Kbar) ^ 2 :=
            mul_le_mul hV_sq (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hf_hat_l2 2)
              (sq_nonneg _) (by positivity)
        _ = Kbar ^ 2 * L ^ 2 * C_V ^ 2 * 4 *
              (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
            ring
    dsimp [C_f]
    have hpos_rest : 0 ≤ 2 * Kbar ^ 2 * (|eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      positivity
    linarith only [hsq_tri, h1, h2, hpos_rest]
  have hnabla_exact := gridSample_nablaTau_l2_le D P hh hLM hTN hn1 hnN
  have hJ25_bound :
      2 * eR P D.RExact R n *
            discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) +
          2 * P.τ n * eR P D.RExact R n * T3 ≤
        (1 / 2) * P.τ n * |eR P D.RExact R n| ^ 2 +
          C_J25 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
    have hJ2 :
        2 * eR P D.RExact R n *
            discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
          (1 / 4) * P.τ n * |eR P D.RExact R n| ^ 2 +
            (4 / P.τ n) * discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 *
              discreteL2Norm h
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 := by
      have hcs := abs_discreteInner_le h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
        (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)
      set A := discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) *
        discreteL2Norm h (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)
      have hsq : 0 ≤ (Real.sqrt (P.τ n / 4) * |eR P D.RExact R n| -
          Real.sqrt (4 / P.τ n) * A) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (P.τ n / 4) * Real.sqrt (4 / P.τ n) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (P.τ n / 4) * (4 / P.τ n) = 1 := by field_simp [hτn.ne']
        rw [this, Real.sqrt_one]
      have hsq' :
          (Real.sqrt (P.τ n / 4) * |eR P D.RExact R n| - Real.sqrt (4 / P.τ n) * A) ^ 2 =
            (P.τ n / 4) * |eR P D.RExact R n| ^ 2 + (4 / P.τ n) * A ^ 2 -
              2 * (Real.sqrt (P.τ n / 4) * Real.sqrt (4 / P.τ n)) * |eR P D.RExact R n| * A := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [hrt] at hsq'
      have hA_sq : A ^ 2 = discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 *
          discreteL2Norm h (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 := by
        dsimp [A]; ring
      have hprod : 2 * eR P D.RExact R n *
          discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
            (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
          2 * |eR P D.RExact R n| * A := by
        calc _ ≤ |2 * eR P D.RExact R n * discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)| :=
            le_abs_self _
          _ = 2 * |eR P D.RExact R n| * |discreteInner h (v • (f ∘ ϕHat n) - f ∘ phiExactN)
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)| := by
              rw [abs_mul, abs_mul, abs_two]
          _ ≤ 2 * |eR P D.RExact R n| * A :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg two_pos.le (abs_nonneg _))
      linarith only [hsq, hsq', hA_sq, hprod]
    have hJ2_norm :
        (4 / P.τ n) * discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 *
            discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 ≤
          4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
            (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      have hsq_ex :
          discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 ≤
            (L * D.M_t1 * P.τ n) ^ 2 :=
        pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hnabla_exact 2
      have hmul := mul_le_mul hf_diff_sq hsq_ex (sq_nonneg _)
        (by dsimp [C_f]; positivity)
      calc (4 / P.τ n) * discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 *
            discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2
          = (4 / P.τ n) * (discreteL2Norm h (v • (f ∘ ϕHat n) - f ∘ phiExactN) ^ 2 *
              discreteL2Norm h
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2) := by ring
        _ ≤ (4 / P.τ n) * ((C_f * (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
              P.τ n ^ 2 + h ^ 4)) * (L * D.M_t1 * P.τ n) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
              (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
            field_simp [hτn.ne']
    have hJ5 : 2 * P.τ n * eR P D.RExact R n * T3 ≤
        (1 / 4) * P.τ n * |eR P D.RExact R n| ^ 2 + 4 * P.τ n * |T3| ^ 2 := by
      have hsq : 0 ≤ (|eR P D.RExact R n| / 2 - 2 * |T3|) ^ 2 := sq_nonneg _
      have habs : 2 * P.τ n * eR P D.RExact R n * T3 ≤
          P.τ n * (2 * |eR P D.RExact R n| * |T3|) := by
        calc 2 * P.τ n * eR P D.RExact R n * T3
            ≤ |2 * P.τ n * eR P D.RExact R n * T3| := le_abs_self _
          _ = P.τ n * (2 * |eR P D.RExact R n| * |T3|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hτn]; ring
      have hsq_id : (|eR P D.RExact R n| / 2 - 2 * |T3|) ^ 2 =
          (1 / 4) * |eR P D.RExact R n| ^ 2 + 4 * |T3| ^ 2 -
            2 * |eR P D.RExact R n| * |T3| := by
        ring
      have hy : 2 * |eR P D.RExact R n| * |T3| ≤
          (1 / 4) * |eR P D.RExact R n| ^ 2 + 4 * |T3| ^ 2 := by
        linarith only [hsq, hsq_id]
      have hmul := mul_le_mul_of_nonneg_left hy hτn.le
      have hdist : P.τ n * ((1 / 4) * |eR P D.RExact R n| ^ 2 + 4 * |T3| ^ 2) =
          (1 / 4) * P.τ n * |eR P D.RExact R n| ^ 2 + 4 * P.τ n * |T3| ^ 2 := by
        ring
      linarith only [habs, hmul, hdist]
    have hJ25_comb :
        4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
            (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) +
          4 * P.τ n * |T3| ^ 2 ≤
        C_J25 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      have ha : 0 ≤ 4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
          (discreteL2Norm h (e (n - 1)) ^ 2 + |T3| ^ 2) := by dsimp [C_f]; positivity
      have hb : 0 ≤ 4 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by positivity
      have heq_id :
          C_J25 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) =
            (4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
              (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) +
              4 * P.τ n * |T3| ^ 2) +
            4 * (L * D.M_t1) ^ 2 * C_f * P.τ n *
              (discreteL2Norm h (e (n - 1)) ^ 2 + |T3| ^ 2) +
            4 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
              |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
        dsimp [C_J25]; ring
      linarith only [ha, hb, heq_id]
    linarith only [hJ2, hJ2_norm, hJ5, hJ25_comb]
  have hJ4_bound :
      -2 * κ * eR P D.RExact R n *
          discreteInner h (ϕ n - v • ϕHat n)
            (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) ≤
        (1 / 2) * P.τ n * |eR P D.RExact R n| ^ 2 +
          (κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 +
          C_J4 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
    have hsplit_sub :
        ϕ n - v • ϕHat n =
          -nablaTau e n + (eH - e (n - 1) + (1 - v) • ϕHat n) := by
      ext p
      simp only [e, eH, ePhi_def, ePhiHat_def, nablaTau_apply, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let rem : GridFunc M := eH - e (n - 1) + (1 - v) • ϕHat n
    have hphiHat_l2 : discreteL2Norm h (ϕHat n) ≤ L * β := by
      calc discreteL2Norm h (ϕHat n) ≤ (M : ℝ) * h * linftyNorm (ϕHat n) :=
          discreteL2Norm_le_mul_linftyNorm hh.le _
        _ = L * linftyNorm (ϕHat n) := by rw [← hLM]
        _ ≤ L * β := mul_le_mul_of_nonneg_left (hhat_mbp n hn1 hnN) D.hL.le
    have hrem_l2_sq :
        discreteL2Norm h rem ^ 2 ≤
          3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
              (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4)) := by
      have htri1 := discreteL2Norm_add_le h (eH - e (n - 1)) ((1 - v) • ϕHat n)
      have htri2 := discreteL2Norm_sub_le h eH (e (n - 1))
      have htri : discreteL2Norm h rem ≤
          discreteL2Norm h eH + discreteL2Norm h (e (n - 1)) +
            discreteL2Norm h ((1 - v) • ϕHat n) := by
        dsimp [rem]; exact htri1.trans (add_le_add htri2 le_rfl)
      have hsq3 : discreteL2Norm h rem ^ 2 ≤
          3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            discreteL2Norm h ((1 - v) • ϕHat n) ^ 2) := by
        set x1 := discreteL2Norm h eH
        set x2 := discreteL2Norm h (e (n - 1))
        set x3 := discreteL2Norm h ((1 - v) • ϕHat n)
        exact (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) htri 2).trans
          (sq_add_three_le x1 x2 x3)
      have h3 : discreteL2Norm h ((1 - v) • ϕHat n) ^ 2 ≤
          L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
            (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
        rw [discreteL2Norm_smul, mul_pow, abs_sub_comm 1 v]
        calc |v - 1| ^ 2 * discreteL2Norm h (ϕHat n) ^ 2
            ≤ (C_V ^ 2 * 4 * (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                P.τ n ^ 2 + h ^ 4)) * (L * β) ^ 2 :=
              mul_le_mul hV_sq (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hphiHat_l2 2)
                (sq_nonneg _) (by positivity)
          _ = L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
              ring
      linarith only [hsq3, h3]
    have hsplit_inner :
        -2 * κ * eR P D.RExact R n *
            discreteInner h (ϕ n - v • ϕHat n)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) =
          2 * κ * eR P D.RExact R n *
              discreteInner h (nablaTau e n)
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) +
            (-2 * κ * eR P D.RExact R n *
              discreteInner h rem
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)) := by
      rw [hsplit_sub, discreteInner_add_left, discreteInner_neg_left]; ring
    have hp1 :
        2 * κ * eR P D.RExact R n *
            discreteInner h (nablaTau e n)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) ≤
          (2 * κ * (L * D.M_t1) ^ 2 * P.τ n ^ 2) * |eR P D.RExact R n| ^ 2 +
            (κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 := by
      have hcs := abs_discreteInner_le h (nablaTau e n)
        (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)
      have hprod :
          2 * κ * eR P D.RExact R n *
              discreteInner h (nablaTau e n)
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) ≤
            2 * κ * (L * D.M_t1 * P.τ n * |eR P D.RExact R n|) *
              discreteL2Norm h (nablaTau e n) := by
        calc _ ≤ |2 * κ * eR P D.RExact R n *
              discreteInner h (nablaTau e n)
                (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)| :=
            le_abs_self _
          _ = 2 * κ * |eR P D.RExact R n| *
                |discreteInner h (nablaTau e n)
                  (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hκ]
          _ ≤ 2 * κ * |eR P D.RExact R n| *
                (discreteL2Norm h (nablaTau e n) * (L * D.M_t1 * P.τ n)) :=
              mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_left hnabla_exact (discreteL2Norm_nonneg _ _)))
                (by positivity)
          _ = 2 * κ * (L * D.M_t1 * P.τ n * |eR P D.RExact R n|) *
                discreteL2Norm h (nablaTau e n) := by ring
      have hsq : 0 ≤ (Real.sqrt (2 * κ) * (L * D.M_t1 * P.τ n * |eR P D.RExact R n|) -
          Real.sqrt (κ / 2) * discreteL2Norm h (nablaTau e n)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (2 * κ) * Real.sqrt (κ / 2) = κ := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (2 * κ) * (κ / 2) = κ ^ 2 := by ring
        rw [this, Real.sqrt_sq hκ.le]
      have hsq' :
          (Real.sqrt (2 * κ) * (L * D.M_t1 * P.τ n * |eR P D.RExact R n|) -
              Real.sqrt (κ / 2) * discreteL2Norm h (nablaTau e n)) ^ 2 =
            (2 * κ * (L * D.M_t1) ^ 2 * P.τ n ^ 2) * |eR P D.RExact R n| ^ 2 +
              (κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 -
              2 * (Real.sqrt (2 * κ) * Real.sqrt (κ / 2)) *
                (L * D.M_t1 * P.τ n * |eR P D.RExact R n|) *
                discreteL2Norm h (nablaTau e n) := by
        simp only [sub_sq, mul_pow]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [hrt] at hsq'
      linarith only [hsq, hsq', hprod]
    have hp1_tau : 2 * κ * (L * D.M_t1) ^ 2 * P.τ n ^ 2 ≤ (1 / 4) * P.τ n := by
      have h8 : 8 * κ * (L * D.M_t1) ^ 2 * P.τ n ≤ 1 := by
        have hle : P.τ n ≤ 1 / (8 * κ * (L * D.M_t1) ^ 2 + 1) := hτn_small
        have hpos : 0 < 8 * κ * (L * D.M_t1) ^ 2 + 1 := by positivity
        rw [le_div_iff₀ hpos] at hle
        linarith only [hle, hτn.le]
      have hmul := mul_le_mul_of_nonneg_right h8 hτn.le
      linarith only [hmul, show (8 * κ * (L * D.M_t1) ^ 2 * P.τ n) * P.τ n =
        4 * (2 * κ * (L * D.M_t1) ^ 2 * P.τ n ^ 2) by ring]
    have hp1' :
        2 * κ * eR P D.RExact R n *
            discreteInner h (nablaTau e n)
              (nablaTau (fun k ↦ gridSample h D.ϕ (P.time k)) n) ≤
          (1 / 4) * P.τ n * |eR P D.RExact R n| ^ 2 +
            (κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 :=
      hp1.trans (add_le_add (mul_le_mul_of_nonneg_right hp1_tau (sq_nonneg _)) le_rfl)
    have hp2 :
        -2 * κ * eR P D.RExact R n *
            discreteInner h rem
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
          (1 / 4) * P.τ n * |eR P D.RExact R n| ^ 2 +
            (4 * κ ^ 2 / P.τ n) * discreteL2Norm h rem ^ 2 *
              discreteL2Norm h
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 := by
      have hcs := abs_discreteInner_le h rem
        (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)
      set A := κ * discreteL2Norm h rem *
        discreteL2Norm h (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)
      have hsq : 0 ≤ (Real.sqrt (P.τ n / 4) * |eR P D.RExact R n| -
          Real.sqrt (4 / P.τ n) * A) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (P.τ n / 4) * Real.sqrt (4 / P.τ n) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (P.τ n / 4) * (4 / P.τ n) = 1 := by field_simp [hτn.ne']
        rw [this, Real.sqrt_one]
      have hsq' :
          (Real.sqrt (P.τ n / 4) * |eR P D.RExact R n| - Real.sqrt (4 / P.τ n) * A) ^ 2 =
            (P.τ n / 4) * |eR P D.RExact R n| ^ 2 + (4 / P.τ n) * A ^ 2 -
              2 * (Real.sqrt (P.τ n / 4) * Real.sqrt (4 / P.τ n)) * |eR P D.RExact R n| * A := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [hrt] at hsq'
      have hprod :
          -2 * κ * eR P D.RExact R n *
              discreteInner h rem
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
            2 * |eR P D.RExact R n| * A := by
        calc _ ≤ |-2 * κ * eR P D.RExact R n *
              discreteInner h rem
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)| :=
            le_abs_self _
          _ = 2 * κ * |eR P D.RExact R n| *
                |discreteInner h rem
                  (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hκ]
          _ ≤ 2 * |eR P D.RExact R n| * A := by
              have hm := mul_le_mul_of_nonneg_left hcs
                (by positivity : 0 ≤ 2 * κ * |eR P D.RExact R n|)
              refine hm.trans_eq (by dsimp [A]; ring)
      have hA_eq : (4 / P.τ n) * A ^ 2 =
          (4 * κ ^ 2 / P.τ n) * discreteL2Norm h rem ^ 2 *
            discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 := by
        dsimp [A]; ring
      linarith only [hsq, hsq', hprod, hA_eq]
    have hp2_norm :
        (4 * κ ^ 2 / P.τ n) * discreteL2Norm h rem ^ 2 *
            discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 ≤
          C_J4 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
            |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
      have hsq_ex :
          discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 ≤
            (L * D.M_t1 * P.τ n) ^ 2 :=
        pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hnabla_exact 2
      have hmul := mul_le_mul hrem_l2_sq hsq_ex (sq_nonneg _) (by positivity)
      have h1 : (4 * κ ^ 2 / P.τ n) * discreteL2Norm h rem ^ 2 *
            discreteL2Norm h
              (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2 ≤
          4 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
            (3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
              L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 +
                  h ^ 4))) := by
        calc (4 * κ ^ 2 / P.τ n) * discreteL2Norm h rem ^ 2 *
              discreteL2Norm h
                (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2
            = (4 * κ ^ 2 / P.τ n) * (discreteL2Norm h rem ^ 2 *
                discreteL2Norm h
                  (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ^ 2) := by ring
          _ ≤ (4 * κ ^ 2 / P.τ n) *
                ((3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
                    L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                      (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                        P.τ n ^ 2 + h ^ 4))) * (L * D.M_t1 * P.τ n) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 4 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
                (3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
                  L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                    (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                      P.τ n ^ 2 + h ^ 4))) := by
              field_simp [hτn.ne']
      have h2 :
          4 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
              (3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
                L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                  (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                    P.τ n ^ 2 + h ^ 4))) ≤
            C_J4 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
              |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) := by
        set Z := discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4
        have hp1_z : 0 ≤ discreteL2Norm h (e (n - 1)) ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
            |T3| ^ 2 + P.τ n ^ 2 + h ^ 4 := by positivity
        have hp2_z : 0 ≤ discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
            |T3| ^ 2 + P.τ n ^ 2 + h ^ 4 := by positivity
        have hp3_z : 0 ≤ discreteL2Norm h (e (n - 1)) ^ 2 + |T3| ^ 2 := by positivity
        have h1' : discreteL2Norm h eH ^ 2 ≤ Z := by dsimp [Z]; linarith only [hp1_z]
        have h2' : discreteL2Norm h (e (n - 1)) ^ 2 ≤ Z := by dsimp [Z]; linarith only [hp2_z]
        have h3' : discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 + P.τ n ^ 2 + h ^ 4 ≤
            Z := by dsimp [Z]; linarith only [hp3_z]
        have ha : 0 ≤ 12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n := by positivity
        have hb : 0 ≤ 12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
            (L ^ 2 * β ^ 2 * C_V ^ 2 * 4) := by positivity
        have hm1 := mul_le_mul_of_nonneg_left (add_le_add h1' h2') ha
        have hm2 := mul_le_mul_of_nonneg_left h3' hb
        have hcomb :
            4 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
                (3 * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
                  L ^ 2 * β ^ 2 * C_V ^ 2 * 4 *
                    (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                      P.τ n ^ 2 + h ^ 4))) =
              12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
                  (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2) +
                12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
                  (L ^ 2 * β ^ 2 * C_V ^ 2 * 4) *
                  (discreteL2Norm h eH ^ 2 + |eR P D.RExact R (n - 1)| ^ 2 +
                    P.τ n ^ 2 + h ^ 4) := by
          ring
        have hsum_eq :
            12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n * (Z + Z) +
              12 * κ ^ 2 * (L * D.M_t1) ^ 2 * P.τ n *
                (L ^ 2 * β ^ 2 * C_V ^ 2 * 4) * Z = C_J4 * P.τ n * Z := by
          dsimp [C_J4]; ring
        linarith only [hm1, hm2, hcomb, hsum_eq]
      exact h1.trans h2
    linarith only [hsplit_inner, hp1', hp2, hp2_norm]
  have hCR_le :
      (C_J25 + C_J4) * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) ≤
        C_R * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h (e (n - 1)) ^ 2 +
          |eR P D.RExact R (n - 1)| ^ 2 + |T3| ^ 2 + P.τ n ^ 2 + h ^ 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hτn.le)
      (by positivity)
  have hsq_nn : 0 ≤ (eR P D.RExact R n - eR P D.RExact R (n - 1)) ^ 2 := sq_nonneg _
  have hChat_comb :
      C_hat * P.τ n * |eR P D.RExact R n| ^ 2 +
          (1 / 2) * P.τ n * |eR P D.RExact R n| ^ 2 +
          (1 / 2) * P.τ n * |eR P D.RExact R n| ^ 2 =
        (C_hat + 1) * P.τ n * |eR P D.RExact R n| ^ 2 := by
    ring
  linarith only [heR_mul, hLHS, hRHS, hJ13_bound, hJ25_bound, hJ4_bound, hCR_le, hsq_nn,
    hChat_comb]

end Papers.arxiv_2502_04616
