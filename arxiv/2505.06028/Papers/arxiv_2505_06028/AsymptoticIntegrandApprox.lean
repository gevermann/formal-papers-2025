module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Papers.arxiv_2505_06028.AsymptoticRemainder
public import Papers.arxiv_2505_06028.AsymptoticTaylor
public import Papers.arxiv_2505_06028.AsymptoticTaylorOne

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Contour Integrand Taylor Approximation (`arXiv:2505.06028`, Appendix A.4)

Combines the factorwise Taylor bounds from `AsymptoticRemainder` into the uniform order-$r$
contour integrand approximation `exists_asymptTaylor_approx` used to prove Theorem
`\label{th:asympt_expansion}` (`arxiv.tex`, Appendix A.4, lines 3216–3304).

## Main declarations

- `exists_asymptTaylor_approx`: uniform $O(y^r (\|\bm{t}\| + 1)^{3r})$ remainder bound for the
  rescaled contour integrand $F(\bm{t}, y)$ on the shrinking region
  $y (\|\bm{t}\| + 1) \le \delta_0$, $y (\|\bm{t}\| + 1)^3 \le \delta_1$, uniformly over bounded
  deviation vectors $\|\bm{d}\| \le D$.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3216–3304).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open MvPowerSeries
open scoped Matrix

private lemma evalIPoly_zero {d : ℕ} (t : Fin d → ℂ) :
    evalIPoly (0 : MvPolynomial (Fin d) ℝ) t = 0 := by
  rw [evalIPoly_def, MvPolynomial.eval₂_zero]

private lemma norm_pow_sub_pow_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (a : ℕ) :
    ‖x ^ a - y ^ a‖ ≤ (a : ℝ) * B ^ (a - 1) * ‖x - y‖ := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ, show x ^ a * x - y ^ a * y = (x ^ a - y ^ a) * x + y ^ a * (x - y) by
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    cases a with
    | zero => simp
    | succ a =>
      have h1 : ‖x ^ (a + 1) - y ^ (a + 1)‖ * ‖x‖ ≤
          ((a + 1 : ℕ) : ℝ) * B ^ (a + 1) * ‖x - y‖ := by
        calc _ ≤ (((a + 1 : ℕ) : ℝ) * B ^ a * ‖x - y‖) * B :=
              mul_le_mul ih hx (norm_nonneg _) (by positivity)
          _ = ((a + 1 : ℕ) : ℝ) * B ^ (a + 1) * ‖x - y‖ := by rw [pow_succ]; ring
      have h2 : ‖y‖ ^ (a + 1) * ‖x - y‖ ≤ B ^ (a + 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
      push_cast at h1 ⊢
      linarith

private noncomputable def cumulantLogTail {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (lam τ : Fin d → ℝ) (y : ℝ) (t : Fin d → ℂ) : ℂ :=
  let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
  let z : Fin d → ℂ := fun j ↦ (Real.expVec τ j : ℂ) * Complex.exp (w j)
  ((y : ℂ) ^ 2)⁻¹ * (Complex.log (B.evalComplex z / (B.evalReal (Real.expVec τ) : ℂ)) -
    ((∑ j : Fin d, (lam j : ℂ) * w j) +
      (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (B.cumulantHessian τ j k : ℂ) * w j * w k))

private lemma log_cumulant_tail_approx {d : ℕ} (hd : 1 ≤ d) {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {lam τ : Fin d → ℝ}
    (hτ_mem : τ ∈ B.logConvDomain) (hτ_grad : B.cumulantGrad τ = lam) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ₀ > 0, ∃ M_E ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 < y → y * (‖t‖ + 1) ≤ δ₀ →
      B.evalComplex (fun j ↦ (Real.expVec τ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j)) ≠ 0 ∧
      ‖cumulantLogTail B lam τ y t - evalSeriesTrunc (remETail B τ) r y t‖ ≤
        M_E * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
  let ζ := Real.expVec τ
  let Z := B.evalReal ζ
  let H := B.cumulantHessian τ
  have hζ_near : B.ConvergesNear ζ := mem_logConvDomain_iff.mp hτ_mem
  have hZ_pos : 0 < Z := evalReal_expVec_pos_of_ne_zero hB hζ_near.onClosedPolydisc
  have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  obtain ⟨δ_B, hδB_pos, M_B, hMB_nn, hB_approx⟩ :=
    evalComplex_sub_evalSeriesTrunc_le hd (Real.expVec_pos τ) hζ_near (r + 2)
  have hU_deg := degLe_remUB B τ
  let L_U : ℝ := ∑ k ∈ Finset.range (r + 2), polyL1Norm (PowerSeries.coeff k (remUB B τ))
  have hLU_nn : 0 ≤ L_U := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hU_pow : ∀ a ∈ Finset.Ico 1 (r + 2), ∃ Ma ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 ≤ y → y * (‖t‖ + 1) ≤ 1 →
      ‖evalSeriesTrunc (remUB B τ) (r + 2) y t ^ a -
          evalSeriesTrunc (remUB B τ ^ a) (r + 2) y t‖ ≤
        Ma * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := fun a _ ↦ by
    obtain ⟨Ma, hMa_nn, hMa⟩ :=
      norm_evalSeriesTrunc_pow_sub_le (c := 1) (m := r + 2) (by omega) hU_deg a
    exact ⟨Ma, hMa_nn, fun {y} {t} hy hyt ↦ by simpa [one_mul, pow_one] using hMa hy (by simpa)⟩
  choose M_pow hMpow_nn hMpow_bd using hU_pow
  let M_alg : ℝ := ∑ a ∈ (Finset.Ico 1 (r + 2)).attach, (1 / (a.1 : ℝ)) * M_pow a.1 a.2
  have hMalg_nn : 0 ≤ M_alg := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (by positivity) (hMpow_nn a.1 a.2)
  let L_U1 : ℝ := ∑ k ∈ Finset.Ico 1 (r + 2), polyL1Norm (PowerSeries.coeff k (remUB B τ))
  have hLU1_nn : 0 ≤ L_U1 := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  let K_U : ℝ := L_U1 + M_B / Z
  have hKU_nn : 0 ≤ K_U := by positivity
  let δ₀ : ℝ := min (min δ_B 1) (1 / (4 * (K_U + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδB_pos zero_lt_one) (by positivity)
  let C_U : ℝ := ∑ a ∈ Finset.Ico 1 (r + 2), (K_U + L_U + 1) ^ (a - 1)
  have hCU_nn : 0 ≤ C_U := Finset.sum_nonneg fun _ _ ↦ by positivity
  let M_E : ℝ := 2 * K_U ^ (r + 2) + C_U * (M_B / Z) + M_alg
  refine ⟨δ₀, hδ₀_pos, M_E, by positivity, fun {y} {t} hy hyt0 ↦ ?_⟩
  let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
  let z : Fin d → ℂ := fun j ↦ (ζ j : ℂ) * Complex.exp (w j)
  let E : ℂ := cumulantLogTail B lam τ y t
  have hyt_B : y * (‖t‖ + 1) ≤ δ_B := hyt0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hyt_1 : y * (‖t‖ + 1) ≤ 1 := hyt0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1_ge1 : (1 : ℝ) ≤ ‖t‖ + 1 := by linarith [norm_nonneg t]
  have h0_rem : PowerSeries.coeff 0 (remUB B τ) = 0 := by rw [remUB_def, PowerSeries.coeff_mk]; simp
  let U : ℂ := B.evalComplex z / (Z : ℂ) - 1
  let U_tr : ℂ := evalSeriesTrunc (remUB B τ) (r + 2) y t
  have hU_tr_eq : U_tr = (Z : ℂ)⁻¹ *
      (evalSeriesTrunc (PowerSeries.mk fun q ↦ expMomentPoly B ζ q) (r + 2) y t - (Z : ℂ)) := by
    dsimp only [U_tr]; rw [evalSeriesTrunc_def, evalSeriesTrunc_def]
    rw [show r + 2 = (r + 1) + 1 from rfl]
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    have h0_B : evalIPoly (PowerSeries.coeff 0 (PowerSeries.mk fun q ↦ expMomentPoly B ζ q)) t =
        (Z : ℂ) := by rw [PowerSeries.coeff_mk, expMomentPoly_zero, evalIPoly_C]
    rw [h0_rem, h0_B, evalIPoly_zero, mul_zero, add_zero, pow_zero, one_mul,
      add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [remUB_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
      evalIPoly_mul, evalIPoly_C, one_div]
    push_cast; ring
  have hU_diff : ‖U - U_tr‖ ≤ (M_B / Z) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
    have hsub : U - U_tr = (Z : ℂ)⁻¹ * (B.evalComplex z -
        evalSeriesTrunc (PowerSeries.mk fun q ↦ expMomentPoly B ζ q) (r + 2) y t) := by
      dsimp only [U]; rw [hU_tr_eq]; field_simp [hZ_ne]; ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le]
    calc Z⁻¹ * _ ≤ Z⁻¹ * (M_B * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_left (hB_approx hy.le hyt_B) (inv_nonneg.mpr hZ_pos.le)
      _ = (M_B / Z) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by ring
  have hU_tr_le : ‖U_tr‖ ≤ L_U1 * (y * (‖t‖ + 1)) := by
    dsimp only [U_tr]; rw [evalSeriesTrunc_def]
    rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ r + 2 by omega), Finset.range_one,
      Finset.sum_singleton, h0_rem, evalIPoly_zero, mul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
    have hdeg := hU_deg k; rw [one_mul] at hdeg
    calc y ^ k * ‖evalIPoly (PowerSeries.coeff k (remUB B τ)) t‖
        ≤ y ^ k * (polyL1Norm (PowerSeries.coeff k (remUB B τ)) * (‖t‖ + 1) ^ k) :=
          mul_le_mul_of_nonneg_left (norm_evalIPoly_le (degLe_iff.mp hdeg) t) (pow_nonneg hy.le k)
      _ = polyL1Norm (PowerSeries.coeff k (remUB B τ)) * (y * (‖t‖ + 1)) ^ k := by
          rw [mul_pow]; ring
      _ ≤ polyL1Norm (PowerSeries.coeff k (remUB B τ)) * (y * (‖t‖ + 1)) :=
          mul_le_mul_of_nonneg_left
            (by simpa using pow_le_pow_of_le_one (by positivity) hyt_1 hk1) (polyL1Norm_nonneg _)
  have hU_le : ‖U‖ ≤ K_U * (y * (‖t‖ + 1)) := by
    have htri := norm_add_le (U - U_tr) U_tr; rw [sub_add_cancel] at htri
    have hpow_le : y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) ≤ y * (‖t‖ + 1) := by
      rw [← mul_pow]
      simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hyt_1 (show 1 ≤ r + 2 by omega)
    have hU_diff' : ‖U - U_tr‖ ≤ (M_B / Z) * (y * (‖t‖ + 1)) := by
      calc ‖U - U_tr‖ ≤ (M_B / Z) * (y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) := by
            linarith [hU_diff]
        _ ≤ (M_B / Z) * (y * (‖t‖ + 1)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc ‖U‖ ≤ ‖U - U_tr‖ + ‖U_tr‖ := htri
      _ ≤ (M_B / Z) * (y * (‖t‖ + 1)) + L_U1 * (y * (‖t‖ + 1)) := add_le_add hU_diff' hU_tr_le
      _ = K_U * (y * (‖t‖ + 1)) := by dsimp only [K_U]; ring
  have hU_half : ‖U‖ ≤ 1 / 2 := by
    have hyt_small : y * (‖t‖ + 1) ≤ 1 / (4 * (K_U + 1)) := hyt0.trans (min_le_right _ _)
    calc ‖U‖ ≤ K_U * (1 / (4 * (K_U + 1))) :=
          hU_le.trans (mul_le_mul_of_nonneg_left hyt_small hKU_nn)
      _ ≤ (K_U + 1) * (1 / (4 * (K_U + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp [show K_U + 1 ≠ 0 by linarith]
      _ ≤ 1 / 2 := by norm_num
  have hBz_ne : B.evalComplex z ≠ 0 := fun h0 ↦ by
    have hU1 : U = -1 := by dsimp only [U]; rw [h0, zero_div, zero_sub]
    rw [hU1, norm_neg, norm_one] at hU_half; linarith
  refine ⟨hBz_ne, ?_⟩
  have h1pU : 1 + U = B.evalComplex z / (Z : ℂ) := by dsimp only [U]; ring
  have hlog_bd := norm_log_one_add_sub_sum_le hU_half (show 1 ≤ r + 2 by omega)
  rw [h1pU] at hlog_bd
  have hlog_trunc_eq : ∑ a ∈ Finset.Ico 1 (r + 2),
        ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * evalSeriesTrunc (remUB B τ ^ a) (r + 2) y t =
      ∑ k ∈ Finset.Ico 1 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t := by
    simp_rw [evalSeriesTrunc_def, Finset.mul_sum]; rw [Finset.sum_comm]
    have h0_zero : (∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) *
        ((y : ℂ) ^ 0 * evalIPoly (PowerSeries.coeff 0 (remUB B τ ^ a)) t)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
        rw [powerSeries_coeff_pow_eq_zero_of_lt h0_rem (by omega), evalIPoly_zero]
        ring
    rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ r + 2 by omega), Finset.range_one,
      Finset.sum_singleton, h0_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < r + 2 := (Finset.mem_Ico.mp hk).2
    rw [remLogTerm_def, evalIPoly_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show k + 1 ≤ r + 2 by omega))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [evalIPoly_mul, evalIPoly_C]; push_cast; ring
    · intro a ha ha_not
      have hlt : k < a := by rw [Finset.mem_Ico] at ha ha_not; omega
      rw [powerSeries_coeff_pow_eq_zero_of_lt h0_rem hlt, evalIPoly_zero]; ring
  have hlog_poly_bd : ‖Complex.log (B.evalComplex z / (Z : ℂ)) -
        ∑ k ∈ Finset.Ico 1 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t‖ ≤
      M_E * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
    have hsplit : Complex.log (B.evalComplex z / (Z : ℂ)) -
          ∑ k ∈ Finset.Ico 1 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t =
        (Complex.log (B.evalComplex z / (Z : ℂ)) -
          ∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * U ^ a) +
        (∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * (U ^ a - U_tr ^ a)) +
        (∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) *
          (U_tr ^ a - evalSeriesTrunc (remUB B τ ^ a) (r + 2) y t)) := by
      rw [← hlog_trunc_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have h1 : ‖Complex.log (B.evalComplex z / (Z : ℂ)) -
          ∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * U ^ a‖ ≤
        2 * K_U ^ (r + 2) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
      calc _ ≤ 2 * ‖U‖ ^ (r + 2) := hlog_bd
        _ ≤ 2 * (K_U * (y * (‖t‖ + 1))) ^ (r + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU_le _) zero_le_two
        _ = 2 * K_U ^ (r + 2) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by rw [mul_pow, mul_pow]; ring
    have hU_le1 : ‖U‖ ≤ K_U + L_U + 1 :=
      (hU_le.trans (mul_le_mul_of_nonneg_left hyt_1 hKU_nn)).trans (by linarith)
    have hUtr_le1 : ‖U_tr‖ ≤ K_U + L_U + 1 :=
      (norm_evalSeriesTrunc_le (c := 1) hy.le (by simpa using hyt_1)
        (fun k _ ↦ hU_deg k)).trans (by linarith)
    have h2 : ‖∑ a ∈ Finset.Ico 1 (r + 2),
          ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * (U ^ a - U_tr ^ a)‖ ≤
        C_U * (M_B / Z) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ a ∈ Finset.Ico 1 (r + 2),
              (K_U + L_U + 1) ^ (a - 1) * ((M_B / Z) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
            have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
            calc (1 / (a : ℝ)) * ‖U ^ a - U_tr ^ a‖
                ≤ (1 / (a : ℝ)) * ((a : ℝ) * (K_U + L_U + 1) ^ (a - 1) * ‖U - U_tr‖) :=
                  mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hU_le1 hUtr_le1 a) (by positivity)
              _ = (K_U + L_U + 1) ^ (a - 1) * ‖U - U_tr‖ := by field_simp [ha_pos.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hU_diff (by positivity)
        _ = C_U * (M_B / Z) * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
            rw [← Finset.sum_mul]; dsimp only [C_U]; ring
    have h3 : ‖∑ a ∈ Finset.Ico 1 (r + 2), ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) *
          (U_tr ^ a - evalSeriesTrunc (remUB B τ ^ a) (r + 2) y t)‖ ≤
        M_alg * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach (Finset.Ico 1 (r + 2))]
      calc _ ≤ ∑ a ∈ (Finset.Ico 1 (r + 2)).attach,
              ((1 / (a.1 : ℝ)) * M_pow a.1 a.2) * (y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
            calc (1 / (a.1 : ℝ)) * ‖U_tr ^ a.1 - evalSeriesTrunc (remUB B τ ^ a.1) (r + 2) y t‖
                ≤ (1 / (a.1 : ℝ)) * (M_pow a.1 a.2 * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) :=
                  mul_le_mul_of_nonneg_left (hMpow_bd a.1 a.2 hy.le hyt_1) (by positivity)
              _ = _ := by ring
        _ = M_alg * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2) := by
            rw [← Finset.sum_mul]; dsimp only [M_alg]; ring
    dsimp only [M_E]; linarith
  have hlog1 : (y : ℂ) ^ 1 * evalIPoly (remLogTerm B τ 1) t = ∑ j : Fin d, (lam j : ℂ) * w j := by
    rw [remLogTerm_eq_logCumulantTaylorPoly, logCumulantTaylorPoly_one hB hτ_mem hτ_grad,
      pow_one, evalIPoly_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalIPoly_mul, evalIPoly_C, evalIPoly_X]; dsimp only [w]; ring
  have hlog2 : (y : ℂ) ^ 2 * evalIPoly (remLogTerm B τ 2) t =
      (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k := by
    rw [remLogTerm_eq_logCumulantTaylorPoly, logCumulantTaylorPoly_two hB hτ_mem hτ_grad,
      evalIPoly_mul, evalIPoly_C, evalIPoly_sum]
    simp_rw [evalIPoly_sum, evalIPoly_mul, evalIPoly_C, evalIPoly_X]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w, H]; push_cast; ring
  have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hE_eq : E - evalSeriesTrunc (remETail B τ) r y t = ((y : ℂ) ^ 2)⁻¹ *
      (Complex.log (B.evalComplex z / (Z : ℂ)) -
        ∑ k ∈ Finset.Ico 1 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t) := by
    have htail_eq : (y : ℂ) ^ 2 * evalSeriesTrunc (remETail B τ) r y t =
        ∑ k ∈ Finset.Ico 3 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t := by
      rw [evalSeriesTrunc_def, ← Finset.sum_range_add_sum_Ico _ hr]
      have h0_et : PowerSeries.coeff 0 (remETail B τ) = 0 := by
        rw [remETail_def, PowerSeries.coeff_mk]; simp
      rw [Finset.range_one, Finset.sum_singleton, h0_et, evalIPoly_zero, mul_zero,
        zero_add, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m + 2) (fun m hm ↦ ?_)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 2, by rw [Finset.mem_Ico] at hk ⊢; omega, by
          rw [Finset.mem_Ico] at hk; omega⟩)
        (fun m hm ↦ ?_)
      · rw [Finset.mem_Ico] at hm ⊢; omega
      · have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
        rw [remETail_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
          pow_add]; ring
    have hsplit_Ico : (∑ k ∈ Finset.Ico 1 (r + 2),
          (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t) =
        (y : ℂ) ^ 1 * evalIPoly (remLogTerm B τ 1) t +
        (y : ℂ) ^ 2 * evalIPoly (remLogTerm B τ 2) t +
        ∑ k ∈ Finset.Ico 3 (r + 2), (y : ℂ) ^ k * evalIPoly (remLogTerm B τ k) t := by
      rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 3 by omega) (show 3 ≤ r + 2 by omega)]
      rw [show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    dsimp only [E, cumulantLogTail, H, Z, ζ]
    rw [hsplit_Ico, hlog1, hlog2, ← htail_eq]; dsimp only [w, z, H, Z, ζ]; field_simp [hyc_ne]; ring
  rw [hE_eq, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
  calc (y ^ 2)⁻¹ * _ ≤ (y ^ 2)⁻¹ * (M_E * y ^ (r + 2) * (‖t‖ + 1) ^ (r + 2)) :=
        mul_le_mul_of_nonneg_left hlog_poly_bd (by positivity)
    _ = M_E * y ^ r * (‖t‖ + 1) ^ (r + 2) := by rw [pow_add]; field_simp [hy.ne']
    _ ≤ M_E * y ^ r * (‖t‖ + 1) ^ (3 * r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1_ge1 (by omega)) (by positivity)

private lemma exp_tail_approx {d : ℕ} (hd : 1 ≤ d) {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {lam τ : Fin d → ℝ}
    (hτ_mem : τ ∈ B.logConvDomain) (hτ_grad : B.cumulantGrad τ = lam) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ₀ > 0, ∃ δ₁ > 0, ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 < y → y * (‖t‖ + 1) ≤ δ₀ → y * (‖t‖ + 1) ^ 3 ≤ δ₁ →
      B.evalComplex (fun j ↦ (Real.expVec τ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j)) ≠ 0 ∧
      ‖Complex.exp (cumulantLogTail B lam τ y t) - evalSeriesTrunc (remS5 B τ) r y t‖ ≤
        M * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
  obtain ⟨δ₀, hδ₀_pos, M_E, hME_nn, hlog_tail⟩ :=
    log_cumulant_tail_approx hd hB hτ_mem hτ_grad r hr
  let L_Et : ℝ := ∑ m ∈ Finset.Ico 1 r, polyL1Norm (PowerSeries.coeff m (remETail B τ))
  have hLEt_nn : 0 ≤ L_Et := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  let K_E : ℝ := L_Et + M_E
  have hKE_nn : 0 ≤ K_E := by positivity
  let δ₁ : ℝ := min 1 (1 / (K_E + 1))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hEt_pow : ∀ s ∈ Finset.range r, ∃ Ms ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 ≤ y → y * (‖t‖ + 1) ^ 3 ≤ 1 →
      ‖evalSeriesTrunc (remETail B τ) r y t ^ s -
          evalSeriesTrunc (remETail B τ ^ s) r y t‖ ≤
        Ms * y ^ r * (‖t‖ + 1) ^ (3 * r) := fun s _ ↦
    norm_evalSeriesTrunc_pow_sub_le (c := 3) (m := r) hr (degLe_remETail B τ) s
  choose M_epow hMepow_nn hMepow_bd using hEt_pow
  let M_exp_alg : ℝ := ∑ s ∈ (Finset.range r).attach,
    (1 / ((s.1).factorial : ℝ)) * M_epow s.1 s.2
  have hMexpalg_nn : 0 ≤ M_exp_alg := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (by positivity) (hMepow_nn s.1 s.2)
  let M_exp_diff : ℝ := ∑ s ∈ Finset.range r,
    (1 / (s.factorial : ℝ)) * (s : ℝ) * (K_E + L_Et + 1) ^ (s - 1) * M_E
  have hMexpdiff_nn : 0 ≤ M_exp_diff := Finset.sum_nonneg fun s _ ↦ by positivity
  let M_tot : ℝ := K_E ^ r * Real.exp 1 + M_exp_diff + M_exp_alg
  refine ⟨δ₀, hδ₀_pos, δ₁, hδ₁_pos, M_tot, by positivity, fun {y} {t} hy hyt0 hyt1 ↦ ?_⟩
  let E : ℂ := cumulantLogTail B lam τ y t
  obtain ⟨hBz_ne, hE_diff⟩ := hlog_tail hy hyt0
  refine ⟨hBz_ne, ?_⟩
  have hyt3_1 : y * (‖t‖ + 1) ^ 3 ≤ 1 := hyt1.trans (min_le_left _ _)
  have h0_et : PowerSeries.coeff 0 (remETail B τ) = 0 := by
    rw [remETail_def, PowerSeries.coeff_mk]; simp
  let Et : ℂ := evalSeriesTrunc (remETail B τ) r y t
  have hEt_le : ‖Et‖ ≤ L_Et * (y * (‖t‖ + 1) ^ 3) := by
    dsimp only [Et]; rw [evalSeriesTrunc_def, ← Finset.sum_range_add_sum_Ico _ hr,
      Finset.range_one, Finset.sum_singleton, h0_et, evalIPoly_zero, mul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
    calc y ^ m * ‖evalIPoly (PowerSeries.coeff m (remETail B τ)) t‖
        ≤ y ^ m * (polyL1Norm (PowerSeries.coeff m (remETail B τ)) * (‖t‖ + 1) ^ (3 * m)) :=
          mul_le_mul_of_nonneg_left
            (norm_evalIPoly_le (degLe_iff.mp (degLe_remETail B τ m)) t) (by positivity)
      _ = polyL1Norm (PowerSeries.coeff m (remETail B τ)) * (y * (‖t‖ + 1) ^ 3) ^ m := by
          rw [mul_pow, pow_mul]; ring
      _ ≤ polyL1Norm (PowerSeries.coeff m (remETail B τ)) * (y * (‖t‖ + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (by simpa using pow_le_pow_of_le_one (by positivity) hyt3_1 hm1) (polyL1Norm_nonneg _)
  have hE_le : ‖E‖ ≤ K_E * (y * (‖t‖ + 1) ^ 3) := by
    have htri := norm_add_le (E - Et) Et; rw [sub_add_cancel] at htri
    have hpow_le : y ^ r * (‖t‖ + 1) ^ (3 * r) ≤ y * (‖t‖ + 1) ^ 3 := by
      rw [pow_mul, ← mul_pow]
      simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hyt3_1 hr
    have hE_diff' : ‖E - Et‖ ≤ M_E * (y * (‖t‖ + 1) ^ 3) := by
      calc ‖E - Et‖ ≤ M_E * (y ^ r * (‖t‖ + 1) ^ (3 * r)) := by linarith [hE_diff]
        _ ≤ M_E * (y * (‖t‖ + 1) ^ 3) := mul_le_mul_of_nonneg_left hpow_le hME_nn
    calc ‖E‖ ≤ ‖E - Et‖ + ‖Et‖ := htri
      _ ≤ M_E * (y * (‖t‖ + 1) ^ 3) + L_Et * (y * (‖t‖ + 1) ^ 3) := add_le_add hE_diff' hEt_le
      _ = K_E * (y * (‖t‖ + 1) ^ 3) := by dsimp only [K_E]; ring
  have hE_le1 : ‖E‖ ≤ 1 := by
    have hyt_s : y * (‖t‖ + 1) ^ 3 ≤ 1 / (K_E + 1) := hyt1.trans (min_le_right _ _)
    calc ‖E‖ ≤ K_E * (1 / (K_E + 1)) := hE_le.trans (mul_le_mul_of_nonneg_left hyt_s hKE_nn)
      _ ≤ (K_E + 1) * (1 / (K_E + 1)) := by gcongr; linarith
      _ = 1 := by field_simp [show K_E + 1 ≠ 0 by linarith]
  have hS5_eq : ∑ s ∈ Finset.range r,
        (1 / (s.factorial : ℂ)) * evalSeriesTrunc (remETail B τ ^ s) r y t =
      evalSeriesTrunc (remS5 B τ) r y t := by
    simp_rw [evalSeriesTrunc_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < r := Finset.mem_range.mp hm
    rw [remS5_def, PowerSeries.coeff_mk, evalIPoly_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (show m + 1 ≤ r by omega))]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [evalIPoly_mul, evalIPoly_C]; push_cast; ring
    · intro s _ hs_not
      have hlt : m < s := by rw [Finset.mem_range] at hs_not; omega
      rw [powerSeries_coeff_pow_eq_zero_of_lt h0_et hlt, evalIPoly_zero]; ring
  have hsplit_exp : Complex.exp E - evalSeriesTrunc (remS5 B τ) r y t =
      (Complex.exp E - ∑ s ∈ Finset.range r, E ^ s / (s.factorial : ℂ)) +
      (∑ s ∈ Finset.range r, (1 / (s.factorial : ℂ)) * (E ^ s - Et ^ s)) +
      (∑ s ∈ Finset.range r, (1 / (s.factorial : ℂ)) *
        (Et ^ s - evalSeriesTrunc (remETail B τ ^ s) r y t)) := by
    rw [← hS5_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, one_div, inv_mul_eq_div]; ring
  rw [hsplit_exp]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have h1 : ‖Complex.exp E - ∑ s ∈ Finset.range r, E ^ s / (s.factorial : ℂ)‖ ≤
      K_E ^ r * Real.exp 1 * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    calc _ ≤ ‖E‖ ^ r * Real.exp ‖E‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp E r
      _ ≤ (K_E * (y * (‖t‖ + 1) ^ 3)) ^ r * Real.exp 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hE_le r) (Real.exp_le_exp.mpr hE_le1)
            (Real.exp_pos _).le (by positivity)
      _ = K_E ^ r * Real.exp 1 * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 r]; ring
  have hEt_le1 : ‖Et‖ ≤ K_E + L_Et + 1 :=
    (hEt_le.trans (mul_le_mul_of_nonneg_left hyt3_1 hLEt_nn)).trans (by linarith)
  have hE_le_b : ‖E‖ ≤ K_E + L_Et + 1 := hE_le1.trans (by linarith)
  have h2 : ‖∑ s ∈ Finset.range r, (1 / (s.factorial : ℂ)) * (E ^ s - Et ^ s)‖ ≤
      M_exp_diff * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ s ∈ Finset.range r,
            ((1 / (s.factorial : ℝ)) * (s : ℝ) * (K_E + L_Et + 1) ^ (s - 1) * M_E) *
              (y ^ r * (‖t‖ + 1) ^ (3 * r)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          calc (1 / (s.factorial : ℝ)) * ‖E ^ s - Et ^ s‖
              ≤ (1 / (s.factorial : ℝ)) *
                  ((s : ℝ) * (K_E + L_Et + 1) ^ (s - 1) * (M_E * y ^ r * (‖t‖ + 1) ^ (3 * r))) :=
                mul_le_mul_of_nonneg_left ((norm_pow_sub_pow_le hE_le_b hEt_le1 s).trans
                  (mul_le_mul_of_nonneg_left hE_diff (by positivity))) (by positivity)
            _ = _ := by ring
      _ = M_exp_diff * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
          rw [← Finset.sum_mul]; dsimp only [M_exp_diff]; ring
  have h3 : ‖∑ s ∈ Finset.range r, (1 / (s.factorial : ℂ)) *
        (Et ^ s - evalSeriesTrunc (remETail B τ ^ s) r y t)‖ ≤
      M_exp_alg * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach (Finset.range r)]
    calc _ ≤ ∑ s ∈ (Finset.range r).attach,
            ((1 / ((s.1).factorial : ℝ)) * M_epow s.1 s.2) * (y ^ r * (‖t‖ + 1) ^ (3 * r)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          calc (1 / ((s.1).factorial : ℝ)) *
                  ‖Et ^ s.1 - evalSeriesTrunc (remETail B τ ^ s.1) r y t‖
              ≤ (1 / ((s.1).factorial : ℝ)) *
                  (M_epow s.1 s.2 * y ^ r * (‖t‖ + 1) ^ (3 * r)) :=
                mul_le_mul_of_nonneg_left (hMepow_bd s.1 s.2 hy.le hyt3_1) (by positivity)
            _ = _ := by ring
      _ = M_exp_alg * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
          rw [← Finset.sum_mul]; dsimp only [M_exp_alg]; ring
  dsimp only [M_tot]; linarith

private lemma prod_sub_prod_le {ι : Type*} (T : Finset ι) (f g : ι → ℂ) (K : ι → ℝ) (B E : ℝ)
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hK : ∀ i ∈ T, 0 ≤ K i)
    (hf : ∀ i ∈ T, ‖f i‖ ≤ B) (hg : ∀ i ∈ T, ‖g i‖ ≤ B)
    (hdiff : ∀ i ∈ T, ‖f i - g i‖ ≤ K i * E) :
    ‖(∏ i ∈ T, f i) - ∏ i ∈ T, g i‖ ≤ (∑ i ∈ T, K i) * B ^ T.card * E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, pow_succ]
    rw [show f a * (∏ i ∈ s, f i) - g a * ∏ i ∈ s, g i =
      (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prod]
    have hB0 : 0 ≤ B := by linarith
    have hprod_le : (∏ i ∈ s, ‖f i‖) ≤ B ^ s.card := by
      have hsub : ∀ t : Finset ι, (∀ i ∈ t, ‖f i‖ ≤ B) → (∏ i ∈ t, ‖f i‖) ≤ B ^ t.card := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert x u hxu ihu =>
          rw [Finset.prod_insert hxu, Finset.card_insert_of_notMem hxu, pow_succ']
          exact mul_le_mul (ht x (Finset.mem_insert_self x u))
            (ihu fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB0
      exact hsub s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h1 := mul_le_mul (hdiff a (Finset.mem_insert_self a s)) hprod_le
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (hK a (Finset.mem_insert_self a s)) hE)
    have h2 := mul_le_mul (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)))
      (norm_nonneg _) hB0
    have hBs : B ^ s.card ≤ B ^ s.card * B := le_mul_of_one_le_right (pow_nonneg hB0 _) hB
    have h1' : K a * E * B ^ s.card ≤ K a * (B ^ s.card * B) * E := by
      have hKE : 0 ≤ K a * E := mul_nonneg (hK a (Finset.mem_insert_self a s)) hE
      calc K a * E * B ^ s.card ≤ K a * E * (B ^ s.card * B) := mul_le_mul_of_nonneg_left hBs hKE
        _ = K a * (B ^ s.card * B) * E := by ring
    nlinarith [h1, h1', h2]

private lemma prod_subcritical_approx {d : ℕ} (τ : Fin d → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 < y → y * (‖t‖ + 1) ≤ δ →
      (∀ j ∈ MvPowerSeries.subcriticalSet τ,
        1 - (Real.expVec τ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j) ≠ 0) ∧
      ‖(∏ j ∈ MvPowerSeries.subcriticalSet τ,
            (1 - (Real.expVec τ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹) -
          evalSeriesTrunc (remS2 τ) r y t‖ ≤
        M * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
  let ζ := Real.expVec τ
  let S := MvPowerSeries.subcriticalSet τ
  have hS_approx_all : ∀ j ∈ S, ∃ δ > 0, ∃ M ≥ 0, ∀ u : ℂ, ‖u‖ ≤ δ →
      1 - (ζ j : ℂ) * Complex.exp u ≠ 0 ∧
      ‖(1 - (ζ j : ℂ) * Complex.exp u)⁻¹ -
          ∑ m ∈ Finset.range r,
            ((PowerSeries.coeff m (subcriticalFactorSeries (ζ j)) : ℝ) : ℂ) * u ^ m‖ ≤
        M * ‖u‖ ^ r := fun j hj ↦
    subcritical_factor_approx (Real.expVec_pos τ j)
      (by rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj) r hr
  choose δ_S hδS_pos M_S hMS_nn hS_bd using hS_approx_all
  have hδS_all : ∀ T : Finset {x // x ∈ S}, ∃ δ > 0, δ ≤ 1 ∧ ∀ a ∈ T, δ ≤ δ_S a.1 a.2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ h ↦ by simp at h⟩
    | insert a s ha ih =>
      obtain ⟨δ, hδ_pos, hδ1, hδs⟩ := ih
      refine ⟨min δ (δ_S a.1 a.2), lt_min hδ_pos (hδS_pos a.1 a.2),
        (min_le_left _ _).trans hδ1, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδs b hbs)
  obtain ⟨δ, hδ_pos, hδ1, hδS⟩ := hδS_all S.attach
  obtain ⟨M_Sprod, hMSprod_nn, hSprod_bd⟩ := norm_evalSeriesTrunc_prod_sub_le (c := 1) S
    (fun j ↦ PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (ζ j))) * MvPolynomial.X j ^ m)
    hr (fun j _ k ↦ by
      rw [one_mul, PowerSeries.coeff_mk]
      exact degLe_C_mul _ (by simpa using degLe_pow (degLe_X j) k))
  let Qj : Fin d → ℝ → (Fin d → ℂ) → ℂ := fun j y t ↦
    evalSeriesTrunc (PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (ζ j))) *
        MvPolynomial.X j ^ m) r y t
  have hQj_eq : ∀ j y t, Qj j y t = ∑ m ∈ Finset.range r,
      ((PowerSeries.coeff m (subcriticalFactorSeries (ζ j)) : ℝ) : ℂ) *
        (Complex.I * (y : ℂ) * t j) ^ m := fun j y t ↦ by
    dsimp only [Qj]; rw [evalSeriesTrunc_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_mk, evalIPoly_mul, evalIPoly_C, evalIPoly_pow, evalIPoly_X,
      mul_pow, mul_pow]; ring
  let LS : Fin d → ℝ := fun j ↦
    ∑ m ∈ Finset.range r, |PowerSeries.coeff m (subcriticalFactorSeries (ζ j))|
  have hLS_nn : ∀ j, 0 ≤ LS j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K_S : Fin d → ℝ := fun j ↦ if hj : j ∈ S then M_S j hj else 0
  have hKS_nn : ∀ j, 0 ≤ K_S j := fun j ↦ by
    dsimp only [K_S]; split_ifs with hj
    · exact hMS_nn j hj
    · exact le_rfl
  let B_S : ℝ := 1 + (∑ j ∈ S, K_S j) + ∑ j ∈ S, LS j
  have hBS_ge1 : 1 ≤ B_S := by
    have h1 : 0 ≤ ∑ j ∈ S, K_S j := Finset.sum_nonneg fun j _ ↦ hKS_nn j
    have h2 : 0 ≤ ∑ j ∈ S, LS j := Finset.sum_nonneg fun j _ ↦ hLS_nn j
    dsimp only [B_S]; linarith
  refine ⟨δ, hδ_pos, (∑ j ∈ S, K_S j) * B_S ^ S.card + M_Sprod,
    add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hKS_nn j) (by positivity)) hMSprod_nn,
    fun {y} {t} hy hyt ↦ ?_⟩
  have hyt1 : y * (‖t‖ + 1) ≤ 1 := hyt.trans hδ1
  have hw_le : ∀ j : Fin d, ‖Complex.I * (y : ℂ) * t j‖ ≤ y * (‖t‖ + 1) := fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm t j).trans (by linarith)) hy.le
  have hw_δ : ∀ j (hj : j ∈ S), ‖Complex.I * (y : ℂ) * t j‖ ≤ δ_S j hj := fun j hj ↦
    ((hw_le j).trans hyt).trans (hδS ⟨j, hj⟩ (Finset.mem_attach S ⟨j, hj⟩))
  have hne_S : ∀ j ∈ S, 1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j) ≠ 0 :=
    fun j hj ↦ (hS_bd j hj _ (hw_δ j hj)).1
  refine ⟨hne_S, ?_⟩
  have hdiff_j : ∀ j ∈ S,
      ‖(1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹ - Qj j y t‖ ≤
        K_S j * (y ^ r * (‖t‖ + 1) ^ r) := fun j hj ↦ by
    rw [hQj_eq]; simp only [K_S, hj, ↓reduceDIte]
    have hbd := (hS_bd j hj _ (hw_δ j hj)).2
    calc _ ≤ M_S j hj * (y * (‖t‖ + 1)) ^ r :=
          hbd.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hw_le j) r) (hMS_nn j hj))
      _ = M_S j hj * (y ^ r * (‖t‖ + 1) ^ r) := by rw [mul_pow]
  have hQ_le_LS : ∀ j ∈ S, ‖Qj j y t‖ ≤ LS j := fun j _ ↦ by
    rw [hQj_eq]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (norm_nonneg _) ((hw_le j).trans hyt1))
  have hQ_le : ∀ j ∈ S, ‖Qj j y t‖ ≤ B_S := fun j hj ↦ by
    have h1 : 0 ≤ ∑ i ∈ S, K_S i := Finset.sum_nonneg fun i _ ↦ hKS_nn i
    have h2 : LS j ≤ ∑ i ∈ S, LS i := Finset.single_le_sum (fun i _ ↦ hLS_nn i) hj
    have hq := hQ_le_LS j hj
    dsimp only [B_S]; linarith
  have hF_le : ∀ j ∈ S,
      ‖(1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹‖ ≤ B_S := fun j hj ↦ by
    have htri := norm_add_le
      ((1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹ - Qj j y t) (Qj j y t)
    rw [sub_add_cancel] at htri
    have hyt1' : y ^ r * (‖t‖ + 1) ^ r ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) hyt1
    have hd1 := (hdiff_j j hj).trans (mul_le_of_le_one_right (hKS_nn j) hyt1')
    have h1 : K_S j ≤ ∑ i ∈ S, K_S i := Finset.single_le_sum (fun i _ ↦ hKS_nn i) hj
    have h2 : LS j ≤ ∑ i ∈ S, LS i := Finset.single_le_sum (fun i _ ↦ hLS_nn i) hj
    have hq := hQ_le_LS j hj
    dsimp only [B_S]; linarith
  have htele := prod_sub_prod_le S
    (fun j ↦ (1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹)
    (fun j ↦ Qj j y t) K_S B_S (y ^ r * (‖t‖ + 1) ^ r) hBS_ge1 (by positivity)
    (fun j _ ↦ hKS_nn j) hF_le hQ_le hdiff_j
  have halg := hSprod_bd hy.le (by simpa using hyt1)
  rw [one_mul, ← remS2_def] at halg
  have htri := norm_add_le
    ((∏ j ∈ S, (1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹) -
      ∏ j ∈ S, Qj j y t)
    ((∏ j ∈ S, Qj j y t) - evalSeriesTrunc (remS2 τ) r y t)
  rw [sub_add_sub_cancel] at htri
  have hpow_le : (‖t‖ + 1) ^ r ≤ (‖t‖ + 1) ^ (3 * r) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg t]) (by omega)
  have hsum_bd : ‖(∏ j ∈ S, (1 - (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * t j))⁻¹) -
      evalSeriesTrunc (remS2 τ) r y t‖ ≤
      ((∑ j ∈ S, K_S j) * B_S ^ S.card + M_Sprod) * y ^ r * (‖t‖ + 1) ^ r := by
    calc _ ≤ _ + _ := htri
      _ ≤ (∑ j ∈ S, K_S j) * B_S ^ S.card * (y ^ r * (‖t‖ + 1) ^ r) +
          M_Sprod * y ^ r * (‖t‖ + 1) ^ r := add_le_add htele halg
      _ = ((∑ j ∈ S, K_S j) * B_S ^ S.card + M_Sprod) * y ^ r * (‖t‖ + 1) ^ r := by ring
  exact hsum_bd.trans (mul_le_mul_of_nonneg_left hpow_le
    (mul_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hKS_nn j) (by positivity))
      hMSprod_nn) (by positivity)))


private lemma prod_critical_approx {d : ℕ} (τ : Fin d → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ},
      0 < y → (∀ j ∈ MvPowerSeries.criticalSet τ, t j ≠ 0) → y * (‖t‖ + 1) ≤ δ →
      (∀ j ∈ MvPowerSeries.criticalSet τ, Complex.exp (Complex.I * (y : ℂ) * t j) - 1 ≠ 0) ∧
      ‖(∏ j ∈ MvPowerSeries.criticalSet τ, ((Complex.I * (y : ℂ) * t j) /
            (Complex.exp (Complex.I * (y : ℂ) * t j) - 1))) -
          evalSeriesTrunc (remS3 τ) r y t‖ ≤
        M * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
  let C := MvPowerSeries.criticalSet τ
  obtain ⟨δ_C, hδC_pos, M_C, hMC_nn, hC_bd⟩ := critical_factor_approx r hr
  obtain ⟨M_Cprod, hMCprod_nn, hCprod_bd⟩ := norm_evalSeriesTrunc_prod_sub_le (c := 1) C
    (fun j ↦ PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m)
    hr (fun j _ k ↦ by
      rw [one_mul, PowerSeries.coeff_mk]
      exact degLe_C_mul _ (by simpa using degLe_pow (degLe_X j) k))
  let Qj : Fin d → ℝ → (Fin d → ℂ) → ℂ := fun j y t ↦
    evalSeriesTrunc (PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m) r y t
  have hQj_eq : ∀ j y t, Qj j y t = ∑ m ∈ Finset.range r,
      ((PowerSeries.coeff m criticalFactorSeries : ℝ) : ℂ) *
        (Complex.I * (y : ℂ) * t j) ^ m := fun j y t ↦ by
    dsimp only [Qj]; rw [evalSeriesTrunc_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_mk, evalIPoly_mul, evalIPoly_C, evalIPoly_pow, evalIPoly_X,
      mul_pow, mul_pow]; ring
  let LC : ℝ := ∑ m ∈ Finset.range r, |PowerSeries.coeff m criticalFactorSeries|
  have hLC_nn : 0 ≤ LC := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let B_C : ℝ := 1 + M_C + LC
  have hBC_ge1 : 1 ≤ B_C := by dsimp only [B_C]; linarith
  let δ : ℝ := min 1 δ_C
  refine ⟨δ, lt_min zero_lt_one hδC_pos, (C.card : ℝ) * M_C * B_C ^ C.card + M_Cprod,
    by positivity, fun {y} {t} hy ht_ne hyt ↦ ?_⟩
  have hyt1 : y * (‖t‖ + 1) ≤ 1 := hyt.trans (min_le_left _ _)
  have hytC : y * (‖t‖ + 1) ≤ δ_C := hyt.trans (min_le_right _ _)
  have hw_le : ∀ j : Fin d, ‖Complex.I * (y : ℂ) * t j‖ ≤ y * (‖t‖ + 1) := fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm t j).trans (by linarith)) hy.le
  have hw_ne : ∀ j ∈ C, Complex.I * (y : ℂ) * t j ≠ 0 := fun j hj ↦
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')) (ht_ne j hj)
  have hne_C : ∀ j ∈ C, Complex.exp (Complex.I * (y : ℂ) * t j) - 1 ≠ 0 :=
    fun j hj ↦ (hC_bd _ (hw_ne j hj) ((hw_le j).trans hytC)).1
  refine ⟨hne_C, ?_⟩
  have hdiff_j : ∀ j ∈ C,
      ‖(Complex.I * (y : ℂ) * t j) / (Complex.exp (Complex.I * (y : ℂ) * t j) - 1) - Qj j y t‖ ≤
        M_C * (y ^ r * (‖t‖ + 1) ^ r) := fun j hj ↦ by
    rw [hQj_eq]
    have hbd := (hC_bd _ (hw_ne j hj) ((hw_le j).trans hytC)).2
    calc _ ≤ M_C * (y * (‖t‖ + 1)) ^ r :=
          hbd.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hw_le j) r) hMC_nn)
      _ = M_C * (y ^ r * (‖t‖ + 1) ^ r) := by rw [mul_pow]
  have hQ_le : ∀ j ∈ C, ‖Qj j y t‖ ≤ B_C := fun j _ ↦ by
    rw [hQj_eq]
    have hq : ‖∑ m ∈ Finset.range r, ((PowerSeries.coeff m criticalFactorSeries : ℝ) : ℂ) *
          (Complex.I * (y : ℂ) * t j) ^ m‖ ≤ LC :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (norm_nonneg _) ((hw_le j).trans hyt1))
    dsimp only [B_C]; linarith
  have hF_le : ∀ j ∈ C,
      ‖(Complex.I * (y : ℂ) * t j) / (Complex.exp (Complex.I * (y : ℂ) * t j) - 1)‖ ≤ B_C :=
    fun j hj ↦ by
      have htri := norm_add_le
        ((Complex.I * (y : ℂ) * t j) / (Complex.exp (Complex.I * (y : ℂ) * t j) - 1) - Qj j y t)
        (Qj j y t)
      rw [sub_add_cancel] at htri
      have hyt1' : y ^ r * (‖t‖ + 1) ^ r ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (by positivity) hyt1
      have hq : ‖Qj j y t‖ ≤ LC := by
        rw [hQj_eq]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (pow_le_one₀ (norm_nonneg _) ((hw_le j).trans hyt1))
      have hd1 := (hdiff_j j hj).trans (mul_le_of_le_one_right hMC_nn hyt1')
      dsimp only [B_C]; linarith
  have htele := prod_sub_prod_le C
    (fun j ↦ (Complex.I * (y : ℂ) * t j) / (Complex.exp (Complex.I * (y : ℂ) * t j) - 1))
    (fun j ↦ Qj j y t) (fun _ ↦ M_C) B_C (y ^ r * (‖t‖ + 1) ^ r) hBC_ge1 (by positivity)
    (fun _ _ ↦ hMC_nn) hF_le hQ_le hdiff_j
  simp only [Finset.sum_const, nsmul_eq_mul] at htele
  have halg := hCprod_bd hy.le (by simpa using hyt1)
  rw [one_mul, ← remS3_def] at halg
  have htri := norm_add_le
    ((∏ j ∈ C, (Complex.I * (y : ℂ) * t j) / (Complex.exp (Complex.I * (y : ℂ) * t j) - 1)) -
      ∏ j ∈ C, Qj j y t)
    ((∏ j ∈ C, Qj j y t) - evalSeriesTrunc (remS3 τ) r y t)
  rw [sub_add_sub_cancel] at htri
  have hpow_le : (‖t‖ + 1) ^ r ≤ (‖t‖ + 1) ^ (3 * r) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg t]) (by omega)
  calc _ ≤ ((C.card : ℝ) * M_C * B_C ^ C.card + M_Cprod) * y ^ r * (‖t‖ + 1) ^ r := by
        linarith [htele, halg, htri]
    _ ≤ ((C.card : ℝ) * M_C * B_C ^ C.card + M_Cprod) * y ^ r * (‖t‖ + 1) ^ (3 * r) := by gcongr

/-- Uniform order-$r$ Taylor approximation of the rescaled contour integrand $F(\bm{t}, y)$
(`arxiv.tex`, Appendix A.4, lines 3216–3304) on the shrinking region
$y (\|\bm{t}\| + 1) \le \delta_0$, $y (\|\bm{t}\| + 1)^3 \le \delta_1$, uniformly over all
bounded deviation vectors $\|\bm{d}\| \le D$. -/
theorem exists_asymptTaylor_approx {d : ℕ} (hd : 1 ≤ d)
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hB : B ≠ 0)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.ConvergesNear (Real.expVec τ)) (r : ℕ) (hr : 1 ≤ r)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ δ₀ > 0, ∃ δ₁ > 0, ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ} {dvec : Fin d → ℝ},
      0 < y → (∀ j ∈ MvPowerSeries.criticalSet τ, t j ≠ 0) →
      y * (‖t‖ + 1) ≤ δ₀ → y * (‖t‖ + 1) ^ 3 ≤ δ₁ → ‖dvec‖ ≤ D →
      let ζ := Real.expVec τ
      let S := MvPowerSeries.subcriticalSet τ
      let C := MvPowerSeries.criticalSet τ
      let Z := B.evalReal ζ
      let H := B.cumulantHessian τ
      let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
      let z : Fin d → ℂ := fun j ↦ (ζ j : ℂ) * Complex.exp (w j)
      let E : ℂ := ((y : ℂ) ^ 2)⁻¹ * (Complex.log (B.evalComplex z / (Z : ℂ)) -
        ((∑ j : Fin d, (lam j : ℂ) * w j) +
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k))
      B.evalComplex z ≠ 0 ∧ (∀ j : Fin d, 1 - z j ≠ 0) ∧
      ‖A.evalComplex z * (∏ j ∈ S, (1 - z j)⁻¹) *
          (∏ j ∈ C, (w j / (Complex.exp (w j) - 1))) *
          Complex.exp (- ∑ j : Fin d, (dvec j : ℂ) * w j) * Complex.exp E -
          ∑ k ∈ Finset.range r, (y : ℂ) ^ k * evalIPoly (asymptTaylorPoly B A τ k dvec) t‖ ≤
        M * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
  let ζ := Real.expVec τ
  let S := MvPowerSeries.subcriticalSet τ
  let C := MvPowerSeries.criticalSet τ
  obtain ⟨δ_A, hδA_pos, M_A, hMA_nn, hA_approx⟩ :=
    evalComplex_sub_evalSeriesTrunc_le hd (Real.expVec_pos τ) hA_conv r
  obtain ⟨δ_S, hδS_pos, M₂, hM₂_nn, hS2_approx⟩ := prod_subcritical_approx τ r hr
  obtain ⟨δ_C, hδC_pos, M₃, hM₃_nn, hS3_approx⟩ := prod_critical_approx τ r hr
  obtain ⟨δ₀_E, hδ₀E_pos, δ₁_E, hδ₁E_pos, M_E, hME_nn, hE_bd⟩ :=
    exp_tail_approx hd hB hτ_mem hτ_grad r hr
  let δ₀ : ℝ := min (min δ_A δ_S) (min (min δ_C δ₀_E) (min 1 (1 / ((d : ℝ) * D + 1))))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδA_pos hδS_pos)
    (lt_min (lt_min hδC_pos hδ₀E_pos) (lt_min zero_lt_one (by positivity)))
  let δ₁ : ℝ := min 1 δ₁_E
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one hδ₁E_pos
  have hdeg3_S1 : ∀ k, DegLe (3 * k) (PowerSeries.coeff k (remS1 A τ)) :=
    fun k ↦ degLe_mono (D₁ := k) (D₂ := 3 * k) (by omega) (by simpa using degLe_remS1 A τ k)
  have hdeg3_S2 : ∀ k, DegLe (3 * k) (PowerSeries.coeff k (remS2 τ)) :=
    fun k ↦ degLe_mono (D₁ := k) (D₂ := 3 * k) (by omega) (by simpa using degLe_remS2 τ k)
  have hdeg3_S3 : ∀ k, DegLe (3 * k) (PowerSeries.coeff k (remS3 τ)) :=
    fun k ↦ degLe_mono (D₁ := k) (D₂ := 3 * k) (by omega) (by simpa using degLe_remS3 τ k)
  have hdeg3_S5 : ∀ k, DegLe (3 * k) (PowerSeries.coeff k (remS5 B τ)) := degLe_remS5 B τ
  let S_12 := remS1 A τ * remS2 τ
  let S_123 := S_12 * remS3 τ
  let S_ind := S_123 * remS5 B τ
  have hdeg3_12 := degLe_series_mul hdeg3_S1 hdeg3_S2
  have hdeg3_123 := degLe_series_mul hdeg3_12 hdeg3_S3
  have hdeg3_ind := degLe_series_mul hdeg3_123 hdeg3_S5
  let L₁ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k (remS1 A τ))
  let L₂ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k (remS2 τ))
  let L₃ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k (remS3 τ))
  let L₅ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k (remS5 B τ))
  let L₁₂ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k S_12)
  let L₁₂₃ : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k S_123)
  let L_ind : ℝ := ∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k S_ind)
  let L₄ : ℝ := ∑ k ∈ Finset.range r, ((d : ℝ) * D) ^ k / (k.factorial : ℝ)
  have hL1 : 0 ≤ L₁ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL2 : 0 ≤ L₂ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL3 : 0 ≤ L₃ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL5 : 0 ≤ L₅ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL12 : 0 ≤ L₁₂ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL123 : 0 ≤ L₁₂₃ := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hLind : 0 ≤ L_ind := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  have hL4 : 0 ≤ L₄ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let M₁₂ : ℝ := M_A * (L₂ + M₂) + L₁ * M₂ + L₁ * L₂
  let M₁₂₃ : ℝ := M₁₂ * (L₃ + M₃) + L₁₂ * M₃ + L₁₂ * L₃
  let M_ind : ℝ := M₁₂₃ * (L₅ + M_E) + L₁₂₃ * M_E + L₁₂₃ * L₅
  let M₄ : ℝ := ((d : ℝ) * D) ^ r * Real.exp 1
  let M_final : ℝ := M_ind * (L₄ + M₄) + L_ind * M₄ + L_ind * L₄
  refine ⟨δ₀, hδ₀_pos, δ₁, hδ₁_pos, M_final, by positivity,
    fun {y} {t} {dvec} hy ht_ne hyt0 hyt1 hdvec ↦ ?_⟩
  intro ζ' S' C' Z' H' w z E
  have hyt_A : y * (‖t‖ + 1) ≤ δ_A := hyt0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hyt_S : y * (‖t‖ + 1) ≤ δ_S := hyt0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hyt_C : y * (‖t‖ + 1) ≤ δ_C :=
    hyt0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hyt_E0 : y * (‖t‖ + 1) ≤ δ₀_E :=
    hyt0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hyt_E1 : y * (‖t‖ + 1) ^ 3 ≤ δ₁_E := hyt1.trans (min_le_right _ _)
  have hyt3_1 : y * (‖t‖ + 1) ^ 3 ≤ 1 := hyt1.trans (min_le_left _ _)
  have hpow_le : (‖t‖ + 1) ^ r ≤ (‖t‖ + 1) ^ (3 * r) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg t]) (by omega)
  have hpow_le1 : y ^ r * (‖t‖ + 1) ^ (3 * r) ≤ 1 := by
    rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) hyt3_1
  obtain ⟨hBz_ne, hE_err⟩ := hE_bd hy hyt_E0 hyt_E1
  obtain ⟨hS_ne, hS2_err⟩ := hS2_approx hy hyt_S
  obtain ⟨hC_ne, hS3_err⟩ := hS3_approx hy ht_ne hyt_C
  have hz_ne1 : ∀ j : Fin d, 1 - z j ≠ 0 := fun j ↦ by
    by_cases hjS : j ∈ S
    · exact hS_ne j hjS
    · have hjC : j ∈ C := by
        have hnotlt : ¬ Real.exp (τ j) < 1 := fun hlt ↦ hjS (mem_subcriticalSet_iff.mpr hlt)
        exact mem_criticalSet_iff.mpr (le_antisymm (hζ_le j) (not_lt.mp hnotlt))
      have hζ1 : ζ j = 1 := by
        dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_criticalSet_iff.mp hjC
      have hzj : z j = Complex.exp (w j) := by
        dsimp only [z, ζ']; rw [Real.expVec_apply, mem_criticalSet_iff.mp hjC]; simp
      rw [hzj]; intro h0; exact hC_ne j hjC (by linear_combination -h0)
  refine ⟨hBz_ne, hz_ne1, ?_⟩
  have hS1_err : ‖A.evalComplex z - evalSeriesTrunc (remS1 A τ) r y t‖ ≤
      M_A * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    rw [remS1_def]; exact (hA_approx hy.le hyt_A).trans (by gcongr)
  have hcomb : ∀ (f₁ f₂ : ℂ) (P₁ P₂ : PowerSeries (MvPolynomial (Fin d) ℝ))
      (K₁ K₂ B₁ B₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ k, DegLe (3 * k) (PowerSeries.coeff k P₁)) →
      (∀ k, DegLe (3 * k) (PowerSeries.coeff k P₂)) →
      (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₁)) ≤ B₁ →
      (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₂)) ≤ B₂ →
      ‖f₁ - evalSeriesTrunc P₁ r y t‖ ≤ K₁ * y ^ r * (‖t‖ + 1) ^ (3 * r) →
      ‖f₂ - evalSeriesTrunc P₂ r y t‖ ≤ K₂ * y ^ r * (‖t‖ + 1) ^ (3 * r) →
      ‖f₁ * f₂ - evalSeriesTrunc (P₁ * P₂) r y t‖ ≤
        (K₁ * (B₂ + K₂) + B₁ * K₂ + B₁ * B₂) * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    intro f₁ f₂ P₁ P₂ K₁ K₂ B₁ B₂ hK₁ hK₂ hB₁ hB₂ hd₁ hd₂ hL₁' hL₂' he₁ he₂
    have ht₁ : ‖evalSeriesTrunc P₁ r y t‖ ≤ B₁ :=
      (norm_evalSeriesTrunc_le (c := 3) hy.le hyt3_1 fun k _ ↦ hd₁ k).trans hL₁'
    have ht₂ : ‖evalSeriesTrunc P₂ r y t‖ ≤ B₂ :=
      (norm_evalSeriesTrunc_le (c := 3) hy.le hyt3_1 fun k _ ↦ hd₂ k).trans hL₂'
    have hf₂ : ‖f₂‖ ≤ B₂ + K₂ := by
      have htri := norm_add_le (f₂ - evalSeriesTrunc P₂ r y t) (evalSeriesTrunc P₂ r y t)
      rw [sub_add_cancel] at htri
      have he₂' : K₂ * y ^ r * (‖t‖ + 1) ^ (3 * r) ≤ K₂ := by
        calc _ = K₂ * (y ^ r * (‖t‖ + 1) ^ (3 * r)) := by ring
          _ ≤ K₂ * 1 := mul_le_mul_of_nonneg_left hpow_le1 hK₂
          _ = K₂ := mul_one _
      linarith
    have hmul := norm_evalSeriesTrunc_mul_sub_le (c := 3) (P := P₁) (Q := P₂) (m := r) hy.le hyt3_1
      (fun k _ ↦ hd₁ k) (fun k _ ↦ hd₂ k)
    have hmul' : ‖evalSeriesTrunc P₁ r y t * evalSeriesTrunc P₂ r y t -
          evalSeriesTrunc (P₁ * P₂) r y t‖ ≤ B₁ * B₂ * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
      refine hmul.trans ?_
      have hprod_le : (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₁)) *
            (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₂)) ≤ B₁ * B₂ :=
        mul_le_mul hL₁' hL₂' (Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _) hB₁
      calc _ = ((∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₁)) *
            (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k P₂))) *
            (y ^ r * (‖t‖ + 1) ^ (3 * r)) := by ring
        _ ≤ (B₁ * B₂) * (y ^ r * (‖t‖ + 1) ^ (3 * r)) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = B₁ * B₂ * y ^ r * (‖t‖ + 1) ^ (3 * r) := by ring
    rw [show f₁ * f₂ - evalSeriesTrunc (P₁ * P₂) r y t =
      (f₁ - evalSeriesTrunc P₁ r y t) * f₂ +
      evalSeriesTrunc P₁ r y t * (f₂ - evalSeriesTrunc P₂ r y t) +
      (evalSeriesTrunc P₁ r y t * evalSeriesTrunc P₂ r y t -
        evalSeriesTrunc (P₁ * P₂) r y t) by ring]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul he₁ hf₂ (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul ht₁ he₂ (norm_nonneg _) hB₁
    linarith
  have he12 := hcomb _ _ _ _ _ _ _ _ hMA_nn hM₂_nn hL1 hL2 hdeg3_S1 hdeg3_S2 le_rfl le_rfl
    hS1_err hS2_err
  have he123 := hcomb _ _ _ _ _ _ _ _ (by positivity) hM₃_nn hL12 hL3 hdeg3_12 hdeg3_S3
    le_rfl le_rfl he12 hS3_err
  have he_ind := hcomb _ _ _ _ _ _ _ _ (by positivity) hME_nn hL123 hL5 hdeg3_123 hdeg3_S5
    le_rfl le_rfl he123 hE_err
  have hS4_L : (∑ k ∈ Finset.range r, polyL1Norm (PowerSeries.coeff k (remS4 dvec))) ≤ L₄ := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [remS4_def, PowerSeries.coeff_mk]
    refine (polyL1Norm_C_mul _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    have hlin_L : polyL1Norm (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ≤
        (d : ℝ) * D := by
      rw [polyL1Norm_neg]
      refine (polyL1Norm_sum _ _).trans ?_
      calc ∑ j : Fin d, polyL1Norm (MvPolynomial.C (dvec j) * MvPolynomial.X j)
          ≤ ∑ _j : Fin d, D := Finset.sum_le_sum fun j _ ↦
            (polyL1Norm_C_mul _ _).trans <| by
              rw [polyL1Norm_X, mul_one]
              exact (norm_le_pi_norm dvec j).trans hdvec
        _ = (d : ℝ) * D := by simp
    calc (1 / (k.factorial : ℝ)) *
            polyL1Norm ((- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ k)
        ≤ (1 / (k.factorial : ℝ)) * ((d : ℝ) * D) ^ k :=
          mul_le_mul_of_nonneg_left ((polyL1Norm_pow _ k).trans
            (pow_le_pow_left₀ (polyL1Norm_nonneg _) hlin_L k)) (by positivity)
      _ = ((d : ℝ) * D) ^ k / (k.factorial : ℝ) := by ring
  have hS4_err : ‖Complex.exp (- ∑ j : Fin d, (dvec j : ℂ) * w j) -
        evalSeriesTrunc (remS4 dvec) r y t‖ ≤ M₄ * y ^ r * (‖t‖ + 1) ^ (3 * r) := by
    let u₄ : ℂ := - ∑ j : Fin d, (dvec j : ℂ) * w j
    have htr4 : evalSeriesTrunc (remS4 dvec) r y t =
        ∑ k ∈ Finset.range r, u₄ ^ k / (k.factorial : ℂ) := by
      rw [evalSeriesTrunc_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [remS4_def, PowerSeries.coeff_mk, evalIPoly_mul, evalIPoly_C, evalIPoly_pow]
      have hlin_eval : (y : ℂ) * evalIPoly (- ∑ j : Fin d,
            MvPolynomial.C (dvec j) * MvPolynomial.X j) t = u₄ := by
        rw [show evalIPoly (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) t =
            - ∑ j : Fin d, (dvec j : ℂ) * (Complex.I * t j) by
          rw [show - ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j =
              0 - ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j by ring,
            evalIPoly_sub, evalIPoly_zero, zero_sub, evalIPoly_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
            rw [evalIPoly_mul, evalIPoly_C, evalIPoly_X]]
        dsimp only [u₄, w]; rw [mul_neg, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hlin_eval, mul_pow]; push_cast; ring
    have hu₄_le : ‖u₄‖ ≤ ((d : ℝ) * D) * (y * (‖t‖ + 1)) := by
      dsimp only [u₄]; rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin d, ‖(dvec j : ℂ) * w j‖
          ≤ ∑ _j : Fin d, D * (y * (‖t‖ + 1)) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, show w j = Complex.I * (y : ℂ) * t j from rfl,
              norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hy.le]
            exact mul_le_mul ((norm_le_pi_norm dvec j).trans hdvec)
              (mul_le_mul_of_nonneg_left ((norm_le_pi_norm t j).trans (by linarith)) hy.le)
              (by positivity) hD
        _ = ((d : ℝ) * D) * (y * (‖t‖ + 1)) := by simp [mul_assoc]
    have hu₄_le1 : ‖u₄‖ ≤ 1 := by
      have hyt_d : y * (‖t‖ + 1) ≤ 1 / ((d : ℝ) * D + 1) :=
        hyt0.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
      calc ‖u₄‖ ≤ ((d : ℝ) * D) * (1 / ((d : ℝ) * D + 1)) :=
            hu₄_le.trans (mul_le_mul_of_nonneg_left hyt_d (by positivity))
        _ ≤ ((d : ℝ) * D + 1) * (1 / ((d : ℝ) * D + 1)) := by gcongr; linarith
        _ = 1 := by field_simp [show (d : ℝ) * D + 1 ≠ 0 by positivity]
    rw [htr4]
    calc ‖Complex.exp u₄ - ∑ k ∈ Finset.range r, u₄ ^ k / (k.factorial : ℂ)‖
        ≤ ‖u₄‖ ^ r * Real.exp ‖u₄‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp u₄ r
      _ ≤ (((d : ℝ) * D) * (y * (‖t‖ + 1))) ^ r * Real.exp 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu₄_le r) (Real.exp_le_exp.mpr hu₄_le1)
            (Real.exp_pos _).le (by positivity)
      _ = M₄ * y ^ r * (‖t‖ + 1) ^ r := by dsimp only [M₄]; rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ M₄ * y ^ r * (‖t‖ + 1) ^ (3 * r) := by gcongr
  have hdeg3_S4 : ∀ k, DegLe (3 * k) (PowerSeries.coeff k (remS4 dvec)) :=
    fun k ↦ degLe_mono (D₁ := k) (D₂ := 3 * k) (by omega) (by simpa using degLe_remS4 dvec k)
  have he_final := hcomb _ _ _ _ _ _ _ _ (by positivity) (by positivity) hLind hL4
    hdeg3_ind hdeg3_S4 le_rfl hS4_L he_ind hS4_err
  have hseries_comm : S_ind * remS4 dvec =
      remS1 A τ * remS2 τ * remS3 τ * remS4 dvec * remS5 B τ := by
    dsimp only [S_ind, S_123, S_12]; ring
  have htrunc_final : evalSeriesTrunc (S_ind * remS4 dvec) r y t =
      ∑ k ∈ Finset.range r, (y : ℂ) ^ k * evalIPoly (asymptTaylorPoly B A τ k dvec) t := by
    rw [evalSeriesTrunc_def, hseries_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [asymptTaylorPoly_eq_remProd]
  rw [← htrunc_final]
  convert he_final using 2
  dsimp only [E, cumulantLogTail, w, z, S', C', H', Z', ζ', S_ind, S_123, S_12]
  ring

end Papers.arxiv_2505_06028

end
