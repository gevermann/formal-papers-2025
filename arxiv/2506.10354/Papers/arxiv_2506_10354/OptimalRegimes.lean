module

public import Papers.arxiv_2506_10354.MinimaxRateUpper
public import Papers.arxiv_2506_10354.SparseUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Optimal Regimes for the MLE, General Radii, and $n$-Sample Extensions

Establishes Theorem 1 (`thm:cases-where-mle-is-optimal`) characterizing all parameter regimes in
which the Euclidean projection MLE over $\ell_p$ balls is minimax rate-optimal, together with its
general-radius and $n$-sample extensions from `arXiv:2506.10354`:
- convex near-$\ell_1$ MLE risk bound for $1 \le p \le \underline{p}(d) = 1 + (1 + \log d)^{-1}$
  (`unitLpBall_subset_lpBall_one_exp`, `mleRisk_unitLpBall_le_of_one_le_lowerP`) via the
  $\ell_1$ local Gaussian width bound (`SparseUpper.lean`) and `Proposition prop:convex-upper`,
- per-case two-sided competitive ratio bounds (`mleCompRatio_unitLpBall_two_le`,
  `mleCompRatio_unitLpBall_le_lowerP`, `mleCompRatio_unitLpBall_outer_noise`,
  `mleCompRatio_hardSparseBall`) and the unified Theorem 1 (`thm_cases_where_mle_is_optimal`),
- general-radius minimax rates (`eqn_minimax_risk_p_general_radii_two_le`,
  `eqn_minimax_risk_p_general_radii_lt_two`), non-convex scaled MLE bound
  (`mleRisk_scaledLpBall_le_of_lt_one`), and Corollary 1 (`cor_general_radii_optimal`),
- $n$-sample minimax rates (`eqn_minimax_risk_n_obs_two_le`, `eqn_minimax_risk_n_obs_lt_two`,
  `eqn_minimax_risk_n_obs_zero`) and $n$-sample optimality Corollary 3 (`cor_n_samples_optimal`).

## Main declarations

- `Papers.«arxiv-2506.10354».unitLpBall_subset_lpBall_one_exp`
- `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_le_of_one_le_lowerP`
- `Papers.«arxiv-2506.10354».mleCompRatio_unitLpBall_two_le`
- `Papers.«arxiv-2506.10354».mleCompRatio_unitLpBall_le_lowerP`
- `Papers.«arxiv-2506.10354».mleCompRatio_unitLpBall_outer_noise`
- `Papers.«arxiv-2506.10354».mleCompRatio_hardSparseBall`
- `Papers.«arxiv-2506.10354».thm_cases_where_mle_is_optimal`
- `Papers.«arxiv-2506.10354».minimaxMSE_lpBall_bounds`
- `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_general_radii_two_le`
- `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_general_radii_lt_two`
- `Papers.«arxiv-2506.10354».mleRisk_scaledLpBall_le_of_lt_one`
- `Papers.«arxiv-2506.10354».cor_general_radii_optimal`
- `Papers.«arxiv-2506.10354».eqn_minimax_risk_n_obs_two_le`
- `Papers.«arxiv-2506.10354».eqn_minimax_risk_n_obs_lt_two`
- `Papers.«arxiv-2506.10354».eqn_minimax_risk_n_obs_zero`
- `Papers.«arxiv-2506.10354».cor_n_samples_optimal`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 2.1 (`thm:cases-where-mle-is-optimal`),
- Section 3.1 (`eqn:minimax-risk-p-general-radii`, `cor:general-radii-optimal`),
- Section 3.2 (`sec:n-observations`, $n$-sample minimax rates and optimal-regime corollary),
- Section 4.1 (`sec:proof-main-optimal-result`).

Note on intermediate proof in `main.tex:1063`: for $p \in [1, \underline{p}(d)]$ in intermediate
noise, `main.tex:1063` writes $\sigma^2 d \le \tilde{\varepsilon}^2$, which can fail when
$\sigma^2 = d^{-1}$ and $p$ is near $\underline{p}(d)$; we instead prove the direct elementary
bound $\log(e d \tilde{\varepsilon}^2) \le 4 L$ and $\sigma^2 L / \tilde{\varepsilon}^2 \le
2 \tilde{\varepsilon}^2$ to establish Theorem 1 with explicit constant $1600 \cdot 868 = 1388800$.
All results hold under standard Lean axioms.

## Formalization notes

None.
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm)

public section

/-! ### Private Helpers for Competitive Ratios and Exponents -/

private lemma compRatio_sandwich_of_bounds {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} {σ : ℝ}
    {c_lo c_hi M C : ℝ} (hc_lo : 0 < c_lo) (hM : 0 < M) (hc_hi : 0 ≤ c_hi)
    (hC : c_hi / c_lo ≤ C)
    (hlo : ENNReal.ofReal (c_lo * M) ≤ minimaxMSE Θ σ)
    (hhi : mleRisk Θ σ ≤ ENNReal.ofReal (c_hi * M)) :
    1 ≤ mleCompRatio Θ σ ∧ mleCompRatio Θ σ ≤ C ∧
      minimaxMSE Θ σ ≤ mleRisk Θ σ ∧
      mleRisk Θ σ ≤ ENNReal.ofReal C * minimaxMSE Θ σ := by
  have hmin_le : minimaxMSE Θ σ ≤ mleRisk Θ σ := minimaxMSE_le_mleRisk Θ σ
  have hmle_ne_top : mleRisk Θ σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hmin_ne_top : minimaxMSE Θ σ ≠ ⊤ := ne_top_of_le_ne_top hmle_ne_top hmin_le
  have hlo_pos : 0 < ENNReal.ofReal (c_lo * M) := ENNReal.ofReal_pos.mpr (mul_pos hc_lo hM)
  have hmin_ne_zero : minimaxMSE Θ σ ≠ 0 := (lt_of_lt_of_le hlo_pos hlo).ne'
  have hmin_toReal_pos : 0 < (minimaxMSE Θ σ).toReal :=
    ENNReal.toReal_pos hmin_ne_zero hmin_ne_top
  have hlo_r : c_lo * M ≤ (minimaxMSE Θ σ).toReal := by
    have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hmin_ne_top).mpr hlo
    rwa [ENNReal.toReal_ofReal (mul_pos hc_lo hM).le] at this
  have hhi_r : (mleRisk Θ σ).toReal ≤ c_hi * M := by
    have := (ENNReal.toReal_le_toReal hmle_ne_top ENNReal.ofReal_ne_top).mpr hhi
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc_hi hM.le)] at this
  have hmin_le_mle_r : (minimaxMSE Θ σ).toReal ≤ (mleRisk Θ σ).toReal :=
    (ENNReal.toReal_le_toReal hmin_ne_top hmle_ne_top).mpr hmin_le
  have hcomp_ge1 : 1 ≤ mleCompRatio Θ σ := by
    rw [mleCompRatio_def]
    exact (one_le_div hmin_toReal_pos).mpr hmin_le_mle_r
  have hcomp_leC : mleCompRatio Θ σ ≤ C := by
    rw [mleCompRatio_def]
    have hdiv_le : (mleRisk Θ σ).toReal / (minimaxMSE Θ σ).toReal ≤ (c_hi * M) / (c_lo * M) :=
      div_le_div₀ (mul_nonneg hc_hi hM.le) hhi_r (mul_pos hc_lo hM) hlo_r
    have heq : (c_hi * M) / (c_lo * M) = c_hi / c_lo := by field_simp [hM.ne', hc_lo.ne']
    exact hdiv_le.trans (heq ▸ hC)
  have hC_nn : 0 ≤ C := le_trans (div_nonneg hc_hi hc_lo.le) hC
  have hsnd_hi : mleRisk Θ σ ≤ ENNReal.ofReal C * minimaxMSE Θ σ := by
    calc mleRisk Θ σ ≤ ENNReal.ofReal (c_hi * M) := hhi
      _ ≤ ENNReal.ofReal (C * (c_lo * M)) := ENNReal.ofReal_le_ofReal <| by
          have hcm : c_hi * M = (c_hi / c_lo) * (c_lo * M) := by field_simp [hc_lo.ne']
          rw [hcm]
          exact mul_le_mul_of_nonneg_right hC (mul_pos hc_lo hM).le
      _ = ENNReal.ofReal C * ENNReal.ofReal (c_lo * M) := ENNReal.ofReal_mul hC_nn
      _ ≤ ENNReal.ofReal C * minimaxMSE Θ σ := mul_le_mul_right hlo _
  exact ⟨hcomp_ge1, hcomp_leC, hmin_le, hsnd_hi⟩

private lemma d_rpow_inv_holderConj_le_exp {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p)
    (hp_le : p ≤ lowerP d) :
    (d : ℝ) ^ (holderConjReal p)⁻¹ ≤ Real.exp 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hp_sub : p - 1 ≤ (Real.log (d : ℝ) + 1)⁻¹ := by
    rw [lowerP_def, one_div] at hp_le
    linarith
  have hconj_ge : 2 + Real.log (d : ℝ) ≤ holderConjReal p := by
    have hinv : Real.log (d : ℝ) + 1 ≤ (p - 1)⁻¹ :=
      (le_inv_comm₀ (by linarith) (by linarith)).mp hp_sub
    have hq_eq : holderConjReal p = 1 + (p - 1)⁻¹ := by
      rw [holderConjReal_def]
      field_simp [(by linarith : p - 1 ≠ 0)]
      ring
    linarith
  have hinv_le : (holderConjReal p)⁻¹ ≤ (2 + Real.log (d : ℝ))⁻¹ :=
    inv_anti₀ (by linarith) hconj_ge
  have hexp_le : (holderConjReal p)⁻¹ * Real.log (d : ℝ) ≤ 1 := by
    calc (holderConjReal p)⁻¹ * Real.log (d : ℝ)
        ≤ (2 + Real.log (d : ℝ))⁻¹ * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_right hinv_le hlogd
      _ = Real.log (d : ℝ) / (2 + Real.log (d : ℝ)) := by rw [inv_mul_eq_div]
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [Real.rpow_def_of_pos hd_pos, mul_comm]
  exact Real.exp_le_exp.mpr hexp_le

private lemma rpow_inv_le_two {t : ℝ} (ht : 1 ≤ t) : t ^ t⁻¹ ≤ 2 := by
  have ht_pos : 0 < t := by linarith
  have hsub := Real.log_le_sub_one_of_pos (div_pos ht_pos (Real.exp_pos 1))
  rw [Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hsub
  have hlogt : Real.log t ≤ t / Real.exp 1 := by linarith
  have hmul : t⁻¹ * Real.log t ≤ (Real.exp 1)⁻¹ := by
    calc t⁻¹ * Real.log t ≤ t⁻¹ * (t / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hlogt (inv_nonneg.mpr ht_pos.le)
      _ = (Real.exp 1)⁻¹ := by field_simp [ht_pos.ne']
  have hexp_sq : (Real.exp ((Real.exp 1)⁻¹)) ^ 2 < 2 ^ 2 := by
    have he2 : 2 ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h2e : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos 1)).mpr he2
    calc (Real.exp ((Real.exp 1)⁻¹)) ^ 2
        = Real.exp (2 * (Real.exp 1)⁻¹) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h2e
      _ < 4 := by linarith [Real.exp_one_lt_d9]
      _ = 2 ^ 2 := by norm_num
  have hexp_lt2 : Real.exp ((Real.exp 1)⁻¹) ≤ 2 := by
    nlinarith [Real.exp_pos ((Real.exp 1)⁻¹)]
  rw [Real.rpow_def_of_pos ht_pos, mul_comm]
  exact (Real.exp_le_exp.mpr hmul).trans hexp_lt2

private lemma lowerP_lt_two {d : ℕ} (hd : 2 ≤ d) : lowerP d < 2 := by
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  rw [lowerP_def, one_div]
  have hinv : (Real.log (d : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-! ### Convex Near-$\ell_1$ MLE Risk Bound ($1 \le p \le \underline{p}(d)$) -/

/-- For $d \ge 1$ and $1 \le p \le \underline{p}(d) = 1 + (1 + \log d)^{-1}$, the unit $\ell_p$ ball
is contained in $e \, \mathsf{B}_1^d$. -/
theorem unitLpBall_subset_lpBall_one_exp {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 ≤ p)
    (hp_le : p ≤ lowerP d) :
    unitLpBall d (ENNReal.ofReal p) ⊆ lpBall d 1 (Real.exp 1) := by
  intro x hx
  rw [mem_unitLpBall_iff] at hx
  rw [mem_lpBall_iff]
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · rw [ENNReal.ofReal_one] at hx
    exact hx.trans (Real.one_le_exp zero_le_one)
  · have hp_ge1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
    have hholder := lpNorm_le_mul_lpNorm_of_le (p := 1) (q := ENNReal.ofReal p) one_ne_zero
      hp_ge1_e ENNReal.ofReal_ne_top x
    have hexp : (1 : ℝ≥0∞).toReal⁻¹ - (ENNReal.ofReal p).toReal⁻¹ = (holderConjReal p)⁻¹ := by
      rw [ENNReal.toReal_one, inv_one, ENNReal.toReal_ofReal (by linarith)]
      linarith [inv_add_inv_holderConjReal (by linarith) hp_gt1.ne']
    rw [hexp] at hholder
    calc lpNorm 1 x ≤ (d : ℝ) ^ (holderConjReal p)⁻¹ * lpNorm (ENNReal.ofReal p) x := hholder
      _ ≤ (d : ℝ) ^ (holderConjReal p)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      _ = (d : ℝ) ^ (holderConjReal p)⁻¹ := mul_one _
      _ ≤ Real.exp 1 := d_rpow_inv_holderConj_le_exp hd hp_gt1 hp_le

private lemma mleRisk_unitLpBall_le_of_one_le_lowerP_mid {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ}
    (hp1 : 1 ≤ p) (hp_le : p ≤ lowerP d) {σ : ℝ} (hσ : 0 < σ)
    (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2) (hhi : σ ^ 2 < (1 + Real.log (d : ℝ))⁻¹) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (1600 * controlFn d (ENNReal.ofReal p) σ) := by
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd2)
  have hlower_lt2 : lowerP d < 2 := lowerP_lt_two hd2
  have hp2 : p < 2 := lt_of_le_of_lt hp_le hlower_lt2
  have hp_pos : 0 < p := by linarith
  have hp_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have hp_lt2_e : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp2
  have hσ_lt1 : σ < 1 := by
    have h1 : σ ^ 2 < 1 := hhi.trans (inv_lt_one_of_one_lt₀ (by linarith))
    nlinarith
  have hdp_ge1 : 1 ≤ (d : ℝ) * σ ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp_pos.ne'],
      Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2) = p by ring] at h1
    exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 hd_pos.le)
  let L : ℝ := Real.log (Real.exp 1 * (d : ℝ) * σ ^ p)
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hdp_ge1]
  have hL_le : L ≤ 1 + Real.log (d : ℝ) := by
    dsimp [L]
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hσ p).ne']
    linarith [Real.log_nonpos (Real.rpow_nonneg hσ.le p)
      (Real.rpow_le_one hσ.le hσ_lt1.le hp_pos.le)]
  let epsTildeSq : ℝ := (σ ^ 2 * L) ^ (1 - p / 2)
  let epsTilde : ℝ := Real.sqrt epsTildeSq
  have hctrl : controlFn d (ENNReal.ofReal p) σ = epsTildeSq := by
    rw [controlFn_mid_noise hp_lt2_e (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hlo) hhi,
      ENNReal.toReal_ofReal hp_pos.le]
  rw [hctrl]
  have hu_pos : 0 < σ ^ 2 * L := mul_pos (sq_pos_of_pos hσ) (by linarith)
  have hu_le1 : σ ^ 2 * L ≤ 1 :=
    (mul_le_mul hhi.le hL_le (by linarith) (inv_nonneg.mpr (by linarith))).trans_eq
      (inv_mul_cancel₀ (by linarith))
  have hepsTildeSq_pos : 0 < epsTildeSq := Real.rpow_pos_of_pos hu_pos _
  have hepsTildeSq_le1 : epsTildeSq ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 (by linarith)
  have hepsTilde_hi : epsTilde ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hepsTildeSq_le1⟩
  have hepsTilde_lo : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ epsTilde := by
    have hd_m1_le : (d : ℝ) ^ (-1 : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ?_
      have : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hd_le_epsTildeSq : (d : ℝ) ^ (1 - 2 / p) ≤ epsTildeSq := by
      have hpow : (d : ℝ) ^ (1 - 2 / p) = ((d : ℝ) ^ (-(2 / p))) ^ (1 - p / 2) := by
        rw [← Real.rpow_mul hd_pos.le]
        congr 1
        field_simp [hp_pos.ne']
        ring
      rw [hpow]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _)
        (hlo.trans (le_mul_of_one_le_right (sq_nonneg σ) hL_ge1)) (by linarith)
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (hd_m1_le.trans hd_le_epsTildeSq))
    rw [← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    norm_num
  have hepsTilde_pos : 0 < epsTilde := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hepsTilde_lo
  have hepsTilde_sq : epsTilde ^ 2 = epsTildeSq := Real.sq_sqrt hepsTildeSq_pos.le
  have hw_sq := gaussianWidthSet_closedBall_inter_unitLpBall_one_sq_le hd hepsTilde_lo hepsTilde_hi
  rw [hepsTilde_sq] at hw_sq
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := unitLpBall d (ENNReal.ofReal p)
  have hcl : IsClosed Θ :=
    show IsClosed (unitLpBall d (ENNReal.ofReal p)) from
      unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  have hconv : Convex ℝ Θ :=
    show Convex ℝ (unitLpBall d (ENNReal.ofReal p)) from
      unitLpBall_def _ _ ▸ convex_lpBall d hp_e1 1
  have hsym : symmetral Θ = Θ :=
    show symmetral (unitLpBall d (ENNReal.ofReal p)) = unitLpBall d (ENNReal.ofReal p) from
      unitLpBall_def _ _ ▸ symmetral_lpBall d hp_e1 1
  let ε : ℝ := Real.exp 1 * epsTilde
  have hε_pos : 0 < ε := mul_pos (Real.exp_pos 1) hepsTilde_pos
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ
  let B₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) epsTilde ∩ unitLpBall d 1
  have hB_inc : B₁ ⊆ Real.exp 1 • B₀ := by
    intro x ⟨hx_ball, hx_sym⟩
    rw [hsym] at hx_sym
    have hx_l1 : x ∈ Real.exp 1 • unitLpBall d 1 := by
      rw [smul_unitLpBall_eq one_ne_zero (Real.exp_pos 1)]
      exact unitLpBall_subset_lpBall_one_exp hd hp1 hp_le hx_sym
    rcases Set.mem_smul_set.mp hx_l1 with ⟨y, hy1, rfl⟩
    refine ⟨y, ⟨?_, hy1⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball ⊢
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le] at hx_ball
    exact (mul_le_mul_iff_right₀ (Real.exp_pos 1)).mp hx_ball
  have hB₀_bd : Real.exp 1 • B₀ ⊆ Metric.closedBall 0 ε := by
    rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le]
    exact mul_le_mul_of_nonneg_left hy (Real.exp_pos 1).le
  have hw₁_nn : 0 ≤ gaussianWidthSet B₁ :=
    gaussianWidthSet_nonneg (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  have hw₁_le : gaussianWidthSet B₁ ≤ gaussianWidthSet (Real.exp 1 • B₀) :=
    gaussianWidthSet_mono hB_inc (Metric.isBounded_closedBall.subset hB₀_bd)
  rw [gaussianWidthSet_smul_of_nonneg (Real.exp_pos 1).le B₀] at hw₁_le
  have hw₁_sq : gaussianWidthSet B₁ ^ 2 ≤ Real.exp 2 * gaussianWidthSet B₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ hw₁_nn hw₁_le 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    simp
  have hbdd : BddBelow {v : ℝ | ∃ ε' > 0, v = ε' ^ 2 + (σ ^ 2 / ε' ^ 2) *
      gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε' ∩ symmetral Θ) ^ 2} :=
    ⟨0, fun _ ⟨_, _, hv⟩ ↦ by rw [hv]; positivity⟩
  have heps_1 : epsStarSq Θ σ ≤
      Real.exp 2 * epsTildeSq + (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2 := by
    rw [epsStarSq_def]
    refine (csInf_le hbdd ⟨ε, hε_pos, rfl⟩).trans ?_
    have hε_sq : ε ^ 2 = Real.exp 2 * epsTildeSq := by
      dsimp [ε]
      rw [mul_pow, hepsTilde_sq, ← Real.exp_nat_mul]
      simp
    have hterm2 : (σ ^ 2 / ε ^ 2) * gaussianWidthSet B₁ ^ 2 ≤
        (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2 := by
      calc (σ ^ 2 / ε ^ 2) * gaussianWidthSet B₁ ^ 2
          ≤ (σ ^ 2 / ε ^ 2) * (Real.exp 2 * gaussianWidthSet B₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hw₁_sq (by positivity)
        _ = (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2 := by
            rw [hε_sq]
            field_simp [(Real.exp_pos 2).ne', hepsTildeSq_pos.ne']
    linarith [hε_sq]
  have hσ_rpow_le : σ ^ (2 - 2 * p) ≤ Real.exp 2 := by
    have h1 : σ ^ (2 - 2 * p) = (σ ^ 2) ^ (1 - p) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat]
      congr 1; ring
    have h2 : (σ ^ 2) ^ (1 - p) ≤ ((d : ℝ) ^ (-(2 / p))) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos _) hlo (by linarith)
    have h3 : ((d : ℝ) ^ (-(2 / p))) ^ (1 - p) ≤ Real.exp 2 := by
      rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
      · simp only [sub_self, Real.rpow_zero]
        exact Real.one_le_exp (by norm_num)
      · have h_exp : ((d : ℝ) ^ (-(2 / p))) ^ (1 - p) = ((d : ℝ) ^ (holderConjReal p)⁻¹) ^ 2 := by
          have hex : -(2 / p) * (1 - p) = (holderConjReal p)⁻¹ * 2 := by
            rw [holderConjReal_def, inv_div]
            field_simp [hp_pos.ne']
            ring
          rw [← Real.rpow_mul hd_pos.le, hex, Real.rpow_mul hd_pos.le]
          conv_rhs => rw [← Real.rpow_natCast, Nat.cast_ofNat]
        rw [h_exp, show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; simp]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _)
          (d_rpow_inv_holderConj_le_exp hd hp_gt1 hp_le) 2
    exact h1.symm ▸ h2.trans h3
  have hlog_ed_le : Real.log (Real.exp 1 * (d : ℝ) * epsTildeSq) ≤ 4 * L := by
    have hsplit : Real.exp 1 * (d : ℝ) * epsTildeSq =
        (Real.exp 1 * (d : ℝ) * σ ^ p) * σ ^ (2 - 2 * p) * L ^ (1 - p / 2) := by
      dsimp [epsTildeSq]
      rw [Real.mul_rpow (sq_nonneg σ) (by linarith), ← Real.rpow_natCast σ 2,
        ← Real.rpow_mul hσ.le, Nat.cast_ofNat]
      have hpow_σ : σ ^ p * σ ^ (2 - 2 * p) = σ ^ ((2 : ℝ) * (1 - p / 2)) := by
        rw [← Real.rpow_add hσ]
        congr 1; ring
      linear_combination (Real.exp 1 * (d : ℝ) * L ^ (1 - p / 2)) * hpow_σ.symm
    rw [hsplit, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hσ _).ne',
      Real.log_rpow (by linarith : 0 < L)]
    have hlog1 : Real.log (σ ^ (2 - 2 * p)) ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (Real.rpow_pos_of_pos hσ _) hσ_rpow_le
    have hlog2 : (1 - p / 2) * Real.log L ≤ L - 1 := by
      have hLlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hLlog_le : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
      calc (1 - p / 2) * Real.log L ≤ 1 * Real.log L :=
            mul_le_mul_of_nonneg_right (by linarith) hLlog_nn
        _ = Real.log L := one_mul _
        _ ≤ L - 1 := hLlog_le
    change L + Real.log (σ ^ (2 - 2 * p)) + (1 - p / 2) * Real.log L ≤ 4 * L
    linarith
  have hprod_le : σ ^ 2 * L / epsTildeSq ≤ 2 * epsTildeSq := by
    have heq : σ ^ 2 * L / epsTildeSq = (σ ^ 2) ^ (p - 1) * L ^ (p - 1) * epsTildeSq := by
      dsimp [epsTildeSq]
      rw [← Real.mul_rpow (sq_nonneg σ) (by linarith)]
      have h1 : (σ ^ 2 * L) ^ (p - 1) * (σ ^ 2 * L) ^ (1 - p / 2) =
          (σ ^ 2 * L) / (σ ^ 2 * L) ^ (1 - p / 2) := by
        rw [← Real.rpow_add hu_pos, eq_div_iff (Real.rpow_pos_of_pos hu_pos _).ne',
          ← Real.rpow_add hu_pos, show p - 1 + (1 - p / 2) + (1 - p / 2) = 1 by ring,
          Real.rpow_one]
      exact h1.symm
    rw [heq]
    have hσp1 : (σ ^ 2) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (sq_nonneg σ) (by nlinarith [hσ_lt1]) (by linarith)
    have hLp1 : L ^ (p - 1) ≤ 2 := by
      let t : ℝ := 1 + Real.log (d : ℝ)
      have ht1 : 1 ≤ t := by dsimp [t]; linarith
      have hp_sub_t : p - 1 ≤ t⁻¹ := by
        rw [lowerP_def, one_div, add_comm (Real.log (d : ℝ)) 1] at hp_le
        dsimp [t]
        linarith
      calc L ^ (p - 1) ≤ t ^ (p - 1) :=
            Real.rpow_le_rpow (by linarith) hL_le (by linarith)
        _ ≤ t ^ t⁻¹ := Real.rpow_le_rpow_of_exponent_le ht1 hp_sub_t
        _ ≤ 2 := rpow_inv_le_two ht1
    have hmul2 : (σ ^ 2) ^ (p - 1) * L ^ (p - 1) ≤ 2 :=
      (mul_le_mul hσp1 hLp1 (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul 2)
    exact mul_le_mul_of_nonneg_right hmul2 hepsTildeSq_pos.le
  have hterm2_le : (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2 ≤ 384 * epsTildeSq := by
    calc (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2
        ≤ (σ ^ 2 / epsTildeSq) * (48 * Real.log (Real.exp 1 * (d : ℝ) * epsTildeSq)) :=
          mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ ≤ (σ ^ 2 / epsTildeSq) * (48 * (4 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ed_le (by norm_num))
            (by positivity)
      _ = 192 * (σ ^ 2 * L / epsTildeSq) := by ring
      _ ≤ 192 * (2 * epsTildeSq) := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ = 384 * epsTildeSq := by ring
  have hexp2_lt8 : Real.exp 2 ≤ 8 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    have h1 := Real.exp_one_lt_d9
    have h2 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc (Real.exp 1) ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ h2 h1.le 2
      _ ≤ 8 := by norm_num
  have heps_final : 4 * epsStarSq Θ σ ≤ 1600 * epsTildeSq := by
    calc 4 * epsStarSq Θ σ
        ≤ 4 * (Real.exp 2 * epsTildeSq + (σ ^ 2 / epsTildeSq) * gaussianWidthSet B₀ ^ 2) := by
          linarith [heps_1]
      _ ≤ 4 * (8 * epsTildeSq + 384 * epsTildeSq) := by
          gcongr
      _ ≤ 1600 * epsTildeSq := by linarith
  refine (mleRisk_le_four_mul_epsStarSq hcl hconv σ).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal heps_final

/-- Convex near-$\ell_1$ MLE risk bound (`main.tex:1008-1068`):
for $d \ge 1$, $1 \le p \le \underline{p}(d)$, and $\sigma > 0$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 1600 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem mleRisk_unitLpBall_le_of_one_le_lowerP {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 ≤ p)
    (hp_le : p ≤ lowerP d) {σ : ℝ} (hσ : 0 < σ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal (1600 * controlFn d (ENNReal.ofReal p) σ) := by
  have hp_pos : 0 < p := by linarith
  have hp2 : p ≤ 2 := hp_le.trans (lowerP_le_two hd)
  have hp_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have hp_e2 : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  have hconv : Convex ℝ (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ convex_lpBall d hp_e1 1
  have hsym : symmetral (unitLpBall d (ENNReal.ofReal p)) = unitLpBall d (ENNReal.ofReal p) :=
    unitLpBall_def _ _ ▸ symmetral_lpBall d hp_e1 1
  by_cases hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2
  · have hmle4 : mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤ ENNReal.ofReal 4 := by
      refine (mleRisk_le_four_mul_setRad_symmetral_sq hcl σ).trans_eq ?_
      rw [hsym, setRad_unitLpBall_of_le_two hd hp0 hp_e2, one_pow, mul_one]
    have hctrl1 : 1 ≤ controlFn d (ENNReal.ofReal p) σ := by
      rcases lt_or_ge (ENNReal.ofReal p) 2 with hlt | hge
      · rw [controlFn_high_noise hlt hhi]
      · have hp_eq2 : p = 2 := by
          have : 2 ≤ p := by
            rwa [← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hge
          linarith
        subst hp_eq2
        have hd1 : d = 1 := by
          by_contra hne
          linarith [lowerP_lt_two (by omega : 2 ≤ d)]
        subst hd1
        simp only [Nat.cast_one, Real.log_one, add_zero, inv_one] at hhi
        rw [ENNReal.ofReal_ofNat, controlFn_of_two_le le_rfl]
        simp [min_eq_right hhi]
    exact hmle4.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · push Not at hhi
    by_cases hlo : σ ^ 2 < (d : ℝ) ^ (-(2 / p))
    · have hmle_dim := mleRisk_le_noise_dim_of_convex hcl hconv σ
      have hctrl_eq : controlFn d (ENNReal.ofReal p) σ = σ ^ 2 * (d : ℝ) := by
        rcases lt_or_ge (ENNReal.ofReal p) 2 with hlt | hge
        · rw [controlFn_low_noise hlt hhi (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hlo)]
        · have hp_eq2 : p = 2 := by
            have : 2 ≤ p := by
              rwa [← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hge
            linarith
          subst hp_eq2
          have hd1 : d = 1 := by
            by_contra hne
            linarith [lowerP_lt_two (by omega : 2 ≤ d)]
          subst hd1
          simp only [Nat.cast_one, Real.log_one, add_zero, inv_one] at hhi
          rw [ENNReal.ofReal_ofNat, controlFn_of_two_le le_rfl]
          simp [min_eq_left hhi.le]
      rw [hctrl_eq]
      exact hmle_dim.trans (ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]))
    · push Not at hlo
      have hd2 : 2 ≤ d := by
        by_contra hd_lt
        have hd1 : d = 1 := by omega
        subst hd1
        simp only [Nat.cast_one, Real.log_one, add_zero, inv_one, Real.one_rpow] at hhi hlo
        linarith
      exact mleRisk_unitLpBall_le_of_one_le_lowerP_mid hd2 hp1 hp_le hσ hlo hhi

/-! ### Per-Case Optimality and Theorem 1 (`thm:cases-where-mle-is-optimal`) -/

/-- For $d \ge 1$, $2 \le p \le \infty$, and $\sigma \in \mathbb{R}$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 4 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem mleRisk_unitLpBall_le_four_mul_controlFn_of_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (σ : ℝ) :
    mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal (4 * controlFn d p σ) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp2
  have hcl : IsClosed (unitLpBall d p) := unitLpBall_def _ _ ▸ isClosed_lpBall d p 1
  have hconv : Convex ℝ (unitLpBall d p) := unitLpBall_def _ _ ▸ convex_lpBall d hp1 1
  have hsym : symmetral (unitLpBall d p) = unitLpBall d p :=
    unitLpBall_def _ _ ▸ symmetral_lpBall d hp1 1
  have h1 : mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal (4 * (σ ^ 2 * (d : ℝ))) :=
    (mleRisk_le_noise_dim_of_convex hcl hconv σ).trans (ENNReal.ofReal_le_ofReal (by
      nlinarith [mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]))
  have h2 : mleRisk (unitLpBall d p) σ ≤
      ENNReal.ofReal (4 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) := by
    refine (mleRisk_le_four_mul_setRad_symmetral_sq hcl σ).trans_eq ?_
    rw [hsym]
    by_cases hptop : p = ∞
    · subst hptop
      rw [setRad_unitLpBall_top, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
      simp
    · rw [setRad_unitLpBall_of_two_le hd hp2 hptop,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      simp only [hptop, ↓reduceIte]
      congr 2; ring
  rw [controlFn_of_two_le hp2 σ, mul_min_of_nonneg _ _ (by norm_num), ENNReal.ofReal_min]
  exact le_min h1 h2

/-- For $d \ge 1$, $1 \le p < 2$, $\sigma > 0$ in the outer noise regime
$\sigma \le d^{-1/p}$ or $\sigma \ge (1 + \log d)^{-1/2}$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 4 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem mleRisk_unitLpBall_le_four_mul_controlFn_of_outer_noise {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ)
    (hnoise : σ ≤ 1 / (d : ℝ) ^ (1 / p.toReal) ∨ 1 / Real.sqrt (1 + Real.log (d : ℝ)) ≤ σ) :
    mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal (4 * controlFn d p σ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hcl : IsClosed (unitLpBall d p) := unitLpBall_def _ _ ▸ isClosed_lpBall d p 1
  have hconv : Convex ℝ (unitLpBall d p) := unitLpBall_def _ _ ▸ convex_lpBall d hp1 1
  have hsym : symmetral (unitLpBall d p) = unitLpBall d p :=
    unitLpBall_def _ _ ▸ symmetral_lpBall d hp1 1
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  by_cases hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2
  · rw [controlFn_high_noise hp2 hhi, mul_one]
    refine (mleRisk_le_four_mul_setRad_symmetral_sq hcl σ).trans_eq ?_
    rw [hsym, setRad_unitLpBall_of_le_two hd hp0 hp2.le, one_pow, mul_one]
  · push Not at hhi
    rcases hnoise with hlow | hhigh
    · have hσ2_le : σ ^ 2 ≤ (d : ℝ) ^ (-(2 / p.toReal)) := by
        have hsq := pow_le_pow_left₀ hσ.le hlow 2
        refine hsq.trans_eq ?_
        rw [div_pow, one_pow, one_div, ← Real.rpow_natCast ((d : ℝ) ^ _),
          ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat, ← Real.rpow_neg hd_pos.le]
        congr 1; ring
      have hmle_dim := mleRisk_le_noise_dim_of_convex hcl hconv σ
      rcases lt_or_eq_of_le hσ2_le with hlt | heq
      · rw [controlFn_low_noise hp2 hhi hlt]
        exact hmle_dim.trans (ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]))
      · rw [controlFn_mid_noise hp2 heq.symm.le hhi]
        have hdp1 : (d : ℝ) * σ ^ p.toReal = 1 := by
          have h1 : (σ ^ 2) ^ (p.toReal / 2) = ((d : ℝ) ^ (-(2 / p.toReal))) ^ (p.toReal / 2) :=
            congrArg (fun x : ℝ ↦ x ^ (p.toReal / 2)) heq
          rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
            show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring,
            ← Real.rpow_mul hd_pos.le, show -(2 / p.toReal) * (p.toReal / 2) = -1 by
              field_simp [hp_pos.ne'], Real.rpow_neg_one] at h1
          rw [h1, mul_inv_cancel₀ hd_pos.ne']
        have hctrl_eq : (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^
            (1 - p.toReal / 2) = σ ^ 2 * (d : ℝ) := by
          rw [mul_assoc, hdp1, mul_one, Real.log_exp, mul_one, heq,
            ← Real.rpow_mul hd_pos.le, ← Real.rpow_add_one hd_pos.ne']
          congr 1; field_simp [hp_pos.ne']; ring
        rw [hctrl_eq]
        exact hmle_dim.trans (ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]))
    · exfalso
      have hsq := pow_le_pow_left₀ (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hhigh 2
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith), one_div] at hsq
      linarith

/-- **Theorem 1, Case (i)** (`thm:cases-where-mle-is-optimal`): for $d \ge 1$, $p \in [2, \infty]$,
and $\sigma > 0$, $1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 3472$. -/
theorem mleCompRatio_unitLpBall_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ mleCompRatio (unitLpBall d p) σ ∧ mleCompRatio (unitLpBall d p) σ ≤ 3472 ∧
      minimaxMSE (unitLpBall d p) σ ≤ mleRisk (unitLpBall d p) σ ∧
      mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal 3472 * minimaxMSE (unitLpBall d p) σ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp2).ne'
  exact compRatio_sandwich_of_bounds (by norm_num) (controlFn_pos hd hp0 hσ) (by norm_num)
    (by norm_num) (minimaxMSE_unitLpBall_lower hd hp0 hσ)
    (mleRisk_unitLpBall_le_four_mul_controlFn_of_two_le hd hp2 σ)

/-- **Theorem 1, Case (ii)** (`thm:cases-where-mle-is-optimal`): for $d \ge 1$,
$p \in (0, \underline{p}(d)]$, and $\sigma > 0$,
$1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 1388800$. -/
theorem mleCompRatio_unitLpBall_le_lowerP {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_le : p ≤ ENNReal.ofReal (lowerP d)) {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ mleCompRatio (unitLpBall d p) σ ∧ mleCompRatio (unitLpBall d p) σ ≤ 1388800 ∧
      minimaxMSE (unitLpBall d p) σ ≤ mleRisk (unitLpBall d p) σ ∧
      mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal 1388800 * minimaxMSE (unitLpBall d p) σ := by
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp_le
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr_le : p.toReal ≤ lowerP d := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_le
    rwa [ENNReal.toReal_ofReal (by linarith [one_lt_lowerP hd])] at h1
  have hmle_hi : mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal (1600 * controlFn d p σ) := by
    rw [← hp_eq]
    rcases lt_or_ge p.toReal 1 with hr_lt1 | hr_ge1
    · refine (mleRisk_unitLpBall_le_of_lt_one hd hr_pos hr_lt1 hσ).trans
        (ENNReal.ofReal_le_ofReal ?_)
      linarith [(controlFn_pos hd (hp_eq ▸ hp0) hσ).le]
    · exact mleRisk_unitLpBall_le_of_one_le_lowerP hd hr_ge1 hr_le hσ
  exact compRatio_sandwich_of_bounds (by norm_num) (controlFn_pos hd hp0 hσ) (by norm_num)
    (by norm_num) (minimaxMSE_unitLpBall_lower hd hp0 hσ) hmle_hi

/-- **Theorem 1, Case (iii)** (`thm:cases-where-mle-is-optimal`): for $d \ge 1$,
$p \in (\underline{p}(d), 2)$, and $\sigma \le d^{-1/p}$ or $\sigma \ge (1 + \log d)^{-1/2}$,
$1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 3472$. -/
theorem mleCompRatio_unitLpBall_outer_noise {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp_lo : ENNReal.ofReal (lowerP d) < p) (hp_hi : p < 2) {σ : ℝ} (hσ : 0 < σ)
    (hnoise : σ ≤ 1 / (d : ℝ) ^ (1 / p.toReal) ∨ 1 / Real.sqrt (1 + Real.log (d : ℝ)) ≤ σ) :
    1 ≤ mleCompRatio (unitLpBall d p) σ ∧ mleCompRatio (unitLpBall d p) σ ≤ 3472 ∧
      minimaxMSE (unitLpBall d p) σ ≤ mleRisk (unitLpBall d p) σ ∧
      mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal 3472 * minimaxMSE (unitLpBall d p) σ := by
  have hp1 : 1 ≤ p := by
    refine le_trans ?_ hp_lo.le
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_lt_lowerP hd).le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  exact compRatio_sandwich_of_bounds (by norm_num) (controlFn_pos hd hp0 hσ) (by norm_num)
    (by norm_num) (minimaxMSE_unitLpBall_lower hd hp0 hσ)
    (mleRisk_unitLpBall_le_four_mul_controlFn_of_outer_noise hd hp1 hp_hi hσ hnoise)

/-- **Theorem 1, Case (iv)** (`thm:cases-where-mle-is-optimal`): for $p = 0$, $1 \le s \le d$, and
$\sigma > 0$, $1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_0^d(s), \sigma) \le 41664$. -/
theorem mleCompRatio_hardSparseBall {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ mleCompRatio (hardSparseBall d s) σ ∧
      mleCompRatio (hardSparseBall d s) σ ≤ 41664 ∧
      minimaxMSE (hardSparseBall d s) σ ≤ mleRisk (hardSparseBall d s) σ ∧
      mleRisk (hardSparseBall d s) σ ≤
        ENNReal.ofReal 41664 * minimaxMSE (hardSparseBall d s) σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      ((le_div_iff₀ hs_pos).mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hsd) (Real.exp_pos 1).le))
  let M : ℝ := σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))
  have hM_pos : 0 < M := mul_pos (mul_pos (sq_pos_of_pos hσ) hs_pos) (by linarith)
  have hlo := minimaxMSE_hardSparseBall_lower hs1 hsd hσ
  have hhi : mleRisk (hardSparseBall d s) σ ≤ ENNReal.ofReal (48 * M) := by
    refine (mleRisk_hardSparseBall_le hs1 hsd σ).trans_eq ?_
    congr 1; dsimp [M]; ring
  exact compRatio_sandwich_of_bounds (by norm_num) hM_pos (by norm_num) (by norm_num) hlo hhi

/-- **Theorem 1 (`thm:cases-where-mle-is-optimal`)**: complete characterization of parameter
regimes where the MLE has minimax order-optimal worst-case risk:
- Cases (i)–(iii) ($p > 0$): $1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le
  1388800$ and $\mathcal{M}(\mathsf{B}_p^d, \sigma) \le
  \mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le 1388800 \, \mathcal{M}(\mathsf{B}_p^d,
  \sigma)$,
- Case (iv) ($p = 0$, $1 \le s \le d$): $1 \le \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_0^d(s),
  \sigma) \le 41664$ and $\mathcal{M}(\mathsf{B}_0^d(s), \sigma) \le
  \mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_0^d(s), \sigma) \le 41664 \,
  \mathcal{M}(\mathsf{B}_0^d(s), \sigma)$. -/
theorem thm_cases_where_mle_is_optimal {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} {σ : ℝ} (hσ : 0 < σ) :
    ((2 ≤ p ∨ (p ≠ 0 ∧ p ≤ ENNReal.ofReal (lowerP d)) ∨
        (ENNReal.ofReal (lowerP d) < p ∧ p < 2 ∧
          (σ ≤ 1 / (d : ℝ) ^ (1 / p.toReal) ∨ 1 / Real.sqrt (1 + Real.log (d : ℝ)) ≤ σ))) →
        1 ≤ mleCompRatio (unitLpBall d p) σ ∧
        mleCompRatio (unitLpBall d p) σ ≤ 1388800 ∧
        minimaxMSE (unitLpBall d p) σ ≤ mleRisk (unitLpBall d p) σ ∧
        mleRisk (unitLpBall d p) σ ≤ ENNReal.ofReal 1388800 * minimaxMSE (unitLpBall d p) σ) ∧
      (p = 0 → ∀ {s : ℕ}, 1 ≤ s → s ≤ d →
        1 ≤ mleCompRatio (hardSparseBall d s) σ ∧
        mleCompRatio (hardSparseBall d s) σ ≤ 41664 ∧
        minimaxMSE (hardSparseBall d s) σ ≤ mleRisk (hardSparseBall d s) σ ∧
        mleRisk (hardSparseBall d s) σ ≤
          ENNReal.ofReal 41664 * minimaxMSE (hardSparseBall d s) σ) := by
  refine ⟨fun hcase ↦ ?_, fun _ s hs1 hsd ↦ mleCompRatio_hardSparseBall hs1 hsd hσ⟩
  rcases hcase with hp2 | ⟨hp0, hp_le⟩ | ⟨hp_lo, hp_hi, hnoise⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mleCompRatio_unitLpBall_two_le hd hp2 hσ
    exact ⟨h1, h2.trans (by norm_num), h3, h4.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by norm_num)) _)⟩
  · exact mleCompRatio_unitLpBall_le_lowerP hd hp0 hp_le hσ
  · obtain ⟨h1, h2, h3, h4⟩ := mleCompRatio_unitLpBall_outer_noise hd hp_lo hp_hi hσ hnoise
    exact ⟨h1, h2.trans (by norm_num), h3, h4.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by norm_num)) _)⟩

/-! ### General Radii Minimax Rates and Optimality (Section 3.1) -/

/-- General-radius two-sided minimax rate for `lpBall d p r` ($d \ge 1$, $p \in (0, \infty]$,
$r > 0$, $\sigma > 0$):
$\frac{1}{868} r^2 \mathfrak{m}_{d, p}(\sigma / r) \le \mathcal{M}(r \mathsf{B}_p^d, \sigma) \le
6 r^2 \mathfrak{m}_{d, p}(\sigma / r)$. -/
theorem minimaxMSE_lpBall_bounds {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0) {r σ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * (r ^ 2 * controlFn d p (σ / r))) ≤
        minimaxMSE (lpBall d p r) σ ∧
      minimaxMSE (lpBall d p r) σ ≤ ENNReal.ofReal (6 * (r ^ 2 * controlFn d p (σ / r))) := by
  rw [← smul_unitLpBall_eq hp0 hr, minimaxMSE_smul _ hr σ]
  have hctrl_nn : 0 ≤ controlFn d p (σ / r) := (controlFn_pos hd hp0 (div_pos hσ hr)).le
  obtain ⟨hlo, hhi⟩ := thm_known_result_GSM hd hp0 (div_pos hσ hr)
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((1 / 868 : ℝ) * (r ^ 2 * controlFn d p (σ / r)))
        = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((1 / 868 : ℝ) * controlFn d p (σ / r)) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg r)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (r ^ 2) * minimaxMSE (unitLpBall d p) (σ / r) :=
          mul_le_mul_right hlo _
  · calc ENNReal.ofReal (r ^ 2) * minimaxMSE (unitLpBall d p) (σ / r)
        ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (6 * controlFn d p (σ / r)) :=
          mul_le_mul_right hhi _
      _ = ENNReal.ofReal (6 * (r ^ 2 * controlFn d p (σ / r))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg r)]
          congr 1; ring

/-- **Display `eqn:minimax-risk-p-general-radii`(i)**: general-radius minimax rate equivalence
for $p \in [2, \infty]$, $r > 0$, $\sigma > 0$, and $d \ge 1$:
$\frac{1}{16} \min(\sigma^2 d, r^2 d^{1 - 2/p}) \le \mathcal{M}(r \mathsf{B}_p^d, \sigma) \le
\min(\sigma^2 d, r^2 d^{1 - 2/p})$. -/
theorem eqn_minimax_risk_p_general_radii_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) * min (σ ^ 2 * (d : ℝ))
        (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)))) ≤
        minimaxMSE (lpBall d p r) σ ∧
      minimaxMSE (lpBall d p r) σ ≤ ENNReal.ofReal (min (σ ^ 2 * (d : ℝ))
        (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)))) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp2).ne'
  rw [← smul_unitLpBall_eq hp0 hr, minimaxMSE_smul _ hr σ]
  obtain ⟨hlo, hhi⟩ := eqn_minimax_risk_p_two_le hd hp2 (div_pos hσ hr)
  have heq : r ^ 2 * min ((σ / r) ^ 2 * (d : ℝ))
      (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)) =
      min (σ ^ 2 * (d : ℝ))
        (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg r)]
    congr 1
    field_simp [hr.ne']
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((1 / 16 : ℝ) * min (σ ^ 2 * (d : ℝ))
            (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))))
        = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((1 / 16 : ℝ) * min ((σ / r) ^ 2 * (d : ℝ))
            (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg r), ← heq]
          congr 1; ring
      _ ≤ ENNReal.ofReal (r ^ 2) * minimaxMSE (unitLpBall d p) (σ / r) :=
          mul_le_mul_right hlo _
  · calc ENNReal.ofReal (r ^ 2) * minimaxMSE (unitLpBall d p) (σ / r)
        ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (min ((σ / r) ^ 2 * (d : ℝ))
            (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) :=
          mul_le_mul_right hhi _
      _ = ENNReal.ofReal (min (σ ^ 2 * (d : ℝ))
            (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg r), heq]

private lemma scaled_controlFn_lt_two_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    r ^ 2 * controlFn d p (σ / r) =
      if r ^ 2 / (1 + Real.log (d : ℝ)) ≤ σ ^ 2 then r ^ 2
      else if r ^ 2 / (d : ℝ) ^ (2 / p.toReal) ≤ σ ^ 2 then
        r ^ p.toReal * σ ^ (2 - p.toReal) *
          (Real.log (Real.exp 1 * (d : ℝ) * (σ / r) ^ p.toReal)) ^ (1 - p.toReal / 2)
      else σ ^ 2 * (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hhi_iff : (1 + Real.log (d : ℝ))⁻¹ ≤ (σ / r) ^ 2 ↔
      r ^ 2 / (1 + Real.log (d : ℝ)) ≤ σ ^ 2 := by
    rw [div_pow, ← one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hr),
      one_mul, div_le_iff₀ (by positivity)]
  have hlo_iff : (d : ℝ) ^ (-(2 / p.toReal)) ≤ (σ / r) ^ 2 ↔
      r ^ 2 / (d : ℝ) ^ (2 / p.toReal) ≤ σ ^ 2 := by
    rw [div_pow, Real.rpow_neg hd_pos.le, ← one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _) (sq_pos_of_pos hr),
      one_mul, div_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)]
  rw [controlFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp2)]
  simp_rw [hhi_iff, hlo_iff]
  split_ifs with h1 h2
  · ring
  · have h_dp : 1 ≤ (d : ℝ) * (σ / r) ^ p.toReal := by
      have hlo' : (d : ℝ) ^ (-(2 / p.toReal)) ≤ (σ / r) ^ 2 := hlo_iff.mpr h2
      have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo'
        (by positivity : 0 ≤ p.toReal / 2)
      rw [← Real.rpow_mul hd_pos.le, show -(2 / p.toReal) * (p.toReal / 2) = -1 by
        field_simp [hp_pos.ne'], Real.rpow_neg_one, ← Real.rpow_natCast (σ / r) 2,
        ← Real.rpow_mul (div_pos hσ hr).le, Nat.cast_ofNat,
        show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring] at hstep
      exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hstep hd_pos.le)
    have hL_ge1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) * (σ / r) ^ p.toReal) := by
      rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg h_dp]
    have hL_pos : 0 < Real.log (Real.exp 1 * (d : ℝ) * (σ / r) ^ p.toReal) := by linarith
    have hr_pow : r ^ 2 * ((σ / r) ^ 2) ^ (1 - p.toReal / 2) =
        r ^ p.toReal * σ ^ (2 - p.toReal) := by
      rw [← Real.rpow_natCast (σ / r) 2, ← Real.rpow_mul (div_pos hσ hr).le, Nat.cast_ofNat,
        show (2 : ℝ) * (1 - p.toReal / 2) = 2 - p.toReal by ring,
        Real.div_rpow hσ.le hr.le, ← Real.rpow_natCast r 2, Nat.cast_ofNat]
      have heq : r ^ (2 : ℝ) = r ^ p.toReal * r ^ (2 - p.toReal) := by
        rw [← Real.rpow_add hr]
        congr 1; ring
      rw [heq]
      field_simp [(Real.rpow_pos_of_pos hr _).ne']
    rw [Real.mul_rpow (sq_nonneg _) hL_pos.le, ← mul_assoc, hr_pow]
  · field_simp [hr.ne']

/-- **Display `eqn:minimax-risk-p-general-radii`(ii)**: general-radius minimax rate equivalence
for $p \in (0, 2)$, $r > 0$, $\sigma > 0$, and $d \ge 1$. -/
theorem eqn_minimax_risk_p_general_radii_lt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        (if r ^ 2 / (1 + Real.log (d : ℝ)) ≤ σ ^ 2 then r ^ 2
         else if r ^ 2 / (d : ℝ) ^ (2 / p.toReal) ≤ σ ^ 2 then
           r ^ p.toReal * σ ^ (2 - p.toReal) *
             (Real.log (Real.exp 1 * (d : ℝ) * (σ / r) ^ p.toReal)) ^ (1 - p.toReal / 2)
         else σ ^ 2 * (d : ℝ))) ≤ minimaxMSE (lpBall d p r) σ ∧
      minimaxMSE (lpBall d p r) σ ≤ ENNReal.ofReal (6 *
        (if r ^ 2 / (1 + Real.log (d : ℝ)) ≤ σ ^ 2 then r ^ 2
         else if r ^ 2 / (d : ℝ) ^ (2 / p.toReal) ≤ σ ^ 2 then
           r ^ p.toReal * σ ^ (2 - p.toReal) *
             (Real.log (Real.exp 1 * (d : ℝ) * (σ / r) ^ p.toReal)) ^ (1 - p.toReal / 2)
         else σ ^ 2 * (d : ℝ))) := by
  rw [← scaled_controlFn_lt_two_eq hd hp0 hp2 hr hσ]
  exact minimaxMSE_lpBall_bounds hd hp0 hr hσ

/-- Weakly-sparse scaled MLE risk bound ($p \in (0, 1)$, $r > 0$): using the rescaled argmin
selector $y \mapsto r^{-1} \Pi_{r \mathsf{B}_p^d}(r y)$ and
`supRisk_argmin_unitLpBall_le_of_lt_one`, establishes
$\mathcal{R}^{\mathsf{MLE}}(r \mathsf{B}_p^d, \sigma) \le
540 \, r^2 \mathfrak{m}_{d, p}(\sigma / r)$
and $1 \le \mathfrak{C}^{\mathsf{MLE}}(r \mathsf{B}_p^d, \sigma) \le 468720$. -/
theorem mleRisk_scaledLpBall_le_of_lt_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    mleRisk (lpBall d (ENNReal.ofReal p) r) σ ≤
        ENNReal.ofReal (r ^ 2 * 540 * controlFn d (ENNReal.ofReal p) (σ / r)) ∧
      1 ≤ mleCompRatio (lpBall d (ENNReal.ofReal p) r) σ ∧
      mleCompRatio (lpBall d (ENNReal.ofReal p) r) σ ≤ 468720 ∧
      minimaxMSE (lpBall d (ENNReal.ofReal p) r) σ ≤ mleRisk (lpBall d (ENNReal.ofReal p) r) σ ∧
      mleRisk (lpBall d (ENNReal.ofReal p) r) σ ≤
        ENNReal.ofReal 468720 * minimaxMSE (lpBall d (ENNReal.ofReal p) r) σ := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hne : (lpBall d q r).Nonempty := ⟨0, zero_mem_lpBall q hr.le⟩
  have hcl : IsClosed (lpBall d q r) := isClosed_lpBall d q r
  let θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ r⁻¹ • mleProj (lpBall d q r) (r • y)
  have hmeas : Measurable θhat :=
    (measurable_const_smul r⁻¹).comp ((measurable_mleProj (lpBall d q r)).comp
      (measurable_const_smul r))
  have hmem : ∀ y, θhat y ∈ unitLpBall d q := fun y ↦ by
    have hm := mleProj_mem hne hcl (r • y)
    rw [mem_lpBall_iff] at hm
    rw [mem_unitLpBall_iff]
    change lpNorm q (r⁻¹ • mleProj (lpBall d q r) (r • y)) ≤ 1
    rw [lpNorm_smul_of_ne_zero hq0, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_one₀ hr).mpr hm
  have hmin : ∀ y, ∀ θ ∈ unitLpBall d q, ‖y - θhat y‖ ≤ ‖y - θ‖ := fun y θ hθ ↦ by
    have hrθ : r • θ ∈ lpBall d q r := by
      rw [← smul_unitLpBall_eq hq0 hr]
      exact Set.smul_mem_smul_set hθ
    have hopt := norm_sub_mleProj_le hne hcl (r • y) hrθ
    have heq1 : y - θhat y = r⁻¹ • (r • y - mleProj (lpBall d q r) (r • y)) := by
      dsimp [θhat]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have heq2 : y - θ = r⁻¹ • (r • y - r • θ) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, one_smul]
    rw [heq1, heq2, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left hopt (inv_pos.mpr hr).le
  have hsup := supRisk_argmin_unitLpBall_le_of_lt_one hd hp0 hp1 (div_pos hσ hr) hmeas hmem hmin
  have hscale_pt : ∀ θ : EuclideanSpace ℝ (Fin d),
      estimatorRisk (mleProj (lpBall d q r)) (r • θ) σ =
        ENNReal.ofReal (r ^ 2) * estimatorRisk θhat θ (σ / r) := fun θ ↦ by
    have hmeas_int : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖θhat (θ + (σ / r) • ξ) - θ‖ ^ 2) :=
      (((hmeas.comp (measurable_const.add (measurable_const_smul (σ / r)))).sub
        measurable_const).norm.pow_const 2).ennreal_ofReal
    rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj _),
      estimatorRisk_eq_lintegral_stdGaussian hmeas, ← lintegral_const_mul _ hmeas_int]
    refine lintegral_congr fun ξ ↦ ?_
    have harg : r • (θ + (σ / r) • ξ) = r • θ + σ • ξ := by
      rw [smul_add, smul_smul, mul_div_cancel₀ σ hr.ne']
    have hnorm : ‖θhat (θ + (σ / r) • ξ) - θ‖ =
        r⁻¹ * ‖mleProj (lpBall d q r) (r • θ + σ • ξ) - r • θ‖ := by
      have hdiff : θhat (θ + (σ / r) • ξ) - θ =
          r⁻¹ • (mleProj (lpBall d q r) (r • θ + σ • ξ) - r • θ) := by
        dsimp [θhat]
        rw [harg, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [hnorm, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp [hr.ne']
  have hmle_hi : mleRisk (lpBall d q r) σ ≤
      ENNReal.ofReal (r ^ 2 * 540 * controlFn d q (σ / r)) := by
    rw [mleRisk_def, supRisk_def]
    refine iSup₂_le fun θ' hθ' ↦ ?_
    rw [← smul_unitLpBall_eq hq0 hr] at hθ'
    rcases Set.mem_smul_set.mp hθ' with ⟨θ, hθ, rfl⟩
    rw [hscale_pt θ]
    have hest_le : estimatorRisk θhat θ (σ / r) ≤
        ENNReal.ofReal (540 * controlFn d q (σ / r)) :=
      (le_iSup₂ (f := fun x (_ : x ∈ unitLpBall d q) ↦ estimatorRisk θhat x (σ / r))
        θ hθ).trans (supRisk_def θhat (unitLpBall d q) (σ / r) ▸ hsup)
    calc ENNReal.ofReal (r ^ 2) * estimatorRisk θhat θ (σ / r)
        ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (540 * controlFn d q (σ / r)) :=
          mul_le_mul_right hest_le _
      _ = ENNReal.ofReal (r ^ 2 * 540 * controlFn d q (σ / r)) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg r), mul_assoc]
  have hmin_lo : ENNReal.ofReal ((1 / 868 : ℝ) * (r ^ 2 * controlFn d q (σ / r))) ≤
      minimaxMSE (lpBall d q r) σ := (minimaxMSE_lpBall_bounds hd hq0 hr hσ).1
  have hmle_hi' : mleRisk (lpBall d q r) σ ≤
      ENNReal.ofReal (540 * (r ^ 2 * controlFn d q (σ / r))) := by
    refine hmle_hi.trans_eq ?_
    congr 1; ring
  have hM_pos : 0 < r ^ 2 * controlFn d q (σ / r) :=
    mul_pos (sq_pos_of_pos hr) (controlFn_pos hd hq0 (div_pos hσ hr))
  obtain ⟨h1, h2, h3, h4⟩ := compRatio_sandwich_of_bounds (C := 468720)
    (by norm_num) hM_pos (by norm_num) (by norm_num) hmin_lo hmle_hi'
  exact ⟨hmle_hi, h1, h2, h3, h4⟩

/-- **Corollary 1 (`cor:general-radii-optimal`)**: for any $d \ge 1$, $p \in (0, \infty]$,
$r > 0$, and $\sigma > 0$ satisfying the optimal-regime conditions (i)–(iii) with rescaled noise
thresholds, $1 \le \mathfrak{C}^{\mathsf{MLE}}(r \mathsf{B}_p^d, \sigma) \le 1388800$. -/
theorem cor_general_radii_optimal {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0) {r σ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ)
    (hcase :
      2 ≤ p ∨
      p ≤ ENNReal.ofReal (lowerP d) ∨
      (ENNReal.ofReal (lowerP d) < p ∧ p < 2 ∧
        (σ ≤ r / (d : ℝ) ^ (1 / p.toReal) ∨
          r / Real.sqrt (1 + Real.log (d : ℝ)) ≤ σ))) :
    1 ≤ mleCompRatio (lpBall d p r) σ ∧ mleCompRatio (lpBall d p r) σ ≤ 1388800 ∧
      minimaxMSE (lpBall d p r) σ ≤ mleRisk (lpBall d p r) σ ∧
      mleRisk (lpBall d p r) σ ≤ ENNReal.ofReal 1388800 * minimaxMSE (lpBall d p r) σ := by
  rcases le_or_gt 1 p with hp1 | hp_lt1
  · have hne : (unitLpBall d p).Nonempty := ⟨0, zero_mem_unitLpBall p⟩
    have hcl : IsClosed (unitLpBall d p) := unitLpBall_def _ _ ▸ isClosed_lpBall d p 1
    have hconv : Convex ℝ (unitLpBall d p) := unitLpBall_def _ _ ▸ convex_lpBall d hp1 1
    have hunit :
        (2 ≤ p ∨ (p ≠ 0 ∧ p ≤ ENNReal.ofReal (lowerP d)) ∨
          (ENNReal.ofReal (lowerP d) < p ∧ p < 2 ∧
            (σ / r ≤ 1 / (d : ℝ) ^ (1 / p.toReal) ∨
              1 / Real.sqrt (1 + Real.log (d : ℝ)) ≤ σ / r))) := by
      rcases hcase with h1 | h2 | ⟨hlo, hhi, hnoise⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hp0, h2⟩)
      · refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
        rcases hnoise with hlow | hhigh
        · left
          calc σ / r ≤ (r / (d : ℝ) ^ (1 / p.toReal)) / r :=
                div_le_div_of_nonneg_right hlow hr.le
            _ = 1 / (d : ℝ) ^ (1 / p.toReal) := by
                have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
                field_simp [hr.ne', (Real.rpow_pos_of_pos hd_pos _).ne']
        · right
          have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
          have hsqrt_pos : 0 < Real.sqrt (1 + Real.log (d : ℝ)) :=
            Real.sqrt_pos.mpr (by linarith)
          calc 1 / Real.sqrt (1 + Real.log (d : ℝ))
              = (r / Real.sqrt (1 + Real.log (d : ℝ))) / r := by
                  field_simp [hr.ne', hsqrt_pos.ne']
            _ ≤ σ / r := div_le_div_of_nonneg_right hhigh hr.le
    obtain ⟨h1, h2, h3, h4⟩ := (thm_cases_where_mle_is_optimal hd (div_pos hσ hr)).1 hunit
    rw [← smul_unitLpBall_eq hp0 hr, mleCompRatio_smul_of_convex hne hcl hconv hr σ,
      mleRisk_smul_of_convex hne hcl hconv hr σ, minimaxMSE_smul _ hr σ]
    refine ⟨h1, h2, mul_le_mul_right h3 _, ?_⟩
    calc ENNReal.ofReal (r ^ 2) * mleRisk (unitLpBall d p) (σ / r)
        ≤ ENNReal.ofReal (r ^ 2) *
            (ENNReal.ofReal 1388800 * minimaxMSE (unitLpBall d p) (σ / r)) :=
          mul_le_mul_right h4 _
      _ = ENNReal.ofReal 1388800 *
            (ENNReal.ofReal (r ^ 2) * minimaxMSE (unitLpBall d p) (σ / r)) :=
          mul_left_comm _ _ _
  · have hp_lt1_case : p ≤ ENNReal.ofReal (lowerP d) := by
      rcases hcase with h2 | hle | ⟨hlo, _, _⟩
      · exfalso
        exact absurd (le_trans (by norm_num) h2) (not_le.mpr hp_lt1)
      · exact hle
      · exfalso
        have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (lowerP d) :=
          ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_lt_lowerP hd).le
        exact absurd (lt_of_le_of_lt h1_le hlo) (not_lt.mpr hp_lt1.le)
    have hptop : p ≠ ∞ := (lt_trans hp_lt1 (by simp)).ne
    have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hr_lt1 : p.toReal < 1 := by
      have : p.toReal < (1 : ℝ≥0∞).toReal := ENNReal.toReal_strict_mono (by simp) hp_lt1
      simpa using this
    have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
    rw [← hp_eq]
    obtain ⟨_, h1, h2, h3, h4⟩ := mleRisk_scaledLpBall_le_of_lt_one hd hr_pos hr_lt1 hr hσ
    exact ⟨h1, h2.trans (by norm_num), h3, h4.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by norm_num)) _)⟩

/-! ### $n$-Sample Minimax Rates and Optimality (Section 3.2) -/

/-- **$n$-sample minimax rate (Section 3.2.1(i))**: for $n \ge 1$, $d \ge 1$, $p \in [2, \infty]$,
$r > 0$, and $\tau > 0$,
$\frac{1}{16} \min(\frac{\tau^2 d}{n}, r^2 d^{1 - 2/p}) \le
\mathcal{M}_n(r \mathsf{B}_p^d, \tau) \le \min(\frac{\tau^2 d}{n}, r^2 d^{1 - 2/p})$. -/
theorem eqn_minimax_risk_n_obs_two_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ENNReal.ofReal ((1 / 16 : ℝ) * min (τ ^ 2 * (d : ℝ) / (n : ℝ))
        (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)))) ≤
        nSampleMinimaxMSE n (lpBall d p r) τ ∧
      nSampleMinimaxMSE n (lpBall d p r) τ ≤
        ENNReal.ofReal (min (τ ^ 2 * (d : ℝ) / (n : ℝ))
          (r ^ 2 * (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < τ / Real.sqrt n := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  have hsq : (τ / Real.sqrt n) ^ 2 * (d : ℝ) = τ ^ 2 * (d : ℝ) / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    ring
  rw [nSampleMinimaxMSE_eq hn]
  simpa only [hsq] using eqn_minimax_risk_p_general_radii_two_le hd hp2 hr hσ_pos

/-- **$n$-sample minimax rate (Section 3.2.1(ii))**: for $n \ge 1$, $d \ge 1$, $p \in (0, 2)$,
$r > 0$, and $\tau > 0$, three-regime nonasymptotic characterization of
$\mathcal{M}_n(r \mathsf{B}_p^d, \tau)$. -/
theorem eqn_minimax_risk_n_obs_lt_two {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp2 : p < 2) {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        (if (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ)) then r ^ 2
         else if (n : ℝ) < (τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal) then
           r ^ 2 * ((τ ^ 2 / ((n : ℝ) * r ^ 2)) *
             Real.log (Real.exp 1 * (d : ℝ) *
               (τ ^ 2 / ((n : ℝ) * r ^ 2)) ^ (p.toReal / 2))) ^ (1 - p.toReal / 2)
         else τ ^ 2 * (d : ℝ) / (n : ℝ))) ≤ nSampleMinimaxMSE n (lpBall d p r) τ ∧
      nSampleMinimaxMSE n (lpBall d p r) τ ≤ ENNReal.ofReal (6 *
        (if (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ)) then r ^ 2
         else if (n : ℝ) < (τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal) then
           r ^ 2 * ((τ ^ 2 / ((n : ℝ) * r ^ 2)) *
             Real.log (Real.exp 1 * (d : ℝ) *
               (τ ^ 2 / ((n : ℝ) * r ^ 2)) ^ (p.toReal / 2))) ^ (1 - p.toReal / 2)
         else τ ^ 2 * (d : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let σ : ℝ := τ / Real.sqrt n
  have hσ_pos : 0 < σ := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  have hsr2 : (σ / r) ^ 2 = τ ^ 2 / ((n : ℝ) * r ^ 2) := by
    dsimp [σ]
    rw [div_div, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
  have hsr_p : (σ / r) ^ p.toReal = (τ ^ 2 / ((n : ℝ) * r ^ 2)) ^ (p.toReal / 2) := by
    rw [← hsr2, ← Real.rpow_natCast (σ / r) 2, ← Real.rpow_mul (div_pos hσ_pos hr).le,
      Nat.cast_ofNat]
    congr 1; ring
  have hhi_iff : (1 + Real.log (d : ℝ))⁻¹ ≤ (σ / r) ^ 2 ↔
      (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ)) := by
    rw [hsr2, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
  have hlo_lt_iff : (σ / r) ^ 2 < (d : ℝ) ^ (-(2 / p.toReal)) ↔
      (τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal) < (n : ℝ) := by
    rw [hsr2, Real.rpow_neg hd_pos.le, ← one_div,
      div_lt_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hd_pos _), one_mul,
      div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hr)]
  have hctrl_eq : r ^ 2 * controlFn d p (σ / r) =
      if (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ)) then r ^ 2
      else if (n : ℝ) < (τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal) then
        r ^ 2 * ((τ ^ 2 / ((n : ℝ) * r ^ 2)) *
          Real.log (Real.exp 1 * (d : ℝ) *
            (τ ^ 2 / ((n : ℝ) * r ^ 2)) ^ (p.toReal / 2))) ^ (1 - p.toReal / 2)
      else τ ^ 2 * (d : ℝ) / (n : ℝ) := by
    by_cases h1 : (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ))
    · simp only [h1, ↓reduceIte, controlFn_high_noise hp2 (hhi_iff.mpr h1), mul_one]
    · simp only [h1, ↓reduceIte]
      have h1' : ¬ (1 + Real.log (d : ℝ))⁻¹ ≤ (σ / r) ^ 2 := fun h ↦ h1 (hhi_iff.mp h)
      push Not at h1'
      by_cases h2 : (n : ℝ) < (τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal)
      · simp only [h2, ↓reduceIte]
        have h2' : (d : ℝ) ^ (-(2 / p.toReal)) ≤ (σ / r) ^ 2 := by
          by_contra hlt
          push Not at hlt
          exact absurd (hlo_lt_iff.mp hlt) (not_lt.mpr h2.le)
        rw [controlFn_mid_noise hp2 h2' h1', hsr2, hsr_p]
      · simp only [h2, ↓reduceIte]
        push Not at h2
        rcases eq_or_lt_of_le h2 with heq | hlt
        · have hlo' : (d : ℝ) ^ (-(2 / p.toReal)) ≤ (σ / r) ^ 2 := by
            by_contra hlt'
            push Not at hlt'
            linarith [hlo_lt_iff.mp hlt']
          have hsr2_eq : (σ / r) ^ 2 = (d : ℝ) ^ (-(2 / p.toReal)) := by
            have heq' : (n : ℝ) * r ^ 2 = τ ^ 2 * (d : ℝ) ^ (2 / p.toReal) := by
              rw [div_mul_eq_mul_div, div_eq_iff (sq_pos_of_pos hr).ne'] at heq
              exact heq.symm
            rw [hsr2, heq', Real.rpow_neg hd_pos.le]
            field_simp [(sq_pos_of_pos hτ).ne', (Real.rpow_pos_of_pos hd_pos _).ne']
          have hdp1 : (d : ℝ) * (σ / r) ^ p.toReal = 1 := by
            have hstep := congrArg (fun x : ℝ ↦ x ^ (p.toReal / 2)) hsr2_eq
            rw [← Real.rpow_natCast (σ / r) 2, ← Real.rpow_mul (div_pos hσ_pos hr).le,
              Nat.cast_ofNat, show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring,
              ← Real.rpow_mul hd_pos.le, show -(2 / p.toReal) * (p.toReal / 2) = -1 by
                field_simp [hp_pos.ne'], Real.rpow_neg_one] at hstep
            rw [hstep, mul_inv_cancel₀ hd_pos.ne']
          rw [controlFn_mid_noise hp2 hlo' h1', mul_assoc, hdp1, mul_one, Real.log_exp, mul_one]
          rw [hsr2_eq, ← Real.rpow_mul hd_pos.le,
            show -(2 / p.toReal) * (1 - p.toReal / 2) = 1 - 2 / p.toReal by
              field_simp [hp_pos.ne']; ring]
          have hmul_eq : r ^ 2 * ((σ / r) ^ 2 * (d : ℝ)) = τ ^ 2 * (d : ℝ) / (n : ℝ) := by
            rw [hsr2]
            field_simp [hr.ne', hn_pos.ne']
          rw [← hmul_eq, hsr2_eq, sub_eq_add_neg, add_comm 1 _, Real.rpow_add_one hd_pos.ne']
        · have h2' : (σ / r) ^ 2 < (d : ℝ) ^ (-(2 / p.toReal)) := hlo_lt_iff.mpr hlt
          rw [controlFn_low_noise hp2 h1' h2', hsr2]
          field_simp [hr.ne', hn_pos.ne']
  rw [nSampleMinimaxMSE_eq hn, ← hctrl_eq]
  exact minimaxMSE_lpBall_bounds hd hp0 hr hσ_pos

/-- **$n$-sample minimax rate (Section 3.2.1(iii))**: for $n \ge 1$, $p = 0$, $1 \le s \le d$, and
$\tau > 0$,
$\frac{1}{868} \frac{\tau^2}{n} s \log(e d / s) \le
\mathcal{M}_n(\mathsf{B}_0^d(s), \tau) \le 48 \frac{\tau^2}{n} s \log(e d / s)$. -/
theorem eqn_minimax_risk_n_obs_zero {n d s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * ((τ ^ 2 / (n : ℝ)) * (s : ℝ) *
        Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)))) ≤
        nSampleMinimaxMSE n (hardSparseBall d s) τ ∧
      nSampleMinimaxMSE n (hardSparseBall d s) τ ≤
        ENNReal.ofReal (48 * (τ ^ 2 / (n : ℝ)) * (s : ℝ) *
          Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < τ / Real.sqrt n := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  have hsq : (τ / Real.sqrt n) ^ 2 = τ ^ 2 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
  rw [nSampleMinimaxMSE_eq hn]
  simpa only [hsq] using eqn_minimax_risk_p_zero hs1 hsd hσ_pos

/-- **Corollary 3 (`cor:n-samples-optimal`, Section 3.2.2)**: for $n \ge 1$, $d \ge 1$,
and $\tau > 0$, the $n$-sample MLE competitive ratio satisfies
- Cases (i)–(iii) ($p > 0$, $r > 0$): $1 \le \mathfrak{C}_n^{\mathsf{MLE}}(r \mathsf{B}_p^d, \tau)
  \le 1388800$ and $\mathcal{M}_n \le \mathcal{R}_n^{\mathsf{MLE}} \le 1388800 \, \mathcal{M}_n$,
- Case (iv) ($p = 0$, $1 \le s \le d$): $1 \le \mathfrak{C}_n^{\mathsf{MLE}}(\mathsf{B}_0^d(s),
  \tau) \le 41664$ and $\mathcal{M}_n \le \mathcal{R}_n^{\mathsf{MLE}} \le 41664 \,
  \mathcal{M}_n$. -/
theorem cor_n_samples_optimal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {p : ℝ≥0∞} {τ : ℝ}
    (hτ : 0 < τ) :
    (∀ {r : ℝ}, 0 < r →
      (2 ≤ p ∨ (p ≠ 0 ∧ p ≤ ENNReal.ofReal (lowerP d)) ∨
        (ENNReal.ofReal (lowerP d) < p ∧ p < 2 ∧
          ((τ ^ 2 / r ^ 2) * (d : ℝ) ^ (2 / p.toReal) ≤ (n : ℝ) ∨
            (n : ℝ) ≤ (τ ^ 2 / r ^ 2) * (1 + Real.log (d : ℝ))))) →
        1 ≤ nSampleMleCompRatio n (lpBall d p r) τ ∧
        nSampleMleCompRatio n (lpBall d p r) τ ≤ 1388800 ∧
        nSampleMinimaxMSE n (lpBall d p r) τ ≤ nSampleMleRisk n (lpBall d p r) τ ∧
        nSampleMleRisk n (lpBall d p r) τ ≤
          ENNReal.ofReal 1388800 * nSampleMinimaxMSE n (lpBall d p r) τ) ∧
      (p = 0 → ∀ {s : ℕ}, 1 ≤ s → s ≤ d →
        1 ≤ nSampleMleCompRatio n (hardSparseBall d s) τ ∧
        nSampleMleCompRatio n (hardSparseBall d s) τ ≤ 41664 ∧
        nSampleMinimaxMSE n (hardSparseBall d s) τ ≤ nSampleMleRisk n (hardSparseBall d s) τ ∧
        nSampleMleRisk n (hardSparseBall d s) τ ≤
          ENNReal.ofReal 41664 * nSampleMinimaxMSE n (hardSparseBall d s) τ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < τ / Real.sqrt n := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  constructor
  · intro r hr hcase
    have hp0 : p ≠ 0 := by
      rcases hcase with h2 | ⟨h0, _⟩ | ⟨hlo, _, _⟩
      · exact (lt_of_lt_of_le (by norm_num) h2).ne'
      · exact h0
      · exact (lt_of_le_of_lt (ENNReal.ofReal_pos.mpr (by linarith [one_lt_lowerP hd])).le hlo).ne'
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hgen_case :
        2 ≤ p ∨ p ≤ ENNReal.ofReal (lowerP d) ∨
          (ENNReal.ofReal (lowerP d) < p ∧ p < 2 ∧
            (τ / Real.sqrt n ≤ r / (d : ℝ) ^ (1 / p.toReal) ∨
              r / Real.sqrt (1 + Real.log (d : ℝ)) ≤ τ / Real.sqrt n)) := by
      rcases hcase with h2 | ⟨_, hle⟩ | ⟨hlo, hhi, hnoise⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl hle)
      · refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
        rcases hnoise with hlow | hhigh
        · left
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [div_pow, Real.sq_sqrt hn_pos.le, div_pow, ← Real.rpow_natCast ((d : ℝ) ^ _),
            ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
            show (1 / p.toReal) * 2 = 2 / p.toReal by ring]
          rw [div_le_div_iff₀ hn_pos (Real.rpow_pos_of_pos hd_pos _)]
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr)] at hlow
          linarith
        · right
          refine le_of_sq_le_sq ?_ hσ_pos.le
          simp_rw [div_pow]
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by linarith)]
          rw [div_le_div_iff₀ (by linarith) hn_pos]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)] at hhigh
          linarith
    rw [nSampleMleCompRatio_eq hn, nSampleMinimaxMSE_eq hn, nSampleMleRisk_eq hn]
    exact cor_general_radii_optimal hd hp0 hr hσ_pos hgen_case
  · intro _ s hs1 hsd
    rw [nSampleMleCompRatio_eq hn, nSampleMinimaxMSE_eq hn, nSampleMleRisk_eq hn]
    exact mleCompRatio_hardSparseBall hs1 hsd hσ_pos

end

end Papers.arxiv_2506_10354
