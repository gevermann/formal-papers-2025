module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.MarkovSubsampling

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markovian Convergence Analysis for `Robust Async-Q-M` (`arXiv:2509.08933v2`)

Finite-time convergence rates (`\label{thm:Mkv}` part 1) for
`Robust Async-Q-M` (the $\tau$-subsampled Markovian extension of `Robust Async-Q` analogous to
`Algorithm 3` `\label{algo:algo_Markov}`, replacing $\widetilde{G}^{\texttt{M}}_t$ with
$G^{\texttt{M}}_t$), an explicit two-state augmented-chain mixing-time witness
(`augMixingTime ≤ 2`), and a joint stationary product-space non-vacuity witness under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_08933.guardedBurnInTime_ge_5120`:
  burn-in lower bound under `ε ≤ 1 / 144` and `δ₁ ≤ 1 / 4`.
- `Papers.arxiv_2509_08933.prob_robustAsyncQ_M_explicit`,
  `Papers.arxiv_2509_08933.prob_robustAsyncQ_M`:
  explicit-constant and universal-constant finite-time convergence bounds for `Robust Async-Q-M`
  (`Theorem 6`, part 1).
- `Papers.arxiv_2509_08933.exists_witness_mdp_mixing_le_two`,
  `Papers.arxiv_2509_08933.nonVacuity_prob_robustAsyncQ_M`:
  two-state lazy behavior MDP mixing-time witness and joint stationary Markovian product-space
  non-vacuity witness.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4.1 (`\label{sec:Markov samp}`,
  lines 378–395)
- Appendix F (`\label{app:Markov}`, `Algorithm 3` `\label{algo:algo_Markov}` lines 1476–1499,
  lines 1473–1620).

## Formalization notes

`Algorithm 3` explicitly formulates `Robust Async-RAQ-M`, while
`Robust Async-Q-M` is the analogous $\tau$-subsampled Markovian extension replacing
$\widetilde{G}^{\texttt{M}}_t$ with $G^{\texttt{M}}_t$ (`adaptiveThreshold`). Note also that
`eqn:mainbnd_iid` (`icml2026_final-v2.tex:1578`) prints $\tilde{\sigma}\sqrt{\varepsilon}$, while
`thm:Mkv` (`icml2026_final-v2.tex:385`) gives the tighter $\bar{\sigma}\sqrt{\varepsilon}$ proved
here. The block size uses `augBlockLen := max ... 1` (ensuring $1 \le \tau$) and the divisibility
assumption $\tau \mid T$ (`line 1554`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

universe u v w

namespace Papers.arxiv_2509_08933

/-! ### 1. Finite-Time Convergence of `Robust Async-Q-M` (`Theorem 6`, Part 1) -/

section RobustAsyncQM

private lemma exp_one_le_four_mkv : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.exp_pos _)).mp (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Under `ε ≤ 1 / 144` and `δ₁ ≤ 1 / 4`, the guarded burn-in time satisfies `5120 ≤ Tbar`. -/
lemma guardedBurnInTime_ge_5120 {cardSA T : ℕ} {lamMin ε δ₁ : ℝ} (hlam₀ : 0 < lamMin)
    (hlam₁ : lamMin ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144) (hδ₁_pos : 0 < δ₁)
    (hδ₁_lt : δ₁ ≤ 1 / 4) : 5120 ≤ guardedBurnInTime cardSA T lamMin ε δ₁ := by
  have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    linarith [(le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1]
  have hexp3 : Real.exp 3 ≤ 32 := by
    rw [show (3 : ℝ) = ((12 : ℕ) : ℝ) * (1 / 4) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 12).trans (by norm_num)
  have hlog32 : 3 ≤ Real.log (8 / δ₁) := by
    simpa using Real.log_le_log (Real.exp_pos 3) (hexp3.trans ((le_div_iff₀ hδ₁_pos).mpr (by
      linarith)))
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hratio : 5120 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)) :=
    (show (5120 : ℝ) = 320 * 3 / (3 / 16) by norm_num).trans_le
      (div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith))
  rw [guardedBurnInTime_def]
  exact le_trans (by exact_mod_cast hratio.trans (Nat.le_ceil _)) (le_max_right _ _)

private lemma mkv_scale_le {T n τ : ℕ} {cardSA : ℕ} (hn_pos : (0 : ℝ) < n)
    (hτ_pos : (0 : ℝ) < τ) (hT_cast : (T : ℝ) = n * τ)
    {lamMin γ σTilde δ K : ℝ} (hlamMin : 0 < lamMin) (h1γ : 0 < 1 - γ) (h1γ_le : 1 - γ ≤ 1)
    (hσ : 0 ≤ σTilde) (hlogT_ge1 : 1 ≤ Real.log T) (hK : 0 ≤ K) :
    let α := Real.log T / (lamMin * (1 - γ) * n)
    let L := Real.log (cardSA * T / δ)
    let mainRate := (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
    α * σTilde * (K * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ) ≤
      K * mainRate := by
  intro α L mainRate
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqlam_pos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlamMin
  have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  have hlam_rpow : lamMin ^ (3 / 2 : ℝ) = lamMin * Real.sqrt lamMin := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlamMin, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1γ_rpow : (1 - γ) ^ (5 / 2 : ℝ) = (1 - γ) ^ 2 * Real.sqrt (1 - γ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have h1γ_le_rpow : (1 - γ) ^ (5 / 2 : ℝ) ≤ (1 - γ) ^ 2 :=
    h1γ_rpow ▸ mul_le_of_le_one_right (sq_nonneg _) (by simpa using Real.sqrt_le_sqrt h1γ_le)
  have hmain_eq : mainRate = (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L := by
    dsimp only [mainRate]
    rw [hT_cast, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hτ_pos.le,
      ← mul_assoc (lamMin ^ (3 / 2 : ℝ)) (Real.sqrt n) (Real.sqrt τ), ← div_div,
      mul_assoc (σTilde / (1 - γ) ^ (5 / 2 : ℝ)), mul_assoc (_ / _),
      ← mul_assoc (_ / Real.sqrt τ), div_mul_cancel₀ _ hsqrt_τ_pos.ne']
  have hn_div : Real.sqrt n / n = 1 / Real.sqrt n := by
    rw [div_eq_div_iff hn_pos.ne' hsqrt_n_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
  have heq : α * σTilde * (K * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ) =
      K * ((σTilde / (1 - γ) ^ 2) * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) *
        Real.sqrt L) := by
    dsimp only [α]
    rw [hlam_rpow]
    calc (Real.log T / (lamMin * (1 - γ) * n)) * σTilde *
          (K * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ)
        = K * ((σTilde / (1 - γ) ^ 2) * (Real.log T * (Real.sqrt n / n) /
            (lamMin * Real.sqrt lamMin)) * Real.sqrt L) := by
          field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne', hsqlam_pos.ne']
      _ = K * ((σTilde / (1 - γ) ^ 2) *
            (Real.log T / (lamMin * Real.sqrt lamMin * Real.sqrt n)) * Real.sqrt L) := by
          rw [hn_div, mul_one_div, div_div, mul_comm (Real.sqrt n)]
  rw [heq, hmain_eq]
  have hlogT0 : 0 ≤ Real.log T := zero_le_one.trans hlogT_ge1
  have h1 : σTilde / (1 - γ) ^ 2 ≤ σTilde / (1 - γ) ^ (5 / 2 : ℝ) :=
    div_le_div_of_nonneg_left hσ (Real.rpow_pos_of_pos h1γ _) h1γ_le_rpow
  have h2 : 0 ≤ Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n) :=
    div_nonneg hlogT0 (mul_nonneg (Real.rpow_nonneg hlamMin.le _) hsqrt_n_pos.le)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) (Real.sqrt_nonneg _)) hK

private lemma mkv_noise_le {cardSA T n τ : ℕ} (hn_pos : (0 : ℝ) < n) (hτ_pos : (0 : ℝ) < τ)
    (hT_cast : (T : ℝ) = n * τ) {lamMin γ σTilde δ δ' C : ℝ}
    (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1) (h1γ : 0 < 1 - γ) (hσ : 0 ≤ σTilde)
    (hC0 : 0 ≤ C) (hlogT_ge1 : 1 ≤ Real.log T) (hlog4_le : Real.log (4 * cardSA * n / δ') ≤
      2 * Real.log (cardSA * T / δ)) (hL0 : 0 ≤ Real.log (cardSA * T / δ)) :
    let α := Real.log T / (lamMin * (1 - γ) * n)
    let L := Real.log (cardSA * T / δ)
    let mainRate := (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
    (24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) * Real.log (4 * cardSA * n / δ')) /
      (1 - γ) ≤ 24 * C * mainRate := by
  intro α L mainRate
  have hsqrt_n_pos := Real.sqrt_pos.mpr hn_pos
  have hsq1γ_pos := Real.sqrt_pos.mpr h1γ
  have hsqrt_τ_pos := Real.sqrt_pos.mpr hτ_pos
  have hlam_rpow : lamMin ^ (3 / 2 : ℝ) = lamMin * Real.sqrt lamMin := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlamMin, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1γ_rpow : (1 - γ) ^ (5 / 2 : ℝ) = (1 - γ) ^ 2 * Real.sqrt (1 - γ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hmain_eq : mainRate = (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L := by
    dsimp only [mainRate]
    rw [hT_cast, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hτ_pos.le,
      ← mul_assoc (lamMin ^ (3 / 2 : ℝ)) (Real.sqrt n) (Real.sqrt τ), ← div_div,
      mul_assoc (σTilde / (1 - γ) ^ (5 / 2 : ℝ)), mul_assoc (_ / _),
      ← mul_assoc (_ / Real.sqrt τ), div_mul_cancel₀ _ hsqrt_τ_pos.ne']
  have hsqrt_logT : Real.sqrt (Real.log T) ≤ Real.log T :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hlogT0 : 0 ≤ Real.log T := zero_le_one.trans hlogT_ge1
  have hsq_eq : Real.sqrt (α / (2 * lamMin) * Real.log (4 * cardSA * n / δ')) ≤
      (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt n)) * Real.sqrt L := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_left hlog4_le
      (by positivity)).trans_eq ?_⟩
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hlogT0, Real.sq_sqrt h1γ.le,
      Real.sq_sqrt hn_pos.le, Real.sq_sqrt hL0]
    dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne']
  have hlam_le : lamMin ^ (3 / 2 : ℝ) ≤ lamMin :=
    hlam_rpow ▸ mul_le_of_le_one_right hlamMin.le (by simpa using Real.sqrt_le_sqrt hlam1)
  calc (24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) *
          Real.log (4 * cardSA * n / δ')) / (1 - γ)
      ≤ (24 * C * σTilde / (1 - γ)) * ((Real.sqrt (Real.log T) /
          (lamMin * Real.sqrt (1 - γ) * Real.sqrt n)) * Real.sqrt L) / (1 - γ) := by gcongr
    _ = 24 * C * ((σTilde / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
          (Real.sqrt (Real.log T) / (lamMin * Real.sqrt n)) * Real.sqrt L) := by
        field_simp [h1γ.ne', hlamMin.ne', hsqrt_n_pos.ne', hsq1γ_pos.ne']
    _ ≤ 24 * C * ((σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L) := by
        rw [h1γ_rpow]; gcongr
    _ = 24 * C * mainRate := by rw [hmain_eq]

private lemma prob_robustAsyncQ_M_explicit_algebra
    {cardSA T n τ Tbar : ℕ} (hcard : 1 ≤ cardSA) (hn : 5121 ≤ n) (hT : 5121 ≤ T) (hτ : 1 ≤ τ)
    (hT_eq : T = n * τ) (hTbar_lt : Tbar < n)
    {lamMin γ σBar σTilde ε δ δ' δ₁ : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ'_ge : δ / 2 ≤ δ')
    (hδ₁_eq : δ₁ = δ / (4 * T)) (hT_log : (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) < T)
    (hlogT_ge1 : 1 ≤ Real.log T)
    (hburn : (Tbar : ℝ) + 1 ≤ 3416 * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ))
    {q0diff : ℝ} (hq0 : 0 ≤ q0diff) :
    let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T); let C := trimmedMeanHuberConst
    0 < α ∧ α ≤ 1 ∧
    (1 - α * lamMin * (1 - γ)) ^ n * q0diff +
      ((24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) * Real.log (4 * cardSA * n / δ')) +
        (α * σTilde * (Tbar + 1) +
          2 * α * C * σTilde * Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin)) +
          (C * σBar / lamMin) * Real.sqrt ε)) / (1 - γ) ≤
      (1 / (T : ℝ)) * q0diff + (28 * C + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (τ * Real.log (cardSA * T / δ)) +
      C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) := by
  intro α C
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hT_ge32 : (32 : ℝ) ≤ T := (by norm_num : (32 : ℝ) ≤ 5121).trans (by exact_mod_cast hT)
  have hT_cast : (T : ℝ) = (n : ℝ) * (τ : ℝ) := by exact_mod_cast hT_eq
  have h1γ := sub_pos.mpr hγ₁; have h1γ_le : 1 - γ ≤ 1 := by linarith
  have hC0 : 0 ≤ C := by linarith [one_le_trimmedMeanHuberConst]
  have hcard_ge : (1 : ℝ) ≤ cardSA := by exact_mod_cast hcard
  have hcardT_ge : (32 : ℝ) ≤ cardSA * T :=
    (one_mul (32 : ℝ)).symm.trans_le (mul_le_mul hcard_ge hT_ge32 (by norm_num) (by positivity))
  have hn_le_T : (n : ℝ) ≤ T := by exact_mod_cast hT_eq ▸ Nat.le_mul_of_pos_right n hτ
  have hα_eq : α = Real.log T / (lamMin * (1 - γ) * n) := by
    dsimp [α]; rw [hT_cast]; field_simp [hτ_pos.ne']
  have hα_pos : 0 < α := by
    dsimp [α]; have := lt_of_lt_of_le zero_lt_one hlogT_ge1; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity)).mp hT_log
    linarith [h1.le, mul_comm (lamMin * (1 - γ)) (T : ℝ)]
  have hcontr_pow : (1 - α * lamMin * (1 - γ)) ^ n ≤ 1 / (T : ℝ) := by
    have hprod_eq : α * lamMin * (1 - γ) = Real.log T / n := by
      rw [hα_eq]; field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne']
    have hbase_nn : 0 ≤ 1 - α * lamMin * (1 - γ) := sub_nonneg.mpr (by
      have h1 : α * lamMin ≤ 1 := (mul_le_mul_of_nonneg_right hα_le1 hlamMin.le).trans (by
        linarith)
      exact (mul_le_mul_of_nonneg_right h1 h1γ.le).trans (by linarith))
    calc (1 - α * lamMin * (1 - γ)) ^ n
        ≤ (Real.exp (-(α * lamMin * (1 - γ)))) ^ n := pow_le_pow_left₀ hbase_nn
          (by linarith [Real.add_one_le_exp (-(α * lamMin * (1 - γ)))]) n
      _ = 1 / (T : ℝ) := by
          rw [← Real.exp_nat_mul, mul_neg, hprod_eq, mul_div_cancel₀ _ hn_pos.ne', Real.exp_neg,
            Real.exp_log hT_pos, one_div]
  let L : ℝ := Real.log (cardSA * T / δ)
  have hL_ge1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_four_mkv.trans
      ((le_div_iff₀ hδ0).mpr ((mul_le_mul_of_nonneg_left hδ1.le (by norm_num)).trans
        (by linarith))))
  have hL0 : 0 ≤ L := zero_le_one.trans hL_ge1
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
  have hδ_sq : δ ^ 2 ≤ δ := (sq δ).symm ▸ mul_le_of_le_one_right hδ0.le hδ1.le
  have hlog32_le : Real.log (32 * cardSA * T ^ 2 / δ) ≤ 3 * L := by
    have hinv1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    have harg_le : 32 * (cardSA : ℝ) * T ^ 2 / δ ≤ (cardSA * T / δ) ^ 3 := by
      calc 32 * (cardSA : ℝ) * (T : ℝ) ^ 2 / δ
          ≤ (T : ℝ) * (cardSA : ℝ) * (T : ℝ) ^ 2 * (1 / δ) := by
            rw [div_eq_mul_one_div]; gcongr
        _ = ((cardSA : ℝ) * (T : ℝ) ^ 3 * (1 / δ)) * 1 := by ring
        _ ≤ ((cardSA : ℝ) * (T : ℝ) ^ 3 * (1 / δ)) * ((cardSA : ℝ) * (1 / δ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hcard_ge hinv1))
              (by positivity)
        _ = (cardSA * T / δ) ^ 3 := by ring
    exact (Real.log_le_log (by positivity) harg_le).trans_eq (by dsimp [L]; rw [Real.log_pow]; ring)
  have hlog_sq {k : ℝ} (_ : 0 < k) (hk_le : k ≤ cardSA * T) :
      Real.log (k * (cardSA * T) / δ) ≤ 2 * L := by
    have harg : k * (cardSA * T) / δ ≤ (cardSA * T / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hk_le (by positivity)) hδ_sq (sq_nonneg δ)
        (by positivity)).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) harg).trans_eq (by dsimp [L]; rw [Real.log_pow]; ring)
  let mainRate : ℝ := (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
    (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
  have hscale (K : ℝ) (hK : 0 ≤ K) : α * σTilde * (K * (Real.sqrt n / Real.sqrt lamMin) *
      Real.sqrt L) / (1 - γ) ≤ K * mainRate := by
    rw [hα_eq]
    exact mkv_scale_le hn_pos hτ_pos hT_cast hlamMin h1γ h1γ_le hσ hlogT_ge1 hK
  have hterm_noise : (24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) *
      Real.log (4 * cardSA * n / δ')) / (1 - γ) ≤ 24 * C * mainRate := by
    have h48 : 4 * (cardSA : ℝ) * n ≤ 4 * (cardSA : ℝ) * T :=
      mul_le_mul_of_nonneg_left hn_le_T (by positivity)
    have hδ2 : 0 < δ / 2 := by positivity
    have hle1 : 4 * (cardSA : ℝ) * n / δ' ≤ 8 * (cardSA : ℝ) * T / δ :=
      (div_le_div₀ (by positivity) h48 hδ2 hδ'_ge).trans_eq (by ring)
    have hlog4_le : Real.log (4 * cardSA * n / δ') ≤ 2 * L :=
      (Real.log_le_log (by positivity) hle1).trans
        ((by ring : 8 * (cardSA : ℝ) * T / δ = 8 * (cardSA * T) / δ).symm ▸
          hlog_sq (by norm_num) (by linarith))
    rw [hα_eq]
    exact mkv_noise_le hn_pos hτ_pos hT_cast hlamMin hlam1 h1γ hσ hC0 hlogT_ge1 hlog4_le hL0
  have hterm_burn : (α * σTilde * (Tbar + 1)) / (1 - γ) ≤ 102 * mainRate := by
    have hburn2 : (Tbar : ℝ) + 1 ≤ 10248 * (1 / lamMin) * L :=
      hburn.trans ((mul_le_mul_of_nonneg_left hlog32_le (by positivity)).trans_eq (by ring))
    have hburn_le_n : (Tbar : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hTbar_lt
    have hsq : ((Tbar : ℝ) + 1) ^ 2 ≤ (102 ^ 2) * (n / lamMin * L) :=
      ((sq ((Tbar : ℝ) + 1)).symm ▸ (mul_le_mul hburn_le_n hburn2 (by positivity)
        (by positivity)).trans_eq (by ring) :
          ((Tbar : ℝ) + 1) ^ 2 ≤ 10248 * ((n : ℝ) / lamMin * L)).trans
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have hburn_sqrt : (Tbar : ℝ) + 1 ≤ 102 * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)] at h1
      exact h1.trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hburn_sqrt (by positivity))
      h1γ.le).trans (hscale 102 (by norm_num))
  have hterm_adv : (2 * α * C * σTilde * Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin))) /
      (1 - γ) ≤ 4 * C * mainRate := by
    have hlog8_le : Real.log (8 / δ₁) ≤ 2 * L := by
      have heq : 8 / δ₁ = 32 * T / δ := by rw [hδ₁_eq]; field_simp [hT_pos.ne', hδ0.ne']; ring
      have harg : 32 * (T : ℝ) / δ ≤ 32 * (cardSA * T) / δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hT_pos.le
          hcard_ge) (by norm_num)) hδ0.le
      exact heq ▸ ((Real.log_le_log (by positivity) harg).trans (hlog_sq (by norm_num)
        (by linarith)))
    have hsq_adv : Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin)) ≤
        2 * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L := by
      have hdiv : 4 * (n : ℝ) * Real.log (8 / δ₁) / (3 * lamMin) ≤ 4 * ((n : ℝ) / lamMin) * L :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog8_le (by positivity))
          (by positivity)).trans ((by ring : 4 * (n : ℝ) * (2 * L) / (3 * lamMin) =
            (8 / 3 : ℝ) * ((n : ℝ) / lamMin) * L).trans_le (by gcongr; norm_num))
      have h2 := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
          (by norm_num)], Real.sqrt_div hn_pos.le] at h2
      exact h2.trans_eq (by ring)
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_adv (by positivity))
      h1γ.le).trans_eq (by ring) : _ ≤ (2 * C) * (α * σTilde * (2 * (Real.sqrt n / Real.sqrt
        lamMin) * Real.sqrt L) / (1 - γ))).trans
      ((mul_le_mul_of_nonneg_left (hscale 2 (by norm_num)) (by positivity)).trans_eq (by ring))
  refine ⟨hα_pos, hα_le1, ?_⟩
  simp only [add_div]
  rw [show (C * σBar / lamMin) * Real.sqrt ε / (1 - γ) =
    C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) from by field_simp [hlamMin.ne', h1γ.ne']]
  exact (add_le_add (mul_le_mul_of_nonneg_right hcontr_pow hq0) (add_le_add hterm_noise
    (add_le_add (add_le_add hterm_burn hterm_adv) le_rfl))).trans_eq (by dsimp [mainRate]; ring)

/-- Explicit-constant finite-time convergence theorem for `Robust Async-Q-M` (`Theorem 6`,
`icml2026_final-v2.tex:378-395`, `1473-1620`, the $\tau$-subsampled known-moments
Markovian extension analogous to `Algorithm 3` `\label{algo:algo_Markov}` using `adaptiveThreshold`
$G^{\texttt{M}}_t$, with the tighter $\bar{\sigma}\sqrt{\varepsilon}$ bias from `eqn:mainbnd_Mkv`
L385 rather than $\tilde{\sigma}\sqrt{\varepsilon}$ in `eqn:mainbnd_iid` L1578) with block size
$\tau = \mathrm{augBlockLen}(P, \mu, T, \delta)$, step size
$\alpha = \frac{\tau \log T}{\lambda_{\min}(1 - \gamma)T}$, and $\delta_1 = \frac{\delta}{4T}$. -/
theorem prob_robustAsyncQ_M_explicit
    {S : Type u} {A : Type v} {Ω : Type w}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic)
    (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {T : ℕ} {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ_dvd : augBlockLen P μ hIrr T δ ∣ T)
    (hTbar_lt : augBlockLen P μ hIrr T δ *
      guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε (δ / (4 * T)) < T)
    (hT_log : (augBlockLen P μ hIrr T δ : ℝ) * Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T)
    (Z : ℕ → Ω → AugState P μ)
    (hZ : HasLaw (fun ω t ↦ Z t ω)
      (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
        (augTransitionKernel P μ)) Pmeas)
    {y advR advSeed : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
    {Q₀ : Ω → S × A → ℝ}
    (advFn : ∀ k : Fin (T / augBlockLen P μ hIrr T δ),
      ({i : Fin (T / augBlockLen P μ hIrr T δ) // i.1 ≤ k.1} → AugState P μ) →
      ((Fin (T / augBlockLen P μ hIrr T δ) → (S × A → ℝ) × Bool × ℝ) × (S × A → ℝ)) → ℝ)
    (hadvFn : ∀ k : Fin (T / augBlockLen P μ hIrr T δ),
      ∀ pfx : ({i : Fin (T / augBlockLen P μ hIrr T δ) // i.1 ≤ k.1} → AugState P μ),
        Measurable (advFn k pfx))
    (hQ₀_meas : Measurable Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
    (hclean_meas : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
      Measurable (cleanR (k * augBlockLen P μ hIrr T δ) sa))
    (hIndep_clean : ∀ sa : S × A, iIndepFun
      (fun k : Fin (T / augBlockLen P μ hIrr T δ) ↦
        cleanR (k.1 * augBlockLen P μ hIrr T δ) sa) Pmeas)
    (hident : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
      IdentDistrib (cleanR (k * augBlockLen P μ hIrr T δ) sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
      MemLp (cleanR (k * augBlockLen P μ hIrr T δ) sa) 2 Pmeas)
    (hmean : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
      ∫ ω, cleanR (k * augBlockLen P μ hIrr T δ) sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
      ∫ ω, (cleanR (k * augBlockLen P μ hIrr T δ) sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < T / augBlockLen P μ hIrr T δ,
      Measurable (corr (k * augBlockLen P μ hIrr T δ)))
    (hIndep_corr : iIndepFun
      (fun k : Fin (T / augBlockLen P μ hIrr T δ) ↦ corr (k.1 * augBlockLen P μ hIrr T δ)) Pmeas)
    (hcorr_prob : ∀ k < T / augBlockLen P μ hIrr T δ,
      Pmeas.real {ω | corr (k * augBlockLen P μ hIrr T δ) ω = true} = ε)
    (hadvSeed_meas : ∀ k < T / augBlockLen P μ hIrr T δ,
      Measurable (advSeed (k * augBlockLen P μ hIrr T δ)))
    (hy_eq : ∀ k < T / augBlockLen P μ hIrr T δ, ∀ ω,
      y (k * augBlockLen P μ hIrr T δ) ω =
        if corr (k * augBlockLen P μ hIrr T δ) ω then
          advR (k * augBlockLen P μ hIrr T δ) ω
        else cleanR (k * augBlockLen P μ hIrr T δ)
          ((Z (k * augBlockLen P μ hIrr T δ) ω).val.1,
            (Z (k * augBlockLen P μ hIrr T δ) ω).val.2.1) ω)
    (hadvR : ∀ k : Fin (T / augBlockLen P μ hIrr T δ), ∀ ω,
      advR (k.1 * augBlockLen P μ hIrr T δ) ω =
        advFn k (fun i ↦ Z (i.1.1 * augBlockLen P μ hIrr T δ) ω)
          (fun i : Fin (T / augBlockLen P μ hIrr T δ) ↦
            (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
              corr (i.1 * augBlockLen P μ hIrr T δ) ω,
              advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω))
    (hIndep_sub_U : IndepFun
      (fun ω ↦ subsampledPath (augBlockLen P μ hIrr T δ) (T / augBlockLen P μ hIrr T δ)
        (fun t ↦ Z t ω))
      (fun ω ↦ (fun i : Fin (T / augBlockLen P μ hIrr T δ) ↦
        (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
          corr (i.1 * augBlockLen P μ hIrr T δ) ω,
          advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω)) Pmeas) :
    let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
    let τ := augBlockLen P μ hIrr T δ; let δ₁ := δ / (4 * T)
    let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
    let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let tr : ℕ → Ω → S × A := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
    let sNext : ℕ → Ω → S := fun t ω ↦ (Z t ω).val.2.2
    let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward (fun j ↦ G (j / τ))
        (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
      (28 * trimmedMeanHuberConst + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) +
      trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro σTilde lamMin τ δ₁ Tbar α G tr sNext Q Qstar
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTbar_lt
  have hτ_pos : 0 < τ := augBlockLen_pos P μ hIrr T δ
  let n : ℕ := T / τ
  have hT_eq : T = n * τ := (Nat.div_mul_cancel hτ_dvd).symm
  have hn_pos : 0 < n := Nat.div_pos (Nat.le_of_dvd hT_pos hτ_dvd) hτ_pos
  have hTbar_lt_n : Tbar < n :=
    Nat.lt_of_mul_lt_mul_left (hTbar_lt.trans_eq (hT_eq.trans (mul_comm n τ)))
  have hn_le_T : n ≤ T := Nat.div_le_self T τ
  have hlam1 := minVisitProb_le_one P μ hIrr; have _h1γ := sub_pos.mpr hγ₁
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le4 : δ₁ ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT_pos
    rw [show δ₁ = δ / (4 * T) from rfl, div_le_iff₀ (by positivity)]; nlinarith
  have hTbar_5120 : 5120 ≤ Tbar :=
    guardedBurnInTime_ge_5120 hlamMin hlam1 hε0 hε1 hδ₁_pos hδ₁_le4
  have hn_5121 : 5121 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt hTbar_5120 hTbar_lt_n)
  have hT_5121 : 5121 ≤ T := hn_5121.trans (hT_eq ▸ Nat.le_mul_of_pos_right n hτ_pos)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (exp_one_le_four_mkv.trans (by exact_mod_cast (by omega : 4 ≤ T)))
  have hburn := guardedBurnInTime_add_one_le (cardSA := Fintype.card (S × A)) (T := T)
    Fintype.card_pos hT_pos hlamMin hlam1 hε1 hδ0 hδ1 le_rfl
  let δ' : ℝ := if augMixingTime P μ hIrr = 0 then δ else δ / 2
  have hδ'_ge : δ / 2 ≤ δ' := by dsimp [δ']; split_ifs <;> linarith
  have hδ'_le : δ' ≤ δ := by dsimp [δ']; split_ifs <;> linarith
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ1
  have hδ₁_le' : δ₁ ≤ δ' / (4 * n) := by
    dsimp [δ', δ₁]
    split_ifs with hmix0
    · exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by gcongr)
    · have h2τ : (2 : ℝ) ≤ τ := two_le_augBlockLen P μ hIrr (Nat.pos_of_ne_zero hmix0)
        (by omega) hδ0 hδ1
      have hT_cast : (T : ℝ) = n * τ := by exact_mod_cast hT_eq
      rw [div_le_div_iff₀ (by positivity) (by positivity), hT_cast]
      have hmul : (2 : ℝ) * (2 * δ * n) ≤ τ * (2 * δ * n) :=
        mul_le_mul_of_nonneg_right h2τ (by positivity)
      linarith
  have hburn_n : burnInTime (Fintype.card (S × A)) n lamMin δ₁ ≤ Tbar := by
    have hlog_mono : Real.log (8 * Fintype.card (S × A) * n / δ₁) ≤
        Real.log (8 * Fintype.card (S × A) * T / δ₁) := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ₁_pos.le)
      gcongr
    have hburn_le : burnInTime (Fintype.card (S × A)) n lamMin δ₁ ≤
        burnInTime (Fintype.card (S × A)) T lamMin δ₁ := by
      rw [burnInTime_def, burnInTime_def]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
    exact hburn_le.trans (burnInTime_le_guardedBurnInTime _ _ _ _ _)
  have hguard := guardedBurnInTime_guard (cardSA := Fintype.card (S × A)) (T := T)
    hlamMin (by linarith : 18 * ε < 1 / 4) hδ₁_pos (hδ₁_le4.trans_lt (by norm_num))
  have halg := fun q (hq : 0 ≤ q) ↦ prob_robustAsyncQ_M_explicit_algebra
    (σBar := σBar) (σTilde := σTilde) Fintype.card_pos hn_5121 hT_5121 hτ_pos hT_eq hTbar_lt_n
    hlamMin hlam1 hγ₀ hγ₁ hσBar (le_max_right Rbar σBar) hδ0 hδ1 hδ'_ge (ε := ε)
    (rfl : δ₁ = δ / (4 * T)) hT_log hlogT_ge1 hburn (q0diff := q) hq
  have halg0 := halg 0 le_rfl
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hB₀ : 0 ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) := by
    have : 0 ≤ σTilde := le_max_of_le_right hσBar
    positivity
  let cTail := (28 * trimmedMeanHuberConst + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
    (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
    Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) +
    trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ)))
  have hred := prob_subsampled_asyncQ_le_iid_prod_add hIrr hAp hγ₀ hγ₁ hB₀
    hn_pos hT_pos hδ0 hδ1 hT_eq G Z hZ advFn hadvFn
    hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr
    hcorr_prob hadvSeed_meas hy_eq hadvR hIndep_sub_U (c₀ := 1 / (T : ℝ)) (c_tail := cTail)
    (δ' := δ') fun {Ω'} {mΩ'} {P'} _ {ℱ'} {tr'} {sNext'} {y'} {advR'} {cleanR'} {corr'}
      {Q₀'} hQ₀' hQ₀'_bd htr' hsNext' hy' hIndep_step hlaw_step hy_eq'
      hIndep_clean' hident' hL2' hmean' hvar' hcorr' hIndep_corr' hcorr_prob' hIndep_traj' ↦ by
    have hgen := prob_robustAsyncQ_of_alpha hIrr hlamMin hσBar hR_bd hn_pos halg0.1 halg0.2.1
      hγ₀ hγ₁ hε0 hδ'_pos hδ'_lt hδ₁_pos hδ₁_le' hburn_n hguard hQ₀' hQ₀'_bd htr' hsNext' hy'
      hIndep_step hlaw_step hy_eq' hIndep_clean' hident' hL2' hmean' hvar' hcorr' hIndep_corr'
      hcorr_prob' hIndep_traj'
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hgen
    intro ω' hω' hle
    refine hω' (hle.trans ?_)
    dsimp only [cTail, Qstar, σTilde, lamMin]
    exact ((halg _ (norm_nonneg (Q₀' ω' - optQValue P R hγ₀ hγ₁))).2.2).trans_eq
      (add_assoc _ _ _)
  dsimp only [Q, Qstar, tr, sNext, G, α, Tbar, δ₁, τ, lamMin, σTilde] at hred ⊢
  dsimp only [cTail] at hred
  simp only [← add_assoc] at hred
  refine hred.trans_eq ?_
  dsimp only [δ']; split_ifs <;> ring

/-- Universal-constant asymptotic finite-time convergence theorem for `Robust Async-Q-M`
(`Theorem 6`, `icml2026_final-v2.tex:378-395`,
`1473-1620`), matching the $\bar{\sigma}\sqrt{\varepsilon}$ bias term in `eqn:mainbnd_Mkv` (L385;
`eqn:mainbnd_iid` L1578 prints $\tilde{\sigma}\sqrt{\varepsilon}$). -/
theorem prob_robustAsyncQ_M :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {S : Type u} {A : Type v} {Ω : Type w}
        [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
        [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω}
        [IsProbabilityMeasure Pmeas] {P : S → A → PMF S} {μ : S → PMF A}
        (hIrr : (behaviorStateMatrix P μ).IsIrreducible),
        (behaviorStateMatrix P μ).IsAperiodic →
        ∀ {R : S → A → ℝ} {Rbar σBar : ℝ} {T : ℕ} {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
        (Z : ℕ → Ω → AugState P μ)
        {y advR advSeed : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
        {Q₀ : Ω → S × A → ℝ},
        0 < minVisitProb P μ hIrr → 0 ≤ σBar → (∀ s a, |R s a| ≤ Rbar) → 0 ≤ ε → ε ≤ 1 / 144 →
        0 < δ → δ < 1 → augBlockLen P μ hIrr T δ ∣ T →
        augBlockLen P μ hIrr T δ *
          guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε (δ / (4 * T)) < T →
        (augBlockLen P μ hIrr T δ : ℝ) * Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T →
        HasLaw (fun ω t ↦ Z t ω)
          (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
            (augTransitionKernel P μ)) Pmeas →
        (∃ advFn : ∀ k : Fin (T / augBlockLen P μ hIrr T δ),
            ({i : Fin (T / augBlockLen P μ hIrr T δ) // i.1 ≤ k.1} → AugState P μ) →
            ((Fin (T / augBlockLen P μ hIrr T δ) → (S × A → ℝ) × Bool × ℝ) ×
              (S × A → ℝ)) → ℝ,
          (∀ k, ∀ pfx, Measurable (advFn k pfx)) ∧
          (∀ k ω, advR (k.1 * augBlockLen P μ hIrr T δ) ω =
            advFn k (fun i ↦ Z (i.1.1 * augBlockLen P μ hIrr T δ) ω)
              (fun i : Fin (T / augBlockLen P μ hIrr T δ) ↦
                (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
                  corr (i.1 * augBlockLen P μ hIrr T δ) ω,
                  advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω))) →
        Measurable Q₀ →
        (∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ)) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
          Measurable (cleanR (k * augBlockLen P μ hIrr T δ) sa)) →
        (∀ sa : S × A, iIndepFun
          (fun k : Fin (T / augBlockLen P μ hIrr T δ) ↦
            cleanR (k.1 * augBlockLen P μ hIrr T δ) sa) Pmeas) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
          IdentDistrib (cleanR (k * augBlockLen P μ hIrr T δ) sa) (cleanR 0 sa) Pmeas Pmeas) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
          MemLp (cleanR (k * augBlockLen P μ hIrr T δ) sa) 2 Pmeas) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
          ∫ ω, cleanR (k * augBlockLen P μ hIrr T δ) sa ω ∂Pmeas = R sa.1 sa.2) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ sa : S × A,
          ∫ ω, (cleanR (k * augBlockLen P μ hIrr T δ) sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤
            σBar ^ 2) →
        (∀ k < T / augBlockLen P μ hIrr T δ,
          Measurable (corr (k * augBlockLen P μ hIrr T δ))) →
        iIndepFun
          (fun k : Fin (T / augBlockLen P μ hIrr T δ) ↦
            corr (k.1 * augBlockLen P μ hIrr T δ)) Pmeas →
        (∀ k < T / augBlockLen P μ hIrr T δ,
          Pmeas.real {ω | corr (k * augBlockLen P μ hIrr T δ) ω = true} = ε) →
        (∀ k < T / augBlockLen P μ hIrr T δ,
          Measurable (advSeed (k * augBlockLen P μ hIrr T δ))) →
        (∀ k < T / augBlockLen P μ hIrr T δ, ∀ ω,
          y (k * augBlockLen P μ hIrr T δ) ω =
            if corr (k * augBlockLen P μ hIrr T δ) ω then
              advR (k * augBlockLen P μ hIrr T δ) ω
            else cleanR (k * augBlockLen P μ hIrr T δ)
              ((Z (k * augBlockLen P μ hIrr T δ) ω).val.1,
                (Z (k * augBlockLen P μ hIrr T δ) ω).val.2.1) ω) →
        IndepFun
          (fun ω ↦ subsampledPath (augBlockLen P μ hIrr T δ) (T / augBlockLen P μ hIrr T δ)
            (fun t ↦ Z t ω))
          (fun ω ↦ (fun i : Fin (T / augBlockLen P μ hIrr T δ) ↦
            (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
              corr (i.1 * augBlockLen P μ hIrr T δ) ω,
              advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω)) Pmeas →
        let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
        let τ := augBlockLen P μ hIrr T δ; let δ₁ := δ / (4 * T)
        let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
        let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
        let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
        let tr : ℕ → Ω → S × A := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
        let sNext : ℕ → Ω → S := fun t ω ↦ (Z t ω).val.2.2
        let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
          (fun m ↦ thresholdedReward (fun j ↦ G (j / τ))
            (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
          (Q₀ ω) k
        let Qstar := optQValue P R hγ₀ hγ₁
        Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
          C₁ * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
            (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
            Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) +
          C₂ * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  have hC := one_le_trimmedMeanHuberConst
  refine ⟨28 * trimmedMeanHuberConst + 102, trimmedMeanHuberConst, by linarith, by linarith, ?_⟩
  intro S A Ω _ _ _ _ _ _ _ _ _ _ _ Pmeas _ P μ hIrr hAp R Rbar σBar T γ ε δ hγ₀ hγ₁ Z y advR
    advSeed cleanR corr Q₀ hlamMin hσBar hR_bd hε0 hε1 hδ0 hδ1 hτ_dvd hTbar_lt hT_log hZ
    ⟨advFn, hadvFn, hadvR⟩ hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hadvSeed_meas hy_eq hIndep_sub_U
  exact prob_robustAsyncQ_M_explicit hIrr hAp hlamMin hσBar hR_bd hγ₀ hγ₁ hε0 hε1 hδ0 hδ1
    hτ_dvd hTbar_lt hT_log Z hZ advFn hadvFn hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident
    hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hadvSeed_meas hy_eq hadvR hIndep_sub_U

end RobustAsyncQM

/-! ### 2. Mixing-Time Witness and Markovian Non-Vacuity (`Robust Async-Q-M`) -/

section NonVacuity

/-- Concrete two-state lazy MDP with uniform behavior policy verifying irreducibility,
aperiodicity, `minVisitProb = 1 / 4`, and explicit augmented mixing-time bounds
`1 ≤ augMixingTime P μ hIrr ≤ 2`. -/
lemma exists_witness_mdp_mixing_le_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible),
      (behaviorStateMatrix P μ).IsAperiodic ∧
      (∀ s a, |R s a| ≤ 1) ∧
      minVisitProb P μ hIrr = 1 / 4 ∧
      1 ≤ augMixingTime P μ hIrr ∧
      augMixingTime P μ hIrr ≤ 2 := by
  let P₀ : Fin 2 → Fin 2 → PMF (Fin 2) := fun s _ ↦
    PMF.ofFintype (fun s' ↦ ((if s' = s then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0) : ℝ≥0) : ENNReal))
      (by
        exact_mod_cast
          (by fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num :
            ∑ s' : Fin 2, (if s' = s then (3 / 4 : ℝ≥0) else 1 / 4) = 1))
  let μ₀ : Fin 2 → PMF (Fin 2) := fun _ ↦
    PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ENNReal))
      (by
        rw [Fin.sum_univ_two]
        exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))
  let R₀ : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  have hStoch := isStochasticMatrix_behaviorStateMatrix P₀ μ₀
  have hPos : ∀ i j, 0 < behaviorStateMatrix P₀ μ₀ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [behaviorStateMatrix_apply, P₀, μ₀]
  have hIrr : (behaviorStateMatrix P₀ μ₀).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ hStoch.nonneg i j)]
    exact fun i j ↦ ⟨1, Nat.zero_lt_one, by simpa using hPos i j⟩
  have hAp : (behaviorStateMatrix P₀ μ₀).IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro x
    refine ⟨1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ, Matrix.mul_apply]
      have hnonneg : ∀ j, 0 ≤ ((behaviorStateMatrix P₀ μ₀ ^ k) x j) *
          behaviorStateMatrix P₀ μ₀ j x := fun j ↦
        mul_nonneg ((hStoch.pow k).nonneg x j) (hStoch.nonneg j x)
      have hrow : ∑ j : Fin 2, (behaviorStateMatrix P₀ μ₀ ^ k) x j = 1 := (hStoch.pow k).row_sum x
      have hex : ∃ j : Fin 2, 0 < (behaviorStateMatrix P₀ μ₀ ^ k) x j := by
        by_contra! hle
        have hzero : ∑ j : Fin 2, (behaviorStateMatrix P₀ μ₀ ^ k) x j ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hle j
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (mul_pos hj₀ (hPos j₀ x))
        (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀))
  have hP_pos : ∀ s a s', 0 < (P₀ s a s').toReal := fun s a s' ↦ by
    fin_cases s <;> fin_cases s' <;> simp [P₀]
  have hμ_pos : ∀ s a, 0 < (μ₀ s a).toReal := fun s a ↦ by simp [μ₀]
  have hR : ∀ s a, |R₀ s a| ≤ 1 := fun s a ↦ by fin_cases a <;> norm_num [R₀]
  have hU := hIrr.isUnichain hStoch
  have hstat_half : behaviorStationary P₀ μ₀ hIrr = fun _ ↦ (1 / 2 : ℝ) := by
    symm
    rw [behaviorStationary_def]
    refine hU.eq_stationary (π := fun _ ↦ (1 / 2 : ℝ))
      ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩ ?_
    rw [isStationaryMeasure_iff]
    ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, behaviorStateMatrix_apply, P₀, μ₀] <;>
      norm_num
  have hmin : minVisitProb P₀ μ₀ hIrr = 1 / 4 := by
    have hfn : stateActionVisitProb P₀ μ₀ hIrr = fun _ ↦ (1 / 4 : ℝ) := by
      ext sa
      rw [stateActionVisitProb_def, hstat_half]
      simp [μ₀]
      norm_num
    rw [minVisitProb_def, hfn]
    exact Finset.inf'_const Finset.univ_nonempty (1 / 4 : ℝ)
  have hNontriv : Nontrivial (AugState P₀ μ₀) := ⟨⟨⟨(0, 0, 0), hμ_pos 0 0, hP_pos 0 0 0⟩,
    ⟨(1, 0, 0), hμ_pos 1 0, hP_pos 1 0 0⟩, by simp [AugState.ext_iff]⟩⟩
  have hmix_lo : 1 ≤ augMixingTime P₀ μ₀ hIrr := augMixingTime_pos_of_nontrivial P₀ μ₀ hIrr hAp
  have hmix_hi : augMixingTime P₀ μ₀ hIrr ≤ 2 := by
    rw [augMixingTime_def]
    refine ProbabilityTheory.mixingTime_le ((ProbabilityTheory.mixingDist_le_iff
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr fun u ↦ ?_)
    rw [ProbabilityTheory.tvDistVec_apply]
    let f : Fin 2 × Fin 2 × Fin 2 → ℝ := fun z ↦
      |behaviorStateMatrix P₀ μ₀ u.val.2.2 z.1 - 1 / 2| *
        ((μ₀ z.1 z.2.1).toReal * (P₀ z.1 z.2.1 z.2.2).toReal)
    have hterm (v : AugState P₀ μ₀) :
        |(augTransitionMatrix P₀ μ₀ ^ 2) u v - augStationary P₀ μ₀ hIrr v| = f v.val := by
      rw [augTransitionMatrix_pow_succ P₀ μ₀ 1 u v, pow_one, augStationary_def,
        stateActionVisitProb_def, hstat_half]
      have hfact : behaviorStateMatrix P₀ μ₀ u.val.2.2 v.val.1 * (μ₀ v.val.1 v.val.2.1).toReal *
            (P₀ v.val.1 v.val.2.1 v.val.2.2).toReal -
            1 / 2 * (μ₀ v.val.1 v.val.2.1).toReal * (P₀ v.val.1 v.val.2.1 v.val.2.2).toReal =
          (behaviorStateMatrix P₀ μ₀ u.val.2.2 v.val.1 - 1 / 2) *
            ((μ₀ v.val.1 v.val.2.1).toReal * (P₀ v.val.1 v.val.2.1 v.val.2.2).toReal) := by ring
      rw [hfact, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hsum := sum_augState_eq_sum (P := P₀) (μ := μ₀) f fun z hz ↦
      False.elim (hz ⟨hμ_pos z.1 z.2.1, hP_pos z.1 z.2.1 z.2.2⟩)
    have hinner (s₁ : Fin 2) :
        (∑ a : Fin 2, ∑ s' : Fin 2,
          |behaviorStateMatrix P₀ μ₀ u.val.2.2 s₁ - 1 / 2| *
            ((μ₀ s₁ a).toReal * (P₀ s₁ a s').toReal)) =
          |behaviorStateMatrix P₀ μ₀ u.val.2.2 s₁ - 1 / 2| := by
      have h1 (a : Fin 2) :
          (∑ s' : Fin 2, |behaviorStateMatrix P₀ μ₀ u.val.2.2 s₁ - 1 / 2| *
            ((μ₀ s₁ a).toReal * (P₀ s₁ a s').toReal)) =
            |behaviorStateMatrix P₀ μ₀ u.val.2.2 s₁ - 1 / 2| * (μ₀ s₁ a).toReal := by
        simp_rw [← mul_assoc, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    simp_rw [hterm]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [f]
    simp_rw [hinner, Fin.sum_univ_two]
    obtain ⟨s, hs⟩ : ∃ s : Fin 2, u.val.2.2 = s := ⟨u.val.2.2, rfl⟩
    rw [hs]
    fin_cases s <;> simp [behaviorStateMatrix_apply, P₀, μ₀] <;> norm_num
  exact ⟨P₀, μ₀, R₀, hIrr, hAp, hR, hmin, hmix_lo, hmix_hi⟩

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ ω.1) (fun ω : Ω₁ × Ω₂ ↦ ω.2) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
  rw [show (fun ω : Ω₁ × Ω₂ ↦ ω.1) ⁻¹' A ∩ (fun ω : Ω₁ × Ω₂ ↦ ω.2) ⁻¹' B = A ×ˢ B from rfl,
    show (fun ω : Ω₁ × Ω₂ ↦ ω.1) ⁻¹' A = A ×ˢ Set.univ from by ext ⟨x, y⟩; simp,
    show (fun ω : Ω₁ × Ω₂ ↦ ω.2) ⁻¹' B = Set.univ ×ˢ B from by ext ⟨x, y⟩; simp]
  simp [Measure.prod_prod]

private lemma iIndepFun_prod_snd {Ω₁ S₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace S₂]
    {n : ℕ} (P₁ : Measure Ω₁) {μ₂ : Measure S₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure μ₂] :
    let P₂ : Measure (Fin n → S₂) := Measure.pi (fun _ : Fin n ↦ μ₂)
    iIndepFun (fun (k : Fin n) (ω : Ω₁ × (Fin n → S₂)) ↦ ω.2 k) (P₁.prod P₂) := by
  intro P₂
  have hpi : iIndepFun (fun (k : Fin n) (ω₂ : Fin n → S₂) ↦ ω₂ k) P₂ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
  rw [show (⋂ k ∈ s, (fun ω : Ω₁ × (Fin n → S₂) ↦ ω.2 k) ⁻¹' sets k) =
      Set.univ ×ˢ (⋂ k ∈ s, (fun ω₂ : Fin n → S₂ ↦ ω₂ k) ⁻¹' sets k) from by
        ext ⟨ω₁, ω₂⟩; simp,
    Measure.prod_prod, measure_univ, one_mul,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi) s hsets]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [show (fun ω : Ω₁ × (Fin n → S₂) ↦ ω.2 k) ⁻¹' sets k =
        Set.univ ×ˢ ((fun ω₂ : Fin n → S₂ ↦ ω₂ k) ⁻¹' sets k) from by ext ⟨ω₁, ω₂⟩; simp,
      Measure.prod_prod, measure_univ, one_mul]

/-- Concrete joint stationary Markovian non-vacuity witness instantiating `prob_robustAsyncQ_M`
on `exists_witness_mdp_mixing_le_two`, subsampling block size `τ ∈ {32, 64}`, horizon `T = 2^30`,
stationary `markovChainLaw` trajectory, Rademacher reward noise, and `ε = 1 / 200` Bernoulli
Huber corruption. -/
theorem nonVacuity_prob_robustAsyncQ_M :
    ∃ (C₁ C₂ : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (P : Fin 2 → Fin 2 → PMF (Fin 2))
      (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
      (Z : ℕ → Ω → AugState P μ)
      (y advR advSeed : ℕ → Ω → ℝ) (cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ)
      (corr : ℕ → Ω → Bool) (Q₀ : Ω → Fin 2 × Fin 2 → ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ (behaviorStateMatrix P μ).IsAperiodic ∧
      let T : ℕ := 2 ^ 30; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2
      let δ₁ : ℝ := δ / (4 * T); let lamMin := minVisitProb P μ hIrr
      let τ := augBlockLen P μ hIrr T δ
      let n : ℕ := T / τ
      let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
      let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
      let G := adaptiveThreshold Tbar 1 1 lamMin ε δ₁
      let tr : ℕ → Ω → Fin 2 × Fin 2 := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
      let sNext : ℕ → Ω → Fin 2 := fun t ω ↦ (Z t ω).val.2.2
      let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
        (fun m ↦ thresholdedReward (fun j ↦ G (j / τ))
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
        (Q₀ ω) k
      let Qstar := optQValue P R (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ < 1)
      0 < lamMin ∧ (∀ s a, |R s a| ≤ (1 : ℝ)) ∧
      τ ∣ T ∧ τ * Tbar < T ∧ (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) < T ∧
      0 < α ∧ α < 1 ∧
      HasLaw (fun ω t ↦ Z t ω)
        (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
          (augTransitionKernel P μ)) Pmeas ∧
      (∃ advFn : ∀ k : Fin n, ({i : Fin n // i.1 ≤ k.1} → AugState P μ) →
          ((Fin n → (Fin 2 × Fin 2 → ℝ) × Bool × ℝ) × (Fin 2 × Fin 2 → ℝ)) → ℝ,
        (∀ k, ∀ pfx, Measurable (advFn k pfx)) ∧
        (∀ k ω, advR (k.1 * τ) ω = advFn k (fun i ↦ Z (i.1.1 * τ) ω)
          (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω, corr (i.1 * τ) ω,
            advSeed (i.1 * τ) ω), Q₀ ω))) ∧
      Measurable Q₀ ∧
      (∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ)) ∧
      (∀ k < n, ∀ sa : Fin 2 × Fin 2, Measurable (cleanR (k * τ) sa)) ∧
      (∀ sa : Fin 2 × Fin 2, iIndepFun (fun k : Fin n ↦ cleanR (k.1 * τ) sa) Pmeas) ∧
      (∀ k < n, ∀ sa : Fin 2 × Fin 2,
        IdentDistrib (cleanR (k * τ) sa) (cleanR 0 sa) Pmeas Pmeas) ∧
      (∀ k < n, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR (k * τ) sa) 2 Pmeas) ∧
      (∀ k < n, ∀ sa : Fin 2 × Fin 2, ∫ ω, cleanR (k * τ) sa ω ∂Pmeas = R sa.1 sa.2) ∧
      (∀ k < n, ∀ sa : Fin 2 × Fin 2,
        ∫ ω, (cleanR (k * τ) sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2) ∧
      (∀ k < n, Measurable (corr (k * τ))) ∧
      iIndepFun (fun k : Fin n ↦ corr (k.1 * τ)) Pmeas ∧
      (∀ k < n, Pmeas.real {ω | corr (k * τ) ω = true} = ε) ∧
      (∀ k < n, Measurable (advSeed (k * τ))) ∧
      (∀ k < n, ∀ ω, y (k * τ) ω =
        if corr (k * τ) ω then advR (k * τ) ω
        else cleanR (k * τ) ((Z (k * τ) ω).val.1, (Z (k * τ) ω).val.2.1) ω) ∧
      IndepFun (fun ω ↦ subsampledPath τ n (fun t ↦ Z t ω))
        (fun ω ↦ (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω, corr (i.1 * τ) ω,
          advSeed (i.1 * τ) ω), Q₀ ω)) Pmeas ∧
      Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
        C₁ * ((1 : ℝ) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (τ * Real.log (Fintype.card (Fin 2 × Fin 2) * T / δ)) +
        C₂ * ((1 : ℝ) * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMain⟩ := prob_robustAsyncQ_M
  obtain ⟨P, μ, R, hIrr, hAp, hR, hmin, hmix_lo, hmix_hi⟩ := exists_witness_mdp_mixing_le_two
  let T : ℕ := 2 ^ 30; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2
  let δ₁ : ℝ := δ / (4 * T); let lamMin := minVisitProb P μ hIrr
  let τ := augBlockLen P μ hIrr T δ
  let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
  let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
  have hlam_pos : 0 < lamMin := by dsimp [lamMin]; rw [hmin]; norm_num
  have hceil32 : Nat.ceil (Real.log (2 * T / δ) / Real.log 2) = 32 := by
    rw [show 2 * (T : ℝ) / δ = (2 : ℝ) ^ (32 : ℕ) by norm_num [T, δ], Real.log_pow]
    push_cast
    rw [mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    exact Nat.ceil_natCast 32
  have hτ_eq : τ = 32 * augMixingTime P μ hIrr := by
    dsimp [τ]; rw [augBlockLen_def, hceil32]
    exact max_eq_left (by nlinarith)
  have hτ_cases : τ = 32 ∨ τ = 64 := by omega
  have hτ_pos : 0 < τ := by omega
  have hτ_dvd : τ ∣ T := by
    rcases hτ_cases with h | h <;> rw [h] <;> norm_num [T]
  let n : ℕ := T / τ
  have hlog_pow (x : ℝ) (m : ℕ) (hx : 0 < x) (hle : x ≤ 2 ^ m) : Real.log x ≤ m :=
    (Real.log_exp m).symm ▸ Real.log_le_log hx (hle.trans ((pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) m).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one])))
  have hceil1 : Nat.ceil (320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) < 384005 := by
    have : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by norm_num [δ₁, δ, T])
    dsimp [lamMin]; rw [hmin]
    have h1 : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) ≤
        320 * 36 / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) := by
      gcongr; exact hlog_pow _ 36 (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).trans
      (by norm_num [ε, T] at h1 ⊢; linarith : _ < (384005 : ℝ))
  have hceil2 : burnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin δ₁ < 384005 := by
    rw [burnInTime_def]; dsimp [lamMin]; rw [hmin]
    have hcard4 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    have hlog0 : 0 ≤ Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) := by
      rw [hcard4]; exact Real.log_nonneg (by norm_num [δ₁, δ, T])
    have h1 : (104 / (3 * (1 / 4 : ℝ))) * Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T /
        δ₁) ≤ (104 / (3 * (1 / 4 : ℝ))) * 68 := by
      gcongr; rw [hcard4]; exact hlog_pow _ 68 (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
    exact_mod_cast (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog0)).trans
      (by norm_num [T] at h1 ⊢; linarith : _ < (384005 : ℝ))
  have hTbar_lt : τ * Tbar < T := by
    have hlt : Tbar < 384005 := by
      dsimp [Tbar]; rw [guardedBurnInTime_def]; exact max_lt hceil2 hceil1
    have h64 : τ * Tbar ≤ 64 * 384005 := Nat.mul_le_mul (by omega) hlt.le
    exact h64.trans_lt (by norm_num [T])
  have hT_log : (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) < T := by
    have hτ64 : (τ : ℝ) ≤ 64 := by exact_mod_cast (by omega : τ ≤ 64)
    have h1 : (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) ≤ 64 * 30 / ((1 / 4 : ℝ) * (1 - γ)) := by
      dsimp [lamMin]; rw [hmin]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hτ64 (hlog_pow _ 30 (by norm_num [T]) (by norm_num [T]))
          (Real.log_nonneg (by norm_num [T])) (by norm_num)) (by norm_num [γ])
    exact h1.trans_lt (by norm_num [γ, T])
  have hα₀ : 0 < α := by
    have : 0 < Real.log T := Real.log_pos (by norm_num [T])
    dsimp [α, lamMin]; rw [hmin]; positivity
  have hα₁ : α < 1 := by
    dsimp [α]; rw [div_lt_one (by dsimp [lamMin]; rw [hmin]; norm_num [γ, T])]
    linarith [(div_lt_iff₀ (by dsimp [lamMin]; rw [hmin]; norm_num [γ])).mp hT_log]
  let S₂ := Bool × Bool
  let fairCoin : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let bernCoin : Measure Bool :=
    ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false
  have : IsProbabilityMeasure fairCoin := ⟨by
    simp only [fairCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have : IsProbabilityMeasure bernCoin := ⟨by
    simp only [bernCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num [ε]) (by norm_num [ε])]; norm_num [ε]⟩
  let μ₂ : Measure S₂ := fairCoin.prod bernCoin
  let Ω := (ℕ → AugState P μ) × (Fin n → S₂)
  let P₁ : Measure (ℕ → AugState P μ) :=
    TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr) (augTransitionKernel P μ)
  let P₂ : Measure (Fin n → S₂) := Measure.pi (fun _ : Fin n ↦ μ₂)
  let Pmeas := P₁.prod P₂
  have hprob_Pmeas : IsProbabilityMeasure Pmeas := inferInstance
  let f_rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Z : ℕ → Ω → AugState P μ := fun t ω ↦ ω.1 t
  let advR : ℕ → Ω → ℝ := fun t _ ↦ 1000 * ((t / τ : ℕ) : ℝ) + 1
  let advSeed : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let Q₀ : Ω → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ 0
  let corr : ℕ → Ω → Bool := fun t ω ↦ if ht : t / τ < n then (ω.2 ⟨t / τ, ht⟩).2 else false
  let cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ := fun t sa ω ↦
    R sa.1 sa.2 + if ht : t / τ < n then f_rad (ω.2 ⟨t / τ, ht⟩).1 else 0
  let y : ℕ → Ω → ℝ := fun t ω ↦
    if corr t ω then advR t ω else cleanR t ((Z t ω).val.1, (Z t ω).val.2.1) ω
  let advFn : ∀ k : Fin n, ({i : Fin n // i.1 ≤ k.1} → AugState P μ) →
      ((Fin n → (Fin 2 × Fin 2 → ℝ) × Bool × ℝ) × (Fin 2 × Fin 2 → ℝ)) → ℝ :=
    fun k _ _ ↦ 1000 * (k.1 : ℝ) + 1
  have hadv : ∃ advFn : ∀ k : Fin n, ({i : Fin n // i.1 ≤ k.1} → AugState P μ) →
        ((Fin n → (Fin 2 × Fin 2 → ℝ) × Bool × ℝ) × (Fin 2 × Fin 2 → ℝ)) → ℝ,
      (∀ k, ∀ pfx, Measurable (advFn k pfx)) ∧
      (∀ k ω, advR (k.1 * τ) ω = advFn k (fun i ↦ Z (i.1.1 * τ) ω)
        (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω, corr (i.1 * τ) ω,
          advSeed (i.1 * τ) ω), Q₀ ω)) :=
    ⟨advFn, fun _ _ ↦ measurable_const, fun k ω ↦ by
      dsimp only [advR, advFn]; rw [Nat.mul_div_cancel k.1 hτ_pos]⟩
  have hZ : HasLaw (fun ω t ↦ Z t ω) P₁ Pmeas :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hmp2 (k : Fin n) : MeasurePreserving (fun ω : Ω ↦ ω.2 k) Pmeas μ₂ :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ₂) k).comp measurePreserving_snd
  have hpi2 : iIndepFun (fun (k : Fin n) (ω : Ω) ↦ ω.2 k) Pmeas := iIndepFun_prod_snd P₁
  have hQ₀_meas : Measurable Q₀ := measurable_const
  have hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ) := fun _ ↦ by
    have := one_le_trimmedMeanHuberConst
    simpa [Q₀] using (by norm_num [γ]; positivity :
      (0 : ℝ) ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ))
  have hclean_meas : ∀ k < n, ∀ sa : Fin 2 × Fin 2, Measurable (cleanR (k * τ) sa) :=
    fun k hk sa ↦ by
      rw [show cleanR (k * τ) sa = fun ω ↦ R sa.1 sa.2 + f_rad (ω.2 ⟨k, hk⟩).1 from by
        ext ω; simp [cleanR, Nat.mul_div_cancel k hτ_pos, hk]]
      exact measurable_const.add ((measurable_of_finite f_rad).comp
        (measurable_fst.comp (hmp2 ⟨k, hk⟩).measurable))
  have hIndep_clean : ∀ sa : Fin 2 × Fin 2,
      iIndepFun (fun k : Fin n ↦ cleanR (k.1 * τ) sa) Pmeas := fun sa ↦ by
    rw [show (fun k : Fin n ↦ cleanR (k.1 * τ) sa) =
        fun k ω ↦ R sa.1 sa.2 + f_rad (ω.2 k).1 from funext fun k ↦ funext fun ω ↦ by
      simp [cleanR, Nat.mul_div_cancel k.1 hτ_pos, k.isLt]]
    exact hpi2.comp (fun _ (z : S₂) ↦ R sa.1 sa.2 + f_rad z.1) (fun _ ↦ measurable_of_finite _)
  have hn_pos : 0 < n := Nat.div_pos (by
    have : 64 < T := by norm_num [T]
    omega) hτ_pos
  have hident : ∀ k < n, ∀ sa : Fin 2 × Fin 2,
      IdentDistrib (cleanR (k * τ) sa) (cleanR 0 sa) Pmeas Pmeas := fun k hk sa ↦ by
    have hid : IdentDistrib (fun ω ↦ ω.2 ⟨k, hk⟩) (fun ω ↦ ω.2 ⟨0, hn_pos⟩) Pmeas Pmeas :=
      ⟨(hmp2 ⟨k, hk⟩).measurable.aemeasurable, (hmp2 ⟨0, hn_pos⟩).measurable.aemeasurable,
        (hmp2 ⟨k, hk⟩).map_eq.trans (hmp2 ⟨0, hn_pos⟩).map_eq.symm⟩
    have hcomp := hid.comp (measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1))
    rw [show cleanR (k * τ) sa = (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1) ∘
        (fun ω ↦ ω.2 ⟨k, hk⟩) from funext fun ω ↦ by
      simp [cleanR, Nat.mul_div_cancel k hτ_pos, hk],
      show cleanR 0 sa = (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1) ∘
        (fun ω ↦ ω.2 ⟨0, hn_pos⟩) from funext fun ω ↦ by
      simp [cleanR, Nat.zero_div, hn_pos]]
    exact hcomp
  have hL2 : ∀ k < n, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR (k * τ) sa) 2 Pmeas :=
    fun k hk sa ↦ MemLp.of_bound (((measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 +
      f_rad z.1)).comp (hmp2 ⟨k, hk⟩).measurable).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ by simp [cleanR, Nat.mul_div_cancel k hτ_pos, hk])) 2
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; have hfr : |f_rad (ω.2 ⟨k, hk⟩).1| ≤ 1 := by
          cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad]
        simpa [cleanR, Nat.mul_div_cancel k hτ_pos, hk] using
          ((abs_add_le _ _).trans (add_le_add (hR sa.1 sa.2) hfr)).trans (by norm_num))
  have hmean : ∀ k < n, ∀ sa : Fin 2 × Fin 2,
      ∫ ω, cleanR (k * τ) sa ω ∂Pmeas = R sa.1 sa.2 := fun k hk sa ↦ by
    have hmp_f := measurePreserving_fst.comp (hmp2 ⟨k, hk⟩)
    have hint0 : ∫ ω, f_rad (ω.2 ⟨k, hk⟩).1 ∂Pmeas = 0 := by
      change ∫ ω, f_rad ((Prod.fst ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ω) ∂Pmeas = 0
      rw [← integral_map hmp_f.measurable.aemeasurable
        (measurable_of_finite f_rad).aestronglyMeasurable, hmp_f.map_eq,
        integral_fintype Integrable.of_finite]
      simp [fairCoin, measureReal_def, add_apply, smul_apply, f_rad]
    have hintg : Integrable (fun ω : Ω ↦ f_rad (ω.2 ⟨k, hk⟩).1) Pmeas :=
      Integrable.of_bound ((measurable_of_finite f_rad).comp
        hmp_f.measurable).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad])
    simp_rw [show ∀ ω, cleanR (k * τ) sa ω = R sa.1 sa.2 + f_rad (ω.2 ⟨k, hk⟩).1 from fun ω ↦ by
      simp [cleanR, Nat.mul_div_cancel k hτ_pos, hk]]
    rw [integral_add (integrable_const _) hintg, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hint0, add_zero]
  have hvar : ∀ k < n, ∀ sa : Fin 2 × Fin 2,
      ∫ ω, (cleanR (k * τ) sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2 := fun k hk sa ↦ by
    rw [show (fun ω ↦ (cleanR (k * τ) sa ω - R sa.1 sa.2) ^ 2) = fun _ ↦ (1 : ℝ) from funext
      fun ω ↦ by simp [cleanR, f_rad, Nat.mul_div_cancel k hτ_pos, hk], integral_const,
      smul_eq_mul, probReal_univ, one_mul]; norm_num
  have hcorr_meas : ∀ k < n, Measurable (corr (k * τ)) := fun k hk ↦ by
    rw [show corr (k * τ) = fun ω ↦ (ω.2 ⟨k, hk⟩).2 from by
      ext ω; simp [corr, Nat.mul_div_cancel k hτ_pos, hk]]
    exact measurable_snd.comp (hmp2 ⟨k, hk⟩).measurable
  have hIndep_corr : iIndepFun (fun k : Fin n ↦ corr (k.1 * τ)) Pmeas := by
    rw [show (fun k : Fin n ↦ corr (k.1 * τ)) = fun k ω ↦ (ω.2 k).2 from funext fun k ↦
      funext fun ω ↦ by simp [corr, Nat.mul_div_cancel k.1 hτ_pos, k.isLt]]
    exact hpi2.comp (fun _ (z : S₂) ↦ z.2) (fun _ ↦ measurable_snd)
  have hcorr_prob : ∀ k < n, Pmeas.real {ω | corr (k * τ) ω = true} = ε := fun k hk ↦ by
    rw [show {ω : Ω | corr (k * τ) ω = true} =
        (Prod.snd ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ⁻¹' {true} from by
      ext ω; simp [corr, Nat.mul_div_cancel k hτ_pos, hk], measureReal_def,
      (measurePreserving_snd.comp (hmp2 ⟨k, hk⟩)).measure_preimage
        (MeasurableSet.singleton _).nullMeasurableSet]
    simp [bernCoin, add_apply, smul_apply, ENNReal.toReal_ofReal (by norm_num [ε] : 0 ≤ ε)]
  have hadvSeed_meas : ∀ k < n, Measurable (advSeed (k * τ)) := fun _ _ ↦ measurable_const
  have hy_eq : ∀ k < n, ∀ ω, y (k * τ) ω =
      if corr (k * τ) ω then advR (k * τ) ω
      else cleanR (k * τ) ((Z (k * τ) ω).val.1, (Z (k * τ) ω).val.2.1) ω := fun _ _ _ ↦ rfl
  have hIndep_sub_U : IndepFun
      (fun ω ↦ subsampledPath τ n (fun t ↦ Z t ω))
      (fun ω ↦ (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω, corr (i.1 * τ) ω,
        advSeed (i.1 * τ) ω), Q₀ ω)) Pmeas := by
    have hU_snd : (fun ω : Ω ↦ (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω,
        corr (i.1 * τ) ω, advSeed (i.1 * τ) ω), Q₀ ω)) =
        fun ω ↦ (fun i : Fin n ↦ (fun sa ↦ R sa.1 sa.2 + f_rad (ω.2 i).1, (ω.2 i).2,
          (0 : ℝ)), fun _ ↦ (0 : ℝ)) := by
      funext ω
      refine Prod.ext (funext fun i ↦ Prod.ext (funext fun sa ↦ ?_) (Prod.ext ?_ rfl)) rfl
      · simp [cleanR, Nat.mul_div_cancel i.1 hτ_pos, i.isLt]
      · simp [corr, Nat.mul_div_cancel i.1 hτ_pos, i.isLt]
    have hg_U : Measurable (fun v : Fin n → S₂ ↦
        (fun i : Fin n ↦ (fun sa : Fin 2 × Fin 2 ↦ R sa.1 sa.2 + f_rad (v i).1, (v i).2,
          (0 : ℝ)), fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ))) :=
      (measurable_pi_iff.2 fun i ↦
        ((measurable_pi_iff.2 fun _ ↦ measurable_const.add ((measurable_of_finite f_rad).comp
          (measurable_fst.comp (measurable_pi_apply i)))).prodMk
            ((measurable_snd.comp (measurable_pi_apply i)).prodMk measurable_const))).prodMk
        measurable_const
    rw [hU_snd]
    exact (indepFun_prod_fst_snd P₁ P₂).comp (measurable_subsampledPath τ n) hg_U
  have hbound := hMain hIrr hAp (R := R) (Rbar := 1) (σBar := 1) (T := T) (γ := γ) (ε := ε)
    (δ := δ) (by norm_num [γ]) (by norm_num [γ]) Z (y := y) (advR := advR) (advSeed := advSeed)
    (cleanR := cleanR) (corr := corr) (Q₀ := Q₀) hlam_pos (by norm_num) hR (by norm_num [ε])
    (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) hτ_dvd hTbar_lt hT_log hZ hadv
    hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr
    hcorr_prob hadvSeed_meas hy_eq hIndep_sub_U
  rw [show max (1 : ℝ) 1 = 1 from max_self 1] at hbound
  exact ⟨C₁, C₂, Ω, inferInstance, Pmeas, hprob_Pmeas, P, μ, R, hIrr, Z, y, advR, advSeed,
    cleanR, corr, Q₀, hC₁, hC₂, hAp, hlam_pos, hR, hτ_dvd, hTbar_lt, hT_log, hα₀, hα₁, hZ, hadv,
    hQ₀_meas, hQ₀_bd, hclean_meas, hIndep_clean, hident, hL2, hmean, hvar, hcorr_meas, hIndep_corr,
    hcorr_prob, hadvSeed_meas, hy_eq, hIndep_sub_U, hbound⟩

end NonVacuity

end Papers.arxiv_2509_08933

end
end
