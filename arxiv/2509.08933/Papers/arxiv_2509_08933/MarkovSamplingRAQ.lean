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

public import Papers.arxiv_2509_08933.MarkovSampling
public import Papers.arxiv_2509_08933.RewardAgnostic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markovian Convergence Analysis for `Robust Async-RAQ-M` (`arXiv:2509.08933v2`)

Finite-time convergence rates (`\label{thm:Mkv}` part 2) for
`Robust Async-RAQ-M` (`Algorithm 3` `\label{algo:algo_Markov}`, using $\widetilde{G}^{\texttt{M}}_t$
from `\label{eqn:Gt_mod_markovian}`) and a joint stationary Markovian product-space non-vacuity
witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.prob_robustAsyncRAQ_M_explicit`,
  `Papers.arxiv_2509_08933.prob_robustAsyncRAQ_M`:
  explicit-constant and universal-constant finite-time convergence bounds for `Robust Async-RAQ-M`
  (`Theorem 6`, part 2).
- `Papers.arxiv_2509_08933.nonVacuity_prob_robustAsyncRAQ_M`:
  concrete joint stationary Markovian product-space non-vacuity witness instantiating
  `prob_robustAsyncRAQ_M` on `exists_witness_mdp_mixing_le_two`.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4.1 (`\label{sec:Markov samp}`,
  lines 378–395)
- Appendix F (`\label{app:Markov}`, `Algorithm 3` `\label{algo:algo_Markov}` lines 1476–1499,
  `\label{eqn:Gt_mod_markovian}` lines 1502–1517, lines 1473–1620).

## Formalization notes

Note that `eqn:mainbnd_iid` (`icml2026_final-v2.tex:1578`) prints
$\tilde{\sigma}\sqrt{\varepsilon}$, while `thm:Mkv` (`icml2026_final-v2.tex:385`) gives the tighter
$\bar{\sigma}\sqrt{\varepsilon}$ proved here. The block size uses `augBlockLen := max ... 1`
(ensuring $1 \le \tau$) with explicit divisibility $\tau \mid T$ (`icml2026_final-v2.tex:1554`);
see `Papers/arxiv_2509_08933/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2509_08933/Errata.lean` for the trimmed-mean breakdown guard,
`guardedBurnInTime`, and the crossover horizon condition $\tilde{\sigma} \le T^p$ (`Lemma 11`,
resolved in the complementary case $T^p < \tilde{\sigma}$
via a direct deterministic bound).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

universe u v w

namespace Papers.arxiv_2509_08933

/-! ### 1. Burn-In and Algebraic Bounds (`Robust Async-RAQ-M`) -/

section RobustAsyncRAQM

private lemma exp_one_le_four_mkv_raq : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.exp_pos _)).mp (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma agnostic_guardedBurnInTime_add_one_le_M
    {cardS cardA T p : ℕ} (hS : 1 ≤ cardS) (hA : 1 ≤ cardA) (hT : 5121 ≤ T) (hp : 1 ≤ p)
    {lamMin ε δ δ₁ : ℝ} (hlam₀ : 0 < lamMin) (hlam₁ : lamMin ≤ 1) (hε1 : ε ≤ 1 / 144)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ₁_eq : δ₁ = δ ^ 2 / (512 * (cardS : ℝ) ^ 2 * (cardA : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))) :
    let cardSA := cardS * cardA
    1 ≤ Real.log (cardSA * T / δ) ∧
    Real.log (8 / δ₁) ≤ 2 * (p + 3) * Real.log (cardSA * T / δ) ∧
    (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1 ≤
      3416 * (2 * (p + 3)) * (1 / lamMin) * Real.log (cardSA * T / δ) := by
  intro cardSA
  let L := Real.log (cardSA * T / δ)
  let B := (10240 / 3 : ℝ) * (2 * (p + 3)) * (1 / lamMin) * L
  have hcardSA_ge : (1 : ℝ) ≤ cardSA := by dsimp [cardSA]; exact_mod_cast Nat.mul_pos hS hA
  have hT_ge : (5121 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlog_ge1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_four_mkv_raq.trans
      ((le_div_iff₀ hδ0).mpr ((mul_le_mul_of_nonneg_left hδ1.le (by norm_num)).trans (by
        have h4 : (4 : ℝ) ≤ cardSA * T :=
          (one_mul (4 : ℝ)).symm.trans_le (mul_le_mul hcardSA_ge (by linarith) (by norm_num)
            (by positivity))
        linarith))))
  have _hL0 : 0 ≤ L := zero_le_one.trans hlog_ge1
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  have harg_le : 8 * (cardSA : ℝ) * T / δ₁ ≤ ((cardSA : ℝ) * T / δ) ^ (2 * (p + 3)) := by
    have heq : 8 * (cardSA : ℝ) * T / δ₁ =
        4096 * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) / δ ^ 2 := by
      dsimp [cardSA]; rw [hδ₁_eq]; push_cast
      rw [pow_succ (T : ℝ) (2 * p + 3)]; field_simp [hδ0.ne', hT_pos.ne']; ring
    rw [heq, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT_exp : (T : ℝ) * (T : ℝ) ^ (2 * p + 4) ≤ (T : ℝ) ^ (2 * (p + 3)) :=
      (pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
    have hSA_exp := pow_le_pow_right₀ hcardSA_ge (by omega : 3 ≤ 2 * (p + 3))
    have hδ_exp := pow_le_pow_of_le_one hδ0.le hδ1.le (by omega : 2 ≤ 2 * (p + 3))
    calc 4096 * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) * δ ^ (2 * (p + 3))
        ≤ (T : ℝ) * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) * δ ^ 2 := by gcongr; linarith
      _ = (cardSA : ℝ) ^ 3 * ((T : ℝ) * (T : ℝ) ^ (2 * p + 4)) * δ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hlog1_le : Real.log (8 * (cardSA : ℝ) * T / δ₁) ≤ 2 * (p + 3) * L :=
    (Real.log_le_log (by positivity) harg_le).trans_eq
      (by dsimp [L]; rw [Real.log_pow]; push_cast; ring)
  have hlog2_le : Real.log (8 / δ₁) ≤ 2 * (p + 3) * L := by
    refine (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ₁_pos.le)).trans
      hlog1_le
    calc (8 : ℝ) = 8 * 1 * 1 := by ring
      _ ≤ 8 * (cardSA : ℝ) * T := by gcongr; linarith
  have hceil_le (x : ℝ) (hx : x ≤ B) : (Nat.ceil x : ℝ) ≤ B + 1 := by
    rcases le_or_gt x 0 with h | h
    · simpa [Nat.ceil_eq_zero.mpr h] using show (0 : ℝ) ≤ B + 1 by dsimp [B]; positivity
    · linarith [Nat.ceil_lt_add_one h.le]
  have hburn_le : (burnInTime cardSA T lamMin δ₁ : ℝ) ≤ B + 1 := by
    rw [burnInTime_def]; refine hceil_le _ ((mul_le_mul_of_nonneg_left hlog1_le
      (by positivity)).trans (by dsimp [B]; rw [show 104 / (3 * lamMin) * (2 * (p + 3) * L) =
        (104 / 3 : ℝ) * (2 * (p + 3)) * (1 / lamMin) * L by ring]; gcongr; norm_num))
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hguard_ceil_le : (Nat.ceil (320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) : ℝ) ≤ B + 1 := by
    refine hceil_le _ ?_
    rcases le_or_gt (Real.log (8 / δ₁)) 0 with hl | _hl
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl)
        (by positivity)).trans (by dsimp [B]; positivity)
    · exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
        (by positivity) (by nlinarith [show (1 / 8 : ℝ) ≤ 1 / 4 - 18 * ε by linarith] :
          (3 / 32 : ℝ) * lamMin ≤ (3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))).trans_eq
        (by dsimp [B]; field_simp [hlam₀.ne']; ring)
  have hmax_le : (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) ≤ B + 1 := by
    rw [guardedBurnInTime_def]; push_cast [Nat.cast_max]; exact max_le hburn_le hguard_ceil_le
  have htwo_le : (2 : ℝ) ≤ 2 * (2 * (p + 3)) * (1 / lamMin) * L := by
    have hp3 : (1 : ℝ) ≤ 2 * (p + 3) := by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
    linarith [one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hp3 ((one_le_div hlam₀).mpr hlam₁)) hlog_ge1]
  exact ⟨hlog_ge1, hlog2_le, by dsimp [B] at hmax_le ⊢; linarith⟩

private lemma raq_mkv_mainRate_eq {T n τ : ℕ} (p : ℕ) (hn_pos : (0 : ℝ) < n)
    (hτ_pos : (0 : ℝ) < τ) (hT_cast : (T : ℝ) = n * τ) (lamMin γ σTilde L : ℝ) :
    (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L) =
      (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L := by
  have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  rw [hT_cast, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hτ_pos.le]
  rw [show Real.log (n * τ) / (lamMin ^ (3 / 2 : ℝ) * (Real.sqrt n * Real.sqrt τ)) =
      (Real.log (n * τ) / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) / Real.sqrt τ by ring]
  calc (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        ((Real.log (n * τ) / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) / Real.sqrt τ) *
        (Real.sqrt τ * Real.sqrt L)
      = (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log (n * τ) / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) *
          ((Real.sqrt τ / Real.sqrt τ) * Real.sqrt L) := by ring
    _ = _ := by rw [div_self hsqrt_τ_pos.ne', one_mul]

private lemma raq_mkv_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma raq_mkv_rpow_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two, Real.sqrt_eq_rpow]

private lemma raq_mkv_le_rpow_one_add {x : ℝ} (p : ℕ) (hx : 1 ≤ x) :
    x ≤ x ^ (1 + 1 / (2 * p : ℝ)) :=
  (Real.rpow_one x).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [show 0 ≤ 1 / (2 * p : ℝ) by positivity]))

private lemma raq_mkv_rpow_three_halves_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ (3 / 2 : ℝ) ≤ x :=
  (raq_mkv_rpow_three_halves hx0) ▸
    mul_le_of_le_one_right hx0.le (by simpa using Real.sqrt_le_sqrt hx1)

private lemma raq_mkv_scale_le {cardSA T n τ p : ℕ} (hn_pos : (0 : ℝ) < n)
    (hτ_pos : (0 : ℝ) < τ) (hT_cast : (T : ℝ) = n * τ)
    {lamMin γ σTilde δ K : ℝ} (hlamMin : 0 < lamMin) (h1γ : 0 < 1 - γ) (h1γ_le : 1 - γ ≤ 1)
    (hσ1 : 1 ≤ σTilde) (hlogT_ge1 : 1 ≤ Real.log T) (hK : 0 ≤ K) :
    let α := Real.log T / (lamMin * (1 - γ) * n)
    let L := Real.log (cardSA * T / δ)
    let mainRate := (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
    α * σTilde * (K * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ) ≤
      K * mainRate := by
  intro α L mainRate
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqlam_pos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlamMin
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ1
  have hσ_le := raq_mkv_le_rpow_one_add p hσ1
  have hlam_rpow := raq_mkv_rpow_three_halves hlamMin
  have h1γ_rpow := raq_mkv_rpow_five_halves h1γ
  have h1γ_le_rpow : (1 - γ) ^ (5 / 2 : ℝ) ≤ (1 - γ) ^ 2 :=
    h1γ_rpow ▸ mul_le_of_le_one_right (sq_nonneg _) (by simpa using Real.sqrt_le_sqrt h1γ_le)
  have hmain_eq : mainRate = _ := raq_mkv_mainRate_eq p hn_pos hτ_pos hT_cast lamMin γ σTilde L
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
  have h1 : σTilde / (1 - γ) ^ 2 ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ) :=
    div_le_div₀ (Real.rpow_nonneg hσ_pos.le _) hσ_le (Real.rpow_pos_of_pos h1γ _) h1γ_le_rpow
  have h2 : 0 ≤ Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n) :=
    div_nonneg hlogT0 (mul_nonneg (Real.rpow_nonneg hlamMin.le _) hsqrt_n_pos.le)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) (Real.sqrt_nonneg _)) hK

private lemma raq_mkv_noise1_le {cardSA T n τ p : ℕ} (hn_pos : (0 : ℝ) < n)
    (hτ_pos : (0 : ℝ) < τ) (hT_cast : (T : ℝ) = n * τ)
    {lamMin γ σTilde δ δ' C : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (h1γ : 0 < 1 - γ) (hσ1 : 1 ≤ σTilde) (hC0 : 0 ≤ C)
    (hlogT_ge1 : 1 ≤ Real.log T) (hlog8_le : Real.log (8 * cardSA * n / δ') ≤
      2 * Real.log (cardSA * T / δ)) (hL0 : 0 ≤ Real.log (cardSA * T / δ)) :
    let α := Real.log T / (lamMin * (1 - γ) * n)
    let L := Real.log (cardSA * T / δ)
    let mainRate := (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
    ((36 * C * σTilde / (1 - γ)) * Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ'))) /
      (1 - γ) ≤ 72 * C * Real.sqrt (p + 3) * mainRate := by
  intro α L mainRate
  have hsqrt_n_pos := Real.sqrt_pos.mpr hn_pos
  have hsq1γ_pos := Real.sqrt_pos.mpr h1γ
  have _hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ1
  have hσ_le := raq_mkv_le_rpow_one_add p hσ1
  have h1γ_rpow := raq_mkv_rpow_five_halves h1γ
  have hlam_le := raq_mkv_rpow_three_halves_le hlamMin hlam1
  have hmain_eq : mainRate = _ := raq_mkv_mainRate_eq p hn_pos hτ_pos hT_cast lamMin γ σTilde L
  have hsqrt_logT : Real.sqrt (Real.log T) ≤ Real.log T :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hlogT0 : 0 ≤ Real.log T := zero_le_one.trans hlogT_ge1
  have hsq_eq : Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ')) ≤ 2 *
      (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt n)) * Real.sqrt L := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_left hlog8_le
      (by positivity)).trans ?_⟩
    calc α / lamMin * (2 * L)
        = 2 * (Real.log T * L / (lamMin ^ 2 * (1 - γ) * n)) := by
          dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne']
      _ ≤ 4 * (Real.log T * L / (lamMin ^ 2 * (1 - γ) * n)) := by
          have := mul_nonneg hlogT0 hL0; gcongr; norm_num
      _ = (2 * (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt n)) *
            Real.sqrt L) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hlogT0,
            Real.sq_sqrt h1γ.le, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hL0]; ring
  have hp3_ge1 : 1 ≤ Real.sqrt ((p : ℝ) + 3) :=
    (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ p + 3)).trans'
      (by simp)
  have h1 : ((36 * C * σTilde / (1 - γ)) *
        Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ'))) / (1 - γ) ≤
      72 * C * mainRate := by
    calc ((36 * C * σTilde / (1 - γ)) * Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ'))) /
          (1 - γ)
        ≤ ((36 * C * σTilde / (1 - γ)) * (2 * (Real.sqrt (Real.log T) /
            (lamMin * Real.sqrt (1 - γ) * Real.sqrt n)) * Real.sqrt L)) / (1 - γ) := by gcongr
      _ = 72 * C * ((σTilde / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
            (Real.sqrt (Real.log T) / (lamMin * Real.sqrt n)) * Real.sqrt L) := by
          field_simp [h1γ.ne', hlamMin.ne', hsqrt_n_pos.ne', hsq1γ_pos.ne']; ring
      _ ≤ 72 * C * ((σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
            (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L) := by
          rw [h1γ_rpow]; gcongr
      _ = 72 * C * mainRate := by rw [hmain_eq]
  exact h1.trans ((le_mul_of_one_le_right (by dsimp [mainRate]; positivity) hp3_ge1).trans_eq
    (by ring))

private lemma raq_mkv_noise2_le {cardSA T n τ p : ℕ} (hn_pos : (0 : ℝ) < n)
    (hτ_pos : (0 : ℝ) < τ) (hT_cast : (T : ℝ) = n * τ)
    {lamMin γ σTilde δ C : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (h1γ : 0 < 1 - γ) (hσ1 : 1 ≤ σTilde) (hC0 : 0 ≤ C)
    (hT_log : (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) < T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hL_ge1 : 1 ≤ Real.log (cardSA * T / δ)) :
    let α := Real.log T / (lamMin * (1 - γ) * n)
    let L := Real.log (cardSA * T / δ)
    let mainRate := (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
      (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
    ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ) ≤ 2 * C * Real.sqrt (p + 3) * mainRate := by
  intro α L mainRate
  have _hsqrt_n_pos := Real.sqrt_pos.mpr hn_pos
  have _hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ1
  have hσ_le := raq_mkv_le_rpow_one_add p hσ1
  have h1γ_rpow := raq_mkv_rpow_five_halves h1γ
  have hlam_le := raq_mkv_rpow_three_halves_le hlamMin hlam1
  have hmain_eq : mainRate = _ := raq_mkv_mainRate_eq p hn_pos hτ_pos hT_cast lamMin γ σTilde L
  have hn1γ : 1 ≤ (1 - γ) * n := by
    have h1 : (τ : ℝ) * Real.log T < T * (lamMin * (1 - γ)) :=
      (div_lt_iff₀ (mul_pos hlamMin h1γ)).mp hT_log
    have h2 : (τ : ℝ) * 1 < (τ : ℝ) * (lamMin * (1 - γ) * n) := by
      calc (τ : ℝ) * 1 ≤ (τ : ℝ) * Real.log T := mul_le_mul_of_nonneg_left hlogT_ge1 hτ_pos.le
        _ < (T : ℝ) * (lamMin * (1 - γ)) := h1
        _ = (τ : ℝ) * (lamMin * (1 - γ) * n) := by rw [hT_cast]; ring
    have h3 : (1 : ℝ) ≤ lamMin * (1 - γ) * n := (lt_of_mul_lt_mul_left h2 hτ_pos.le).le
    rw [mul_assoc] at h3
    exact h3.trans (mul_le_of_le_one_left (mul_nonneg h1γ.le hn_pos.le) hlam1)
  have hsq1 : 1 ≤ Real.sqrt n * Real.sqrt (1 - γ) := by
    have h1 := Real.sqrt_le_sqrt hn1γ; rw [Real.sqrt_one, Real.sqrt_mul h1γ.le] at h1; linarith
  have h1γ_cube : (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt n ≤ (1 - γ) ^ 3 * n := by
    rw [h1γ_rpow]
    calc (1 - γ) ^ 2 * Real.sqrt (1 - γ) * Real.sqrt n
        ≤ (1 - γ) ^ 2 * Real.sqrt (1 - γ) * Real.sqrt n * (Real.sqrt n * Real.sqrt (1 - γ)) :=
          le_mul_of_one_le_right (by positivity) hsq1
      _ = (1 - γ) ^ 2 * Real.sqrt (1 - γ) ^ 2 * Real.sqrt n ^ 2 := by ring
      _ = (1 - γ) ^ 3 * n := by rw [Real.sq_sqrt h1γ.le, Real.sq_sqrt hn_pos.le]; ring
  have hfrac : Real.log T / (lamMin * (1 - γ) ^ 3 * n) ≤
      Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt n) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      ((by ring : lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt n =
        lamMin ^ (3 / 2 : ℝ) * ((1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt n)).trans_le
        ((mul_le_mul hlam_le h1γ_cube (by positivity) hlamMin.le).trans_eq (by ring)))
  have hσ_ge : (1 : ℝ) ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) := hσ1.trans hσ_le
  have hsqrtL1 : 1 ≤ Real.sqrt L := (Real.sqrt_le_sqrt hL_ge1).trans' (by simp)
  have hp3_ge1 : 1 ≤ Real.sqrt ((p : ℝ) + 3) :=
    (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ p + 3)).trans'
      (by simp)
  have h2 : ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ) ≤ 2 * C * mainRate :=
    calc ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ)
        = (3 / 2 : ℝ) * C * (Real.log T / (lamMin * (1 - γ) ^ 3 * n)) := by
          dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne']
      _ ≤ 2 * C * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) *
            Real.sqrt n)) := mul_le_mul (by linarith) hfrac (by positivity) (by positivity)
      _ ≤ 2 * C * mainRate := by
          rw [show 2 * C * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) *
              Real.sqrt n)) = 2 * C * ((1 / (1 - γ) ^ (5 / 2 : ℝ)) *
              (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * 1) by ring, hmain_eq]
          gcongr
  exact h2.trans ((le_mul_of_one_le_right (by dsimp [mainRate]; positivity) hp3_ge1).trans_eq
    (by ring))

private lemma prob_robustAsyncRAQ_M_explicit_algebra
    {cardSA T n τ Tbar p : ℕ} (hcard : 1 ≤ cardSA) (hn : 5121 ≤ n) (hT : 5121 ≤ T)
    (hτ : 1 ≤ τ) (hT_eq : T = n * τ) (hTbar_lt : Tbar < n)
    {lamMin γ σBar σTilde ε δ δ' δ₁ : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσ1 : 1 ≤ σTilde) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ'_ge : δ / 2 ≤ δ') (hT_log : (τ : ℝ) * Real.log T / (lamMin * (1 - γ)) < T)
    (hlogT_ge1 : 1 ≤ Real.log T) (hlogL_ge1 : 1 ≤ Real.log (cardSA * T / δ))
    (hlog8 : Real.log (8 / δ₁) ≤ 2 * (p + 3) * Real.log (cardSA * T / δ))
    (hburn : (Tbar : ℝ) + 1 ≤
      3416 * (2 * (p + 3)) * (1 / lamMin) * Real.log (cardSA * T / δ))
    {q0diff : ℝ} (hq0 : 0 ≤ q0diff) :
    let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T); let C := trimmedMeanHuberConst
    0 < α ∧ α ≤ 1 ∧
    (1 - α * lamMin * (1 - γ)) ^ n * q0diff +
      (((36 * C * σTilde / (1 - γ)) * Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ')) +
          (3 / 2 : ℝ) * C * α / (1 - γ)) +
        (3 * C * α * σTilde * (Tbar + 1) +
          3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt n +
          2 * α * C * σTilde * Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin)) +
          (C * σBar / lamMin) * Real.sqrt ε)) / (1 - γ) ≤
      (1 / (T : ℝ)) * q0diff + (330 * C * Real.sqrt (p + 3)) *
        (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (τ * Real.log (cardSA * T / δ)) +
      C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) := by
  intro α C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hT_ge32 : (32 : ℝ) ≤ T := (by norm_num : (32 : ℝ) ≤ 5121).trans (by exact_mod_cast hT)
  have hT_cast : (T : ℝ) = (n : ℝ) * (τ : ℝ) := by exact_mod_cast hT_eq
  have h1γ := sub_pos.mpr hγ₁; have h1γ_le : 1 - γ ≤ 1 := by linarith
  have hC0 : 0 ≤ C := by linarith [one_le_trimmedMeanHuberConst]
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ1
  have hcard_ge : (1 : ℝ) ≤ cardSA := Nat.one_le_cast.mpr hcard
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
  let L : ℝ := Real.log (cardSA * T / δ); have hL0 : 0 ≤ L := zero_le_one.trans hlogL_ge1
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
  have hδ_sq : δ ^ 2 ≤ δ := (sq δ).symm ▸ mul_le_of_le_one_right hδ0.le hδ1.le
  have hsqrtL1 : 1 ≤ Real.sqrt L := (Real.sqrt_le_sqrt hlogL_ge1).trans' (by simp)
  have hp3_ge1 : 1 ≤ Real.sqrt ((p : ℝ) + 3) :=
    (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ p + 3)).trans'
      (by simp)
  have hσ_mul : σTilde * σTilde ^ (1 / (2 * p : ℝ)) = σTilde ^ (1 + 1 / (2 * p : ℝ)) := by
    nth_rw 1 [← Real.rpow_one σTilde]; rw [← Real.rpow_add hσ_pos]
  let mainRate : ℝ := (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
    (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (τ * L)
  have hscale (K : ℝ) (hK : 0 ≤ K) : α * σTilde * (K * (Real.sqrt n / Real.sqrt lamMin) *
      Real.sqrt L) / (1 - γ) ≤ K * mainRate := by
    rw [hα_eq]
    exact raq_mkv_scale_le hn_pos hτ_pos hT_cast hlamMin h1γ h1γ_le hσ1 hlogT_ge1 hK
  have hterm_noise1 : ((36 * C * σTilde / (1 - γ)) *
      Real.sqrt (α / lamMin * Real.log (8 * cardSA * n / δ'))) / (1 - γ) ≤
      72 * C * Real.sqrt (p + 3) * mainRate := by
    have h8_le : 8 * (cardSA : ℝ) * n ≤ 8 * (cardSA : ℝ) * T :=
      mul_le_mul_of_nonneg_left hn_le_T (by positivity)
    have hδ2 : 0 < δ / 2 := by positivity
    have hle1 : 8 * (cardSA : ℝ) * n / δ' ≤ 16 * (cardSA : ℝ) * T / δ :=
      (div_le_div₀ (by positivity) h8_le hδ2 hδ'_ge).trans_eq (by ring)
    have harg16 : 16 * (cardSA : ℝ) * T / δ ≤ ((cardSA : ℝ) * T / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (by positivity)]
      have h16 : (16 : ℝ) ≤ (cardSA : ℝ) * T := by linarith
      calc 16 * (cardSA : ℝ) * T * δ ^ 2
          = 16 * ((cardSA : ℝ) * T) * δ ^ 2 := by ring
        _ ≤ ((cardSA : ℝ) * T) * ((cardSA : ℝ) * T) * δ := by gcongr
        _ = ((cardSA : ℝ) * T) ^ 2 * δ := by ring
    have hlog8_2L : Real.log (8 * cardSA * n / δ') ≤ 2 * L :=
      (Real.log_le_log (by positivity) (hle1.trans harg16)).trans_eq
        (by dsimp [L]; rw [Real.log_pow]; push_cast; ring)
    rw [hα_eq]
    exact raq_mkv_noise1_le hn_pos hτ_pos hT_cast hlamMin hlam1 h1γ hσ1 hC0
      hlogT_ge1 hlog8_2L hL0
  have hterm_noise2 :
      ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ) ≤ 2 * C * Real.sqrt (p + 3) * mainRate := by
    rw [hα_eq]
    exact raq_mkv_noise2_le hn_pos hτ_pos hT_cast hlamMin hlam1 h1γ hσ1 hC0 hT_log
      hlogT_ge1 hlogL_ge1
  have hterm_burn : (3 * C * α * σTilde * (Tbar + 1)) / (1 - γ) ≤
      249 * C * Real.sqrt (p + 3) * mainRate := by
    have hburn_le_n : (Tbar : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hTbar_lt
    have hsq : ((Tbar : ℝ) + 1) ^ 2 ≤ (83 : ℝ) ^ 2 * (p + 3) * (n / lamMin * L) := by
      have hpL : (0 : ℝ) ≤ (p + 3) * (n / lamMin * L) := by positivity
      calc ((Tbar : ℝ) + 1) ^ 2 = ((Tbar : ℝ) + 1) * ((Tbar : ℝ) + 1) := sq _
        _ ≤ n * (3416 * (2 * (p + 3)) * (1 / lamMin) * L) :=
            mul_le_mul hburn_le_n hburn (by positivity) (by positivity)
        _ = 6832 * ((p + 3) * (n / lamMin * L)) := by ring
        _ ≤ (83 : ℝ) ^ 2 * ((p + 3) * (n / lamMin * L)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpL
        _ = (83 : ℝ) ^ 2 * (p + 3) * (n / lamMin * L) := by ring
    have hburn_sqrt : (Tbar : ℝ) + 1 ≤
        83 * Real.sqrt (p + 3) * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hn_pos.le, Real.sq_sqrt hlamMin.le, Real.sq_sqrt hL0]; ring))
    exact ((by ring : (3 * C * α * σTilde * (Tbar + 1)) / (1 - γ) =
      (3 * C) * (α * σTilde * (Tbar + 1) / (1 - γ))) ▸ (mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hburn_sqrt (by positivity))
          h1γ.le).trans (hscale (83 * Real.sqrt (p + 3)) (by positivity)))
        (by positivity))).trans_eq (by ring)
  have hterm_cross : (3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt n) / (1 - γ) ≤
      3 * C * Real.sqrt (p + 3) * mainRate := by
    have hsqrt_n_pos := Real.sqrt_pos.mpr hn_pos
    have hn_div : Real.sqrt n / n = 1 / Real.sqrt n := by
      rw [div_eq_div_iff hn_pos.ne' hsqrt_n_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
    have h1γ_rpow := raq_mkv_rpow_five_halves h1γ
    have hlam_le := raq_mkv_rpow_three_halves_le hlamMin hlam1
    have h1γ_le_rpow : (1 - γ) ^ (5 / 2 : ℝ) ≤ (1 - γ) ^ 2 :=
      h1γ_rpow ▸ mul_le_of_le_one_right (sq_nonneg _) (by simpa using Real.sqrt_le_sqrt h1γ_le)
    have hmain_eq : mainRate = (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt n)) * Real.sqrt L :=
      raq_mkv_mainRate_eq p hn_pos hτ_pos hT_cast lamMin γ σTilde L
    have heq : (3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt n) / (1 - γ) =
        3 * C * ((σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ 2) *
          (Real.log T / (lamMin * Real.sqrt n)) * 1) := by
      rw [hα_eq]
      calc (3 * C * (Real.log T / (lamMin * (1 - γ) * n)) * σTilde *
            σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt n) / (1 - γ)
          = 3 * C * (((σTilde * σTilde ^ (1 / (2 * p : ℝ))) / (1 - γ) ^ 2) *
              (Real.log T / lamMin * (Real.sqrt n / n)) * 1) := by
            field_simp [hlamMin.ne', h1γ.ne', hn_pos.ne']
        _ = _ := by rw [hσ_mul, hn_div]; ring
    have h1 : (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ 2) *
        (Real.log T / (lamMin * Real.sqrt n)) * 1 ≤ mainRate := by rw [hmain_eq]; gcongr
    exact (heq ▸ mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      ((le_mul_of_one_le_right (by dsimp [mainRate]; positivity) hp3_ge1).trans_eq (by ring))
  have hterm_adv :
      (2 * α * C * σTilde * Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin))) / (1 - γ) ≤
      4 * C * Real.sqrt (p + 3) * mainRate := by
    have hdiv : 4 * (n : ℝ) * Real.log (8 / δ₁) / (3 * lamMin) ≤ 4 * (p + 3) * (n / lamMin) * L :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog8 (by positivity))
        (by positivity)).trans ((by ring : 4 * (n : ℝ) * (2 * (p + 3) * L) / (3 * lamMin) =
          (8 / 3 : ℝ) * (p + 3) * (n / lamMin) * L).trans_le (by gcongr; norm_num))
    have hsq_adv : Real.sqrt (4 * n * Real.log (8 / δ₁) / (3 * lamMin)) ≤
        (2 * Real.sqrt (p + 3)) * (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hdiv.trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hn_pos.le, Real.sq_sqrt hlamMin.le, Real.sq_sqrt hL0]; ring)⟩
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_adv (by positivity))
      h1γ.le).trans_eq (by ring) : _ ≤ (2 * C) * (α * σTilde * ((2 * Real.sqrt (p + 3)) *
        (Real.sqrt n / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ))).trans
      ((mul_le_mul_of_nonneg_left (hscale (2 * Real.sqrt (p + 3)) (by positivity))
        (by positivity)).trans_eq (by ring))
  refine ⟨hα_pos, hα_le1, ?_⟩; simp only [add_div]
  rw [show (C * σBar / lamMin) * Real.sqrt ε / (1 - γ) =
    C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) from by field_simp [hlamMin.ne', h1γ.ne']]
  exact (add_le_add (mul_le_mul_of_nonneg_right hcontr_pow hq0) (add_le_add
    (add_le_add hterm_noise1 hterm_noise2) (add_le_add (add_le_add (add_le_add hterm_burn
      hterm_cross) hterm_adv) le_rfl))).trans_eq (by dsimp [mainRate]; ring)

end RobustAsyncRAQM

/-! ### 2. Finite-Time Convergence of `Robust Async-RAQ-M` (`Theorem 6`, Part 2) -/

section MainTheoremRAQM

/-- Explicit-constant finite-time convergence theorem for `Robust Async-RAQ-M` (`Theorem 6`,
`\label{thm:Mkv}` part 2, `icml2026_final-v2.tex:378-395`,
`1473-1620`; `Algorithm 3` `\label{algo:algo_Markov}` with `\label{eqn:Gt_mod_markovian}`, and the
tighter $\bar{\sigma}\sqrt{\varepsilon}$ bias from `eqn:mainbnd_Mkv` L385 rather than
$\tilde{\sigma}\sqrt{\varepsilon}$ in `eqn:mainbnd_iid` L1578) with block size
$\tau = \mathrm{augBlockLen}(P, \mu, T, \delta)$, step size
$\alpha = \frac{\tau \log T}{\lambda_{\min}(1 - \gamma)T}$, and
$\delta_1 = \frac{\delta^2}{512 |S|^2 |A|^2 T^{2p + 3}}$. -/
theorem prob_robustAsyncRAQ_M_explicit
    {S : Type u} {A : Type v} {Ω : Type w}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic)
    (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    (hσ_ge1 : 1 ≤ max Rbar σBar)
    {T p : ℕ} (hp : 1 ≤ p) {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 144) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ_dvd : augBlockLen P μ hIrr T δ ∣ T)
    (hTbar_lt : augBlockLen P μ hIrr T δ *
      guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε
        (δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          (T : ℝ) ^ (2 * p + 3))) < T)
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
    let τ := augBlockLen P μ hIrr T δ
    let δ₁ := δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
      (T : ℝ) ^ (2 * p + 3))
    let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
    let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
    let Gtilde := agnosticMarkovThreshold τ Tbar p lamMin ε δ₁
    let tr : ℕ → Ω → S × A := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
    let sNext : ℕ → Ω → S := fun t ω ↦ (Z t ω).val.2.2
    let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward Gtilde
        (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
      (330 * trimmedMeanHuberConst * Real.sqrt (p + 3)) *
        (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) +
      trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro σTilde lamMin τ δ₁ Tbar α Gtilde tr sNext Q Qstar
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTbar_lt
  have hτ_pos : 0 < τ := augBlockLen_pos P μ hIrr T δ
  let n : ℕ := T / τ
  have hT_eq : T = n * τ := (Nat.div_mul_cancel hτ_dvd).symm
  have hn_pos : 0 < n := Nat.div_pos (Nat.le_of_dvd hT_pos hτ_dvd) hτ_pos
  have hTbar_lt_n : Tbar < n :=
    Nat.lt_of_mul_lt_mul_left (hTbar_lt.trans_eq (hT_eq.trans (mul_comm n τ)))
  have hn_le_T : n ≤ T := Nat.div_le_self T τ
  have hlam1 := minVisitProb_le_one P μ hIrr; have h1γ := sub_pos.mpr hγ₁
  have hC1 := one_le_trimmedMeanHuberConst; have _hC0 : 0 ≤ trimmedMeanHuberConst := by linarith
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ_ge1
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le4 : δ₁ ≤ 1 / 4 := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := 2) (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card S))
      (one_le_pow₀ (n := 2) (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card A)))
      (one_le_pow₀ (n := 2 * p + 3) (Nat.one_le_cast.mpr hT_pos))
    dsimp [δ₁]; exact div_le_div₀ zero_le_one (by nlinarith) (by norm_num) (by linarith)
  have hTbar_5120 : 5120 ≤ Tbar :=
    guardedBurnInTime_ge_5120 hlamMin hlam1 hε0 hε1 hδ₁_pos hδ₁_le4
  have hn_5121 : 5121 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt hTbar_5120 hTbar_lt_n)
  have hT_5121 : 5121 ≤ T := hn_5121.trans (hT_eq ▸ Nat.le_mul_of_pos_right n hτ_pos)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (exp_one_le_four_mkv_raq.trans (by exact_mod_cast (by omega : 4 ≤ T)))
  have ⟨hlogL_ge1, hlog8_le, hburn⟩ := agnostic_guardedBurnInTime_add_one_le_M
    (Fintype.card_pos (α := S)) (Fintype.card_pos (α := A)) hT_5121 hp hlamMin hlam1 hε1 hδ0 hδ1
    rfl
  rw [← Fintype.card_prod] at hlogL_ge1 hlog8_le hburn
  let δ' : ℝ := if augMixingTime P μ hIrr = 0 then δ else δ / 2
  have hδ'_ge : δ / 2 ≤ δ' := by dsimp [δ']; split_ifs <;> linarith
  have hδ'_le : δ' ≤ δ := by dsimp [δ']; split_ifs <;> linarith
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ1
  have hδ₁_le' : δ₁ ≤ δ' ^ 2 / (128 * (Fintype.card S : ℝ) ^ 2 *
      (Fintype.card A : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3)) := by
    have hnum : δ ^ 2 / 4 ≤ δ' ^ 2 := by
      calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
        _ ≤ δ' ^ 2 := pow_le_pow_left₀ (by positivity) hδ'_ge 2
    calc δ₁ = (δ ^ 2 / 4) / (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          (T : ℝ) ^ (2 * p + 3)) := by dsimp [δ₁]; ring
      _ ≤ δ' ^ 2 / (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          (T : ℝ) ^ (2 * p + 3)) := div_le_div_of_nonneg_right hnum (by positivity)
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
  have halg := fun q (hq : 0 ≤ q) ↦ prob_robustAsyncRAQ_M_explicit_algebra
    Fintype.card_pos hn_5121 hT_5121 hτ_pos hT_eq hTbar_lt_n hlamMin hlam1 hγ₀ hγ₁ hσ_ge1
    hδ0 hδ1 hδ'_ge (σBar := σBar) (ε := ε) (δ₁ := δ₁) hT_log hlogT_ge1 hlogL_ge1 hlog8_le hburn
    (q0diff := q) hq
  have halg0 := halg 0 le_rfl
  by_cases hσT : σTilde ≤ (T : ℝ) ^ p
  · have hB₀ : 0 ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) := by positivity
    let G : ℕ → ℝ := fun m ↦ Gtilde (m * τ)
    let cTail := (330 * trimmedMeanHuberConst * Real.sqrt (p + 3)) *
      (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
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
      have hgen := prob_robustAsyncRAQ_M_iid_of_alpha hIrr hlamMin hσBar hR_bd hn_pos hτ_pos
        hT_eq hp hσ_ge1 hσT halg0.1 halg0.2.1 hγ₀ hγ₁ hε0 hδ'_pos hδ'_lt hδ₁_pos hδ₁_le'
        hburn_n hguard hQ₀' hQ₀'_bd htr' hsNext' hy' hIndep_step hlaw_step hy_eq'
        hIndep_clean' hident' hL2' hmean' hvar' hcorr' hIndep_corr' hcorr_prob' hIndep_traj'
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hgen
      intro ω' hω' hle
      refine hω' (hle.trans ?_)
      dsimp only [cTail, Qstar, σTilde, lamMin]
      exact ((halg _ (norm_nonneg (Q₀' ω' - optQValue P R hγ₀ hγ₁))).2.2).trans_eq
        (add_assoc _ _ _)
    have hQ_sub : ∀ ω, subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
        (fun m ↦ thresholdedReward (fun j ↦ G (j / τ))
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
        (Q₀ ω) T = Q T ω := fun ω ↦
      subsampledAsyncQIter_thresholdedReward_div_mul α γ τ _ _ Gtilde _ (Q₀ ω) T
    dsimp only [Q, Qstar, tr, sNext, G, Gtilde, α, Tbar, δ₁, τ, lamMin, σTilde] at hQ_sub hred ⊢
    simp_rw [hQ_sub] at hred
    dsimp only [cTail] at hred
    simp only [← add_assoc] at hred
    refine hred.trans_eq ?_
    dsimp only [δ']; split_ifs <;> ring
  · have hTp_lt : (T : ℝ) ^ p < σTilde := not_le.mp hσT
    have hQstar : ‖Qstar‖ ≤ trimmedMeanHuberConst * σTilde / (1 - γ) :=
      (norm_optQValue_le P R hγ₀ hγ₁ fun s a ↦ (hR_bd s a).trans (le_max_left _ _)).trans
        (by gcongr; exact le_mul_of_one_le_left hσ_pos.le hC1)
    have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * σTilde := by positivity
    have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ_pos.ne'
    have hdet_r : ∀ ω (m : ℕ), m < n →
        |thresholdedReward Gtilde
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) (m * τ)| ≤
          3 * trimmedMeanHuberConst * σTilde := fun ω m hm ↦ by
      refine (abs_thresholdedReward_le
        (agnosticMarkovThreshold_nonneg τ Tbar p lamMin ε δ₁ (m * τ))).trans ?_
      by_cases hmbar : m ≤ Tbar
      · have hle : m * τ ≤ τ * Tbar := by
          rw [Nat.mul_comm τ Tbar]; exact Nat.mul_le_mul_right τ hmbar
        rw [agnosticMarkovThreshold_of_le p lamMin ε δ₁ hle]; exact hB0
      · have hmT_le : ((m * τ : ℕ) : ℝ) ^ p ≤ σTilde :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast (hT_eq ▸ Nat.mul_le_mul_right τ hm.le : m * τ ≤ T)) p).trans
            hTp_lt.le
        have hfrac : 4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * ((m * τ : ℕ) : ℝ)) =
            4 * Real.log (8 / δ₁) / (3 * lamMin * m) := by
          push_cast
          rw [show 4 * (τ : ℝ) * Real.log (8 / δ₁) = 4 * Real.log (8 / δ₁) * τ by ring,
            show 3 * lamMin * ((m : ℝ) * τ) = (3 * lamMin * m) * τ by ring,
            mul_div_mul_right _ _ hτ_ne]
        exact (agnosticMarkovThreshold_le_of_guard (by linarith : ε < 1 / 2)
          (hfrac ▸ (log_ratio_le_of_guard_raq hε0 hlamMin hδ₁_pos
            (hδ₁_le4.trans_lt (by norm_num)) hguard (not_le.mp hmbar)).trans
            (by norm_num : (1 / 1280 : ℝ) ≤ 1))).trans (by gcongr)
    have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hτ_real_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ_pos
    have hsqrt_n_pos := Real.sqrt_pos.mpr hn_real_pos
    have hsqrt_τ_pos := Real.sqrt_pos.mpr hτ_real_pos
    have hsqrtT_lt : Real.sqrt T < σTilde ^ (1 / (2 * p : ℝ)) :=
      (show Real.sqrt T = ((T : ℝ) ^ p) ^ (1 / (2 * p : ℝ)) by
        rw [← Real.rpow_natCast (T : ℝ) p, ← Real.rpow_mul hT_real_pos.le, Real.sqrt_eq_rpow]
        congr 1; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (p : ℝ) ≠ 0)]) ▸
        Real.rpow_lt_rpow (by positivity) hTp_lt (by positivity)
    have hsqrtn_le : Real.sqrt n ≤ σTilde ^ (1 / (2 * p : ℝ)) :=
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_le_T)).trans hsqrtT_lt.le
    have hT_cast : (T : ℝ) = (n : ℝ) * (τ : ℝ) := by exact_mod_cast hT_eq
    have hsqrtT_eq : Real.sqrt T = Real.sqrt n * Real.sqrt τ := by
      rw [hT_cast, Real.sqrt_mul hn_real_pos.le]
    have hσ_rate : σTilde ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T) := by
      have h1 : σTilde ≤ σTilde * (σTilde ^ (1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T)) := by
        refine le_mul_of_one_le_right hσ_pos.le ?_
        calc (1 : ℝ) = Real.sqrt n * (Real.sqrt τ / Real.sqrt T) := by
              rw [hsqrtT_eq]; field_simp [hsqrt_n_pos.ne', hsqrt_τ_pos.ne']
          _ ≤ σTilde ^ (1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T) :=
              mul_le_mul_of_nonneg_right hsqrtn_le (by positivity)
      exact h1.trans_eq (by rw [Real.rpow_add hσ_pos, Real.rpow_one]; ring)
    have h1γ_le : (1 - γ) ^ (5 / 2 : ℝ) ≤ 1 - γ := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_one]
      exact mul_le_of_le_one_right h1γ.le (Real.rpow_le_one h1γ.le (by linarith) (by norm_num))
    have hp3 : 1 ≤ Real.sqrt ((p : ℝ) + 3) :=
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ p + 3)).trans'
        (by simp)
    have hL1 : 1 ≤ Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) :=
      (Real.sqrt_le_sqrt hlogL_ge1).trans' (by simp)
    have hlam_r := Real.rpow_le_one hlamMin.le hlam1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h1 : σTilde / (1 - γ) ≤ (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) := by
      have h2 : σTilde / (1 - γ) ≤
          (σTilde ^ (1 + 1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T)) / (1 - γ) ^ (5 / 2 : ℝ) :=
        div_le_div₀ (by positivity) hσ_rate (by positivity) h1γ_le
      have h3 : (1 : ℝ) ≤ (Real.log T / lamMin ^ (3 / 2 : ℝ)) *
          Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) :=
        one_le_mul_of_one_le_of_one_le
          ((one_le_div (Real.rpow_pos_of_pos hlamMin _)).mpr (hlam_r.trans hlogT_ge1)) hL1
      refine h2.trans ?_
      rw [Real.sqrt_mul hτ_real_pos.le]
      calc (σTilde ^ (1 + 1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T)) /
            (1 - γ) ^ (5 / 2 : ℝ)
          = (σTilde ^ (1 + 1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T)) /
              (1 - γ) ^ (5 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (σTilde ^ (1 + 1 / (2 * p : ℝ)) * (Real.sqrt τ / Real.sqrt T)) /
              (1 - γ) ^ (5 / 2 : ℝ) * ((Real.log T / lamMin ^ (3 / 2 : ℝ)) *
              Real.sqrt (Real.log (Fintype.card (S × A) * T / δ))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
              (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
              (Real.sqrt τ * Real.sqrt (Real.log (Fintype.card (S × A) * T / δ))) := by ring
    have hrhs_ge : 4 * trimmedMeanHuberConst * σTilde / (1 - γ) ≤
        (330 * trimmedMeanHuberConst * Real.sqrt (p + 3)) *
          (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) :=
      ((mul_le_mul ((by linarith : 4 * trimmedMeanHuberConst ≤ 330 * trimmedMeanHuberConst).trans
          (le_mul_of_one_le_right (by positivity) hp3)) h1 (by positivity) (by positivity)).trans_eq
          (by ring)).trans_eq' (by ring)
    refine ((measureReal_mono (s₁ := _) (s₂ := ∅) ?_ (measure_ne_top Pmeas _)).trans_eq
      measureReal_empty).trans hδ0.le
    intro ω hω; apply hω
    have hQ_eq : Q T ω = asyncQIter α γ (fun m ↦ tr (m * τ) ω) (fun m ↦ sNext (m * τ) ω)
        (fun m ↦ thresholdedReward Gtilde
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) (m * τ))
        (Q₀ ω) n := by
      dsimp only [Q]; rw [hT_eq]
      exact subsampledAsyncQIter_mul_eq_asyncQIter α γ hτ_pos _ _ _ (Q₀ ω) n
    have hQT : ‖Q T ω‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) :=
      hQ_eq ▸ norm_asyncQIter_le_of_norm_init_le halg0.1.le halg0.2.1 hγ₀ hγ₁ hB0
        _ _ _ (hQ₀_bd ω) n (hdet_r ω)
    have hdiff : ‖Q T ω - Qstar‖ ≤ 4 * trimmedMeanHuberConst * σTilde / (1 - γ) :=
      (norm_sub_le (Q T ω) Qstar).trans ((add_le_add hQT hQstar).trans_eq (by ring))
    linarith [show 0 ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ by positivity,
      show 0 ≤ trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) by positivity]

/-- Universal-constant asymptotic finite-time convergence theorem for `Robust Async-RAQ-M`
(`Theorem 6` part 2,
`icml2026_final-v2.tex:378-395`, `1473-1620`), matching the $\bar{\sigma}\sqrt{\varepsilon}$ bias
term in `eqn:mainbnd_Mkv` (L385; `eqn:mainbnd_iid` L1578 prints
$\tilde{\sigma}\sqrt{\varepsilon}$). -/
theorem prob_robustAsyncRAQ_M :
    ∀ (p : ℕ), 1 ≤ p → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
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
        0 < minVisitProb P μ hIrr → 0 ≤ σBar → (∀ s a, |R s a| ≤ Rbar) → 1 ≤ max Rbar σBar →
        0 ≤ ε → ε ≤ 1 / 144 → 0 < δ → δ < 1 → augBlockLen P μ hIrr T δ ∣ T →
        augBlockLen P μ hIrr T δ *
          guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε
            (δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
              (T : ℝ) ^ (2 * p + 3))) < T →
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
        let τ := augBlockLen P μ hIrr T δ
        let δ₁ := δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          (T : ℝ) ^ (2 * p + 3))
        let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
        let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
        let Gtilde := agnosticMarkovThreshold τ Tbar p lamMin ε δ₁
        let tr : ℕ → Ω → S × A := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
        let sNext : ℕ → Ω → S := fun t ω ↦ (Z t ω).val.2.2
        let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
          (fun m ↦ thresholdedReward Gtilde
            (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
          (Q₀ ω) k
        let Qstar := optQValue P R hγ₀ hγ₁
        Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
          C₁ * (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
            (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
            Real.sqrt (τ * Real.log (Fintype.card (S × A) * T / δ)) +
          C₂ * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro p hp
  have hC := one_le_trimmedMeanHuberConst
  refine ⟨330 * trimmedMeanHuberConst * Real.sqrt (p + 3), trimmedMeanHuberConst, by positivity,
    by linarith, ?_⟩
  intro S A Ω _ _ _ _ _ _ _ _ _ _ _ Pmeas _ P μ hIrr hAp R Rbar σBar T γ ε δ hγ₀ hγ₁ Z y advR
    advSeed cleanR corr Q₀ hlamMin hσBar hR_bd hσ_ge1 hε0 hε1 hδ0 hδ1 hτ_dvd hTbar_lt hT_log hZ
    ⟨advFn, hadvFn, hadvR⟩ hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hadvSeed_meas hy_eq hIndep_sub_U
  exact prob_robustAsyncRAQ_M_explicit hIrr hAp hlamMin hσBar hR_bd hσ_ge1 hp hγ₀ hγ₁ hε0 hε1 hδ0
    hδ1 hτ_dvd hTbar_lt hT_log Z hZ advFn hadvFn hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident
    hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hadvSeed_meas hy_eq hadvR hIndep_sub_U

end MainTheoremRAQM

/-! ### 3. Joint Stationary Markovian Non-Vacuity Witness (`Robust Async-RAQ-M`) -/

section NonVacuityRAQM

private lemma indepFun_prod_fst_snd_raq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ ω.1) (fun ω : Ω₁ × Ω₂ ↦ ω.2) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
  rw [show (fun ω : Ω₁ × Ω₂ ↦ ω.1) ⁻¹' A ∩ (fun ω : Ω₁ × Ω₂ ↦ ω.2) ⁻¹' B = A ×ˢ B from rfl,
    show (fun ω : Ω₁ × Ω₂ ↦ ω.1) ⁻¹' A = A ×ˢ Set.univ from by ext ⟨x, y⟩; simp,
    show (fun ω : Ω₁ × Ω₂ ↦ ω.2) ⁻¹' B = Set.univ ×ˢ B from by ext ⟨x, y⟩; simp]
  simp [Measure.prod_prod]

private lemma iIndepFun_prod_snd_raq {Ω₁ S₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace S₂]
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

/-- Concrete joint stationary Markovian non-vacuity witness instantiating `prob_robustAsyncRAQ_M`
on `exists_witness_mdp_mixing_le_two` with `p = 2`, `τ ∈ {32, 64}`, horizon `T = 2^30`, stationary
`markovChainLaw` trajectory, Rademacher reward noise, and `ε = 1 / 200` Bernoulli corruption. -/
theorem nonVacuity_prob_robustAsyncRAQ_M :
    ∃ (C₁ C₂ : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (P : Fin 2 → Fin 2 → PMF (Fin 2))
      (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
      (Z : ℕ → Ω → AugState P μ)
      (y advR advSeed : ℕ → Ω → ℝ) (cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ)
      (corr : ℕ → Ω → Bool) (Q₀ : Ω → Fin 2 × Fin 2 → ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ (behaviorStateMatrix P μ).IsAperiodic ∧
      let p : ℕ := 2; let T : ℕ := 2 ^ 30; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200
      let δ : ℝ := 1 / 2; let lamMin := minVisitProb P μ hIrr
      let τ := augBlockLen P μ hIrr T δ; let n : ℕ := T / τ
      let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
      let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
      let α := (τ : ℝ) * Real.log T / (lamMin * (1 - γ) * T)
      let Gtilde := agnosticMarkovThreshold τ Tbar p lamMin ε δ₁
      let tr : ℕ → Ω → Fin 2 × Fin 2 := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
      let sNext : ℕ → Ω → Fin 2 := fun t ω ↦ (Z t ω).val.2.2
      let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
        (fun m ↦ thresholdedReward Gtilde
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
        (Q₀ ω) k
      let Qstar := optQValue P R (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ < 1)
      0 < lamMin ∧ (∀ s a, |R s a| ≤ (1 : ℝ)) ∧ (1 : ℝ) ≤ max (1 : ℝ) 1 ∧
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
        C₁ * ((1 : ℝ) ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (τ * Real.log (Fintype.card (Fin 2 × Fin 2) * T / δ)) +
        C₂ * ((1 : ℝ) * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMain⟩ := prob_robustAsyncRAQ_M 2 (by norm_num)
  obtain ⟨P, μ, R, hIrr, hAp, hR, hmin, hmix_lo, hmix_hi⟩ := exists_witness_mdp_mixing_le_two
  let p : ℕ := 2; let T : ℕ := 2 ^ 30; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200
  let δ : ℝ := 1 / 2; let lamMin := minVisitProb P μ hIrr
  let τ := augBlockLen P μ hIrr T δ
  let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
    (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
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
      ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) < 2432005 := by
    have : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by norm_num [δ₁, δ, T, p])
    dsimp [lamMin]; rw [hmin]
    have h1 : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) ≤
        320 * 228 / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) := by
      gcongr; exact hlog_pow _ 228 (by norm_num [δ₁, δ, T, p]) (by norm_num [δ₁, δ, T, p])
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).trans
      (by norm_num [ε, T] at h1 ⊢; linarith : _ < (2432005 : ℝ))
  have hceil2 : burnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin δ₁ < 2432005 := by
    rw [burnInTime_def]; dsimp [lamMin]; rw [hmin]
    have hcard4 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    have hlog0 : 0 ≤ Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) := by
      rw [hcard4]; exact Real.log_nonneg (by norm_num [δ₁, δ, T, p])
    have harg_le : 8 * (4 : ℝ) * T / δ₁ = (2 : ℝ) ^ 260 := by
      dsimp only [δ₁, δ, T, p]; rw [Fintype.card_fin]
      calc 8 * (4 : ℝ) * (2 ^ 30 : ℕ) /
            ((1 / 2 : ℝ) ^ 2 /
              (512 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * ((2 ^ 30 : ℕ) : ℝ) ^ (2 * 2 + 3)))
          = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 30 * (2 : ℝ) ^ 15 * ((2 : ℝ) ^ 30) ^ 7 := by
            push_cast; ring
        _ = (2 : ℝ) ^ (5 + 30 + 15 + 30 * 7) := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        _ = (2 : ℝ) ^ 260 := by
            rw [show 5 + 30 + 15 + 30 * 7 = 260 by norm_num]
    have h1 : (104 / (3 * (1 / 4 : ℝ))) * Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T /
        δ₁) ≤ (104 / (3 * (1 / 4 : ℝ))) * 260 := by
      gcongr; rw [hcard4]
      exact hlog_pow _ 260 (by positivity) harg_le.le
    exact_mod_cast (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog0)).trans
      (by norm_num [T] at h1 ⊢; linarith : _ < (2432005 : ℝ))
  have hTbar_lt : τ * Tbar < T := by
    have hlt : Tbar < 2432005 := by
      dsimp [Tbar]; rw [guardedBurnInTime_def]; exact max_lt hceil2 hceil1
    have h64 : τ * Tbar ≤ 64 * 2432005 := Nat.mul_le_mul (by omega) hlt.le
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
  have hpi2 : iIndepFun (fun (k : Fin n) (ω : Ω) ↦ ω.2 k) Pmeas := iIndepFun_prod_snd_raq P₁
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
    exact (indepFun_prod_fst_snd_raq P₁ P₂).comp (measurable_subsampledPath τ n) hg_U
  have hbound := hMain hIrr hAp (R := R) (Rbar := 1) (σBar := 1) (T := T) (γ := γ) (ε := ε)
    (δ := δ) (by norm_num [γ]) (by norm_num [γ]) Z (y := y) (advR := advR) (advSeed := advSeed)
    (cleanR := cleanR) (corr := corr) (Q₀ := Q₀) hlam_pos (by norm_num) hR (by norm_num)
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) hτ_dvd hTbar_lt hT_log
    hZ hadv hQ₀_meas hQ₀_bd hclean_meas hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr
    hcorr_prob hadvSeed_meas hy_eq hIndep_sub_U
  rw [show max (1 : ℝ) 1 = 1 from max_self 1] at hbound
  exact ⟨C₁, C₂, Ω, inferInstance, Pmeas, hprob_Pmeas, P, μ, R, hIrr, Z, y, advR, advSeed,
    cleanR, corr, Q₀, hC₁, hC₂, hAp, hlam_pos, hR, by norm_num, hτ_dvd, hTbar_lt, hT_log, hα₀,
    hα₁, hZ, hadv, hQ₀_meas, hQ₀_bd, hclean_meas, hIndep_clean, hident, hL2, hmean, hvar,
    hcorr_meas, hIndep_corr, hcorr_prob, hadvSeed_meas, hy_eq, hIndep_sub_U, hbound⟩

end NonVacuityRAQM

end Papers.arxiv_2509_08933

end
end
