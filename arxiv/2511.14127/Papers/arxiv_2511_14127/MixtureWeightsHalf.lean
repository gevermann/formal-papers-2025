module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Kolmogorov
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.MixtureWeights
import Papers.arxiv_2511_14127.MixtureWeightsHelper
import Papers.arxiv_2511_14127.Prelim

/-!
# Half-Bias Mixture Weight Convergence (Lemma 3.12 at `γ = 1 / 2`)

Formalizes the `γ = 1 / 2` regime of Lemma 3.12 (`lem:close_to_bin_weights_mixture`) in both the
2-wise form (`lem_close_to_bin_weights_half`, `char.tex:797-800`) and the upgraded `k`-wise form
(`lem_close_to_bin_weights_half_kwise`) giving `O_d(ε + k ^ (-1/5))` when `A ≥ k ≥ 16`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

private lemma half_final_combine {k : ℕ} (hk_ge2 : (2 : ℝ) ≤ (k : ℝ))
    {C_k C_cont C_half S_rad ε : ℝ} (hCk_pos : 0 < C_k) (hS_pos : 0 < S_rad) (hS_lt1 : S_rad < 1)
    (hC_pos : 0 < C_cont) (hε0 : 0 < ε) (hCh1 : 32 ≤ C_half)
    (hCh2 : 4 * (2 * max C_cont 256 + 3) * (162 * Real.sqrt C_k + 80 * C_k + 10) ≤ C_half) :
    let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
    let E_kol : ℝ := C_k * S_rad
    12 * ε + 3 * δ_t + 2 * (2 * E_kol) +
      (2 * max C_cont 256 + 3) *
        (54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol)) ≤
      C_half * (ε + δ_t + Real.log (k : ℝ) * Real.sqrt S_rad) := by
  intro δ_t E_kol
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith only [hk_ge2])
  have hE2_pos : 0 < 2 * E_kol := by simp only [E_kol]; positivity
  have hδt0 : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
  have hlog_δt_le : Real.log (2 / δ_t) ≤ 2 * Real.log (k : ℝ) := by
    have h2k : 2 / δ_t ≤ (k : ℝ) ^ (2 : ℝ) := by
      simp only [δ_t, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ)),
        neg_neg]
      have h1 : (2 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) := by
        have hk1 : (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by simpa using hk_ge2
        exact hk1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge2]) (by norm_num))
      calc
        2 * (k : ℝ) ^ (1 / 5 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) * (k : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (k : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have := Real.log_le_log (by positivity) h2k
    rwa [Real.log_rpow (by positivity)] at this
  have hlogk_lb : 1 / 2 ≤ Real.log (k : ℝ) := by
    linarith [Real.log_le_log (by norm_num) hk_ge2, Real.log_two_gt_d9]
  have hsqrt_prod : Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t)) ≤
      3 * Real.sqrt C_k * (Real.log (k : ℝ) * Real.sqrt S_rad) := by
    rw [← Real.sqrt_mul hE2_pos.le]
    have h1 : 2 * E_kol * Real.log (2 / δ_t) ≤ (9 * C_k) * (Real.log (k : ℝ) ^ 2 * S_rad) := by
      have hle := mul_le_mul_of_nonneg_left hlog_δt_le hE2_pos.le
      have hlk1 : Real.log (k : ℝ) ≤ 2 * Real.log (k : ℝ) ^ 2 := by nlinarith only [hlogk_lb]
      simp only [E_kol] at hle ⊢
      have h2 : 2 * (C_k * S_rad) * (2 * Real.log (k : ℝ)) =
          4 * C_k * S_rad * Real.log (k : ℝ) := by ring
      rw [h2] at hle
      have hmul := mul_le_mul_of_nonneg_left hlk1 (by positivity : (0 : ℝ) ≤ 4 * C_k * S_rad)
      have h3 : 4 * C_k * S_rad * (2 * Real.log (k : ℝ) ^ 2) =
          8 * (C_k * (Real.log (k : ℝ) ^ 2 * S_rad)) := by ring
      have h4 : (9 * C_k) * (Real.log (k : ℝ) ^ 2 * S_rad) =
          9 * (C_k * (Real.log (k : ℝ) ^ 2 * S_rad)) := by ring
      have hnn : 0 ≤ C_k * (Real.log (k : ℝ) ^ 2 * S_rad) := by positivity
      linarith only [hle, hmul, h3, h4, hnn]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 9 * C_k), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hlogk_pos.le, Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hE_le : 2 * E_kol ≤ 4 * C_k * (Real.log (k : ℝ) * Real.sqrt S_rad) := by
    have hS_le_sqrt : S_rad ≤ Real.sqrt S_rad := by
      rw [Real.le_sqrt hS_pos.le hS_pos.le]; nlinarith only [hS_lt1, hS_pos]
    have h1 : 1 ≤ 2 * Real.log (k : ℝ) := by linarith only [hlogk_lb]
    have h2 : S_rad ≤ 2 * Real.log (k : ℝ) * Real.sqrt S_rad := by
      calc
        S_rad ≤ 1 * Real.sqrt S_rad := by linarith only [hS_le_sqrt]
        _ ≤ (2 * Real.log (k : ℝ)) * Real.sqrt S_rad :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    simp only [E_kol]
    nlinarith only [h2, hCk_pos]
  let C_sm : ℝ := max C_cont 256
  have hCsm_pos : 0 < C_sm := lt_of_lt_of_le hC_pos (le_max_left _ _)
  have hpar_prod : (2 * C_sm + 3) *
      (54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol)) ≤
      (2 * C_sm + 3) * (162 * Real.sqrt C_k + 72 * C_k) *
        (Real.log (k : ℝ) * Real.sqrt S_rad) := by
    have h1 : 54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol) ≤
        (162 * Real.sqrt C_k + 72 * C_k) * (Real.log (k : ℝ) * Real.sqrt S_rad) := by
      linarith only [hsqrt_prod, hE_le]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCsm_pos] : 0 ≤ 2 * C_sm + 3)
    linarith only [h2]
  have hrad_nn : 0 ≤ Real.log (k : ℝ) * Real.sqrt S_rad := by positivity
  have hcoeff_rad : 8 * C_k + (2 * C_sm + 3) * (162 * Real.sqrt C_k + 72 * C_k) ≤ C_half := by
    nlinarith only [hCh2, hCsm_pos, hCk_pos, Real.sqrt_nonneg C_k]
  nlinarith only [hE_le, hpar_prod, hcoeff_rad, hCh1, hε0, hδt0, hrad_nn]

private lemma half_kwise_final_combine {k P : ℕ} (hk_ge16 : (16 : ℝ) ≤ (k : ℝ))
    {C_k C_cont C_kw ε : ℝ} (hCk_pos : 0 < C_k) (hC_pos : 0 < C_cont) (hε0 : 0 < ε)
    (hCkw1 : 32 ≤ C_kw)
    (hCkw2 : 4 * (2 * max C_cont 256 + 3) *
      (200 * Real.sqrt C_k * ((20 * ((P + 2 : ℕ) : ℝ)) ^ (P + 2)) +
        40 * C_k * ((4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1)) + 10) ≤ C_kw) :
    let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
    let E_kol : ℝ := C_k * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ))
    12 * ε + 3 * δ_t + 2 * (2 * E_kol) +
      (2 * max C_cont 256 + 3) *
        (54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol)) ≤
      C_kw * (ε + δ_t) := by
  intro δ_t E_kol
  let C_p1 : ℝ := (20 * ((P + 2 : ℕ) : ℝ)) ^ (P + 2)
  let C_p2 : ℝ := (4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1)
  have hlogk_ge2 : 2 ≤ Real.log (k : ℝ) := by
    have h1 : Real.log 16 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hE2_pos : 0 < 2 * E_kol := by simp only [E_kol]; positivity
  have hδt0 : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
  have hlog_δt_le : Real.log (2 / δ_t) ≤ 2 * Real.log (k : ℝ) := by
    have h2k : 2 / δ_t ≤ (k : ℝ) ^ (2 : ℝ) := by
      simp only [δ_t, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ)),
        neg_neg]
      have h1 : (2 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) := by
        have hk1 : (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by
          simpa using (show (2 : ℝ) ≤ (k : ℝ) by linarith only [hk_ge16])
        exact hk1.trans (Real.rpow_le_rpow_of_exponent_le
          (by linarith only [hk_ge16]) (by norm_num))
      calc
        2 * (k : ℝ) ^ (1 / 5 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) * (k : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (k : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have := Real.log_le_log (by positivity) h2k
    rwa [Real.log_rpow (by positivity)] at this
  have hterm_sqrt : Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t)) ≤
      2 * Real.sqrt C_k * C_p1 * δ_t := by
    rw [← Real.sqrt_mul hE2_pos.le]
    have h1 : 2 * E_kol * Real.log (2 / δ_t) ≤
        4 * C_k * ((Real.log (k : ℝ)) ^ (P + 2) / Real.sqrt (k : ℝ)) := by
      have hle := mul_le_mul_of_nonneg_left hlog_δt_le hE2_pos.le
      simp only [E_kol] at hle ⊢
      refine hle.trans (le_of_eq ?_)
      rw [pow_succ]; ring
    have hpow_le : (Real.log (k : ℝ)) ^ (P + 2) ≤ (Real.log (k : ℝ)) ^ (2 * (P + 2)) :=
      pow_le_pow_right₀ (by linarith only [hlogk_ge2]) (by omega)
    have h2 : 4 * C_k * ((Real.log (k : ℝ)) ^ (P + 2) / Real.sqrt (k : ℝ)) ≤
        4 * C_k * (((Real.log (k : ℝ)) ^ (P + 2)) ^ 2 / Real.sqrt (k : ℝ)) := by
      rw [← pow_mul, mul_comm (P + 2) 2]
      gcongr
    have h3 : Real.sqrt (2 * E_kol * Real.log (2 / δ_t)) ≤
        2 * Real.sqrt C_k * ((Real.log (k : ℝ)) ^ (P + 2) / (k : ℝ) ^ (1 / 4 : ℝ)) := by
      refine (Real.sqrt_le_sqrt (h1.trans h2)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_eq_rpow (Real.sqrt (k : ℝ)), Real.sqrt_eq_rpow (k : ℝ),
        ← Real.rpow_mul (by positivity)]
      norm_num
    refine h3.trans ?_
    have hlog_bd := log_pow_div_rpow_le (x := (k : ℝ)) (α := 1 / 20)
      (by linarith only [hk_ge16]) (by norm_num) (P + 2)
    have hdiv : (Real.log (k : ℝ)) ^ (P + 2) / (k : ℝ) ^ (1 / 4 : ℝ) ≤ C_p1 * δ_t := by
      rw [div_le_iff₀ (by positivity)]
      simp only [C_p1, δ_t]
      calc
        (Real.log (k : ℝ)) ^ (P + 2)
            ≤ (((P + 2 : ℕ) : ℝ) / (1 / 20 : ℝ)) ^ (P + 2) * (k : ℝ) ^ (1 / 20 : ℝ) := hlog_bd
        _ = (20 * ((P + 2 : ℕ) : ℝ)) ^ (P + 2) *
              (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) := by
              rw [mul_assoc, div_div_eq_mul_div, div_one, mul_comm _ (20 : ℝ),
                ← Real.rpow_add (by positivity)]; norm_num
    have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt C_k)
    linarith only [this]
  have hterm_E : 2 * E_kol ≤ 2 * C_k * C_p2 * δ_t := by
    have hlog_bd := log_pow_div_rpow_le (x := (k : ℝ)) (α := 3 / 10)
      (by linarith only [hk_ge16]) (by norm_num) (P + 1)
    have hdiv : (Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ) ≤ C_p2 * δ_t := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_eq_rpow]
      simp only [C_p2, δ_t]
      have hbase : ((P + 1 : ℕ) : ℝ) / (3 / 10 : ℝ) ≤ 4 * ((P + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      have hpow : (((P + 1 : ℕ) : ℝ) / (3 / 10 : ℝ)) ^ (P + 1) ≤
          (4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1) :=
        pow_le_pow_left₀ (by positivity) hbase (P + 1)
      calc
        (Real.log (k : ℝ)) ^ (P + 1)
            ≤ (((P + 1 : ℕ) : ℝ) / (3 / 10 : ℝ)) ^ (P + 1) * (k : ℝ) ^ (3 / 10 : ℝ) := hlog_bd
        _ ≤ (4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1) * (k : ℝ) ^ (3 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1) *
              (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
    simp only [E_kol]
    have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * C_k)
    linarith only [this]
  let C_sm : ℝ := max C_cont 256
  have hCsm_pos : 0 < C_sm := lt_of_lt_of_le hC_pos (le_max_left _ _)
  have hCp1_nn : 0 ≤ C_p1 := by simp only [C_p1]; positivity
  have hCp2_nn : 0 ≤ C_p2 := by simp only [C_p2]; positivity
  have hpar_prod : (2 * C_sm + 3) *
      (54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol)) ≤
      (2 * C_sm + 3) * (108 * Real.sqrt C_k * C_p1 + 36 * C_k * C_p2) * δ_t := by
    have h1 : 54 * (Real.sqrt (2 * E_kol) * Real.sqrt (Real.log (2 / δ_t))) + 18 * (2 * E_kol) ≤
        (108 * Real.sqrt C_k * C_p1 + 36 * C_k * C_p2) * δ_t := by
      linarith only [hterm_sqrt, hterm_E]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCsm_pos] : 0 ≤ 2 * C_sm + 3)
    linarith only [h2]
  have hCkw2' : 4 * (2 * C_sm + 3) *
      (200 * Real.sqrt C_k * C_p1 + 40 * C_k * C_p2 + 10) ≤ C_kw := hCkw2
  have hX_nn : 0 ≤ Real.sqrt C_k * C_p1 := mul_nonneg (Real.sqrt_nonneg _) hCp1_nn
  have hY_nn : 0 ≤ C_k * C_p2 := mul_nonneg hCk_pos.le hCp2_nn
  have hcoeff_le : 3 + 4 * C_k * C_p2 +
      (2 * C_sm + 3) * (108 * Real.sqrt C_k * C_p1 + 36 * C_k * C_p2) ≤ C_kw := by
    nlinarith only [hCkw2', hCsm_pos, hX_nn, hY_nn]
  nlinarith only [hterm_E, hpar_prod, hcoeff_le, hCkw1, hε0, hδt0]

/-- Lemma 3.12 (`lem:close_to_bin_weights_mixture`), case `γ = 1 / 2` (2-wise form matching
`char.tex:797-800`): produces a mixture `Q = η * |D_even| + (1 - η) * |D_odd|` within
`O_d(ε + k^(-1/5) + log k * √((log A)^((27 d)^d) / A^(1/3) + log k / √k))`. -/
theorem lem_close_to_bin_weights_half (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_half : ℝ, 0 < C_half ∧
    ∀ (ι_card k M_T : ℕ), 2 ≤ k →
    ∀ {A ε : ℝ}, 8 ≤ A → 0 < ε →
    ∃ (N₁ : ℕ) (_hN₁ : 2 ≤ N₁),
    ∀ {ι : Type*} [Fintype ι], Fintype.card ι ≤ ι_card →
    ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n),
    ∀ (w : PMF ι) (f : ι → BitString m → BitString n) (T : ι → Finset (Fin n)),
      (∀ i, IsLocal d (f i)) →
      (∀ i j, ((depOutputs (f i) j).card : ℝ) ≤ (n : ℝ) / A) →
      (∀ i, (T i).card ≤ M_T) →
      (∀ i, IsKWiseBiased (outputDist (f i)) (T i) k (1 / 2) (by norm_num) (by norm_num)) →
    ∀ {D : PMF (BitString n)}, IsSymmetric D →
      (∀ x : BitString n, x ∈ D.support →
        |(weight x : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)) →
      dist (w.bind fun i => outputDist (f i)) D ≤ ε →
      ∃ (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1),
        dist (weightDist (w.bind fun i => outputDist (f i)))
          ((biasedBit η hη0 hη1).bind fun b =>
            if b then weightDist (evenUniform n)
            else weightDist (oddUniform n (by omega))) ≤
          C_half * (ε + (k : ℝ) ^ (-(1 / 5 : ℝ)) +
            Real.log (k : ℝ) * Real.sqrt
              ((Real.log A) ^ ((27 * d) ^ d) / A ^ (1 / 3 : ℝ) +
                Real.log (k : ℝ) / Real.sqrt (k : ℝ))) := by
  obtain ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, hcont_mix⟩ := combine_continuity_mixture d hd
  let P : ℕ := (27 * d) ^ d
  let C_k : ℝ := max (48 * (2 : ℝ) ^ P + 2) (15000001 / Real.log 2)
  let C_sm : ℝ := max C_cont 256
  let C_half : ℝ := max 32 (4 * (2 * C_sm + 3) * (162 * Real.sqrt C_k + 80 * C_k + 10))
  refine ⟨C_half, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro ι_card k M_T hk A ε hA8 hε0
  let δ : ℝ := (1 / 2 : ℝ) * A ^ (-(1 / 3 : ℝ))
  let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
  let S_rad : ℝ := (Real.log A) ^ P / A ^ (1 / 3 : ℝ) + Real.log (k : ℝ) / Real.sqrt (k : ℝ)
  let E_kol : ℝ := C_k * S_rad
  let N_exp : ℕ := Nat.ceil (Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp) + 2
  let N_mt : ℕ := max (4 * M_T + 2)
    (Nat.ceil (((12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) * Real.sqrt (k : ℝ)) ^ 2) +
      2)
  let N_core : ℕ :=
    Nat.ceil (1 / E_kol) +
    Nat.ceil ((4 * (Real.sqrt (Real.log (2 / δ_t) / 2) + 12 * Real.sqrt E_kol + 4)) ^ 2) +
    Nat.ceil ((384 / Real.sqrt E_kol) ^ 2) + 4
  let N₁ : ℕ := max (max (max N₀ N_exp) (max N_mt N_core)) 2
  refine ⟨N₁, le_max_right _ _, ?_⟩
  intro ι _ hcard_le m n hnN₁ w f T hf hdeg hT hD D hDsym hDsupp hdist_FD
  classical
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogA_ge2 : 2 ≤ Real.log A := by
    have h8 : Real.log 8 ≤ Real.log A := Real.log_le_log (by norm_num) hA8
    have h8eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hS_pos : 0 < S_rad := by simp only [S_rad]; positivity
  have hCk_pos : 0 < C_k := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hE0 : 0 < E_kol := mul_pos hCk_pos hS_pos
  have hδt0 : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
  have hδt1 : δ_t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let F := w.bind fun i => outputDist (f i)
  -- Trivial if `1 ≤ S_rad` or `1 / 4 ≤ ε`.
  by_cases htriv : 1 ≤ S_rad ∨ 1 / 4 ≤ ε
  · refine ⟨1 / 2, by norm_num, by norm_num, (dist_le_one _ _).trans ?_⟩
    change 1 ≤ C_half * (ε + δ_t + Real.log (k : ℝ) * Real.sqrt S_rad)
    have hC32 : 32 ≤ C_half := le_max_left _ _
    rcases htriv with hS1 | hε4
    · have hsqrt1 : 1 ≤ Real.sqrt S_rad := by rw [Real.le_sqrt (by norm_num) hS_pos.le]; linarith
      have hlogk_lb : 1 / 2 ≤ Real.log (k : ℝ) := by
        linarith [Real.log_le_log (by norm_num) hk_ge2, Real.log_two_gt_d9]
      have hprod : 1 / 2 ≤ Real.log (k : ℝ) * Real.sqrt S_rad := by
        nlinarith only [hsqrt1, hlogk_lb]
      nlinarith only [hC32, hε0, hδt0, hprod]
    · have hprod : 0 ≤ Real.log (k : ℝ) * Real.sqrt S_rad := by positivity
      nlinarith only [hC32, hε4, hδt0, hprod]
  · push Not at htriv
    obtain ⟨hS_lt1, hε4⟩ := htriv
    have hn_base : max (max N₀ N_exp) (max N_mt N_core) ≤ n :=
      le_trans (le_max_left _ _) hnN₁
    have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_base
    have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_base
    have hn_mt : N_mt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_base
    have hn_core : N_core ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_base
    -- Apply `combine_continuity_mixture` at `a = 2^(d - 1)`.
    let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
      have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩
    have ha_val : (a_half : ℝ) / (2 : ℝ) ^ d = 1 / 2 := by
      have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      simp only [a_half, Nat.cast_pow, Nat.cast_ofNat, hd_eq]
      field_simp [show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity]
    have ha1 : 1 ≤ (a_half : ℕ) := Nat.one_le_pow _ _ (by norm_num)
    have ha2 : (a_half : ℕ) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hexp_bd : Real.exp (-c_exp * (n : ℝ)) ≤ (max 2 ((ι_card : ℝ) / ε))⁻¹ := by
      have hceil_le : Nat.ceil (Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp) ≤ n :=
        le_trans (Nat.le_add_right _ 2) hn_exp
      have h1 : Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h2 : Real.log (max 2 ((ι_card : ℝ) / ε)) ≤ c_exp * (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp h1
      rw [show -c_exp * (n : ℝ) = -(c_exp * (n : ℝ)) by ring, Real.exp_neg]
      have hpos : 0 < max 2 ((ι_card : ℝ) / ε) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact inv_anti₀ hpos ((Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr h2)
    have hexp_half : Real.exp (-c_exp * (n : ℝ)) ≤ 1 / 2 :=
      hexp_bd.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (le_max_left _ _))
    have hcard_exp : (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ)) ≤ ε := by
      by_cases hι0 : Fintype.card ι = 0
      · simp [hι0, hε0.le]
      · have hι1 : 1 ≤ ι_card := by omega
        have hι_pos : (0 : ℝ) < (ι_card : ℝ) := by positivity
        have hinv : Real.exp (-c_exp * (n : ℝ)) ≤ ε / (ι_card : ℝ) := by
          refine hexp_bd.trans ?_
          rw [show ε / (ι_card : ℝ) = ((ι_card : ℝ) / ε)⁻¹ by rw [inv_div]]
          exact inv_anti₀ (div_pos hι_pos hε0) (le_max_right _ _)
        calc
          (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ))
              ≤ (ι_card : ℝ) * (ε / (ι_card : ℝ)) :=
                mul_le_mul (by exact_mod_cast hcard_le) hinv (Real.exp_nonneg _) hι_pos.le
          _ = ε := mul_div_cancel₀ ε hι_pos.ne'
    have hDsupp' : ∀ x : BitString n, x ∈ D.support →
        |(weight x : ℝ) - ((a_half : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      simpa only [ha_val] using hDsupp
    obtain ⟨W, hdist_FW, hW_cont⟩ :=
      hcont_mix hnN₀ a_half ha1 ha2 w f hf hDsym hDsupp' hε0 hε4 hexp_half hcard_exp hdist_FD
    -- Apply `prop_kol_dist_half` at `δ = (1 / 2) * A ^ (-1 / 3)`.
    have hA_cube : 2 ≤ A ^ (1 / 3 : ℝ) := by
      have h1 : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hA8 (by norm_num)
      have h8eq : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hδ0 : 0 < δ := by simp only [δ]; positivity
    have hδ1 : δ < 1 / 2 := by
      simp only [δ, Real.rpow_neg (by linarith : (0 : ℝ) ≤ A)]
      have hinv : (A ^ (1 / 3 : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hA_cube
      linarith
    have hnT : 4 * M_T + 1 ≤ n := by
      have : 4 * M_T + 2 ≤ N_mt := le_max_left _ _
      omega
    obtain ⟨η, hη0, hη1, hkol_all⟩ :=
      prop_kol_dist_half hk (by linarith : 1 ≤ A) hnT w f hf hdeg T hT hD
    -- Show `prop_kol_dist_half` RHS at `δ` is `≤ E_kol`.
    have hkol_bd :
        24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
        15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
        3 * δ +
        (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) ≤ E_kol := by
      have hmaxd : max d 1 = d := max_eq_left hd
      rw [hmaxd]
      have h2δ_le_A : 2 / δ ≤ A := by
        simp only [δ, Real.rpow_neg (by linarith : (0 : ℝ) ≤ A)]
        have hrew : 2 / (1 / 2 * (A ^ (1 / 3 : ℝ))⁻¹) = 4 * A ^ (1 / 3 : ℝ) := by
          rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
        rw [hrew]
        have h4le : 4 ≤ A ^ (2 / 3 : ℝ) := by
          have := pow_le_pow_left₀ (by norm_num) hA_cube 2
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)),
            ← Real.rpow_mul (by linarith only [hA8])] at this
          norm_num at this; exact this
        calc
          4 * A ^ (1 / 3 : ℝ) ≤ A ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h4le (by positivity)
          _ = A := by rw [← Real.rpow_add (by linarith)]; norm_num
      have hlog_le : Real.logb 2 (2 / δ) ≤ 2 * Real.log A := by
        have h1 : Real.logb 2 (2 / δ) ≤ Real.logb 2 A :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2δ_le_A
        refine h1.trans ?_
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [Real.log_two_gt_d9, hlogA_ge2]
      have hsqrt_Ad : (1 / 2 : ℝ) * A ^ (1 / 3 : ℝ) ≤ Real.sqrt (A * δ) := by
        have hAd : A * δ = (1 / 2 : ℝ) * A ^ (2 / 3 : ℝ) := by
          simp only [δ]
          have : A * ((1 / 2 : ℝ) * A ^ (-(1 / 3 : ℝ))) =
              (1 / 2 : ℝ) * (A ^ (1 : ℝ) * A ^ (-(1 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
          rw [this, ← Real.rpow_add (by linarith)]; norm_num
        rw [hAd, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (A ^ (2 / 3 : ℝ)),
          ← Real.rpow_mul (by linarith only [hA8])]
        norm_num
        have hhalf : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
          rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
            Real.sqrt_le_left (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right hhalf (by positivity)
      have hterm1 : 24 * (Real.logb 2 (2 / δ)) ^ P / Real.sqrt (A * δ) ≤
          48 * (2 : ℝ) ^ P * ((Real.log A) ^ P / A ^ (1 / 3 : ℝ)) := by
        have hpow : (Real.logb 2 (2 / δ)) ^ P ≤ (2 : ℝ) ^ P * (Real.log A) ^ P := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num)
            ((one_le_div hδ0).mpr (by linarith))) hlog_le P
        calc
          24 * (Real.logb 2 (2 / δ)) ^ P / Real.sqrt (A * δ)
              ≤ 24 * ((2 : ℝ) ^ P * (Real.log A) ^ P) / ((1 / 2 : ℝ) * A ^ (1 / 3 : ℝ)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num))
                  (by positivity) hsqrt_Ad
          _ = 48 * (2 : ℝ) ^ P * ((Real.log A) ^ P / A ^ (1 / 3 : ℝ)) := by ring
      have hterm3 : 3 * δ ≤ 2 * ((Real.log A) ^ P / A ^ (1 / 3 : ℝ)) := by
        have hpow1 : 1 ≤ (Real.log A) ^ P := one_le_pow₀ (by linarith)
        simp only [δ, Real.rpow_neg (by linarith : (0 : ℝ) ≤ A), inv_eq_one_div]
        have h1 : 3 * (1 / 2 * (1 / A ^ (1 / 3 : ℝ))) = (3 / 2) / A ^ (1 / 3 : ℝ) := by ring
        rw [h1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hpow1]) (by positivity)
      have hterm4 : (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) ≤
          1 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by
        have hsn_ge : (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) * Real.sqrt (k : ℝ) ≤
            Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) hn_pos.le]
          have hceil_le : Nat.ceil (((12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) *
              Real.sqrt (k : ℝ)) ^ 2) ≤ n :=
            le_trans (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)) hn_mt
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
        have hle1 : (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) ≤
            1 / Real.sqrt (k : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr (by positivity)),
            one_mul]
          exact hsn_ge
        refine hle1.trans ?_
        have hlog_ge : 1 ≤ Real.log (k : ℝ) / Real.log 2 :=
          (one_le_div (Real.log_pos (by norm_num))).mpr (Real.log_le_log (by norm_num) hk_ge2)
        have hrew : 1 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
            (Real.log (k : ℝ) / Real.log 2) * (1 / Real.sqrt (k : ℝ)) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) hlog_ge
      have hterm2 : 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) =
          15000000 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by
        rw [Real.logb]; ring
      have hCk1 : 48 * (2 : ℝ) ^ P + 2 ≤ C_k := le_max_left _ _
      have hCk2 : 15000001 / Real.log 2 ≤ C_k := le_max_right _ _
      have hA_part : (48 * (2 : ℝ) ^ P + 2) * ((Real.log A) ^ P / A ^ (1 / 3 : ℝ)) ≤
          C_k * ((Real.log A) ^ P / A ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCk1 (by positivity)
      have hk_part : (15000001 / Real.log 2) * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) ≤
          C_k * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hCk2 (by positivity)
      have hsum_k : 15000000 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) +
          1 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
          15000001 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by ring
      simp only [E_kol, S_rad, mul_add]
      linarith [hterm1, hterm2, hterm3, hterm4, hA_part, hk_part, hsum_k]
    -- Notice `prop_kol_dist_half` actually uses `η = (F.toOuterMeasure {y | Even (weight
    -- y)}).toReal`
    -- (re-derive `hη_even` directly by passing `t = 0` or using the exact value of `η`!).
    -- Wait: `prop_kol_dist_half` quantifies `∃ η`, so at `t = 0` we get `|Pr[Even] - η| ≤ E_kol`!
    -- Even better: `η_true := (F.toOuterMeasure {y | Even (weight y)}).toReal` is within `E_kol` of
    -- `η`,
    -- OR we can just call `prop_kol_dist_half_single`? No, check `prop_kol_dist_half` at `t = 0`:
    -- `{y | 0 ≤ weight y} = Set.univ`, so `|Pr_F[Even] - η * 1| ≤ E_kol`!
    -- Thus switching `η` to `η_true := (F.toOuterMeasure {y | Even (weight y)}).toReal` costs at
    -- most `+ E_kol` in `hkol_even` and `hkol_odd` (so `2 * E_kol` works with ZERO extra work!!)!
    let η_true : ℝ := (F.toOuterMeasure {y | Even (weight y)}).toReal
    have hηt0 : 0 ≤ η_true := ENNReal.toReal_nonneg
    have hηt1 : η_true ≤ 1 := by
      simp only [η_true]
      rw [toOuterMeasure_apply_toReal]
      exact (Finset.sum_le_sum fun _ _ => by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
        (le_of_eq (pmf_sum_toReal_eq_one F))
    have hηt_odd : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η_true := by
      have hcompl : ({y : BitString n | Odd (weight y)} : Set _) =
          ({y : BitString n | Even (weight y)} : Set _)ᶜ := by
        ext y; simp [Nat.not_even_iff_odd]
      rw [hcompl]
      linarith [toOuterMeasure_toReal_add_compl F {y : BitString n | Even (weight y)}]
    have hη_close : |η_true - η| ≤ E_kol := by
      have h0 := (hkol_all hδ0 hδ1 0).1
      have huniv : ({y : BitString n | (0 : ℝ) ≤ (weight y : ℝ)} : Set _) = Set.univ := by
        ext y; simp
      have hB1 : ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          Set.univ).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal]; simp [pmf_sum_toReal_eq_one]
      rw [huniv, Set.univ_inter, hB1, mul_one] at h0
      exact h0.trans hkol_bd
    have hkol_even' : ∀ t : ℝ,
        |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal -
          η_true * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤ 2 * E_kol := fun t => by
      have h1 := (hkol_all hδ0 hδ1 t).1.trans hkol_bd
      set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : q ≤ 1 := by
        simp only [q]; rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      have htri := abs_sub_le
        (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal
        (η * q) (η_true * q)
      have h2 : |η * q - η_true * q| ≤ E_kol := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hq0, abs_sub_comm]
        exact (mul_le_mul hη_close hq1 hq0 hE0.le).trans (by linarith)
      linarith
    have hkol_odd' : ∀ t : ℝ,
        |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal -
          (1 - η_true) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤ 2 * E_kol := fun t => by
      have h1 := (hkol_all hδ0 hδ1 t).2.trans hkol_bd
      set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : q ≤ 1 := by
        simp only [q]; rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      have htri := abs_sub_le
        (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal
        ((1 - η) * q) ((1 - η_true) * q)
      have h2 : |(1 - η) * q - (1 - η_true) * q| ≤ E_kol := by
        rw [← sub_mul, show (1 - η) - (1 - η_true) = η_true - η by ring, abs_mul,
          abs_of_nonneg hq0]
        exact (mul_le_mul hη_close hq1 hq0 hE0.le).trans (by linarith)
      linarith
    -- Verify the three size conditions for `close_to_bin_weights_half_core` at `2 * E_kol`.
    have hE2_pos : 0 < 2 * E_kol := by positivity
    have hn_sqrt : 1 / 2 ≤ Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) := by
      have hceil_le : Nat.ceil (1 / E_kol) ≤ n :=
        le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (Nat.le_add_right _ _)) hn_core
      have h1 : 1 / E_kol ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h2 : 1 ≤ E_kol * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hE0).mp h1
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE2_pos.le, Real.sq_sqrt hn_pos.le]; linarith only [h2]
      nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg (2 * E_kol)) (Real.sqrt_nonneg (n : ℝ))]
    have hn_win : Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2) +
        6 * Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) + 4 ≤ (n : ℝ) / 4 := by
      have hsn_ge : 4 * (Real.sqrt (Real.log (2 / δ_t) / 2) + 12 * Real.sqrt E_kol + 4) ≤
          Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have hceil_le : Nat.ceil ((4 * (Real.sqrt (Real.log (2 / δ_t) / 2) +
            12 * Real.sqrt E_kol + 4)) ^ 2) ≤ n :=
          le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
            (Nat.le_add_right _ _)) hn_core
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hlog_δt_pos : 0 < Real.log (2 / δ_t) :=
        Real.log_pos ((one_lt_div hδt0).mpr (by linarith))
      have hR_eq : Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2) =
          Real.sqrt (Real.log (2 / δ_t) / 2) * Real.sqrt (n : ℝ) := by
        rw [show (n : ℝ) * Real.log (2 / δ_t) / 2 = (Real.log (2 / δ_t) / 2) * (n : ℝ) by ring,
          Real.sqrt_mul (by positivity)]
      have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn1
      have hsqrt2 : Real.sqrt (2 * E_kol) ≤ 2 * Real.sqrt E_kol := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have h1 : 4 * (Real.sqrt (Real.log (2 / δ_t) / 2) + 6 * Real.sqrt (2 * E_kol) + 4) ≤
          Real.sqrt (n : ℝ) := by
        nlinarith only [hsn_ge, hsqrt2]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      nlinarith only [hR_eq, hsn1, hmul]
    have hn_pair : 128 * (3 * Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) / (n : ℝ) ≤ 2 * E_kol := by
      have hsn_ge : 384 / Real.sqrt E_kol ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have hceil_le : Nat.ceil ((384 / Real.sqrt E_kol) ^ 2) ≤ n :=
          le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hn_core
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hdiv : 384 ≤ Real.sqrt E_kol * Real.sqrt (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ (Real.sqrt_pos.mpr hE0)).mp hsn_ge
      have hdiv2 : 384 ≤ Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) :=
        hdiv.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hE0]))
          (Real.sqrt_nonneg _))
      rw [div_le_iff₀ hn_pos]
      have hsq : 384 * (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ≤
          (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith only [hdiv2]
      rw [mul_pow, Real.sq_sqrt hE2_pos.le, Real.sq_sqrt hn_pos.le] at hsq
      linarith only [hsq]
    have hcore := close_to_bin_weights_half_core hn2 hδt0 hδt1
      hE2_pos hC_pos F W hdist_FW (fun w₀ Δ hev => hW_cont w₀ Δ (Or.inr hev))
      hηt0 hηt1 hkol_even' hkol_odd' rfl hηt_odd hn_sqrt hn_win hn_pair
    refine ⟨η_true, hηt0, hηt1, hcore.trans ?_⟩
    exact half_final_combine hk_ge2 hCk_pos hS_pos hS_lt1 hC_pos hε0
      (le_max_left _ _) (le_max_right _ _)

/-- Upgraded `k`-wise Lemma 3.12 at `γ = 1 / 2`: when `A ≥ k ≥ 16`, applying
`prop_kol_dist_half_kwise` at `δ = 1 / (2 √k)` eliminates the `A^(-1/6)` bottleneck and yields
`dist (weightDist F) (η * |D_even| + (1 - η) * |D_odd|) ≤ C_d * (ε + k^(-1/5))`. -/
theorem lem_close_to_bin_weights_half_kwise (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_kw : ℝ, 0 < C_kw ∧
    ∀ (ι_card k M_T : ℕ), 16 ≤ k →
    ∀ {A ε : ℝ}, (k : ℝ) ≤ A → 0 < ε →
    ∃ (N₁ : ℕ) (_hN₁ : 2 ≤ N₁),
    ∀ {ι : Type*} [Fintype ι], Fintype.card ι ≤ ι_card →
    ∀ {m n : ℕ} (hnN₁ : N₁ ≤ n),
    ∀ (w : PMF ι) (f : ι → BitString m → BitString n) (T : ι → Finset (Fin n)),
      (∀ i, IsLocal d (f i)) →
      (∀ i j, ((depOutputs (f i) j).card : ℝ) ≤ (n : ℝ) / A) →
      (∀ i, (T i).card ≤ M_T) →
      (∀ i, IsKWiseBiased (outputDist (f i)) (T i) k (1 / 2) (by norm_num) (by norm_num)) →
    ∀ {D : PMF (BitString n)}, IsSymmetric D →
      (∀ x : BitString n, x ∈ D.support →
        |(weight x : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)) →
      dist (w.bind fun i => outputDist (f i)) D ≤ ε →
      ∃ (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1),
        dist (weightDist (w.bind fun i => outputDist (f i)))
          ((biasedBit η hη0 hη1).bind fun b =>
            if b then weightDist (evenUniform n)
            else weightDist (oddUniform n (by omega))) ≤
          C_kw * (ε + (k : ℝ) ^ (-(1 / 5 : ℝ))) := by
  obtain ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, hcont_mix⟩ := combine_continuity_mixture d hd
  let P : ℕ := (27 * d) ^ d
  let C_k : ℝ := 96 * (2 : ℝ) ^ (P + 1) + 15000003 / Real.log 2 + 2
  let C_sm : ℝ := max C_cont 256
  let C_p1 : ℝ := (20 * ((P + 2 : ℕ) : ℝ)) ^ (P + 2)
  let C_p2 : ℝ := (4 * ((P + 1 : ℕ) : ℝ)) ^ (P + 1)
  let C_kw : ℝ := max 32 (4 * (2 * C_sm + 3) * (200 * Real.sqrt C_k * C_p1 + 40 * C_k * C_p2 + 10))
  refine ⟨C_kw, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro ι_card k M_T hk16 A ε hAk hε0
  let δ : ℝ := (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))
  let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
  let E_kol : ℝ := C_k * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ))
  let N_exp : ℕ := Nat.ceil (Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp) + 2
  let N_mt : ℕ := max (4 * M_T + 2)
    (Nat.ceil (((12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) *
      Real.sqrt (k : ℝ)) ^ 2) + 2)
  let N_core : ℕ :=
    Nat.ceil (1 / E_kol) +
    Nat.ceil ((4 * (Real.sqrt (Real.log (2 / δ_t) / 2) + 12 * Real.sqrt E_kol + 4)) ^ 2) +
    Nat.ceil ((384 / Real.sqrt E_kol) ^ 2) + 4
  let N₁ : ℕ := max (max (max N₀ N_exp) (max N_mt N_core)) 2
  refine ⟨N₁, le_max_right _ _, ?_⟩
  intro ι _ hcard_le m n hnN₁ w f T hf hdeg hT hD D hDsym hDsupp hdist_FD
  classical
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_ge16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
  have hsqrtk_ge4 : 4 ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hlogk_ge2 : 2 ≤ Real.log (k : ℝ) := by
    have h1 : Real.log 16 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hCk_pos : 0 < C_k := by simp only [C_k]; positivity
  have hE0 : 0 < E_kol := by simp only [E_kol]; positivity
  have hδt0 : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
  have hδt1 : δ_t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let F := w.bind fun i => outputDist (f i)
  by_cases hε4 : ε < 1 / 4
  · have hn_base : max (max N₀ N_exp) (max N_mt N_core) ≤ n := le_trans (le_max_left _ _) hnN₁
    have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_base
    have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_base
    have hn_mt : N_mt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_base
    have hn_core : N_core ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_base
    let a_half : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
      have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩
    have ha_val : (a_half : ℝ) / (2 : ℝ) ^ d = 1 / 2 := by
      have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      simp only [a_half, Nat.cast_pow, Nat.cast_ofNat, hd_eq]
      field_simp [show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity]
    have ha1 : 1 ≤ (a_half : ℕ) := Nat.one_le_pow _ _ (by norm_num)
    have ha2 : (a_half : ℕ) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hexp_bd : Real.exp (-c_exp * (n : ℝ)) ≤ (max 2 ((ι_card : ℝ) / ε))⁻¹ := by
      have hceil_le : Nat.ceil (Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp) ≤ n :=
        le_trans (Nat.le_add_right _ 2) hn_exp
      have h1 : Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h2 : Real.log (max 2 ((ι_card : ℝ) / ε)) ≤ c_exp * (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp h1
      rw [show -c_exp * (n : ℝ) = -(c_exp * (n : ℝ)) by ring, Real.exp_neg]
      have hpos : 0 < max 2 ((ι_card : ℝ) / ε) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact inv_anti₀ hpos ((Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr h2)
    have hexp_half : Real.exp (-c_exp * (n : ℝ)) ≤ 1 / 2 :=
      hexp_bd.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (le_max_left _ _))
    have hcard_exp : (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ)) ≤ ε := by
      by_cases hι0 : Fintype.card ι = 0
      · simp [hι0, hε0.le]
      · have hι1 : 1 ≤ ι_card := by omega
        have hι_pos : (0 : ℝ) < (ι_card : ℝ) := by positivity
        have hinv : Real.exp (-c_exp * (n : ℝ)) ≤ ε / (ι_card : ℝ) := by
          refine hexp_bd.trans ?_
          rw [show ε / (ι_card : ℝ) = ((ι_card : ℝ) / ε)⁻¹ by rw [inv_div]]
          exact inv_anti₀ (div_pos hι_pos hε0) (le_max_right _ _)
        calc
          (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ))
              ≤ (ι_card : ℝ) * (ε / (ι_card : ℝ)) :=
                mul_le_mul (by exact_mod_cast hcard_le) hinv (Real.exp_nonneg _) hι_pos.le
          _ = ε := mul_div_cancel₀ ε hι_pos.ne'
    have hDsupp' : ∀ x : BitString n, x ∈ D.support →
        |(weight x : ℝ) - ((a_half : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      simpa only [ha_val] using hDsupp
    obtain ⟨W, hdist_FW, hW_cont⟩ :=
      hcont_mix hnN₀ a_half ha1 ha2 w f hf hDsym hDsupp' hε0 hε4 hexp_half hcard_exp hdist_FD
    -- Check `δ = (1 / 2) * k ^ (-1/2) ∈ (0, 1/2)` and `2 * (⌈log₂(2 / δ)⌉ + 2) ≤ k`.
    have hδ0 : 0 < δ := by simp only [δ]; positivity
    have hδ_eq : δ = 1 / (2 * Real.sqrt (k : ℝ)) := by
      simp only [δ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ)), ← Real.sqrt_eq_rpow]
      ring
    have hδ1 : δ < 1 / 2 := by
      rw [hδ_eq]
      have : 2 < 2 * Real.sqrt (k : ℝ) := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) this
    have h2δ_eq : 2 / δ = 4 * Real.sqrt (k : ℝ) := by
      rw [hδ_eq]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']; ring
    have h2δ_le_k : 2 / δ ≤ (k : ℝ) := by
      rw [h2δ_eq]
      have := mul_le_mul_of_nonneg_right hsqrtk_ge4 (Real.sqrt_nonneg (k : ℝ))
      rwa [Real.mul_self_sqrt (by positivity)] at this
    have hk_ge_ceil : 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤ k := by
      have hlog_eq : Real.logb 2 (2 / δ) = 2 + Real.logb 2 (k : ℝ) / 2 := by
        rw [h2δ_eq, Real.logb_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',
          show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num),
          Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
        ring
      have hlogk_ub : Real.logb 2 (k : ℝ) ≤ (k : ℝ) / 8 + 4 := by
        have h1 : Real.log ((k : ℝ) / 16) ≤ (k : ℝ) / 16 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        have h2 : Real.log (k : ℝ) = Real.log ((k : ℝ) / 16) + 4 * Real.log 2 := by
          rw [Real.log_div (by linarith) (by norm_num),
            show Real.log (16 : ℝ) = 4 * Real.log 2 by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num]
          ring
        rw [Real.logb, h2, add_div, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
        have hdiv : Real.log ((k : ℝ) / 16) / Real.log 2 ≤ ((k : ℝ) / 16 - 1) / (1 / 2) := by
          have hnonneg : 0 ≤ (k : ℝ) / 16 - 1 := by linarith
          calc
            Real.log ((k : ℝ) / 16) / Real.log 2 ≤ ((k : ℝ) / 16 - 1) / Real.log 2 :=
              div_le_div_of_nonneg_right h1 (Real.log_pos (by norm_num)).le
            _ ≤ ((k : ℝ) / 16 - 1) / (1 / 2) :=
              div_le_div_of_nonneg_left hnonneg (by norm_num) (by linarith [Real.log_two_gt_d9])
        linarith
      have hceil_lt : (Nat.ceil (Real.logb 2 (2 / δ)) : ℝ) < Real.logb 2 (2 / δ) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) ((one_le_div hδ0).mpr (by linarith)))
      have hreal : (2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) : ℝ) < (k : ℝ) + 1 := by
        linarith [hceil_lt, hlog_eq, hlogk_ub, hk_ge16]
      have hnat : 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) < k + 1 := by exact_mod_cast hreal
      omega
    have hnT : 4 * M_T + 1 ≤ n := by have : 4 * M_T + 2 ≤ N_mt := le_max_left _ _; omega
    obtain ⟨η, hη0, hη1, hkol_all⟩ :=
      prop_kol_dist_half_kwise (by linarith : 1 ≤ A) hnT w f hf hdeg T hT hD
    have hkol_bd :
        96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
        15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
        3 * δ +
        (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
          Real.sqrt (n : ℝ) ≤ E_kol := by
      have hmaxd : max d 1 = d := max_eq_left hd
      rw [hmaxd]
      have hlog_le : Real.logb 2 (2 / δ) ≤ 2 * Real.log (k : ℝ) := by
        refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) h2δ_le_k).trans ?_
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [Real.log_two_gt_d9, hlogk_ge2]
      have hpow_ge1 : 1 ≤ (Real.log (k : ℝ)) ^ (P + 1) := one_le_pow₀ (by linarith)
      have hpow_ge_log : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ (P + 1) := by
        calc
          Real.log (k : ℝ) = (Real.log (k : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (k : ℝ)) ^ (P + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have hterm1 : 96 * (Real.logb 2 (2 / δ)) ^ (P + 1) / Real.sqrt A ≤
          96 * (2 : ℝ) ^ (P + 1) * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by
        have hpow : (Real.logb 2 (2 / δ)) ^ (P + 1) ≤
          (2 : ℝ) ^ (P + 1) * (Real.log (k : ℝ)) ^ (P + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num)
            ((one_le_div hδ0).mpr (by linarith))) hlog_le (P + 1)
        calc
          96 * (Real.logb 2 (2 / δ)) ^ (P + 1) / Real.sqrt A
              ≤ 96 * ((2 : ℝ) ^ (P + 1) * (Real.log (k : ℝ)) ^ (P + 1)) / Real.sqrt (k : ℝ) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num))
                  (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hAk)
          _ = 96 * (2 : ℝ) ^ (P + 1) * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by ring
      have hterm2 : 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) ≤
          15000000 / Real.log 2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by
        rw [Real.logb, show 15000000 * (Real.log (k : ℝ) / Real.log 2) / Real.sqrt (k : ℝ) =
            15000000 / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) by ring]
        gcongr
      have hterm3 : 3 * δ ≤ 2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by
        rw [hδ_eq, show 3 * (1 / (2 * Real.sqrt (k : ℝ))) = (3 / 2) / Real.sqrt (k : ℝ) by ring]
        have : (3 / 2 : ℝ) ≤ 2 * (Real.log (k : ℝ)) ^ (P + 1) := by linarith only [hpow_ge1]
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg _)
      have hterm4 : (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
            Real.sqrt (n : ℝ) ≤
          3 / Real.log 2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by
        have hlog2δ_nn : 0 ≤ Real.logb 2 (2 / δ) :=
          Real.logb_nonneg (by norm_num) ((one_le_div hδ0).mpr (by linarith only [hδ1]))
        have hsn_ge : (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) *
            Real.sqrt (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) hn_pos.le]
          have hceil_le : Nat.ceil (((12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) *
              Real.sqrt (M_T : ℝ) + 12) * Real.sqrt (k : ℝ)) ^ 2) ≤ n :=
            le_trans (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)) hn_mt
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
        have hle1 : (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
            Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr (by positivity)),
            one_mul]
          exact hsn_ge
        refine hle1.trans ?_
        have h1 : (1 : ℝ) ≤ 3 / Real.log 2 * (Real.log (k : ℝ)) ^ (P + 1) := by
          have : 1 ≤ 3 / Real.log 2 := (one_le_div (Real.log_pos (by norm_num))).mpr
            (by linarith [Real.log_two_lt_d9])
          nlinarith only [this, hpow_ge1]
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      simp only [E_kol, C_k]
      have hsum_eq : 96 * (2 : ℝ) ^ (P + 1) * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) +
          15000000 / Real.log 2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) +
          2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) +
          3 / Real.log 2 * ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) =
          (96 * (2 : ℝ) ^ (P + 1) + 15000003 / Real.log 2 + 2) *
            ((Real.log (k : ℝ)) ^ (P + 1) / Real.sqrt (k : ℝ)) := by ring
      linarith only [hterm1, hterm2, hterm3, hterm4, hsum_eq]
    -- Re-center `η` at `η_true = Pr_F[Even]` (costing `+ E_kol` → `2 * E_kol`).
    let η_true : ℝ := (F.toOuterMeasure {y | Even (weight y)}).toReal
    have hηt0 : 0 ≤ η_true := ENNReal.toReal_nonneg
    have hηt1 : η_true ≤ 1 := by
      simp only [η_true]; rw [toOuterMeasure_apply_toReal]
      exact (Finset.sum_le_sum fun _ _ => by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
        (le_of_eq (pmf_sum_toReal_eq_one F))
    have hηt_odd : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η_true := by
      have hcompl : ({y : BitString n | Odd (weight y)} : Set _) =
          ({y : BitString n | Even (weight y)} : Set _)ᶜ := by
        ext y; simp [Nat.not_even_iff_odd]
      rw [hcompl]
      linarith [toOuterMeasure_toReal_add_compl F {y : BitString n | Even (weight y)}]
    have hη_close : |η_true - η| ≤ E_kol := by
      have h0 := (hkol_all hδ0 hδ1 hk_ge_ceil 0).1
      have huniv : ({y : BitString n | (0 : ℝ) ≤ (weight y : ℝ)} : Set _) = Set.univ := by
        ext y; simp
      have hB1 : ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          Set.univ).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal]; simp [pmf_sum_toReal_eq_one]
      rw [huniv, Set.univ_inter, hB1, mul_one] at h0
      exact h0.trans hkol_bd
    have hkol_even' : ∀ t : ℝ,
        |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal -
          η_true * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤ 2 * E_kol := fun t => by
      have h1 := (hkol_all hδ0 hδ1 hk_ge_ceil t).1.trans hkol_bd
      set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : q ≤ 1 := by
        simp only [q]; rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      have htri := abs_sub_le
        (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal
        (η * q) (η_true * q)
      have h2 : |η * q - η_true * q| ≤ E_kol := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hq0, abs_sub_comm]
        exact (mul_le_mul hη_close hq1 hq0 hE0.le).trans (by linarith)
      linarith
    have hkol_odd' : ∀ t : ℝ,
        |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal -
          (1 - η_true) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤ 2 * E_kol := fun t => by
      have h1 := (hkol_all hδ0 hδ1 hk_ge_ceil t).2.trans hkol_bd
      set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : q ≤ 1 := by
        simp only [q]; rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      have htri := abs_sub_le
        (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal
        ((1 - η) * q) ((1 - η_true) * q)
      have h2 : |(1 - η) * q - (1 - η_true) * q| ≤ E_kol := by
        rw [← sub_mul, show (1 - η) - (1 - η_true) = η_true - η by ring, abs_mul,
          abs_of_nonneg hq0]
        exact (mul_le_mul hη_close hq1 hq0 hE0.le).trans (by linarith)
      linarith
    have hE2_pos : 0 < 2 * E_kol := by positivity
    have hn_sqrt : 1 / 2 ≤ Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) := by
      have hceil_le : Nat.ceil (1 / E_kol) ≤ n :=
        le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (Nat.le_add_right _ _)) hn_core
      have h1 : 1 / E_kol ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h2 : 1 ≤ E_kol * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hE0).mp h1
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE2_pos.le, Real.sq_sqrt hn_pos.le]; linarith only [h2]
      nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg (2 * E_kol)) (Real.sqrt_nonneg (n : ℝ))]
    have hn_win : Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2) +
        6 * Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) + 4 ≤ (n : ℝ) / 4 := by
      have hsn_ge : 4 * (Real.sqrt (Real.log (2 / δ_t) / 2) + 12 * Real.sqrt E_kol + 4) ≤
          Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have hceil_le : Nat.ceil ((4 * (Real.sqrt (Real.log (2 / δ_t) / 2) +
            12 * Real.sqrt E_kol + 4)) ^ 2) ≤ n :=
          le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
            (Nat.le_add_right _ _)) hn_core
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hlog_δt_pos : 0 < Real.log (2 / δ_t) :=
        Real.log_pos ((one_lt_div hδt0).mpr (by linarith))
      have hR_eq : Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2) =
          Real.sqrt (Real.log (2 / δ_t) / 2) * Real.sqrt (n : ℝ) := by
        rw [show (n : ℝ) * Real.log (2 / δ_t) / 2 = (Real.log (2 / δ_t) / 2) * (n : ℝ) by ring,
          Real.sqrt_mul (by positivity)]
      have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn1
      have hsqrt2 : Real.sqrt (2 * E_kol) ≤ 2 * Real.sqrt E_kol := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hsn_ge (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      nlinarith only [hR_eq, hsn1, hsqrt2, hmul, Real.sqrt_nonneg (n : ℝ)]
    have hn_pair : 128 * (3 * Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) / (n : ℝ) ≤ 2 * E_kol := by
      have hsn_ge : 384 / Real.sqrt E_kol ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have hceil_le : Nat.ceil ((384 / Real.sqrt E_kol) ^ 2) ≤ n :=
          le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hn_core
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hdiv : 384 ≤ Real.sqrt E_kol * Real.sqrt (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ (Real.sqrt_pos.mpr hE0)).mp hsn_ge
      have hdiv2 : 384 ≤ Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ) :=
        hdiv.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hE0]))
          (Real.sqrt_nonneg _))
      rw [div_le_iff₀ hn_pos]
      have hsq : 384 * (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ≤
          (Real.sqrt (2 * E_kol) * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith only [hdiv2]
      rw [mul_pow, Real.sq_sqrt hE2_pos.le, Real.sq_sqrt hn_pos.le] at hsq
      linarith only [hsq]
    have hcore := close_to_bin_weights_half_core hn2 hδt0 hδt1
      hE2_pos hC_pos F W hdist_FW (fun w₀ Δ hev => hW_cont w₀ Δ (Or.inr hev))
      hηt0 hηt1 hkol_even' hkol_odd' rfl hηt_odd hn_sqrt hn_win hn_pair
    refine ⟨η_true, hηt0, hηt1, hcore.trans ?_⟩
    exact half_kwise_final_combine hk_ge16 hCk_pos hC_pos hε0
      (le_max_left _ _) (le_max_right _ _)
  · push Not at hε4
    refine ⟨1 / 2, by norm_num, by norm_num, (dist_le_one _ _).trans ?_⟩
    have hC32 : 32 ≤ C_kw := le_max_left _ _
    nlinarith [hε4, hC32, hδt0]

end

end Papers.arxiv_2511_14127
