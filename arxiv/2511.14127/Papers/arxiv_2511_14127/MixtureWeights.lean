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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Binomial
import Papers.arxiv_2511_14127.Kolmogorov
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.MixtureWeightsHelper
import Papers.arxiv_2511_14127.Prelim

/-!
# Interior Non-Half Weights and Half-Bias Block Core (Lemma 3.12)

Formalizes the interior non-half regime `γ = a / 2^d ∉ {0, 1/2, 1}` of Lemma 3.12
(`lem_close_to_bin_weights_nonhalf`) and the shared block-averaging core
(`close_to_bin_weights_half_core`) for `γ = 1 / 2`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-! ### Case 2: Interior non-half biases `γ = a / 2^d ∉ {0, 1 / 2, 1}` -/

private lemma nonhalf_poly_bounds {C_kol_d : ℝ} (hC : 0 < C_kol_d) {k : ℕ} (hk : 2 ≤ k) :
    let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
    let E_kol : ℝ := C_kol_d * (Real.log (k : ℝ) / Real.sqrt (k : ℝ))
    let κ : ℝ := Real.sqrt E_kol
    κ * Real.sqrt (Real.log (2 / δ_t)) ≤ (60 ^ 2 * Real.sqrt C_kol_d) * δ_t ∧
      κ ^ 2 ≤ 20 * C_kol_d * δ_t := by
  intro δ_t E_kol κ
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith only [hk_ge2])
  have hEkol_pos : 0 < E_kol := by simp only [E_kol]; positivity
  have hδt_pos : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
  have hlog_δt_le : Real.log (2 / δ_t) ≤ 2 * Real.log (k : ℝ) := by
    have h2k : 2 / δ_t ≤ (k : ℝ) ^ (2 : ℝ) := by
      simp only [δ_t, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ)),
        neg_neg]
      have h1 : (2 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) := by
        have hk1 : (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by simpa using hk_ge2
        exact hk1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge2])
          (by norm_num))
      calc
        2 * (k : ℝ) ^ (1 / 5 : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) * (k : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (k : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hlog := Real.log_le_log (by positivity) h2k
    rwa [Real.log_rpow (by positivity)] at hlog
  constructor
  · have h1 : κ * Real.sqrt (Real.log (2 / δ_t)) ≤
        Real.sqrt (2 * C_kol_d) * (Real.log (k : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ)) := by
      simp only [κ, E_kol]
      rw [← Real.sqrt_mul (by positivity)]
      have hle : C_kol_d * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) * Real.log (2 / δ_t) ≤
          (2 * C_kol_d) * ((Real.log (k : ℝ)) ^ 2 / Real.sqrt (k : ℝ)) := by
        have h1' := mul_le_mul_of_nonneg_left hlog_δt_le
          (show (0 : ℝ) ≤ C_kol_d * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) by positivity)
        refine h1'.trans (le_of_eq (by ring))
      refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlogk_pos.le]
      congr 2
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlog1 := log_pow_div_rpow_le (x := (k : ℝ)) (α := 1 / 20) (by linarith only [hk_ge2])
      (by norm_num) 1
    simp only [pow_one, Nat.cast_one] at hlog1
    have hdiv : Real.log (k : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ) ≤ 20 * δ_t := by
      rw [div_le_iff₀ (by positivity)]
      simp only [δ_t]
      calc
        Real.log (k : ℝ) ≤ (1 / (1 / 20 : ℝ)) * (k : ℝ) ^ (1 / 20 : ℝ) := hlog1
        _ = 20 * ((k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
        _ = 20 * (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hsqrt2 : Real.sqrt (2 * C_kol_d) ≤ 2 * Real.sqrt C_kol_d := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    calc
      κ * Real.sqrt (Real.log (2 / δ_t))
          ≤ (2 * Real.sqrt C_kol_d) * (20 * δ_t) :=
            h1.trans (mul_le_mul hsqrt2 hdiv (by positivity) (by positivity))
      _ ≤ (60 ^ 2 * Real.sqrt C_kol_d) * δ_t := by
            nlinarith only [Real.sqrt_nonneg C_kol_d, hδt_pos]
  · rw [Real.sq_sqrt hEkol_pos.le]
    simp only [E_kol]
    have hlog1 := log_pow_div_rpow_le (x := (k : ℝ)) (α := 3 / 10) (by linarith only [hk_ge2])
      (by norm_num) 1
    simp only [pow_one, Nat.cast_one] at hlog1
    have hdiv : Real.log (k : ℝ) / Real.sqrt (k : ℝ) ≤ 20 * δ_t := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_eq_rpow]
      simp only [δ_t]
      calc
        Real.log (k : ℝ) ≤ (1 / (3 / 10 : ℝ)) * (k : ℝ) ^ (3 / 10 : ℝ) := hlog1
        _ ≤ 20 * (k : ℝ) ^ (3 / 10 : ℝ) := by
              have : (1 / (3 / 10 : ℝ)) ≤ 20 := by norm_num
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = 20 * ((k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
        _ = 20 * (k : ℝ) ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := by ring
    calc
      C_kol_d * (Real.log (k : ℝ) / Real.sqrt (k : ℝ))
          ≤ C_kol_d * (20 * δ_t) := mul_le_mul_of_nonneg_left hdiv hC.le
      _ = 20 * C_kol_d * δ_t := by ring

/-- Lemma 3.12 (`lem:close_to_bin_weights_mixture`), case `γ = a / 2^d ∉ {0, 1 / 2, 1}`:
yields `dist (weightDist F) (binPMF n γ) ≤ C_d * (ε + k ^ (-1/5))` for `n` large in terms of
`d, |ι|, k, M_T, ε`. -/
theorem lem_close_to_bin_weights_nonhalf (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_mix : ℝ, 0 < C_mix ∧
    ∀ (ι_card k M_T : ℕ), 2 ≤ k →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ N₁ : ℕ,
    ∀ {ι : Type*} [Fintype ι], Fintype.card ι ≤ ι_card →
    ∀ {m n : ℕ}, N₁ ≤ n →
    ∀ (a : Fin (2 ^ d + 1)), 1 ≤ (a : ℕ) → (a : ℕ) < 2 ^ d →
      (a : ℝ) / (2 : ℝ) ^ d ≠ 1 / 2 →
    ∀ (w : PMF ι) (f : ι → BitString m → BitString n) (T : ι → Finset (Fin n)),
      (∀ i, IsLocal d (f i)) → (∀ i, (T i).card ≤ M_T) →
      (∀ i, IsKWiseBiased (outputDist (f i)) (T i) k ((a : ℝ) / (2 : ℝ) ^ d)
        (by positivity) ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))) →
    ∀ {D : PMF (BitString n)}, IsSymmetric D →
      (∀ x : BitString n, x ∈ D.support →
        |(weight x : ℝ) - ((a : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)) →
      dist (w.bind fun i => outputDist (f i)) D ≤ ε →
      dist (weightDist (w.bind fun i => outputDist (f i)))
        (binPMF n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt))) ≤
        C_mix * (ε + (k : ℝ) ^ (-(1 / 5 : ℝ))) := by
  obtain ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, hcont_mix⟩ := combine_continuity_mixture d hd
  let C_sm_d : ℝ := max C_cont (32 * (2 : ℝ) ^ (d + 1))
  let C_kol_d : ℝ := 10000001 * (2 : ℝ) ^ d / Real.log 2
  let C_poly : ℝ := 60 ^ 2 * Real.sqrt C_kol_d
  let C_mix : ℝ := max 32 (4 * (2 * C_sm_d + 2) * (30 * C_poly + 200 * C_kol_d + 10))
  refine ⟨C_mix, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro ι_card k M_T hk ε hε0
  -- Choose `N₁` large enough for continuity, `M_T / √n ≤ 1 / √k`, and interior Hoeffding window.
  let δ_t : ℝ := (k : ℝ) ^ (-(1 / 5 : ℝ))
  let E_kol : ℝ := C_kol_d * (Real.log (k : ℝ) / Real.sqrt (k : ℝ))
  let κ : ℝ := Real.sqrt E_kol
  let N_exp : ℕ := Nat.ceil (Real.log (max 2 ((ι_card : ℝ) / ε)) / c_exp) + 2
  let N_mt : ℕ := Nat.ceil ((4 * (M_T : ℝ) * (2 : ℝ) ^ (d + 1) * Real.sqrt (k : ℝ)) ^ 2) + 2
  let N_win : ℕ := Nat.ceil (((2 : ℝ) ^ (d + 3) *
    (Real.sqrt (Real.log (2 / δ_t) / 2) + 4 * κ + 2)) ^ 2) +
    Nat.ceil (1 / (κ ^ 2 + 1 / (k : ℝ))) + 2 ^ (d + 4)
  refine ⟨max (max N₀ N_exp) (max N_mt N_win), ?_⟩
  intro ι _ hcard_le m n hnN₁ a ha1 ha2 hne_half w f T hf hT hD D hDsym hDsupp hdist_FD
  classical
  let γ : ℝ := (a : ℝ) / (2 : ℝ) ^ d
  have hγ0 : 0 < γ := by simp only [γ]; positivity
  have hγ1 : γ < 1 := by
    simp only [γ]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast ha2)
  let F := w.bind fun i => outputDist (f i)
  -- Trivial if `ε ≥ 1 / 4` (since `dist ≤ 1 ≤ 4 * ε ≤ C_mix * ε`).
  by_cases hε4 : ε < 1 / 4
  · have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN₁
    have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN₁
    have hn_mt : N_mt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN₁
    have hn_win : N_win ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN₁
    have hn1 : 1 ≤ n := by have : 2 ^ (d + 4) ≤ N_win := le_add_left le_rfl; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    -- Exponential bounds for `combine_continuity_mixture`.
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
      · have hι_pos : (0 : ℝ) < (ι_card : ℝ) := by
          have : 1 ≤ ι_card := by omega
          positivity
        have hinv : Real.exp (-c_exp * (n : ℝ)) ≤ ε / (ι_card : ℝ) := by
          refine hexp_bd.trans ?_
          rw [show ε / (ι_card : ℝ) = ((ι_card : ℝ) / ε)⁻¹ by rw [inv_div]]
          exact inv_anti₀ (div_pos hι_pos hε0) (le_max_right _ _)
        calc
          (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ))
              ≤ (ι_card : ℝ) * (ε / (ι_card : ℝ)) :=
                mul_le_mul (by exact_mod_cast hcard_le) hinv (Real.exp_nonneg _) hι_pos.le
          _ = ε := mul_div_cancel₀ ε hι_pos.ne'
    obtain ⟨W, hdist_FW, hW_cont⟩ :=
      hcont_mix hnN₀ a ha1 ha2 w f hf hDsym hDsupp hε0 hε4 hexp_half hcard_exp hdist_FD
    -- Dyadic lower bounds on `γ, 1 - γ, min γ (1 - γ), γ(1 - γ)`.
    have hγ_lb : 1 / (2 : ℝ) ^ d ≤ γ := by
      simp only [γ]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha1) (by positivity)
    have h1mγ_lb : 1 / (2 : ℝ) ^ d ≤ 1 - γ := by
      have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
        have : (a : ℕ) + 1 ≤ 2 ^ d := ha2
        have hcast : ((a : ℕ) : ℝ) + 1 ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      simp only [γ]
      rw [one_sub_div (by positivity : (2 : ℝ) ^ d ≠ 0)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmin_lb : 1 / (2 : ℝ) ^ d ≤ min γ (1 - γ) := le_min hγ_lb h1mγ_lb
    have hprod_lb : 1 / (2 : ℝ) ^ (d + 1) ≤ γ * (1 - γ) := by
      have hmax : 1 / 2 ≤ max γ (1 - γ) := by
        rcases le_total γ (1 / 2) with h | h
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans h (le_max_left _ _)
      have hmul : γ * (1 - γ) = min γ (1 - γ) * max γ (1 - γ) := by
        rcases le_total γ (1 - γ) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      rw [hmul, pow_succ]
      calc
        1 / ((2 : ℝ) ^ d * 2) = (1 / (2 : ℝ) ^ d) * (1 / 2) := by ring
        _ ≤ min γ (1 - γ) * max γ (1 - γ) :=
            mul_le_mul hmin_lb hmax (by norm_num) (le_trans (by positivity) hmin_lb)
    -- Kolmogorov bound for `F` against `binPMF n γ`: `≤ E_kol`.
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hEkol_pos : 0 < E_kol := by
      simp only [E_kol, C_kol_d]; positivity
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hEkol_pos
    have hkol_F : ∀ t : ℝ,
        |((weightDist F).toOuterMeasure {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal -
          ((binPMF n γ hγ0.le hγ1.le).toOuterMeasure
            {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal| ≤ E_kol := by
      intro t
      have h1 := prop_kol_dist_general hn1 hk hγ0 hγ1 w (fun i => outputDist (f i)) T hT hD t
      have hrewF : ((weightDist F).toOuterMeasure {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal =
          (F.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := by
        rw [weightDist_toOuterMeasure]; rfl
      have hrewB : ((binPMF n γ hγ0.le hγ1.le).toOuterMeasure
            {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal =
          ((biasedProduct n γ hγ0.le hγ1.le).toOuterMeasure
            {x | t ≤ (weight x : ℝ)}).toReal := by
        rw [binPMF_toOuterMeasure]; rfl
      rw [hrewF, hrewB]
      refine h1.trans ?_
      -- Term 1: `4 * M_T / √(γ(1-γ)n) ≤ 1 / √k ≤ (2^d / log 2) * (log k / √k)`.
      have hmt_term : 4 * (M_T : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≤
          (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by
        have hsqrt_prod : Real.sqrt ((n : ℝ) / (2 : ℝ) ^ (d + 1)) ≤
            Real.sqrt (γ * (1 - γ) * (n : ℝ)) :=
          Real.sqrt_le_sqrt (by
            have hmul := mul_le_mul_of_nonneg_right hprod_lb hn_pos.le
            rw [one_div_mul_eq_div] at hmul; exact hmul)
        have hsqrt_2d : Real.sqrt ((2 : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ (d + 1) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
          nlinarith only [hge1]
        have hsn_ge : 4 * (M_T : ℝ) * (2 : ℝ) ^ (d + 1) * Real.sqrt (k : ℝ) ≤
            Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) hn_pos.le]
          have hceil_le : Nat.ceil ((4 * (M_T : ℝ) * (2 : ℝ) ^ (d + 1) *
              Real.sqrt (k : ℝ)) ^ 2) ≤ n := le_trans (Nat.le_add_right _ 2) hn_mt
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
        have h4mt : 4 * (M_T : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≤
            1 / Real.sqrt (k : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_pos.mpr (by positivity)),
            one_mul]
          have hlb : Real.sqrt (n : ℝ) / (2 : ℝ) ^ (d + 1) ≤
              Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
            refine le_trans ?_ hsqrt_prod
            rw [Real.sqrt_div hn_pos.le]
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsqrt_2d
          have hdiv := div_le_div_of_nonneg_right hsn_ge (by positivity : (0 : ℝ) ≤
            (2 : ℝ) ^ (d + 1))
          have hrew : 4 * (M_T : ℝ) * (2 : ℝ) ^ (d + 1) * Real.sqrt (k : ℝ) / (2 : ℝ) ^ (d + 1) =
              4 * (M_T : ℝ) * Real.sqrt (k : ℝ) := by
            field_simp [show (2 : ℝ) ^ (d + 1) ≠ 0 by positivity]
          rw [hrew] at hdiv
          exact hdiv.trans hlb
        refine h4mt.trans ?_
        have hlog2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
        have h1le : 1 ≤ (2 : ℝ) ^ d * (Real.log (k : ℝ) / Real.log 2) := by
          have h2d1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          have hl1 : 1 ≤ Real.log (k : ℝ) / Real.log 2 :=
            (one_le_div (Real.log_pos (by norm_num))).mpr hlog2
          nlinarith only [h2d1, hl1]
        have hrew : (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
            ((2 : ℝ) ^ d * (Real.log (k : ℝ) / Real.log 2)) * (1 / Real.sqrt (k : ℝ)) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) h1le
      -- Term 2: `10^7 log₂ k / (√k √(min γ (1 - γ))) ≤ 10^7 * 2^d / log 2 * (log k / √k)`.
      have hkol_term : 10000000 * Real.logb 2 (k : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) ≤
          10000000 * (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by
        rw [Real.logb]
        have hmin_sqrt : 1 / (2 : ℝ) ^ d ≤ Real.sqrt (min γ (1 - γ)) := by
          have h1 : 1 / (2 : ℝ) ^ d ≤ Real.sqrt (1 / (2 : ℝ) ^ d) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            have hle1 : 1 / (2 : ℝ) ^ d ≤ 1 :=
              (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
            nlinarith only [hle1, show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d by positivity]
          exact h1.trans (Real.sqrt_le_sqrt hmin_lb)
        have hrew : 10000000 * (Real.log (k : ℝ) / Real.log 2) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) =
            (10000000 / Real.sqrt (min γ (1 - γ))) *
              (Real.log (k : ℝ) / (Real.log 2 * Real.sqrt (k : ℝ))) := by ring
        have hrew2 : 10000000 * (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
            (10000000 * (2 : ℝ) ^ d) *
              (Real.log (k : ℝ) / (Real.log 2 * Real.sqrt (k : ℝ))) := by ring
        rw [hrew, hrew2]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlogk_pos.le
          (mul_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)))
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hmin_lb))]
        have := mul_le_mul_of_nonneg_left hmin_sqrt (by positivity : (0 : ℝ) ≤
          10000000 * (2 : ℝ) ^ d)
        simpa [mul_div_cancel₀ _ (show (2 : ℝ) ^ d ≠ 0 by positivity)] using this
      simp only [E_kol, C_kol_d]
      have hsum_eq : (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) +
          10000000 * (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
          10000001 * (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) := by ring
      linarith only [hmt_term, hkol_term, hsum_eq]
    -- Set up block-averaging parameters (`s = 1`, `r₀ = 0`).
    have hδt_pos : 0 < δ_t := Real.rpow_pos_of_pos (by positivity) _
    have hδt_le1 : δ_t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge2])
      (by norm_num)
    have hlog_δt_pos : 0 < Real.log (2 / δ_t) :=
      Real.log_pos ((one_lt_div hδt_pos).mpr (by linarith only [hδt_le1]))
    let R_win : ℝ := Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2)
    let L : ℕ := max 1 (Nat.ceil (κ * Real.sqrt (n : ℝ)))
    have hL1 : 1 ≤ L := le_max_left _ _
    have hκsn_ge_half : 1 / 2 ≤ κ * Real.sqrt (n : ℝ) := by
      have hceil_le : Nat.ceil (1 / (κ ^ 2 + 1 / (k : ℝ))) ≤ n :=
        le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hn_win
      have hsq : 1 / (κ ^ 2 + 1 / (k : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have h1 : 1 ≤ (κ ^ 2 + 1 / (k : ℝ)) * (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hsq
      have hκ2_ge : 1 / (k : ℝ) ≤ κ ^ 2 := by
        rw [Real.sq_sqrt hEkol_pos.le]
        simp only [E_kol, C_kol_d]
        have hlog2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
        have h1k : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
            (by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hk_ge2])
        have hbig : 1 ≤ 10000001 * (2 : ℝ) ^ d * (Real.log (k : ℝ) / Real.log 2) := by
          have h2d1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          have hl1 : 1 ≤ Real.log (k : ℝ) / Real.log 2 :=
            (one_le_div (Real.log_pos (by norm_num))).mpr hlog2
          nlinarith only [h2d1, hl1]
        have hrew : 10000001 * (2 : ℝ) ^ d / Real.log 2 * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
            (10000001 * (2 : ℝ) ^ d * (Real.log (k : ℝ) / Real.log 2)) * (1 / Real.sqrt (k : ℝ))
              := by
          ring
        rw [hrew]
        exact h1k.trans (le_mul_of_one_le_left (by positivity) hbig)
      have h2 : 1 / 2 ≤ κ ^ 2 * (n : ℝ) := by nlinarith only [h1, hκ2_ge, hn_pos]
      have h3 : (1 / 2 : ℝ) ^ 2 ≤ (κ * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith only [h2]
      nlinarith only [h3, mul_nonneg hκ_pos.le (Real.sqrt_nonneg (n : ℝ))]
    have hL_ge : κ * Real.sqrt (n : ℝ) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (κ * Real.sqrt (n : ℝ))))
    have hL_le : (L : ℝ) ≤ 3 * κ * Real.sqrt (n : ℝ) := by
      have hc : (Nat.ceil (κ * Real.sqrt (n : ℝ)) : ℝ) ≤ κ * Real.sqrt (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hmax : (L : ℝ) = max 1 (Nat.ceil (κ * Real.sqrt (n : ℝ)) : ℝ) := by
        simp [L, Nat.cast_max]
      rw [hmax, max_le_iff]
      constructor <;> linarith only [hc, hκsn_ge_half]
    -- Window `[A, B)` sits strictly inside `[0, n]`.
    have hwin_room : R_win + (L : ℝ) + 2 ≤ min γ (1 - γ) * (n : ℝ) / 2 := by
      have hsn_ge : (2 : ℝ) ^ (d + 3) * (Real.sqrt (Real.log (2 / δ_t) / 2) + 4 * κ + 2) ≤
          Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        have hceil_le : Nat.ceil (((2 : ℝ) ^ (d + 3) *
            (Real.sqrt (Real.log (2 / δ_t) / 2) + 4 * κ + 2)) ^ 2) ≤ n :=
          le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hn_win
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      have hR_eq : R_win = Real.sqrt (Real.log (2 / δ_t) / 2) * Real.sqrt (n : ℝ) := by
        simp only [R_win, show (n : ℝ) * Real.log (2 / δ_t) / 2 =
          (Real.log (2 / δ_t) / 2) * (n : ℝ) by ring]
        exact Real.sqrt_mul (by positivity) _
      have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn1
      have hsum_le : R_win + (L : ℝ) + 2 ≤
          (Real.sqrt (Real.log (2 / δ_t) / 2) + 4 * κ + 2) * Real.sqrt (n : ℝ) := by
        nlinarith only [hR_eq, hL_le, hsn1, hκ_pos]
      have hmul := mul_le_mul_of_nonneg_right hsn_ge (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      have h2d : (2 : ℝ) ^ (d + 3) = 8 * (2 : ℝ) ^ d := by rw [pow_add]; ring
      have hmin_n : (n : ℝ) / (2 * (2 : ℝ) ^ d) ≤ min γ (1 - γ) * (n : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_right hmin_lb hn_pos.le
        rw [one_div_mul_eq_div] at this
        have := div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)
        simpa [div_div, mul_comm (2 : ℝ)] using this
      have hstep : (Real.sqrt (Real.log (2 / δ_t) / 2) + 4 * κ + 2) * Real.sqrt (n : ℝ) ≤
          (n : ℝ) / (2 * (2 : ℝ) ^ d) := by
        rw [le_div_iff₀ (by positivity)]
        rw [h2d] at hmul
        nlinarith only [hmul, show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
      linarith only [hsum_le, hstep, hmin_n]
    have hlo_nn : 0 ≤ γ * (n : ℝ) - R_win := by
      have hml : min γ (1 - γ) ≤ γ := min_le_left _ _
      nlinarith only [hwin_room, hL_ge, hκ_pos, Real.sqrt_nonneg (n : ℝ), hml, hn_pos, hγ0]
    let A : ℕ := Nat.floor (γ * (n : ℝ) - R_win)
    let M_blk : ℕ := Nat.ceil ((2 * R_win + 1) / (L : ℝ))
    have hA_le : (A : ℝ) ≤ γ * (n : ℝ) - R_win := Nat.floor_le hlo_nn
    have hA_gt : γ * (n : ℝ) - R_win - 1 < (A : ℝ) := by
      have h1 := Nat.lt_floor_add_one (γ * (n : ℝ) - R_win); linarith only [h1]
    have hM_ge : (2 * R_win + 1) / (L : ℝ) ≤ (M_blk : ℝ) := Nat.le_ceil _
    have hM_le : (M_blk : ℝ) ≤ (2 * R_win + 1) / (L : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hB_ge : γ * (n : ℝ) + R_win ≤ (A : ℝ) + (M_blk : ℝ) * (L : ℝ) := by
      have h1 : 2 * R_win + 1 ≤ (M_blk : ℝ) * (L : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hM_ge
      linarith only [h1, hA_gt]
    have hB_le : A + M_blk * (1 * L) ≤ n + 1 := by
      have hBr : ((A + M_blk * (1 * L) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        have h1 : (M_blk : ℝ) * (L : ℝ) ≤ 2 * R_win + 1 + (L : ℝ) := by
          have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ (L : ℝ))
          rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
        have h2 : γ * (n : ℝ) + min γ (1 - γ) * (n : ℝ) ≤ (n : ℝ) := by
          have hmr : min γ (1 - γ) ≤ 1 - γ := min_le_right _ _
          nlinarith only [hmr, hn_pos]
        nlinarith only [hA_le, h1, hwin_room, h2]
      have hnat : A + M_blk * (1 * L) ≤ n := by exact_mod_cast hBr
      omega
    -- Apply `l1_sub_le_of_step_smooth_blocks` to `p = weightDist W`, `q = binPMF n γ`.
    let p : Fin (n + 1) → ℝ := fun k => (weightDist W k).toReal
    let q : Fin (n + 1) → ℝ := fun k => (binPMF n γ hγ0.le hγ1.le k).toReal
    let e : Fin (n + 1) → ℝ := fun k => |(weightDist W k).toReal - (weightDist F k).toReal|
    have hp_sm : ∀ u v : Fin (n + 1), u.1 % 1 = 0 → v.1 % 1 = 0 →
        |p u - p v| ≤ (C_sm_d / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by
      intro u v _ _
      have hW_eq : ∀ z : Fin (n + 1),
          p z = (W.toOuterMeasure {x | (weight x : ℤ) = (z : ℤ)}).toReal := fun z => by
        simp only [p, weightDist_apply, toOuterMeasure_apply_toReal]
        rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : z = weightFin x ↔ (weight x : ℤ) = (z : ℤ) := by
          simp [weightFin_val, Fin.ext_iff, eq_comm]
        simp only [Set.mem_ofPred_eq, hiff]
        split_ifs <;> simp
      rw [hW_eq u, hW_eq v]
      have h1 := hW_cont (u : ℤ) ((v : ℤ) - (u : ℤ)) (Or.inl hne_half)
      have hadd : (u : ℤ) + ((v : ℤ) - (u : ℤ)) = (v : ℤ) := by ring
      rw [hadd] at h1
      refine h1.trans ?_
      have habs : |(((v : ℤ) - (u : ℤ) : ℤ) : ℝ)| = |(u : ℝ) - (v : ℝ)| := by
        push_cast; exact abs_sub_comm _ _
      rw [habs, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le) (abs_nonneg _)
    have hq_sm : ∀ u v : Fin (n + 1), u.1 % 1 = 0 → v.1 % 1 = 0 →
        |q u - q v| ≤ (C_sm_d / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by
      intro u v _ _
      have h1 := abs_binPMF_sub_le hn1 hγ0 hγ1 u v
      refine h1.trans ?_
      rw [abs_sub_comm (v : ℝ) (u : ℝ)]
      have hden : 32 / (γ * (1 - γ) * (n : ℝ)) ≤ C_sm_d / (n : ℝ) := by
        have h1' : 32 / (γ * (1 - γ) * (n : ℝ)) ≤
            32 / ((1 / (2 : ℝ) ^ (d + 1)) * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_right hprod_lb hn_pos.le)
        refine h1'.trans ?_
        rw [show 32 / (1 / (2 : ℝ) ^ (d + 1) * (n : ℝ)) =
            (32 * (2 : ℝ) ^ (d + 1)) / (n : ℝ) by field_simp]
        exact div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le
      have hrew : 32 * |(u : ℝ) - (v : ℝ)| / (γ * (1 - γ) * (n : ℝ)) =
          (32 / (γ * (1 - γ) * (n : ℝ))) * |(u : ℝ) - (v : ℝ)| := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hden (abs_nonneg _)
    have hblock_int : ∀ j : Fin M_blk,
        let lo : ℕ := A + j.1 * (1 * L)
        let hi : ℕ := lo + 1 * L
        let J : Finset (Fin (n + 1)) :=
          Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < hi ∧ w.1 % 1 = 0
        |(∑ w ∈ J, p w) - (∑ w ∈ J, q w)| ≤ 2 * E_kol + ∑ w ∈ J, e w := by
      intro j lo hi J
      have hJ_eq : ∀ R : PMF (Fin (n + 1)),
          ∑ w ∈ J, (R w).toReal =
            (R.toOuterMeasure {w | (lo : ℝ) ≤ (w : ℝ)}).toReal -
            (R.toOuterMeasure {w | (hi : ℝ) ≤ (w : ℝ)}).toReal := fun R => by
        rw [prob_ge_sub_prob_ge R (fun w : Fin (n + 1) => (w : ℝ)) (by exact_mod_cast (show lo ≤
          hi by omega)), toOuterMeasure_apply_toReal, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : (lo ≤ w.1 ∧ w.1 < hi ∧ w.1 % 1 = 0) ↔
            w ∈ ({x : Fin (n + 1) | (lo : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (hi : ℝ)} : Set _) := by
          simp [Nat.cast_le, Nat.cast_lt, Nat.mod_one]
        by_cases h : lo ≤ w.1 ∧ w.1 < hi ∧ w.1 % 1 = 0
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      have htri : |(∑ w ∈ J, p w) - (∑ w ∈ J, q w)| ≤
          |(∑ w ∈ J, p w) - (∑ w ∈ J, (weightDist F w).toReal)| +
          |(∑ w ∈ J, (weightDist F w).toReal) - (∑ w ∈ J, q w)| := abs_sub_le _ _ _
      have h1 : |(∑ w ∈ J, p w) - (∑ w ∈ J, (weightDist F w).toReal)| ≤ ∑ w ∈ J, e w := by
        rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      have h2 : |(∑ w ∈ J, (weightDist F w).toReal) - (∑ w ∈ J, q w)| ≤ 2 * E_kol := by
        rw [hJ_eq (weightDist F), hJ_eq (binPMF n γ hγ0.le hγ1.le)]
        have hlo := hkol_F (lo : ℝ)
        have hhi := hkol_F (hi : ℝ)
        have hrew : (((weightDist F).toOuterMeasure {w | (lo : ℝ) ≤ (w : ℝ)}).toReal -
            ((weightDist F).toOuterMeasure {w | (hi : ℝ) ≤ (w : ℝ)}).toReal) -
          (((binPMF n γ hγ0.le hγ1.le).toOuterMeasure {w | (lo : ℝ) ≤ (w : ℝ)}).toReal -
            ((binPMF n γ hγ0.le hγ1.le).toOuterMeasure {w | (hi : ℝ) ≤ (w : ℝ)}).toReal) =
          (((weightDist F).toOuterMeasure {w | (lo : ℝ) ≤ (w : ℝ)}).toReal -
            ((binPMF n γ hγ0.le hγ1.le).toOuterMeasure {w | (lo : ℝ) ≤ (w : ℝ)}).toReal) -
          (((weightDist F).toOuterMeasure {w | (hi : ℝ) ≤ (w : ℝ)}).toReal -
            ((binPMF n γ hγ0.le hγ1.le).toOuterMeasure {w | (hi : ℝ) ≤ (w : ℝ)}).toReal) := by ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith only [hlo, hhi])
      linarith only [htri, h1, h2]
    have hl1 := l1_sub_le_of_step_smooth_blocks (n := n) (s := 1) (r₀ := 0) (A := A) (L := L)
      (M_blk := M_blk) le_rfl (by norm_num) hL1 (Nat.mod_one A) hB_le p q e
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (fun _ => abs_nonneg _)
      (fun w h => absurd (Nat.mod_one w.1) h) (fun w h => absurd (Nat.mod_one w.1) h)
      (div_nonneg (le_trans hC_pos.le (le_max_left _ _)) hn_pos.le) hp_sm hq_sm hblock_int
    dsimp only at hl1
    let B : ℕ := A + M_blk * (1 * L)
    let Ext : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun w : Fin (n + 1) => w.1 < A ∨ B ≤ w.1
    -- Exterior tail for `q = binPMF n γ`: `≤ δ_t`.
    have hq_ext : ∑ w ∈ Ext, q w ≤ δ_t := by
      have hhoeff := binPMF_hoeffding_two_sided hn1 hγ0.le hγ1.le (δ := R_win / (n : ℝ))
        (by positivity)
      have hexp_eq : 2 * Real.exp (-(2 * (n : ℝ) * (R_win / (n : ℝ)) ^ 2)) = δ_t := by
        have hsq : 2 * (n : ℝ) * (R_win / (n : ℝ)) ^ 2 = Real.log (2 / δ_t) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne']
        rw [hsq, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hδt_pos.ne']
      rw [hexp_eq] at hhoeff
      refine le_trans ?_ hhoeff
      rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : w.1 < A ∨ B ≤ w.1
      · have hmem : w ∈ ({k : Fin (n + 1) | R_win / (n : ℝ) ≤
        |(k : ℝ) / (n : ℝ) - γ|} : Set _) := by
          simp only [Set.mem_ofPred_eq]
          rw [div_le_iff₀ hn_pos]
          have habs : |(w : ℝ) / (n : ℝ) - γ| * (n : ℝ) = |(w : ℝ) - γ * (n : ℝ)| := by
            calc
              |(w : ℝ) / (n : ℝ) - γ| * (n : ℝ)
                  = |(w : ℝ) / (n : ℝ) - γ| * |(n : ℝ)| := by rw [abs_of_pos hn_pos]
              _ = |((w : ℝ) / (n : ℝ) - γ) * (n : ℝ)| := (abs_mul _ _).symm
              _ = |(w : ℝ) - γ * (n : ℝ)| := by rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
          rw [habs]
          rcases hw with hlt | hge
          · have hlt' : (w : ℝ) < (A : ℝ) := by exact_mod_cast hlt
            exact (neg_le_abs _).trans' (by linarith only [hA_le, hlt'])
          · have hBcast : (A : ℝ) + (M_blk : ℝ) * (L : ℝ) ≤ (w : ℝ) := by
              have : A + M_blk * L ≤ w.1 := by simpa [B] using hge
              exact_mod_cast this
            exact (le_abs_self _).trans' (by linarith only [hB_ge, hBcast])
        simp only [hw, hmem, ↓reduceIte, q, le_rfl]
      · simp only [hw, ↓reduceIte]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    -- Exterior tail for `p = weightDist W`: `≤ δ_t + 2 * E_kol + ∑ e`.
    have hp_ext : ∑ w ∈ Ext, p w ≤ δ_t + 2 * E_kol + ∑ w : Fin (n + 1), e w := by
      have hdisj_ext : Disjoint (Finset.univ.filter fun w : Fin (n + 1) => w.1 < A)
          (Finset.univ.filter fun w : Fin (n + 1) => B ≤ w.1) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        have : A ≤ B := Nat.le_add_right _ _
        omega
      have hext_union : Ext = (Finset.univ.filter fun w : Fin (n + 1) => w.1 < A) ∪
          (Finset.univ.filter fun w : Fin (n + 1) => B ≤ w.1) := by
        ext w; simp [Ext]
      have hp_le_F : ∑ w ∈ Ext, p w ≤ (∑ w ∈ Ext, (weightDist F w).toReal) +
          ∑ w : Fin (n + 1), e w := by
        have h1 : (∑ w ∈ Ext, p w) - (∑ w ∈ Ext, (weightDist F w).toReal) ≤
            ∑ w ∈ Ext, e w := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun w _ => le_abs_self _
        have h2 : ∑ w ∈ Ext, e w ≤ ∑ w : Fin (n + 1), e w :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
        linarith only [h1, h2]
      have hF_ext : ∑ w ∈ Ext, (weightDist F w).toReal ≤ (∑ w ∈ Ext, q w) + 2 * E_kol := by
        rw [hext_union, Finset.sum_union hdisj_ext, Finset.sum_union hdisj_ext]
        have hlt_eq : ∀ R : PMF (Fin (n + 1)),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 < A), (R w).toReal =
            1 - (R.toOuterMeasure {w | (A : ℝ) ≤ (w : ℝ)}).toReal := fun R => by
          have hc := toOuterMeasure_toReal_add_compl R {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}
          have hcomp : (R.toOuterMeasure ({w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)} : Set _)ᶜ).toReal =
              ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 < A), (R w).toReal := by
            rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hiff : w ∈ ({x : Fin (n + 1) | (A : ℝ) ≤ (x : ℝ)} : Set _)ᶜ ↔ w.1 < A := by
              simp [Nat.cast_le]
            simp only [hiff]
          linarith only [hc, hcomp]
        have hge_eq : ∀ R : PMF (Fin (n + 1)),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => B ≤ w.1), (R w).toReal =
            (R.toOuterMeasure {w | (B : ℝ) ≤ (w : ℝ)}).toReal := fun R => by
          rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : B ≤ w.1 ↔ w ∈ ({x : Fin (n + 1) | (B : ℝ) ≤ (x : ℝ)} : Set _) := by
            simp [Nat.cast_le]
          simp only [hiff]
        rw [hlt_eq (weightDist F), hlt_eq (binPMF n γ hγ0.le hγ1.le),
          hge_eq (weightDist F), hge_eq (binPMF n γ hγ0.le hγ1.le)]
        linarith only [(abs_le.mp (hkol_F (A : ℝ))).1, (abs_le.mp (hkol_F (B : ℝ))).2]
      linarith only [hp_le_F, hF_ext, hq_ext]
    -- Assemble all bounds and show `κ * √(log (2 / δ_t)) ≤ C_poly * δ_t`.
    have he_sum : ∑ w : Fin (n + 1), e w ≤ 8 * ε := by
      have h1 : ∑ w : Fin (n + 1), e w = 2 * dist (weightDist W) (weightDist F) := by
        rw [dist_eq]; ring
      have h2 : dist (weightDist W) (weightDist F) ≤ dist W F := dist_map_le W F weightFin
      rw [dist_comm W F] at h2
      linarith only [h1, h2, hdist_FW]
    have hM_term : (M_blk : ℝ) * (2 * (C_sm_d / (n : ℝ)) * (1 : ℝ) * (L : ℝ) ^ 2 + 2 * E_kol) ≤
        (2 * C_sm_d + 2) * (27 * (κ * Real.sqrt (Real.log (2 / δ_t))) + 9 * κ ^ 2) := by
      have hL2n : (L : ℝ) ^ 2 / (n : ℝ) ≤ 9 * κ ^ 2 := by
        have h1 : (L : ℝ) ^ 2 ≤ (3 * κ * Real.sqrt (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1
        rw [div_le_iff₀ hn_pos]; linarith only [h1]
      have hinner : 2 * (C_sm_d / (n : ℝ)) * (1 : ℝ) * (L : ℝ) ^ 2 + 2 * E_kol ≤
          (2 * C_sm_d + 2) * (9 * κ ^ 2) := by
        have hEeq : E_kol = κ ^ 2 := (Real.sq_sqrt hEkol_pos.le).symm
        have hrew : 2 * (C_sm_d / (n : ℝ)) * 1 * (L : ℝ) ^ 2 =
            2 * C_sm_d * ((L : ℝ) ^ 2 / (n : ℝ)) := by ring
        rw [hrew, hEeq]
        have hCsm_nn : 0 ≤ C_sm_d := le_trans hC_pos.le (le_max_left _ _)
        nlinarith only [hL2n, hCsm_nn, sq_nonneg κ]
      have hM_bound : (M_blk : ℝ) ≤ 3 * Real.sqrt (Real.log (2 / δ_t)) / κ + 1 := by
        have hR_le : R_win ≤ Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
          simp only [R_win]
          rw [show (n : ℝ) * Real.log (2 / δ_t) / 2 = (Real.log (2 / δ_t) / 2) * (n : ℝ) by ring,
            Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by linarith only [hlog_δt_pos])) (Real.sqrt_nonneg _)
        have h1le : 1 ≤ Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
          have hl : 1 ≤ 2 * Real.log (2 / δ_t) := by
            have h2le : 2 ≤ 2 / δ_t := by rw [le_div_iff₀ hδt_pos]; linarith only [hδt_le1]
            have hlog2_lb : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 :=
              Real.one_sub_inv_le_log_of_pos (by norm_num)
            have hlog_mono := Real.log_le_log (by norm_num) h2le
            linarith only [hlog_mono, hlog2_lb]
          have hsn : 2 ≤ Real.sqrt (n : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hn_pos.le]
            have h4le : 4 ≤ 2 ^ (d + 4) := by
              have hpow : 2 ^ 2 ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have h2d_le : 2 ^ (d + 4) ≤ n := le_trans (Nat.le_add_left _ _) hn_win
            exact_mod_cast (le_trans h4le h2d_le)
          have hsq : 1 ^ 2 ≤ (Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hlog_δt_pos.le, Real.sq_sqrt hn_pos.le]
            have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
              have h2sq : (2 : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) hsn 2
              rw [Real.sq_sqrt hn_pos.le] at h2sq
              linarith only [h2sq]
            nlinarith only [hl, hn4]
          nlinarith only [hsq,
            mul_nonneg (Real.sqrt_nonneg (Real.log (2 / δ_t))) (Real.sqrt_nonneg (n : ℝ))]
        refine hM_le.trans ?_
        have hnum : 2 * R_win + 1 ≤ 3 * Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
          linarith only [hR_le, h1le]
        have hdiv : (2 * R_win + 1) / (L : ℝ) ≤
            (3 * Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ)) / (κ * Real.sqrt (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hL_ge
        rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
        linarith only [hdiv]
      calc
        (M_blk : ℝ) * (2 * (C_sm_d / (n : ℝ)) * 1 * (L : ℝ) ^ 2 + 2 * E_kol)
            ≤ (3 * Real.sqrt (Real.log (2 / δ_t)) / κ + 1) * ((2 * C_sm_d + 2) * (9 * κ ^ 2)) :=
              mul_le_mul hM_bound hinner (by positivity) (by positivity)
        _ = (2 * C_sm_d + 2) * (27 * (κ * Real.sqrt (Real.log (2 / δ_t))) + 9 * κ ^ 2) := by
              field_simp [hκ_pos.ne']; ring
    have hCkol_pos : 0 < C_kol_d := by simp only [C_kol_d]; positivity
    obtain ⟨hκ_log, hκ2_le⟩ := nonhalf_poly_bounds hCkol_pos hk
    change κ * Real.sqrt (Real.log (2 / δ_t)) ≤ C_poly * δ_t at hκ_log
    change κ ^ 2 ≤ 20 * C_kol_d * δ_t at hκ2_le
    have hdist_WB : dist (weightDist W) (binPMF n γ hγ0.le hγ1.le) =
        (∑ w : Fin (n + 1), |p w - q w|) / 2 := dist_eq _ _
    have htri := dist_triangle (weightDist F) (weightDist W) (binPMF n γ hγ0.le hγ1.le)
    have hFW_wt : dist (weightDist F) (weightDist W) ≤ 4 * ε :=
      (dist_map_le F W weightFin).trans hdist_FW
    have hCsm_pos : 0 < C_sm_d := lt_of_lt_of_le hC_pos (le_max_left _ _)
    have hCpoly_nn : 0 ≤ C_poly := by simp only [C_poly]; positivity
    have hCmix_ge1 : 32 ≤ C_mix := le_max_left _ _
    have hCmix_ge2 : 4 * (2 * C_sm_d + 2) * (30 * C_poly + 200 * C_kol_d + 10) ≤ C_mix :=
      le_max_right _ _
    have hEeq : E_kol = κ ^ 2 := (Real.sq_sqrt hEkol_pos.le).symm
    have hcomb : dist (weightDist F) (binPMF n γ hγ0.le hγ1.le) ≤
        12 * ε + (2 + 20 * C_kol_d + (2 * C_sm_d + 2) * (27 * C_poly + 180 * C_kol_d)) * δ_t := by
      have hsub1 : (2 * C_sm_d + 2) * (27 * (κ * Real.sqrt (Real.log (2 / δ_t))) + 9 * κ ^ 2) ≤
          (2 * C_sm_d + 2) * (27 * (C_poly * δ_t) + 9 * (20 * C_kol_d * δ_t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hκ_log, hκ2_le]) (by linarith only [hCsm_pos])
      have hl1' : ∑ w : Fin (n + 1), |p w - q w| ≤
          (∑ w ∈ Ext, p w) + (∑ w ∈ Ext, q w) +
          (M_blk : ℝ) * (2 * (C_sm_d / (n : ℝ)) * 1 * (L : ℝ) ^ 2 + 2 * E_kol) +
          ∑ w : Fin (n + 1), e w := by
        simpa only [Nat.cast_one] using hl1
      have hM_nn : 0 ≤ (2 * C_sm_d + 2) * (27 * C_poly + 180 * C_kol_d) * δ_t := by positivity
      have h2_eq : (2 * C_sm_d + 2) * (27 * (C_poly * δ_t) + 9 * (20 * C_kol_d * δ_t)) =
          (2 * C_sm_d + 2) * (27 * C_poly + 180 * C_kol_d) * δ_t := by ring
      linarith only [htri, hFW_wt, hdist_WB, hl1', hq_ext, hp_ext, he_sum, hM_term, hsub1,
        hEeq, hκ2_le, hδt_pos, hM_nn, h2_eq]
    have hcoeff_le : 2 + 20 * C_kol_d + (2 * C_sm_d + 2) * (27 * C_poly + 180 * C_kol_d) ≤
      C_mix := by
      nlinarith only [hCmix_ge2, hCsm_pos, hCkol_pos, hCpoly_nn]
    nlinarith only [hcomb, hcoeff_le, hCmix_ge1, hε0, hδt_pos]
  · -- `ε ≥ 1 / 4`: `dist ≤ 1 ≤ 4 * ε ≤ C_mix * (ε + δ_t)`.
    push Not at hε4
    have hle1 : dist (weightDist F)
        (binPMF n γ hγ0.le hγ1.le) ≤ 1 := dist_le_one _ _
    have hC32 : 32 ≤ C_mix := le_max_left _ _
    have hδnn : 0 ≤ (k : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    nlinarith [hle1, hε4, hC32, hδnn]

/-! ### Case 3: Bias `γ = 1 / 2` (2-wise and upgraded `k`-wise) -/

private lemma binPMF_half_block_parity_diff {n L lo r₀ : ℕ} (hn1 : 1 ≤ n)
    (hlomod : lo % 2 = 0) (hhi : lo + 2 * L ≤ n + 1) (hr₀ : r₀ < 2) :
    |(∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < lo + 2 * L ∧
        w.1 % 2 = r₀),
        2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal) -
      (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < lo + 2 * L),
        (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal)| ≤
      128 * (L : ℝ) / (n : ℝ) := by
  let bin : Fin (n + 1) → ℝ := fun w => (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal
  let J0 := Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < lo + 2 * L ∧ w.1 % 2 = 0
  let J1 := Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < lo + 2 * L ∧ w.1 % 2 = 1
  let Jall := Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < lo + 2 * L
  have hdisj : Disjoint J0 J1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    have a0 := (Finset.mem_filter.mp h0).2.2.2
    have a1 := (Finset.mem_filter.mp h1).2.2.2
    omega
  have hunion : J0 ∪ J1 = Jall := by
    ext w
    simp only [J0, J1, Jall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := Nat.mod_two_eq_zero_or_one w.1
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases this with hm | hm
      · exact Or.inl ⟨h1, h2, hm⟩
      · exact Or.inr ⟨h1, h2, hm⟩
  have hsum_all : ∑ w ∈ Jall, bin w = (∑ w ∈ J0, bin w) + ∑ w ∈ J1, bin w := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_pair : |(∑ w ∈ J0, bin w) - (∑ w ∈ J1, bin w)| ≤ 128 * (L : ℝ) / (n : ℝ) := by
    have hJ0_eq : ∑ w ∈ J0, bin w = ∑ t : Fin L, bin ⟨lo + 2 * t.1, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun t _ => (⟨lo + 2 * t.1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
      · intro t _
        simp only [J0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, by rw [Nat.add_mod, hlomod, Nat.mul_mod_right]⟩
      · intro t₁ _ t₂ _ hEq
        have hv := congrArg Fin.val hEq; dsimp at hv; exact Fin.ext (by omega)
      · intro w hw
        have h := (Finset.mem_filter.mp hw).2
        refine ⟨⟨(w.1 - lo) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro _ _; rfl
    have hJ1_eq : ∑ w ∈ J1, bin w = ∑ t : Fin L, bin ⟨lo + 2 * t.1 + 1, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun t _ => (⟨lo + 2 * t.1 + 1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
      · intro t _
        simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, by omega⟩
      · intro t₁ _ t₂ _ hEq
        have hv := congrArg Fin.val hEq; dsimp at hv; exact Fin.ext (by omega)
      · intro w hw
        have h := (Finset.mem_filter.mp hw).2
        refine ⟨⟨(w.1 - lo) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro _ _; rfl
    rw [hJ0_eq, hJ1_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ t : Fin L, (bin ⟨lo + 2 * t.1, by omega⟩ - bin ⟨lo + 2 * t.1 + 1, by omega⟩)|
          ≤ ∑ t : Fin L, |bin ⟨lo + 2 * t.1, by omega⟩ - bin ⟨lo + 2 * t.1 + 1, by omega⟩| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin L, 128 / (n : ℝ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have h1 := abs_binPMF_sub_le hn1 (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)
              ⟨lo + 2 * t.1, by omega⟩ ⟨lo + 2 * t.1 + 1, by omega⟩
            refine h1.trans (le_of_eq ?_)
            have hdiff : |((⟨lo + 2 * t.1 + 1, by omega⟩ : Fin (n + 1)) : ℝ) -
                ((⟨lo + 2 * t.1, by omega⟩ : Fin (n + 1)) : ℝ)| = 1 := by
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              norm_num
            rw [hdiff]; ring
      _ = 128 * (L : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hr_cases : r₀ = 0 ∨ r₀ = 1 := by omega
  rcases hr_cases with rfl | rfl
  · have h2 : (∑ w ∈ J0, 2 * bin w) - (∑ w ∈ Jall, bin w) =
        (∑ w ∈ J0, bin w) - ∑ w ∈ J1, bin w := by
      rw [← Finset.mul_sum, hsum_all]; ring
    simpa only [J0, Jall, bin] using (h2.symm ▸ hsum_pair)
  · have h2 : (∑ w ∈ J1, 2 * bin w) - (∑ w ∈ Jall, bin w) =
        -((∑ w ∈ J0, bin w) - ∑ w ∈ J1, bin w) := by
      rw [← Finset.mul_sum, hsum_all]; ring
    rw [show (∑ w ∈ J1, 2 * bin w) - (∑ w ∈ Jall, bin w) =
        -((∑ w ∈ J0, bin w) - ∑ w ∈ J1, bin w) from h2, abs_neg]
    exact hsum_pair

private lemma l1_parity_half_le {n A L M_blk r₀ : ℕ} (hn1 : 1 ≤ n) (hr₀ : r₀ < 2)
    (hL1 : 1 ≤ L) (hAmod : A % 2 = 0) (hB_le : A + M_blk * (2 * L) ≤ n + 1)
    {δ_t E_kol C_cont η : ℝ} (hC0 : 0 < C_cont) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (F W : PMF (BitString n)) (Q : PMF (Fin (n + 1)))
    (hW_cont : ∀ (w₀ Δ : ℤ), Even Δ →
      |(W.toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
        (W.toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal| ≤
        C_cont * (|(Δ : ℝ)| / (n : ℝ)))
    (hQ_apply : ∀ w : Fin (n + 1), (Q w).toReal =
      if Even w.1 then η * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal)
      else (1 - η) * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal))
    (hkol_even : ∀ t : ℝ,
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal -
        η * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {y | t ≤ (weight y : ℝ)}).toReal| ≤ E_kol)
    (hkol_odd : ∀ t : ℝ,
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal -
        (1 - η) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {y | t ≤ (weight y : ℝ)}).toReal| ≤ E_kol)
    (hη_even : (F.toOuterMeasure {y | Even (weight y)}).toReal = η)
    (hη_odd : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η)
    (hbin_ext : ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
      {w : Fin (n + 1) | w.1 < A ∨ A + M_blk * (2 * L) ≤ w.1}).toReal ≤ δ_t)
    (hL_pair : 128 * (L : ℝ) / (n : ℝ) ≤ E_kol) :
    let c_par : ℝ := if r₀ = 0 then η else 1 - η
    let C_sm : ℝ := max C_cont 256
    ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = r₀),
      |(weightDist W w).toReal - (Q w).toReal| ≤
      3 * c_par * δ_t + 2 * E_kol +
      (M_blk : ℝ) * (4 * (C_sm / (n : ℝ)) * (L : ℝ) ^ 2 + 3 * E_kol) +
      2 * ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = r₀),
        |(weightDist W w).toReal - (weightDist F w).toReal| := by
  classical
  intro c_par C_sm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hCsm_pos : 0 < C_sm := lt_of_lt_of_le hC0 (le_max_left _ _)
  let B : ℕ := A + M_blk * (2 * L)
  let Ext : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun w : Fin (n + 1) => w.1 < A ∨ B ≤ w.1
  let e : Fin (n + 1) → ℝ := fun w => |(weightDist W w).toReal - (weightDist F w).toReal|
  let p : Fin (n + 1) → ℝ := fun w => if w.1 % 2 = r₀ then (weightDist W w).toReal else 0
  let q : Fin (n + 1) → ℝ := fun w => if w.1 % 2 = r₀ then (Q w).toReal else 0
  let ep : Fin (n + 1) → ℝ := fun w => if w.1 % 2 = r₀ then e w else 0
  have hc0 : 0 ≤ c_par := by simp only [c_par]; split_ifs <;> linarith only [hη0, hη1]
  have hc1 : c_par ≤ 1 := by simp only [c_par]; split_ifs <;> linarith only [hη0, hη1]
  have hq_val : ∀ w : Fin (n + 1), w.1 % 2 = r₀ →
      q w = c_par * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal) := by
    intro w hw
    simp only [q, hw, ↓reduceIte, hQ_apply w, c_par]
    have hr : r₀ = 0 ∨ r₀ = 1 := by omega
    rcases hr with rfl | rfl
    · have hev : Even w.1 := Nat.even_iff.mpr hw
      simp [hev]
    · have hnot : ¬Even w.1 := by rw [Nat.even_iff]; omega
      simp [hnot]
  have hp_sm : ∀ u v : Fin (n + 1), u.1 % 2 = r₀ → v.1 % 2 = r₀ →
      |p u - p v| ≤ (C_sm / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by
    intro u v hu hv
    simp only [p, hu, hv, ↓reduceIte]
    have hW_eq : ∀ z : Fin (n + 1),
        (weightDist W z).toReal = (W.toOuterMeasure {x | (weight x : ℤ) = (z : ℤ)}).toReal :=
      fun z => by
        simp only [weightDist_apply, toOuterMeasure_apply_toReal]
        rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : z = weightFin x ↔ (weight x : ℤ) = (z : ℤ) := by
          simp [weightFin_val, Fin.ext_iff, eq_comm]
        simp only [Set.mem_ofPred_eq, hiff]
        split_ifs <;> simp
    rw [hW_eq u, hW_eq v]
    have hevΔ : Even ((v : ℤ) - (u : ℤ)) := by rw [Int.even_iff]; omega
    have h1 := hW_cont (u : ℤ) ((v : ℤ) - (u : ℤ)) hevΔ
    rw [show (u : ℤ) + ((v : ℤ) - (u : ℤ)) = (v : ℤ) by ring] at h1
    refine h1.trans ?_
    have habs : |(((v : ℤ) - (u : ℤ) : ℤ) : ℝ)| = |(u : ℝ) - (v : ℝ)| := by
      push_cast; exact abs_sub_comm _ _
    rw [habs, ← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le) (abs_nonneg _)
  have hq_sm : ∀ u v : Fin (n + 1), u.1 % 2 = r₀ → v.1 % 2 = r₀ →
      |q u - q v| ≤ (C_sm / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by
    intro u v hu hv
    rw [hq_val u hu, hq_val v hv, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg hc0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_binPMF_sub_le hn1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) u v
    rw [abs_sub_comm (v : ℝ) (u : ℝ)] at h1
    have h2 : 2 * |(binPMF n (1 / 2) (by norm_num) (by norm_num) u).toReal -
        (binPMF n (1 / 2) (by norm_num) (by norm_num) v).toReal| ≤
        (256 / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by
      calc
        2 * _ ≤ 2 * (32 * |(u : ℝ) - (v : ℝ)| / ((1 / 2 : ℝ) * (1 - 1 / 2) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (256 / (n : ℝ)) * |(u : ℝ) - (v : ℝ)| := by ring
    have h3 : c_par * (2 * |(binPMF n (1 / 2) (by norm_num) (by norm_num) u).toReal -
        (binPMF n (1 / 2) (by norm_num) (by norm_num) v).toReal|) ≤
        1 * ((256 / (n : ℝ)) * |(u : ℝ) - (v : ℝ)|) :=
      mul_le_mul hc1 h2 (by positivity) zero_le_one
    rw [one_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le) (abs_nonneg _))
  have hkol_par : ∀ t : ℝ,
      |(∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => t ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
          (weightDist F w).toReal) -
        c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal| ≤ E_kol := by
    intro t
    have hB_eq : ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | t ≤ (w : ℝ)}).toReal =
        ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {y | t ≤ (weight y : ℝ)}).toReal := by
      rw [binPMF_toOuterMeasure]; rfl
    rw [hB_eq]
    have hr : r₀ = 0 ∨ r₀ = 1 := by omega
    rcases hr with rfl | rfl
    · have hF_eq : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => t ≤ (w : ℝ) ∧ w.1 % 2 = 0),
          (weightDist F w).toReal) =
          (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal := by
        have h1 : ((weightDist F).toOuterMeasure
            {w : Fin (n + 1) | t ≤ (w : ℝ) ∧ Even w.1}).toReal =
            (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal := by
          rw [weightDist_toOuterMeasure]; rfl
        rw [← h1, toOuterMeasure_apply_toReal, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : (t ≤ (w : ℝ) ∧ w.1 % 2 = 0) ↔
            w ∈ ({x : Fin (n + 1) | t ≤ (x : ℝ) ∧ Even x.1} : Set _) := by
          simp [Nat.even_iff]
        by_cases h : t ≤ (w : ℝ) ∧ w.1 % 2 = 0
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      rw [hF_eq]; simpa [c_par] using hkol_even t
    · have hF_eq : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => t ≤ (w : ℝ) ∧ w.1 % 2 = 1),
          (weightDist F w).toReal) =
          (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal := by
        have h1 : ((weightDist F).toOuterMeasure
            {w : Fin (n + 1) | t ≤ (w : ℝ) ∧ Odd w.1}).toReal =
            (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal := by
          rw [weightDist_toOuterMeasure]; rfl
        rw [← h1, toOuterMeasure_apply_toReal, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : (t ≤ (w : ℝ) ∧ w.1 % 2 = 1) ↔
            w ∈ ({x : Fin (n + 1) | t ≤ (x : ℝ) ∧ Odd x.1} : Set _) := by
          simp [Nat.odd_iff]
        by_cases h : t ≤ (w : ℝ) ∧ w.1 % 2 = 1
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      rw [hF_eq]; simpa [c_par] using hkol_odd t
  have hblock_int : ∀ j : Fin M_blk,
      let lo : ℕ := A + j.1 * (2 * L)
      let hi : ℕ := lo + 2 * L
      let J : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < hi ∧ w.1 % 2 = r₀
      |(∑ w ∈ J, p w) - (∑ w ∈ J, q w)| ≤ 3 * E_kol + ∑ w ∈ J, ep w := by
    intro j lo hi J
    have hlo_mod : lo % 2 = 0 := by
      simp only [lo]; rw [Nat.add_mod, hAmod, show j.1 * (2 * L) = 2 * (j.1 * L) by ring,
        Nat.mul_mod_right]
    have hhi_le : lo + 2 * L ≤ n + 1 := by
      have hj : j.1 + 1 ≤ M_blk := j.2
      have h1 : (j.1 + 1) * (2 * L) ≤ M_blk * (2 * L) := Nat.mul_le_mul_right _ hj
      rw [add_mul, one_mul] at h1; omega
    have h1 : |(∑ w ∈ J, p w) - (∑ w ∈ J, (weightDist F w).toReal)| ≤ ∑ w ∈ J, ep w := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      have hw' := (Finset.mem_filter.mp hw).2.2.2
      simp [p, ep, e, hw']
    let Jall : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < hi
    have hF_diff : ∑ w ∈ J, (weightDist F w).toReal =
        (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (lo : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
          (weightDist F w).toReal) -
        (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (hi : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
          (weightDist F w).toReal) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1' : lo ≤ w.1 <;> by_cases h2' : hi ≤ w.1 <;> by_cases h3' : w.1 % 2 = r₀ <;>
        simp [h1', h2', h3', Nat.cast_le]; omega
    have hB_diff : ∑ w ∈ Jall, (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal =
        ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (lo : ℝ) ≤ (w : ℝ)}).toReal -
        ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (hi : ℝ) ≤ (w : ℝ)}).toReal := by
      rw [prob_ge_sub_prob_ge _ (fun w : Fin (n + 1) => (w : ℝ))
          (by exact_mod_cast (show lo ≤ hi by omega)),
        toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : (lo ≤ w.1 ∧ w.1 < hi) ↔
          w ∈ ({x : Fin (n + 1) | (lo : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (hi : ℝ)} : Set _) := by
        simp [Nat.cast_le, Nat.cast_lt]
      by_cases h : lo ≤ w.1 ∧ w.1 < hi
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    have h2 : |(∑ w ∈ J, (weightDist F w).toReal) -
        c_par * ∑ w ∈ Jall, (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal| ≤
        2 * E_kol := by
      rw [hF_diff, hB_diff, mul_sub]
      have hlo := hkol_par (lo : ℝ)
      have hhi' := hkol_par (hi : ℝ)
      have hrew : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (lo : ℝ) ≤ (w : ℝ) ∧
        w.1 % 2 = r₀),
            (weightDist F w).toReal) -
          (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (hi : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
            (weightDist F w).toReal) -
          (c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {w : Fin (n + 1) | (lo : ℝ) ≤ (w : ℝ)}).toReal -
          c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {w : Fin (n + 1) | (hi : ℝ) ≤ (w : ℝ)}).toReal) =
          ((∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (lo : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
            (weightDist F w).toReal) -
          c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {w : Fin (n + 1) | (lo : ℝ) ≤ (w : ℝ)}).toReal) -
          ((∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (hi : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
            (weightDist F w).toReal) -
          c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {w : Fin (n + 1) | (hi : ℝ) ≤ (w : ℝ)}).toReal) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (by linarith only [hlo, hhi'])
    have h3 : |c_par * (∑ w ∈ Jall, (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal) -
        ∑ w ∈ J, q w| ≤ E_kol := by
      have hqJ : ∑ w ∈ J, q w =
          c_par * ∑ w ∈ J, 2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw => hq_val w (Finset.mem_filter.mp hw).2.2.2
      rw [hqJ, ← mul_sub, abs_mul, abs_of_nonneg hc0, abs_sub_comm]
      have hp_bd := binPMF_half_block_parity_diff hn1 hlo_mod hhi_le hr₀
      have hmul := mul_le_mul hc1 (hp_bd.trans hL_pair) (abs_nonneg _) zero_le_one
      linarith only [hmul]
    have htri1 := abs_sub_le (∑ w ∈ J, p w) (∑ w ∈ J, (weightDist F w).toReal) (∑ w ∈ J, q w)
    have htri2 := abs_sub_le (∑ w ∈ J, (weightDist F w).toReal)
      (c_par * ∑ w ∈ Jall, (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal)
      (∑ w ∈ J, q w)
    linarith only [htri1, htri2, h1, h2, h3]
  have hl1 := l1_sub_le_of_step_smooth_blocks (n := n) (s := 2) (r₀ := r₀) (A := A) (L := L)
    (M_blk := M_blk) (by norm_num) hr₀ hL1 hAmod hB_le p q ep
    (fun w => by simp only [p]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (fun w => by simp only [q]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (fun w => by simp only [ep]; split_ifs <;> [exact abs_nonneg _; exact le_rfl])
    (fun w h => by simp [p, h]) (fun w h => by simp [q, h])
    (div_nonneg hCsm_pos.le hn_pos.le) hp_sm hq_sm hblock_int
  dsimp only at hl1
  have hq_ext : ∑ w ∈ Ext, q w ≤ 2 * c_par * δ_t := by
    calc
      ∑ w ∈ Ext, q w ≤ ∑ w ∈ Ext,
          c_par * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal) := by
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases hw : w.1 % 2 = r₀
            · rw [hq_val w hw]
            · simp only [q, hw, ↓reduceIte]; positivity
      _ = 2 * c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1}).toReal := by
            rw [toOuterMeasure_apply_toReal, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hiff : (w.1 < A ∨ B ≤ w.1) ↔
                w ∈ ({x : Fin (n + 1) | x.1 < A ∨ B ≤ x.1} : Set _) := Iff.rfl
            simp only [hiff]
            split_ifs <;> ring
      _ ≤ 2 * c_par * δ_t := mul_le_mul_of_nonneg_left hbin_ext (by positivity)
  have hp_ext : ∑ w ∈ Ext, p w ≤ c_par * δ_t + 2 * E_kol + ∑ w : Fin (n + 1), ep w := by
    have hp_le_F : ∑ w ∈ Ext, p w ≤
        (∑ w ∈ Ext, if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) +
        ∑ w : Fin (n + 1), ep w := by
      have h1 : (∑ w ∈ Ext, p w) -
          (∑ w ∈ Ext, if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) ≤
          ∑ w ∈ Ext, ep w := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w.1 % 2 = r₀
        · simp only [p, ep, e, hw, ↓reduceIte]; exact le_abs_self _
        · simp [p, ep, hw]
      have h2 : ∑ w ∈ Ext, ep w ≤ ∑ w : Fin (n + 1), ep w :=
        Finset.sum_le_univ_sum_of_nonneg fun w => by
          simp only [ep]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
      linarith only [h1, h2]
    have hdisj_ext : Disjoint (Finset.univ.filter fun w : Fin (n + 1) => w.1 < A)
        (Finset.univ.filter fun w : Fin (n + 1) => B ≤ w.1) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      have : A ≤ B := Nat.le_add_right _ _
      omega
    have hext_union : Ext = (Finset.univ.filter fun w : Fin (n + 1) => w.1 < A) ∪
        (Finset.univ.filter fun w : Fin (n + 1) => B ≤ w.1) := by ext w; simp [Ext]
    have htot_F : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = r₀),
        (weightDist F w).toReal) = c_par := by
      have hr : r₀ = 0 ∨ r₀ = 1 := by omega
      rcases hr with rfl | rfl
      · have h1 : ((weightDist F).toOuterMeasure {w : Fin (n + 1) | Even w.1}).toReal =
            (F.toOuterMeasure {y | Even (weight y)}).toReal := by
          rw [weightDist_toOuterMeasure]; rfl
        have heq : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 0),
            (weightDist F w).toReal) =
            ((weightDist F).toOuterMeasure {w : Fin (n + 1) | Even w.1}).toReal := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : w.1 % 2 = 0 ↔ w ∈ ({x : Fin (n + 1) | Even x.1} : Set _) := by
            simp [Nat.even_iff]
          by_cases h : w.1 % 2 = 0
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
        rw [heq, h1, hη_even]; simp [c_par]
      · have h1 : ((weightDist F).toOuterMeasure {w : Fin (n + 1) | Odd w.1}).toReal =
            (F.toOuterMeasure {y | Odd (weight y)}).toReal := by
          rw [weightDist_toOuterMeasure]; rfl
        have heq : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 1),
            (weightDist F w).toReal) =
            ((weightDist F).toOuterMeasure {w : Fin (n + 1) | Odd w.1}).toReal := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : w.1 % 2 = 1 ↔ w ∈ ({x : Fin (n + 1) | Odd x.1} : Set _) := by
            simp [Nat.odd_iff]
          by_cases h : w.1 % 2 = 1
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
        rw [heq, h1, hη_odd]; simp [c_par]
    have hF_lt : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 < A),
          if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) ≤
        c_par * (1 - ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}).toReal) + E_kol := by
      have hsplit : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 < A),
            if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) +
          (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (A : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
            (weightDist F w).toReal) = c_par := by
        rw [← htot_F, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hlt : w.1 < A <;> by_cases hmod : w.1 % 2 = r₀ <;>
          simp [hlt, hmod, Nat.cast_le]
      linarith only [hsplit, (abs_le.mp (hkol_par (A : ℝ))).1]
    have hF_ge : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => B ≤ w.1),
          if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) ≤
        c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)}).toReal + E_kol := by
      have heq : (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => B ≤ w.1),
            if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => (B : ℝ) ≤ (w : ℝ) ∧ w.1 % 2 = r₀),
            (weightDist F w).toReal := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hle : B ≤ w.1 <;> by_cases hmod : w.1 % 2 = r₀ <;>
          simp [hle, hmod, Nat.cast_le]
      rw [heq]
      linarith only [(abs_le.mp (hkol_par (B : ℝ))).2]
    have hbin_sum : (1 - ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}).toReal) +
        ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)}).toReal =
        ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1}).toReal := by
      have hcomp := toOuterMeasure_toReal_add_compl (binPMF n (1 / 2) (by norm_num) (by norm_num))
        {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}
      have h1sub : 1 - ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}).toReal =
          ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            ({w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)} : Set _)ᶜ).toReal := by linarith only [hcomp]
      rw [h1sub, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hAB : A ≤ B := Nat.le_add_right _ _
      by_cases h1 : x.1 < A <;> by_cases h2 : B ≤ x.1
      · omega
      · have hm1 : x ∈ ({w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)} : Set _)ᶜ := by
          simp [Nat.cast_le]; omega
        have hm2 : x ∉ ({w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)} : Set _) := by
          simp [Nat.cast_le]; omega
        have hm3 : x ∈ ({w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1} : Set _) := Or.inl h1
        rw [ite_eq_left hm1, ite_eq_right hm2, ite_eq_left hm3, add_zero]
      · have hm1 : x ∉ ({w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)} : Set _)ᶜ := by
          simp [Nat.cast_le]; omega
        have hm2 : x ∈ ({w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)} : Set _) := by
          simp [Nat.cast_le]; omega
        have hm3 : x ∈ ({w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1} : Set _) := Or.inr h2
        rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_left hm3, zero_add]
      · have hm1 : x ∉ ({w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)} : Set _)ᶜ := by
          simp [Nat.cast_le]; omega
        have hm2 : x ∉ ({w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)} : Set _) := by
          simp [Nat.cast_le]; omega
        have hm3 : x ∉ ({w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1} : Set _) := by
          simp only [Set.mem_ofPred_eq, not_or]; exact ⟨h1, h2⟩
        rw [ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, add_zero]
    have hF_ext_split : (∑ w ∈ Ext, if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) =
        (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 < A),
          if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) +
        (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => B ≤ w.1),
          if w.1 % 2 = r₀ then (weightDist F w).toReal else 0) := by
      rw [hext_union, Finset.sum_union hdisj_ext]
    have hmul : c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {w : Fin (n + 1) | w.1 < A ∨ B ≤ w.1}).toReal ≤ c_par * δ_t :=
      mul_le_mul_of_nonneg_left hbin_ext hc0
    have hdist_c : c_par * (1 - ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}).toReal) +
        c_par * ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)}).toReal =
        c_par * ((1 - ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (A : ℝ) ≤ (w : ℝ)}).toReal) +
          ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {w : Fin (n + 1) | (B : ℝ) ≤ (w : ℝ)}).toReal) := by ring
    rw [hbin_sum] at hdist_c
    linarith only [hp_le_F, hF_ext_split, hF_lt, hF_ge, hdist_c, hmul]
  have hlhs_eq : ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = r₀),
        |(weightDist W w).toReal - (Q w).toReal| =
      ∑ w : Fin (n + 1), |p w - q w| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.1 % 2 = r₀ <;> simp [p, q, hw]
  have hep_eq : ∑ w : Fin (n + 1), ep w =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = r₀), e w := by
    rw [Finset.sum_filter]
  rw [hlhs_eq, ← hep_eq]
  have hcoeff : 2 * (C_sm / (n : ℝ)) * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 2 =
      4 * (C_sm / (n : ℝ)) * (L : ℝ) ^ 2 := by push_cast; ring
  rw [hcoeff] at hl1
  linarith only [hl1, hq_ext, hp_ext]

/-- Core block-averaging reduction at `γ = 1 / 2`: given any positive parity-sensitive Kolmogorov
error `E_kol` for `F = w.bind (outputDist ∘ f)` against `η * |D_even| + (1 - η) * |D_odd|`,
bounds `dist (weightDist F) Q` by `O_d(ε + δ_t + √E_kol * √(log (2 / δ_t)) + E_kol)` for `n`
sufficiently large. -/
theorem close_to_bin_weights_half_core {n : ℕ}
    (hn : 2 ≤ n) {ε δ_t E_kol C_cont : ℝ} (hδt0 : 0 < δ_t) (hδt1 : δ_t ≤ 1)
    (hE0 : 0 < E_kol) (hC0 : 0 < C_cont)
    (F W : PMF (BitString n)) (hdist_FW : dist F W ≤ 4 * ε)
    (hW_cont : ∀ (w₀ Δ : ℤ), Even Δ →
      |(W.toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
        (W.toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal| ≤
        C_cont * (|(Δ : ℝ)| / (n : ℝ)))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hkol_even : ∀ t : ℝ,
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal -
        η * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {y | t ≤ (weight y : ℝ)}).toReal| ≤ E_kol)
    (hkol_odd : ∀ t : ℝ,
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal -
        (1 - η) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {y | t ≤ (weight y : ℝ)}).toReal| ≤ E_kol)
    (hη_even : (F.toOuterMeasure {y | Even (weight y)}).toReal = η)
    (hη_odd : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η)
    (hn_sqrt : 1 / 2 ≤ Real.sqrt E_kol * Real.sqrt (n : ℝ))
    (hn_win : Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2) +
      6 * Real.sqrt E_kol * Real.sqrt (n : ℝ) + 4 ≤ (n : ℝ) / 4)
    (hn_pair : 128 * (3 * Real.sqrt E_kol * Real.sqrt (n : ℝ)) / (n : ℝ) ≤ E_kol) :
    let Q : PMF (Fin (n + 1)) :=
      (biasedBit η hη0 hη1).bind fun b =>
        if b then weightDist (evenUniform n) else weightDist (oddUniform n (by omega))
    dist (weightDist F) Q ≤
      12 * ε + 3 * δ_t + 2 * E_kol +
      (2 * max C_cont 256 + 3) *
        (54 * (Real.sqrt E_kol * Real.sqrt (Real.log (2 / δ_t))) + 18 * E_kol) := by
  classical
  intro Q
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let κ : ℝ := Real.sqrt E_kol
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hE0
  have hlog_δt_pos : 0 < Real.log (2 / δ_t) :=
    Real.log_pos ((one_lt_div hδt0).mpr (by linarith only [hδt1]))
  let R_win : ℝ := Real.sqrt ((n : ℝ) * Real.log (2 / δ_t) / 2)
  let L : ℕ := max 1 (Nat.ceil (κ * Real.sqrt (n : ℝ)))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : κ * Real.sqrt (n : ℝ) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (κ * Real.sqrt (n : ℝ))))
  have hL_le : (L : ℝ) ≤ 3 * κ * Real.sqrt (n : ℝ) := by
    have hc : (Nat.ceil (κ * Real.sqrt (n : ℝ)) : ℝ) ≤ κ * Real.sqrt (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (L : ℝ) = max 1 (Nat.ceil (κ * Real.sqrt (n : ℝ)) : ℝ) := by
      simp [L, Nat.cast_max]
    rw [hmax, max_le_iff]
    constructor <;> linarith only [hc, hn_sqrt]
  have hlo_nn : 0 ≤ ((n : ℝ) / 2 - R_win) / 2 := by
    have h1 : 0 ≤ 6 * Real.sqrt E_kol * Real.sqrt (n : ℝ) := by positivity
    simp only [R_win]
    linarith only [hn_win, h1, hn_pos]
  let A : ℕ := 2 * Nat.floor (((n : ℝ) / 2 - R_win) / 2)
  let M_blk : ℕ := Nat.ceil ((2 * R_win + 2) / (2 * (L : ℝ)))
  have hAmod : A % 2 = 0 := Nat.mul_mod_right 2 _
  have hA_le : (A : ℝ) ≤ (n : ℝ) / 2 - R_win := by
    have h1 := Nat.floor_le hlo_nn
    simp only [A, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1]
  have hA_gt : (n : ℝ) / 2 - R_win - 2 < (A : ℝ) := by
    have h1 := Nat.lt_floor_add_one (((n : ℝ) / 2 - R_win) / 2)
    simp only [A, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1]
  have hM_ge : (2 * R_win + 2) / (2 * (L : ℝ)) ≤ (M_blk : ℝ) := Nat.le_ceil _
  have hM_le : (M_blk : ℝ) ≤ (2 * R_win + 2) / (2 * (L : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hB_ge : (n : ℝ) / 2 + R_win ≤ (A : ℝ) + (M_blk : ℝ) * (2 * (L : ℝ)) := by
    have h1 : 2 * R_win + 2 ≤ (M_blk : ℝ) * (2 * (L : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hM_ge
    linarith only [h1, hA_gt]
  have hB_le : A + M_blk * (2 * L) ≤ n + 1 := by
    have hBr : ((A + M_blk * (2 * L) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : (M_blk : ℝ) * (2 * (L : ℝ)) ≤ 2 * R_win + 2 + 2 * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
        rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
      linarith only [hA_le, h1, hL_le, hn_win]
    have hnat : A + M_blk * (2 * L) ≤ n := by exact_mod_cast hBr
    omega
  have hbin_ext : ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
      {w : Fin (n + 1) | w.1 < A ∨ A + M_blk * (2 * L) ≤ w.1}).toReal ≤ δ_t := by
    have hhoeff := binPMF_hoeffding_two_sided hn1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (δ := R_win / (n : ℝ)) (by positivity)
    have hexp_eq : 2 * Real.exp (-(2 * (n : ℝ) * (R_win / (n : ℝ)) ^ 2)) = δ_t := by
      have hsq : 2 * (n : ℝ) * (R_win / (n : ℝ)) ^ 2 = Real.log (2 / δ_t) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne']
      rw [hsq, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hδt0.ne']
    rw [hexp_eq] at hhoeff
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((binPMF n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure.mono ?_)).trans hhoeff
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [div_le_iff₀ hn_pos]
    have habs : |(w : ℝ) / (n : ℝ) - 1 / 2| * (n : ℝ) = |(w : ℝ) - (n : ℝ) / 2| := by
      calc
        |(w : ℝ) / (n : ℝ) - 1 / 2| * (n : ℝ)
            = |(w : ℝ) / (n : ℝ) - 1 / 2| * |(n : ℝ)| := by rw [abs_of_pos hn_pos]
        _ = |((w : ℝ) / (n : ℝ) - 1 / 2) * (n : ℝ)| := (abs_mul _ _).symm
        _ = |(w : ℝ) - (n : ℝ) / 2| := by
              rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']; ring_nf
    rw [habs]
    rcases hw with hlt | hge
    · have hlt' : (w : ℝ) < (A : ℝ) := by exact_mod_cast hlt
      exact (neg_le_abs _).trans' (by linarith only [hA_le, hlt'])
    · have hBcast : (A : ℝ) + (M_blk : ℝ) * (2 * (L : ℝ)) ≤ (w : ℝ) := by exact_mod_cast hge
      exact (le_abs_self _).trans' (by linarith only [hB_ge, hBcast])
  let C_sm : ℝ := max C_cont 256
  have hCsm_pos : 0 < C_sm := lt_of_lt_of_le hC0 (le_max_left _ _)
  let e : Fin (n + 1) → ℝ := fun w => |(weightDist W w).toReal - (weightDist F w).toReal|
  have hM_bound : (M_blk : ℝ) ≤ 3 * Real.sqrt (Real.log (2 / δ_t)) / κ + 1 := by
    have hR_le : R_win ≤ Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
      simp only [R_win]
      rw [show (n : ℝ) * Real.log (2 / δ_t) / 2 = (Real.log (2 / δ_t) / 2) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith only [hlog_δt_pos])) (Real.sqrt_nonneg _)
    have h1le : 1 ≤ Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
      have hl : 1 / 2 ≤ Real.log (2 / δ_t) := by
        have h2le : 2 ≤ 2 / δ_t := by rw [le_div_iff₀ hδt0]; linarith only [hδt1]
        have hlog2_lb : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 :=
          Real.one_sub_inv_le_log_of_pos (by norm_num)
        have hlog_mono := Real.log_le_log (by norm_num) h2le
        linarith only [hlog_mono, hlog2_lb]
      have hsq : 1 ^ 2 ≤ (Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog_δt_pos.le, Real.sq_sqrt hn_pos.le]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hl, hn2]
      nlinarith only [hsq,
        mul_nonneg (Real.sqrt_nonneg (Real.log (2 / δ_t))) (Real.sqrt_nonneg (n : ℝ))]
    refine hM_le.trans ?_
    have hnum : 2 * R_win + 2 ≤ 6 * Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ) := by
      linarith only [hR_le, h1le]
    have hdiv : (2 * R_win + 2) / (2 * (L : ℝ)) ≤
        (6 * Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ)) / (2 * (κ * Real.sqrt (n : ℝ))) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by linarith only [hL_ge])
    have hsimpl : (6 * Real.sqrt (Real.log (2 / δ_t)) * Real.sqrt (n : ℝ)) /
        (2 * (κ * Real.sqrt (n : ℝ))) = 3 * Real.sqrt (Real.log (2 / δ_t)) / κ := by
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hκ_pos.ne']; ring
    linarith only [hdiv, hsimpl]
  have hQ_apply : ∀ w : Fin (n + 1), (Q w).toReal =
      if Even w.1 then η * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal)
      else (1 - η) * (2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) w).toReal) := fun w => by
    simp only [Q, _root_.PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true, ENNReal.toReal_add
        (ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, biasedBit_apply_toReal, weightDist_evenUniform_apply_toReal hn1,
      weightDist_oddUniform_apply_toReal hn1]
    by_cases hev : Even w.1
    · have hnot : ¬Odd w.1 := Nat.not_odd_iff_even.mpr hev
      simp [hev, hnot]
    · have hodd : Odd w.1 := Nat.not_even_iff_odd.mp hev
      simp [hev, hodd]
  have hL_pair : 128 * (L : ℝ) / (n : ℝ) ≤ E_kol := by
    calc
      128 * (L : ℝ) / (n : ℝ) ≤ 128 * (3 * κ * Real.sqrt (n : ℝ)) / (n : ℝ) := by gcongr
      _ ≤ E_kol := hn_pair
  have hpar0 := l1_parity_half_le hn1 (by norm_num : 0 < 2) hL1 hAmod hB_le hC0 hη0 hη1
    F W Q hW_cont hQ_apply hkol_even hkol_odd hη_even hη_odd hbin_ext hL_pair
  have hpar1 := l1_parity_half_le hn1 (by norm_num : 1 < 2) hL1 hAmod hB_le hC0 hη0 hη1
    F W Q hW_cont hQ_apply hkol_even hkol_odd hη_even hη_odd hbin_ext hL_pair
  dsimp only at hpar0 hpar1
  have hdisj01 : Disjoint (Finset.univ.filter fun w : Fin (n + 1) => w.1 % 2 = 0)
      (Finset.univ.filter fun w : Fin (n + 1) => w.1 % 2 = 1) := by
    rw [Finset.disjoint_left]; intro w h0 h1
    have a0 := (Finset.mem_filter.mp h0).2
    have a1 := (Finset.mem_filter.mp h1).2
    omega
  have hunion01 : (Finset.univ.filter fun w : Fin (n + 1) => w.1 % 2 = 0) ∪
      (Finset.univ.filter fun w : Fin (n + 1) => w.1 % 2 = 1) = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.mod_two_eq_zero_or_one w.1
  have hsum_WQ : ∑ w : Fin (n + 1), |(weightDist W w).toReal - (Q w).toReal| =
      (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 0),
        |(weightDist W w).toReal - (Q w).toReal|) +
      (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 1),
        |(weightDist W w).toReal - (Q w).toReal|) := by
    rw [← Finset.sum_union hdisj01, hunion01]
  have hsum_e : ∑ w : Fin (n + 1), e w =
      (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 0), e w) +
      (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => w.1 % 2 = 1), e w) := by
    rw [← Finset.sum_union hdisj01, hunion01]
  have he_le : ∑ w : Fin (n + 1), e w ≤ 8 * ε := by
    have h1 : ∑ w : Fin (n + 1), e w = 2 * dist (weightDist W) (weightDist F) := by
      rw [dist_eq]; ring
    have h2 : dist (weightDist W) (weightDist F) ≤ dist W F := dist_map_le W F weightFin
    rw [dist_comm W F] at h2
    linarith only [h1, h2, hdist_FW]
  have hL2n : (L : ℝ) ^ 2 / (n : ℝ) ≤ 9 * E_kol := by
    have h1 : (L : ℝ) ^ 2 ≤ (3 * κ * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hE0.le, Real.sq_sqrt hn_pos.le] at h1
    rw [div_le_iff₀ hn_pos]; linarith only [h1]
  have hM_prod : (M_blk : ℝ) * (4 * (C_sm / (n : ℝ)) * (L : ℝ) ^ 2 + 3 * E_kol) ≤
      (2 * C_sm + 3) * (54 * (κ * Real.sqrt (Real.log (2 / δ_t))) + 18 * E_kol) := by
    have hinner : 4 * (C_sm / (n : ℝ)) * (L : ℝ) ^ 2 + 3 * E_kol ≤
        (2 * C_sm + 3) * (18 * E_kol) := by
      have hrew : 4 * (C_sm / (n : ℝ)) * (L : ℝ) ^ 2 = 4 * C_sm * ((L : ℝ) ^ 2 / (n : ℝ)) := by ring
      rw [hrew]; nlinarith only [hL2n, hCsm_pos, hE0]
    calc
      (M_blk : ℝ) * _ ≤ (3 * Real.sqrt (Real.log (2 / δ_t)) / κ + 1) *
          ((2 * C_sm + 3) * (18 * E_kol)) :=
        mul_le_mul hM_bound hinner (by positivity) (by positivity)
      _ = (2 * C_sm + 3) * (54 * (κ * Real.sqrt (Real.log (2 / δ_t))) + 18 * E_kol) := by
            have hEκ : E_kol = κ * κ := (Real.mul_self_sqrt hE0.le).symm
            rw [hEκ]; field_simp [hκ_pos.ne']; ring
  have hdist_WQ : dist (weightDist W) Q =
      (∑ w : Fin (n + 1), |(weightDist W w).toReal - (Q w).toReal|) / 2 := dist_eq _ _
  have htri := dist_triangle (weightDist F) (weightDist W) Q
  have hFW_wt : dist (weightDist F) (weightDist W) ≤ 4 * ε :=
    (dist_map_le F W weightFin).trans hdist_FW
  simp only [↓reduceIte, one_ne_zero] at hpar0 hpar1
  simp only [C_sm, κ] at hM_prod
  linarith only [htri, hFW_wt, hdist_WQ, hsum_WQ, hpar0, hpar1, hsum_e, he_le, hM_prod, hδt0]


end

end Papers.arxiv_2511_14127
