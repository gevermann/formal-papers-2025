module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCBinarySearch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Parameter Thresholds for Sublinear MPC Theorem 4.3

Establishes `exists_mpc_threshold`: for any `ε, δ ∈ (0, 1)`, there exist explicit constants
`(N₀, C_S_large, C_R)` such that for every `n_V ≥ N₀` and `m ≤ n_V²`, the sublinear MPC parameter
choices (`δ' = δ / 128`, `B = ⌊n_V^(δ/4)⌋₊`, `M_cap = ⌊n_V^(δ/16)⌋₊`, `S_in = max 2 ⌊n_V^δ⌋₊`,
`S = C_S_large * S_in`, `N = max (2 * n_V) (m / (S_in / 2) + 1)`) simultaneously satisfy:

* Tree depth and key-range capacities (`N ≤ B^H`, `2 * K_z * (2 * n_V) ≤ B^D_key`),
* Ball-size bound `(d_cap + 1)^(2^k - 1) ≤ M_cap`,
* All 13 inequalities of `PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5`,
* Memory bounds `S ≤ C_S_large * n_V^δ` and `N * S ≤ 4 * C_S_large * (n_V^(1 + δ) + m)`,
* Round bound `binarySearchRounds ≤ C_R * √(log n_V + 1) * (log(log n_V + 2) + 1)²`,
* Total failure probability `≤ 1 / n_V`.
-/

public section

namespace Papers.arxiv_2509_21729

open Filter

section AsymptoticHelpers

private theorem eventually_const_le_rpow (C r : ℝ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ r :=
  ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually (Ici_mem_atTop C)

private theorem eventually_const_le_log (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Ici_mem_atTop C)

private theorem eventually_log_le_mul_rpow (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) ^ r := by
  have h1 : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ c * ‖(n : ℝ) ^ r‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr).bound hc)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hrp_nn : 0 ≤ (n : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg n) r
  simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrp_nn] using hn

private theorem eventually_sqrt_log_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log (n : ℝ)) ≤ c * Real.log (n : ℝ) := by
  filter_upwards [eventually_const_le_log (1 / c ^ 2), eventually_ge_atTop 2] with n hlog hn2
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsq : Real.log (n : ℝ) ≤ (c * Real.log (n : ℝ)) ^ 2 := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hc)).mp hlog
    nlinarith
  calc Real.sqrt (Real.log (n : ℝ))
      ≤ Real.sqrt ((c * Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c * Real.log (n : ℝ) := Real.sqrt_sq (by positivity)

private theorem log_two_mul_le {n_V : ℕ} (hn : 2 ≤ n_V) :
    Real.log ((2 * n_V : ℕ) : ℝ) ≤ 2 * Real.log (n_V : ℝ) := by
  have h2 : ((2 * n_V : ℕ) : ℝ) = (2 : ℝ) * (n_V : ℝ) := by push_cast; ring
  rw [h2, Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne']
  have : Real.log 2 ≤ Real.log (n_V : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem nat_two_pow_clog_sub_one_le (t : ℕ) : 2 ^ Nat.clog 2 (t + 1) - 1 ≤ 2 * t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hgt : 1 < t + 1 := by omega
    have hk_pos : 0 < Nat.clog 2 (t + 1) := Nat.clog_pos (by decide) hgt
    have hlt : 2 ^ (Nat.clog 2 (t + 1) - 1) < t + 1 := by
      by_contra hge
      have hle := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hge)
      omega
    have hpow : 2 ^ Nat.clog 2 (t + 1) = 2 * 2 ^ (Nat.clog 2 (t + 1) - 1) := by
      have : Nat.clog 2 (t + 1) = (Nat.clog 2 (t + 1) - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ, mul_comm]
    omega

private theorem nat_clog_le_real_log {x : ℕ} (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hk_pos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) hgt
    have hlt : 2 ^ (Nat.clog 2 x - 1) < x := by
      by_contra hge
      have hle := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hge)
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_r : ((2 : ℝ) ^ (Nat.clog 2 x - 1)) ≤ (x : ℝ) := by exact_mod_cast hlt.le
    have h1 : ((Nat.clog 2 x - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_r
    have h2 : ((Nat.clog 2 x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr h1
    have hcast : ((Nat.clog 2 x - 1 : ℕ) : ℝ) = (Nat.clog 2 x : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    linarith

private theorem wMask_le_const {ε : ℝ} (hε : 0 < ε) {n_V : ℕ} (hn4 : 4 ≤ n_V) :
    (⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ + 1) / max 1 (Nat.log 2 n_V) + 1 ≤
      ⌈2 * Real.log 2 / Real.log (1 + ε)⌉₊ + 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hb_ge2 : 2 ≤ Nat.log 2 n_V := by
    rw [Nat.le_log_iff_pow_le (by decide) (by omega)]; omega
  have hb_eq : max 1 (Nat.log 2 n_V) = Nat.log 2 n_V := Nat.max_eq_right (by omega)
  have hlt_pow : n_V < 2 ^ (Nat.log 2 n_V + 1) := Nat.lt_pow_succ_log_self (by decide) n_V
  have hlog_le : Real.log (n_V : ℝ) ≤ ((Nat.log 2 n_V + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt_pow.le)
  have h2b : ((Nat.log 2 n_V + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 n_V : ℝ) := by
    have : (2 : ℝ) ≤ (Nat.log 2 n_V : ℝ) := by exact_mod_cast hb_ge2
    push_cast; linarith
  have hlog_le_2b : Real.log (n_V : ℝ) ≤ 2 * (Nat.log 2 n_V : ℝ) * Real.log 2 := by nlinarith
  have hdiv_le : Real.logb (1 + ε) (n_V : ℝ) ≤
      (2 * Real.log 2 / Real.log (1 + ε)) * (Nat.log 2 n_V : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog1ε]
    calc Real.log (n_V : ℝ)
        ≤ 2 * (Nat.log 2 n_V : ℝ) * Real.log 2 := hlog_le_2b
      _ = (2 * Real.log 2 / Real.log (1 + ε)) * (Nat.log 2 n_V : ℝ) * Real.log (1 + ε) := by
          field_simp [hlog1ε.ne']
  set C := ⌈2 * Real.log 2 / Real.log (1 + ε)⌉₊
  have hC : 2 * Real.log 2 / Real.log (1 + ε) ≤ (C : ℝ) := Nat.le_ceil _
  have hK_le : ⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ + 1 ≤ (C + 2) * Nat.log 2 n_V := by
    have hfl : (⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ : ℝ) ≤ Real.logb (1 + ε) (n_V : ℝ) :=
      Nat.floor_le (Real.logb_nonneg (by linarith) (by exact_mod_cast (show 1 ≤ n_V by omega)))
    have h1 : (⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ : ℝ) + 1 ≤
        ((C + 2 : ℕ) : ℝ) * (Nat.log 2 n_V : ℝ) := by
      have hbn : (2 : ℝ) ≤ (Nat.log 2 n_V : ℝ) := by exact_mod_cast hb_ge2
      have hmul : (2 * Real.log 2 / Real.log (1 + ε)) * (Nat.log 2 n_V : ℝ) ≤
          (C : ℝ) * (Nat.log 2 n_V : ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
      push_cast; nlinarith
    exact_mod_cast h1
  rw [hb_eq]
  have hdiv_nat : (⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ + 1) / Nat.log 2 n_V ≤ C + 2 :=
    Nat.div_le_of_le_mul (by rwa [mul_comm])
  omega

private theorem eventually_dcap_le_alpha_sq {ε δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    ∀ᶠ n_V : ℕ in atTop,
      ((max 1 (mpcSteps (2 * n_V) ε δ' *
        ⌈36 * Real.log ((2 * n_V : ℕ) : ℝ) / ε ^ 2 * mpcAlphaRepaired (2 * n_V) ε δ'⌉₊) + 1 : ℕ) :
        ℝ) ≤ (mpcAlphaRepaired (2 * n_V) ε δ') ^ 2 := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hlog1ε_le : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos h1εpos; linarith
  set C0 : ℝ := 100 / (ε ^ 2 * Real.log (1 + ε)) + 100
  have hC0_ge1 : 1 ≤ C0 := by
    dsimp only [C0]
    have hpos : 0 < 100 / (ε ^ 2 * Real.log (1 + ε)) := by positivity
    linarith
  have hC0_pos : 0 < C0 := by linarith
  have hlogC0_nn : 0 ≤ Real.log C0 := Real.log_nonneg hC0_ge1
  set c_exp : ℝ := Real.sqrt (δ' * Real.log (1 + ε))
  have hc_pos : 0 < c_exp := by positivity
  have hlog_quarter : ∀ z : ℝ, 0 < z → Real.log z ≤ 4 * z ^ ((1 : ℝ) / 4) := fun z hz ↦ by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz ((1 : ℝ) / 4))
    rw [Real.log_rpow hz] at h1
    linarith
  set K_u : ℝ := max 1 ((8 * (4 + Real.log C0) / c_exp + 1) ^ 4)
  filter_upwards [eventually_const_le_log (max 4 K_u), eventually_ge_atTop 4] with n_V hlog hn4
  set n := 2 * n_V
  set α := mpcAlphaRepaired n ε δ'
  set t := mpcSteps n ε δ'
  set u := Real.log (n_V : ℝ)
  have hu4 : 4 ≤ u := (le_max_left 4 K_u).trans hlog
  have huK : K_u ≤ u := (le_max_right 4 K_u).trans hlog
  have hu_pos : 0 < u := by linarith
  have hlogn_ge : u ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n_V ≤ n))
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * u := log_two_mul_le (by omega)
  have hα_ge1 : 1 ≤ α := by
    rw [show α = (1 + ε) ^ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) from mpcAlphaRepaired_eq ..]
    exact Real.one_le_rpow h1ε.le (Real.sqrt_nonneg _)
  have hlogα_ge : c_exp * Real.sqrt u ≤ Real.log α := by
    rw [show α = (1 + ε) ^ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) from mpcAlphaRepaired_eq ..,
      Real.log_rpow h1εpos, Real.logb]
    have hsq_eq : Real.sqrt (δ' * (Real.log (n : ℝ) / Real.log (1 + ε))) * Real.log (1 + ε) =
        c_exp * Real.sqrt (Real.log (n : ℝ)) := by
      have hnn1 : 0 ≤ δ' * (Real.log (n : ℝ) / Real.log (1 + ε)) := by positivity
      calc Real.sqrt (δ' * (Real.log (n : ℝ) / Real.log (1 + ε))) * Real.log (1 + ε)
          = Real.sqrt (δ' * (Real.log (n : ℝ) / Real.log (1 + ε))) *
              Real.sqrt (Real.log (1 + ε) ^ 2) := by rw [Real.sqrt_sq hlog1ε.le]
        _ = Real.sqrt (δ' * (Real.log (n : ℝ) / Real.log (1 + ε)) * Real.log (1 + ε) ^ 2) :=
              (Real.sqrt_mul hnn1 _).symm
        _ = Real.sqrt (δ' * Real.log (1 + ε) * Real.log (n : ℝ)) := by
              congr 1; field_simp [hlog1ε.ne']
        _ = c_exp * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by positivity) _
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogn_ge) hc_pos.le
  have hpoly_le_α : C0 * u ^ 2 ≤ α := by
    have hlog_lhs : Real.log (C0 * u ^ 2) ≤ c_exp * Real.sqrt u := by
      rw [Real.log_mul hC0_pos.ne' (by positivity), Real.log_pow]
      have hq := hlog_quarter u hu_pos
      have hsqrt_eq : Real.sqrt u = u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu_pos]; congr 1; norm_num
      have hu14_ge1 : 1 ≤ u ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      have hu14_ge : 8 * (4 + Real.log C0) / c_exp + 1 ≤ u ^ ((1 : ℝ) / 4) := by
        have h1 : (8 * (4 + Real.log C0) / c_exp + 1) ^ (4 : ℕ) ≤ u :=
          (le_max_right 1 _).trans huK
        have hbase_nn : 0 ≤ 8 * (4 + Real.log C0) / c_exp + 1 := by positivity
        calc 8 * (4 + Real.log C0) / c_exp + 1
            = ((8 * (4 + Real.log C0) / c_exp + 1) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul hbase_nn]; norm_num
          _ ≤ u ^ ((1 : ℝ) / 4) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              exact_mod_cast h1
      have h8 : Real.log C0 + 2 * (4 * u ^ ((1 : ℝ) / 4)) ≤
          (8 * (4 + Real.log C0)) * u ^ ((1 : ℝ) / 4) := by nlinarith only [hlogC0_nn, hu14_ge1]
      have h9 : 8 * (4 + Real.log C0) ≤ c_exp * u ^ ((1 : ℝ) / 4) := by
        have h1 := (div_le_iff₀ hc_pos).mp
          (show 8 * (4 + Real.log C0) / c_exp ≤ u ^ ((1 : ℝ) / 4) by linarith)
        linarith
      have h10 : (8 * (4 + Real.log C0)) * u ^ ((1 : ℝ) / 4) ≤ c_exp * Real.sqrt u := by
        rw [hsqrt_eq]
        have hmul := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ u ^ ((1 : ℝ) / 4))
        linarith
      push_cast
      linarith
    calc C0 * u ^ 2 = Real.exp (Real.log (C0 * u ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log α) := Real.exp_le_exp.mpr (hlog_lhs.trans hlogα_ge)
      _ = α := Real.exp_log (by linarith)
  have ht_le : (t : ℝ) ≤ u / Real.log (1 + ε) + 1 := by
    rw [show t = ⌊Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ from mpcSteps_eq ..]
    have hfl := Nat.floor_le (by positivity :
      0 ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2)
    have hlb_le : δ' * Real.logb (1 + ε) (n : ℝ) ≤ (2 * u / Real.log (1 + ε)) ^ 2 := by
      rw [Real.logb]
      have h1 : Real.log (n : ℝ) / Real.log (1 + ε) ≤ 2 * u / Real.log (1 + ε) :=
        div_le_div_of_nonneg_right hlogn_le hlog1ε.le
      have h2 : 1 ≤ 2 * u / Real.log (1 + ε) := by rw [one_le_div hlog1ε]; linarith
      nlinarith
    have hsq : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) ≤ 2 * u / Real.log (1 + ε) := by
      calc _ ≤ Real.sqrt ((2 * u / Real.log (1 + ε)) ^ 2) := Real.sqrt_le_sqrt hlb_le
        _ = 2 * u / Real.log (1 + ε) := Real.sqrt_sq (by positivity)
    have hhalf : (2 * u / Real.log (1 + ε)) / 2 = u / Real.log (1 + ε) := by ring
    linarith
  have hceil_le : (⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊ : ℝ) ≤ (72 * u / ε ^ 2 + 1) * α := by
    have hc := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 36 * Real.log (n : ℝ) / ε ^ 2 * α)).le
    have h1 : 36 * Real.log (n : ℝ) / ε ^ 2 ≤ 72 * u / ε ^ 2 := by
      have := div_le_div_of_nonneg_right (show 36 * Real.log (n : ℝ) ≤ 72 * u by linarith)
        (sq_nonneg ε)
      linarith
    nlinarith
  have hcoef : (u / Real.log (1 + ε) + 1) * (72 * u / ε ^ 2 + 1) + 2 ≤ C0 * u ^ 2 := by
    have h2 : u ≤ u ^ 2 := by nlinarith
    have hu_quarter : u ≤ u ^ 2 / 4 := by nlinarith
    have h5 : (u / Real.log (1 + ε) + 1) * (72 * u / ε ^ 2 + 1) =
        72 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 + u / Real.log (1 + ε) +
          72 * u / ε ^ 2 + 1 := by field_simp [hε0.ne', hlog1ε.ne']; ring
    have h6 : u / Real.log (1 + ε) ≤ 1 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 := by
      have ha : 1 / Real.log (1 + ε) ≤ 1 / (ε ^ 2 * Real.log (1 + ε)) := by
        rw [div_le_div_iff₀ hlog1ε (by positivity)]
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      calc u / Real.log (1 + ε) = (1 / Real.log (1 + ε)) * u := by ring
        _ ≤ (1 / (ε ^ 2 * Real.log (1 + ε))) * u ^ 2 :=
            mul_le_mul ha h2 (by positivity) (by positivity)
    have h7 : 72 * u / ε ^ 2 ≤ 18 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 := by
      have ha : 1 / ε ^ 2 ≤ 1 / (ε ^ 2 * Real.log (1 + ε)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
        nlinarith
      calc 72 * u / ε ^ 2 = 72 * ((1 / ε ^ 2) * u) := by ring
        _ ≤ 72 * ((1 / (ε ^ 2 * Real.log (1 + ε))) * (u ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha hu_quarter (by positivity) (by positivity))
              (by norm_num)
        _ = 18 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 := by ring
    have h1_u2 : (3 : ℝ) ≤ 100 * u ^ 2 := by nlinarith
    have hrem : 0 ≤ 9 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 := by positivity
    have hC0_exp : C0 * u ^ 2 = (72 + 1 + 18 + 9) / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 +
        100 * u ^ 2 := by dsimp only [C0]; ring
    have hsplit : (72 + 1 + 18 + 9) / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 =
        72 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 + 1 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 +
        18 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 + 9 / (ε ^ 2 * Real.log (1 + ε)) * u ^ 2 := by ring
    linarith
  have hd_le : ((max 1 (t * ⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊) + 1 : ℕ) : ℝ) ≤
      (C0 * u ^ 2) * α := by
    have hprod : (t : ℝ) * (⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊ : ℝ) ≤
        (u / Real.log (1 + ε) + 1) * ((72 * u / ε ^ 2 + 1) * α) :=
      mul_le_mul ht_le hceil_le (Nat.cast_nonneg _) (by positivity)
    have hprod' : (u / Real.log (1 + ε) + 1) * ((72 * u / ε ^ 2 + 1) * α) + 2 * α ≤
        (C0 * u ^ 2) * α := by
      have := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ α by linarith)
      linarith
    rcases le_or_gt 1 (t * ⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊) with hge1 | hlt1
    · rw [Nat.max_eq_right hge1]; push_cast; linarith
    · rw [Nat.max_eq_left hlt1.le]; push_cast
      have h2_le : (2 : ℝ) ≤ C0 * u ^ 2 := by
        have hu2 : (2 : ℝ) ≤ u ^ 2 := by nlinarith only [hu4]
        nlinarith only [hC0_ge1, hu2]
      have hmul := mul_le_mul h2_le hα_ge1 (by norm_num) (by positivity)
      linarith
  calc _ ≤ (C0 * u ^ 2) * α := hd_le
    _ ≤ α * α := mul_le_mul_of_nonneg_right hpoly_le_α (by linarith)
    _ = α ^ 2 := (sq α).symm

private theorem eventually_fail_prob_le {ε δ' : ℝ} (hε0 : 0 < ε) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    ∀ᶠ n_V : ℕ in atTop,
      let n := 2 * n_V
      let t := mpcSteps n ε δ'
      let R_ph := mpcNumPhases n ε δ'
      let L_D := ⌊Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε))⌋₊ + 1
      let K_bs := Nat.clog 2 L_D + 1
      (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 +
        (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 5) ≤ 1 / (n_V : ℝ) := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have h1 := eventually_log_le_mul_rpow (Real.log (1 + ε) * δ' / 200) (1 / 4 : ℝ)
    (by positivity) (by norm_num)
  have h2 := eventually_const_le_rpow (200 / (δ' * Real.log (1 + ε)) + 100) (1 / 4 : ℝ)
    (by norm_num)
  filter_upwards [h1, h2, eventually_ge_atTop 16] with n_V hlog1 hC2 hn16
  intro n t R_ph L_D K_bs
  have hxpos : (0 : ℝ) < n_V := Nat.cast_pos.mpr (by omega)
  have h14 : (n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (n_V : ℝ) := by
    rw [← Real.rpow_add hxpos, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hsq2 : Real.sqrt (n_V : ℝ) * Real.sqrt (n_V : ℝ) = (n_V : ℝ) :=
    Real.mul_self_sqrt hxpos.le
  have hx14_ge1 : (1 : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n_V by omega)) (by norm_num)
  have hlog2n' := log_two_mul_le (show 2 ≤ n_V by omega)
  have hlb_le : Real.logb (1 + ε) (n : ℝ) ≤ (δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.logb, div_le_iff₀ hlog1ε]
    calc Real.log (n : ℝ) ≤ 2 * Real.log (n_V : ℝ) := hlog2n'
      _ ≤ 2 * ((Real.log (1 + ε) * δ' / 200) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) := by linarith
      _ = (δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4) * Real.log (1 + ε) := by ring
  have hsq_le : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1' : δ' * Real.logb (1 + ε) (n : ℝ) ≤ ((n_V : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      have : δ' * ((δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
        have hδsq : δ' * (δ' / 100) ≤ 1 := by nlinarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlb_le hδ'0.le
      nlinarith
    calc _ ≤ Real.sqrt (((n_V : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) := Real.sqrt_le_sqrt h1'
      _ = (n_V : ℝ) ^ ((1 : ℝ) / 4) := Real.sqrt_sq (by positivity)
  have ht_le : (t : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show t = ⌊Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ from mpcSteps_eq ..]
    exact (Nat.floor_le (by positivity)).trans (by linarith)
  have h100 : (100 : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    have : 0 < 200 / (δ' * Real.log (1 + ε)) := by positivity
    linarith
  have hR_le : (R_ph : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [R_ph]; rw [mpcNumPhases_eq]
    have hcl := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 16 * Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / δ')).le
    have hsq2' : 16 * Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / δ' ≤
        16 * (Real.sqrt (δ' * ((δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4))) / δ') := by
      have hsq1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlb_le hδ'0.le)
      have hdiv := div_le_div_of_nonneg_right hsq1 hδ'0.le
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    have hsq_tenth : Real.sqrt ((n_V : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) / 10 := by
      have : (n_V : ℝ) ^ ((1 : ℝ) / 4) ≤ ((n_V : ℝ) ^ ((1 : ℝ) / 4) / 10) ^ 2 := by nlinarith
      calc _ ≤ Real.sqrt (((n_V : ℝ) ^ ((1 : ℝ) / 4) / 10) ^ 2) := Real.sqrt_le_sqrt this
        _ = (n_V : ℝ) ^ ((1 : ℝ) / 4) / 10 := Real.sqrt_sq (by positivity)
    have h1' : δ' * ((δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) =
        (δ' / 10) ^ 2 * (n_V : ℝ) ^ ((1 : ℝ) / 4) := by ring
    have hsimp' : Real.sqrt (δ' * ((δ' / 100) * (n_V : ℝ) ^ ((1 : ℝ) / 4))) / δ' =
        (1 / 10) * Real.sqrt ((n_V : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [h1', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hδ'0.ne']
    rw [hsimp'] at hsq2'
    push_cast; linarith
  have hKbs_le : (K_bs : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
    have hL_le : (L_D : ℝ) ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
      dsimp only [L_D]
      have hfl := Nat.floor_le (Real.logb_nonneg h1ε (show (1 : ℝ) ≤ (n_V : ℝ) * (1 + ε) by
        have h1n : (1 : ℝ) ≤ n_V := by exact_mod_cast (show 1 ≤ n_V by omega)
        nlinarith only [h1n, h1ε]))
      have hmul : Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε)) =
          Real.logb (1 + ε) (n_V : ℝ) + 1 := by
        rw [Real.logb_mul hxpos.ne' h1εpos.ne', Real.logb_self_eq_one h1ε]
      have hlb_nV : Real.logb (1 + ε) (n_V : ℝ) ≤ (δ' / 200) * (n_V : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.logb, div_le_iff₀ hlog1ε]
        calc Real.log (n_V : ℝ)
            ≤ (Real.log (1 + ε) * δ' / 200) * (n_V : ℝ) ^ ((1 : ℝ) / 4) := hlog1
          _ = (δ' / 200) * (n_V : ℝ) ^ ((1 : ℝ) / 4) * Real.log (1 + ε) := by ring
      push_cast; nlinarith
    have hclog_le : Nat.clog 2 L_D ≤ L_D := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    dsimp only [K_bs]; push_cast
    have hclog_r : (Nat.clog 2 L_D : ℝ) ≤ (L_D : ℝ) := by exact_mod_cast hclog_le
    linarith
  have hprod_le : (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ)) ≤ (n_V : ℝ) := by
    have h3 : (n_V : ℝ) ^ ((1 : ℝ) / 4) * ((n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4) *
          ((n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hp : 0 ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have h2 := mul_le_mul_of_nonneg_left hx14_ge1
        (show 0 ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) by positivity)
      have h3' := mul_le_mul_of_nonneg_left h2 hp
      linarith
    calc (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ))
        ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) *
            ((n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hKbs_le (mul_le_mul hR_le ht_le (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ ≤ (n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4) *
            ((n_V : ℝ) ^ ((1 : ℝ) / 4) * (n_V : ℝ) ^ ((1 : ℝ) / 4)) := h3
      _ = (n_V : ℝ) := by rw [h14, hsq2]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hn5_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  have hsum_le : (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 + (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 5 ≤
      2 * ((R_ph : ℝ) * (t : ℝ)) / (n : ℝ) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (R_ph : ℝ) * (t : ℝ) by positivity)
      (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) hn5_ge
    have hrew : 2 * ((R_ph : ℝ) * (t : ℝ)) / (n : ℝ) ^ 2 =
        (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 + (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 := by ring
    linarith
  calc (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 + (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 5)
      ≤ (K_bs : ℝ) * (2 * ((R_ph : ℝ) * (t : ℝ)) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = 2 * ((K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ))) / (4 * (n_V : ℝ) ^ 2) := by
        have : (n : ℝ) ^ 2 = 4 * (n_V : ℝ) ^ 2 := by dsimp only [n]; push_cast; ring
        rw [this]; ring
    _ ≤ 2 * (n_V : ℝ) / (4 * (n_V : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / (n_V : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hxpos]; nlinarith

private theorem phaseMemoryOK_tail_bounds {S_in H B K_z b t d_cap M_cap C_mask : ℕ}
    {q : ℝ} (hq_ge : 1000 * ((H : ℝ) + (C_mask : ℝ) + 10) ≤ q)
    (hq96 : q ^ 96 ≤ (S_in : ℝ))
    (hWmask_le : K_z / b + 1 ≤ C_mask)
    (hKz_le_q : (K_z : ℝ) ≤ q) (ht_le_q : (t : ℝ) ≤ q) (hdcap_le_q3 : (d_cap : ℝ) ≤ q ^ 3)
    (hB_le_q32 : (B : ℝ) ≤ q ^ 32) (hM_le_q8 : (M_cap : ℝ) ≤ q ^ 8) :
    let W_m := K_z / b + 1
    let W_init := K_z * (t + 2 * d_cap + 3)
    let W_ball := M_cap * (t + 2 * d_cap + 3)
    (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S_in ∧
    B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_m + 3))) + 2) ≤ S_in ∧
    K_z * (W_m + 1) + 2 ≤ S_in ∧
    (3 + H * B) * max (B + 1) (2 * W_init + 5) + K_z * (W_ball + 1) ≤ S_in ∧
    B * (2 * max B (2 * W_init + 4) + 2) ≤ S_in ∧
    W_init * (4 * W_m + 9) + 2 ≤ S_in ∧
    K_z * (W_ball + 1) + (K_z * (M_cap + 1)) * (max 3 (W_ball + 1) + W_ball + 6) +
      (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S_in ∧
    B * (2 * max B (W_ball + 3) + 2) ≤ S_in ∧
    (t + 1) * (W_m + 1) + (3 + H * B) * (4 * K_z * (t + 1) + 1) ≤ S_in ∧
    B * (2 * max B (4 * K_z * (t + 1)) + 2) ≤ S_in ∧
    4 * K_z + 20 * W_m + 100 ≤ S_in ∧
    W_init + 10 ≤ S_in ∧
    4 * C_mask + 12 ≤ S_in := by
  intro W_m W_init W_ball
  have hq_ge10 : 10000 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq_mono : ∀ {a c : ℕ}, a ≤ c → q ^ a ≤ q ^ c := fun h ↦ pow_le_pow_right₀ hq1 h
  have hsmall_le_Sin : ∀ {x : ℕ}, (x : ℝ) ≤ q ^ 96 → x ≤ S_in := fun h ↦ by
    exact_mod_cast h.trans hq96
  have hWm_r : (W_m : ℝ) ≤ (C_mask : ℝ) := by exact_mod_cast hWmask_le
  have hWm_q : (W_m : ℝ) ≤ q := hWm_r.trans (by linarith)
  have hWi_le : (W_init : ℝ) ≤ q ^ 5 := by
    dsimp only [W_init]; push_cast
    have h1 : (t : ℝ) + 2 * (d_cap : ℝ) + 3 ≤ 4 * q ^ 3 := by
      have := hq_mono (show 1 ≤ 3 by decide)
      have := hq_mono (show 0 ≤ 3 by decide)
      linarith
    have h4q : 4 * q ^ 3 ≤ q * q ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq_pos.le 3)
    calc (K_z : ℝ) * ((t : ℝ) + 2 * (d_cap : ℝ) + 3)
        ≤ q * (4 * q ^ 3) := mul_le_mul hKz_le_q h1 (by positivity) hq_pos.le
      _ ≤ q * (q * q ^ 3) := mul_le_mul_of_nonneg_left h4q hq_pos.le
      _ = q ^ 5 := by ring
  have hWb_le : (W_ball : ℝ) ≤ q ^ 12 := by
    dsimp only [W_ball]; push_cast
    have h1 : (t : ℝ) + 2 * (d_cap : ℝ) + 3 ≤ 4 * q ^ 3 := by
      have := hq_mono (show 1 ≤ 3 by decide)
      have := hq_mono (show 0 ≤ 3 by decide)
      linarith
    have h4q : 4 * q ^ 3 ≤ q * q ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq_pos.le 3)
    calc (M_cap : ℝ) * ((t : ℝ) + 2 * (d_cap : ℝ) + 3)
        ≤ q ^ 8 * (4 * q ^ 3) := mul_le_mul hM_le_q8 h1 (by positivity) (by positivity)
      _ ≤ q ^ 8 * (q * q ^ 3) := mul_le_mul_of_nonneg_left h4q (pow_nonneg hq_pos.le 8)
      _ = q ^ 12 := by ring
  have hRcap_le : (K_z : ℝ) * ((M_cap : ℝ) + 1) ≤ q ^ 10 := by
    have h1 : (M_cap : ℝ) + 1 ≤ 2 * q ^ 8 := by
      have := hq_mono (show 0 ≤ 8 by decide); linarith
    have h2q : 2 * q ^ 8 ≤ q * q ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq_pos.le 8)
    calc (K_z : ℝ) * ((M_cap : ℝ) + 1)
        ≤ q * (2 * q ^ 8) := mul_le_mul hKz_le_q h1 (by positivity) hq_pos.le
      _ ≤ q * (q * q ^ 8) := mul_le_mul_of_nonneg_left h2q hq_pos.le
      _ = q ^ 10 := by ring
  have hHB_le : (3 : ℝ) + (H : ℝ) * (B : ℝ) ≤ q ^ 34 := by
    have h1 : (H : ℝ) * (B : ℝ) ≤ q * q ^ 32 :=
      mul_le_mul (by linarith) hB_le_q32 (Nat.cast_nonneg _) hq_pos.le
    have h3 : (3 : ℝ) ≤ q ^ 33 := by
      have := hq_mono (show 1 ≤ 33 by decide); linarith
    have h2 : q ^ 33 + q ^ 33 ≤ q ^ 34 := by
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 33)
      have : q * q ^ 33 = q ^ 34 := by ring
      linarith
    have : q * q ^ 32 = q ^ 33 := by ring
    linarith
  have hB1_33 : (B : ℝ) + 1 ≤ q ^ 33 := by
    have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 32)
    have h2 := hq_mono (show 0 ≤ 32 by decide)
    have : q * q ^ 32 = q ^ 33 := by ring
    linarith
  have hKz33 : 4 * (K_z : ℝ) + 5 ≤ q ^ 33 := by
    have h1 := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ q by linarith) hq_pos.le
    have h2 := hq_mono (show 2 ≤ 33 by decide)
    have : q * q = q ^ 2 := by ring
    linarith
  have hWi33 : 2 * (W_init : ℝ) + 5 ≤ q ^ 33 := by
    have h1 := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 5)
    have h2 := hq_mono (show 0 ≤ 5 by decide)
    have h3 := hq_mono (show 6 ≤ 33 by decide)
    have : q * q ^ 5 = q ^ 6 := by ring
    linarith
  have hWb13 : (W_ball : ℝ) + 4 ≤ q ^ 13 := by
    have h1 := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 12)
    have h2 := hq_mono (show 0 ≤ 12 by decide)
    have : q * q ^ 12 = q ^ 13 := by ring
    linarith
  have h2q33 : ∀ x : ℝ, x ≤ q ^ 33 → 2 * x + 2 ≤ q ^ 34 := fun x hx ↦ by
    have h1 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 33)
    have h2 := hq_mono (show 0 ≤ 33 by decide)
    have : q * q ^ 33 = q ^ 34 := by ring
    linarith
  have hAB_tail : (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max ((B : ℝ) + 1) (max (4 * (K_z : ℝ) + 1) (2 * (K_z : ℝ) + 5)) ≤ q ^ 33 :=
      max_le hB1_33 (max_le (by linarith) (by linarith))
    calc _ ≤ q ^ 34 * q ^ 33 := mul_le_mul hHB_le hm (by positivity) (by positivity)
      _ = q ^ 67 := by ring
      _ ≤ q ^ 96 := hq_mono (by decide)
  have hAB2_ok : B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_m + 3))) + 2) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max (B : ℝ) (max (4 * (K_z : ℝ)) (max (2 * (K_z : ℝ) + 4) ((W_m : ℝ) + 3))) ≤
        q ^ 33 := by
      have hWm33 : (W_m : ℝ) + 3 ≤ q ^ 33 := by
        have := hq_mono (show 2 ≤ 33 by decide); nlinarith
      exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) hWm33))
    calc _ ≤ q ^ 32 * q ^ 34 := mul_le_mul hB_le_q32 (h2q33 _ hm) (by positivity) (by positivity)
      _ = q ^ 66 := by ring
      _ ≤ q ^ 96 := hq_mono (by decide)
  have hKz_small : K_z * (W_m + 1) + 2 ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have h1 := mul_le_mul hKz_le_q (show (W_m : ℝ) + 1 ≤ 2 * q by linarith)
      (by positivity) hq_pos.le
    have h2 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 2)
    have h0 : (1 : ℝ) ≤ q ^ 2 := by simpa using hq_mono (show 0 ≤ 2 by decide)
    have h3 := hq_mono (show 3 ≤ 96 by decide)
    have : q * (2 * q) = 2 * q ^ 2 := by ring
    have : q * q ^ 2 = q ^ 3 := by ring
    linarith
  have hKzWb14 : (K_z : ℝ) * ((W_ball : ℝ) + 1) ≤ q ^ 14 := by
    calc (K_z : ℝ) * ((W_ball : ℝ) + 1)
        ≤ q * q ^ 13 := mul_le_mul hKz_le_q (by linarith) (by positivity) hq_pos.le
      _ = q ^ 14 := by ring
  have hC1_tail : (3 + H * B) * max (B + 1) (2 * W_init + 5) + K_z * (W_ball + 1) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max ((B : ℝ) + 1) (2 * (W_init : ℝ) + 5) ≤ q ^ 33 := max_le hB1_33 hWi33
    have hp1 : ((3 : ℝ) + (H : ℝ) * (B : ℝ)) *
        max ((B : ℝ) + 1) (2 * (W_init : ℝ) + 5) ≤ q ^ 67 := by
      calc _ ≤ q ^ 34 * q ^ 33 := mul_le_mul hHB_le hm (by positivity) (by positivity)
        _ = q ^ 67 := by ring
    have h67 := hq_mono (show 67 ≤ 95 by decide)
    have h14 := hq_mono (show 14 ≤ 95 by decide)
    have h96 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 95)
    have : q * q ^ 95 = q ^ 96 := by ring
    linarith
  have hC2_ok : B * (2 * max B (2 * W_init + 4) + 2) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max (B : ℝ) (2 * (W_init : ℝ) + 4) ≤ q ^ 33 :=
      max_le (by linarith) (by linarith)
    calc _ ≤ q ^ 32 * q ^ 34 := mul_le_mul hB_le_q32 (h2q33 _ hm) (by positivity) (by positivity)
      _ = q ^ 66 := by ring
      _ ≤ q ^ 96 := hq_mono (by decide)
  have hC4_ok : W_init * (4 * W_m + 9) + 2 ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have h1 : 4 * (W_m : ℝ) + 9 ≤ q ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (13 : ℝ) ≤ q by linarith) hq_pos.le
      have : q * q = q ^ 2 := by ring
      linarith
    have h2 : (W_init : ℝ) * (4 * (W_m : ℝ) + 9) ≤ q ^ 7 := by
      calc _ ≤ q ^ 5 * q ^ 2 := mul_le_mul hWi_le h1 (by positivity) (by positivity)
        _ = q ^ 7 := by ring
    have h7 := hq_mono (show 7 ≤ 95 by decide)
    have h96 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 95)
    have h0 := hq_mono (show 0 ≤ 95 by decide)
    have : q * q ^ 95 = q ^ 96 := by ring
    linarith
  have hD1_tail : K_z * (W_ball + 1) +
      (K_z * (M_cap + 1)) * (max 3 (W_ball + 1) + W_ball + 6) +
      (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hp2 : ((K_z : ℝ) * ((M_cap : ℝ) + 1)) *
        (max (3 : ℝ) ((W_ball : ℝ) + 1) + (W_ball : ℝ) + 6) ≤ q ^ 23 := by
      have hm : max (3 : ℝ) ((W_ball : ℝ) + 1) ≤ (W_ball : ℝ) + 3 :=
        max_le (by linarith) (by linarith)
      have h1 : max (3 : ℝ) ((W_ball : ℝ) + 1) + (W_ball : ℝ) + 6 ≤ q ^ 13 := by
        have h12 := mul_le_mul_of_nonneg_right (show (11 : ℝ) ≤ q by linarith)
          (pow_nonneg hq_pos.le 12)
        have h0 := hq_mono (show 0 ≤ 12 by decide)
        have : q * q ^ 12 = q ^ 13 := by ring
        linarith
      calc _ ≤ q ^ 10 * q ^ 13 := mul_le_mul hRcap_le h1 (by positivity) (by positivity)
        _ = q ^ 23 := by ring
    have hp3 : ((3 : ℝ) + (H : ℝ) * (B : ℝ)) * max ((B : ℝ) + 1) ((W_ball : ℝ) + 4) ≤ q ^ 67 := by
      have hm : max ((B : ℝ) + 1) ((W_ball : ℝ) + 4) ≤ q ^ 33 :=
        max_le hB1_33 (hWb13.trans (hq_mono (by decide)))
      calc _ ≤ q ^ 34 * q ^ 33 := mul_le_mul hHB_le hm (by positivity) (by positivity)
        _ = q ^ 67 := by ring
    have h14 := hq_mono (show 14 ≤ 95 by decide)
    have h23 := hq_mono (show 23 ≤ 95 by decide)
    have h67 := hq_mono (show 67 ≤ 95 by decide)
    have h96 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 95)
    have : q * q ^ 95 = q ^ 96 := by ring
    linarith
  have hD2_ok : B * (2 * max B (W_ball + 3) + 2) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max (B : ℝ) ((W_ball : ℝ) + 3) ≤ q ^ 33 :=
      max_le (by linarith) ((by linarith : (W_ball : ℝ) + 3 ≤ q ^ 13).trans (hq_mono (by decide)))
    calc _ ≤ q ^ 32 * q ^ 34 := mul_le_mul hB_le_q32 (h2q33 _ hm) (by positivity) (by positivity)
      _ = q ^ 66 := by ring
      _ ≤ q ^ 96 := hq_mono (by decide)
  have hKzt1 : 4 * (K_z : ℝ) * ((t : ℝ) + 1) + 1 ≤ q ^ 3 := by
    have h2 : (K_z : ℝ) * ((t : ℝ) + 1) ≤ q * (2 * q) :=
      mul_le_mul hKz_le_q (by linarith) (by positivity) hq_pos.le
    have h3 := mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 2)
    have h0 := hq_mono (show 0 ≤ 2 by decide)
    have : q * (2 * q) = 2 * q ^ 2 := by ring
    have : q * q ^ 2 = q ^ 3 := by ring
    linarith
  have hE1_tail : (t + 1) * (W_m + 1) + (3 + H * B) * (4 * K_z * (t + 1) + 1) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hp1 : ((t : ℝ) + 1) * ((W_m : ℝ) + 1) ≤ q ^ 3 := by
      have h1 := mul_le_mul (show (t : ℝ) + 1 ≤ 2 * q by linarith)
        (show (W_m : ℝ) + 1 ≤ 2 * q by linarith) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 2)
      have : (2 * q) * (2 * q) = 4 * q ^ 2 := by ring
      have : q * q ^ 2 = q ^ 3 := by ring
      linarith
    have hp2 : ((3 : ℝ) + (H : ℝ) * (B : ℝ)) * (4 * (K_z : ℝ) * ((t : ℝ) + 1) + 1) ≤ q ^ 37 := by
      calc _ ≤ q ^ 34 * q ^ 3 := mul_le_mul hHB_le hKzt1 (by positivity) (by positivity)
        _ = q ^ 37 := by ring
    have h3 := hq_mono (show 3 ≤ 95 by decide)
    have h37 := hq_mono (show 37 ≤ 95 by decide)
    have h96 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 95)
    have : q * q ^ 95 = q ^ 96 := by ring
    linarith
  have hE2_ok : B * (2 * max B (4 * K_z * (t + 1)) + 2) ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have hm : max (B : ℝ) (4 * (K_z : ℝ) * ((t : ℝ) + 1)) ≤ q ^ 33 :=
      max_le (by linarith) ((by linarith : 4 * (K_z : ℝ) * ((t : ℝ) + 1) ≤ q ^ 3).trans
        (hq_mono (by decide)))
    calc _ ≤ q ^ 32 * q ^ 34 := mul_le_mul hB_le_q32 (h2q33 _ hm) (by positivity) (by positivity)
      _ = q ^ 66 := by ring
      _ ≤ q ^ 96 := hq_mono (by decide)
  have hKz_le_Sin : 4 * K_z + 20 * W_m + 100 ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have h1 := hq_mono (show 2 ≤ 96 by decide)
    have h2 := mul_le_mul_of_nonneg_right (show (124 : ℝ) ≤ q by linarith) hq_pos.le
    have : q * q = q ^ 2 := by ring
    linarith
  have hWi_le_Sin : W_init + 10 ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have h1 := hq_mono (show 5 ≤ 95 by decide)
    have h0 := hq_mono (show 0 ≤ 95 by decide)
    have h96 := mul_le_mul_of_nonneg_right (show (11 : ℝ) ≤ q by linarith) (pow_nonneg hq_pos.le 95)
    have : q * q ^ 95 = q ^ 96 := by ring
    linarith
  have hCm_le_Sin : 4 * C_mask + 12 ≤ S_in := by
    apply hsmall_le_Sin; push_cast
    have h1 := hq_mono (show 1 ≤ 96 by decide)
    linarith
  exact ⟨hAB_tail, hAB2_ok, hKz_small, hC1_tail, hC2_ok, hC4_ok, hD1_tail, hD2_ok, hE1_tail,
    hE2_ok, hKz_le_Sin, hWi_le_Sin, hCm_le_Sin⟩

private theorem phaseMemoryOK_of_q_bounds {S S_in H B E_cap K_z b t d_cap M_cap C_mask : ℕ}
    {q : ℝ} (hq_ge : 1000 * ((H : ℝ) + (C_mask : ℝ) + 10) ≤ q)
    (hq96 : q ^ 96 ≤ (S_in : ℝ))
    (hWmask_le : K_z / b + 1 ≤ C_mask)
    (hKz_le_q : (K_z : ℝ) ≤ q) (ht_le_q : (t : ℝ) ≤ q) (hdcap_le_q3 : (d_cap : ℝ) ≤ q ^ 3)
    (hB_le_q32 : (B : ℝ) ≤ q ^ 32) (hM_le_q8 : (M_cap : ℝ) ≤ q ^ 8)
    (hE_le_Sin : E_cap ≤ S_in)
    (hS_ge : 40 * (C_mask + 4) * S_in ≤ S) :
    PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5 := by
  obtain ⟨hAB_tail, hAB2_ok, hKz_small, hC1_tail, hC2_ok, hC4_ok, hD1_tail, hD2_ok, hE1_tail,
    hE2_ok, hKz_le_Sin, hWi_le_Sin, hCm_le_Sin⟩ :=
    phaseMemoryOK_tail_bounds hq_ge hq96 hWmask_le hKz_le_q ht_le_q hdcap_le_q3 hB_le_q32 hM_le_q8
  set W_m := K_z / b + 1
  set W_init := K_z * (t + 2 * d_cap + 3)
  set W_ball := M_cap * (t + 2 * d_cap + 3)
  have hS_split : (20 * C_mask + 60) * S_in + 10 * S_in ≤ S := by
    have h1 : (20 * C_mask + 60) + 10 ≤ 40 * (C_mask + 4) := by omega
    have h2 := Nat.mul_le_mul_right S_in h1
    rw [Nat.add_mul] at h2
    exact h2.trans hS_ge
  have hE_mul : ∀ c : ℕ, c ≤ 20 * C_mask + 60 → c * E_cap ≤ (20 * C_mask + 60) * S_in :=
    fun c hc ↦ Nat.mul_le_mul hc hE_le_Sin
  have hWm_le : W_m ≤ C_mask := hWmask_le
  have hWm_eq : K_z / b + 1 = W_m := rfl
  have hWi_eq : K_z * (t + 2 * d_cap + 3) = W_init := rfl
  have hWb_eq : M_cap * (t + 2 * d_cap + 3) = W_ball := rfl
  apply phaseMemoryOK_intro
  · simp only [hWm_eq]
    have hmax : max 3 (W_m + 1) ≤ C_mask + 3 := max_le (Nat.le_add_left _ _) (by omega)
    have h1 : E_cap * (W_m + 1) ≤ E_cap * (C_mask + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hWm_le 1)
    have h2 : (2 * E_cap + 1) * (max 3 (W_m + 1) + W_m + 6) ≤
        (2 * E_cap + 1) * (2 * C_mask + 9) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (8 * C_mask + 28) * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul _ (by omega)
    have h4 : 4 * (E_cap * (C_mask + 1)) + (2 * E_cap + 1) * (2 * C_mask + 9) + 6 * E_cap =
        (8 * C_mask + 28) * E_cap + (2 * C_mask + 9) := by ring
    omega
  · simp only [hWm_eq]; exact hAB2_ok.trans (by omega)
  · simp only [hWm_eq]
    have hmax : max 3 (W_m + 1) ≤ C_mask + 3 := max_le (Nat.le_add_left _ _) (by omega)
    have h1 : (2 * E_cap + 1) * (max 3 (W_m + 1) + 3) ≤ (2 * E_cap + 1) * (C_mask + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 * C_mask + 12) * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul _ (by omega)
    have h3 : (2 * E_cap + 1) * (C_mask + 6) = (2 * C_mask + 12) * E_cap + (C_mask + 6) := by ring
    omega
  · simp only [hWm_eq]; exact (max_le (by omega) hKz_small).trans (by omega)
  · simp only [hWm_eq, hWi_eq, hWb_eq]
    have h1 : E_cap * (W_m + 1) ≤ E_cap * (C_mask + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hWm_le 1)
    have h2 : (2 * E_cap + 1) * (4 * W_m + 8 + 2) ≤ (2 * E_cap + 1) * (4 * C_mask + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (12 * C_mask + 28) * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul _ (by omega)
    have h4 : 4 * (E_cap * (C_mask + 1)) + (2 * E_cap + 1) * (4 * C_mask + 10) + 4 * E_cap =
        (12 * C_mask + 28) * E_cap + (4 * C_mask + 10) := by ring
    omega
  · simp only [hWi_eq]; exact hC2_ok.trans (by omega)
  · simp only [hWm_eq, hWi_eq]
    have h1 : (2 * E_cap + 1) * (4 * W_m + 8 + 3) ≤ (2 * E_cap + 1) * (4 * C_mask + 11) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (8 * C_mask + 22) * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul _ (by omega)
    have h3 : (2 * E_cap + 1) * (4 * C_mask + 11) =
        (8 * C_mask + 22) * E_cap + (4 * C_mask + 11) := by ring
    omega
  · simp only [hWm_eq, hWi_eq]; exact (max_le (by omega) hC4_ok).trans (by omega)
  · simp only [hWm_eq, hWb_eq]
    have h2E : 2 * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul 2 (by omega)
    omega
  · simp only [hWb_eq]; exact hD2_ok.trans (by omega)
  · simp only [hWb_eq]
    have h1 : (K_z * (M_cap + 1)) * (max 3 (W_ball + 1) + 3) ≤
        (K_z * (M_cap + 1)) * (max 3 (W_ball + 1) + W_ball + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    exact (h1.trans (by omega : _ ≤ S_in)).trans (by omega)
  · simp only [hWm_eq]
    have h2E : 2 * E_cap ≤ (20 * C_mask + 60) * S_in := hE_mul 2 (by omega)
    omega
  · exact hE2_ok.trans (by omega)

private theorem binarySearchRounds_le_of_bounds {ε δ' : ℝ} (hε0 : 0 < ε) (hδ'0 : 0 < δ')
    (hδ'1 : δ' ≤ 1) (H D_key n_V : ℕ) (hn16 : 16 ≤ n_V) :
    let A_ε : ℝ := 1 / Real.log (1 + ε) + 2
    let c_ph : ℝ := 16 * Real.sqrt (2 * δ' / Real.log (1 + ε)) / δ' + 4
    let c_bs : ℝ := (Real.log A_ε + 1) / Real.log 2 + 3
    let c_step : ℝ := ((D_key * (H + H + 1) + (H + H) + 1 : ℕ) : ℝ) * (c_bs + 1) +
      ((stageABRounds H D_key + (D_key * (H + H + 1) + (H + H + 1)) + (H + H) : ℕ) : ℝ) + 1
    let c_ev : ℝ := ((evalPotRounds H D_key : ℕ) : ℝ) + 1
    let C_R : ℝ := c_bs * (c_ph * c_step + c_ev) + 1
    let n := 2 * n_V
    let t := mpcSteps n ε δ'
    let R_ph := mpcNumPhases n ε δ'
    let L_D := ⌊Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε))⌋₊ + 1
    let K_bs := Nat.clog 2 L_D + 1
    let k := Nat.clog 2 (t + 1)
    (binarySearchRounds H D_key k R_ph K_bs : ℝ) ≤
      C_R * Real.sqrt (Real.log (n_V : ℝ) + 1) *
        (Real.log (Real.log (n_V : ℝ) + 2) + 1) ^ 2 := by
  intro A_ε c_ph c_bs c_step c_ev C_R n t R_ph L_D K_bs k
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxpos : (0 : ℝ) < n_V := Nat.cast_pos.mpr (by omega)
  have hA_ge2 : 2 ≤ A_ε := by
    dsimp only [A_ε]
    have hpos : 0 < 1 / Real.log (1 + ε) := by positivity
    linarith
  have hlogA_nn : 0 ≤ Real.log A_ε := Real.log_nonneg (by linarith)
  have hlog2n' := log_two_mul_le (show 2 ≤ n_V by omega)
  set L1 : ℝ := Real.log (n_V : ℝ) + 1
  set LL : ℝ := Real.log (Real.log (n_V : ℝ) + 2) + 1
  have hlog_ge1 : 1 ≤ Real.log (n_V : ℝ) := by
    have hlog_half : Real.log ((1 : ℝ) / 2) ≤ (1 : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      rw [one_div, Real.log_inv] at hlog_half; linarith
    have hlog16 : (2 : ℝ) ≤ Real.log (16 : ℝ) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]; push_cast; linarith
    have hle16 : (16 : ℝ) ≤ (n_V : ℝ) := by exact_mod_cast hn16
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16) hle16]
  have hL1_ge1 : 1 ≤ L1 := by dsimp only [L1]; linarith
  have hsqL1_ge1 : 1 ≤ Real.sqrt L1 := Real.one_le_sqrt.mpr hL1_ge1
  have hLL_ge1 : 1 ≤ LL := by
    have : 0 ≤ Real.log (Real.log (n_V : ℝ) + 2) := Real.log_nonneg (by linarith)
    dsimp only [LL]; linarith
  have hRph_bd : (R_ph : ℝ) ≤ c_ph * Real.sqrt L1 := by
    dsimp only [R_ph]; rw [mpcNumPhases_eq]
    have hcl := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 16 * Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / δ')).le
    have hsq : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) ≤
        Real.sqrt (2 * δ' / Real.log (1 + ε)) * Real.sqrt L1 := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [Real.logb]
      calc δ' * (Real.log (n : ℝ) / Real.log (1 + ε))
          ≤ δ' * (2 * Real.log (n_V : ℝ) / Real.log (1 + ε)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog2n' hlog1ε.le) hδ'0.le
        _ = (2 * δ' / Real.log (1 + ε)) * Real.log (n_V : ℝ) := by ring
        _ ≤ (2 * δ' / Real.log (1 + ε)) * L1 :=
            mul_le_mul_of_nonneg_left (by dsimp only [L1]; linarith) (by positivity)
    dsimp only [c_ph]; push_cast
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16)) hδ'0.le
    have : 16 * (Real.sqrt (2 * δ' / Real.log (1 + ε)) * Real.sqrt L1) / δ' =
        (16 * Real.sqrt (2 * δ' / Real.log (1 + ε)) / δ') * Real.sqrt L1 := by ring
    linarith
  have hKbs_bd : (K_bs : ℝ) ≤ c_bs * LL := by
    have hLD_le : (L_D : ℝ) ≤ A_ε * (Real.log (n_V : ℝ) + 2) := by
      dsimp only [L_D]
      have hfl := Nat.floor_le (Real.logb_nonneg h1ε (show (1 : ℝ) ≤ (n_V : ℝ) * (1 + ε) by
        have h1n : (1 : ℝ) ≤ n_V := by exact_mod_cast (show 1 ≤ n_V by omega)
        nlinarith only [h1n, h1ε]))
      have hmul : Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε)) =
          Real.log (n_V : ℝ) / Real.log (1 + ε) + 1 := by
        rw [Real.logb_mul hxpos.ne' h1εpos.ne', Real.logb_self_eq_one h1ε, Real.logb]
      have hdiv : Real.log (n_V : ℝ) / Real.log (1 + ε) ≤
          (1 / Real.log (1 + ε)) * (Real.log (n_V : ℝ) + 2) := by
        have : (1 / Real.log (1 + ε)) * (Real.log (n_V : ℝ) + 2) =
            Real.log (n_V : ℝ) / Real.log (1 + ε) + 2 / Real.log (1 + ε) := by ring
        have : 0 ≤ 2 / Real.log (1 + ε) := by positivity
        linarith
      dsimp only [A_ε]; push_cast; nlinarith
    have hlogLD : Real.log (L_D : ℝ) ≤ (Real.log A_ε + 1) * LL := by
      have h1 : Real.log (L_D : ℝ) ≤ Real.log (A_ε * (Real.log (n_V : ℝ) + 2)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hLD_le
      rw [Real.log_mul (by linarith) (by linarith)] at h1
      have h2 : Real.log (Real.log (n_V : ℝ) + 2) ≤ LL := by dsimp only [LL]; linarith
      nlinarith
    have hc := nat_clog_le_real_log (show 1 ≤ L_D by omega)
    have hdiv : Real.log (L_D : ℝ) / Real.log 2 ≤ ((Real.log A_ε + 1) / Real.log 2) * LL := by
      rw [div_le_iff₀ hlog2]
      have : ((Real.log A_ε + 1) / Real.log 2) * LL * Real.log 2 =
          (Real.log A_ε + 1) * LL := by field_simp [hlog2.ne']
      linarith
    dsimp only [K_bs, c_bs]; push_cast; nlinarith
  have ht_le_4LD : t + 1 ≤ 4 * L_D := by
    have hfl : (t : ℝ) ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2 := by
      rw [show t = ⌊Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ from mpcSteps_eq ..]
      exact Nat.floor_le (by positivity)
    have hlb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
      Real.logb_nonneg h1ε (by exact_mod_cast (show 1 ≤ n by omega))
    have hsq : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) ≤ Real.logb (1 + ε) (n : ℝ) + 1 := by
      calc _ ≤ Real.sqrt ((Real.logb (1 + ε) (n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.logb (1 + ε) (n : ℝ) + 1 := Real.sqrt_sq (by linarith)
    have hlb_n : Real.logb (1 + ε) (n : ℝ) ≤ 2 * Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε)) := by
      rw [Real.logb_mul hxpos.ne' h1εpos.ne', Real.logb_self_eq_one h1ε, Real.logb, Real.logb]
      have := div_le_div_of_nonneg_right hlog2n' hlog1ε.le
      have : 2 * Real.log (n_V : ℝ) / Real.log (1 + ε) =
          2 * (Real.log (n_V : ℝ) / Real.log (1 + ε)) := by ring
      linarith
    have hLD_ge : Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε)) ≤ (L_D : ℝ) := by
      dsimp only [L_D]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hLD_ge1 : (1 : ℝ) ≤ (L_D : ℝ) := by exact_mod_cast (show 1 ≤ L_D by omega)
    have : ((t + 1 : ℕ) : ℝ) ≤ 4 * (L_D : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hk_le_Kbs : k ≤ K_bs + 1 := by
    have h1 : t + 1 ≤ 2 ^ (Nat.clog 2 L_D + 2) := by
      have hLD := (Nat.clog_le_iff_le_pow (by decide)).mp
        (le_rfl : Nat.clog 2 L_D ≤ Nat.clog 2 L_D)
      calc t + 1 ≤ 4 * L_D := ht_le_4LD
        _ ≤ 4 * 2 ^ Nat.clog 2 L_D := Nat.mul_le_mul_left 4 hLD
        _ = 2 ^ (Nat.clog 2 L_D + 2) := by rw [pow_add]; ring
    have h2 := Nat.clog_le_of_le_pow h1
    dsimp only [k, K_bs]; omega
  have hk_bd : (k : ℝ) ≤ (c_bs + 1) * LL := by
    have h1 : (k : ℝ) ≤ (K_bs : ℝ) + 1 := by exact_mod_cast hk_le_Kbs
    linarith
  have hsp_bd : (singlePhaseRounds H D_key k : ℝ) ≤ c_step * LL := by
    rw [singlePhaseRounds_eq, stageDERounds_eq]; dsimp only [c_step]; push_cast
    have hnonneg : (0 : ℝ) ≤ ((D_key * (H + H + 1) + (H + H) + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hk_bd hnonneg
    have hbase_nn : (0 : ℝ) ≤
        ((stageABRounds H D_key + (D_key * (H + H + 1) + (H + H + 1)) + (H + H) : ℕ) : ℝ) := by
      positivity
    have hbase_le := mul_le_mul_of_nonneg_left hLL_ge1 hbase_nn
    push_cast at hmul hbase_le ⊢
    linarith
  have hstep_bd : (bsStepRounds H D_key k R_ph : ℝ) ≤
      (c_ph * c_step + c_ev) * Real.sqrt L1 * LL := by
    rw [bsStepRounds_eq]; push_cast
    have hp1 : (R_ph : ℝ) * (singlePhaseRounds H D_key k : ℝ) ≤
        (c_ph * Real.sqrt L1) * (c_step * LL) :=
      mul_le_mul hRph_bd hsp_bd (Nat.cast_nonneg _) (by positivity)
    have hp2 : (evalPotRounds H D_key : ℝ) ≤ c_ev * Real.sqrt L1 * LL := by
      have h1 : (evalPotRounds H D_key : ℝ) ≤ c_ev := by dsimp only [c_ev]; linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt L1 * LL := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c_ev by positivity)
      linarith
    linarith
  rw [binarySearchRounds_eq]; push_cast
  have hmul : (K_bs : ℝ) * (bsStepRounds H D_key k R_ph : ℝ) ≤
      (c_bs * LL) * ((c_ph * c_step + c_ev) * Real.sqrt L1 * LL) :=
    mul_le_mul hKbs_bd hstep_bd (Nat.cast_nonneg _) (by positivity)
  have hrew : (c_bs * LL) * ((c_ph * c_step + c_ev) * Real.sqrt L1 * LL) =
      (c_bs * (c_ph * c_step + c_ev)) * Real.sqrt L1 * LL ^ 2 := by ring
  rw [hrew] at hmul
  have hCR_ge : c_bs * (c_ph * c_step + c_ev) ≤ C_R := by dsimp only [C_R]; linarith
  have hmul2 := mul_le_mul_of_nonneg_right hCR_ge (show 0 ≤ Real.sqrt L1 * LL ^ 2 by positivity)
  linarith

/-- Bundled threshold theorem providing `(N₀, C_R)` so that for all `n_V ≥ N₀` and `m ≤ n_V²`,
every capacity, ball-size, key-range, tree-depth, round-complexity, memory, and
failure-probability requirement of `mpcBinarySearch_spec` and `bsAllStepsGood_fail_prob_le` holds
simultaneously. -/
theorem exists_mpc_threshold {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let δ' := δ / 128
    let H := ⌈16 / δ⌉₊ + 2
    let D_key := ⌈24 / δ⌉₊ + 2
    let C_mask := ⌈2 * Real.log 2 / Real.log (1 + ε)⌉₊ + 3
    let C_S_large := 40 * (C_mask + 4)
    ∃ (N₀ : ℕ) (C_R : ℝ), 4 ≤ N₀ ∧ 1 ≤ C_R ∧
      ∀ (n_V m : ℕ), N₀ ≤ n_V → m ≤ n_V ^ 2 →
        let n := 2 * n_V
        let t := mpcSteps n ε δ'
        let α := mpcAlphaRepaired n ε δ'
        let R_ph := mpcNumPhases n ε δ'
        let L_D := ⌊Real.logb (1 + ε) ((n_V : ℝ) * (1 + ε))⌋₊ + 1
        let K_z := ⌊Real.logb (1 + ε) (n_V : ℝ)⌋₊ + 1
        let K_bs := Nat.clog 2 L_D + 1
        let b := max 1 (Nat.log 2 n_V)
        let S_in := max 2 ⌊(n_V : ℝ) ^ δ⌋₊
        let E_cap := S_in / 2
        let B := ⌊(n_V : ℝ) ^ (δ / 4)⌋₊
        let k := Nat.clog 2 (t + 1)
        let d_cap := max 1 (t * ⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊)
        let M_cap := ⌊(n_V : ℝ) ^ (δ / 16)⌋₊
        let N_in := m / (S_in / 2) + 1
        let N := max (2 * n_V) N_in
        let S := C_S_large * S_in
        2 ≤ B ∧ N ≤ B ^ H ∧ 1 ≤ M_cap ∧ 2 * K_z * (2 * n_V) ≤ B ^ D_key ∧
        t ≤ 2 ^ k - 1 ∧ (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap ∧ L_D < 2 ^ K_bs ∧
        4 / ε ≤ mpcGamma n ε δ' ∧ 1 ≤ α ∧
        PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5 ∧
        (S : ℝ) ≤ (C_S_large : ℝ) * (n_V : ℝ) ^ δ ∧
        (N : ℝ) * (S : ℝ) ≤ (4 * (C_S_large : ℝ)) * ((n_V : ℝ) ^ (1 + δ) + (m : ℝ)) ∧
        (binarySearchRounds H D_key k R_ph K_bs : ℝ) ≤
          C_R * Real.sqrt (Real.log (n_V : ℝ) + 1) *
            (Real.log (Real.log (n_V : ℝ) + 2) + 1) ^ 2 ∧
        (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 2 +
          (R_ph : ℝ) * (t : ℝ) / (n : ℝ) ^ 5) ≤ 1 / (n_V : ℝ) := by
  intro δ' H D_key C_mask C_S_large
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_rpow_2 : ∀ᶠ n_V : ℕ in atTop, (4 : ℝ) ≤ (n_V : ℝ) ^ (δ / 4) :=
    eventually_const_le_rpow 4 (δ / 4) (by positivity)
  have hev_rpow_M : ∀ᶠ n_V : ℕ in atTop, (4 : ℝ) ≤ (n_V : ℝ) ^ (δ / 16) :=
    eventually_const_le_rpow 4 (δ / 16) (by positivity)
  have hev_rpow_S : ∀ᶠ n_V : ℕ in atTop, (4 : ℝ) ≤ (n_V : ℝ) ^ δ :=
    eventually_const_le_rpow 4 δ hδ0
  have hev_M_dom : ∀ᶠ n_V : ℕ in atTop,
      ((2 * n_V : ℕ) : ℝ) ^ (δ / 64) + 2 ≤ (n_V : ℝ) ^ (δ / 16) := by
    have h1 := eventually_const_le_rpow (2 * (2 : ℝ) ^ (δ / 64)) (3 * δ / 64) (by positivity)
    have h2 := eventually_const_le_rpow 4 (δ / 16) (by positivity)
    filter_upwards [h1, h2, eventually_ge_atTop 1] with n_V h1' h2' hn1
    have hxpos : (0 : ℝ) < n_V := Nat.cast_pos.mpr (by omega)
    have hpow_split : ((2 * n_V : ℕ) : ℝ) ^ (δ / 64) =
        (2 : ℝ) ^ (δ / 64) * (n_V : ℝ) ^ (δ / 64) := by
      have : ((2 * n_V : ℕ) : ℝ) = (2 : ℝ) * (n_V : ℝ) := by push_cast; ring
      rw [this, Real.mul_rpow (by norm_num) hxpos.le]
    have hprod : (n_V : ℝ) ^ (δ / 64) * (n_V : ℝ) ^ (3 * δ / 64) = (n_V : ℝ) ^ (δ / 16) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hhalf : ((2 * n_V : ℕ) : ℝ) ^ (δ / 64) ≤ (n_V : ℝ) ^ (δ / 16) / 2 := by
      rw [hpow_split, le_div_iff₀ (by norm_num)]
      calc (2 : ℝ) ^ (δ / 64) * (n_V : ℝ) ^ (δ / 64) * 2
          = (2 * (2 : ℝ) ^ (δ / 64)) * (n_V : ℝ) ^ (δ / 64) := by ring
        _ ≤ (n_V : ℝ) ^ (3 * δ / 64) * (n_V : ℝ) ^ (δ / 64) :=
            mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hxpos.le _)
        _ = (n_V : ℝ) ^ (δ / 16) := by rw [mul_comm, hprod]
    linarith
  have hev_gamma : ∀ᶠ n_V : ℕ in atTop, 4 / ε ≤ mpcGamma (2 * n_V) ε δ' := by
    set L := max 0 (8 * Real.log (4 / ε) / Real.log (1 + ε))
    filter_upwards [eventually_const_le_log (L ^ 2 * Real.log (1 + ε) / δ'),
      eventually_ge_atTop 2] with n_V hlog hn2
    rw [mpcGamma_eq]
    have hlog_ge : Real.log (n_V : ℝ) ≤ Real.log ((2 * n_V : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n_V ≤ 2 * n_V))
    have hlb : L ^ 2 ≤ δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ) := by
      rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog1ε]
      have h1 := (div_le_iff₀ hδ'0).mp hlog
      nlinarith
    have hsq : L ≤ Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) := by
      calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq (le_max_left 0 _)).symm
        _ ≤ Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) := Real.sqrt_le_sqrt hlb
    have hexp : Real.log (4 / ε) ≤
        Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) / 8 * Real.log (1 + ε) := by
      have hL1 : 8 * Real.log (4 / ε) / Real.log (1 + ε) ≤ L := le_max_right _ _
      have hL2 : Real.log (4 / ε) ≤ L / 8 * Real.log (1 + ε) := by
        have := (div_le_iff₀ hlog1ε).mp hL1; linarith
      nlinarith
    calc 4 / ε = Real.exp (Real.log (4 / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) / 8 *
            Real.log (1 + ε)) := Real.exp_le_exp.mpr hexp
      _ = (1 + ε) ^ (Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) / 8) := by
          rw [Real.rpow_def_of_pos h1εpos, mul_comm]
  have hev_dcap_le_a2 := eventually_dcap_le_alpha_sq hε0 hε1 hδ'0 hδ'1
  have hev_log_small : ∀ᶠ n_V : ℕ in atTop,
      Real.log (n_V : ℝ) ≤ (ε ^ 2 * Real.log (1 + ε) / 200) * (n_V : ℝ) ^ (δ / 128) :=
    eventually_log_le_mul_rpow _ (δ / 128) (by positivity) (by positivity)
  have hev_α_small : ∀ᶠ n_V : ℕ in atTop,
      mpcAlphaRepaired (2 * n_V) ε δ' ≤ (n_V : ℝ) ^ (δ / 128) := by
    have h1 := eventually_sqrt_log_le
      ((δ / 128) / (Real.sqrt (2 * δ' * Real.log (1 + ε)) + 1)) (by positivity)
    filter_upwards [h1, eventually_ge_atTop 2] with n_V hsq hn2
    rw [mpcAlphaRepaired_eq, Real.rpow_def_of_pos h1εpos,
      Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
    apply Real.exp_le_exp.mpr
    have hlog_nn : 0 ≤ Real.log (n_V : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n_V by omega))
    have hlog2n' := log_two_mul_le hn2
    have hrew : Real.log (1 + ε) * Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ)) ≤
        Real.sqrt (2 * δ' * Real.log (1 + ε)) * Real.sqrt (Real.log (n_V : ℝ)) := by
      rw [Real.logb]
      have hnn1 : 0 ≤ δ' * (Real.log ((2 * n_V : ℕ) : ℝ) / Real.log (1 + ε)) := by positivity
      calc Real.log (1 + ε) * Real.sqrt (δ' * (Real.log ((2 * n_V : ℕ) : ℝ) / Real.log (1 + ε)))
          = Real.sqrt (Real.log (1 + ε) ^ 2) *
              Real.sqrt (δ' * (Real.log ((2 * n_V : ℕ) : ℝ) / Real.log (1 + ε))) := by
                rw [Real.sqrt_sq hlog1ε.le]
        _ = Real.sqrt (Real.log (1 + ε) ^ 2 *
              (δ' * (Real.log ((2 * n_V : ℕ) : ℝ) / Real.log (1 + ε)))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (δ' * Real.log (1 + ε) * Real.log ((2 * n_V : ℕ) : ℝ)) := by
              congr 1; field_simp [hlog1ε.ne']
        _ ≤ Real.sqrt (2 * δ' * Real.log (1 + ε) * Real.log (n_V : ℝ)) := by
              apply Real.sqrt_le_sqrt
              have hmul := mul_le_mul_of_nonneg_left hlog2n'
                (mul_nonneg hδ'0.le hlog1ε.le)
              linarith
        _ = Real.sqrt (2 * δ' * Real.log (1 + ε)) * Real.sqrt (Real.log (n_V : ℝ)) :=
              Real.sqrt_mul (by positivity) _
    have hcoef : Real.sqrt (2 * δ' * Real.log (1 + ε)) *
        ((δ / 128) / (Real.sqrt (2 * δ' * Real.log (1 + ε)) + 1)) ≤ δ / 128 := by
      have hpos : 0 < Real.sqrt (2 * δ' * Real.log (1 + ε)) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    calc Real.log (1 + ε) * Real.sqrt (δ' * Real.logb (1 + ε) ((2 * n_V : ℕ) : ℝ))
        ≤ Real.sqrt (2 * δ' * Real.log (1 + ε)) * Real.sqrt (Real.log (n_V : ℝ)) := hrew
      _ ≤ Real.sqrt (2 * δ' * Real.log (1 + ε)) *
            (((δ / 128) / (Real.sqrt (2 * δ' * Real.log (1 + ε)) + 1)) * Real.log (n_V : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.sqrt (2 * δ' * Real.log (1 + ε)) *
            ((δ / 128) / (Real.sqrt (2 * δ' * Real.log (1 + ε)) + 1))) *
            Real.log (n_V : ℝ) := by ring
      _ ≤ (δ / 128) * Real.log (n_V : ℝ) := mul_le_mul_of_nonneg_right hcoef hlog_nn
      _ = Real.log (n_V : ℝ) * (δ / 128) := by ring
  have hev_rpow_128 : ∀ᶠ n_V : ℕ in atTop,
      (1000 : ℝ) * ((H : ℝ) + (C_mask : ℝ) + 10) ≤ (n_V : ℝ) ^ (δ / 128) :=
    eventually_const_le_rpow _ (δ / 128) (by positivity)
  have hev_BH : ∀ᶠ n_V : ℕ in atTop,
      (2 * n_V ^ 2 + 2 : ℝ) ≤ ((⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℕ) : ℝ) ^ H := by
    have h1 := eventually_const_le_rpow (4 * (2 : ℝ) ^ H) (2 : ℝ) (by norm_num)
    filter_upwards [h1, hev_rpow_2, eventually_ge_atTop 4] with n_V h1' hB4 hn4
    have hB_ge : (n_V : ℝ) ^ (δ / 4) / 2 ≤ (⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℝ) := by
      have hlt := (Nat.lt_floor_add_one ((n_V : ℝ) ^ (δ / 4))).le; linarith
    have hH_ge : 16 / δ ≤ (H : ℝ) := by
      have hceil := Nat.le_ceil (16 / δ); dsimp only [H]; push_cast; linarith
    have hx1 : (1 : ℝ) ≤ (n_V : ℝ) := by exact_mod_cast (show 1 ≤ n_V by omega)
    have hpow4 : (n_V : ℝ) ^ (4 : ℕ) ≤ ((n_V : ℝ) ^ (δ / 4)) ^ H := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have : (4 : ℝ) = (δ / 4) * (16 / δ) := by field_simp [hδ0.ne']; ring
      nlinarith
    have h2 : (2 * n_V ^ 2 + 2 : ℝ) ≤ 4 * (n_V : ℝ) ^ (2 : ℕ) := by
      have : (1 : ℝ) ≤ (n_V : ℝ) ^ (2 : ℕ) := by exact_mod_cast (show 1 ≤ n_V ^ 2 by nlinarith)
      linarith
    have h3 : (4 * (2 : ℝ) ^ H) * (n_V : ℝ) ^ (2 : ℕ) ≤ (n_V : ℝ) ^ (4 : ℕ) := by
      have h1'' : 4 * (2 : ℝ) ^ H ≤ (n_V : ℝ) ^ (2 : ℕ) := by
        simpa [Real.rpow_two] using h1'
      have : (n_V : ℝ) ^ (4 : ℕ) = (n_V : ℝ) ^ (2 : ℕ) * (n_V : ℝ) ^ (2 : ℕ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1'' (by positivity)
    calc (2 * n_V ^ 2 + 2 : ℝ)
        ≤ 4 * (n_V : ℝ) ^ (2 : ℕ) := h2
      _ ≤ (n_V : ℝ) ^ (4 : ℕ) / (2 : ℝ) ^ H := by rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ ((n_V : ℝ) ^ (δ / 4)) ^ H / (2 : ℝ) ^ H :=
          div_le_div_of_nonneg_right hpow4 (by positivity)
      _ = ((n_V : ℝ) ^ (δ / 4) / 2) ^ H := (div_pow _ _ _).symm
      _ ≤ ((⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℕ) : ℝ) ^ H := pow_le_pow_left₀ (by positivity) hB_ge H
  have hev_BD : ∀ᶠ n_V : ℕ in atTop,
      (4 * (n_V : ℝ) ^ 2 : ℝ) ≤ ((⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℕ) : ℝ) ^ D_key := by
    have h1 := eventually_const_le_rpow (4 * (2 : ℝ) ^ D_key) (4 : ℝ) (by norm_num)
    filter_upwards [h1, hev_rpow_2, eventually_ge_atTop 4] with n_V h1' hB4 hn4
    have hB_ge : (n_V : ℝ) ^ (δ / 4) / 2 ≤ (⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℝ) := by
      have hlt := (Nat.lt_floor_add_one ((n_V : ℝ) ^ (δ / 4))).le; linarith
    have hD_ge : 24 / δ ≤ (D_key : ℝ) := by
      have hceil := Nat.le_ceil (24 / δ); dsimp only [D_key]; push_cast; linarith
    have hx1 : (1 : ℝ) ≤ (n_V : ℝ) := by exact_mod_cast (show 1 ≤ n_V by omega)
    have hpow6 : (n_V : ℝ) ^ (6 : ℕ) ≤ ((n_V : ℝ) ^ (δ / 4)) ^ D_key := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have : (6 : ℝ) = (δ / 4) * (24 / δ) := by field_simp [hδ0.ne']; ring
      nlinarith
    have h3 : (4 * (2 : ℝ) ^ D_key) * (n_V : ℝ) ^ (2 : ℕ) ≤ (n_V : ℝ) ^ (6 : ℕ) := by
      have h1'' : 4 * (2 : ℝ) ^ D_key ≤ (n_V : ℝ) ^ (4 : ℕ) := by
        have : ((n_V : ℝ) ^ (4 : ℝ)) = (n_V : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ 4
        rwa [this] at h1'
      have : (n_V : ℝ) ^ (6 : ℕ) = (n_V : ℝ) ^ (4 : ℕ) * (n_V : ℝ) ^ (2 : ℕ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1'' (by positivity)
    calc (4 * (n_V : ℝ) ^ 2 : ℝ)
        ≤ (n_V : ℝ) ^ (6 : ℕ) / (2 : ℝ) ^ D_key := by rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ ((n_V : ℝ) ^ (δ / 4)) ^ D_key / (2 : ℝ) ^ D_key :=
          div_le_div_of_nonneg_right hpow6 (by positivity)
      _ = ((n_V : ℝ) ^ (δ / 4) / 2) ^ D_key := (div_pow _ _ _).symm
      _ ≤ ((⌊(n_V : ℝ) ^ (δ / 4)⌋₊ : ℕ) : ℝ) ^ D_key :=
          pow_le_pow_left₀ (by positivity) hB_ge D_key
  have hev_fail := eventually_fail_prob_le hε0 hδ'0 hδ'1
  have hall := (((((((hev_rpow_2.and hev_rpow_M).and hev_rpow_S).and hev_M_dom).and
    hev_gamma).and hev_dcap_le_a2).and hev_log_small).and
    ((hev_α_small.and hev_rpow_128).and ((hev_BH.and hev_BD).and hev_fail)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hall
  set N₀ : ℕ := max 16 N₁
  set A_ε : ℝ := 1 / Real.log (1 + ε) + 2
  have hA_ge2 : 2 ≤ A_ε := by
    dsimp only [A_ε]
    have hpos : 0 < 1 / Real.log (1 + ε) := by positivity
    linarith
  have hlogA_nn : 0 ≤ Real.log A_ε := Real.log_nonneg (by linarith)
  set c_ph : ℝ := 16 * Real.sqrt (2 * δ' / Real.log (1 + ε)) / δ' + 4
  set c_bs : ℝ := (Real.log A_ε + 1) / Real.log 2 + 3
  set c_step : ℝ := ((D_key * (H + H + 1) + (H + H) + 1 : ℕ) : ℝ) * (c_bs + 1) +
    ((stageABRounds H D_key + (D_key * (H + H + 1) + (H + H + 1)) + (H + H) : ℕ) : ℝ) + 1
  set c_ev : ℝ := ((evalPotRounds H D_key : ℕ) : ℝ) + 1
  set C_R : ℝ := c_bs * (c_ph * c_step + c_ev) + 1
  have hCR_ge1 : 1 ≤ C_R := by
    have : 0 ≤ c_bs * (c_ph * c_step + c_ev) := by positivity
    dsimp only [C_R]; linarith
  refine ⟨N₀, C_R, by omega, hCR_ge1, ?_⟩
  intro n_V m hn_V hm
  obtain ⟨⟨⟨⟨⟨⟨⟨hB4, hM4⟩, hS4⟩, hMdom⟩, hgam⟩, hdcap_a2⟩, hlog_sm⟩,
    ⟨⟨hα_sm, h128⟩, ⟨⟨hBH, hBD⟩, hfail⟩⟩⟩ := hN₁ n_V (le_trans (le_max_right 16 N₁) hn_V)
  have hn16 : 16 ≤ n_V := le_trans (le_max_left 16 N₁) hn_V
  have hxpos : (0 : ℝ) < n_V := Nat.cast_pos.mpr (by omega)
  have hx1 : (1 : ℝ) ≤ n_V := by exact_mod_cast (show 1 ≤ n_V by omega)
  intro n t α R_ph L_D K_z K_bs b S_in E_cap B k d_cap M_cap N_in N S
  have hB_ge2 : 2 ≤ B := by have : 4 ≤ B := Nat.le_floor hB4; omega
  have hM_ge1 : 1 ≤ M_cap := by have : 4 ≤ M_cap := Nat.le_floor hM4; omega
  have hSin_ge4_fl : 4 ≤ ⌊(n_V : ℝ) ^ δ⌋₊ := Nat.le_floor (by exact_mod_cast hS4)
  have hSin_eq : S_in = ⌊(n_V : ℝ) ^ δ⌋₊ := by
    dsimp only [S_in]; exact Nat.max_eq_right (by omega)
  have hSin_ge4 : 4 ≤ S_in := by rw [hSin_eq]; exact hSin_ge4_fl
  have hSin_le_rpow : (S_in : ℝ) ≤ (n_V : ℝ) ^ δ := by
    rw [hSin_eq]; exact Nat.floor_le (by positivity)
  have hSin_ge_half : (n_V : ℝ) ^ δ / 2 ≤ (S_in : ℝ) := by
    rw [hSin_eq]; have hlt := (Nat.lt_floor_add_one ((n_V : ℝ) ^ δ)).le; linarith
  have hN_le_BH : N ≤ B ^ H := by
    have hNin_le : N_in ≤ n_V ^ 2 + 1 := by
      dsimp only [N_in]; have : m / (S_in / 2) ≤ m := Nat.div_le_self _ _; omega
    have hN_le : N ≤ 2 * n_V ^ 2 + 2 := by
      dsimp only [N]
      have hsq : n_V ≤ n_V ^ 2 := Nat.le_self_pow (by decide) n_V
      omega
    have hle_r : (N : ℝ) ≤ (B : ℝ) ^ H :=
      (by exact_mod_cast hN_le : (N : ℝ) ≤ (2 * n_V ^ 2 + 2 : ℝ)).trans hBH
    exact_mod_cast hle_r
  set q : ℝ := (n_V : ℝ) ^ (δ / 128)
  have hq_ge10 : 10000 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_pow : ∀ j : ℕ, q ^ j = (n_V : ℝ) ^ ((j : ℝ) * (δ / 128)) := fun j ↦ by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; ring
  have hq128 : q ^ 128 = (n_V : ℝ) ^ δ := by rw [hq_pow 128]; congr 1; ring
  have hlog2n' := log_two_mul_le (show 2 ≤ n_V by omega)
  have hKz_le_q : (K_z : ℝ) ≤ q := by
    dsimp only [K_z]
    have hfl := Nat.floor_le (Real.logb_nonneg h1ε hx1)
    have hlb : Real.logb (1 + ε) (n_V : ℝ) ≤ (ε ^ 2 / 200) * q := by
      rw [Real.logb, div_le_iff₀ hlog1ε]
      calc Real.log (n_V : ℝ) ≤ (ε ^ 2 * Real.log (1 + ε) / 200) * q := hlog_sm
        _ = (ε ^ 2 / 200) * q * Real.log (1 + ε) := by ring
    have hε2 : ε ^ 2 / 200 ≤ 1 / 2 := by
      have : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      linarith
    have hmul : (ε ^ 2 / 200) * q ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hε2 hq_pos.le
    push_cast; linarith
  have hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key := by
    have hKz_le_n : K_z ≤ n_V := by
      have h1 : q ≤ (n_V : ℝ) := by
        dsimp only [q]
        calc (n_V : ℝ) ^ (δ / 128) ≤ (n_V : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = (n_V : ℝ) := Real.rpow_one _
      exact_mod_cast hKz_le_q.trans h1
    have hle1 : 2 * K_z * (2 * n_V) ≤ 4 * n_V ^ 2 := by
      calc 2 * K_z * (2 * n_V) = 4 * (K_z * n_V) := by ring
        _ ≤ 4 * (n_V * n_V) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right n_V hKz_le_n)
        _ = 4 * n_V ^ 2 := by ring
    have hle_r : (2 * K_z * (2 * n_V) : ℝ) ≤ (B : ℝ) ^ D_key :=
      (by exact_mod_cast hle1 : (2 * K_z * (2 * n_V) : ℝ) ≤ 4 * (n_V : ℝ) ^ 2).trans hBD
    exact_mod_cast hle_r
  have ht_rad : t ≤ 2 ^ k - 1 := by
    have h1 : t + 1 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl; omega
  have hα_ge1 : 1 ≤ α := by
    rw [show α = (1 + ε) ^ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) from mpcAlphaRepaired_eq ..]
    exact Real.one_le_rpow h1ε.le (Real.sqrt_nonneg _)
  have hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap := by
    have h2k : 2 ^ k - 1 ≤ 2 * t := nat_two_pow_clog_sub_one_le t
    have h2t_le : ((2 * t : ℕ) : ℝ) ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) := by
      have hfl : (t : ℝ) ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2 := by
        rw [show t = ⌊Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ from mpcSteps_eq ..]
        exact Nat.floor_le (by positivity)
      push_cast; linarith
    have hd_r : ((d_cap + 1 : ℕ) : ℝ) ≤ α ^ 2 := hdcap_a2
    have hα2_ge1 : (1 : ℝ) ≤ α ^ 2 := one_le_pow₀ hα_ge1
    have hpow_r : (((d_cap + 1) ^ (2 ^ k - 1) : ℕ) : ℝ) ≤ ((n : ℝ)) ^ (δ / 64) := by
      calc (((d_cap + 1) ^ (2 ^ k - 1) : ℕ) : ℝ)
          = ((d_cap + 1 : ℕ) : ℝ) ^ (2 ^ k - 1) := by push_cast; rfl
        _ ≤ (α ^ 2) ^ (2 ^ k - 1) := pow_le_pow_left₀ (by positivity) hd_r _
        _ ≤ (α ^ 2) ^ (2 * t) := pow_le_pow_right₀ hα2_ge1 h2k
        _ = α ^ (4 * t) := by rw [← pow_mul]; congr 1; ring
        _ = (1 + ε) ^ (Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) * ((4 * t : ℕ) : ℝ)) := by
            rw [show α = (1 + ε) ^ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) from
              mpcAlphaRepaired_eq .., ← Real.rpow_natCast, ← Real.rpow_mul h1εpos.le]
        _ ≤ (1 + ε) ^ (2 * (δ' * Real.logb (1 + ε) (n : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le h1ε.le ?_
            have h4t : ((4 * t : ℕ) : ℝ) ≤ 2 * Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) := by
              push_cast at h2t_le ⊢; linarith
            have hsq_self : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) *
                Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) =
                δ' * Real.logb (1 + ε) (n : ℝ) :=
              Real.mul_self_sqrt (mul_nonneg hδ'0.le (Real.logb_nonneg h1ε
                (by exact_mod_cast (show 1 ≤ n by omega))))
            calc Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) * ((4 * t : ℕ) : ℝ)
                ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) *
                    (2 * Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left h4t (Real.sqrt_nonneg _)
              _ = 2 * (δ' * Real.logb (1 + ε) (n : ℝ)) := by linarith
        _ = (n : ℝ) ^ (δ / 64) := by
            have h2d : 2 * (δ' * Real.logb (1 + ε) (n : ℝ)) =
                Real.logb (1 + ε) (n : ℝ) * (δ / 64) := by dsimp only [δ']; ring
            rw [h2d, Real.rpow_mul h1εpos.le,
              Real.rpow_logb h1εpos h1ε.ne' (Nat.cast_pos.mpr (by omega))]
    have hM_ge : (n : ℝ) ^ (δ / 64) ≤ (M_cap : ℝ) := by
      have hlt := (Nat.lt_floor_add_one ((n_V : ℝ) ^ (δ / 16))).le
      change (n_V : ℝ) ^ (δ / 16) ≤ (M_cap : ℝ) + 1 at hlt
      linarith
    exact_mod_cast hpow_r.trans hM_ge
  have hKbs_gt : L_D < 2 ^ K_bs := by
    have h1 : L_D ≤ 2 ^ Nat.clog 2 L_D := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    have h2 : 1 ≤ 2 ^ Nat.clog 2 L_D := Nat.one_le_pow _ _ (by decide)
    dsimp only [K_bs]; rw [pow_succ]; omega
  have ht_le_q : (t : ℝ) ≤ q := by
    rw [show t = ⌊Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ from mpcSteps_eq ..]
    have hfl := Nat.floor_le (by positivity :
      0 ≤ Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) / 2)
    have hlb : δ' * Real.logb (1 + ε) (n : ℝ) ≤ q ^ 2 := by
      rw [Real.logb]
      have h1 : Real.log (n : ℝ) / Real.log (1 + ε) ≤ q := by
        rw [div_le_iff₀ hlog1ε]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
        have h2 : 2 * (ε ^ 2 * Real.log (1 + ε) / 200) * q ≤ q * Real.log (1 + ε) := by
          have hc : 2 * (ε ^ 2 / 200) ≤ 1 := by linarith
          have hr : 2 * (ε ^ 2 * Real.log (1 + ε) / 200) * q =
              (2 * (ε ^ 2 / 200)) * (q * Real.log (1 + ε)) := by ring
          have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hq_pos.le hlog1ε.le)
          linarith
        linarith
      have hq_le_q2 : q ≤ q ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ q by linarith) hq_pos.le
        have : q * q = q ^ 2 := by ring
        linarith
      have hδ1 : δ' * (Real.log (n : ℝ) / Real.log (1 + ε)) ≤ 1 * q :=
        mul_le_mul hδ'1 h1 (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
          hlog1ε.le) (by norm_num)
      linarith
    have hsq : Real.sqrt (δ' * Real.logb (1 + ε) (n : ℝ)) ≤ q := by
      calc _ ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt hlb
        _ = q := Real.sqrt_sq hq_pos.le
    linarith
  have hdcap_le_q3 : (d_cap : ℝ) ≤ q ^ 3 := by
    have hceil_le : (⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊ : ℝ) ≤ q ^ 2 := by
      have hc := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ 36 * Real.log (n : ℝ) / ε ^ 2 * α)).le
      have h1 : 36 * Real.log (n : ℝ) / ε ^ 2 ≤ q / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hε0)]
        have hlog1ε_le : Real.log (1 + ε) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos h1εpos; linarith
        have hc' : 36 * (2 * (Real.log (1 + ε) / 200)) ≤ 1 / 2 := by linarith
        have hm := mul_le_mul_of_nonneg_right hc' (mul_nonneg hq_pos.le (sq_nonneg ε))
        have hr1 : 36 * (2 * ((ε ^ 2 * Real.log (1 + ε) / 200) * q)) =
            (36 * (2 * (Real.log (1 + ε) / 200))) * (q * ε ^ 2) := by ring
        have hr2 : q / 2 * ε ^ 2 = (1 / 2) * (q * ε ^ 2) := by ring
        linarith
      have h2 : (36 * Real.log (n : ℝ) / ε ^ 2) * α ≤ (q / 2) * q :=
        mul_le_mul h1 hα_sm (by positivity) (by positivity)
      have hq2_ge : (2 : ℝ) ≤ q ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by linarith) hq_pos.le
        have : q * q = q ^ 2 := by ring
        linarith
      have hr : (q / 2) * q = q ^ 2 / 2 := by ring
      linarith
    have hprod : (t : ℝ) * (⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊ : ℝ) ≤ q ^ 3 := by
      calc _ ≤ q * q ^ 2 := mul_le_mul ht_le_q hceil_le (Nat.cast_nonneg _) hq_pos.le
        _ = q ^ 3 := by ring
    dsimp only [d_cap]
    rcases le_or_gt 1 (t * ⌈36 * Real.log (n : ℝ) / ε ^ 2 * α⌉₊) with h1 | h1
    · rw [Nat.max_eq_right h1]; push_cast; exact hprod
    · rw [Nat.max_eq_left h1.le]; push_cast
      exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ q)
  have hB_le_q32 : (B : ℝ) ≤ q ^ 32 := by
    dsimp only [B]
    exact (Nat.floor_le (by positivity)).trans (le_of_eq (by rw [hq_pow 32]; congr 1; ring))
  have hM_le_q8 : (M_cap : ℝ) ≤ q ^ 8 := by
    dsimp only [M_cap]
    exact (Nat.floor_le (by positivity)).trans (le_of_eq (by rw [hq_pow 8]; congr 1; ring))
  have hq96_le_Sin : q ^ 96 ≤ (S_in : ℝ) := by
    have h1 : q ^ 96 * q ^ 32 = (n_V : ℝ) ^ δ := by rw [← pow_add, hq128]
    have hq32_ge : (2 : ℝ) ≤ q ^ 32 := by
      have : (2 : ℝ) ≤ q := by linarith
      exact le_trans this (le_self_pow₀ (by linarith) (by decide))
    have h2 : 2 * q ^ 96 ≤ (n_V : ℝ) ^ δ := by
      have hm := mul_le_mul_of_nonneg_left hq32_ge (pow_nonneg hq_pos.le 96)
      linarith
    linarith
  have hmem_ok : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5 :=
    phaseMemoryOK_of_q_bounds h128 hq96_le_Sin (wMask_le_const hε0 (by omega))
      hKz_le_q ht_le_q hdcap_le_q3 hB_le_q32 hM_le_q8 (Nat.div_le_self S_in 2) le_rfl
  have hS_bound : (S : ℝ) ≤ (C_S_large : ℝ) * (n_V : ℝ) ^ δ := by
    dsimp only [S]; push_cast
    exact mul_le_mul_of_nonneg_left hSin_le_rpow (Nat.cast_nonneg _)
  have hNS_bound : (N : ℝ) * (S : ℝ) ≤
      (4 * (C_S_large : ℝ)) * ((n_V : ℝ) ^ (1 + δ) + (m : ℝ)) := by
    have hN_le_add : N ≤ 2 * n_V + N_in := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hNin_S : N_in * S_in ≤ 4 * m + S_in := by
      dsimp only [N_in]
      have h1 : m / (S_in / 2) * (S_in / 2) ≤ m := Nat.div_mul_le_self m (S_in / 2)
      have h2 : S_in ≤ 3 * (S_in / 2) := by omega
      calc (m / (S_in / 2) + 1) * S_in
          = m / (S_in / 2) * S_in + S_in := by ring
        _ ≤ m / (S_in / 2) * (3 * (S_in / 2)) + S_in :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) S_in
        _ = 3 * (m / (S_in / 2) * (S_in / 2)) + S_in := by ring
        _ ≤ 3 * m + S_in := Nat.add_le_add_right (Nat.mul_le_mul_left 3 h1) S_in
        _ ≤ 4 * m + S_in := by omega
    have hN_Sin : (N : ℝ) * (S_in : ℝ) ≤ 4 * ((n_V : ℝ) ^ (1 + δ) + (m : ℝ)) := by
      have hrpow1 : (n_V : ℝ) * (n_V : ℝ) ^ δ = (n_V : ℝ) ^ (1 + δ) := by
        rw [Real.rpow_add hxpos, Real.rpow_one]
      have h1 : (N : ℝ) * (S_in : ℝ) ≤ (2 * (n_V : ℝ) + (N_in : ℝ)) * (S_in : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN_le_add) (Nat.cast_nonneg _)
      have h2 : (N_in : ℝ) * (S_in : ℝ) ≤ 4 * (m : ℝ) + (S_in : ℝ) := by exact_mod_cast hNin_S
      have h3 : (S_in : ℝ) ≤ (n_V : ℝ) ^ (1 + δ) := by
        calc (S_in : ℝ) ≤ (n_V : ℝ) ^ δ := hSin_le_rpow
          _ ≤ (n_V : ℝ) * (n_V : ℝ) ^ δ := le_mul_of_one_le_left (by positivity) hx1
          _ = (n_V : ℝ) ^ (1 + δ) := hrpow1
      have h4 : (2 * (n_V : ℝ)) * (S_in : ℝ) ≤ 2 * (n_V : ℝ) ^ (1 + δ) := by
        have hm := mul_le_mul_of_nonneg_left hSin_le_rpow (by positivity : (0 : ℝ) ≤ 2 * (n_V : ℝ))
        linarith
      linarith
    calc (N : ℝ) * (S : ℝ)
        = (C_S_large : ℝ) * ((N : ℝ) * (S_in : ℝ)) := by dsimp only [S]; push_cast; ring
      _ ≤ (C_S_large : ℝ) * (4 * ((n_V : ℝ) ^ (1 + δ) + (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hN_Sin (Nat.cast_nonneg _)
      _ = (4 * (C_S_large : ℝ)) * ((n_V : ℝ) ^ (1 + δ) + (m : ℝ)) := by ring
  have hrounds_bound := binarySearchRounds_le_of_bounds hε0 hδ'0 hδ'1 H D_key n_V hn16
  exact ⟨hB_ge2, hN_le_BH, hM_ge1, hkey_D, ht_rad, hball_cap, hKbs_gt, hgam, hα_ge1, hmem_ok,
    hS_bound, hNS_bound, hrounds_bound, hfail⟩

end AsymptoticHelpers

end Papers.arxiv_2509_21729

end
