module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_stacs_2025_58.CircuitConstruction
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.MainTheorems
public import Papers.lipics_stacs_2025_58.Periodicity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Quasipolynomial Characterization and Joint Non-Vacuity Witnesses

This file formalizes Corollary 20 and Corollary 2 of `lipics-stacs-2025-58`, along with the
counterexample witness showing necessity of `p^{k_p(n)} - 1 ≤ d(n)` in the backward direction
and explicit non-vacuity witnesses for Theorem 1, Proposition 19, and Theorem 3.
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section Corollary20Section

/-- Quasipolynomial size upper bound `s n ≤ 2 ^ ((log₂ n) ^ k)` for all large `n`. -/
@[expose] def HasQuasipolySize (s : ℕ → ℕ) : Prop :=
  ∃ k N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, (s n : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 n) ^ k)

/-- Polylogarithmic bound `u n ≤ (log₂ n) ^ k` for all large `n`. -/
@[expose] def HasPolylogBound (u : ℕ → ℕ) : Prop :=
  ∃ k N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, (u n : ℝ) ≤ (Real.logb 2 n) ^ k

private theorem polylog_const_mul (A k₀ : ℕ) :
    ∃ k N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n ≥ N₀, (A : ℝ) * (Real.logb 2 (n : ℝ)) ^ k₀ ≤ (Real.logb 2 n) ^ k := by
  refine ⟨k₀ + 1, max 4 (2 ^ max 2 A), le_max_left 4 _, fun n hn ↦ ?_⟩
  have hm : 2 ^ max 2 A ≤ n := le_trans (le_max_right 4 _) hn
  have hlog : ((max 2 A : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hr : (2 : ℝ) ^ ((max 2 A : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((max 2 A : ℕ) : ℝ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hl : Real.logb 2 ((2 : ℝ) ^ ((max 2 A : ℕ) : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hr
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
  have hA_le : (A : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (by exact_mod_cast le_max_right 2 A : (A : ℝ) ≤ ((max 2 A : ℕ) : ℝ)).trans hlog
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((max 2 A : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 A
    linarith
  calc
    (A : ℝ) * (Real.logb 2 (n : ℝ)) ^ k₀
        ≤ Real.logb 2 (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ k₀ :=
          mul_le_mul_of_nonneg_right hA_le (pow_nonneg hlog_nn k₀)
    _ = (Real.logb 2 (n : ℝ)) ^ (k₀ + 1) := (pow_succ' _ _).symm

private theorem corollary_20_constructive_core {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (d : ℕ → ℕ) (f : ∀ n, (Fin n → Bool) → Bool)
    (hf_symm : ∀ n (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f n (x ∘ π) = f n x)
    (k_p k_q : ℕ → ℕ)
    (hper_bound : HasPolylogBound (fun n ↦ p ^ k_p n * q ^ k_q n))
    (hcompat : ∃ N₁, ∀ n ≥ N₁, 1 ≤ k_p n ∧ p ^ k_p n - 1 ≤ d n)
    (hf_per : ∃ N₂, ∀ n ≥ N₂,
      HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (p ^ k_p n * q ^ k_q n)) :
    ∃ (C : ∀ n, ModModAndCircuit p q (d n) n) (N₀ : ℕ),
      (∀ n ≥ N₀, (C n).IsSymmetric ∧ ∀ x, (C n).eval x = f n x) ∧
      HasQuasipolySize (fun n ↦ (C n).size) := by
  classical
  obtain ⟨K, N_bd, _, hbd⟩ := hper_bound
  obtain ⟨N₁, hN₁⟩ := hcompat
  obtain ⟨N₂, hN₂⟩ := hf_per
  obtain ⟨N_half, _, hhalf⟩ := real_mul_logb_pow_lt_self 2 (by norm_num) K
  let K' := 3 * K + 2
  let N_size_thresh := 2 ^ (4 * K' + 4 * p + 12)
  let N₀ := max (max (max N_bd N₁) N₂) (max N_half (max 16 N_size_thresh))
  have hex_good : ∀ n ≥ N₀,
      ∃ C' : ModModAndCircuit p q (d n) n,
        C'.IsSymmetric ∧
        (∀ x : Fin n → Bool, C'.eval x = f n x) ∧
        (C'.size : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K') := by
    intro n hn
    have hn_bd : N_bd ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hn
    have hn_1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hn)
    have hn_2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn_half : N_half ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_sz : N_size_thresh ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    obtain ⟨hk_p1, hdd⟩ := hN₁ n hn_1
    have hper_n := hN₂ n hn_2
    have hprod_le : ((p ^ k_p n * q ^ k_q n : ℕ) : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := hbd n hn_bd
    have h1q : 1 ≤ q ^ k_q n := Nat.one_le_pow _ _ hq.out.pos
    have h1p : 1 ≤ p ^ k_p n := Nat.one_le_pow _ _ hp.out.pos
    have hdp_le : ((p ^ k_p n - 1 : ℕ) : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      have : p ^ k_p n - 1 ≤ p ^ k_p n * q ^ k_q n := by
        have := Nat.le_mul_of_pos_right (p ^ k_p n) h1q
        omega
      exact (by exact_mod_cast this : ((p ^ k_p n - 1 : ℕ) : ℝ) ≤ _).trans hprod_le
    have hdl_le : ((q ^ k_q n - 1 : ℕ) : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      have : q ^ k_q n - 1 ≤ p ^ k_p n * q ^ k_q n := by
        have := Nat.le_mul_of_pos_left (q ^ k_q n) h1p
        omega
      exact (by exact_mod_cast this : ((q ^ k_q n - 1 : ℕ) : ℝ) ≤ _).trans hprod_le
    have h2lt : 2 * (Real.logb 2 (n : ℝ)) ^ K < (n : ℝ) := hhalf n hn_half
    have hd_half : 2 * (p ^ k_p n - 1) < n := by
      have hreal : ((2 * (p ^ k_p n - 1) : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hl_half : 2 * (q ^ k_q n - 1) < n := by
      have hreal : ((2 * (q ^ k_q n - 1) : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    obtain ⟨C₀, hC₀_sym, hC₀_eval, hC₀_sz⟩ := proposition_19 hpq hk_p1 hd_half hl_half
      (f n) (hf_symm n) hper_n
    obtain ⟨C', hsz', hsym', hev'⟩ := relax_circuit_deg C₀ hdd
    refine ⟨C', hsym' hC₀_sym, fun x ↦ (hev' x).trans (hC₀_eval x), ?_⟩
    rw [hsz']
    let d₀ := p ^ k_p n - 1
    let l₀ := q ^ k_q n - 1
    let y := Real.logb 2 (n : ℝ)
    have hy_ge : (4 * K' + 4 * p + 12 : ℝ) ≤ y := by
      have hr : (2 : ℝ) ^ ((4 * K' + 4 * p + 12 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hn_sz
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((4 * K' + 4 * p + 12 : ℕ) : ℝ) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hl : Real.logb 2 ((2 : ℝ) ^ ((4 * K' + 4 * p + 12 : ℕ) : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hr
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
      exact_mod_cast hl
    have hy_ge4 : 4 ≤ y := by linarith
    have hy_ge1 : 1 ≤ y := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h16 : 16 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hn))
      exact_mod_cast (by omega : 0 < n)
    have hn_pow_y : (n : ℝ) = (2 : ℝ) ^ y :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    have hch_d : (n.choose d₀ : ℝ) ≤ (2 : ℝ) ^ (y ^ (K + 1)) := by
      have h1 : (n.choose d₀ : ℝ) ≤ (n : ℝ) ^ (d₀ : ℝ) := by
        have := choose_le_pow_self n d₀
        have hc : ((n.choose d₀ : ℕ) : ℝ) ≤ ((n ^ d₀ : ℕ) : ℝ) := by exact_mod_cast this
        simpa [Real.rpow_natCast] using hc
      have h2 : ((2 : ℝ) ^ y) ^ (d₀ : ℝ) = (2 : ℝ) ^ (y * d₀) :=
        (Real.rpow_mul (by norm_num) y d₀).symm
      have h3 : y * (d₀ : ℝ) ≤ y ^ (K + 1) := by
        have := mul_le_mul_of_nonneg_left hdp_le (by linarith : 0 ≤ y)
        rwa [← pow_succ'] at this
      calc
        (n.choose d₀ : ℝ) ≤ (n : ℝ) ^ (d₀ : ℝ) := h1
        _ = ((2 : ℝ) ^ y) ^ (d₀ : ℝ) := by rw [hn_pow_y]
        _ = (2 : ℝ) ^ (y * d₀) := h2
        _ ≤ (2 : ℝ) ^ (y ^ (K + 1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have hch_l : (n.choose l₀ : ℝ) ≤ (2 : ℝ) ^ (y ^ (K + 1)) := by
      have h1 : (n.choose l₀ : ℝ) ≤ (n : ℝ) ^ (l₀ : ℝ) := by
        have := choose_le_pow_self n l₀
        have hc : ((n.choose l₀ : ℕ) : ℝ) ≤ ((n ^ l₀ : ℕ) : ℝ) := by exact_mod_cast this
        simpa [Real.rpow_natCast] using hc
      have h2 : ((2 : ℝ) ^ y) ^ (l₀ : ℝ) = (2 : ℝ) ^ (y * l₀) :=
        (Real.rpow_mul (by norm_num) y l₀).symm
      have h3 : y * (l₀ : ℝ) ≤ y ^ (K + 1) := by
        have := mul_le_mul_of_nonneg_left hdl_le (by linarith : 0 ≤ y)
        rwa [← pow_succ'] at this
      calc
        (n.choose l₀ : ℝ) ≤ (n : ℝ) ^ (l₀ : ℝ) := h1
        _ = ((2 : ℝ) ^ y) ^ (l₀ : ℝ) := by rw [hn_pow_y]
        _ = (2 : ℝ) ^ (y * l₀) := h2
        _ ≤ (2 : ℝ) ^ (y ^ (K + 1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have hy_le_2pow : y ≤ (2 : ℝ) ^ y := by
      let m := Nat.floor y
      have hfl_lt : y < ((m + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
      have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hnat_le : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have hr : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
        have hc : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat_le
        simpa [Real.rpow_natCast] using hc
      exact hfl_lt.le.trans (hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le))
    have hcoeff : ((4 * p + 2 : ℕ) : ℝ) * ((d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2) ≤
        (2 : ℝ) ^ ((4 * p + 3 : ℝ) + (3 * K + 1 : ℝ) * y) := by
      have hp_le_pow : ((4 * p + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 * p + 2 : ℕ) : ℝ) := by
        have hnat : 4 * p + 2 ≤ 2 ^ (4 * p + 2) := Nat.lt_two_pow_self.le
        have hc : ((4 * p + 2 : ℕ) : ℝ) ≤ ((2 ^ (4 * p + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (4 * p + 2)] at hc
      have hdl_sum : (d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2 ≤ 2 * y ^ (3 * K) := by
        have hd_le_3K : (d₀ : ℝ) ≤ y ^ (3 * K) :=
          hdp_le.trans (pow_le_pow_right₀ hy_ge1 (by omega))
        have hdl2 : (d₀ : ℝ) * (l₀ : ℝ) ^ 2 ≤ y ^ K * (y ^ K) ^ 2 :=
          mul_le_mul hdp_le (pow_le_pow_left₀ (by positivity) hdl_le 2)
            (by positivity) (by positivity)
        have hpow_eq : y ^ K * (y ^ K) ^ 2 = y ^ (3 * K) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        linarith
      have h2y_le : 2 * y ^ (3 * K) ≤ (2 : ℝ) ^ (1 + (3 * K : ℝ) * y) := by
        have hp1 : y ^ (3 * K) ≤ ((2 : ℝ) ^ y) ^ (3 * K) :=
          pow_le_pow_left₀ (by positivity) hy_le_2pow (3 * K)
        have hp2 : ((2 : ℝ) ^ y) ^ (3 * K) = (2 : ℝ) ^ ((3 * K : ℝ) * y) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ y) (3 * K), ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
        have h2eq : (2 : ℝ) ^ (1 + (3 * K : ℝ) * y) = 2 * (2 : ℝ) ^ ((3 * K : ℝ) * y) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
        rw [h2eq]
        exact mul_le_mul_of_nonneg_left (hp1.trans_eq hp2) (by norm_num)
      have hmul := mul_le_mul hp_le_pow (hdl_sum.trans h2y_le) (by positivity) (by positivity)
      rw [← Real.rpow_add (by norm_num)] at hmul
      refine hmul.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hcast_eq : ((4 * p + 2 : ℕ) : ℝ) = (4 * (p : ℝ) + 2) := by push_cast; ring
      rw [hcast_eq]
      have hnn : 0 ≤ y := by linarith
      nlinarith
    have hC₀_real : (C₀.size : ℝ) ≤ (2 : ℝ) ^ ((4 * p + 3 : ℝ) + (3 * K + 1 : ℝ) * y +
        y ^ (K + 1)) := by
      have hsz_nat : (C₀.size : ℝ) ≤ ((4 * p + 2 : ℕ) : ℝ) *
          ((d₀ : ℝ) * (n.choose d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2 * (n.choose l₀ : ℝ)) := by
        exact_mod_cast hC₀_sz
      have hmax_ch : (d₀ : ℝ) * (n.choose d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2 * (n.choose l₀ : ℝ) ≤
          ((d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2) * (2 : ℝ) ^ (y ^ (K + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hch_d (Nat.cast_nonneg d₀)
        have h2 := mul_le_mul_of_nonneg_left hch_l
          (mul_nonneg (Nat.cast_nonneg d₀) (sq_nonneg (l₀ : ℝ)))
        linarith
      have hprod := hsz_nat.trans
        (mul_le_mul_of_nonneg_left hmax_ch (Nat.cast_nonneg (4 * p + 2)))
      have hprod2 : ((4 * p + 2 : ℕ) : ℝ) *
          (((d₀ : ℝ) + (d₀ : ℝ) * (l₀ : ℝ) ^ 2) * (2 : ℝ) ^ (y ^ (K + 1))) ≤
          (2 : ℝ) ^ ((4 * p + 3 : ℝ) + (3 * K + 1 : ℝ) * y) * (2 : ℝ) ^ (y ^ (K + 1)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      exact hprod.trans (hprod2.trans_eq (Real.rpow_add (by norm_num) _ _).symm)
    have hexp_le : (4 * p + 3 : ℝ) + (3 * K + 1 : ℝ) * y + y ^ (K + 1) ≤ y ^ K' := by
      have hy_K' : y ^ K' = y * y ^ (K' - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by dsimp only [K']; omega : 1 ≤ K'), pow_succ']
      have hK1_le : K + 1 ≤ K' - 1 := by dsimp only [K']; omega
      have hy_pow_le : y ^ (K + 1) ≤ y ^ (K' - 1) := pow_le_pow_right₀ hy_ge1 hK1_le
      have hy_1_le : y ≤ y ^ (K' - 1) := by
        calc
          y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ (K' - 1) := pow_le_pow_right₀ hy_ge1 (by dsimp only [K']; omega)
      have h4p3 : (4 * p + 3 : ℝ) ≤ y := by linarith
      have h3K1 : (3 * K + 1 : ℝ) + 2 ≤ y := by
        have hK_le_K' : (3 * K + 3 : ℝ) ≤ 4 * K' + 4 * p + 12 := by
          have : 3 * K + 3 ≤ 4 * K' + 4 * p + 12 := by dsimp only [K']; omega
          exact_mod_cast this
        linarith
      calc
        (4 * p + 3 : ℝ) + (3 * K + 1 : ℝ) * y + y ^ (K + 1)
            ≤ y + (3 * K + 1 : ℝ) * y + y ^ (K + 1) := by linarith
        _ = (3 * K + 2 : ℝ) * y + y ^ (K + 1) := by ring
        _ ≤ (3 * K + 2 : ℝ) * y ^ (K' - 1) + y ^ (K' - 1) := by
            have := mul_le_mul_of_nonneg_left hy_1_le (by positivity : (0 : ℝ) ≤ 3 * K + 2)
            linarith
        _ = (3 * K + 3 : ℝ) * y ^ (K' - 1) := by ring
        _ ≤ y * y ^ (K' - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = y ^ K' := hy_K'.symm
    exact hC₀_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  let dummyC : ∀ n, ModModAndCircuit p q (d n) n := fun n ↦
    { numAnd := 0
      numModP := 0
      andWires := fun g _ ↦ Fin.elim0 g
      and_deg_le := fun g ↦ Fin.elim0 g
      modPWires := fun j _ ↦ Fin.elim0 j
      modPAcc := fun j ↦ Fin.elim0 j
      outWires := fun j ↦ Fin.elim0 j
      outAcc := ∅ }
  let C : ∀ n, ModModAndCircuit p q (d n) n := fun n ↦
    if h : N₀ ≤ n then (hex_good n h).choose else dummyC n
  refine ⟨C, max 4 N₀, fun n hn ↦ ?_, K', max 4 N₀, le_max_left 4 _, fun n hn ↦ ?_⟩
  · have hn0 : N₀ ≤ n := le_trans (le_max_right 4 _) hn
    dsimp only [C]
    rw [dite_eq_left hn0]
    exact ⟨(hex_good n hn0).choose_spec.1, (hex_good n hn0).choose_spec.2.1⟩
  · have hn0 : N₀ ≤ n := le_trans (le_max_right 4 _) hn
    dsimp only [C]
    rw [dite_eq_left hn0]
    exact (hex_good n hn0).choose_spec.2.2

/-- **Corollary 20 (Part 1, forward direction)** / **Corollary 2 (⇒)**: Any family of symmetric
`MOD_q ∘ MOD_p ∘ AND_{d(n)}` circuits of quasipolynomial size (with `d(n) ≤ n / 2`) computes a
function `f = (f_n)` whose restriction `f_n` has a polylogarithmically bounded period
`p^{k_p(n)} q^{k_q(n)}` for all large `n`. -/
theorem corollary_20_part1_forward {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (d : ℕ → ℕ) (hd : ∀ n, 2 * d n ≤ n)
    (f : ∀ n, (Fin n → Bool) → Bool)
    (C : ∀ n, ModModAndCircuit p q (d n) n)
    (hC_sym : ∀ n, (C n).IsSymmetric)
    (hC_eval : ∀ n x, (C n).eval x = f n x)
    (hC_size : HasQuasipolySize (fun n ↦ (C n).size)) :
    ∃ (k_p k_q : ℕ → ℕ) (N₀ : ℕ),
      HasPolylogBound (fun n ↦ p ^ k_p n * q ^ k_q n) ∧
      ∀ n ≥ N₀, HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (p ^ k_p n * q ^ k_q n) := by
  classical
  obtain ⟨K, N₁, hN₁4, hsz⟩ := hC_size
  obtain ⟨N₂, _, hN₂⟩ := real_mul_logb_pow_lt_self 9 (by norm_num) K
  let d_eff : ℕ → ℕ := fun n ↦
    max 1 (Finset.sup Finset.univ fun g : Fin (C n).numAnd ↦ ((C n).andSupport g).card)
  have hd_eff_le : ∀ n ≥ N₁, (d_eff n : ℝ) ≤ max 1 ((Real.logb 2 (n : ℝ)) ^ K) := by
    intro n hn
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hs_le : ((C n).size : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K) := hsz n hn
    have hsupp_le : ∀ g : Fin (C n).numAnd,
        (((C n).andSupport g).card : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      intro g
      let kg := ((C n).andSupport g).card
      have hkg_le_d : kg ≤ d n := by
        have hsum : (∑ i ∈ (C n).andSupport g, 1) ≤ ∑ i : Fin n, (C n).andWires g i :=
          (Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.1 hi).2).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
        have hkg_sum : kg ≤ ∑ i : Fin n, (C n).andWires g i := by simpa [kg] using hsum
        exact hkg_sum.trans ((C n).and_deg_le g)
      have h2kg : 2 * kg ≤ n := (Nat.mul_le_mul_left 2 hkg_le_d).trans (hd n)
      have h2pow_le : 2 ^ kg ≤ (C n).size := by
        have h1 := two_pow_le_choose h2kg
        have h2 := card_andSupport_powerset_le_numAnd (C n) (hC_sym n) g
        have h3 : (C n).numAnd ≤ (C n).size := (C n).numAnd_le_size
        exact h1.trans (h2.trans h3)
      have hr : (2 : ℝ) ^ (kg : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K) := by
        calc
          (2 : ℝ) ^ (kg : ℝ) = ((2 ^ kg : ℕ) : ℝ) := by exact_mod_cast (Real.rpow_natCast 2 kg)
          _ ≤ ((C n).size : ℝ) := by exact_mod_cast h2pow_le
          _ ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K) := hs_le
      exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 hr
    have hsup_le : ((Finset.sup Finset.univ
        (fun g : Fin (C n).numAnd ↦ ((C n).andSupport g).card) : ℕ) : ℝ) ≤
        (Real.logb 2 (n : ℝ)) ^ K := by
      have hnat : Finset.sup Finset.univ (fun g : Fin (C n).numAnd ↦ ((C n).andSupport g).card) ≤
          Nat.floor ((Real.logb 2 (n : ℝ)) ^ K) := by
        refine Finset.sup_le fun g _ ↦ Nat.le_floor (hsupp_le g)
      exact (by exact_mod_cast hnat : _ ≤ (Nat.floor ((Real.logb 2 (n : ℝ)) ^ K) : ℝ)).trans
        (Nat.floor_le (pow_nonneg hlog_nn K))
    dsimp only [d_eff]
    push_cast
    exact max_le_max le_rfl hsup_le
  choose k_p hkp_spec using fun n ↦ exists_prime_pow_gt p (d_eff n) hp.out.two_le
  choose k_q hkq_spec using fun n ↦
    exists_prime_pow_gt_real q hq.out.two_le (Real.logb 2 ((C n).size : ℝ) + 1)
      (by
        have hs1 : (1 : ℝ) ≤ ((C n).size : ℝ) := by exact_mod_cast (C n).one_le_size
        have hnn : 0 ≤ Real.logb 2 ((C n).size : ℝ) := Real.logb_nonneg (by norm_num) hs1
        linarith)
  refine ⟨k_p, k_q, max 13 (max N₁ N₂), ?_, fun n hn ↦ ?_⟩
  · obtain ⟨K₂, N₄, _, hbd₂⟩ := polylog_const_mul (2 * p * q) (2 * K)
    refine ⟨K₂, max 4 (max N₁ N₄), le_max_left 4 _, fun m hm ↦ ?_⟩
    have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right 4 _) hm)
    have hm4 : N₄ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right 4 _) hm)
    have hmm4 : 4 ≤ m := le_trans (le_max_left 4 _) hm
    have hlog_ge1m : 1 ≤ Real.logb 2 (m : ℝ) := by
      have hr : (2 : ℝ) ^ (1 : ℝ) ≤ (m : ℝ) := by
        rw [Real.rpow_one]
        exact_mod_cast (by omega : 2 ≤ m)
      have hl : Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    have hpow_ge1m : 1 ≤ (Real.logb 2 (m : ℝ)) ^ K := one_le_pow₀ hlog_ge1m
    have hdeff_rm : (d_eff m : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ K := by
      have h := hd_eff_le m hm1
      rwa [max_eq_right hpow_ge1m] at h
    have hkp_rm : (p ^ k_p m : ℝ) ≤ (p : ℝ) * (Real.logb 2 (m : ℝ)) ^ K := by
      have hd1 : 1 ≤ d_eff m := le_max_left 1 _
      have hnat : p ^ k_p m ≤ p * d_eff m := by simpa [max_eq_right hd1] using (hkp_spec m).2
      have hcast : ((p ^ k_p m : ℕ) : ℝ) ≤ ((p * d_eff m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast.trans (mul_le_mul_of_nonneg_left hdeff_rm (by positivity))
    have hkq_rm : (q ^ k_q m : ℝ) ≤ 2 * (q : ℝ) * (Real.logb 2 (m : ℝ)) ^ K := by
      have hsz_m : ((C m).size : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (m : ℝ)) ^ K) := hsz m hm1
      have hs_posm : (0 : ℝ) < ((C m).size : ℝ) := by exact_mod_cast (C m).pos_size
      have hlog_szm : Real.logb 2 ((C m).size : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ K := by
        have hl : Real.logb 2 ((C m).size : ℝ) ≤
            Real.logb 2 ((2 : ℝ) ^ ((Real.logb 2 (m : ℝ)) ^ K)) :=
          Real.logb_le_logb_of_le (by norm_num) hs_posm hsz_m
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have h1 := (hkq_spec m).2
      have h2 : (q ^ k_q m : ℝ) ≤ (q : ℝ) * ((Real.logb 2 (m : ℝ)) ^ K + 1) :=
        h1.trans (mul_le_mul_of_nonneg_left (by linarith) hq_nn)
      nlinarith
    have h2K : (Real.logb 2 (m : ℝ)) ^ K * (Real.logb 2 (m : ℝ)) ^ K =
        (Real.logb 2 (m : ℝ)) ^ (2 * K) := by
      rw [← pow_add]; congr 1; omega
    have hstep1 : ((p ^ k_p m * q ^ k_q m : ℕ) : ℝ) ≤
        ((2 * p * q : ℕ) : ℝ) * (Real.logb 2 (m : ℝ)) ^ (2 * K) := by
      push_cast
      calc
        (p : ℝ) ^ k_p m * (q : ℝ) ^ k_q m
            ≤ ((p : ℝ) * (Real.logb 2 (m : ℝ)) ^ K) *
                (2 * (q : ℝ) * (Real.logb 2 (m : ℝ)) ^ K) :=
              mul_le_mul hkp_rm hkq_rm (by positivity) (by positivity)
        _ = (2 * (p : ℝ) * q) * (Real.logb 2 (m : ℝ)) ^ (2 * K) := by rw [← h2K]; ring
    exact hstep1.trans (hbd₂ m hm4)
  · have hn13 : 13 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hdeg_le : ∀ g : Fin (C n).numAnd, ((C n).andSupport g).card ≤ d_eff n := fun g ↦
      le_trans (Finset.le_sup (f := fun g : Fin (C n).numAnd ↦ ((C n).andSupport g).card)
        (Finset.mem_univ g)) (le_max_right 1 _)
    obtain ⟨C', hsz', hsym', hev'⟩ := shrink_circuit_deg (C n) hdeg_le
    have hs_lt : (C'.size : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 9) := by
      have h1 : (C'.size : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K) := by
        rw [hsz']; exact hsz n hn1
      have h2 : 9 * (Real.logb 2 (n : ℝ)) ^ K < (n : ℝ) := hN₂ n hn2
      have h3 : (Real.logb 2 (n : ℝ)) ^ K < (n : ℝ) / 9 := by linarith
      exact h1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h3)
    have hd_eff1 : 1 ≤ d_eff n := le_max_left 1 _
    have hdeff_n : d_eff n ≤ n := by
      have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        have hr : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) := by
          rw [Real.rpow_one]
          exact_mod_cast (by omega : 2 ≤ n)
        have hl : Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
      have hdeff_r := hd_eff_le n hn1
      rw [max_eq_right (one_le_pow₀ hlog_ge1)] at hdeff_r
      have h9 := hN₂ n hn2
      have : (d_eff n : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hth1 := theorem_1 hn13 hd_eff1 hdeff_n C' (hsym' (hC_sym n)) hs_lt
      (hkp_spec n).1 (by rw [hsz']; exact (hkq_spec n).1)
    exact HasPeriodOn.congr (fun m _ ↦ (hev' (hammingInput n m)).trans (hC_eval n _)) hth1

/-- **Corollary 20 (Part 1, backward direction)** / **Corollary 2 (⇐)**: Given `p ≠ q` primes,
`d(n) ≤ n / 2`, and a symmetric function `f` with polylogarithmically bounded period
`p^{k_p(n)} q^{k_q(n)}` compatible with `d(n)` (`1 ≤ k_p(n)` and `p^{k_p(n)} - 1 ≤ d(n)` for
large `n`), `f` is computed for all large `n` by symmetric `MOD_q ∘ MOD_p ∘ AND_{d(n)}` circuits
of quasipolynomial size. -/
theorem corollary_20_part1_backward {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (d : ℕ → ℕ) (f : ∀ n, (Fin n → Bool) → Bool)
    (hf_symm : ∀ n (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f n (x ∘ π) = f n x)
    (k_p k_q : ℕ → ℕ)
    (hper_bound : HasPolylogBound (fun n ↦ p ^ k_p n * q ^ k_q n))
    (hcompat : ∃ N₁, ∀ n ≥ N₁, 1 ≤ k_p n ∧ p ^ k_p n - 1 ≤ d n)
    (hf_per : ∃ N₂, ∀ n ≥ N₂,
      HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (p ^ k_p n * q ^ k_q n)) :
    ∃ (C : ∀ n, ModModAndCircuit p q (d n) n) (N₀ : ℕ),
      (∀ n ≥ N₀, (C n).IsSymmetric ∧ ∀ x, (C n).eval x = f n x) ∧
      HasQuasipolySize (fun n ↦ (C n).size) :=
  corollary_20_constructive_core hpq d f hf_symm k_p k_q hper_bound hcompat hf_per

/-- **Corollary 20 (Part 2, fixed prime-power degree)**: For `p ≠ q` primes and constant
`d = p ^ k_p - 1` (`k_p ≥ 1`), a symmetric function `f` is computed for large `n` by symmetric
`MOD_q ∘ MOD_p ∘ AND_d` circuits of quasipolynomial size iff `f_n` has a polylogarithmic period
of the form `p ^ k_p * q ^ k_q(n)`. -/
theorem corollary_20_part2 {p q k_p : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hk_p : 1 ≤ k_p) (f : ∀ n, (Fin n → Bool) → Bool)
    (hf_symm : ∀ n (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f n (x ∘ π) = f n x) :
    let d := p ^ k_p - 1
    (∃ (C : ∀ n, ModModAndCircuit p q d n) (N₀ : ℕ),
      (∀ n ≥ N₀, (C n).IsSymmetric ∧ ∀ x, (C n).eval x = f n x) ∧
      HasQuasipolySize (fun n ↦ (C n).size)) ↔
    ∃ (k_q : ℕ → ℕ) (N₀ : ℕ),
      HasPolylogBound (fun n ↦ p ^ k_p * q ^ k_q n) ∧
      ∀ n ≥ N₀, HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (p ^ k_p * q ^ k_q n) := by
  dsimp only
  let d := p ^ k_p - 1
  constructor
  · rintro ⟨C, N₀, hC_ok, K, N₁, _, hsz⟩
    obtain ⟨N₂, _, hN₂⟩ := real_mul_logb_pow_lt_self 9 (by norm_num) K
    have hd1 : 1 ≤ d := by
      have : 2 ≤ p ^ k_p := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
      dsimp only [d]; omega
    have hkp_gt : d < p ^ k_p := by
      have : 1 ≤ p ^ k_p := Nat.one_le_pow k_p p hp.out.pos
      dsimp only [d]; omega
    choose k_q hkq_spec using fun n ↦
      exists_prime_pow_gt_real q hq.out.two_le (Real.logb 2 ((C n).size : ℝ) + 1)
        (by
          have hs1 : (1 : ℝ) ≤ ((C n).size : ℝ) := by exact_mod_cast (C n).one_le_size
          have hnn : 0 ≤ Real.logb 2 ((C n).size : ℝ) := Real.logb_nonneg (by norm_num) hs1
          linarith)
    refine ⟨k_q, max 13 (max (max N₀ N₁) (max d N₂)), ?_, fun n hn ↦ ?_⟩
    · obtain ⟨K₂, N₃, _, hbd₂⟩ := polylog_const_mul (2 * p ^ k_p * q) K
      refine ⟨K₂, max (max 4 N₁) N₃, le_trans (le_max_left 4 N₁) (le_max_left _ _), fun n hn ↦ ?_⟩
      have hn4 : 4 ≤ n := le_trans (le_max_left 4 N₁) (le_trans (le_max_left _ _) hn)
      have hn1 : N₁ ≤ n := le_trans (le_max_right 4 N₁) (le_trans (le_max_left _ _) hn)
      have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
      have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        have hr : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) := by
          rw [Real.rpow_one]
          exact_mod_cast (by omega : 2 ≤ n)
        have hl : Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
      have hsz_n : ((C n).size : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K) := hsz n hn1
      have hs_pos : (0 : ℝ) < ((C n).size : ℝ) := by exact_mod_cast (C n).pos_size
      have hlog_sz : Real.logb 2 ((C n).size : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
        have hl : Real.logb 2 ((C n).size : ℝ) ≤
            Real.logb 2 ((2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ K)) :=
          Real.logb_le_logb_of_le (by norm_num) hs_pos hsz_n
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
      have hkq_r : (q ^ k_q n : ℝ) ≤ 2 * (q : ℝ) * (Real.logb 2 (n : ℝ)) ^ K := by
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
        have hpow1 : 1 ≤ (Real.logb 2 (n : ℝ)) ^ K := one_le_pow₀ hlog_ge1
        have h1 := (hkq_spec n).2
        have h2 : (q ^ k_q n : ℝ) ≤ (q : ℝ) * ((Real.logb 2 (n : ℝ)) ^ K + 1) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) hq_nn)
        nlinarith
      have hprod_le : ((p ^ k_p * q ^ k_q n : ℕ) : ℝ) ≤
          ((2 * p ^ k_p * q : ℕ) : ℝ) * (Real.logb 2 (n : ℝ)) ^ K := by
        push_cast
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) ^ k_p := by positivity
        calc
          (p : ℝ) ^ k_p * (q : ℝ) ^ k_q n
              ≤ (p : ℝ) ^ k_p * (2 * (q : ℝ) * (Real.logb 2 (n : ℝ)) ^ K) :=
                mul_le_mul_of_nonneg_left hkq_r hp_nn
          _ = (2 * (p : ℝ) ^ k_p * q) * (Real.logb 2 (n : ℝ)) ^ K := by ring
      exact hprod_le.trans (hbd₂ n hn3)
    · have hn13 : 13 ≤ n := le_trans (le_max_left _ _) hn
      have hn01 : max N₀ N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn01
      have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn01
      have hnd2 : max d N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hdn : d ≤ n := le_trans (le_max_left _ _) hnd2
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hnd2
      have hs_lt : ((C n).size : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 9) := by
        have h1 := hsz n hn1
        have h2 : (Real.logb 2 (n : ℝ)) ^ K < (n : ℝ) / 9 := by linarith [hN₂ n hn2]
        exact h1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2)
      have hth1 := theorem_1 hn13 hd1 hdn (C n) (hC_ok n hn0).1 hs_lt hkp_gt (hkq_spec n).1
      exact HasPeriodOn.congr (fun m _ ↦ (hC_ok n hn0).2 (hammingInput n m)) hth1
  · rintro ⟨k_q, N₀, hbd, hper⟩
    exact corollary_20_constructive_core hpq (fun _ ↦ d) f hf_symm (fun _ ↦ k_p) k_q hbd
      ⟨0, fun _ _ ↦ ⟨hk_p, le_rfl⟩⟩ ⟨N₀, hper⟩

/-- **Corollary 2** (alias of `corollary_20_part1_backward` for `d(n) ≤ n / 2` and `p ≠ q`). -/
theorem corollary_2 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (d : ℕ → ℕ) (_hd : ∀ n, 2 * d n ≤ n)
    (f : ∀ n, (Fin n → Bool) → Bool)
    (hf_symm : ∀ n (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f n (x ∘ π) = f n x)
    (k_p k_q : ℕ → ℕ)
    (hper_bound : HasPolylogBound (fun n ↦ p ^ k_p n * q ^ k_q n))
    (hcompat : ∃ N₁, ∀ n ≥ N₁, 1 ≤ k_p n ∧ p ^ k_p n - 1 ≤ d n)
    (hf_per : ∃ N₂, ∀ n ≥ N₂,
      HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (p ^ k_p n * q ^ k_q n)) :
    ∃ (C : ∀ n, ModModAndCircuit p q (d n) n) (N₀ : ℕ),
      (∀ n ≥ N₀, (C n).IsSymmetric ∧ ∀ x, (C n).eval x = f n x) ∧
      HasQuasipolySize (fun n ↦ (C n).size) :=
  corollary_20_part1_backward hpq d f hf_symm k_p k_q hper_bound hcompat hf_per

/-- Counterexample witness showing why `d(n)`-compatibility (`p^{k_p(n)} - 1 ≤ d(n)`) is needed
in the `(⇐)` direction of Corollary 20 Part 1 / Corollary 2: when `p = 2, q = 3, d(n) = 1`, the
symmetric family `f_n(x) = decide (wt(x) % 4 = 0)` has constant period `4 = 2^2 * 3^0` (which is
`log^{O(1)} n`), yet no subexponential-size symmetric `MOD_3 ∘ MOD_2 ∘ AND_1` circuit computes
`f_n` for `n ≥ 18`. -/
theorem corollary_20_part1_counterexample :
    let f : ∀ n, (Fin n → Bool) → Bool := fun n x ↦
      decide ((Finset.univ.filter fun v : Fin n ↦ x v = true).card % 4 = 0)
    (∀ n, HasPeriodOn n (fun m ↦ f n (hammingInput n m)) (2 ^ 2 * 3 ^ 0)) ∧
    HasPolylogBound (fun _ ↦ 2 ^ 2 * 3 ^ 0) ∧
    ∀ n ≥ 18, ∀ (C : ModModAndCircuit 2 3 1 n), C.IsSymmetric →
      (∀ x : Fin n → Bool, C.eval x = f n x) →
      (2 : ℝ) ^ ((n : ℝ) / 9) ≤ (C.size : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨by decide, fun m hm ↦ ?_⟩
    have hcard : ∀ k ≤ n,
        (Finset.univ.filter fun v : Fin n ↦ hammingInput n k v = true).card = k := fun k hk ↦ by
      rw [show (Finset.univ.filter fun v : Fin n ↦ hammingInput n k v = true) =
        Finset.univ.filter (fun v : Fin n ↦ v.1 < k) by ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card hk
    dsimp only
    rw [hcard (m + 2 ^ 2 * 3 ^ 0) hm, hcard m (by omega)]
    simp [Nat.add_mod_right]
  · refine ⟨1, 16, by decide, fun n hn ↦ ?_⟩
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hr : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
        norm_num
        exact_mod_cast (by omega : 16 ≤ n)
      have hl : Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    have h4 : ((2 ^ 2 * 3 ^ 0 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4, pow_one]
    exact hlog4
  · intro n hn C hC_sym hC_eval
    by_contra hlt
    push Not at hlt
    obtain ⟨k_q, _, hkq_le⟩ := exists_prime_pow_gt_real 3 (by decide)
      (Real.logb 2 (C.size : ℝ) + 1)
      (by
        have hs1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast C.one_le_size
        have hnn : 0 ≤ Real.logb 2 (C.size : ℝ) := Real.logb_nonneg (by norm_num) hs1
        linarith)
    have hkq_gt : Real.logb 2 (C.size : ℝ) + 1 < (3 ^ k_q : ℝ) := ‹_›
    have hper := theorem_1 (p := 2) (q := 3) (d := 1) (n := n) (k_p := 1) (k_q := k_q)
      (by omega) (le_refl 1) (by omega) C hC_sym hlt (by decide : 1 < 2 ^ 1) hkq_gt
    have hs_pos : (0 : ℝ) < (C.size : ℝ) := by exact_mod_cast C.pos_size
    have hlog_lt : Real.logb 2 (C.size : ℝ) < (n : ℝ) / 9 := by
      have hrpow : (2 : ℝ) ^ (Real.logb 2 (C.size : ℝ)) < (2 : ℝ) ^ ((n : ℝ) / 9) := by
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hs_pos]
      exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 hrpow
    have hprod_le : 2 ^ 1 * 3 ^ k_q ≤ n := by
      have hreal : ((2 ^ 1 * 3 ^ k_q : ℕ) : ℝ) < (n : ℝ) := by
        have hq : (3 ^ k_q : ℝ) ≤ 3 * (Real.logb 2 (C.size : ℝ) + 1) := hkq_le
        have hn18 : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast
        linarith
      exact Nat.le_of_lt (by exact_mod_cast hreal)
    have hm_per := hper.2 0 (by simpa using hprod_le)
    dsimp only at hm_per
    rw [zero_add, hC_eval, hC_eval] at hm_per
    have hcard0 :
        (Finset.univ.filter fun v : Fin n ↦ hammingInput n 0 v = true).card = 0 := by
      have hemp : (Finset.univ.filter fun v : Fin n ↦ hammingInput n 0 v = true) = ∅ := by
        ext v; simp [hammingInput_eq_true_iff]
      simp [hemp]
    have hcardP :
        (Finset.univ.filter fun v : Fin n ↦ hammingInput n (2 ^ 1 * 3 ^ k_q) v = true).card =
          2 ^ 1 * 3 ^ k_q := by
      rw [show (Finset.univ.filter fun v : Fin n ↦ hammingInput n (2 ^ 1 * 3 ^ k_q) v = true) =
        Finset.univ.filter (fun v : Fin n ↦ v.1 < 2 ^ 1 * 3 ^ k_q) by
          ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card hprod_le
    rw [hcardP, hcard0] at hm_per
    simp only [Nat.zero_mod, decide_true, decide_eq_true_eq] at hm_per
    have hodd_all : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m ↦ by
      induction m with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hodd : 3 ^ k_q % 2 = 1 := hodd_all k_q
    omega

end Corollary20Section

section Witnesses

/-- Non-vacuity witness for `theorem_1`: the `54`-bit `PARITY` circuit over `MOD_3 ∘ MOD_2 ∘ AND_1`
has size `56 < 2 ^ (54 / 9) = 64` and satisfies all hypotheses of `theorem_1` with `k_p = 1`,
`k_q = 2`. -/
theorem theorem_1_witness :
    ∃ (C : ModModAndCircuit 2 3 1 54),
      C.IsSymmetric ∧
      (C.size : ℝ) < (2 : ℝ) ^ ((54 : ℝ) / 9) ∧
      1 < 2 ^ 1 ∧
      Real.logb 2 C.size + 1 < (3 ^ 2 : ℝ) ∧
      HasPeriodOn 54 (fun m ↦ C.eval (hammingInput 54 m)) (2 ^ 1 * 3 ^ 2) := by
  let C : ModModAndCircuit 2 3 1 54 :=
    { numAnd := 54
      numModP := 1
      andWires := fun g i ↦ if g = i then 1 else 0
      and_deg_le := fun g ↦ by simp
      modPWires := fun _ _ ↦ 1
      modPAcc := fun _ ↦ {1}
      outWires := fun _ ↦ 1
      outAcc := {1} }
  have hsym : C.IsSymmetric := by
    intro π
    refine ⟨π, Equiv.refl (Fin 1), ?_, ?_, ?_, ?_⟩
    · intro g i
      change (if π g = π i then 1 else 0) = if g = i then 1 else 0
      simp
    · intro j g; rfl
    · intro j; rfl
    · intro j; rfl
  have hsz : C.size = 56 := rfl
  have hlt1 : (C.size : ℝ) < (2 : ℝ) ^ ((54 : ℝ) / 9) := by
    rw [hsz]
    norm_num
  have hlog_lt : Real.logb 2 C.size + 1 < (3 ^ 2 : ℝ) := by
    rw [hsz]
    have hlog6 : Real.logb 2 (56 : ℝ) < 6 := by
      have h56 : (2 : ℝ) ^ (Real.logb 2 (56 : ℝ)) < (2 : ℝ) ^ (6 : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 h56
    norm_num
    linarith
  exact ⟨C, hsym, hlt1, by decide, hlog_lt,
    theorem_1 (by decide) (le_refl 1) (by decide) C hsym hlt1 (by decide) hlog_lt⟩

/-- Non-vacuity witness for `proposition_19`: `f x = decide (wt(x) % 6 = 0)` on `Fin 6` satisfies
all hypotheses of `proposition_19` (`p = 2, q = 3, k_p = 1, k_q = 1, d = 1, l = 2`). -/
theorem proposition_19_witness :
    let f : (Fin 6 → Bool) → Bool :=
      fun x ↦ decide ((Finset.univ.filter fun v : Fin 6 ↦ x v = true).card % 6 = 0)
    ∃ C : ModModAndCircuit 2 3 1 6,
      C.IsSymmetric ∧
      (∀ x : Fin 6 → Bool, C.eval x = f x) ∧
      C.size ≤ (4 * 2 + 2) * (1 * Nat.choose 6 1 + 1 * 2 ^ 2 * Nat.choose 6 2) := by
  dsimp only
  let f : (Fin 6 → Bool) → Bool :=
    fun x ↦ decide ((Finset.univ.filter fun v : Fin 6 ↦ x v = true).card % 6 = 0)
  refine proposition_19 (p := 2) (q := 3) (k_p := 1) (k_q := 1) (n := 6)
    (by decide) (le_refl 1) (by decide) (by decide) f ?_ ?_
  · intro π x
    have hcard : (Finset.univ.filter fun v : Fin 6 ↦ x (π v) = true).card =
        (Finset.univ.filter fun v : Fin 6 ↦ x v = true).card := by
      refine Finset.card_bij (fun v _ ↦ π v)
        (fun v hv ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun v hv ↦ ⟨π.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.1 hv).2⟩, by simp⟩)
    simp [f, hcard]
  · refine ⟨by decide, fun m hm ↦ ?_⟩
    have hm6 : m + 6 ≤ 6 := by simpa using hm
    have h0 : (Finset.univ.filter fun v : Fin 6 ↦ hammingInput 6 m v = true).card = m := by
      rw [show (Finset.univ.filter fun v : Fin 6 ↦ hammingInput 6 m v = true) =
        Finset.univ.filter (fun v : Fin 6 ↦ v.1 < m) by ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card (by omega)
    have h6 : (Finset.univ.filter fun v : Fin 6 ↦
        hammingInput 6 (m + 2 ^ 1 * 3 ^ 1) v = true).card = m + 6 := by
      rw [show (Finset.univ.filter fun v : Fin 6 ↦ hammingInput 6 (m + 2 ^ 1 * 3 ^ 1) v = true) =
        Finset.univ.filter (fun v : Fin 6 ↦ v.1 < m + 6) by ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card hm6
    dsimp only [f]
    rw [h0, h6]
    simp [Nat.add_mod_right]

/-- Explicit construction of a symmetric `MOD_q ∘ MOD_2 ∘ AND_1` circuit computing `AND_n` for
any odd prime `q` and `n ≥ 1`, confirming that the lower bounds in Theorems 3 and 21 are
non-vacuous. -/
theorem symmetric_and_circuit_exists {q n : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hn : 1 ≤ n) :
    ∃ C : ModModAndCircuit 2 q 1 n,
      C.IsSymmetric ∧
      ∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true) := by
  classical
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
    have hqeq : q = 2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).1 hdvd).resolve_left
      hq.out.ne_one
    exact hq2 hqeq
  have hm2ne0 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.2 h2ne0
  let scale : ZMod q := (-((-2 : ZMod q) ^ n)⁻¹)
  let weight : Finset (Fin n) → ZMod q := fun S ↦ scale * (-1 : ZMod q) ^ (n - S.card) * 2
  let eModP : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) :=
    Fintype.equivFin (Finset (Fin n))
  let C : ModModAndCircuit 2 q 1 n :=
    { numAnd := n
      numModP := Fintype.card (Finset (Fin n))
      andWires := fun g i ↦ if g = i then 1 else 0
      and_deg_le := fun g ↦ by simp
      modPWires := fun j g ↦ if g ∈ eModP.symm j then 1 else 0
      modPAcc := fun _ ↦ {1}
      outWires := fun j ↦ (weight (eModP.symm j)).val
      outAcc := {1} }
  refine ⟨C, ?_, ?_⟩
  · intro π
    let permS : Finset (Fin n) ≃ Finset (Fin n) := Equiv.finsetCongr π
    refine ⟨π, eModP.symm.trans (permS.trans eModP), ?_, ?_, ?_, ?_⟩
    · intro g i
      change (if π g = π i then 1 else 0) = if g = i then 1 else 0
      simp
    · intro j g
      have hj : eModP.symm ((eModP.symm.trans (permS.trans eModP)) j) = permS (eModP.symm j) := by
        simp
      change (if π g ∈ eModP.symm ((eModP.symm.trans (permS.trans eModP)) j) then 1 else 0) =
        if g ∈ eModP.symm j then 1 else 0
      rw [hj]
      simp [permS]
    · intro j; rfl
    · intro j
      have hj : eModP.symm ((eModP.symm.trans (permS.trans eModP)) j) = permS (eModP.symm j) := by
        simp
      change (weight (eModP.symm ((eModP.symm.trans (permS.trans eModP)) j))).val =
        (weight (eModP.symm j)).val
      rw [hj]
      simp [permS, weight]
  · intro x
    let A := Finset.univ.filter fun v : Fin n ↦ x v = true
    have hevalAnd : ∀ g : Fin n, C.evalAnd g x = x g := fun g ↦ by
      simp only [ModModAndCircuit.evalAnd_eq, C]
      by_cases hxg : x g = true
      · simp only [hxg, decide_eq_true_eq]
        intro i hi
        by_cases hgi : g = i
        · subst hgi; exact hxg
        · simp [hgi] at hi
      · have hnot : ¬ ∀ i : Fin n, (0 < if g = i then 1 else 0) → x i = true :=
          fun h ↦ hxg (h g (by simp))
        simp [Bool.eq_false_iff.2 hxg, hnot]
    have hevalModP : ∀ S : Finset (Fin n),
        C.evalModP (eModP S) x = true ↔ (S ∩ A).card % 2 = 1 := fun S ↦ by
      have hsum : C.sumModP (eModP S) x = ((S ∩ A).card : ZMod 2) := by
        simp only [ModModAndCircuit.sumModP_eq, C, Equiv.symm_apply_apply]
        have h1 : (∑ g : Fin n, ((if g ∈ S then 1 else 0 : ℕ) : ZMod 2) *
              if C.evalAnd g x then 1 else 0) =
            ∑ g ∈ S ∩ A, (1 : ZMod 2) := by
          have hfilt : (Finset.univ.filter fun g : Fin n ↦ g ∈ S ∧ C.evalAnd g x = true) =
              S ∩ A := by
            ext g
            simp [A, hevalAnd g]
          calc
            (∑ g : Fin n, ((if g ∈ S then 1 else 0 : ℕ) : ZMod 2) *
                if C.evalAnd g x then 1 else 0)
                = ∑ g : Fin n, if g ∈ S ∧ C.evalAnd g x = true then (1 : ZMod 2) else 0 := by
                  refine Finset.sum_congr rfl fun g _ ↦ ?_
                  by_cases hgs : g ∈ S <;> by_cases hgx : C.evalAnd g x = true <;> simp [hgs, hgx]
            _ = ∑ _g ∈ Finset.univ.filter (fun g : Fin n ↦ g ∈ S ∧ C.evalAnd g x = true),
                  (1 : ZMod 2) := (Finset.sum_filter _ _).symm
            _ = ∑ _g ∈ S ∩ A, (1 : ZMod 2) := by rw [hfilt]
        rw [h1]
        simp
      simp only [ModModAndCircuit.evalModP_eq, C, Finset.mem_singleton, decide_eq_true_eq, hsum]
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast, ZMod.val_one] using hv
      · intro h
        rw [← ZMod.natCast_zmod_val ((S ∩ A).card : ZMod 2), ZMod.val_natCast, h]
        rfl
    have hconst_sum : (∑ S : Finset (Fin n), (-1 : ZMod q) ^ (n - S.card)) = 0 := by
      let a : Fin n → ZMod q := fun _ ↦ 1
      let b : Fin n → ZMod q := fun _ ↦ -1
      have hprod : (∏ i : Fin n, (a i + b i)) =
          ∑ S : Finset (Fin n), (∏ _i ∈ S, (1 : ZMod q)) *
            (∏ _i ∈ Finset.univ \ S, (-1 : ZMod q)) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [a, b]
      have hzero_prod : (∏ i : Fin n, (a i + b i)) = 0 := by
        have hi0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        refine Finset.prod_eq_zero hi0 ?_
        simp [a, b]
      rw [hzero_prod] at hprod
      calc
        (∑ S : Finset (Fin n), (-1 : ZMod q) ^ (n - S.card))
            = ∑ S : Finset (Fin n), (∏ _i ∈ S, (1 : ZMod q)) *
                (∏ _i ∈ Finset.univ \ S, (-1 : ZMod q)) := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        _ = 0 := hprod.symm
    have halt_prod : (∑ S : Finset (Fin n),
          (-1 : ZMod q) ^ (n - S.card) * (-1 : ZMod q) ^ (S ∩ A).card) =
        if ∀ i : Fin n, x i = true then (-2 : ZMod q) ^ n else 0 := by
      let a : Fin n → ZMod q := fun i ↦ if x i = true then -1 else 1
      let b : Fin n → ZMod q := fun _ ↦ -1
      have hprod : (∏ i : Fin n, (a i + b i)) =
          ∑ S : Finset (Fin n), (∏ i ∈ S, a i) * (∏ _i ∈ Finset.univ \ S, (-1 : ZMod q)) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [b]
      have hsum_eq : (∑ S : Finset (Fin n),
            (-1 : ZMod q) ^ (n - S.card) * (-1 : ZMod q) ^ (S ∩ A).card) =
          ∏ i : Fin n, (a i + b i) := by
        rw [hprod]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have h1 : (∏ i ∈ S, a i) = (-1 : ZMod q) ^ (S ∩ A).card := by
          have hs : S = (S ∩ A) ∪ (S \ A) := by
            ext v
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            tauto
          have hdisj : Disjoint (S ∩ A) (S \ A) := disjoint_inf_sdiff
          conv_lhs => rw [hs, Finset.prod_union hdisj]
          have p1 : (∏ i ∈ S ∩ A, a i) = (-1 : ZMod q) ^ (S ∩ A).card := by
            have hcon : ∀ i ∈ S ∩ A, a i = (-1 : ZMod q) := fun i hi ↦ by
              have hxi : x i = true := (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2
              simp [a, hxi]
            rw [Finset.prod_congr rfl hcon, Finset.prod_const]
          have p2 : (∏ i ∈ S \ A, a i) = 1 := Finset.prod_eq_one fun i hi ↦ by
            have hni : i ∉ A := (Finset.mem_sdiff.1 hi).2
            have hxi : x i ≠ true := fun h ↦ hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            simp [a, hxi]
          rw [p1, p2, mul_one]
        have h2 : (∏ _i ∈ Finset.univ \ S, (-1 : ZMod q)) = (-1 : ZMod q) ^ (n - S.card) := by
          simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        rw [h1, h2, mul_comm]
      rw [hsum_eq]
      by_cases hall : ∀ i : Fin n, x i = true
      · rw [ite_eq_left hall]
        have hi : ∀ i : Fin n, a i + b i = (-2 : ZMod q) := fun i ↦ by
          simp only [a, b, hall i, ↓reduceIte]
          ring
        rw [Finset.prod_congr rfl fun i _ ↦ hi i, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [a, b, hi₀]
    have h2_odd : ∀ S : Finset (Fin n),
        (2 : ZMod q) * (if (S ∩ A).card % 2 = 1 then (1 : ZMod q) else 0) =
          1 - (-1 : ZMod q) ^ (S ∩ A).card := fun S ↦ by
      rcases Nat.mod_two_eq_zero_or_one (S ∩ A).card with h0 | h1
      · have hneg1 : (-1 : ZMod q) ^ (S ∩ A).card = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
          rw [hk, pow_mul]
          norm_num
        simp [h0, hneg1]
      · have hneg1 : (-1 : ZMod q) ^ (S ∩ A).card = -1 := by
          have hk : (S ∩ A).card = 2 * ((S ∩ A).card / 2) + 1 := by omega
          rw [hk, pow_add, pow_mul]
          norm_num
        simp [h1, hneg1]
        ring
    have hout : C.sumOut x = if ∀ i : Fin n, x i = true then (1 : ZMod q) else 0 := by
      simp only [ModModAndCircuit.sumOut_eq]
      have h1 : (∑ j : Fin C.numModP,
            (C.outWires j : ZMod q) * if C.evalModP j x then 1 else 0) =
          ∑ S : Finset (Fin n),
            weight S * if (S ∩ A).card % 2 = 1 then (1 : ZMod q) else 0 := by
        refine (Fintype.sum_equiv eModP _ _ fun S ↦ ?_).symm
        dsimp only [C]
        rw [ZMod.natCast_zmod_val, Equiv.symm_apply_apply]
        have hs : C.evalModP (eModP S) x = true ↔ (S ∩ A).card % 2 = 1 := hevalModP S
        by_cases hc : (S ∩ A).card % 2 = 1
        · have hc' : C.evalModP (eModP S) x = true := hs.2 hc
          simp [hc, hc', C]
        · have hc' : ¬ (C.evalModP (eModP S) x = true) := fun h ↦ hc (hs.1 h)
          simp [hc, hc', C]
      rw [h1]
      have h2 : (∑ S : Finset (Fin n),
            weight S * if (S ∩ A).card % 2 = 1 then (1 : ZMod q) else 0) =
          scale * ∑ S : Finset (Fin n), (-1 : ZMod q) ^ (n - S.card) *
            (1 - (-1 : ZMod q) ^ (S ∩ A).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only [weight]
        rw [← h2_odd S]
        ring
      rw [h2]
      have hsplit : (∑ S : Finset (Fin n),
            (-1 : ZMod q) ^ (n - S.card) * (1 - (-1 : ZMod q) ^ (S ∩ A).card)) =
          (∑ S : Finset (Fin n), (-1 : ZMod q) ^ (n - S.card)) -
          ∑ S : Finset (Fin n), (-1 : ZMod q) ^ (n - S.card) * (-1 : ZMod q) ^ (S ∩ A).card := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hsplit, hconst_sum, zero_sub, halt_prod]
      by_cases hall : ∀ i : Fin n, x i = true
      · rw [ite_eq_left hall, ite_eq_left hall]
        dsimp only [scale]
        have hpne : (-2 : ZMod q) ^ n ≠ 0 := pow_ne_zero n hm2ne0
        rw [neg_mul_neg, inv_mul_cancel₀ hpne]
      · rw [ite_eq_right hall, ite_eq_right hall, neg_zero, mul_zero]
    simp only [ModModAndCircuit.eval_eq, C, Finset.mem_singleton, hout]
    by_cases hall : ∀ i : Fin n, x i = true
    · simp [hall]
    · simp [hall, zero_ne_one]

/-- Non-vacuity witness for `theorem_3`: there exists a genuine symmetric `MOD_3 ∘ MOD_2 ∘ AND_1`
circuit computing `AND_145`, and `theorem_3` guarantees its size is at least `2 ^ (145 / 12)`. -/
theorem theorem_3_witness :
    ∃ C : ModModAndCircuit 2 3 1 145,
      C.IsSymmetric ∧
      (∀ x : Fin 145 → Bool, C.eval x = decide (∀ i : Fin 145, x i = true)) ∧
      (2 : ℝ) ^ ((145 : ℝ) / (2 * 1 * 2 * 3)) ≤ (C.size : ℝ) := by
  obtain ⟨C, hsym, hev⟩ := symmetric_and_circuit_exists (q := 3) (n := 145) (by decide) (by decide)
  have hd_sqrt : ((1 : ℕ) : ℝ) ≤ Real.sqrt 145 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hlow := theorem_3 (p := 2) (q := 3) (d := 1) (n := 145)
    (by decide) (by decide) hd_sqrt C hsym hev
  exact ⟨C, hsym, hev, by simpa using hlow⟩

end Witnesses

end Papers.lipics_stacs_2025_58
