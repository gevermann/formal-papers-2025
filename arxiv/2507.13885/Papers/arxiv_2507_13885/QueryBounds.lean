module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.CaseTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Bounds for Quantum Pattern Matching Subroutines

This module establishes explicit real-valued query complexity upper bounds for the core Section 3
subroutines of *Quantum Pattern Matching with Wildcards* (Masoud Seddighin, Saeed Seddighin,
`arXiv:2507.13885`) in the quantum value-query model `Cslib.Quantum.runValue`:

- **Elementary bounds**: logarithmic, ceiling, repetition-count, and inner-error-budget estimates
  (`log_two_le_one`, `clog_le_real`, `searchReps_le_real`, `innerErrBudget_log_le`,
  `listStageReps_le_real`).
- **Subroutine query bounds**: explicit real-valued query complexity bounds for `directSearchAlg`,
  `detectCaseAlg`, `caseOneIntervalAlg`, `caseOneAlg`, and `caseTwoAlg`.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib

/-! ### Elementary Logarithmic and Square-Root Bounds -/

section ComplexityBounds

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  linarith

theorem log_le_of_le_two_pow {x : ℝ} {e : ℕ} (hx : 0 < x) (hle : x ≤ (2 : ℝ) ^ e) :
    Real.log x ≤ e := by
  calc Real.log x ≤ Real.log ((2 : ℝ) ^ e) := Real.log_le_log hx hle
    _ = (e : ℝ) * Real.log 2 := Real.log_pow 2 e
    _ ≤ (e : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg e)
    _ = e := mul_one _

theorem searchAmpBound_le_real {M : ℕ} (hM : 1 ≤ M) :
    (searchAmpBound M : ℝ) ≤ 10 * Real.sqrt M := by
  have hM1 : (1 : ℝ) ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg M)]
    exact_mod_cast hM
  have hsq : (Nat.sqrt M : ℝ) ≤ Real.sqrt M := Real.nat_sqrt_le_real_sqrt
  unfold searchAmpBound
  have hmax : (max 10 (4 * (Nat.sqrt M + 1)) : ℕ) ≤ max 10 (4 * Nat.sqrt M + 4) := by omega
  have hcast : ((max 10 (4 * (Nat.sqrt M + 1)) : ℕ) : ℝ) =
      max (10 : ℝ) (4 * ((Nat.sqrt M : ℝ) + 1)) := by
    push_cast; rfl
  rw [hcast]
  exact max_le (by linarith) (by linarith)

theorem searchReps_le_real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (searchReps δ : ℝ) ≤ 5 * (Real.log (1 / δ) + 2) := by
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hlog2 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hceil : (searchReps δ : ℝ) < 4 * (Real.log (2 / δ) + 1) + 1 := searchReps_lt hδ0 hδ1
  linarith [log_two_le_one]

theorem innerErrBudget_log_le {M : ℕ} {δ : ℝ} (hM : 1 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 / innerErrBudget M δ) + 2 ≤ 8 * (Real.log ((M : ℝ) / δ) + 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMδ_gt : (1 : ℝ) < (M : ℝ) / δ := by rw [one_lt_div hδ0]; linarith
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg hMδ_gt.le
  have hinv_gt : (1 : ℝ) < 1 / δ := by rw [one_lt_div hδ0]; exact hδ1
  have hlog_inv_le : Real.log (1 / δ) ≤ 1 / δ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity)]
  have hreps : (searchReps δ : ℝ) ≤ 15 / δ := by
    have h1 := searchReps_le_real hδ0 hδ1
    have h15 : 15 / δ = 15 * (1 / δ) := by ring
    linarith
  have hamp : (2 * (searchAmpBound M : ℝ)) ^ 2 ≤ 400 * M := by
    have h1 := searchAmpBound_le_real hM
    have h2 : (2 * (searchAmpBound M : ℝ)) ^ 2 ≤ (20 * Real.sqrt M) ^ 2 := by
      nlinarith [Real.sqrt_nonneg M]
    have h3 : (20 * Real.sqrt M) ^ 2 = 400 * M := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]; ring
    linarith
  have hden_le : 2 * ((searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) + 2) ≤
      12004 * ((M : ℝ) / δ) := by
    have hprod : (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) ≤
      6000 * ((M : ℝ) / δ) := by
      calc (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2)
          ≤ (15 / δ) * (400 * M) :=
            mul_le_mul hreps hamp (sq_nonneg _) (by positivity)
        _ = 6000 * ((M : ℝ) / δ) := by ring
    linarith
  have hinv_eps : 1 / innerErrBudget M δ ≤ 12004 * (((M : ℝ) / δ) ^ 2) := by
    rw [innerErrBudget_eq, one_div_div]
    calc 2 * ((searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) + 2) / δ
        ≤ (12004 * ((M : ℝ) / δ)) / δ := div_le_div_of_nonneg_right hden_le hδ0.le
      _ = 12004 * ((M : ℝ) / δ ^ 2) := by ring
      _ ≤ 12004 * ((M : ℝ) ^ 2 / δ ^ 2) := by
          gcongr
          nlinarith
      _ = 12004 * (((M : ℝ) / δ) ^ 2) := by rw [div_pow]
  have hlog12004 : Real.log 12004 ≤ 14 :=
    log_le_of_le_two_pow (by norm_num) (by norm_num)
  have hlog_eps : Real.log (1 / innerErrBudget M δ) ≤ 14 + 2 * Real.log ((M : ℝ) / δ) := by
    calc Real.log (1 / innerErrBudget M δ)
        ≤ Real.log (12004 * (((M : ℝ) / δ) ^ 2)) :=
          Real.log_le_log (by have := innerErrBudget_pos M hδ0; positivity) hinv_eps
      _ = Real.log 12004 + Real.log (((M : ℝ) / δ) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 12004 + 2 * Real.log ((M : ℝ) / δ) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 14 + 2 * Real.log ((M : ℝ) / δ) := by linarith
  linarith

theorem innerErrBudget_full_log_le {M N : ℕ} {δ : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N + 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log ((N + 1 : ℝ) / innerErrBudget M δ) + 2 ≤
      9 * (Real.log ((N + 1 : ℝ) / δ) + 2) := by
  have hε0 : 0 < innerErrBudget M δ := innerErrBudget_pos M hδ0
  have hsplit : Real.log ((N + 1 : ℝ) / innerErrBudget M δ) =
      Real.log (N + 1 : ℝ) + Real.log (1 / innerErrBudget M δ) := by
    rw [show (N + 1 : ℝ) / innerErrBudget M δ = (N + 1 : ℝ) * (1 / innerErrBudget M δ) by ring,
      Real.log_mul (by positivity) (by positivity)]
  have hN1_le : Real.log (N + 1 : ℝ) ≤ Real.log ((N + 1 : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hM_le : Real.log ((M : ℝ) / δ) ≤ Real.log ((N + 1 : ℝ) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hMN) hδ0.le)
  have hinner := innerErrBudget_log_le hM hδ0 hδ1
  linarith

theorem clog_le_real {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 (M + 1) : ℝ) ≤ 2 * (Real.log M + 2) := by
  have hclog_le : Nat.clog 2 (M + 1) ≤ Nat.log 2 (M + 1) + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) (M + 1)).le
  have hpow : (2 : ℝ) ^ Nat.log 2 (M + 1) ≤ (M + 1 : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog_pow : (Nat.log 2 (M + 1) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log M := by
    calc (Nat.log 2 (M + 1) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ Nat.log 2 (M + 1)) := (Real.log_pow 2 _).symm
      _ ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by positivity)
  have hnatlog : (Nat.log 2 (M + 1) : ℝ) ≤ 2 * (Real.log M + 1) := by
    nlinarith [half_le_log_two, log_two_le_one, Real.log_nonneg hM1]
  have hclog' : (Nat.clog 2 (M + 1) : ℝ) ≤ (Nat.log 2 (M + 1) : ℝ) + 1 := by exact_mod_cast hclog_le
  linarith

theorem listStageReps_le_real {K N : ℕ} {δ : ℝ} (hKN : K ≤ 20 * N) (hN : 1 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (listStageReps K δ : ℝ) ≤ 20 * (Real.log ((N + 1 : ℝ) / δ) + 2) := by
  have hK1 : (K + 1 : ℝ) / δ ≤ 20 * ((N + 1 : ℝ) / δ) := by
    rw [div_le_iff₀ hδ0]
    have h1 : (K : ℝ) ≤ 20 * N := by exact_mod_cast hKN
    have : 20 * ((N + 1 : ℝ) / δ) * δ = 20 * (N + 1 : ℝ) := by field_simp
    rw [this]; linarith
  have hlog20 : Real.log 20 ≤ 5 := log_le_of_le_two_pow (by norm_num) (by norm_num)
  have hlog : Real.log ((K + 1 : ℝ) / δ) ≤ 5 + Real.log ((N + 1 : ℝ) / δ) := by
    calc Real.log ((K + 1 : ℝ) / δ)
        ≤ Real.log (20 * ((N + 1 : ℝ) / δ)) := Real.log_le_log (by positivity) hK1
      _ = Real.log 20 + Real.log ((N + 1 : ℝ) / δ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 5 + Real.log ((N + 1 : ℝ) / δ) := by linarith
  have hlog_nn : 0 ≤ Real.log ((K + 1 : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hceil : (listStageReps K δ : ℝ) < 4 * (Real.log ((K + 1 : ℝ) / δ) + 1) + 1 :=
    listStageReps_lt K hδ0 hδ1
  have hL_nn : 0 ≤ Real.log ((N + 1 : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  linarith

/-! ### Query Bounds for Core Subroutines -/

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph]

theorem queries_directSearchAlg {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnm : n < 2 * m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((directSearchAlg (Alph := Alph) (show 0 < m by omega) hmn δ).queries : ℝ) ≤
      400000 * (m : ℝ) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set M := n - m + 1
  have hM : 1 ≤ M := by omega
  have hMm : M ≤ m := by omega
  set ε := innerErrBudget M δ
  have hε0 : 0 < ε := innerErrBudget_pos M hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter M hδ1
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hnat :
      (directSearchAlg (Alph := Alph) (show 0 < m by omega) hmn δ).queries ≤
        searchReps δ * (2 * searchAmpBound M) *
          (searchReps (2 * ε) * (4 * max 10 (4 * (Nat.sqrt m + 2)))) :=
    queries_directSearchAlg_nat (show 0 < m by omega) hmn δ
  have hcast : ((directSearchAlg (Alph := Alph) (show 0 < m by omega) hmn δ).queries : ℝ) ≤
      (searchReps δ : ℝ) * (2 * (searchAmpBound M : ℝ)) *
        ((searchReps (2 * ε) : ℝ) * (4 * ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ))) := by
    exact_mod_cast hnat
  have h1 : (searchReps δ : ℝ) ≤ 5 * L := by
    have hlog : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    linarith [searchReps_le_real hδ0 hδ1]
  have h2 : 2 * (searchAmpBound M : ℝ) ≤ 20 * Real.sqrt m := by
    have hs : Real.sqrt M ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hMm)
    linarith [searchAmpBound_le_real hM]
  have h3 : (searchReps (2 * ε) : ℝ) ≤ 40 * L := by
    have h2ε0 : 0 < 2 * ε := by positivity
    have h2ε1 : 2 * ε < 1 := by linarith
    have hlog : Real.log (1 / (2 * ε)) ≤ Real.log (1 / ε) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hε0]; linarith)
    have hMle : Real.log ((M : ℝ) / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (show M ≤
        n + 1 by omega)) hδ0.le)
    have hinner := innerErrBudget_log_le hM hδ0 hδ1
    linarith [searchReps_le_real h2ε0 h2ε1]
  have h4 : 4 * ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ) ≤ 80 * Real.sqrt m := by
    have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]; exact_mod_cast hm
    have hsq : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
    have hmax : ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ) =
        max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)) := by push_cast; rfl
    rw [hmax]
    have hle : max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)) ≤ 20 * Real.sqrt m :=
      max_le (by linarith) (by linarith)
    linarith
  have hprod :
      (searchReps δ : ℝ) * (2 * (searchAmpBound M : ℝ)) *
        ((searchReps (2 * ε) : ℝ) * (4 * ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ))) ≤
      (5 * L) * (20 * Real.sqrt m) * ((40 * L) * (80 * Real.sqrt m)) := by
    gcongr
  have hsq : (5 * L) * (20 * Real.sqrt m) * ((40 * L) * (80 * Real.sqrt m)) =
      320000 * (m : ℝ) * L ^ 2 := by
    have : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
    linear_combination 320000 * L ^ 2 * this
  have hnn : 0 ≤ (m : ℝ) * L ^ 2 := by positivity
  linarith

theorem queries_detectCaseAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).queries : ℝ) ≤
      10 ^ 11 * Real.sqrt m * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set M := k - 1
  have hM : 1 ≤ M := by omega
  set ε := innerErrBudget M δ
  have hε0 : 0 < ε := innerErrBudget_pos M hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter M hδ1
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hinner_q (d' : Fin M) :
      ((if h3k : 3 * k ≤ m - (d'.1 + 1) then
        (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
          (show 0 < m - (d'.1 + 1) by omega)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
      else ValueAlg.pure true).queries : ℝ) ≤
        92160004 * Real.sqrt ((m : ℝ) / k) * (8 * L) := by
    split_ifs with h3k
    · rw [ValueAlg.queries_map]
      have hspec := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
        (show 0 < m - (d'.1 + 1) by omega)
        (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
        (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
        (β := ((3 * k : ℕ) : ℝ)) (by exact_mod_cast (show 0 < 3 * k by omega))
        (by exact_mod_cast h3k) hε0 (by linarith)).1
      have hsq : Real.sqrt ((m - (d'.1 + 1) : ℕ) / ((3 * k : ℕ) : ℝ)) ≤
        Real.sqrt ((m : ℝ) / k) := by
        refine Real.sqrt_le_sqrt ?_
        have h1 : ((m - (d'.1 + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m _
        have h2 : (k : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 3 * k by omega)
        calc ((m - (d'.1 + 1) : ℕ) : ℝ) / ((3 * k : ℕ) : ℝ)
            ≤ (m : ℝ) / ((3 * k : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (m : ℝ) / k := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) h2
      have hlog : Real.log (1 / ε) + 1 ≤ 8 * L := by
        have hMle : Real.log ((M : ℝ) / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast (show M ≤ n + 1 by omega)) hδ0.le)
        linarith [innerErrBudget_log_le hM hδ0 hδ1]
      have hlog_nn : 0 ≤ Real.log (1 / ε) + 1 := by
        have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
        linarith
      calc _ ≤ 92160004 * Real.sqrt ((m - (d'.1 + 1) : ℕ) / ((3 * k : ℕ) : ℝ)) *
              (Real.log (1 / ε) + 1) := hspec
        _ ≤ 92160004 * Real.sqrt ((m : ℝ) / k) * (8 * L) := by gcongr
    · simp only [ValueAlg.queries_pure, Nat.cast_zero]; positivity
  have hsup : ((univ.sup fun d' : Fin M =>
      (if h3k : 3 * k ≤ m - (d'.1 + 1) then
        (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
          (show 0 < m - (d'.1 + 1) by omega)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
      else ValueAlg.pure true).queries : ℕ) : ℝ) ≤
      92160004 * Real.sqrt ((m : ℝ) / k) * (8 * L) := by
    have hne : (univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨d₀, _, hd₀⟩ := Finset.exists_mem_eq_sup univ hne fun d' : Fin M =>
      (if h3k : 3 * k ≤ m - (d'.1 + 1) then
        (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
          (show 0 < m - (d'.1 + 1) by omega)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
      else ValueAlg.pure true).queries
    rw [hd₀]; exact hinner_q d₀
  have hnat : (detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).queries ≤
      searchReps δ * (2 * searchAmpBound M) *
        (univ.sup fun d' : Fin M =>
          (if h3k : 3 * k ≤ m - (d'.1 + 1) then
            (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
              (show 0 < m - (d'.1 + 1) by omega)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
              (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
              ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
          else ValueAlg.pure true).queries) :=
    queries_detectCaseAlg_nat hk2 hkm δ
  have hcast : ((detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).queries : ℝ) ≤
      (searchReps δ : ℝ) * (2 * (searchAmpBound M : ℝ)) *
        ((univ.sup fun d' : Fin M =>
          (if h3k : 3 * k ≤ m - (d'.1 + 1) then
            (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
              (show 0 < m - (d'.1 + 1) by omega)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
              (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
              ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
          else ValueAlg.pure true).queries : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : (searchReps δ : ℝ) ≤ 5 * L := by
    have hlog : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    linarith [searchReps_le_real hδ0 hδ1]
  have h2 : 2 * (searchAmpBound M : ℝ) ≤ 20 * Real.sqrt k := by
    have hs : Real.sqrt M ≤ Real.sqrt k :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show M ≤ k by omega))
    linarith [searchAmpBound_le_real hM]
  have hmul : Real.sqrt k * Real.sqrt ((m : ℝ) / k) = Real.sqrt m := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [mul_div_cancel₀ _ hk0]
  have hprod :
      ((detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).queries : ℝ) ≤
        (5 * L) * (20 * Real.sqrt k) * (92160004 * Real.sqrt ((m : ℝ) / k) * (8 * L)) :=
    hcast.trans (by gcongr)
  have hsimp : (5 * L) * (20 * Real.sqrt k) * (92160004 * Real.sqrt ((m : ℝ) / k) * (8 * L)) =
      73728003200 * Real.sqrt m * L ^ 2 := by
    linear_combination 73728003200 * L ^ 2 * hmul
  have hnn : 0 ≤ Real.sqrt m * L ^ 2 := by positivity
  linarith

theorem queries_caseOneIntervalAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {base len : ℕ} (hlen : 0 < len) (hlenk : len ≤ k) (hbound : base + (len - 1) + m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).queries : ℝ) ≤
      2 * 10 ^ 11 * Real.sqrt m * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set ε := innerErrBudget len δ
  have hε0 : 0 < ε := innerErrBudget_pos len hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter len hδ1
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hq_bind :
      (caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).queries ≤
        searchReps δ * (2 * searchAmpBound len) *
          (univ.sup fun j : Fin len =>
            ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
              (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
              (fun t : Fin m => Sum.inr t)
              (fun _ d₁ d₂ => mismatchBool d₁ d₂)
              ((k : ℝ) / 4) (by positivity) ε).map (!·)).queries) +
        searchReps (2 * (δ / 2)) * (4 * max 10 (4 * (Nat.sqrt m + 2))) :=
    queries_caseOneIntervalAlg_nat hk2 hkm base len hlen hbound δ
  have hinner_sup :
      ((univ.sup fun j : Fin len =>
        ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
          (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
          (fun t : Fin m => Sum.inr t)
          (fun _ d₁ d₂ => mismatchBool d₁ d₂)
          ((k : ℝ) / 4) (by positivity) ε).map (!·)).queries : ℕ) : ℝ) ≤
        92160004 * (2 * Real.sqrt ((m : ℝ) / k)) * (8 * L) := by
    have hne : (univ : Finset (Fin len)).Nonempty := ⟨⟨0, hlen⟩, mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup univ hne fun j : Fin len =>
      ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t)
        (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        ((k : ℝ) / 4) (by positivity) ε).map (!·)).queries
    rw [hj₀, ValueAlg.queries_map]
    have hspec := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
      (show 0 < m by omega)
      (fun t : Fin m => Sum.inl ⟨base + j₀.1 + t.1, by omega⟩)
      (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
      (β := (k : ℝ) / 4) (by positivity)
      (by
        have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
        linarith) hε0 (by linarith)).1
    have hsq : Real.sqrt ((m : ℝ) / ((k : ℝ) / 4)) = 2 * Real.sqrt ((m : ℝ) / k) := by
      rw [show (m : ℝ) / ((k : ℝ) / 4) = 4 * ((m : ℝ) / k) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hlog : Real.log (1 / ε) + 1 ≤ 8 * L := by
      have hlen_le : Real.log ((len : ℝ) / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast (show len ≤ n + 1 by omega)) hδ0.le)
      linarith [innerErrBudget_log_le hlen hδ0 hδ1]
    rw [hsq] at hspec
    exact hspec.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have h1 : (searchReps δ : ℝ) ≤ 5 * L := by
    have hlog : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    linarith [searchReps_le_real hδ0 hδ1]
  have h2 : 2 * (searchAmpBound len : ℝ) ≤ 20 * Real.sqrt k := by
    have hs : Real.sqrt len ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hlenk)
    linarith [searchAmpBound_le_real hlen]
  have hmul : Real.sqrt k * Real.sqrt ((m : ℝ) / k) = Real.sqrt m := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [mul_div_cancel₀ _ hk0]
  have hver : (searchReps (2 * (δ / 2)) : ℝ) *
      (4 * ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ)) ≤ 400 * Real.sqrt m * L := by
    rw [show 2 * (δ / 2) = δ by ring]
    have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]; exact_mod_cast (show 1 ≤ m by omega)
    have hsq : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
    have hmax : ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ) =
        max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)) := by push_cast; rfl
    rw [hmax]
    have h4 : 4 * max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)) ≤ 80 * Real.sqrt m := by
      have hmax_le : max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)) ≤ 20 * Real.sqrt m :=
        max_le (by linarith) (by linarith)
      linarith
    calc (searchReps δ : ℝ) * (4 * max (10 : ℝ) (4 * ((Nat.sqrt m : ℝ) + 2)))
        ≤ (5 * L) * (80 * Real.sqrt m) := mul_le_mul h1 h4 (by positivity) (by positivity)
      _ = 400 * Real.sqrt m * L := by ring
  have hcast : ((caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).queries : ℝ) ≤
      (searchReps δ : ℝ) * (2 * (searchAmpBound len : ℝ)) *
        ((univ.sup fun j : Fin len =>
          ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
            (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
            (fun t : Fin m => Sum.inr t)
            (fun _ d₁ d₂ => mismatchBool d₁ d₂)
            ((k : ℝ) / 4) (by positivity) ε).map (!·)).queries : ℕ) : ℝ) +
      (searchReps (2 * (δ / 2)) : ℝ) * (4 * ((max 10 (4 * (Nat.sqrt m + 2)) : ℕ) : ℝ)) := by
    exact_mod_cast hq_bind
  have hpart1 :
      (searchReps δ : ℝ) * (2 * (searchAmpBound len : ℝ)) *
        ((univ.sup fun j : Fin len =>
          ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
            (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
            (fun t : Fin m => Sum.inr t)
            (fun _ d₁ d₂ => mismatchBool d₁ d₂)
            ((k : ℝ) / 4) (by positivity) ε).map (!·)).queries : ℕ) : ℝ) ≤
        147456006400 * Real.sqrt m * L ^ 2 := by
    have hle := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hinner_sup
      (Nat.cast_nonneg _) (by positivity)
    have heq : (5 * L) * (20 * Real.sqrt k) * (92160004 * (2 * Real.sqrt ((m : ℝ) / k)) * (8 * L)) =
        147456006400 * Real.sqrt m * L ^ 2 := by
      linear_combination 147456006400 * L ^ 2 * hmul
    linarith
  have hL_le : Real.sqrt m * L ≤ Real.sqrt m * L ^ 2 := by nlinarith [Real.sqrt_nonneg m]
  linarith

theorem queries_caseOneAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n) (hnm : n < 2 * m)
    (hsqrt_m : Real.sqrt m ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((caseOneAlg (Alph := Alph) hk2 hkm hmn δ).queries : ℝ) ≤
      4 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 3 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set numInt := (n - m) / k + 1
  have hnumInt : 1 ≤ numInt := Nat.succ_pos _
  set ε := innerErrBudget numInt δ
  have hε0 : 0 < ε := innerErrBudget_pos numInt hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter numInt hδ1
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hL2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log ((n + 1 : ℝ) / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    linarith
  have hnumInt_le : (numInt : ℝ) ≤ 2 * ((m : ℝ) / k) := by
    have hdiv : (((n - m) / k : ℕ) : ℝ) ≤ (m : ℝ) / k := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.div_mul_le_self (n - m) k).trans (by omega : n - m ≤ m)
    have h1_le : (1 : ℝ) ≤ (m : ℝ) / k := by
      rw [one_le_div (by positivity)]; exact_mod_cast hkm.le
    dsimp only [numInt]; push_cast; linarith
  have hL_in : Real.log ((n + 1 : ℝ) / ε) + 2 ≤ 9 * L :=
    innerErrBudget_full_log_le hnumInt
      (Nat.add_le_add_right ((Nat.div_le_self (n - m) k).trans (Nat.sub_le n m)) 1) hδ0 hδ1
  have hnat : (caseOneAlg (Alph := Alph) hk2 hkm hmn δ).queries ≤
      searchReps δ * (2 * searchAmpBound numInt) *
        (univ.sup fun r : Fin numInt =>
          (caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (r.1 * k)
            (min k (n - m + 1 - r.1 * k)) (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega)
            (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega) ε).queries) :=
    queries_caseOneAlg_nat hk2 hkm hmn δ
  have hsup : ((univ.sup fun r : Fin numInt =>
      (caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (r.1 * k)
        (min k (n - m + 1 - r.1 * k)) (by
          have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
            (Nat.div_mul_le_self (n - m) k)
          omega)
        (by
          have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
            (Nat.div_mul_le_self (n - m) k)
          omega) ε).queries : ℕ) : ℝ) ≤
      2 * 10 ^ 11 * Real.sqrt m * (9 * L) ^ 2 := by
    have hne : (univ : Finset (Fin numInt)).Nonempty := ⟨⟨0, hnumInt⟩, mem_univ _⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup univ hne fun r : Fin numInt =>
      (caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (r.1 * k)
        (min k (n - m + 1 - r.1 * k)) (by
          have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
            (Nat.div_mul_le_self (n - m) k)
          omega)
        (by
          have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
            (Nat.div_mul_le_self (n - m) k)
          omega) ε).queries
    rw [hr₀]
    have hq := queries_caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (base := r₀.1 * k)
      (len := min k (n - m + 1 - r₀.1 * k)) (by
        have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r₀.2)).trans
          (Nat.div_mul_le_self (n - m) k)
        omega) (min_le_left _ _) (by
        have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r₀.2)).trans
          (Nat.div_mul_le_self (n - m) k)
        omega) hε0 (by linarith)
    have hL_nn : 0 ≤ Real.log ((n + 1 : ℝ) / ε) + 2 := by
      have : 0 ≤ Real.log ((n + 1 : ℝ) / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      linarith
    exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nn hL_in 2) (by positivity))
  have h1 : (searchReps δ : ℝ) ≤ 5 * L := by
    have hlog : Real.log (1 / δ) ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    linarith [searchReps_le_real hδ0 hδ1]
  have h2 : 2 * (searchAmpBound numInt : ℝ) ≤ 40 * Real.sqrt ((m : ℝ) / k) := by
    have hs : Real.sqrt numInt ≤ 2 * Real.sqrt ((m : ℝ) / k) := by
      calc Real.sqrt numInt ≤ Real.sqrt (2 * ((m : ℝ) / k)) := Real.sqrt_le_sqrt hnumInt_le
        _ ≤ Real.sqrt (4 * ((m : ℝ) / k)) :=
            Real.sqrt_le_sqrt (by
              have hmk : 0 ≤ (m : ℝ) / k := by positivity
              linarith)
        _ = 2 * Real.sqrt ((m : ℝ) / k) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [searchAmpBound_le_real hnumInt]
  have hkey : Real.sqrt ((m : ℝ) / k) * Real.sqrt m ≤ Real.sqrt ((m : ℝ) * k) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hmk : (m : ℝ) ≤ (k : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg m) hsqrt_m 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at this
    nlinarith
  have hcast : ((caseOneAlg (Alph := Alph) hk2 hkm hmn δ).queries : ℝ) ≤
      (searchReps δ : ℝ) * (2 * (searchAmpBound numInt : ℝ)) *
        ((univ.sup fun r : Fin numInt =>
          (caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (r.1 * k)
            (min k (n - m + 1 - r.1 * k)) (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega)
            (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega) ε).queries : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hprod : ((caseOneAlg (Alph := Alph) hk2 hkm hmn δ).queries : ℝ) ≤
      (5 * L) * (40 * Real.sqrt ((m : ℝ) / k)) * (2 * 10 ^ 11 * Real.sqrt m * (9 * L) ^ 2) :=
    hcast.trans (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hsup
      (Nat.cast_nonneg _) (by positivity))
  have hsimp :
      (5 * L) * (40 * Real.sqrt ((m : ℝ) / k)) * (2 * 10 ^ 11 * Real.sqrt m * (9 * L) ^ 2) =
        3240000 * 10 ^ 9 * (Real.sqrt ((m : ℝ) / k) * Real.sqrt m) * L ^ 3 := by ring
  have hfin : 3240000 * 10 ^ 9 * (Real.sqrt ((m : ℝ) / k) * Real.sqrt m) * L ^ 3 ≤
      4 * 10 ^ 15 * Real.sqrt ((m : ℝ) * k) * L ^ 3 := by
    have h1' : 3240000 * 10 ^ 9 * (Real.sqrt ((m : ℝ) / k) * Real.sqrt m) * L ^ 3 ≤
        3240000 * 10 ^ 9 * Real.sqrt ((m : ℝ) * k) * L ^ 3 := by gcongr
    have hnn : 0 ≤ Real.sqrt ((m : ℝ) * k) * L ^ 3 := by positivity
    linarith
  linarith

private theorem log_d4_le (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (2 : ℝ) ≤ Real.log ((n + 1 : ℝ) / δ) + 2 ∧
    Real.log ((n + 1 : ℝ) / (δ / 4)) + 2 ≤ 2 * (Real.log ((n + 1 : ℝ) / δ) + 2) := by
  have hlog_nn : 0 ≤ Real.log ((n + 1 : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hsplit : Real.log ((n + 1 : ℝ) / (δ / 4)) = Real.log 4 + Real.log ((n + 1 : ℝ) / δ) := by
    rw [show (n + 1 : ℝ) / (δ / 4) = 4 * ((n + 1 : ℝ) / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog4 : Real.log 4 ≤ 2 := log_le_of_le_two_pow (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private theorem queries_caseTwo_listFirst_le {n m k M : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hmn : m ≤ n) (hk2 : 2 ≤ k) (hkm : k < m) (hM : 0 < M) (hMm : M ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (idx₁ idx₂ : Fin M → Fin n ⊕ Fin m) :
    ((listFirstMarked2 (enc := alphEnc Alph) hM idx₁ idx₂
      (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (8 * k + 1) (by omega) (δ / 4)).queries : ℝ) ≤
      2 * 10 ^ 12 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  set L_lim := 8 * k + 1
  have hL_lim : 0 < L_lim := by omega
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  obtain ⟨hL2, hL_d4⟩ := log_d4_le n hδ0 hδ1
  have hq := queries_listFirstMarked2 (enc := alphEnc Alph) hM idx₁ idx₂
    (fun _ d₁ d₂ => shiftPairBool d₁ d₂) hL_lim (show 0 < δ / 4 by positivity) (by linarith)
  have hclog : (Nat.clog 2 (M + 1) + 1 : ℝ) ≤ 3 * L := by
    have h1 := clog_le_real hM
    have hMn : (M : ℝ) ≤ n + 1 := by exact_mod_cast (show M ≤ n + 1 by omega)
    have hlogM : Real.log M ≤ Real.log ((n + 1 : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ0]; nlinarith)
    linarith
  have hlog_step :
      Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)) + 1 ≤ 4 * L := by
    have hc_le : ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
    have hL_le_arg : 4 * L ≤ 4 * ((n + 1 : ℝ) / δ) + 8 := by
      have : Real.log ((n + 1 : ℝ) / δ) ≤ (n + 1 : ℝ) / δ := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < (n + 1 : ℝ) / δ by positivity)]
      linarith
    have harg_le : 2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4) ≤
        64 * (((n + 1 : ℝ) / δ) ^ 2) := by
      have hgt : (1 : ℝ) ≤ (n + 1 : ℝ) / δ := by rw [one_le_div hδ0]; linarith
      calc 2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)
          ≤ 8 * (4 * ((n + 1 : ℝ) / δ) + 8) / δ := by
            rw [show 2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4) =
              8 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / δ by ring]
            exact div_le_div_of_nonneg_right (by linarith) hδ0.le
        _ ≤ 8 * (12 * ((n + 1 : ℝ) / δ)) / δ := by
            exact div_le_div_of_nonneg_right (by nlinarith) hδ0.le
        _ = 96 * ((n + 1 : ℝ) / δ ^ 2) := by ring
        _ ≤ 64 * (((n + 1 : ℝ) / δ) ^ 2) := by
            have h2n : (2 : ℝ) ≤ n + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
            rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
            have hnum : 96 * (n + 1 : ℝ) ≤ 64 * (n + 1 : ℝ) ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_right hnum (sq_nonneg δ)
    have hlog64 : Real.log 64 ≤ 6 := log_le_of_le_two_pow (by norm_num) (by norm_num)
    calc Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)) + 1
        ≤ Real.log (64 * (((n + 1 : ℝ) / δ) ^ 2)) + 1 := by
          linarith [Real.log_le_log (by positivity) harg_le]
      _ = Real.log 64 + 2 * Real.log ((n + 1 : ℝ) / δ) + 1 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 4 * L := by linarith
  have hsqrt_div : Real.sqrt ((M : ℝ) / L_lim) ≤ Real.sqrt ((m : ℝ) * k) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    have hMm' : (M : ℝ) ≤ m := by exact_mod_cast hMm
    have h1 : (1 : ℝ) ≤ (k : ℝ) * L_lim := by
      exact_mod_cast Nat.mul_pos (show 0 < k by omega) hL_lim
    nlinarith
  have hsqrt_2L : Real.sqrt ((M : ℝ) * (2 * L_lim)) ≤ 5 * Real.sqrt ((m : ℝ) * k) := by
    calc Real.sqrt ((M : ℝ) * (2 * L_lim))
        ≤ Real.sqrt (25 * ((m : ℝ) * k)) := by
          refine Real.sqrt_le_sqrt ?_
          have hMm' : (M : ℝ) ≤ m := by exact_mod_cast hMm
          have h2L : (2 * L_lim : ℝ) ≤ 25 * k := by
            exact_mod_cast (show 2 * L_lim ≤ 25 * k by omega)
          nlinarith
      _ = 5 * Real.sqrt ((m : ℝ) * k) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hL_le_sqrt : (L_lim : ℝ) ≤ 9 * Real.sqrt ((m : ℝ) * k) := by
    have hk_sq : (k : ℝ) ≤ Real.sqrt ((m : ℝ) * k) := by
      rw [Real.le_sqrt (Nat.cast_nonneg k) (by positivity), sq]
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
      nlinarith
    have hL9 : (L_lim : ℝ) ≤ 9 * k := by exact_mod_cast (show L_lim ≤ 9 * k by omega)
    linarith
  have hreps1 : (listStageReps (2 * L_lim) (δ / 4 / 2) : ℝ) ≤ 60 * L := by
    have h1 := listStageReps_le_real (K := 2 * L_lim) (N := n) (δ := δ / 4 / 2)
      (by omega) (by omega) (by positivity) (by linarith)
    have hsplit : Real.log ((n + 1 : ℝ) / (δ / 4 / 2)) =
        Real.log 8 + Real.log ((n + 1 : ℝ) / δ) := by
      rw [show (n + 1 : ℝ) / (δ / 4 / 2) = 8 * ((n + 1 : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 := log_le_of_le_two_pow (by norm_num) (by norm_num)
    linarith
  have hreps2 : (listStageReps M (δ / 4) : ℝ) ≤ 40 * L := by
    have h1 := listStageReps_le_real (K := M) (N := n) (δ := δ / 4)
      (by omega) (by omega) (by positivity) (by linarith)
    linarith
  have ht1 : (Nat.clog 2 (M + 1) + 1 : ℝ) * 92160004 * Real.sqrt ((M : ℝ) / L_lim) *
      (Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)) + 1) ≤
      (3 * L) * 92160004 * Real.sqrt ((m : ℝ) * k) * (4 * L) := by
    have hlog_nn : 0 ≤ Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)) + 1 := by
      have : 0 ≤ Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / (δ / 4)) := by
        refine Real.log_nonneg ?_; rw [one_le_div (by positivity)]
        have : (2 : ℝ) ≤ ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ _ by omega)
        linarith
      linarith
    gcongr
  have ht2 : 4 * (listStageReps (2 * L_lim) (δ / 4 / 2) : ℝ) *
      (20 * (L_lim : ℝ) + 8 * Real.sqrt ((M : ℝ) * (2 * L_lim))) ≤
      4 * (60 * L) * (220 * Real.sqrt ((m : ℝ) * k)) := by
    have hsum : 20 * (L_lim : ℝ) + 8 * Real.sqrt ((M : ℝ) * (2 * L_lim)) ≤
        220 * Real.sqrt ((m : ℝ) * k) := by linarith
    exact mul_le_mul (by linarith) hsum (by positivity) (by positivity)
  have ht3 : 4 * (listStageReps M (δ / 4) : ℝ) *
      (18 * Real.sqrt ((M : ℝ) * (2 * L_lim))) ≤
      4 * (40 * L) * (90 * Real.sqrt ((m : ℝ) * k)) := by
    have hsum : 18 * Real.sqrt ((M : ℝ) * (2 * L_lim)) ≤ 90 * Real.sqrt ((m : ℝ) * k) := by
      linarith
    exact mul_le_mul (by linarith) hsum (by positivity) (by positivity)
  have hnn : 0 ≤ Real.sqrt ((m : ℝ) * k) * L ^ 2 := by positivity
  have hLle : Real.sqrt ((m : ℝ) * k) * L ≤ Real.sqrt ((m : ℝ) * k) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
  exact hq.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans (by linarith))

private theorem queries_caseTwo_stepB_le {n m k d : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hmn : m ≤ n) (hk2 : 2 ≤ k) (hkm : k < m) (hdk : d < k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((listAllMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (by omega : 0 < m - d)
      (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
      (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
      (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)).queries : ℝ) ≤
      10 ^ 6 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  obtain ⟨hL2, hL_d4⟩ := log_d4_le n hδ0 hδ1
  have hq := queries_listAllMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
    (by omega : 0 < m - d)
    (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
    (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
    (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)
  have hreps := listStageReps_le_real (K := 6 * k) (N := n) (δ := δ / 4)
    (by omega) (by omega) (by positivity) (by linarith)
  have hk_le : (k : ℝ) ≤ Real.sqrt ((m : ℝ) * k) := by
    rw [Real.le_sqrt (Nat.cast_nonneg k) (by positivity), sq]
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
    nlinarith
  have hsq : Real.sqrt (((m - d : ℕ) : ℝ) * ((6 * k : ℕ) : ℝ)) ≤ 3 * Real.sqrt ((m : ℝ) * k) := by
    calc Real.sqrt (((m - d : ℕ) : ℝ) * ((6 * k : ℕ) : ℝ))
        ≤ Real.sqrt (9 * ((m : ℝ) * k)) := by
          refine Real.sqrt_le_sqrt ?_
          have h1 : ((m - d : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m d
          push_cast; nlinarith
      _ = 3 * Real.sqrt ((m : ℝ) * k) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h6k : ((6 * k : ℕ) : ℝ) = 6 * k := by push_cast; rfl
  have hsum : 10 * ((6 * k : ℕ) : ℝ) + 8 * Real.sqrt (((m - d : ℕ) : ℝ) * ((6 * k : ℕ) : ℝ)) ≤
      84 * Real.sqrt ((m : ℝ) * k) := by linarith
  have hprod : 4 * (listStageReps (6 * k) (δ / 4) : ℝ) *
      (10 * ((6 * k : ℕ) : ℝ) + 8 * Real.sqrt (((m - d : ℕ) : ℝ) * ((6 * k : ℕ) : ℝ))) ≤
      4 * (40 * L) * (84 * Real.sqrt ((m : ℝ) * k)) :=
    mul_le_mul (by linarith) hsum (by positivity) (by positivity)
  have hLle : Real.sqrt ((m : ℝ) * k) * L ≤ Real.sqrt ((m : ℝ) * k) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
  exact hq.trans (hprod.trans (by linarith))

private theorem queries_caseTwo_step4_le {n m k : ℕ} (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((searchReps (δ / 4) * (2 * searchAmpBound (n - m + 1)) *
      (searchReps (2 * innerErrBudget (n - m + 1) (δ / 4)) *
        (4 * max 10 (4 * (Nat.sqrt (100 * k) + 2)))) : ℕ) : ℝ) ≤
      10 ^ 8 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  set Mpos := n - m + 1
  have hMpos : 1 ≤ Mpos := Nat.succ_pos _
  set ε_in := innerErrBudget Mpos (δ / 4)
  have hε0 : 0 < ε_in := innerErrBudget_pos Mpos (by positivity)
  have hε1 : ε_in < 1 / 4 := innerErrBudget_lt_quarter Mpos (by linarith)
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  obtain ⟨hL2, hL_d4⟩ := log_d4_le n hδ0 hδ1
  have h1 : (searchReps (δ / 4) : ℝ) ≤ 10 * L := by
    have hlog : Real.log (1 / (δ / 4)) ≤ Real.log ((n + 1 : ℝ) / (δ / 4)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
    linarith [searchReps_le_real (show 0 < δ / 4 by positivity) (by linarith)]
  have h2 : 2 * (searchAmpBound Mpos : ℝ) ≤ 20 * Real.sqrt m := by
    have hs : Real.sqrt Mpos ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show Mpos ≤ m by omega))
    linarith [searchAmpBound_le_real hMpos]
  have h3 : (searchReps (2 * ε_in) : ℝ) ≤ 80 * L := by
    have hlog : Real.log (1 / (2 * ε_in)) ≤ Real.log (1 / ε_in) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hε0]; linarith)
    have hMle : Real.log ((Mpos : ℝ) / (δ / 4)) ≤ Real.log ((n + 1 : ℝ) / (δ / 4)) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast (show Mpos ≤
          n + 1 by omega)) (by positivity))
    have hinner := innerErrBudget_log_le hMpos (show 0 < δ / 4 by positivity) (by linarith)
    linarith [searchReps_le_real (show 0 < 2 * ε_in by positivity) (by linarith)]
  have h4 : 4 * ((max 10 (4 * (Nat.sqrt (100 * k) + 2)) : ℕ) : ℝ) ≤ 200 * Real.sqrt k := by
    have hk1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]; exact_mod_cast (show 1 ≤ k by omega)
    have hsq : (Nat.sqrt (100 * k) : ℝ) ≤ 10 * Real.sqrt k := by
      calc (Nat.sqrt (100 * k) : ℝ) ≤ Real.sqrt ((100 * k : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
        _ = 10 * Real.sqrt k := by
            push_cast; rw [Real.sqrt_mul (by norm_num), show Real.sqrt 100 = 10 by
              rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hmax : ((max 10 (4 * (Nat.sqrt (100 * k) + 2)) : ℕ) : ℝ) =
        max (10 : ℝ) (4 * ((Nat.sqrt (100 * k) : ℝ) + 2)) := by push_cast; rfl
    rw [hmax]
    have hle : max (10 : ℝ) (4 * ((Nat.sqrt (100 * k) : ℝ) + 2)) ≤ 50 * Real.sqrt k :=
      max_le (by linarith) (by linarith)
    linarith
  have hcast :
      ((searchReps (δ / 4) * (2 * searchAmpBound Mpos) *
        (searchReps (2 * ε_in) * (4 * max 10 (4 * (Nat.sqrt (100 * k) + 2)))) : ℕ) : ℝ) =
      (searchReps (δ / 4) : ℝ) * (2 * (searchAmpBound Mpos : ℝ)) *
        ((searchReps (2 * ε_in) : ℝ) * (4 * ((max 10 (4 * (Nat.sqrt (100 * k) +
          2)) : ℕ) : ℝ))) := by
    push_cast; rfl
  rw [hcast]
  have hprod := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
    (mul_le_mul h3 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
  have hsimp : (10 * L) * (20 * Real.sqrt m) * ((80 * L) * (200 * Real.sqrt k)) =
      3200000 * Real.sqrt ((m : ℝ) * k) * L ^ 2 := by
    rw [Real.sqrt_mul (Nat.cast_nonneg m)]; ring
  have hnn : 0 ≤ Real.sqrt ((m : ℝ) * k) * L ^ 2 := by positivity
  linarith

theorem queries_caseTwoAlg {n m k d : ℕ} (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) (hkm : k < m) (hd1 : 1 ≤ d) (hdk : d < k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((caseTwoAlg (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ).queries : ℝ) ≤
      10 ^ 13 * Real.sqrt ((m : ℝ) * k) * (Real.log ((n + 1 : ℝ) / δ) + 2) ^ 2 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set L_lim := 8 * k + 1
  have hL_lim : 0 < L_lim := by omega
  have hmd : 0 < m - d := by omega
  set rLen := (n - d) - (m - 1)
  set Mpos := n - m + 1
  set ε_in := innerErrBudget Mpos (δ / 4)
  set L := Real.log ((n + 1 : ℝ) / δ) + 2
  have hnat : ((caseTwoAlg (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ).queries : ℝ) ≤
      ((listFirstMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L_lim hL_lim (δ / 4)).queries : ℝ) +
      ((if hr : 0 < rLen then
        listFirstMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hr
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L_lim hL_lim (δ / 4)
      else ValueAlg.pure (∅, ⟨0, Nat.succ_pos _⟩)).queries : ℝ) +
      ((listAllMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)).queries : ℝ) +
      ((searchReps (δ / 4) * (2 * searchAmpBound Mpos) *
        (searchReps (2 * ε_in) * (4 * max 10 (4 * (Nat.sqrt (100 * k) + 2)))) : ℕ) : ℝ) := by
    exact_mod_cast queries_caseTwoAlg_nat (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ
  have hqL := queries_caseTwo_listFirst_le (Alph := Alph) hmn hk2 hkm hmd (by omega) hδ0 hδ1
    (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
    (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
  have hqR : ((if hr : 0 < rLen then
      listFirstMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hr
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L_lim hL_lim (δ / 4)
    else ValueAlg.pure (∅, ⟨0, Nat.succ_pos _⟩)).queries : ℝ) ≤
      2 * 10 ^ 12 * Real.sqrt ((m : ℝ) * k) * L ^ 2 := by
    split_ifs with hr
    · exact queries_caseTwo_listFirst_le (Alph := Alph) hmn hk2 hkm hr (by omega) hδ0 hδ1 _ _
    · simp only [ValueAlg.queries_pure, Nat.cast_zero]; positivity
  have hstepB := queries_caseTwo_stepB_le (Alph := Alph) hmn hk2 hkm hdk hδ0 hδ1
  have hstep4 := queries_caseTwo_step4_le hmn hnm hk2 hδ0 hδ1
  have hnn : 0 ≤ Real.sqrt ((m : ℝ) * k) * L ^ 2 := by positivity
  exact hnat.trans
    ((add_le_add (add_le_add (add_le_add hqL hqR) hstepB) hstep4).trans (by linarith))

end ComplexityBounds

end Papers.arxiv_2507_13885
