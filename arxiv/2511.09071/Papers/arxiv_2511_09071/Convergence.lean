module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09071.Defs
public import Papers.arxiv_2511_09071.ErrorBounds
public import Papers.arxiv_2511_09071.HyperbolicCross
public import Papers.arxiv_2511_09071.LatticeFibers
public import Papers.arxiv_2511_09071.ShiftConditioning

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Fourier.Monomial

/-!
# Asymptotic Convergence Theorems for Deterministic `L_∞` and Randomized `L_2` Approximation

This module completes the main convergence analysis of Section 4:

1. **Asymptotic and dyadic helpers**: existence of the dyadic exponent `m` for `M^(1/α)`,
   explicit polynomial absorption of logarithmic powers `(log p)^a ≤ C p^η`, and thresholds
   `N₀` guaranteeing `1 < M` and `2 N^(1 - K) R_*^2 < 1`.
2. **Two-stage joint probability bound**: combines Lemma 4 (`lem_g_exist`) and Lemma 5 /
   `bound_inv_mat` to prove that random `(g, y)` simultaneously satisfy `M ≤ ρ(g)`, `R(g) ≤ R_*`,
   and `GoodShifts` with joint probability at least `δ (1 - 2 N^(1 - K) R_*^2) > 0`.
3. **Theorem 1 (`thm_det`, `\eqref{bound_Linf}`)**: worst-case `L_∞` error rate
   `e_∞^{wor} ≤ C p^(-α + 1/2 + τ)` for both random generating vectors and CBC Algorithm 2.
4. **Theorem 2 (`thm:L_2_rce`, `\eqref{bound_rand}`)**: randomized `L_2` error rate
   `e_2^{ran} ≤ C p^(-α + τ)` for both random generating vectors and CBC Algorithm 2.
5. **Non-vacuity witnesses**: explicit instantiation on `d = 2, α = 1, γ = 1` with a
   non-constant unit-norm Korobov function and concrete prime `N`.

## Source correspondence

* `Lat_Approx2.tex`:
  * Section 4.1: `theorem_worstCaseLInf_random`,
    `theorem_worstCaseLInf_cbc`.
  * Section 4.2: `theorem_randCaseL2_random`,
    `theorem_randCaseL2_cbc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory UnitAddTorus

namespace Papers.arxiv_2511_09071

/-! ### 1. Dyadic Exponent and Asymptotic Threshold Helpers -/

/-- For any `α > 0` and `M > 1`, there exists `m : ℕ` with `2^(m - 1 : ℤ) < M^(1 / α) ≤ 2^m`. -/
theorem exists_dyadic_exponent {α M : ℝ} (hα : 0 < α) (hM : 1 < M) :
    ∃ m : ℕ, (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) ∧ M ^ (1 / α) ≤ (2 : ℝ) ^ m := by
  have hMpow_gt1 : 1 < M ^ (1 / α) := Real.one_lt_rpow hM (by positivity)
  have hMpow_pos : 0 < M ^ (1 / α) := zero_lt_one.trans hMpow_gt1
  have hlog_pos : 0 < Real.logb 2 (M ^ (1 / α)) :=
    Real.logb_pos one_lt_two hMpow_gt1
  let m : ℕ := Nat.ceil (Real.logb 2 (M ^ (1 / α)))
  have hm_ge : Real.logb 2 (M ^ (1 / α)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) - 1 < Real.logb 2 (M ^ (1 / α)) := by
    have h := Nat.ceil_lt_add_one hlog_pos.le
    linarith
  refine ⟨m, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ ((m : ℝ) - 1) < M ^ (1 / α) :=
      (Real.lt_logb_iff_rpow_lt one_lt_two hMpow_pos).mp hm_lt
    simpa [← Real.rpow_intCast (2 : ℝ) (m - 1 : ℤ)] using h1
  · have h2 : M ^ (1 / α) ≤ (2 : ℝ) ^ (m : ℝ) :=
      (Real.logb_le_iff_le_rpow one_lt_two hMpow_pos).mp hm_ge
    simpa [Real.rpow_natCast] using h2

/-- Explicit logarithmic absorption: for any `a ≥ 0` and `η > 0`, there is `C > 0` such that
`(log p)^a ≤ C * p^η` for all `p ≥ 1`. -/
theorem exists_const_log_pow_le_rpow {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∃ C > 0, ∀ p : ℝ, 1 ≤ p → (Real.log p) ^ a ≤ C * p ^ η := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · refine ⟨1, zero_lt_one, fun p hp ↦ ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hp hη.le
  · refine ⟨(a / η) ^ a, Real.rpow_pos_of_pos (div_pos ha_pos hη) a, fun p hp ↦ ?_⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg hp
    have hexp : (η / a) * Real.log p ≤ Real.exp ((η / a) * Real.log p) := by
      linarith [Real.add_one_le_exp ((η / a) * Real.log p)]
    have hpow_eq : Real.exp ((η / a) * Real.log p) = p ^ (η / a) := by
      rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hpow_eq] at hexp
    have hlog_le : Real.log p ≤ (a / η) * p ^ (η / a) := by
      have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg ha_pos.le hη.le)
      have hcancel : (a / η) * ((η / a) * Real.log p) = Real.log p := by
        field_simp [ha_pos.ne', hη.ne']
      rwa [hcancel] at hmul
    calc
      (Real.log p) ^ a ≤ ((a / η) * p ^ (η / a)) ^ a :=
            Real.rpow_le_rpow hlog_nn hlog_le ha_pos.le
      _ = (a / η) ^ a * (p ^ (η / a)) ^ a :=
            Real.mul_rpow (div_nonneg ha_pos.le hη.le) (Real.rpow_nonneg hp_pos.le _)
      _ = (a / η) ^ a * p ^ η := by
            rw [← Real.rpow_mul hp_pos.le, div_mul_cancel₀ η ha_pos.ne']

/-- Threshold `N₀` ensuring `1 < chosenRadius d α γ c` whenever `N ≥ N₀` and `κ * N ≤ c`. -/
theorem exists_threshold_chosenRadius_gt_one {d : ℕ} {α κ : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : ℝ, κ * (N : ℝ) ≤ c → 1 < chosenRadius d α γ c := by
  have hα0 : 0 < α := by linarith
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).le
  have h2 : (2 : ℝ) ∈ Set.Ioc (1 / α) 2 := ⟨(div_lt_iff₀ hα0).mpr (by linarith), le_rfl⟩
  have hTpos : 0 < targetProd d α γ 2 := targetProd_pos hγ0
  refine ⟨Nat.ceil (targetProd d α γ 2 / κ) + 1, fun N hN c hc ↦ ?_⟩
  have hN_gt : targetProd d α γ 2 / κ < (N : ℝ) := by
    have h1 : (Nat.ceil (targetProd d α γ 2 / κ) : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hT_lt_c : targetProd d α γ 2 < c :=
    ((div_lt_iff₀ hκ).mp hN_gt).trans_le (by linarith)
  have hratio : 1 < c / targetProd d α γ 2 := (one_lt_div hTpos).mpr hT_lt_c
  have hc0 : 0 ≤ c := (hTpos.trans hT_lt_c).le
  exact (Real.one_lt_rpow hratio (by positivity : (0 : ℝ) < 1 / 2)).trans_le
    (rpow_div_le_chosenRadius hα hγ0 hc0 h2)

/-- Threshold `N₀ ≥ 3` ensuring `2 N^(1 - K) R_*^2 < 1` whenever `N ≥ N₀` and
`m < 1 + log₂ N` (L1069, L1205). -/
theorem exists_threshold_two_mul_rpow_lt_one {d : ℕ} {K : ℝ} (hK : 1 < K) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N m : ℕ, N₀ ≤ N → (m : ℝ) < 1 + Real.logb 2 (N : ℝ) →
      2 * (N : ℝ) ^ (1 - K) *
          ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) ^ 2 < 1 := by
  let B : ℝ := 1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)
  have h3d_nn : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hB_pos : 0 < B := by
    have hbase : 0 ≤ 1 + (d : ℝ) + (Real.log 2)⁻¹ := by positivity
    have hprod : 0 ≤ ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) :=
      mul_nonneg h3d_nn (pow_nonneg hbase _)
    dsimp only [B]
    linarith
  let η : ℝ := (K - 1) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C, hCpos, hClog⟩ :=
    exists_const_log_pow_le_rpow (a := (2 * (d - 1) : ℕ)) (Nat.cast_nonneg _) hη
  let A : ℝ := 2 * B ^ 2 * C
  have hApos : 0 < A := by positivity
  let N₀ : ℕ := max 3 (Nat.ceil ((A + 1) ^ (1 / η)) + 1)
  refine ⟨N₀, le_max_left _ _, fun N m hN hm ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hR_cast :
      ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) =
        1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
    push_cast [Nat.cast_sub h1]
    ring
  have hm_add_le : (m : ℝ) + d ≤ (1 + (d : ℝ) + (Real.log 2)⁻¹) * Real.log (N : ℝ) := by
    have hlogb : Real.logb 2 (N : ℝ) = (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
      rw [Real.logb, div_eq_inv_mul]
    have h1d : 1 + (d : ℝ) ≤ (1 + (d : ℝ)) * Real.log (N : ℝ) := by nlinarith
    linarith
  have hR_bound :
      ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) ≤ B * (Real.log (N : ℝ)) ^ (d - 1) := by
    rw [hR_cast]
    have hpow_le : ((m : ℝ) + d) ^ (d - 1) ≤
        (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm_add_le (d - 1)
    have hlog_pow1 : 1 ≤ (Real.log (N : ℝ)) ^ (d - 1) := one_le_pow₀ hlogN_gt1.le
    calc
      1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1)
          ≤ 1 + ((3 : ℝ) ^ d - 1) *
              ((1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1)) := by
            gcongr
      _ ≤ 1 * (Real.log (N : ℝ)) ^ (d - 1) +
            ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) *
              (Real.log (N : ℝ)) ^ (d - 1) := by nlinarith
      _ = B * (Real.log (N : ℝ)) ^ (d - 1) := by dsimp only [B]; ring
  have hlog_rpow : (Real.log (N : ℝ)) ^ (2 * (d - 1)) ≤ C * (N : ℝ) ^ η := by
    rw [← Real.rpow_natCast]
    exact hClog (N : ℝ) hN1
  have hN_gt : (A + 1) ^ (1 / η) < (N : ℝ) := by
    have hceil_lt : (Nat.ceil ((A + 1) ^ (1 / η)) : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hN)
    exact lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
  have hA_lt_Nη : A < (N : ℝ) ^ η := by
    have h1 : A + 1 < (N : ℝ) ^ η := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hN_gt hη
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
    linarith
  have hR_nn : (0 : ℝ) ≤ ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc
    2 * (N : ℝ) ^ (1 - K) * ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) ^ 2
        ≤ 2 * (N : ℝ) ^ (1 - K) * (B * (Real.log (N : ℝ)) ^ (d - 1)) ^ 2 := by
          gcongr
    _ = 2 * B ^ 2 * (N : ℝ) ^ (1 - K) * (Real.log (N : ℝ)) ^ (2 * (d - 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2]; ring
    _ ≤ 2 * B ^ 2 * (N : ℝ) ^ (1 - K) * (C * (N : ℝ) ^ η) := by
          gcongr
    _ = A * ((N : ℝ) ^ (1 - K) * (N : ℝ) ^ η) := by dsimp only [A]; ring
    _ = A * (N : ℝ) ^ (-η) := by
          rw [← Real.rpow_add hNpos]
          congr 2; dsimp only [η]; ring
    _ < (N : ℝ) ^ η * (N : ℝ) ^ (-η) :=
          mul_lt_mul_of_pos_right hA_lt_Nη (Real.rpow_pos_of_pos hNpos _)
    _ = 1 := by
          rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]

/-! ### 2. Two-Stage Joint Probability Bound -/

/-- Two-stage joint probability bound (L1069–1073, L1205–1209): choosing `g` uniformly from
`{1, ..., N - 1}^d` and conditional on `g` choosing `R(g) * S(g)` shifts uniformly on the torus
with `S(g) = ⌈2 K R(g) log N⌉₊`, the joint event `(M ≤ ρ(g) ∧ R(g) ≤ R_*)` and `GoodShifts`
occurs with probability at least `δ (1 - 2 N^(1 - K) R_*^2) > 0`, and in particular is
nonempty. -/
theorem two_stage_joint_prob_ge {d N m : ℕ} {α δ K : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hα : 1 / 2 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hNp : Nat.Prime N) (hN2 : 2 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 1 < K)
    (hM1 : 1 < chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ)))
    (hm_hi : (chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))) ^ (1 / α) ≤ (2 : ℝ) ^ m)
    (hsmall : 2 * (N : ℝ) ^ (1 - K) *
      ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) ^ 2 < 1) :
    let M := chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))
    let R_star := 1 + (3 ^ d - 1) * (m + d) ^ (d - 1)
    let goodG : Set (Fin d → ℤ) :=
      {g | M ≤ meritRho d α γ N g ∧ maxFiberLength d α γ N g M ≤ R_star}
    let condShiftProb : (Fin d → ℤ) → ℝ := fun g ↦
      let R_g := maxFiberLength d α γ N g M
      let S_g := Nat.ceil (2 * K * (R_g : ℝ) * Real.log (N : ℝ))
      (unifShiftsMeasure d R_g S_g).real
        {y | GoodShifts d α γ N g M le_rfl (Function.curry y)}
    0 < δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ∧
      δ ≤ (unifGenVecMeasure d N).real goodG ∧
      (∀ g ∈ goodG, 1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2 ≤ condShiftProb g) ∧
      δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ≤
        ∫ g, goodG.indicator condShiftProb g ∂(unifGenVecMeasure d N) ∧
      ∃ g ∈ genVecFinset d N, g ∈ goodG ∧
        ∃ y : Fin (maxFiberLength d α γ N g M) →
            Fin (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ))) →
            UnitAddTorus (Fin d),
          GoodShifts d α γ N g M le_rfl y := by
  intro M R_star goodG condShiftProb
  have hα0 : 0 < α := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  have hprobG : IsProbabilityMeasure (unifGenVecMeasure d N) :=
    isProbabilityMeasure_unifGenVecMeasure (by omega : 2 ≤ N)
  have hN2r : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
  have hc_pos : 0 < ((N : ℝ) - 1) * (1 - δ) := mul_pos (by linarith) (by linarith)
  have hcard_le : ((hypCross d α γ M).card : ℝ) ≤ ((N : ℝ) - 1) * (1 - δ) :=
    card_hypCross_le_of_chosenRadius hd hα hγp hc_pos.le
  have hcard_lt : (hypCross d α γ M).card < N := by
    have hlt : ((hypCross d α γ M).card : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hne : (hypCross d α γ M).Nonempty := ⟨0, zero_mem_hypCross hα0 hγp hM1⟩
  have hG_prob : δ ≤ (unifGenVecMeasure d N).real goodG :=
    measureReal_unifGenVec_fiberLength_le hd hα0 hγ hNp hN2 hδ0 hδ1 (zero_le_one.trans hM1.le)
      hm_hi hcard_le
  have h1sub_pos : 0 < 1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2 := by linarith
  have hjoint_pos : 0 < δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) :=
    mul_pos hδ0 h1sub_pos
  have hcond : ∀ g ∈ goodG,
      1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2 ≤ condShiftProb g := by
    intro g hg
    have hRg_le : (maxFiberLength d α γ N g M : ℝ) ≤ (R_star : ℝ) := by exact_mod_cast hg.2
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - K) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hterm_le : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 ≤
        2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2 := by
      gcongr
    have hbase := measureReal_goodShifts_ge (d := d) (α := α) (γ := γ) (g := g)
      hcard_lt hne hK
    linarith
  have hint_ge : δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ≤
      ∫ g, goodG.indicator condShiftProb g ∂(unifGenVecMeasure d N) := by
    set c : ℝ := 1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2
    have hmeas_goodG : MeasurableSet goodG := .of_discrete
    have hint_lo : Integrable (goodG.indicator fun _ ↦ c) (unifGenVecMeasure d N) :=
      (integrable_const c).indicator hmeas_goodG
    have hbd : ∀ g, ‖goodG.indicator condShiftProb g‖ ≤ 1 := by
      intro g
      by_cases hg : g ∈ goodG
      · rw [Set.indicator_of_mem hg, Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
        let μs := unifShiftsMeasure d (maxFiberLength d α γ N g M)
          (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ)))
        have : IsProbabilityMeasure μs := instIsProbabilityMeasureUnifShifts d _ _
        change μs.real _ ≤ 1
        rw [MeasureTheory.measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (((measure_mono (μ := μs) (Set.subset_univ _)).trans_eq
            (measure_univ (μ := μs))).trans_eq ENNReal.ofReal_one.symm)
      · rw [Set.indicator_of_notMem hg, norm_zero]; exact zero_le_one
    have hint_hi : Integrable (goodG.indicator condShiftProb) (unifGenVecMeasure d N) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable .of_discrete) 1
        (Filter.Eventually.of_forall hbd)
    have hpw : goodG.indicator (fun _ ↦ c) ≤ goodG.indicator condShiftProb := by
      intro g
      by_cases hg : g ∈ goodG
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
        exact hcond g hg
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
    have hmono := integral_mono hint_lo hint_hi hpw
    rw [integral_indicator hmeas_goodG, setIntegral_const, smul_eq_mul] at hmono
    calc
      δ * c ≤ (unifGenVecMeasure d N).real goodG * c :=
            mul_le_mul_of_nonneg_right hG_prob h1sub_pos.le
      _ ≤ ∫ g, goodG.indicator condShiftProb g ∂(unifGenVecMeasure d N) := hmono
  have hex : ∃ g ∈ genVecFinset d N, g ∈ goodG ∧
      ∃ y : Fin (maxFiberLength d α γ N g M) →
          Fin (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ))) →
          UnitAddTorus (Fin d),
        GoodShifts d α γ N g M le_rfl y := by
    have hG_pos : 0 < (unifGenVecMeasure d N).real goodG := hδ0.trans_le hG_prob
    have hG_ne0 : unifGenVecMeasure d N goodG ≠ 0 := by
      intro h0
      rw [MeasureTheory.measureReal_def, h0, ENNReal.toReal_zero] at hG_pos
      exact lt_irrefl 0 hG_pos
    have hexG : ∃ g ∈ genVecFinset d N, g ∈ goodG := by
      by_contra hnone
      push Not at hnone
      refine hG_ne0 ?_
      rw [unifGenVecMeasure_def, Measure.uniformOfFinset_apply]
      convert (ENNReal.zero_div : (0 : ℝ≥0∞) / ((genVecFinset d N).card : ℝ≥0∞) = 0)
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      ext g
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hnone g
    rcases hexG with ⟨g, hg_mem, hg_good⟩
    have hRg_le : (maxFiberLength d α γ N g M : ℝ) ≤ (R_star : ℝ) := by exact_mod_cast hg_good.2
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - K) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hlt_g : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 < 1 :=
      lt_of_le_of_lt (by gcongr) hsmall
    obtain ⟨y, hy, _⟩ := exists_goodShifts (d := d) (α := α) (γ := γ) (g := g)
      hcard_lt hne hK hlt_g
    exact ⟨g, hg_mem, hg_good, y, hy⟩
  exact ⟨hjoint_pos, hG_prob, hcond, hint_ge, hex⟩

/-! ### 3. Parametric Asymptotic Convergence Bounds (`L_∞` and `L_2`) -/

/-- Auxiliary uniform upper bound `1 + (3^d - 1)(m + d)^(d - 1) ≤ B * (log N)^(d - 1)`. -/
private theorem fiberBound_le_const_mul_log_pow {d N m : ℕ} (hN : 2 < N)
    (hm : (m : ℝ) < 1 + Real.logb 2 (N : ℝ)) :
    ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) ≤
      (1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) *
        (Real.log (N : ℝ)) ^ (d - 1) := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have h3d_nn : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hR_cast :
      ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) =
        1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
    push_cast [Nat.cast_sub h1]
    ring
  have hm_add_le : (m : ℝ) + d ≤ (1 + (d : ℝ) + (Real.log 2)⁻¹) * Real.log (N : ℝ) := by
    have hlogb : Real.logb 2 (N : ℝ) = (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
      rw [Real.logb, div_eq_inv_mul]
    have h1d : 1 + (d : ℝ) ≤ (1 + (d : ℝ)) * Real.log (N : ℝ) := by nlinarith
    linarith
  have hpow_le : ((m : ℝ) + d) ^ (d - 1) ≤
      (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm_add_le (d - 1)
  have hlog_pow1 : 1 ≤ (Real.log (N : ℝ)) ^ (d - 1) := one_le_pow₀ hlogN_gt1.le
  rw [hR_cast]
  calc
    1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1)
        ≤ 1 + ((3 : ℝ) ^ d - 1) *
            ((1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1)) := by
          gcongr
    _ ≤ 1 * (Real.log (N : ℝ)) ^ (d - 1) +
          ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) *
            (Real.log (N : ℝ)) ^ (d - 1) := by nlinarith
    _ = (1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) *
          (Real.log (N : ℝ)) ^ (d - 1) := by ring

/-- Parametric worst-case `L_∞` rate (L1169–1175) unifying both random `g` (`κ = 2(1 - δ)/3`)
and CBC `g` (`κ = 1 / 2`). -/
theorem exists_const_worstCaseLInfError_le {d : ℕ} {α κ K τ : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 / 2 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hκ : 0 < κ) (hK : 1 < K) (hτ : 0 < τ) :
    ∃ C > 0, ∀ (N m : ℕ) (c : ℝ) (g : Fin d → ℤ),
      2 < N → κ * (N : ℝ) ≤ c → c ≤ (N : ℝ) →
      let M := chosenRadius d α γ c
      let R := maxFiberLength d α γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) →
      R ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) →
      ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d α γ N g M le_rfl y →
        worstCaseLInfError (d := d) (α := α) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-α + 1 / 2 + τ) := by
  have hα0 : 0 < α := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  -- Choose `lam ∈ (1/α, 2)` with `1/lam > α - τ/2`
  let u : ℝ := (max (1 / 2) (α - τ / 2) + α) / 2
  have hu_gt_half : 1 / 2 < u := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    have h1 : 1 / 2 ≤ max (1 / 2) (α - τ / 2) := le_max_left _ _
    dsimp only [u]; linarith
  have hu_lt_α : u < α := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_gt_sub : α - τ / 2 < u := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    have h2 : α - τ / 2 ≤ max (1 / 2) (α - τ / 2) := le_max_right _ _
    dsimp only [u]; linarith
  let lam : ℝ := 1 / u
  have hlam_pos : 0 < lam := one_div_pos.mpr hu_pos
  have hlam_Ioo : lam ∈ Set.Ioo (1 / α) 2 := by
    refine ⟨?_, ?_⟩
    · exact one_div_lt_one_div_of_lt hu_pos hu_lt_α
    · rw [show lam = 1 / u from rfl, div_lt_iff₀ hu_pos]; linarith
  have hlam_Ioc : lam ∈ Set.Ioc (1 / α) 2 := ⟨hlam_Ioo.1, hlam_Ioo.2.le⟩
  have hinv_lam : 1 / lam = u := by simp [lam]
  have hβ_pos : 0 < u - 1 / 2 := by linarith
  have hη_pos : 0 < (u - α) + τ := by linarith
  -- Explicit constants independent of `N, m, c, g, y, p`
  let B : ℝ := 1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)
  have hB_pos : 0 < B := by
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 0 ≤ 1 + (d : ℝ) + (Real.log 2)⁻¹ := by positivity
    dsimp only [B]; nlinarith [pow_nonneg hbase (d - 1)]
  let T : ℝ := targetProd d α γ lam
  have hT_pos : 0 < T := targetProd_pos hγ0
  let c₁ : ℝ := (κ / T) ^ (1 / lam)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hκ hT_pos) _
  let K_tail : ℝ := Real.sqrt ((8 * (3 - lam) / (2 - lam)) * T)
  have hK_tail_pos : 0 < K_tail := by
    have h3l : 0 < 3 - lam := by linarith [hlam_Ioo.2]
    have h2l : 0 < 2 - lam := by linarith [hlam_Ioo.2]
    exact Real.sqrt_pos.mpr (by positivity)
  let a : ℝ := (2 * (d - 1) : ℕ) + ((2 * d - 1 : ℕ) : ℝ) * (u - 1 / 2)
  have ha_nn : 0 ≤ a := by positivity
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := exists_const_log_pow_le_rpow ha_nn hη_pos
  have hC_pt_pos : 0 < pointCountConst d := pointCountConst_pos d
  let C_pre : ℝ :=
    (2 * B ^ 2) * c₁ ^ (-(2 - lam) / 2) * K_tail * (pointCountConst d * K) ^ (u - 1 / 2)
  have hC_pre_pos : 0 < C_pre := by
    have hK_pos : 0 < K := zero_lt_one.trans hK
    have h1 : 0 < c₁ ^ (-(2 - lam) / 2) := Real.rpow_pos_of_pos hc₁_pos _
    have h2 : 0 < (pointCountConst d * K) ^ (u - 1 / 2) :=
      Real.rpow_pos_of_pos (mul_pos hC_pt_pos hK_pos) _
    positivity
  refine ⟨C_pre * C_log, mul_pos hC_pre_pos hC_log_pos, ?_⟩
  intro N m c g hN2 hκc hcN M R S p hM1 hm_lo hR_le y hGood
  have hNpos : 0 < N := by omega
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hMpos : 0 < M := zero_lt_one.trans hM1
  have hc0 : 0 ≤ c := (mul_pos hκ hNreal_pos).le.trans hκc
  have hR1 : 1 ≤ R := maxFiberLength_pos_of_nonempty ⟨0, zero_mem_hypCross hα0 hγp hM1⟩
  have hMN : M ≤ (N : ℝ) ^ α :=
    chosenRadius_le_rpow_of_le hα0 hγp hc0 hcN (by exact_mod_cast (by omega : 1 ≤ N))
  have hm_lt : (m : ℝ) < 1 + Real.logb 2 (N : ℝ) :=
    (m_lt_one_add_logb_two (by omega : 1 ≤ N) hα0 hMpos.le hMN hm_lo).2
  have hR_le_real : (R : ℝ) ≤ 1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
    have hcast : ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) =
        1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
      push_cast [Nat.cast_sub h1]; ring
    exact (Nat.cast_le.mpr hR_le).trans_eq hcast
  have ⟨hp_div, hNltp⟩ := div_pointCountConst_log_pow_le hd hN2 hR1 hR_le_real hm_lt hK
  have hp_gt3 : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt hN3 (by exact_mod_cast hNltp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hlogN_le_logp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hNreal_pos (by exact_mod_cast hNltp.le)
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := hlogN_gt1.trans_le hlogN_le_logp
  have hlogp_pos : 0 < Real.log (p : ℝ) := zero_lt_one.trans hlogp_gt1
  -- Lower bound `c₁ * N^(1/lam) ≤ M`
  have hM_lo : c₁ * (N : ℝ) ^ (1 / lam) ≤ M := by
    have hdiv : (κ / T) * (N : ℝ) ≤ c / T := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hκc hT_pos.le
    calc
      c₁ * (N : ℝ) ^ (1 / lam) = ((κ / T) * (N : ℝ)) ^ (1 / lam) :=
            (Real.mul_rpow (div_pos hκ hT_pos).le hNreal_pos.le).symm
      _ ≤ (c / T) ^ (1 / lam) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ ≤ M := rpow_div_le_chosenRadius hα hγ0 hc0 hlam_Ioc
  -- Upper bound on `1 + R^2`
  have hR_log : (R : ℝ) ≤ B * (Real.log (p : ℝ)) ^ (d - 1) := by
    calc
      (R : ℝ) ≤ ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hR_le
      _ ≤ B * (Real.log (N : ℝ)) ^ (d - 1) := fiberBound_le_const_mul_log_pow hN2 hm_lt
      _ ≤ B * (Real.log (p : ℝ)) ^ (d - 1) := by gcongr
  have h1R2 : 1 + (R : ℝ) ^ 2 ≤ 2 * B ^ 2 * (Real.log (p : ℝ)) ^ (2 * (d - 1)) := by
    have hRreal1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have h1leR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
    calc
      1 + (R : ℝ) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := by linarith
      _ ≤ 2 * (B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 2 := by gcongr
      _ = 2 * B ^ 2 * (Real.log (p : ℝ)) ^ (2 * (d - 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2]; ring
  -- Upper bound on `√(tail sum)` via Lemma 6
  have htail_sqrt :
      Real.sqrt (∑' k : Fin d → ℤ,
        if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) ≤
        c₁ ^ (-(2 - lam) / 2) * K_tail * (N : ℝ) ^ (-(u - 1 / 2)) := by
    have hlem6 := tsum_compl_hypCross_inv_sq_le hα hγp hM1.le hlam_Ioo
    have h2l_pos : 0 < 2 - lam := by linarith [hlam_Ioo.2]
    have h3l_pos : 0 < 3 - lam := by linarith [hlam_Ioo.2]
    have hsqrt_M : Real.sqrt (M ^ (2 - lam))⁻¹ = M ^ (-(2 - lam) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hMpos.le, ← Real.rpow_mul hMpos.le]
      congr 1; ring
    have hM_rpow : M ^ (-(2 - lam) / 2) ≤
        c₁ ^ (-(2 - lam) / 2) * (N : ℝ) ^ (-(u - 1 / 2)) := by
      have hexp_neg : -(2 - lam) / 2 < 0 := by linarith
      have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hNreal_pos _))
        hM_lo hexp_neg.le
      rw [Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hNreal_pos.le _),
        ← Real.rpow_mul hNreal_pos.le] at hle
      refine hle.trans_eq ?_
      congr 2
      rw [hinv_lam]
      have hlam_eq : lam = u⁻¹ := by simp [lam]
      rw [hlam_eq]
      field_simp [hu_pos.ne']
    calc
      Real.sqrt (∑' k : Fin d → ℤ,
          if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹)
          ≤ Real.sqrt ((M ^ (2 - lam))⁻¹ * (8 * (3 - lam) / (2 - lam)) * T) :=
            Real.sqrt_le_sqrt hlem6
      _ = Real.sqrt (M ^ (2 - lam))⁻¹ * K_tail := by
            rw [mul_assoc, Real.sqrt_mul (inv_nonneg.mpr (Real.rpow_nonneg hMpos.le _))]
      _ = M ^ (-(2 - lam) / 2) * K_tail := by rw [hsqrt_M]
      _ ≤ c₁ ^ (-(2 - lam) / 2) * (N : ℝ) ^ (-(u - 1 / 2)) * K_tail :=
            mul_le_mul_of_nonneg_right hM_rpow hK_tail_pos.le
      _ = c₁ ^ (-(2 - lam) / 2) * K_tail * (N : ℝ) ^ (-(u - 1 / 2)) := by ring
  -- Convert `N^(-(u - 1/2))` to `p` using `bound_Np`
  have hN_to_p : (N : ℝ) ^ (-(u - 1 / 2)) ≤
      (pointCountConst d * K) ^ (u - 1 / 2) *
        (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * (u - 1 / 2)) *
        (p : ℝ) ^ (-(u - 1 / 2)) := by
    have hKpos : 0 < K := zero_lt_one.trans hK
    have hden_pos : 0 < pointCountConst d * K * (Real.log (p : ℝ)) ^ (2 * d - 1) := by positivity
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hp_pos hden_pos) hp_div
      (by linarith : -(u - 1 / 2) ≤ 0)
    rw [Real.div_rpow hp_pos.le hden_pos.le, Real.rpow_neg hden_pos.le, div_inv_eq_mul,
      Real.mul_rpow (mul_pos hC_pt_pos hKpos).le (pow_nonneg hlogp_pos.le _),
      ← Real.rpow_natCast (Real.log (p : ℝ)) (2 * d - 1), ← Real.rpow_mul hlogp_pos.le] at h1
    linarith
  -- Combine all factors and absorb `(log p)^a` into `p^((u - α) + τ)`
  calc
    worstCaseLInfError (d := d) (α := α) (γ := γ) N g M le_rfl y
        ≤ (1 + (R : ℝ) ^ 2) *
            Real.sqrt (∑' k : Fin d → ℤ,
              if k ∈ hypCross d α γ M then (0 : ℝ) else (korobovSqWeight α γ k)⁻¹) :=
          worstCaseLInfError_le hNpos g M le_rfl y hGood
    _ ≤ (2 * B ^ 2 * (Real.log (p : ℝ)) ^ (2 * (d - 1))) *
          (c₁ ^ (-(2 - lam) / 2) * K_tail * (N : ℝ) ^ (-(u - 1 / 2))) :=
          mul_le_mul h1R2 htail_sqrt (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (2 * B ^ 2 * (Real.log (p : ℝ)) ^ (2 * (d - 1))) *
          (c₁ ^ (-(2 - lam) / 2) * K_tail *
            ((pointCountConst d * K) ^ (u - 1 / 2) *
              (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * (u - 1 / 2)) *
              (p : ℝ) ^ (-(u - 1 / 2)))) := by
          gcongr
    _ = C_pre * ((Real.log (p : ℝ)) ^ ((2 * (d - 1) : ℕ) : ℝ) *
          (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * (u - 1 / 2))) *
          (p : ℝ) ^ (-(u - 1 / 2)) := by
          rw [Real.rpow_natCast]; dsimp only [C_pre]; ring
    _ = C_pre * (Real.log (p : ℝ)) ^ a * (p : ℝ) ^ (-(u - 1 / 2)) := by
          rw [← Real.rpow_add hlogp_pos]
    _ ≤ C_pre * (C_log * (p : ℝ) ^ ((u - α) + τ)) * (p : ℝ) ^ (-(u - 1 / 2)) := by
          gcongr
          exact hC_log (p : ℝ) hp_ge1
    _ = (C_pre * C_log) * ((p : ℝ) ^ ((u - α) + τ) * (p : ℝ) ^ (-(u - 1 / 2))) := by ring
    _ = (C_pre * C_log) * (p : ℝ) ^ (-α + 1 / 2 + τ) := by
          rw [← Real.rpow_add hp_pos]
          congr 2; ring

/-- Parametric randomized `L_2` rate (L1290–1296) unifying both random `g` (`κ = 2(1 - δ)/3`)
and CBC `g` (`κ = 1 / 2`). -/
theorem exists_const_randCaseL2Error_le {d : ℕ} {α κ K τ : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 / 2 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hκ : 0 < κ) (hK : 1 < K) (hτ : 0 < τ) :
    ∃ C > 0, ∀ (N m : ℕ) (c : ℝ) (g : Fin d → ℤ),
      2 < N → κ * (N : ℝ) ≤ c → c ≤ (N : ℝ) →
      let M := chosenRadius d α γ c
      let R := maxFiberLength d α γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) →
      R ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) →
      ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d α γ N g M le_rfl y →
        randCaseL2Error (d := d) (α := α) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-α + τ) := by
  have hα0 : 0 < α := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  -- Choose `lam ∈ (1/α, 2)` with `1/lam > α - τ/2`
  let u : ℝ := (max (1 / 2) (α - τ / 2) + α) / 2
  have hu_gt_half : 1 / 2 < u := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    have h1 : 1 / 2 ≤ max (1 / 2) (α - τ / 2) := le_max_left _ _
    dsimp only [u]; linarith
  have hu_lt_α : u < α := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_gt_sub : α - τ / 2 < u := by
    have hmax_lt : max (1 / 2) (α - τ / 2) < α := max_lt hα (by linarith)
    have h2 : α - τ / 2 ≤ max (1 / 2) (α - τ / 2) := le_max_right _ _
    dsimp only [u]; linarith
  let lam : ℝ := 1 / u
  have hlam_pos : 0 < lam := one_div_pos.mpr hu_pos
  have hlam_Ioc : lam ∈ Set.Ioc (1 / α) 2 := by
    refine ⟨one_div_lt_one_div_of_lt hu_pos hu_lt_α, ?_⟩
    rw [show lam = 1 / u from rfl, div_le_iff₀ hu_pos]; linarith
  have hinv_lam : 1 / lam = u := by simp [lam]
  have hη_pos : 0 < (u - α) + τ := by linarith
  let B : ℝ := 1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)
  have hB_pos : 0 < B := by
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 0 ≤ 1 + (d : ℝ) + (Real.log 2)⁻¹ := by positivity
    dsimp only [B]; nlinarith [pow_nonneg hbase (d - 1)]
  let T : ℝ := targetProd d α γ lam
  have hT_pos : 0 < T := targetProd_pos hγ0
  let c₁ : ℝ := (κ / T) ^ (1 / lam)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hκ hT_pos) _
  let b : ℝ := (3 * (d - 1) : ℕ) / (2 : ℝ) + ((2 * d - 1 : ℕ) : ℝ) * u
  have hb_nn : 0 ≤ b := by positivity
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := exists_const_log_pow_le_rpow hb_nn hη_pos
  have hC_pt_pos : 0 < pointCountConst d := pointCountConst_pos d
  let C_pre : ℝ :=
    Real.sqrt 2 * B ^ ((3 : ℝ) / 2) * c₁⁻¹ * (pointCountConst d * K) ^ u
  have hC_pre_pos : 0 < C_pre := by
    have hK_pos : 0 < K := zero_lt_one.trans hK
    have h1 : 0 < B ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB_pos _
    have h2 : 0 < (pointCountConst d * K) ^ u :=
      Real.rpow_pos_of_pos (mul_pos hC_pt_pos hK_pos) _
    positivity
  refine ⟨C_pre * C_log, mul_pos hC_pre_pos hC_log_pos, ?_⟩
  intro N m c g hN2 hκc hcN M R S p hM1 hm_lo hR_le y hGood
  have hNpos : 0 < N := by omega
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hMpos : 0 < M := zero_lt_one.trans hM1
  have hc0 : 0 ≤ c := (mul_pos hκ hNreal_pos).le.trans hκc
  have hR1 : 1 ≤ R := maxFiberLength_pos_of_nonempty ⟨0, zero_mem_hypCross hα0 hγp hM1⟩
  have hMN : M ≤ (N : ℝ) ^ α :=
    chosenRadius_le_rpow_of_le hα0 hγp hc0 hcN (by exact_mod_cast (by omega : 1 ≤ N))
  have hm_lt : (m : ℝ) < 1 + Real.logb 2 (N : ℝ) :=
    (m_lt_one_add_logb_two (by omega : 1 ≤ N) hα0 hMpos.le hMN hm_lo).2
  have hR_le_real : (R : ℝ) ≤ 1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
    have hcast : ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) =
        1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := by
      push_cast [Nat.cast_sub h1]; ring
    exact (Nat.cast_le.mpr hR_le).trans_eq hcast
  have ⟨hp_div, hNltp⟩ := div_pointCountConst_log_pow_le hd hN2 hR1 hR_le_real hm_lt hK
  have hp_gt3 : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt hN3 (by exact_mod_cast hNltp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hlogN_le_logp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hNreal_pos (by exact_mod_cast hNltp.le)
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := hlogN_gt1.trans_le hlogN_le_logp
  have hlogp_pos : 0 < Real.log (p : ℝ) := zero_lt_one.trans hlogp_gt1
  -- Lower bound `c₁ * N^u ≤ M`, hence `M⁻¹ ≤ c₁⁻¹ * N^(-u)`
  have hM_lo : c₁ * (N : ℝ) ^ u ≤ M := by
    rw [← hinv_lam]
    have hdiv : (κ / T) * (N : ℝ) ≤ c / T := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hκc hT_pos.le
    calc
      c₁ * (N : ℝ) ^ (1 / lam) = ((κ / T) * (N : ℝ)) ^ (1 / lam) :=
            (Real.mul_rpow (div_pos hκ hT_pos).le hNreal_pos.le).symm
      _ ≤ (c / T) ^ (1 / lam) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ ≤ M := rpow_div_le_chosenRadius hα hγ0 hc0 hlam_Ioc
  have hM_inv : M⁻¹ ≤ c₁⁻¹ * (N : ℝ) ^ (-u) := by
    rw [Real.rpow_neg hNreal_pos.le, ← mul_inv]
    exact inv_anti₀ (mul_pos hc₁_pos (Real.rpow_pos_of_pos hNreal_pos _)) hM_lo
  -- Upper bound on `√(1 + R^3)`
  have hR_log : (R : ℝ) ≤ B * (Real.log (p : ℝ)) ^ (d - 1) := by
    calc
      (R : ℝ) ≤ ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hR_le
      _ ≤ B * (Real.log (N : ℝ)) ^ (d - 1) := fiberBound_le_const_mul_log_pow hN2 hm_lt
      _ ≤ B * (Real.log (p : ℝ)) ^ (d - 1) := by gcongr
  have hsqrt_R3 : Real.sqrt (1 + (R : ℝ) ^ 3) ≤
      Real.sqrt 2 * B ^ ((3 : ℝ) / 2) * (Real.log (p : ℝ)) ^ (((3 * (d - 1) : ℕ) : ℝ) / 2) := by
    have hRreal1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have h1leR3 : (1 : ℝ) ≤ (R : ℝ) ^ 3 := one_le_pow₀ hRreal1
    have hR_pow3 : (1 + (R : ℝ) ^ 3) ≤ 2 * (B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 3 := by
      calc
        1 + (R : ℝ) ^ 3 ≤ 2 * (R : ℝ) ^ 3 := by linarith
        _ ≤ 2 * (B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 3 := by gcongr
    calc
      Real.sqrt (1 + (R : ℝ) ^ 3)
          ≤ Real.sqrt (2 * (B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 3) :=
            Real.sqrt_le_sqrt hR_pow3
      _ = Real.sqrt 2 * Real.sqrt ((B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 3) :=
            Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * (B * (Real.log (p : ℝ)) ^ (d - 1)) ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow ((B * (Real.log (p : ℝ)) ^ (d - 1)) ^ 3),
              ← Real.rpow_natCast (B * (Real.log (p : ℝ)) ^ (d - 1)) 3,
              ← Real.rpow_mul (mul_nonneg hB_pos.le (pow_nonneg hlogp_pos.le _))]
            norm_num
      _ = Real.sqrt 2 * B ^ ((3 : ℝ) / 2) *
            (Real.log (p : ℝ)) ^ (((3 * (d - 1) : ℕ) : ℝ) / 2) := by
            rw [Real.mul_rpow hB_pos.le (pow_nonneg hlogp_pos.le _),
              ← Real.rpow_natCast (Real.log (p : ℝ)) (d - 1), ← Real.rpow_mul hlogp_pos.le,
              mul_assoc]
            congr 3
            push_cast; ring
  -- Convert `N^(-u)` to `p` using `bound_Np`
  have hN_to_p : (N : ℝ) ^ (-u) ≤
      (pointCountConst d * K) ^ u *
        (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * u) *
        (p : ℝ) ^ (-u) := by
    have hKpos : 0 < K := zero_lt_one.trans hK
    have hden_pos : 0 < pointCountConst d * K * (Real.log (p : ℝ)) ^ (2 * d - 1) := by positivity
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hp_pos hden_pos) hp_div (by linarith : -u ≤ 0)
    rw [Real.div_rpow hp_pos.le hden_pos.le, Real.rpow_neg hden_pos.le, div_inv_eq_mul,
      Real.mul_rpow (mul_pos hC_pt_pos hKpos).le (pow_nonneg hlogp_pos.le _),
      ← Real.rpow_natCast (Real.log (p : ℝ)) (2 * d - 1), ← Real.rpow_mul hlogp_pos.le] at h1
    linarith
  calc
    randCaseL2Error (d := d) (α := α) (γ := γ) N g M le_rfl y
        ≤ Real.sqrt (1 + (R : ℝ) ^ 3) / M :=
          randCaseL2Error_le hα0 hγp hNpos g hMpos le_rfl y hGood
    _ = Real.sqrt (1 + (R : ℝ) ^ 3) * M⁻¹ := div_eq_mul_inv _ _
    _ ≤ (Real.sqrt 2 * B ^ ((3 : ℝ) / 2) *
          (Real.log (p : ℝ)) ^ (((3 * (d - 1) : ℕ) : ℝ) / 2)) * (c₁⁻¹ * (N : ℝ) ^ (-u)) :=
          mul_le_mul hsqrt_R3 hM_inv (inv_nonneg.mpr hMpos.le) (by positivity)
    _ ≤ (Real.sqrt 2 * B ^ ((3 : ℝ) / 2) *
          (Real.log (p : ℝ)) ^ (((3 * (d - 1) : ℕ) : ℝ) / 2)) *
          (c₁⁻¹ * ((pointCountConst d * K) ^ u *
            (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * u) * (p : ℝ) ^ (-u))) := by
          gcongr
    _ = C_pre * ((Real.log (p : ℝ)) ^ (((3 * (d - 1) : ℕ) : ℝ) / 2) *
          (Real.log (p : ℝ)) ^ (((2 * d - 1 : ℕ) : ℝ) * u)) * (p : ℝ) ^ (-u) := by
          dsimp only [C_pre]; ring
    _ = C_pre * (Real.log (p : ℝ)) ^ b * (p : ℝ) ^ (-u) := by
          rw [← Real.rpow_add hlogp_pos]
    _ ≤ C_pre * (C_log * (p : ℝ) ^ ((u - α) + τ)) * (p : ℝ) ^ (-u) := by
          gcongr
          exact hC_log (p : ℝ) hp_ge1
    _ = (C_pre * C_log) * ((p : ℝ) ^ ((u - α) + τ) * (p : ℝ) ^ (-u)) := by ring
    _ = (C_pre * C_log) * (p : ℝ) ^ (-α + τ) := by
          rw [← Real.rpow_add hp_pos]
          congr 2; ring

/-! ### 4. Main Theorems 1 and 2 (`thm_det` and `thm:L_2_rce`) -/

/-- **Theorem 1 (`thm_det`, random generating vector, L1060–1077)**:
For `d ≥ 1`, `α > 1/2`, `0 < γ_j ≤ 1`, `δ ∈ (0, 1)`, and `K > 1`:
1. There exists `N₀ ≥ 3` such that for every prime `N ≥ N₀`, setting
   `M = chosenRadius d α γ ((N - 1)(1 - δ))`, we have `1 < M`, and for `m : ℕ` with
   `2^(m - 1) < M^(1/α) ≤ 2^m` and `R_* = 1 + (3^d - 1)(m + d)^(d - 1)`, the joint event
   `M ≤ ρ(g) ∧ R(g) ≤ R_*` and `GoodShifts` holds with positive two-stage probability at least
   `δ (1 - 2 N^(1 - K) R_*^2) > 0`.
2. For every `τ ∈ (0, 1]`, there exists a constant `C > 0` (depending only on
   `d, α, γ, δ, K, τ`) such that on this joint event,
   `e_∞^{wor}(A, K_{d, α, γ}) ≤ C * p^(-α + 1/2 + τ)` where `p = N * R(g) * S(g)`. -/
theorem theorem_worstCaseLInf_random {d : ℕ} {α δ K : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 / 2 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 1 < K) :
    (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, Nat.Prime N → N₀ ≤ N →
      let M := chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))
      1 < M ∧ ∀ m : ℕ, (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) → M ^ (1 / α) ≤ (2 : ℝ) ^ m →
        let R_star := 1 + (3 ^ d - 1) * (m + d) ^ (d - 1)
        let goodG : Set (Fin d → ℤ) :=
          {g | M ≤ meritRho d α γ N g ∧ maxFiberLength d α γ N g M ≤ R_star}
        let condShiftProb : (Fin d → ℤ) → ℝ := fun g ↦
          let R_g := maxFiberLength d α γ N g M
          let S_g := Nat.ceil (2 * K * (R_g : ℝ) * Real.log (N : ℝ))
          (unifShiftsMeasure d R_g S_g).real
            {y | GoodShifts d α γ N g M le_rfl (Function.curry y)}
        0 < δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ∧
          δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ≤
            ∫ g, goodG.indicator condShiftProb g ∂(unifGenVecMeasure d N)) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (N m : ℕ) (g : Fin d → ℤ),
      Nat.Prime N → 2 < N →
      let M := chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))
      let R := maxFiberLength d α γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) → M ^ (1 / α) ≤ (2 : ℝ) ^ m →
      M ≤ meritRho d α γ N g → R ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) →
      ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d α γ N g M le_rfl y →
        worstCaseLInfError (d := d) (α := α) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-α + 1 / 2 + τ)) := by
  have hα0 : 0 < α := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  let κ : ℝ := (2 / 3) * (1 - δ)
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hc_bounds (N : ℕ) (hN2 : 2 < N) :
      κ * (N : ℝ) ≤ ((N : ℝ) - 1) * (1 - δ) ∧ ((N : ℝ) - 1) * (1 - δ) ≤ (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    refine ⟨?_, ?_⟩
    · dsimp only [κ]; nlinarith
    · nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨N₁, hN₁⟩ := exists_threshold_chosenRadius_gt_one hα hγp hκ_pos
    obtain ⟨N₂, hN₂3, hN₂⟩ := exists_threshold_two_mul_rpow_lt_one (d := d) hK
    refine ⟨max N₁ N₂, hN₂3.trans (le_max_right _ _), fun N hNp hN ↦ ?_⟩
    have hN2 : 2 < N := by omega
    have hM1 : 1 < chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ)) :=
      hN₁ N ((le_max_left _ _).trans hN) _ (hc_bounds N hN2).1
    refine ⟨hM1, fun m hm_lo hm_hi ↦ ?_⟩
    have hMpos : 0 < chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ)) := zero_lt_one.trans hM1
    have hMN : chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ)) ≤ (N : ℝ) ^ α :=
      chosenRadius_le_rpow_of_le hα0 hγp
        ((mul_pos hκ_pos (Nat.cast_pos.mpr hNp.pos)).le.trans (hc_bounds N hN2).1)
        (hc_bounds N hN2).2 (by exact_mod_cast hNp.pos)
    have hm_lt : (m : ℝ) < 1 + Real.logb 2 (N : ℝ) :=
      (m_lt_one_add_logb_two hNp.pos hα0 hMpos.le hMN hm_lo).2
    have hsmall := hN₂ N m ((le_max_right _ _).trans hN) hm_lt
    have hjp := two_stage_joint_prob_ge hd hα hγ hNp hN2 hδ0 hδ1 hK hM1 hm_hi hsmall
    exact ⟨hjp.1, hjp.2.2.2.1⟩
  · intro τ hτ
    obtain ⟨C, hCpos, hC⟩ :=
      exists_const_worstCaseLInfError_le (d := d) (α := α) (γ := γ) hd hα hγ hκ_pos hK hτ.1
    refine ⟨C, hCpos, fun N m g _ hN2 hM1 hm_lo _ _ hR_le y hGood ↦ ?_⟩
    exact hC N m (((N : ℝ) - 1) * (1 - δ)) g hN2 (hc_bounds N hN2).1 (hc_bounds N hN2).2
      hM1 hm_lo hR_le y hGood

/-- **Theorem 1 (`thm_det`, CBC Algorithm 2 branch, L1079)**:
For `d ≥ 1`, `α : ℕ` with `1 ≤ α`, `0 < γ_j ≤ 1`, and `K > 1`:
1. There exists `N₀ ≥ 3` such that for every prime `N ≥ N₀`, at
   `M = chosenRadius d α γ (N / 2)` and `g = cbcGenVec d N hNp.two_le α γ`, we have `1 < M`
   and there exist shifts `y` with `GoodShifts`.
2. For every `τ ∈ (0, 1]`, there exists `C > 0` (depending only on `d, α, γ, K, τ`) such that
   for every prime `N > 2` with `1 < M` and any shifts `y` satisfying `GoodShifts`,
   `e_∞^{wor}(A, K_{d, α, γ}) ≤ C * p^(-α + 1/2 + τ)` where `p = N * R(g) * S(g)`. -/
theorem theorem_worstCaseLInf_cbc {d α : ℕ} {K : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight (α : ℝ) γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight (α : ℝ) γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 ≤ α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1) (hK : 1 < K) :
    (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (N : ℕ) (hNp : Nat.Prime N), N₀ ≤ N →
      let M := chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)
      let g := cbcGenVec d N hNp.two_le (α : ℝ) γ
      let R := maxFiberLength d (α : ℝ) γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      1 < M ∧ ∃ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d (α : ℝ) γ N g M le_rfl y) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (N : ℕ) (hNp : Nat.Prime N), 2 < N →
      let M := chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)
      let g := cbcGenVec d N hNp.two_le (α : ℝ) γ
      let R := maxFiberLength d (α : ℝ) γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d (α : ℝ) γ N g M le_rfl y →
        worstCaseLInfError (d := d) (α := (α : ℝ)) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-(α : ℝ) + 1 / 2 + τ)) := by
  have hα_half : (1 : ℝ) / 2 < (α : ℝ) := by
    have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hα0 : (0 : ℝ) < (α : ℝ) := by linarith
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  refine ⟨?_, ?_⟩
  · obtain ⟨N₁, hN₁⟩ :=
      exists_threshold_chosenRadius_gt_one (α := (α : ℝ)) hα_half hγp
        (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N₂, hN₂3, hN₂⟩ := exists_threshold_two_mul_rpow_lt_one (d := d) hK
    refine ⟨max N₁ N₂, hN₂3.trans (le_max_right _ _), fun N hNp hN ↦ ?_⟩
    have hM1 : 1 < chosenRadius d (α : ℝ) γ ((N : ℝ) / 2) :=
      hN₁ N ((le_max_left _ _).trans hN) _ (by ring_nf; exact le_rfl)
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_exponent hα0 hM1
    have ⟨hcard, _, hfib, hm_lt⟩ := cbcGenVec_fiberLength_le hd hNp hα_half hγ hm_lo hm_hi
    have hcard_lt : (hypCross d (α : ℝ) γ (chosenRadius d (α : ℝ) γ ((N : ℝ) / 2))).card < N := by
      have hlt : ((hypCross d (α : ℝ) γ
          (chosenRadius d (α : ℝ) γ ((N : ℝ) / 2))).card : ℝ) < (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNp.pos
        linarith
      exact_mod_cast hlt
    have hne : (hypCross d (α : ℝ) γ (chosenRadius d (α : ℝ) γ ((N : ℝ) / 2))).Nonempty :=
      ⟨0, zero_mem_hypCross hα0 hγp hM1⟩
    have hsmall := hN₂ N m ((le_max_right _ _).trans hN) hm_lt
    have hlt_g : 2 * (N : ℝ) ^ (1 - K) *
        (maxFiberLength d (α : ℝ) γ N (cbcGenVec d N hNp.two_le (α : ℝ) γ)
          (chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)) : ℝ) ^ 2 < 1 := by
      have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - K) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hfib_r : (maxFiberLength d (α : ℝ) γ N (cbcGenVec d N hNp.two_le (α : ℝ) γ)
          (chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)) : ℝ) ≤
          ((1 + (3 ^ d - 1) * (m + d) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hfib
      exact lt_of_le_of_lt (by gcongr) hsmall
    obtain ⟨y, hy, _⟩ := exists_goodShifts hcard_lt hne hK hlt_g
    exact ⟨hM1, y, hy⟩
  · intro τ hτ
    obtain ⟨C, hCpos, hC⟩ :=
      exists_const_worstCaseLInfError_le (d := d) (α := (α : ℝ)) (γ := γ) hd hα_half hγ
        (by norm_num : (0 : ℝ) < 1 / 2) hK hτ.1
    refine ⟨C, hCpos, fun N hNp hN2 hM1 y hGood ↦ ?_⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_exponent hα0 hM1
    have ⟨_, _, hfib, _⟩ := cbcGenVec_fiberLength_le hd hNp hα_half hγ hm_lo hm_hi
    exact hC N m ((N : ℝ) / 2) (cbcGenVec d N hNp.two_le (α : ℝ) γ) hN2
      (by ring_nf; exact le_rfl) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      hM1 hm_lo hfib y hGood

/-- **Theorem 2 (`thm:L_2_rce`, random generating vector, L1196–1213)**:
For `d ≥ 1`, `α > 1/2`, `0 < γ_j ≤ 1`, `δ ∈ (0, 1)`, and `K > 1`:
1. There exists `N₀ ≥ 3` such that for every prime `N ≥ N₀`, at
   `M = chosenRadius d α γ ((N - 1)(1 - δ))`, we have `1 < M` and the joint event
   `M ≤ ρ(g) ∧ R(g) ≤ R_*` and `GoodShifts` holds with positive two-stage probability at least
   `δ (1 - 2 N^(1 - K) R_*^2) > 0`.
2. For every `τ ∈ (0, 1]`, there exists a constant `C > 0` (depending only on
   `d, α, γ, δ, K, τ`) such that on this joint event,
   `e_2^{ran}((A_Δ)_Δ, K_{d, α, γ}) ≤ C * p^(-α + τ)` where `p = N * R(g) * S(g)`. -/
theorem theorem_randCaseL2_random {d : ℕ} {α δ K : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 / 2 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 1 < K) :
    (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, Nat.Prime N → N₀ ≤ N →
      let M := chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))
      1 < M ∧ ∀ m : ℕ, (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) → M ^ (1 / α) ≤ (2 : ℝ) ^ m →
        let R_star := 1 + (3 ^ d - 1) * (m + d) ^ (d - 1)
        let goodG : Set (Fin d → ℤ) :=
          {g | M ≤ meritRho d α γ N g ∧ maxFiberLength d α γ N g M ≤ R_star}
        let condShiftProb : (Fin d → ℤ) → ℝ := fun g ↦
          let R_g := maxFiberLength d α γ N g M
          let S_g := Nat.ceil (2 * K * (R_g : ℝ) * Real.log (N : ℝ))
          (unifShiftsMeasure d R_g S_g).real
            {y | GoodShifts d α γ N g M le_rfl (Function.curry y)}
        0 < δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ∧
          δ * (1 - 2 * (N : ℝ) ^ (1 - K) * (R_star : ℝ) ^ 2) ≤
            ∫ g, goodG.indicator condShiftProb g ∂(unifGenVecMeasure d N)) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (N m : ℕ) (g : Fin d → ℤ),
      Nat.Prime N → 2 < N →
      let M := chosenRadius d α γ (((N : ℝ) - 1) * (1 - δ))
      let R := maxFiberLength d α γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α) → M ^ (1 / α) ≤ (2 : ℝ) ^ m →
      M ≤ meritRho d α γ N g → R ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) →
      ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d α γ N g M le_rfl y →
        randCaseL2Error (d := d) (α := α) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-α + τ)) := by
  let κ : ℝ := (2 / 3) * (1 - δ)
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hc_bounds (N : ℕ) (hN2 : 2 < N) :
      κ * (N : ℝ) ≤ ((N : ℝ) - 1) * (1 - δ) ∧ ((N : ℝ) - 1) * (1 - δ) ≤ (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    refine ⟨?_, ?_⟩
    · dsimp only [κ]; nlinarith
    · nlinarith
  refine ⟨(theorem_worstCaseLInf_random hd hα hγ hδ0 hδ1 hK).1, ?_⟩
  intro τ hτ
  obtain ⟨C, hCpos, hC⟩ :=
    exists_const_randCaseL2Error_le (d := d) (α := α) (γ := γ) hd hα hγ hκ_pos hK hτ.1
  refine ⟨C, hCpos, fun N m g _ hN2 hM1 hm_lo _ _ hR_le y hGood ↦ ?_⟩
  exact hC N m (((N : ℝ) - 1) * (1 - δ)) g hN2 (hc_bounds N hN2).1 (hc_bounds N hN2).2
    hM1 hm_lo hR_le y hGood

/-- **Theorem 2 (`thm:L_2_rce`, CBC Algorithm 2 branch, L1215)**:
For `d ≥ 1`, `α : ℕ` with `1 ≤ α`, `0 < γ_j ≤ 1`, and `K > 1`:
1. There exists `N₀ ≥ 3` such that for every prime `N ≥ N₀`, at
   `M = chosenRadius d α γ (N / 2)` and `g = cbcGenVec d N hNp.two_le α γ`, we have `1 < M`
   and there exist shifts `y` with `GoodShifts`.
2. For every `τ ∈ (0, 1]`, there exists `C > 0` (depending only on `d, α, γ, K, τ`) such that
   for every prime `N > 2` with `1 < M` and any shifts `y` satisfying `GoodShifts`,
   `e_2^{ran}((A_Δ)_Δ, K_{d, α, γ}) ≤ C * p^(-α + τ)` where `p = N * R(g) * S(g)`. -/
theorem theorem_randCaseL2_cbc {d α : ℕ} {K : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight (α : ℝ) γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight (α : ℝ) γ k)⁻¹)]
    (hd : 0 < d) (hα : 1 ≤ α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1) (hK : 1 < K) :
    (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (N : ℕ) (hNp : Nat.Prime N), N₀ ≤ N →
      let M := chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)
      let g := cbcGenVec d N hNp.two_le (α : ℝ) γ
      let R := maxFiberLength d (α : ℝ) γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      1 < M ∧ ∃ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d (α : ℝ) γ N g M le_rfl y) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (N : ℕ) (hNp : Nat.Prime N), 2 < N →
      let M := chosenRadius d (α : ℝ) γ ((N : ℝ) / 2)
      let g := cbcGenVec d N hNp.two_le (α : ℝ) γ
      let R := maxFiberLength d (α : ℝ) γ N g M
      let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
      let p := N * R * S
      1 < M → ∀ y : Fin R → Fin S → UnitAddTorus (Fin d),
        GoodShifts d (α : ℝ) γ N g M le_rfl y →
        randCaseL2Error (d := d) (α := (α : ℝ)) (γ := γ) N g M le_rfl y ≤
          C * (p : ℝ) ^ (-(α : ℝ) + τ)) := by
  have hα_half : (1 : ℝ) / 2 < (α : ℝ) := by
    have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hα0 : (0 : ℝ) < (α : ℝ) := by linarith
  refine ⟨(theorem_worstCaseLInf_cbc hd hα hγ hK).1, ?_⟩
  intro τ hτ
  obtain ⟨C, hCpos, hC⟩ :=
    exists_const_randCaseL2Error_le (d := d) (α := (α : ℝ)) (γ := γ) hd hα_half hγ
      (by norm_num : (0 : ℝ) < 1 / 2) hK hτ.1
  refine ⟨C, hCpos, fun N hNp hN2 hM1 y hGood ↦ ?_⟩
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_exponent hα0 hM1
  have ⟨_, _, hfib, _⟩ := cbcGenVec_fiberLength_le hd hNp hα_half hγ hm_lo hm_hi
  exact hC N m ((N : ℝ) / 2) (cbcGenVec d N hNp.two_le (α : ℝ) γ) hN2
    (by ring_nf; exact le_rfl) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    hM1 hm_lo hfib y hGood

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on the unweighted 2D Korobov space `K_{2, 1, (1, 1)}`:
1. There exists a non-constant unit-norm function `f ∈ K_{2, 1, (1, 1)}` (namely the Fourier
   mode `e^{2πi x_0}`).
2. All joint hypotheses of Theorem 1 and Theorem 2 (both random generating vector and CBC
   Algorithm 2) are simultaneously satisfied for a concrete prime `N > 2` with `1 < M`,
   nonempty `GoodShifts`, positive two-stage joint probability, and explicit error bounds. -/
theorem nonvacuity_korobovSpace_and_main_theorems :
    let γ : Fin 2 → ℝ := fun _ ↦ 1
    let _ : Fact (∀ k, 0 < korobovSqWeight (1 : ℝ) γ k) :=
      fact_korobovSqWeight_pos fun _ ↦ zero_lt_one
    let _ : Fact (Summable fun k ↦ (korobovSqWeight (1 : ℝ) γ k)⁻¹) :=
      fact_korobovSqWeight_summable (by norm_num) fun _ ↦ zero_lt_one
    (∃ f : KorobovSpace 2 (1 : ℝ) γ, ‖f‖ = 1 ∧
        ∃ x₁ x₂ : UnitAddTorus (Fin 2),
          WeightedFourierSpace.evalFun f x₁ ≠ WeightedFourierSpace.evalFun f x₂) ∧
    (∃ (N : ℕ) (hNp : Nat.Prime N) (g : Fin 2 → ℤ), 2 < N ∧ g ∈ genVecFinset 2 N ∧
      let M := chosenRadius 2 (1 : ℝ) γ (((N : ℝ) - 1) * (1 - (1 / 2 : ℝ)))
      let R := maxFiberLength 2 (1 : ℝ) γ N g M
      let S := Nat.ceil (2 * (2 : ℝ) * (R : ℝ) * Real.log (N : ℝ))
      1 < M ∧ M ≤ meritRho 2 (1 : ℝ) γ N g ∧
      ∃ y : Fin R → Fin S → UnitAddTorus (Fin 2),
        GoodShifts 2 (1 : ℝ) γ N g M le_rfl y) ∧
    (∃ (N : ℕ) (hNp : Nat.Prime N), 2 < N ∧
      let M := chosenRadius 2 (1 : ℝ) γ ((N : ℝ) / 2)
      let g := cbcGenVec 2 N hNp.two_le (1 : ℝ) γ
      let R := maxFiberLength 2 (1 : ℝ) γ N g M
      let S := Nat.ceil (2 * (2 : ℝ) * (R : ℝ) * Real.log (N : ℝ))
      1 < M ∧
      ∃ y : Fin R → Fin S → UnitAddTorus (Fin 2),
        GoodShifts 2 (1 : ℝ) γ N g M le_rfl y) := by
  intro γ instPos instSum
  have hd : 0 < 2 := by decide
  have hα : (1 : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hγ : ∀ j : Fin 2, 0 < γ j ∧ γ j ≤ 1 := fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hK : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · let k₀ : Fin 2 → ℤ := ![1, 0]
    let f : KorobovSpace 2 (1 : ℝ) γ := WeightedFourierSpace.fourierMode k₀
    have hk₀_wt : korobovSqWeight (1 : ℝ) γ k₀ = 1 := by
      rw [korobovSqWeight_eq_sq, rWeight_def]
      have hsupp : QMC.intVecSupport k₀ = {0} := by
        ext j
        fin_cases j <;> simp [QMC.mem_intVecSupport, k₀]
      rw [hsupp, Finset.prod_singleton]
      simp [k₀, γ]
    have hnorm : ‖f‖ = 1 := by
      rw [WeightedFourierSpace.norm_fourierMode, hk₀_wt, Real.sqrt_one]
    refine ⟨f, hnorm, (fun _ ↦ ((0 : ℝ) : UnitAddCircle)),
      (fun j ↦ (((if j = 0 then (1 / 2 : ℝ) else 0) : ℝ) : UnitAddCircle)), ?_⟩
    rw [← WeightedFourierSpace.coe_eq_evalFun, WeightedFourierSpace.fourierMode_apply,
      WeightedFourierSpace.fourierMode_apply,
      TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
    have hsum0 : (∑ i : Fin 2, (k₀ i : ℂ) * ((0 : ℝ) : ℂ)) = 0 := by simp
    have hsum1 : (∑ i : Fin 2, (k₀ i : ℂ) * (((if i = 0 then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) =
        (1 / 2 : ℂ) := by
      rw [Fin.sum_univ_two]
      simp [k₀]
    have harg1 : 2 * ↑Real.pi * Complex.I *
        (∑ i : Fin 2, (k₀ i : ℂ) * (((if i = 0 then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) =
        ↑Real.pi * Complex.I := by
      rw [hsum1]; ring
    rw [hsum0, mul_zero, Complex.exp_zero, harg1, Complex.exp_pi_mul_I]
    norm_num
  · obtain ⟨N₀, hN₀3, hN₀⟩ := (theorem_worstCaseLInf_random (d := 2) (α := 1) (δ := 1 / 2)
      (K := 2) (γ := γ) hd hα hγ hδ0 hδ1 hK).1
    obtain ⟨N, hN_ge, hNp⟩ := Nat.exists_infinite_primes N₀
    have hN2 : 2 < N := by omega
    have ⟨hM1, hprob⟩ := hN₀ N hNp hN_ge
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_exponent zero_lt_one hM1
    have ⟨hpos, _⟩ := hprob m hm_lo hm_hi
    have h1sub : 0 < 1 - 2 * (N : ℝ) ^ (1 - (2 : ℝ)) *
        ((1 + (3 ^ 2 - 1) * (m + 2) ^ (2 - 1) : ℕ) : ℝ) ^ 2 :=
      pos_of_mul_pos_right hpos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsmall : 2 * (N : ℝ) ^ (1 - (2 : ℝ)) *
        ((1 + (3 ^ 2 - 1) * (m + 2) ^ (2 - 1) : ℕ) : ℝ) ^ 2 < 1 := by linarith
    have ⟨_, _, _, _, g, hg_mem, hg_good, y, hy⟩ :=
      two_stage_joint_prob_ge hd hα hγ hNp hN2 hδ0 hδ1 hK hM1 hm_hi hsmall
    exact ⟨N, hNp, g, hN2, hg_mem, hM1, hg_good.1, y, hy⟩
  · have hPosNat : Fact (∀ k, 0 < korobovSqWeight ((1 : ℕ) : ℝ) γ k) := by
      simpa using instPos
    have hSumNat : Fact (Summable fun k ↦ (korobovSqWeight ((1 : ℕ) : ℝ) γ k)⁻¹) := by
      simpa using instSum
    have hcbc := (theorem_worstCaseLInf_cbc (d := 2) (α := 1) (K := 2) (γ := γ) hd le_rfl hγ hK).1
    have hcbc1 : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (N : ℕ) (hNp : Nat.Prime N), N₀ ≤ N →
        let M := chosenRadius 2 (1 : ℝ) γ ((N : ℝ) / 2)
        let g := cbcGenVec 2 N hNp.two_le (1 : ℝ) γ
        let R := maxFiberLength 2 (1 : ℝ) γ N g M
        let S := Nat.ceil (2 * (2 : ℝ) * (R : ℝ) * Real.log (N : ℝ))
        1 < M ∧ ∃ y : Fin R → Fin S → UnitAddTorus (Fin 2),
          GoodShifts 2 (1 : ℝ) γ N g M le_rfl y :=
      (Nat.cast_one (R := ℝ)) ▸ hcbc
    obtain ⟨N₀, hN₀3, hN₀⟩ := hcbc1
    obtain ⟨N, hN_ge, hNp⟩ := Nat.exists_infinite_primes N₀
    have hN2 : 2 < N := by omega
    have ⟨hM1, y, hy⟩ := hN₀ N hNp hN_ge
    exact ⟨N, hNp, hN2, hM1, y, hy⟩

end Papers.arxiv_2511_09071
