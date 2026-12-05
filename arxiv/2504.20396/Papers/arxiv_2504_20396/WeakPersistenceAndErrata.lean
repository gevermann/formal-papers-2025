module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Robledo, Ramiro Bustamante,
   "Generalizing the Levins metapopulation model to time varying colonization and extinction
   rates", arXiv:2504.20396 (v1), https://arxiv.org/abs/2504.20396. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum
public import Papers.arxiv_2504_20396.LevinsModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Persistence Construction and Sharpness / Errata Witnesses

Formalization of the Appendix B.1 piecewise-constant weak persistence construction and supporting
erratum and sharpness witnesses for Robledo and Bustamante, *Generalizing the Levins metapopulation
model to time varying colonization and extinction rates* (`arXiv:2504.20396v1`):

1. **Appendix B.1 switching sequence and weak persistence construction**: switching times
   `weakSwitchTimes`, monotonicity `weakSwitchTimes_strictMono` (requiring both the even-index
   coupling condition and the repaired odd-index upper bounds), unboundedness
   `tendsto_weakSwitchTimes_atTop`, piecewise-constant colonization rate `weakColonization`,
   explicit reciprocal solution `weakPersistenceInvSol` and metapopulation solution
   `weakPersistenceSol`, continuity on `[0, ∞)`, interval monotonicity, global bounds, interval
   ODE satisfaction, global variation-of-constants identity, asymptotic regime
   `weakPersistence_asymptotics` (`liminf u = (e + Δ) / Δ`, unboundedness of `u`,
   `limsup p = Δ / (e + Δ) > 0`, `liminf p = 0`, `β⁻(e - c) = -Δ`, `β⁺(e - c) = Δ`), and the
   concrete non-vacuity inhabitant `exists_weakPersistence_witness`.
2. **Erratum and sharpness witnesses**: `weakPersistence_odd_bound_counterexample` showing that
   the odd-index switching bounds cannot be omitted from the monotonicity assumptions in
   Appendix B.1 (Eq. (B.6)), and `theorem2_infimum_sharpness_witness` showing that the standing
   uniform colonization lower bound from Section 2.2, Eq. (2.5) (`c(t) ≥ c⋆ > 0`) cannot be
   weakened to `c(t) > 0` in Appendix B, Theorem 2.

## Main declarations

- `weakSwitchTimes`, `weakSwitchTimes_strictMono`, `tendsto_weakSwitchTimes_atTop`
- `weakColonization`, `weakPersistenceInvSol`, `weakPersistenceSol`
- `weakPersistenceInvSol_eq_variation_of_constants`, `weakPersistence_asymptotics`
- `exists_weakPersistence_witness`
- `weakPersistence_odd_bound_counterexample`, `theorem2_infimum_sharpness_witness`

## Source correspondence

Corresponds to `arXiv:2504.20396v1`:
- Section 2.2 (Eq. (2.5)) & Appendix B (Theorem 2): `theorem2_infimum_sharpness_witness`.
- Appendix B.1 (Eqs. (B.4)–(B.6)): `weakSwitchTimes`, `weakColonization`,
  `weakPersistenceInvSol`, `weakPersistenceSol`, `weakPersistence_asymptotics`,
  `exists_weakPersistence_witness`, `weakPersistence_odd_bound_counterexample`. See `README.md`
  (`## Formalization Notes`) for details on the odd-index switching bounds in Appendix B.1.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2504_20396

/-! ### 1. Appendix B.1 switching sequence and weak persistence construction -/

section WeakPersistence

/-- Switching times `T_n` for the piecewise-constant weak persistence construction. -/
noncomputable def weakSwitchTimes (e Δ p₀ : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Δ⁻¹ * Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ))
  | k + 2 =>
    if Even k then
      weakSwitchTimes e Δ p₀ ε (k + 1) +
        Δ⁻¹ * Real.log (((ε (k + 2))⁻¹ + (e - Δ) / Δ) / (ε (k + 1) + 2 * e / Δ))
    else
      weakSwitchTimes e Δ p₀ ε (k + 1) +
        Δ⁻¹ * Real.log ((ε (k + 2))⁻¹ * ((ε (k + 1))⁻¹ - (e + Δ) / Δ))

/-- Definitional unfolding of `weakSwitchTimes`. -/
theorem weakSwitchTimes_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    weakSwitchTimes e Δ p₀ ε n =
      match n with
      | 0 => 0
      | 1 => Δ⁻¹ * Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ))
      | k + 2 =>
        if Even k then
          weakSwitchTimes e Δ p₀ ε (k + 1) +
            Δ⁻¹ * Real.log (((ε (k + 2))⁻¹ + (e - Δ) / Δ) / (ε (k + 1) + 2 * e / Δ))
        else
          weakSwitchTimes e Δ p₀ ε (k + 1) +
            Δ⁻¹ * Real.log ((ε (k + 2))⁻¹ * ((ε (k + 1))⁻¹ - (e + Δ) / Δ)) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Initial switching time `T_0 = 0`. -/
@[simp, grind =]
theorem weakSwitchTimes_zero (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    weakSwitchTimes e Δ p₀ ε 0 = 0 := rfl

/-- First switching time `T_1`. -/
@[simp, grind =]
theorem weakSwitchTimes_one (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    weakSwitchTimes e Δ p₀ ε 1 = Δ⁻¹ * Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ)) := rfl

/-- Even-index switching time recurrence `T_{2n}` for `n ≥ 1`. -/
theorem weakSwitchTimes_two_mul (e Δ p₀ : ℝ) (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weakSwitchTimes e Δ p₀ ε (2 * n) =
      weakSwitchTimes e Δ p₀ ε (2 * n - 1) +
        Δ⁻¹ * Real.log (((ε (2 * n))⁻¹ + (e - Δ) / Δ) / (ε (2 * n - 1) + 2 * e / Δ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
  change (if Even (2 * m) then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd (even_two_mul m) h

/-- Odd-index switching time recurrence `T_{2n + 1}` for `n ≥ 1`. -/
theorem weakSwitchTimes_two_mul_add_one (e Δ p₀ : ℝ) (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weakSwitchTimes e Δ p₀ ε (2 * n + 1) =
      weakSwitchTimes e Δ p₀ ε (2 * n) +
        Δ⁻¹ * Real.log ((ε (2 * n + 1))⁻¹ * ((ε (2 * n))⁻¹ - (e + Δ) / Δ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  change (if Even (2 * m + 1) then _ else _) = _
  split_ifs with h
  · simp at h
  · rfl

private lemma ligadura_ratio_gt_one {e Δ : ℝ} (he : 0 < e) (hΔ : 0 < Δ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hlig : b < Δ / (Δ * (1 + a) + e)) :
    1 < (b⁻¹ + (e - Δ) / Δ) / (a + 2 * e / Δ) := by
  have hden1 : 0 < Δ * (1 + a) + e := by positivity
  have hmul : b * (Δ * (1 + a) + e) < Δ := (lt_div_iff₀ hden1).mp hlig
  have hinv : (Δ * (1 + a) + e) / Δ < b⁻¹ := by
    rw [div_lt_iff₀ hΔ]
    calc Δ * (1 + a) + e < Δ * b⁻¹ := (lt_mul_inv_iff₀ hb).mpr (by linarith)
      _ = b⁻¹ * Δ := mul_comm _ _
  have hden2 : 0 < a + 2 * e / Δ := by positivity
  rw [one_lt_div hden2]
  have hstep : (Δ * (1 + a) + e) / Δ + (e - Δ) / Δ = a + 2 * e / Δ := by
    field_simp [hΔ.ne']; ring
  linarith

/-- Strict monotonicity of `weakSwitchTimes` under the even coupling bound and repaired odd-index
upper bounds. -/
theorem weakSwitchTimes_strictMono {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) :
    StrictMono (weakSwitchTimes e Δ p₀ ε) := by
  have hp₀_inv : (e + Δ) / Δ < p₀⁻¹ := by
    have hed : 0 < e + Δ := by positivity
    rw [lt_div_iff₀ hed] at hp₀_lt
    rw [div_lt_iff₀ hΔ]
    calc e + Δ < Δ / p₀ := (lt_div_iff₀ hp₀).mpr (by linarith)
      _ = p₀⁻¹ * Δ := by rw [div_eq_inv_mul, mul_comm]
  have hΔe_pos : 0 < e - Δ := sub_pos.mpr hΔe
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [weakSwitchTimes_zero, weakSwitchTimes_one]
    have hε1 : 0 < ε 1 := hε_pos 1 le_rfl
    have harg : 1 < (ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ) := by
      rw [← div_eq_inv_mul, one_lt_div hε1]
      linarith [hp₀_inv]
    exact mul_pos (inv_pos.mpr hΔ) (Real.log_pos harg)
  · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_pos : 1 ≤ m := by omega
      have hkm : k = 2 * m := by omega
      rw [hkm, weakSwitchTimes_two_mul_add_one e Δ p₀ ε hm_pos]
      have hε_odd : 0 < ε (2 * m + 1) := hε_pos (2 * m + 1) (by omega)
      have harg : 1 < (ε (2 * m + 1))⁻¹ * ((ε (2 * m))⁻¹ - (e + Δ) / Δ) := by
        rw [← div_eq_inv_mul, one_lt_div hε_odd]
        exact hodd m hm_pos
      exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hΔ) (Real.log_pos harg))
    · have hk1_even : k + 1 = 2 * (m + 1) := by omega
      have hk_eq : k = 2 * (m + 1) - 1 := by omega
      rw [hk1_even, weakSwitchTimes_two_mul e Δ p₀ ε (by omega), ← hk_eq]
      have hratio : 1 < ((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
          (ε (2 * (m + 1) - 1) + 2 * e / Δ) :=
        ligadura_ratio_gt_one he hΔ (hε_pos (2 * (m + 1) - 1) (by omega))
          (hε_pos (2 * (m + 1)) (by omega)) (hlig (m + 1) (by omega))
      rw [← hk_eq] at hratio
      have hpos_step : 0 < Δ⁻¹ * Real.log (((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
          (ε k + 2 * e / Δ)) :=
        mul_pos (inv_pos.mpr hΔ) (Real.log_pos hratio)
      exact lt_add_of_pos_right _ hpos_step

/-- Even-to-odd waiting intervals `T_{2(n+1)} - T_{2n+1}` diverge to `+∞` as `n → ∞`. -/
theorem tendsto_weakSwitchTimes_even_sub_odd {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ)
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ weakSwitchTimes e Δ p₀ ε (2 * (n + 1)) -
      weakSwitchTimes e Δ p₀ ε (2 * (n + 1) - 1)) atTop atTop := by
  have hev_eq : (fun n : ℕ ↦ weakSwitchTimes e Δ p₀ ε (2 * (n + 1)) -
      weakSwitchTimes e Δ p₀ ε (2 * (n + 1) - 1)) =
      fun n : ℕ ↦ Δ⁻¹ * Real.log (((ε (2 * (n + 1)))⁻¹ + (e - Δ) / Δ) /
        (ε (2 * (n + 1) - 1) + 2 * e / Δ)) := by
    ext n
    rw [weakSwitchTimes_two_mul e Δ p₀ ε (by omega), add_sub_cancel_left]
  rw [hev_eq]
  have hsub_even : Tendsto (fun n : ℕ ↦ 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hsub_odd : Tendsto (fun n : ℕ ↦ 2 * (n + 1) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hε_even_gt : Tendsto (fun n : ℕ ↦ ε (2 * (n + 1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto.comp hsub_even,
      Eventually.of_forall fun n ↦ hε_pos (2 * (n + 1)) (by omega)⟩
  have hnum : Tendsto (fun n : ℕ ↦ (ε (2 * (n + 1)))⁻¹ + (e - Δ) / Δ) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hε_even_gt).atTop_add tendsto_const_nhds
  have hden : Tendsto (fun n : ℕ ↦ ε (2 * (n + 1) - 1) + 2 * e / Δ) atTop (𝓝 (2 * e / Δ)) := by
    simpa only [Function.comp_def, zero_add] using
      (hε_tendsto.comp hsub_odd).add (tendsto_const_nhds (x := 2 * e / Δ))
  have hden_lt : ∀ᶠ n : ℕ in atTop, ε (2 * (n + 1) - 1) + 2 * e / Δ < 2 * e / Δ + 1 :=
    hden.eventually (gt_mem_nhds (show 2 * e / Δ < 2 * e / Δ + 1 by linarith))
  have hnum_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (ε (2 * (n + 1)))⁻¹ + (e - Δ) / Δ :=
    hnum.eventually_ge_atTop 0
  have hlow : Tendsto (fun n : ℕ ↦ ((ε (2 * (n + 1)))⁻¹ + (e - Δ) / Δ) /
      (2 * e / Δ + 1)) atTop atTop :=
    hnum.atTop_div_const (by positivity)
  have hdiv : Tendsto (fun n : ℕ ↦ ((ε (2 * (n + 1)))⁻¹ + (e - Δ) / Δ) /
      (ε (2 * (n + 1) - 1) + 2 * e / Δ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hden_lt, hnum_nn] with n hn_den hn_num
    have hpos_den : 0 < ε (2 * (n + 1) - 1) + 2 * e / Δ := by
      have := hε_pos (2 * (n + 1) - 1) (by omega)
      positivity
    exact div_le_div_of_nonneg_left hn_num hpos_den hn_den.le
  exact (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (inv_pos.mpr hΔ)

/-- Odd-to-even waiting intervals `T_{2(n+1)+1} - T_{2(n+1)}` diverge to `+∞` as `n → ∞`. -/
theorem tendsto_weakSwitchTimes_odd_sub_even {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hΔ : 0 < Δ) (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ weakSwitchTimes e Δ p₀ ε (2 * (n + 1) + 1) -
      weakSwitchTimes e Δ p₀ ε (2 * (n + 1))) atTop atTop := by
  have hev_eq : (fun n : ℕ ↦ weakSwitchTimes e Δ p₀ ε (2 * (n + 1) + 1) -
      weakSwitchTimes e Δ p₀ ε (2 * (n + 1))) =
      fun n : ℕ ↦ Δ⁻¹ * Real.log ((ε (2 * (n + 1) + 1))⁻¹ *
        ((ε (2 * (n + 1)))⁻¹ - (e + Δ) / Δ)) := by
    ext n
    rw [weakSwitchTimes_two_mul_add_one e Δ p₀ ε (by omega), add_sub_cancel_left]
  rw [hev_eq]
  have hsub_even : Tendsto (fun n : ℕ ↦ 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hsub_odd : Tendsto (fun n : ℕ ↦ 2 * (n + 1) + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hε_even_gt : Tendsto (fun n : ℕ ↦ ε (2 * (n + 1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto.comp hsub_even,
      Eventually.of_forall fun n ↦ hε_pos (2 * (n + 1)) (by omega)⟩
  have hε_odd_gt : Tendsto (fun n : ℕ ↦ ε (2 * (n + 1) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto.comp hsub_odd,
      Eventually.of_forall fun n ↦ hε_pos (2 * (n + 1) + 1) (by omega)⟩
  have hf1 : Tendsto (fun n : ℕ ↦ (ε (2 * (n + 1) + 1))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hε_odd_gt
  have hf2 : Tendsto (fun n : ℕ ↦ (ε (2 * (n + 1)))⁻¹ - (e + Δ) / Δ) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hε_even_gt).atTop_add tendsto_const_nhds
  exact (Real.tendsto_log_atTop.comp (hf1.atTop_mul_atTop₀ hf2)).const_mul_atTop (inv_pos.mpr hΔ)

/-- Divergence of the switching times `weakSwitchTimes e Δ p₀ ε` to `+∞`. -/
theorem tendsto_weakSwitchTimes_atTop {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) :
    Tendsto (weakSwitchTimes e Δ p₀ ε) atTop atTop := by
  have hmono : StrictMono (weakSwitchTimes e Δ p₀ ε) :=
    weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have hdiff := tendsto_weakSwitchTimes_even_sub_odd (e := e) (Δ := Δ) (p₀ := p₀)
    he hΔ hε_pos hε_tendsto
  have heven_top : Tendsto (fun n : ℕ ↦ weakSwitchTimes e Δ p₀ ε (2 * (n + 1))) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hdiff
    have hnn : 0 ≤ weakSwitchTimes e Δ p₀ ε (2 * (n + 1) - 1) := by
      rw [← weakSwitchTimes_zero e Δ p₀ ε]
      exact hmono.monotone (Nat.zero_le _)
    linarith
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp heven_top B).exists
  exact eventually_atTop.mpr ⟨2 * (N + 1), fun m hm ↦ hN.trans (hmono.monotone hm)⟩

/-- Piecewise-constant colonization rate `c(t)` equal to `e + Δ` on `[T_{2k}, T_{2k+1})` and
`e - Δ` elsewhere. -/
noncomputable def weakColonization (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) : ℝ :=
  @ite ℝ (∃ k : ℕ, weakSwitchTimes e Δ p₀ ε (2 * k) ≤ t ∧
      t < weakSwitchTimes e Δ p₀ ε (2 * k + 1))
    (Classical.propDecidable _) (e + Δ) (e - Δ)

/-- Definitional unfolding of `weakColonization`. -/
theorem weakColonization_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    weakColonization e Δ p₀ ε = fun t ↦
      @ite ℝ (∃ k : ℕ, weakSwitchTimes e Δ p₀ ε (2 * k) ≤ t ∧
          t < weakSwitchTimes e Δ p₀ ε (2 * k + 1))
        (Classical.propDecidable _) (e + Δ) (e - Δ) := rfl

/-- Pointwise evaluation of `weakColonization`. -/
@[simp, grind =]
theorem weakColonization_apply (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) :
    weakColonization e Δ p₀ ε t =
      @ite ℝ (∃ k : ℕ, weakSwitchTimes e Δ p₀ ε (2 * k) ≤ t ∧
          t < weakSwitchTimes e Δ p₀ ε (2 * k + 1))
        (Classical.propDecidable _) (e + Δ) (e - Δ) := rfl

/-- Every value of `weakColonization` equals `e + Δ` or `e - Δ`. -/
theorem weakColonization_mem (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) :
    weakColonization e Δ p₀ ε t = e + Δ ∨ weakColonization e Δ p₀ ε t = e - Δ := by
  rw [weakColonization_apply]
  split_ifs <;> simp

/-- Uniform positivity and bounds for `weakColonization` when `0 < Δ < e`. -/
theorem weakColonization_bounds {e Δ : ℝ} (hΔ : 0 < Δ) (hΔe : Δ < e)
    (p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) :
    0 < weakColonization e Δ p₀ ε t ∧
      e - Δ ≤ weakColonization e Δ p₀ ε t ∧ weakColonization e Δ p₀ ε t ≤ e + Δ := by
  rcases weakColonization_mem e Δ p₀ ε t with h | h <;> rw [h] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform bound `|e - weakColonization e Δ p₀ ε t| ≤ Δ` for `0 < Δ`. -/
theorem levinsDiff_weakColonization_abs_le {e Δ : ℝ} (hΔ : 0 < Δ)
    (p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) :
    |levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε) t| ≤ Δ := by
  rw [levinsDiff_apply]
  rcases weakColonization_mem e Δ p₀ ε t with h | h <;> rw [h]
  · rw [show e - (e + Δ) = -Δ by ring, abs_neg, abs_of_pos hΔ]
  · rw [show e - (e - Δ) = Δ by ring, abs_of_pos hΔ]

/-- Borel measurability of `weakColonization`. -/
theorem measurable_weakColonization (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    Measurable (weakColonization e Δ p₀ ε) := by
  classical
  have hset : {t : ℝ | ∃ k : ℕ, weakSwitchTimes e Δ p₀ ε (2 * k) ≤ t ∧
      t < weakSwitchTimes e Δ p₀ ε (2 * k + 1)} =
      ⋃ k : ℕ, Ico (weakSwitchTimes e Δ p₀ ε (2 * k)) (weakSwitchTimes e Δ p₀ ε (2 * k + 1)) := by
    ext t; simp [mem_Ico]
  exact Measurable.ite (hset ▸ MeasurableSet.iUnion fun _ ↦ measurableSet_Ico)
    measurable_const measurable_const

/-- Interval integrability of `weakColonization` on every compact interval. -/
theorem intervalIntegrable_weakColonization (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (weakColonization e Δ p₀ ε) volume a b := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |e| + |Δ|))
    (measurable_weakColonization e Δ p₀ ε).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]
  rcases weakColonization_mem e Δ p₀ ε t with h | h <;> rw [h]
  · exact abs_add_le e Δ
  · simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-Δ)

/-- Interval integrability of `levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)`. -/
theorem intervalIntegrable_levinsDiff_weakColonization (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)) volume a b :=
  intervalIntegrable_const.sub (intervalIntegrable_weakColonization e Δ p₀ ε a b)

/-- Evaluation of `weakColonization` on `[T_{2k}, T_{2k+1})`. -/
theorem weakColonization_eq_add_of_mem_Ico (e Δ p₀ : ℝ) (ε : ℕ → ℝ)
    {k : ℕ} {t : ℝ} (ht₁ : weakSwitchTimes e Δ p₀ ε (2 * k) ≤ t)
    (ht₂ : t < weakSwitchTimes e Δ p₀ ε (2 * k + 1)) :
    weakColonization e Δ p₀ ε t = e + Δ := by
  rw [weakColonization_apply]; split_ifs with h
  · rfl
  · exact absurd ⟨k, ht₁, ht₂⟩ h

/-- Evaluation of `weakColonization` on `[T_{2k+1}, T_{2k+2})` when `weakSwitchTimes` is
monotone. -/
theorem weakColonization_eq_sub_of_mem_Ico {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {k : ℕ} {t : ℝ}
    (ht₁ : weakSwitchTimes e Δ p₀ ε (2 * k + 1) ≤ t)
    (ht₂ : t < weakSwitchTimes e Δ p₀ ε (2 * k + 2)) :
    weakColonization e Δ p₀ ε t = e - Δ := by
  rw [weakColonization_apply]; split_ifs with h
  · exfalso; rcases h with ⟨j, hj₁, hj₂⟩
    rcases le_or_gt j k with hjk | hjk
    · have := hmono.monotone (show 2 * j + 1 ≤ 2 * k + 1 by omega); linarith
    · have := hmono.monotone (show 2 * k + 2 ≤ 2 * j by omega); linarith
  · rfl

/-- Parity-indexed evaluation of `weakColonization` on `[T_n, T_{n+1})`. -/
theorem weakColonization_eq_of_mem_Ico {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) :
    weakColonization e Δ p₀ ε t = if Even n then e + Δ else e - Δ := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    split_ifs with hev
    · rw [hn] at ht; exact weakColonization_eq_add_of_mem_Ico e Δ p₀ ε ht.1 ht.2
    · exact absurd (by rw [hn]; exact even_two_mul k) hev
  · have hn : n = 2 * k + 1 := by omega
    split_ifs with hev
    · exfalso; rw [hn] at hev; simp at hev
    · rw [hn] at ht
      exact weakColonization_eq_sub_of_mem_Ico hmono ht.1 (by simpa [add_assoc] using ht.2)

/-- Target node values `u(T_n)` of the reciprocal solution `u = p⁻¹` at the switching times. -/
noncomputable def weakNodeVal (e Δ p₀ : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => p₀⁻¹
  | n + 1 => if Even n then (e + Δ) / Δ + ε (n + 1) else (ε (n + 1))⁻¹

/-- Definitional unfolding of `weakNodeVal`. -/
theorem weakNodeVal_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    weakNodeVal e Δ p₀ ε n =
      match n with
      | 0 => p₀⁻¹
      | m + 1 => if Even m then (e + Δ) / Δ + ε (m + 1) else (ε (m + 1))⁻¹ := by
  cases n <;> rfl

/-- Initial node value `u(T_0) = p₀⁻¹`. -/
@[simp, grind =]
theorem weakNodeVal_zero (e Δ p₀ : ℝ) (ε : ℕ → ℝ) : weakNodeVal e Δ p₀ ε 0 = p₀⁻¹ := rfl

/-- Node value at positive even indices `u(T_{2n}) = ε_{2n}⁻¹` for `n ≥ 1`. -/
theorem weakNodeVal_two_mul (e Δ p₀ : ℝ) (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weakNodeVal e Δ p₀ ε (2 * n) = (ε (2 * n))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; change (if Even (2 * m + 1) then _ else _) = _
  split_ifs with h
  · simp at h
  · rfl

/-- Node value at odd indices `u(T_{2n-1}) = (e + Δ) / Δ + ε_{2n-1}` for `n ≥ 1`. -/
theorem weakNodeVal_two_mul_sub_one (e Δ p₀ : ℝ) (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weakNodeVal e Δ p₀ ε (2 * n - 1) = (e + Δ) / Δ + ε (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; change (if Even (2 * m) then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd (even_two_mul m) h

/-- Smooth branch formula for the reciprocal solution on the `n`-th switching interval. -/
noncomputable def weakPersistenceBranch (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if Even n then
    (e + Δ) / Δ + (weakNodeVal e Δ p₀ ε n - (e + Δ) / Δ) *
      Real.exp (-Δ * (t - weakSwitchTimes e Δ p₀ ε n))
  else
    -(e - Δ) / Δ + (weakNodeVal e Δ p₀ ε n + (e - Δ) / Δ) *
      Real.exp (Δ * (t - weakSwitchTimes e Δ p₀ ε n))

/-- Definitional unfolding of `weakPersistenceBranch`. -/
theorem weakPersistenceBranch_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    weakPersistenceBranch e Δ p₀ ε n = fun t ↦
      if Even n then
        (e + Δ) / Δ + (weakNodeVal e Δ p₀ ε n - (e + Δ) / Δ) *
          Real.exp (-Δ * (t - weakSwitchTimes e Δ p₀ ε n))
      else
        -(e - Δ) / Δ + (weakNodeVal e Δ p₀ ε n + (e - Δ) / Δ) *
          Real.exp (Δ * (t - weakSwitchTimes e Δ p₀ ε n)) := rfl

/-- Pointwise evaluation of `weakPersistenceBranch`. -/
@[simp, grind =]
theorem weakPersistenceBranch_apply (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    weakPersistenceBranch e Δ p₀ ε n t =
      if Even n then
        (e + Δ) / Δ + (weakNodeVal e Δ p₀ ε n - (e + Δ) / Δ) *
          Real.exp (-Δ * (t - weakSwitchTimes e Δ p₀ ε n))
      else
        -(e - Δ) / Δ + (weakNodeVal e Δ p₀ ε n + (e - Δ) / Δ) *
          Real.exp (Δ * (t - weakSwitchTimes e Δ p₀ ε n)) := rfl

/-- Explicit reciprocal solution `u(t)` of `u' = (e - c(t)) u + c(t)` for the piecewise-constant
colonization regime. -/
noncomputable def weakPersistenceInvSol (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) : ℝ :=
  @dite ℝ (∃ n : ℕ, weakSwitchTimes e Δ p₀ ε n ≤ t ∧
      t < weakSwitchTimes e Δ p₀ ε (n + 1))
    (Classical.propDecidable _)
    (fun h ↦ weakPersistenceBranch e Δ p₀ ε (Classical.choose h) t)
    (fun _ ↦ p₀⁻¹)

/-- Definitional unfolding of `weakPersistenceInvSol`. -/
theorem weakPersistenceInvSol_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    weakPersistenceInvSol e Δ p₀ ε = fun t ↦
      @dite ℝ (∃ n : ℕ, weakSwitchTimes e Δ p₀ ε n ≤ t ∧
          t < weakSwitchTimes e Δ p₀ ε (n + 1))
        (Classical.propDecidable _)
        (fun h ↦ weakPersistenceBranch e Δ p₀ ε (Classical.choose h) t)
        (fun _ ↦ p₀⁻¹) := rfl

/-- Explicit metapopulation solution `p(t) = (u(t))⁻¹` for the piecewise-constant weak persistence
construction. -/
noncomputable def weakPersistenceSol (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) : ℝ :=
  (weakPersistenceInvSol e Δ p₀ ε t)⁻¹

/-- Definitional unfolding of `weakPersistenceSol`. -/
theorem weakPersistenceSol_def (e Δ p₀ : ℝ) (ε : ℕ → ℝ) :
    weakPersistenceSol e Δ p₀ ε = fun t ↦ (weakPersistenceInvSol e Δ p₀ ε t)⁻¹ := rfl

/-- Pointwise evaluation of `weakPersistenceSol`. -/
@[simp, grind =]
theorem weakPersistenceSol_apply (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (t : ℝ) :
    weakPersistenceSol e Δ p₀ ε t = (weakPersistenceInvSol e Δ p₀ ε t)⁻¹ := rfl

/-- On `[T_n, T_{n+1})`, `weakPersistenceInvSol` agrees with the `n`-th smooth branch whenever
`weakSwitchTimes` is strictly increasing. -/
theorem weakPersistenceInvSol_eq_branch_of_mem_Ico {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {n : ℕ} {t : ℝ}
    (ht₁ : weakSwitchTimes e Δ p₀ ε n ≤ t) (ht₂ : t < weakSwitchTimes e Δ p₀ ε (n + 1)) :
    weakPersistenceInvSol e Δ p₀ ε t = weakPersistenceBranch e Δ p₀ ε n t := by
  rw [weakPersistenceInvSol_def]
  dsimp only
  split_ifs with h
  · have hm_eq : Classical.choose h = n := by
      have hm := Classical.choose_spec h
      have h1 : Classical.choose h < n + 1 := hmono.lt_iff_lt.mp (hm.1.trans_lt ht₂)
      have h2 : n < Classical.choose h + 1 := hmono.lt_iff_lt.mp (ht₁.trans_lt hm.2)
      omega
    rw [hm_eq]
  · exact absurd ⟨n, ht₁, ht₂⟩ h

/-- Value of `weakPersistenceInvSol` at any switching time `T_n`. -/
theorem weakPersistenceInvSol_at_switch {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) (n : ℕ) :
    weakPersistenceInvSol e Δ p₀ ε (weakSwitchTimes e Δ p₀ ε n) = weakNodeVal e Δ p₀ ε n := by
  rw [weakPersistenceInvSol_eq_branch_of_mem_Ico hmono le_rfl (hmono (Nat.lt_succ_self n)),
    weakPersistenceBranch_apply]
  split_ifs
  · simp
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring

/-- Initial value `u(0) = p₀⁻¹` when `weakSwitchTimes` is strictly increasing. -/
theorem weakPersistenceInvSol_zero {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) :
    weakPersistenceInvSol e Δ p₀ ε 0 = p₀⁻¹ := by
  simpa only [weakSwitchTimes_zero, weakNodeVal_zero] using weakPersistenceInvSol_at_switch hmono 0

/-- Even-index switching values `u(T_{2n}) = ε_{2n}⁻¹` for `n ≥ 1`. -/
theorem weakPersistenceInvSol_even_time {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {n : ℕ} (hn : 1 ≤ n) :
    weakPersistenceInvSol e Δ p₀ ε (weakSwitchTimes e Δ p₀ ε (2 * n)) = (ε (2 * n))⁻¹ :=
  (weakPersistenceInvSol_at_switch hmono (2 * n)).trans (weakNodeVal_two_mul e Δ p₀ ε hn)

/-- Odd-index switching values `u(T_{2n-1}) = (e + Δ) / Δ + ε_{2n-1}` for `n ≥ 1`. -/
theorem weakPersistenceInvSol_odd_time {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {n : ℕ} (hn : 1 ≤ n) :
    weakPersistenceInvSol e Δ p₀ ε (weakSwitchTimes e Δ p₀ ε (2 * n - 1)) =
      (e + Δ) / Δ + ε (2 * n - 1) :=
  (weakPersistenceInvSol_at_switch hmono (2 * n - 1)).trans
    (weakNodeVal_two_mul_sub_one e Δ p₀ ε hn)

/-- Endpoint matching: the `n`-th smooth branch evaluates to `weakNodeVal ... (n + 1)` at
`T_{n+1}`. -/
theorem weakPersistenceBranch_succ_switch {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hp₀ : 0 < p₀)
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    weakPersistenceBranch e Δ p₀ ε n (weakSwitchTimes e Δ p₀ ε (n + 1)) =
      weakNodeVal e Δ p₀ ε (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hε1 : 0 < ε 1 := hε_pos 1 le_rfl
    have hdiff_pos : 0 < p₀⁻¹ - (e + Δ) / Δ := hε1.trans hodd1
    have harg_pos : 0 < (ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ) :=
      mul_pos (inv_pos.mpr hε1) hdiff_pos
    rw [weakPersistenceBranch_apply]
    split_ifs with hev
    · rw [weakSwitchTimes_zero, weakSwitchTimes_one, sub_zero,
        weakNodeVal_two_mul_sub_one e Δ p₀ ε le_rfl, show (2 * 1 - 1 : ℕ) = 1 by omega,
        weakNodeVal_zero,
        show -Δ * (Δ⁻¹ * Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ))) =
          -Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ)) by field_simp [hΔ.ne'],
        Real.exp_neg, Real.exp_log harg_pos, mul_inv, inv_inv, mul_left_comm,
        mul_inv_cancel₀ hdiff_pos.ne', mul_one]
    · simp at hev
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_pos : 1 ≤ m := by omega
      have hn_eq : n = 2 * m := by omega
      have hε_even : 0 < ε (2 * m) := hε_pos (2 * m) (by omega)
      have hε_odd : 0 < ε (2 * m + 1) := hε_pos (2 * m + 1) (by omega)
      have hε_prev : 0 < ε (2 * m - 1) := hε_pos (2 * m - 1) (by omega)
      have hlig_m := hlig m hm_pos
      have hratio := ligadura_ratio_gt_one he hΔ hε_prev hε_even hlig_m
      rw [one_lt_div (by positivity)] at hratio
      have hid : (e + Δ) / Δ = 2 * e / Δ - (e - Δ) / Δ := by field_simp [hΔ.ne']; ring
      have hdiff_pos : 0 < (ε (2 * m))⁻¹ - (e + Δ) / Δ := by linarith
      have harg_pos : 0 < (ε (2 * m + 1))⁻¹ * ((ε (2 * m))⁻¹ - (e + Δ) / Δ) :=
        mul_pos (inv_pos.mpr hε_odd) hdiff_pos
      rw [hn_eq, weakPersistenceBranch_apply]
      split_ifs with hev
      · rw [weakNodeVal_two_mul e Δ p₀ ε hm_pos, weakSwitchTimes_two_mul_add_one e Δ p₀ ε hm_pos,
          add_sub_cancel_left,
          show -Δ * (Δ⁻¹ * Real.log ((ε (2 * m + 1))⁻¹ * ((ε (2 * m))⁻¹ - (e + Δ) / Δ))) =
            -Real.log ((ε (2 * m + 1))⁻¹ * ((ε (2 * m))⁻¹ - (e + Δ) / Δ)) by
            field_simp [hΔ.ne'],
          Real.exp_neg, Real.exp_log harg_pos,
          show 2 * m + 1 = 2 * (m + 1) - 1 by omega,
          weakNodeVal_two_mul_sub_one e Δ p₀ ε (by omega),
          mul_inv, inv_inv, mul_left_comm, mul_inv_cancel₀ hdiff_pos.ne', mul_one]
      · exact absurd (even_two_mul m) hev
    · have hn_eq : n = 2 * (m + 1) - 1 := by omega
      have hε_even : 0 < ε (2 * (m + 1)) := hε_pos (2 * (m + 1)) (by omega)
      have hε_odd : 0 < ε (2 * (m + 1) - 1) := hε_pos (2 * (m + 1) - 1) (by omega)
      have hlig_m := hlig (m + 1) (by omega)
      have hden_pos : 0 < ε (2 * (m + 1) - 1) + 2 * e / Δ := by positivity
      have hratio : 1 < ((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
          (ε (2 * (m + 1) - 1) + 2 * e / Δ) :=
        ligadura_ratio_gt_one he hΔ hε_odd hε_even hlig_m
      have hnum_pos : 0 < (ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ := by
        rw [one_lt_div hden_pos] at hratio; linarith
      have harg_pos : 0 < ((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
          (ε (2 * (m + 1) - 1) + 2 * e / Δ) := div_pos hnum_pos hden_pos
      have hnot_even : ¬ Even (2 * (m + 1) - 1) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; simp
      rw [hn_eq, weakPersistenceBranch_apply]
      split_ifs
      rw [weakNodeVal_two_mul_sub_one e Δ p₀ ε (by omega),
        show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega,
        weakSwitchTimes_two_mul e Δ p₀ ε (by omega), add_sub_cancel_left,
        show Δ * (Δ⁻¹ * Real.log (((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
            (ε (2 * (m + 1) - 1) + 2 * e / Δ))) =
          Real.log (((ε (2 * (m + 1)))⁻¹ + (e - Δ) / Δ) /
            (ε (2 * (m + 1) - 1) + 2 * e / Δ)) by field_simp [hΔ.ne'],
        Real.exp_log harg_pos, weakNodeVal_two_mul e Δ p₀ ε (by omega)]
      have hsum : (e + Δ) / Δ + ε (2 * (m + 1) - 1) + (e - Δ) / Δ =
          ε (2 * (m + 1) - 1) + 2 * e / Δ := by
        field_simp [hΔ.ne']; ring
      rw [hsum, mul_div_cancel₀ _ hden_pos.ne']
      ring

/-- Agreement of `weakPersistenceInvSol` with the `n`-th smooth branch on the closed interval
`[T_n, T_{n+1}]`. -/
theorem weakPersistenceInvSol_eqOn_Icc {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    EqOn (weakPersistenceInvSol e Δ p₀ ε) (weakPersistenceBranch e Δ p₀ ε n)
      (Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) := by
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [weakPersistenceInvSol_at_switch hmono (n + 1),
      weakPersistenceBranch_succ_switch he hΔ hp₀ hε_pos hlig hodd1 n]
  · exact weakPersistenceInvSol_eq_branch_of_mem_Ico hmono ht.1 hlt

private lemma continuous_weakPersistenceBranch (e Δ p₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    Continuous (weakPersistenceBranch e Δ p₀ ε n) := by
  rw [weakPersistenceBranch_def]
  split_ifs
  · exact continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  · exact continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))

private lemma exists_switch_interval {T : ℕ → ℝ} (hT0 : T 0 = 0)
    (htend : Tendsto T atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, T n ≤ t ∧ t < T (n + 1) := by
  classical
  have hne : ∃ N : ℕ, t < T N := (tendsto_atTop.mp htend (t + 1)).exists.imp fun N hN ↦ by linarith
  let m := Nat.find hne
  have hm : t < T m := Nat.find_spec hne
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, hT0] at hm
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hfind := Nat.find_min hne (m := m - 1) (by omega)
    exact hfind hlt
  · simpa only [Nat.sub_add_cancel hm_pos] using hm

/-- Continuity of the reciprocal solution `weakPersistenceInvSol` on `[0, ∞)`. -/
theorem weakPersistenceInvSol_continuousOn_Ici {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) :
    ContinuousOn (weakPersistenceInvSol e Δ p₀ ε) (Ici 0) := by
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have htend := tendsto_weakSwitchTimes_atTop he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  intro t ht
  obtain ⟨n, hn₁, hn₂⟩ := exists_switch_interval (weakSwitchTimes_zero e Δ p₀ ε) htend ht
  rcases eq_or_lt_of_le hn₁ with h_eq | h_lt
  · subst h_eq
    rcases n with _ | m
    · have hc : ContinuousWithinAt (weakPersistenceBranch e Δ p₀ ε 0) (Ici 0)
          (weakSwitchTimes e Δ p₀ ε 0) :=
        (continuous_weakPersistenceBranch e Δ p₀ ε 0).continuousWithinAt
      have hnhds : Icc (weakSwitchTimes e Δ p₀ ε 0) (weakSwitchTimes e Δ p₀ ε 1) ∈
          𝓝[Ici (0 : ℝ)] (weakSwitchTimes e Δ p₀ ε 0) := by
        rw [weakSwitchTimes_zero]
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (weakSwitchTimes e Δ p₀ ε 1), isOpen_Iio.mem_nhds (by simpa using hn₂), ?_⟩
        intro x hx
        exact ⟨hx.2, hx.1.le⟩
      exact hc.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun x hx ↦
          weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd 0 hx)
        (weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd 0
          ⟨le_rfl, (hmono (Nat.zero_lt_one)).le⟩)
    · have hcL : ContinuousWithinAt (weakPersistenceInvSol e Δ p₀ ε)
          (Icc (weakSwitchTimes e Δ p₀ ε m) (weakSwitchTimes e Δ p₀ ε (m + 1)))
          (weakSwitchTimes e Δ p₀ ε (m + 1)) :=
        ((continuous_weakPersistenceBranch e Δ p₀ ε m).continuousOn.congr
          (weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd m))
          _ ⟨(hmono (Nat.lt_succ_self m)).le, le_rfl⟩
      have hcR : ContinuousWithinAt (weakPersistenceInvSol e Δ p₀ ε)
          (Icc (weakSwitchTimes e Δ p₀ ε (m + 1)) (weakSwitchTimes e Δ p₀ ε (m + 2)))
          (weakSwitchTimes e Δ p₀ ε (m + 1)) :=
        ((continuous_weakPersistenceBranch e Δ p₀ ε (m + 1)).continuousOn.congr
          (weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd (m + 1)))
          _ ⟨le_rfl, (hmono (Nat.lt_succ_self (m + 1))).le⟩
      have hU : Icc (weakSwitchTimes e Δ p₀ ε m) (weakSwitchTimes e Δ p₀ ε (m + 1)) ∪
          Icc (weakSwitchTimes e Δ p₀ ε (m + 1)) (weakSwitchTimes e Δ p₀ ε (m + 2)) ∈
          𝓝 (weakSwitchTimes e Δ p₀ ε (m + 1)) := by
        refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds
          ⟨hmono (Nat.lt_succ_self m), hmono (Nat.lt_succ_self (m + 1))⟩) ?_
        intro x hx
        rcases le_or_gt x (weakSwitchTimes e Δ p₀ ε (m + 1)) with hxm | hxm
        · exact Or.inl ⟨hx.1.le, hxm⟩
        · exact Or.inr ⟨hxm.le, hx.2.le⟩
      exact ((hcL.union hcR).continuousAt hU).continuousWithinAt
  · have hc : ContinuousAt (weakPersistenceBranch e Δ p₀ ε n) t :=
      (continuous_weakPersistenceBranch e Δ p₀ ε n).continuousAt
    have hnhds : Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1)) ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨h_lt, hn₂⟩) Ioo_subset_Icc_self
    exact (hc.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun x hx ↦
      weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
        n hx)).continuousWithinAt

/-- Strict antitone decay of `weakPersistenceInvSol` on each even switching interval
`[T_{2k}, T_{2k+1}]`. -/
theorem weakPersistenceInvSol_strictAntiOn_even {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (k : ℕ) :
    StrictAntiOn (weakPersistenceInvSol e Δ p₀ ε)
      (Icc (weakSwitchTimes e Δ p₀ ε (2 * k)) (weakSwitchTimes e Δ p₀ ε (2 * k + 1))) := by
  have heq := weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd (2 * k)
  have hcoeff : 0 < weakNodeVal e Δ p₀ ε (2 * k) - (e + Δ) / Δ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [mul_zero, weakNodeVal_zero]; exact (hε_pos 1 le_rfl).trans hodd1
    · rw [weakNodeVal_two_mul e Δ p₀ ε hk_pos]
      exact (hε_pos (2 * k + 1) (by omega)).trans (hodd k hk_pos)
  intro x hx y hy hxy
  rw [heq hx, heq hy, weakPersistenceBranch_apply, weakPersistenceBranch_apply]
  split_ifs with hev
  · have hexp : Real.exp (-Δ * (y - weakSwitchTimes e Δ p₀ ε (2 * k))) <
        Real.exp (-Δ * (x - weakSwitchTimes e Δ p₀ ε (2 * k))) := by
      rw [Real.exp_lt_exp]; nlinarith
    linarith [mul_lt_mul_of_pos_left hexp hcoeff]
  · exact absurd (even_two_mul k) hev

/-- Strict monotone growth of `weakPersistenceInvSol` on each odd switching interval
`[T_{2k+1}, T_{2k+2}]`. -/
theorem weakPersistenceInvSol_strictMonoOn_odd {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (k : ℕ) :
    StrictMonoOn (weakPersistenceInvSol e Δ p₀ ε)
      (Icc (weakSwitchTimes e Δ p₀ ε (2 * k + 1)) (weakSwitchTimes e Δ p₀ ε (2 * k + 2))) := by
  have heq := weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd (2 * k + 1)
  have hcoeff : 0 < weakNodeVal e Δ p₀ ε (2 * k + 1) + (e - Δ) / Δ := by
    rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega, weakNodeVal_two_mul_sub_one e Δ p₀ ε (by omega)]
    have := hε_pos (2 * (k + 1) - 1) (by omega)
    have hsum : (e + Δ) / Δ + ε (2 * (k + 1) - 1) + (e - Δ) / Δ =
        ε (2 * (k + 1) - 1) + 2 * e / Δ := by field_simp [hΔ.ne']; ring
    rw [hsum]; positivity
  intro x hx y hy hxy
  rw [heq hx, heq hy, weakPersistenceBranch_apply, weakPersistenceBranch_apply]
  split_ifs with hev
  · simp at hev
  · have hexp : Real.exp (Δ * (x - weakSwitchTimes e Δ p₀ ε (2 * k + 1))) <
        Real.exp (Δ * (y - weakSwitchTimes e Δ p₀ ε (2 * k + 1))) := by
      rw [Real.exp_lt_exp]; nlinarith
    linarith [mul_lt_mul_of_pos_left hexp hcoeff]

/-- Global strict lower bound `(e + Δ) / Δ < weakPersistenceInvSol ... t` for all `t ≥ 0`. -/
theorem weakPersistenceInvSol_gt_limit {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    (e + Δ) / Δ < weakPersistenceInvSol e Δ p₀ ε t := by
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have htend := tendsto_weakSwitchTimes_atTop he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  obtain ⟨n, hn₁, hn₂⟩ := exists_switch_interval (weakSwitchTimes_zero e Δ p₀ ε) htend ht
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn_eq : n = 2 * k := by omega
    rw [hn_eq] at hn₁ hn₂
    have hanti := (weakPersistenceInvSol_strictAntiOn_even he hΔ hΔe hp₀ hp₀_lt hε_pos hlig
      hodd1 hodd k).antitoneOn
    have hle : weakPersistenceInvSol e Δ p₀ ε (weakSwitchTimes e Δ p₀ ε (2 * k + 1)) ≤
        weakPersistenceInvSol e Δ p₀ ε t :=
      hanti ⟨hn₁, hn₂.le⟩ ⟨(hmono (Nat.lt_succ_self (2 * k))).le, le_rfl⟩ hn₂.le
    have hval := weakPersistenceInvSol_odd_time hmono (n := k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hval
    have hε := hε_pos (2 * k + 1) (by omega)
    linarith
  · have hn_eq : n = 2 * k + 1 := by omega
    rw [hn_eq] at hn₁ hn₂
    have hinc := (weakPersistenceInvSol_strictMonoOn_odd he hΔ hΔe hp₀ hp₀_lt hε_pos hlig
      hodd1 hodd k).monotoneOn
    have hle : weakPersistenceInvSol e Δ p₀ ε (weakSwitchTimes e Δ p₀ ε (2 * k + 1)) ≤
        weakPersistenceInvSol e Δ p₀ ε t :=
      hinc ⟨le_rfl, (hmono (Nat.lt_succ_self (2 * k + 1))).le⟩ ⟨hn₁, hn₂.le⟩ hn₁
    have hval := weakPersistenceInvSol_odd_time hmono (n := k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hval
    have hε := hε_pos (2 * k + 1) (by omega)
    linarith

/-- Global bounds `0 < p(t) < Δ / (e + Δ) < 1` for `weakPersistenceSol` on `[0, ∞)`. -/
theorem weakPersistenceSol_bounds {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < weakPersistenceSol e Δ p₀ ε t ∧
      weakPersistenceSol e Δ p₀ ε t < Δ / (e + Δ) ∧ Δ / (e + Δ) < 1 := by
  have hu := weakPersistenceInvSol_gt_limit he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
    hodd1 hodd ht
  have hlim_pos : 0 < (e + Δ) / Δ := by positivity
  have hp_pos : 0 < weakPersistenceSol e Δ p₀ ε t :=
    inv_pos.mpr (hlim_pos.trans hu)
  have hp_lt : weakPersistenceSol e Δ p₀ ε t < Δ / (e + Δ) := by
    rw [weakPersistenceSol_apply, ← inv_div]
    exact (inv_lt_inv₀ (hlim_pos.trans hu) hlim_pos).mpr hu
  have hfrac_lt : Δ / (e + Δ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨hp_pos, hp_lt, hfrac_lt⟩

/-- Continuity of `weakPersistenceSol` on `[0, ∞)`. -/
theorem weakPersistenceSol_continuousOn_Ici {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) :
    ContinuousOn (weakPersistenceSol e Δ p₀ ε) (Ici 0) := by
  refine (weakPersistenceInvSol_continuousOn_Ici he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
    hodd1 hodd).inv₀ fun t ht ↦ ?_
  exact ((by positivity : (0 : ℝ) < (e + Δ) / Δ).trans
    (weakPersistenceInvSol_gt_limit he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
      hodd1 hodd ht)).ne'

private lemma weakPersistenceBranch_hasDerivAt {e Δ p₀ : ℝ} (hΔ : Δ ≠ 0) (ε : ℕ → ℝ)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (weakPersistenceBranch e Δ p₀ ε n)
      ((if Even n then -Δ else Δ) * weakPersistenceBranch e Δ p₀ ε n t +
        if Even n then e + Δ else e - Δ) t := by
  rw [weakPersistenceBranch_def]
  split_ifs with hev
  · have hlin : HasDerivAt (fun x ↦ -Δ * (x - weakSwitchTimes e Δ p₀ ε n)) (-Δ) t := by
      simpa only [id_eq, sub_zero, mul_one] using
        ((hasDerivAt_id t).fun_sub (hasDerivAt_const t _)).const_mul (-Δ)
    have hd : HasDerivAt (fun x ↦ (e + Δ) / Δ +
        (weakNodeVal e Δ p₀ ε n - (e + Δ) / Δ) *
          Real.exp (-Δ * (x - weakSwitchTimes e Δ p₀ ε n)))
        ((weakNodeVal e Δ p₀ ε n - (e + Δ) / Δ) *
          (Real.exp (-Δ * (t - weakSwitchTimes e Δ p₀ ε n)) * (-Δ))) t :=
      (hlin.exp.const_mul _).const_add _
    refine hd.congr_deriv ?_
    field_simp [hΔ]; ring
  · have hlin : HasDerivAt (fun x ↦ Δ * (x - weakSwitchTimes e Δ p₀ ε n)) Δ t := by
      simpa only [id_eq, sub_zero, mul_one] using
        ((hasDerivAt_id t).fun_sub (hasDerivAt_const t _)).const_mul Δ
    have hd : HasDerivAt (fun x ↦ -(e - Δ) / Δ +
        (weakNodeVal e Δ p₀ ε n + (e - Δ) / Δ) *
          Real.exp (Δ * (x - weakSwitchTimes e Δ p₀ ε n)))
        ((weakNodeVal e Δ p₀ ε n + (e - Δ) / Δ) *
          (Real.exp (Δ * (t - weakSwitchTimes e Δ p₀ ε n)) * Δ)) t :=
      (hlin.exp.const_mul _).const_add _
    refine hd.congr_deriv ?_
    field_simp [hΔ]; ring

/-- Closed-interval ODE satisfaction for `weakPersistenceInvSol` on `[T_n, T_{n+1}]`. -/
theorem weakPersistenceInvSol_hasDerivWithinAt_Icc {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    ∀ t ∈ Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1)),
      HasDerivWithinAt (weakPersistenceInvSol e Δ p₀ ε)
        ((if Even n then -Δ else Δ) * weakPersistenceInvSol e Δ p₀ ε t +
          if Even n then e + Δ else e - Δ)
        (Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) t := by
  intro t ht
  have heq := weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd n
  have hd := (weakPersistenceBranch_hasDerivAt (e := e) (p₀ := p₀) hΔ.ne' ε n t).hasDerivWithinAt
    (s := Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1)))
  refine (hd.congr heq (heq ht)).congr_deriv ?_
  rw [heq ht]

/-- Closed-interval Levins ODE satisfaction for `weakPersistenceSol` on `[T_n, T_{n+1}]` with the
regime's constant colonization rate. -/
theorem weakPersistenceSol_hasDerivWithinAt_Icc {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    ∀ t ∈ Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1)),
      HasDerivWithinAt (weakPersistenceSol e Δ p₀ ε)
        ((if Even n then e + Δ else e - Δ) * weakPersistenceSol e Δ p₀ ε t *
            (1 - weakPersistenceSol e Δ p₀ ε t) -
          e * weakPersistenceSol e Δ p₀ ε t)
        (Icc (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) t := by
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  intro t ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ weakSwitchTimes e Δ p₀ ε n := by
      rw [← weakSwitchTimes_zero e Δ p₀ ε]; exact hmono.monotone (Nat.zero_le n)
    exact this.trans ht.1
  have hu_ne : weakPersistenceInvSol e Δ p₀ ε t ≠ 0 :=
    ((by positivity : (0 : ℝ) < (e + Δ) / Δ).trans
      (weakPersistenceInvSol_gt_limit he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
        hodd1 hodd ht0)).ne'
  have hdu := weakPersistenceInvSol_hasDerivWithinAt_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig
    hodd1 hodd n t ht
  refine (hdu.inv hu_ne).congr_deriv ?_
  rw [weakPersistenceSol_apply]
  split_ifs <;> field_simp [hu_ne] <;> ring

/-- Half-open interval Levins ODE satisfaction `IsLevinsSolOn` on `[T_n, T_{n+1})`. -/
theorem weakPersistenceSol_isLevinsSolOn_Ico {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    IsLevinsSolOn (weakColonization e Δ p₀ ε) (fun _ ↦ e) (weakPersistenceSol e Δ p₀ ε)
      (Ico (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) := by
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  intro t ht
  have hd := (weakPersistenceSol_hasDerivWithinAt_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
    hodd1 hodd n t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self
  refine hd.congr_deriv ?_
  rw [weakColonization_eq_of_mem_Ico hmono ht]

/-- Open interval Levins ODE satisfaction `IsLevinsSolOn` on `(T_n, T_{n+1})`. -/
theorem weakPersistenceSol_isLevinsSolOn_Ioo {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) (n : ℕ) :
    IsLevinsSolOn (weakColonization e Δ p₀ ε) (fun _ ↦ e) (weakPersistenceSol e Δ p₀ ε)
      (Ioo (weakSwitchTimes e Δ p₀ ε n) (weakSwitchTimes e Δ p₀ ε (n + 1))) :=
  (weakPersistenceSol_isLevinsSolOn_Ico he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
    hodd1 hodd n).mono Ioo_subset_Ico_self

private lemma integral_levinsDiff_weakColonization_subinterval {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (hmono : StrictMono (weakSwitchTimes e Δ p₀ ε)) {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (ha : weakSwitchTimes e Δ p₀ ε n ≤ a) (hb : b ≤ weakSwitchTimes e Δ p₀ ε (n + 1)) :
    ∫ r in a..b, levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε) r =
      (if Even n then -Δ else Δ) * (b - a) := by
  have hcongr : ∫ r in a..b, levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε) r =
      ∫ _ in a..b, (if Even n then -Δ else Δ) :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun r hr ↦ by
      rw [levinsDiff_apply,
        weakColonization_eq_of_mem_Ico hmono ⟨ha.trans hr.1.le, hr.2.trans_le hb⟩]
      split_ifs <;> ring
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Global variation-of-constants integral identity for `weakPersistenceInvSol` on `[0, ∞)`. -/
theorem weakPersistenceInvSol_eq_variation_of_constants {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    weakPersistenceInvSol e Δ p₀ ε t =
      levinsTransition (fun _ ↦ e) (weakColonization e Δ p₀ ε) t 0 * p₀⁻¹ +
        ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) (weakColonization e Δ p₀ ε) t s *
          weakColonization e Δ p₀ ε s := by
  let T := weakSwitchTimes e Δ p₀ ε
  let c := weakColonization e Δ p₀ ε
  let d := levinsDiff (fun _ ↦ e) c
  let u := weakPersistenceInvSol e Δ p₀ ε
  have hmono : StrictMono T :=
    weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have htend : Tendsto T atTop atTop :=
    tendsto_weakSwitchTimes_atTop he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  have hd_int : ∀ x y : ℝ, IntervalIntegrable d volume x y :=
    intervalIntegrable_levinsDiff_weakColonization e Δ p₀ ε
  have hc_int : ∀ x y : ℝ, IntervalIntegrable c volume x y :=
    intervalIntegrable_weakColonization e Δ p₀ ε
  have hprim_cont : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, d r) := by
    rw [Metric.continuous_iff]
    intro s δ hδ
    refine ⟨δ / (Δ + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left (hd_int 0 x) (hd_int 0 s)]
    have hbd : |∫ r in s..x, d r| ≤ Δ * |x - s| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ by
        rw [Real.norm_eq_abs]
        exact levinsDiff_weakColonization_abs_le hΔ p₀ ε r
    rw [Real.dist_eq] at hx
    calc |∫ r in s..x, d r| ≤ Δ * |x - s| := hbd
      _ < Δ * (δ / (Δ + 1)) := mul_lt_mul_of_pos_left hx hΔ
      _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have htrans_cont : Continuous (fun s : ℝ ↦ levinsTransition (fun _ ↦ e) c t s) := by
    have heq : (fun s : ℝ ↦ levinsTransition (fun _ ↦ e) c t s) =
        fun s : ℝ ↦ Real.exp ((∫ r in (0 : ℝ)..t, d r) - ∫ r in (0 : ℝ)..s, d r) := by
      ext s
      rw [levinsTransition_apply]
      congr 1
      exact (intervalIntegral.integral_interval_sub_left (hd_int 0 t) (hd_int 0 s)).symm
    rw [heq]
    exact Real.continuous_exp.comp (continuous_const.sub hprim_cont)
  have hint_prod : ∀ x y : ℝ,
      IntervalIntegrable (fun s ↦ levinsTransition (fun _ ↦ e) c t s * c s) volume x y :=
    fun x y ↦ (hc_int x y).continuousOn_mul htrans_cont.continuousOn
  have hpiece : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → T n ≤ a → b ≤ T (n + 1) →
      ∫ s in a..b, levinsTransition (fun _ ↦ e) c t s * c s =
        levinsTransition (fun _ ↦ e) c t b * u b - levinsTransition (fun _ ↦ e) c t a * u a := by
    intro n a b hab ha hb
    let d_n : ℝ := if Even n then -Δ else Δ
    let c_n : ℝ := if Even n then e + Δ else e - Δ
    have htrans_eq : EqOn (fun s ↦ levinsTransition (fun _ ↦ e) c t s)
        (fun s ↦ levinsTransition (fun _ ↦ e) c t a * Real.exp (-d_n * (s - a))) (Icc a b) := by
      intro s hs
      have hs_int : ∫ r in a..s, d r = d_n * (s - a) :=
        integral_levinsDiff_weakColonization_subinterval hmono hs.1 ha (hs.2.trans hb)
      have hsplit : ∫ r in s..t, d r = (∫ r in a..t, d r) - ∫ r in a..s, d r :=
        (intervalIntegral.integral_interval_sub_left (hd_int a t) (hd_int a s)).symm
      change Real.exp (∫ r in s..t, d r) = Real.exp (∫ r in a..t, d r) * Real.exp (-d_n * (s - a))
      rw [hsplit, hs_int, sub_eq_add_neg, Real.exp_add]
      congr 1; congr 1; ring
    have hu_eq : EqOn u (weakPersistenceBranch e Δ p₀ ε n) (Icc a b) :=
      (weakPersistenceInvSol_eqOn_Icc he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd n).mono
        (Icc_subset_Icc ha hb)
    have hprod_cont : ContinuousOn (fun s ↦ levinsTransition (fun _ ↦ e) c t s * u s) (Icc a b) :=
      htrans_cont.continuousOn.mul
        ((continuous_weakPersistenceBranch e Δ p₀ ε n).continuousOn.congr (fun s hs ↦ hu_eq hs))
    have hprod_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt (fun s ↦ levinsTransition (fun _ ↦ e) c t s * u s)
          (levinsTransition (fun _ ↦ e) c t s * c_n) s := by
      intro s hs
      have hnhds : Icc a b ∈ 𝓝 s :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
      have hd1 : HasDerivAt (fun x ↦ levinsTransition (fun _ ↦ e) c t a * Real.exp (-d_n * (x - a)))
          (-d_n * (levinsTransition (fun _ ↦ e) c t a * Real.exp (-d_n * (s - a)))) s := by
        have hlin : HasDerivAt (fun x ↦ -d_n * (x - a)) (-d_n) s := by
          simpa only [id_eq, sub_zero, mul_one] using
            ((hasDerivAt_id s).fun_sub (hasDerivAt_const s a)).const_mul (-d_n)
        refine (hlin.exp.const_mul _).congr_deriv ?_
        ring
      have hd1' : HasDerivAt (fun x ↦ levinsTransition (fun _ ↦ e) c t x)
          (-d_n * levinsTransition (fun _ ↦ e) c t s) s := by
        refine (hd1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun x hx ↦
          htrans_eq hx)).congr_deriv ?_
        have hval := htrans_eq (Ioo_subset_Icc_self hs)
        dsimp only at hval
        rw [← hval]
      have hd2 : HasDerivAt u (d_n * u s + c_n) s := by
        have hbd := weakPersistenceBranch_hasDerivAt (e := e) (p₀ := p₀) hΔ.ne' ε n s
        refine (hbd.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun x hx ↦
          hu_eq hx)).congr_deriv ?_
        have hval := hu_eq (Ioo_subset_Icc_self hs)
        rw [← hval]
      refine (hd1'.mul hd2).congr_deriv ?_
      ring
    have hcongr_c : ∫ s in a..b, levinsTransition (fun _ ↦ e) c t s * c s =
        ∫ s in a..b, levinsTransition (fun _ ↦ e) c t s * c_n :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦ by
        dsimp only [c, c_n]
        rw [weakColonization_eq_of_mem_Ico hmono ⟨ha.trans hs.1.le, hs.2.trans_le hb⟩]
    rw [hcongr_c]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont hprod_deriv
      ((htrans_cont.mul continuous_const).intervalIntegrable a b)
  obtain ⟨N, hN₁, hN₂⟩ := exists_switch_interval (weakSwitchTimes_zero e Δ p₀ ε) htend ht
  have hsum_int : ∫ s in (0 : ℝ)..(T N), levinsTransition (fun _ ↦ e) c t s * c s =
      levinsTransition (fun _ ↦ e) c t (T N) * u (T N) -
        levinsTransition (fun _ ↦ e) c t 0 * u 0 := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := T) (n := N)
      (f := fun s ↦ levinsTransition (fun _ ↦ e) c t s * c s) (μ := volume)
      (fun k _ ↦ hint_prod (T k) (T (k + 1)))
    rw [show T 0 = 0 from weakSwitchTimes_zero e Δ p₀ ε] at hsum
    rw [← hsum]
    have htel : ∑ k ∈ Finset.range N, ∫ s in T k..T (k + 1),
          levinsTransition (fun _ ↦ e) c t s * c s =
        ∑ k ∈ Finset.range N, (levinsTransition (fun _ ↦ e) c t (T (k + 1)) * u (T (k + 1)) -
          levinsTransition (fun _ ↦ e) c t (T k) * u (T k)) :=
      Finset.sum_congr rfl fun k _ ↦
        hpiece k (T k) (T (k + 1)) (hmono (Nat.lt_succ_self k)).le le_rfl le_rfl
    rw [htel, Finset.sum_range_sub (fun k ↦ levinsTransition (fun _ ↦ e) c t (T k) * u (T k)),
      show T 0 = 0 from weakSwitchTimes_zero e Δ p₀ ε]
  have htail : ∫ s in (T N)..t, levinsTransition (fun _ ↦ e) c t s * c s =
      levinsTransition (fun _ ↦ e) c t t * u t - levinsTransition (fun _ ↦ e) c t (T N) * u (T N) :=
    hpiece N (T N) t hN₁ le_rfl hN₂.le
  have hsplit_all : ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) c t s * c s =
      (∫ s in (0 : ℝ)..(T N), levinsTransition (fun _ ↦ e) c t s * c s) +
        ∫ s in (T N)..t, levinsTransition (fun _ ↦ e) c t s * c s :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_prod 0 (T N)) (hint_prod (T N) t)).symm
  have hgt : levinsTransition (fun _ ↦ e) c t t * u t = u t := by
    rw [levinsTransition_self, one_mul]
  have hu0 : u 0 = p₀⁻¹ := weakPersistenceInvSol_zero hmono
  change u t = levinsTransition (fun _ ↦ e) c t 0 * p₀⁻¹ +
    ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) c t s * c s
  rw [hsplit_all, hsum_int, htail, hu0, hgt]
  ring

/-- Identification of `weakPersistenceSol` with `levinsSol` on `[0, ∞)`. -/
theorem weakPersistenceSol_eq_levinsSol {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    weakPersistenceSol e Δ p₀ ε t =
      levinsSol (weakColonization e Δ p₀ ε) (fun _ ↦ e) p₀ t := by
  rw [weakPersistenceSol_apply, levinsSol_apply,
    weakPersistenceInvSol_eq_variation_of_constants he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig
      hodd1 hodd ht]

/-- Asymptotic weak-persistence regime: `liminf u = (e + Δ) / Δ`, `u` is unbounded above,
`limsup p = Δ / (e + Δ) > 0`, `liminf p = 0`, `β⁻(e - c) = -Δ`, and `β⁺(e - c) = Δ`. -/
theorem weakPersistence_asymptotics {e Δ p₀ : ℝ} {ε : ℕ → ℝ}
    (he : 0 < e) (hΔ : 0 < Δ) (hΔe : Δ < e) (hp₀ : 0 < p₀) (hp₀_lt : p₀ < Δ / (e + Δ))
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e))
    (hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ)
    (hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) :
    Filter.liminf (weakPersistenceInvSol e Δ p₀ ε) atTop = (e + Δ) / Δ ∧
      (¬ ∃ B : ℝ, ∀ t ≥ 0, |weakPersistenceInvSol e Δ p₀ ε t| ≤ B) ∧
      Filter.limsup (weakPersistenceSol e Δ p₀ ε) atTop = Δ / (e + Δ) ∧
      0 < Δ / (e + Δ) ∧ Filter.liminf (weakPersistenceSol e Δ p₀ ε) atTop = 0 ∧
      Dynamics.bohlLower (levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)) = -Δ ∧
      Dynamics.bohlUpper (levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)) = Δ := by
  let T := weakSwitchTimes e Δ p₀ ε
  let c := weakColonization e Δ p₀ ε
  let d := levinsDiff (fun _ ↦ e) c
  let u := weakPersistenceInvSol e Δ p₀ ε
  let p := weakPersistenceSol e Δ p₀ ε
  have hmono : StrictMono T :=
    weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have htend : Tendsto T atTop atTop :=
    tendsto_weakSwitchTimes_atTop he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  have hsub_even : Tendsto (fun n : ℕ ↦ 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hsub_odd : Tendsto (fun n : ℕ ↦ 2 * (n + 1) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hT_even_top : Tendsto (fun n : ℕ ↦ T (2 * (n + 1))) atTop atTop := htend.comp hsub_even
  have hT_odd_top : Tendsto (fun n : ℕ ↦ T (2 * (n + 1) - 1)) atTop atTop := htend.comp hsub_odd
  have hu_freq_le : ∀ {δ : ℝ}, 0 < δ → ∃ᶠ t in atTop, u t ≤ (e + Δ) / Δ + δ := by
    intro δ hδ
    rw [frequently_atTop]
    intro R
    have hev_ε := (hε_tendsto.comp hsub_odd).eventually (gt_mem_nhds hδ)
    obtain ⟨N, hNT, hNε⟩ := ((hT_odd_top.eventually_ge_atTop R).and hev_ε).exists
    refine ⟨T (2 * (N + 1) - 1), hNT, ?_⟩
    dsimp only [u, T]
    rw [weakPersistenceInvSol_odd_time hmono (n := N + 1) (by omega)]
    dsimp only [Function.comp_def] at hNε; linarith
  have hu_ge : ∀ᶠ t in atTop, (e + Δ) / Δ ≤ u t :=
    eventually_atTop.mpr ⟨0, fun t ht ↦
      (weakPersistenceInvSol_gt_limit he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd ht).le⟩
  have hliminf_u : Filter.liminf u atTop = (e + Δ) / Δ :=
    le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦
        Filter.liminf_le_of_frequently_le (hu_freq_le hδ)
          (Filter.isBoundedUnder_of_eventually_ge hu_ge))
      (Filter.le_liminf_of_le
        (Filter.IsCoboundedUnder.of_frequently_le (hu_freq_le zero_lt_one)) hu_ge)
  have hu_unbdd : ¬ ∃ B : ℝ, ∀ t ≥ 0, |u t| ≤ B := by
    rintro ⟨B, hB⟩
    have hε_gt : Tendsto (fun n : ℕ ↦ ε (2 * (n + 1))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto.comp hsub_even,
        Eventually.of_forall fun n ↦ hε_pos (2 * (n + 1)) (by omega)⟩
    have hu_top : Tendsto (fun n : ℕ ↦ u (T (2 * (n + 1)))) atTop atTop := by
      have heq : (fun n : ℕ ↦ u (T (2 * (n + 1)))) = fun n ↦ (ε (2 * (n + 1)))⁻¹ := by
        ext n; exact weakPersistenceInvSol_even_time hmono (by omega)
      rw [heq]; exact tendsto_inv_nhdsGT_zero.comp hε_gt
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hu_top (B + 1)).exists
    have hTnn : 0 ≤ T (2 * (N + 1)) := by
      change 0 ≤ weakSwitchTimes e Δ p₀ ε (2 * (N + 1))
      rw [← weakSwitchTimes_zero e Δ p₀ ε]; exact hmono.monotone (Nat.zero_le _)
    have hle := (le_abs_self (u (T (2 * (N + 1))))).trans (hB _ hTnn)
    linarith
  have hp_ge : ∀ᶠ t in atTop, 0 ≤ p t := eventually_atTop.mpr ⟨0, fun t ht ↦
    (weakPersistenceSol_bounds he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd ht).1.le⟩
  have hp_le : ∀ᶠ t in atTop, p t ≤ Δ / (e + Δ) := eventually_atTop.mpr ⟨0, fun t ht ↦
    (weakPersistenceSol_bounds he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd ht).2.1.le⟩
  have hlimsup_p : Filter.limsup p atTop = Δ / (e + Δ) := by
    refine le_antisymm
      (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop hp_ge) hp_le) ?_
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hp_odd_tend : Tendsto (fun n : ℕ ↦ p (T (2 * (n + 1) - 1))) atTop (𝓝 (Δ / (e + Δ))) := by
      have heq : (fun n : ℕ ↦ p (T (2 * (n + 1) - 1))) =
          fun n ↦ ((e + Δ) / Δ + ε (2 * (n + 1) - 1))⁻¹ := by
        ext n; dsimp only [p, u, T]
        rw [weakPersistenceSol_apply, weakPersistenceInvSol_odd_time hmono (n := n + 1) (by omega)]
      rw [heq, show Δ / (e + Δ) = ((e + Δ) / Δ + 0)⁻¹ by rw [add_zero, inv_div]]
      exact (tendsto_const_nhds.add (hε_tendsto.comp hsub_odd)).inv₀ (by positivity)
    have hfreq : ∃ᶠ t in atTop, Δ / (e + Δ) - δ ≤ p t := by
      rw [frequently_atTop]
      intro R
      obtain ⟨N, hNT, hNp⟩ := ((hT_odd_top.eventually_ge_atTop R).and
        (hp_odd_tend.eventually (lt_mem_nhds (sub_lt_self (Δ / (e + Δ)) hδ)))).exists
      exact ⟨T (2 * (N + 1) - 1), hNT, hNp.le⟩
    have hle :=
      Filter.le_limsup_of_frequently_le hfreq (Filter.isBoundedUnder_of_eventually_le hp_le)
    linarith
  have hliminf_p : Filter.liminf p atTop = 0 := by
    refine le_antisymm ?_
      (Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_eventually_le atTop hp_le) hp_ge)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have hp_even_tend : Tendsto (fun n : ℕ ↦ p (T (2 * (n + 1)))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ p (T (2 * (n + 1)))) = fun n ↦ ε (2 * (n + 1)) := by
        ext n; dsimp only [p, u, T]
        rw [weakPersistenceSol_apply, weakPersistenceInvSol_even_time hmono (by omega), inv_inv]
      rw [heq]; exact hε_tendsto.comp hsub_even
    have hfreq : ∃ᶠ t in atTop, p t ≤ δ := by
      rw [frequently_atTop]
      intro R
      obtain ⟨N, hNT, hNp⟩ := ((hT_even_top.eventually_ge_atTop R).and
        (hp_even_tend.eventually (gt_mem_nhds hδ))).exists
      exact ⟨T (2 * (N + 1)), hNT, hNp.le⟩
    exact Filter.liminf_le_of_frequently_le hfreq (Filter.isBoundedUnder_of_eventually_ge hp_ge)
  have hd_bdd : ∃ M : ℝ, ∀ t ≥ 0, |d t| ≤ M :=
    ⟨Δ, fun t _ ↦ levinsDiff_weakColonization_abs_le hΔ p₀ ε t⟩
  have hd_ev : ∀ᶠ q in Dynamics.bohlFilter, -Δ ≤ Dynamics.timeAverage d q.1 q.2 ∧
      Dynamics.timeAverage d q.1 q.2 ≤ Δ := by
    rw [Dynamics.eventually_bohlFilter_iff]
    refine ⟨1, fun s t hs hts ↦ abs_le.mp ?_⟩
    exact Dynamics.timeAverage_abs_le (fun r _ ↦ levinsDiff_weakColonization_abs_le hΔ p₀ ε r)
      hs (by linarith)
  have hbohl_lower : Dynamics.bohlLower d = -Δ := by
    refine le_antisymm ?_ (Filter.le_liminf_of_le
      (Dynamics.isCoboundedUnder_ge_timeAverage_bohlFilter hd_bdd) (hd_ev.mono fun _ h ↦ h.1))
    have hfreq : ∃ᶠ q in Dynamics.bohlFilter, Dynamics.timeAverage d q.1 q.2 ≤ -Δ := by
      rw [Dynamics.frequently_bohlFilter_iff]
      intro R
      have hdiff := tendsto_weakSwitchTimes_odd_sub_even (e := e) (Δ := Δ) (p₀ := p₀)
        hΔ hε_pos hε_tendsto
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiff (max 1 R)).exists
      refine ⟨T (2 * (N + 1)), T (2 * (N + 1) + 1), ?_, (le_max_right 1 R).trans hN, ?_⟩
      · change 0 ≤ weakSwitchTimes e Δ p₀ ε (2 * (N + 1))
        rw [← weakSwitchTimes_zero e Δ p₀ ε]; exact hmono.monotone (Nat.zero_le _)
      · have hpos_len : 0 < T (2 * (N + 1) + 1) - T (2 * (N + 1)) := by linarith [le_max_left 1 R]
        have hint : ∫ r in T (2 * (N + 1))..T (2 * (N + 1) + 1), d r =
            -Δ * (T (2 * (N + 1) + 1) - T (2 * (N + 1))) := by
          have hs := integral_levinsDiff_weakColonization_subinterval hmono (n := 2 * (N + 1))
            (hmono (Nat.lt_succ_self _)).le le_rfl le_rfl
          simpa only [even_two_mul, ↓reduceIte] using hs
        dsimp only; rw [Dynamics.timeAverage_apply, hint]; field_simp [hpos_len.ne']; exact le_rfl
    exact Filter.liminf_le_of_frequently_le hfreq
      (Dynamics.isBoundedUnder_ge_timeAverage_bohlFilter hd_bdd)
  have hbohl_upper : Dynamics.bohlUpper d = Δ := by
    refine le_antisymm (Filter.limsup_le_of_le
        (Dynamics.isCoboundedUnder_le_timeAverage_bohlFilter hd_bdd) (hd_ev.mono fun _ h ↦ h.2)) ?_
    have hfreq : ∃ᶠ q in Dynamics.bohlFilter, Δ ≤ Dynamics.timeAverage d q.1 q.2 := by
      rw [Dynamics.frequently_bohlFilter_iff]
      intro R
      have hdiff := tendsto_weakSwitchTimes_even_sub_odd (e := e) (Δ := Δ) (p₀ := p₀)
        he hΔ hε_pos hε_tendsto
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiff (max 1 R)).exists
      refine ⟨T (2 * (N + 1) - 1), T (2 * (N + 1)), ?_, (le_max_right 1 R).trans hN, ?_⟩
      · change 0 ≤ weakSwitchTimes e Δ p₀ ε (2 * (N + 1) - 1)
        rw [← weakSwitchTimes_zero e Δ p₀ ε]; exact hmono.monotone (Nat.zero_le _)
      · have hpos_len : 0 < T (2 * (N + 1)) - T (2 * (N + 1) - 1) := by linarith [le_max_left 1 R]
        have hint : ∫ r in T (2 * (N + 1) - 1)..T (2 * (N + 1)), d r =
            Δ * (T (2 * (N + 1)) - T (2 * (N + 1) - 1)) := by
          have hle : T (2 * (N + 1) - 1) ≤ T (2 * (N + 1)) := hmono.monotone (by omega)
          have hnot : ¬ Even (2 * (N + 1) - 1) := by
            rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]; simp
          have hs := integral_levinsDiff_weakColonization_subinterval hmono (n := 2 * (N + 1) - 1)
            hle le_rfl (by rw [show 2 * (N + 1) - 1 + 1 = 2 * (N + 1) by omega])
          simpa only [hnot, ↓reduceIte] using hs
        dsimp only; rw [Dynamics.timeAverage_apply, hint]; field_simp [hpos_len.ne']; exact le_rfl
    exact Filter.le_limsup_of_frequently_le hfreq
      (Dynamics.isBoundedUnder_le_timeAverage_bohlFilter hd_bdd)
  exact ⟨hliminf_u, hu_unbdd, hlimsup_p, div_pos hΔ (by positivity), hliminf_p,
    hbohl_lower, hbohl_upper⟩

/-- Concrete non-vacuity inhabitant for the weak-persistence construction with `e = 2`, `Δ = 1`,
`p₀ = 1 / 10`, and `ε n = 1 / (10 * n)`. -/
theorem exists_weakPersistence_witness :
    let e : ℝ := 2; let Δ : ℝ := 1; let p₀ : ℝ := 1 / 10
    let ε : ℕ → ℝ := fun n ↦ 1 / (10 * (n : ℝ))
    0 < e ∧ 0 < Δ ∧ Δ < e ∧ 0 < p₀ ∧ p₀ < Δ / (e + Δ) ∧
      (∀ n, 1 ≤ n → 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e)) ∧
      ε 1 < p₀⁻¹ - (e + Δ) / Δ ∧
      (∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ) ∧
      StrictMono (weakSwitchTimes e Δ p₀ ε) ∧
      Tendsto (weakSwitchTimes e Δ p₀ ε) atTop atTop ∧
      Filter.liminf (weakPersistenceInvSol e Δ p₀ ε) atTop = 3 ∧
      (¬ ∃ B : ℝ, ∀ t ≥ 0, |weakPersistenceInvSol e Δ p₀ ε t| ≤ B) ∧
      Filter.limsup (weakPersistenceSol e Δ p₀ ε) atTop = 1 / 3 ∧
      Filter.liminf (weakPersistenceSol e Δ p₀ ε) atTop = 0 ∧
      Dynamics.bohlLower (levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)) = -1 ∧
      Dynamics.bohlUpper (levinsDiff (fun _ ↦ e) (weakColonization e Δ p₀ ε)) = 1 := by
  intro e Δ p₀ ε
  have he : 0 < e := by norm_num [e]
  have hΔ : 0 < Δ := by norm_num [Δ]
  have hΔe : Δ < e := by norm_num [Δ, e]
  have hp₀ : 0 < p₀ := by norm_num [p₀]
  have hp₀_lt : p₀ < Δ / (e + Δ) := by norm_num [p₀, Δ, e]
  have hε_pos : ∀ n, 1 ≤ n → 0 < ε n := fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); dsimp only [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 10 by norm_num))
  have hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e) := by
    intro n hn; dsimp only [ε, e, Δ]
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (2 * n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * n - 1)
    have hodd_le : (1 : ℝ) / (10 * ((2 * n - 1 : ℕ) : ℝ)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hlhs : 1 / (10 * ((2 * n : ℕ) : ℝ)) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
    have hrhs : (1 : ℝ) / 4 < 1 / (1 * (1 + 1 / (10 * ((2 * n - 1 : ℕ) : ℝ))) + 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hodd1 : ε 1 < p₀⁻¹ - (e + Δ) / Δ := by norm_num [ε, p₀, e, Δ]
  have hodd : ∀ n, 1 ≤ n → ε (2 * n + 1) < (ε (2 * n))⁻¹ - (e + Δ) / Δ := by
    intro n hn; dsimp only [ε, e, Δ]
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlhs : 1 / (10 * ((2 * n + 1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    have hrhs : (17 : ℝ) ≤ (1 / (10 * ((2 * n : ℕ) : ℝ)))⁻¹ - (2 + 1) / 1 := by
      rw [one_div, inv_inv]; push_cast; linarith
    linarith
  have hasymp := weakPersistence_asymptotics he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  have hmono := weakSwitchTimes_strictMono he hΔ hΔe hp₀ hp₀_lt hε_pos hlig hodd1 hodd
  have htend := tendsto_weakSwitchTimes_atTop he hΔ hΔe hp₀ hp₀_lt hε_pos hε_tendsto hlig hodd1 hodd
  refine ⟨he, hΔ, hΔe, hp₀, hp₀_lt, hε_pos, hε_tendsto, hlig, hodd1, hodd, hmono, htend,
    ?_, hasymp.2.1, ?_, hasymp.2.2.2.2.1, hasymp.2.2.2.2.2.1, hasymp.2.2.2.2.2.2⟩
  · rw [hasymp.1]; norm_num [e, Δ]
  · rw [hasymp.2.2.1]; norm_num [e, Δ]

end WeakPersistence

/-! ### 2. Errata and sharpness witnesses -/

section ErrataAndSharpness

/-- Counterexample showing that the even-index coupling bound together with `0 < e`, `0 < Δ < e`,
`0 < p₀ < Δ / (e + Δ)`, `εₙ > 0`, and `εₙ → 0` is insufficient for `T₀ < T₁ < ⋯`: for `e = 2`,
`Δ = 1`, `p₀ = 1 / 4`, `ε₁ = 2`, and `εₙ = 1 / (10 * n)` (`n ≥ 2`), `T₁ < 0 = T₀`. -/
theorem weakPersistence_odd_bound_counterexample :
    let e : ℝ := 2; let Δ : ℝ := 1; let p₀ : ℝ := 1 / 4
    let ε : ℕ → ℝ := fun n ↦ if n = 1 then 2 else 1 / (10 * (n : ℝ))
    0 < e ∧ 0 < Δ ∧ Δ < e ∧ 0 < p₀ ∧ p₀ < Δ / (e + Δ) ∧
      (∀ n, 1 ≤ n → 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e)) ∧
      weakSwitchTimes e Δ p₀ ε 1 < 0 ∧ weakSwitchTimes e Δ p₀ ε 0 = 0 ∧
      ¬ StrictMono (weakSwitchTimes e Δ p₀ ε) := by
  intro e Δ p₀ ε
  have hε_pos : ∀ n, 1 ≤ n → 0 < ε n := fun n hn ↦ by
    dsimp only [ε]; split_ifs
    · norm_num
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 10 by norm_num))).congr' ?_
    refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    dsimp only [ε]; split_ifs with h <;> first | omega | rfl
  have hlig : ∀ n, 1 ≤ n → ε (2 * n) < Δ / (Δ * (1 + ε (2 * n - 1)) + e) := by
    intro n hn
    have h2n_ne : 2 * n ≠ 1 := by omega
    have hlhs : ε (2 * n) ≤ 1 / 20 := by
      dsimp only [ε]; split_ifs with h
      · exact absurd h h2n_ne
      · rw [div_le_div_iff₀ (by have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity)
          (by norm_num)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; nlinarith
    have hodd_le : ε (2 * n - 1) ≤ 2 := by
      dsimp only [ε]; split_ifs
      · norm_num
      · have h1 : (1 : ℝ) ≤ (2 * n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * n - 1)
        rw [div_le_iff₀ (by positivity)]; linarith
    have hrhs : (1 : ℝ) / 5 ≤ Δ / (Δ * (1 + ε (2 * n - 1)) + e) := by
      dsimp only [e, Δ]
      have hden_pos : 0 < 1 * (1 + ε (2 * n - 1)) + 2 := by
        have := hε_pos (2 * n - 1) (by omega); positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
    linarith
  have hT1 : weakSwitchTimes e Δ p₀ ε 1 < 0 := by
    rw [weakSwitchTimes_one, show Δ⁻¹ * Real.log ((ε 1)⁻¹ * (p₀⁻¹ - (e + Δ) / Δ)) =
        Real.log (1 / 2) by norm_num [e, Δ, p₀, ε]]
    exact Real.log_neg (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [e, Δ, p₀],
    hε_pos, hε_tendsto, hlig, hT1, weakSwitchTimes_zero e Δ p₀ ε,
    fun hmono ↦ (hmono zero_lt_one).not_gt (by linarith [weakSwitchTimes_zero e Δ p₀ ε])⟩

/-- Sharpness witness for the uniform colonization lower bound: for `c(t) = (1 + t^2)⁻¹` and
`e(t) = (1 + t^2)⁻¹ / 2`, both rates are continuous, bounded, and strictly positive on `ℝ` with
`β⁻(e - c) = β⁺(e - c) = 0`, yet `p(t) = 1 / 2` solves the Levins ODE on `[0, ∞)` with
`liminf p = 1 / 2 ≠ 0`. -/
theorem theorem2_infimum_sharpness_witness :
    let c : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹; let e : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹ / 2
    let p : ℝ → ℝ := fun _ ↦ 1 / 2
    Continuous c ∧ Continuous e ∧ (∀ t : ℝ, 0 < c t ∧ c t ≤ 1) ∧
      (∀ t : ℝ, 0 < e t ∧ e t ≤ 1 / 2) ∧
      (¬ ∃ cStar : ℝ, 0 < cStar ∧ ∀ t ≥ 0, cStar ≤ c t) ∧
      Dynamics.bohlLower (levinsDiff e c) = 0 ∧ Dynamics.bohlUpper (levinsDiff e c) = 0 ∧
      IsLevinsSolOn c e p (Ici 0) ∧ (0 < p 0 ∧ p 0 ≤ 1) ∧
      Filter.liminf p atTop = 1 / 2 ∧ Filter.liminf p atTop ≠ 0 := by
  intro c e p
  have hc_cont : Continuous c :=
    ((continuous_const (y := (1 : ℝ))).add (continuous_pow 2)).inv₀ fun t ↦ by
      change (1 : ℝ) + t ^ 2 ≠ 0; positivity
  have he_cont : Continuous e := hc_cont.div_const 2
  have hc_bounds : ∀ t : ℝ, 0 < c t ∧ c t ≤ 1 := fun t ↦
    ⟨inv_pos.mpr (by linarith [sq_nonneg t]), inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])⟩
  have he_bounds : ∀ t : ℝ, 0 < e t ∧ e t ≤ 1 / 2 := fun t ↦ by
    have he_eq : e t = c t / 2 := rfl
    rw [he_eq]; exact ⟨by linarith [(hc_bounds t).1], by linarith [(hc_bounds t).2]⟩
  have hno_cstar : ¬ ∃ cStar : ℝ, 0 < cStar ∧ ∀ t ≥ 0, cStar ≤ c t := by
    rintro ⟨cStar, hcStar_pos, hbd⟩
    let t₀ : ℝ := cStar⁻¹ + 1
    have hlt : cStar⁻¹ < 1 + t₀ ^ 2 := by dsimp only [t₀]; nlinarith [inv_pos.mpr hcStar_pos]
    have hct0 : c t₀ < cStar := by
      dsimp only [c]; rw [← inv_inv cStar]; exact inv_strictAnti₀ (inv_pos.mpr hcStar_pos) hlt
    linarith [hbd t₀ (by positivity)]
  have hd_tend : Tendsto (fun q : ℝ × ℝ ↦ Dynamics.timeAverage (levinsDiff e c) q.1 q.2)
      Dynamics.bohlFilter (𝓝 0) := by
    have hint_eq : ∀ s t : ℝ, ∫ r in s..t, levinsDiff e c r =
        -(1 / 2) * (Real.arctan t - Real.arctan s) := by
      intro s t
      have hderiv : ∀ x ∈ uIcc s t,
          HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.arctan x) (levinsDiff e c x) x := by
        intro x _
        refine ((Real.hasDerivAt_arctan' x).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        rw [levinsDiff_apply]; dsimp only [e, c]; ring
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((he_cont.sub hc_cont).intervalIntegrable s t)).trans (by ring)
    have hsub : Tendsto (fun q : ℝ × ℝ ↦ q.2 - q.1) Dynamics.bohlFilter atTop :=
      tendsto_atTop.mpr fun T ↦ Dynamics.eventually_bohlFilter_iff.mpr ⟨T, fun _ _ _ hst ↦ hst⟩
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Real.pi / 2)).div_atTop hsub)
    rw [Dynamics.eventually_bohlFilter_iff]
    refine ⟨1, fun s t _ hts ↦ ?_⟩
    have hpos_len : 0 < t - s := by linarith
    have harctan : |Real.arctan t - Real.arctan s| ≤ Real.pi := by
      have ht := Real.arctan_mem_Ioo t; have hs := Real.arctan_mem_Ioo s
      exact abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have habs_int : |-(1 / 2 : ℝ) * (Real.arctan t - Real.arctan s)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith
    dsimp only
    rw [Real.norm_eq_abs, Dynamics.timeAverage_apply, hint_eq s t, abs_mul,
      abs_of_pos (inv_pos.mpr hpos_len)]
    calc (t - s)⁻¹ * |-(1 / 2 : ℝ) * (Real.arctan t - Real.arctan s)|
        ≤ (t - s)⁻¹ * (Real.pi / 2) := mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hpos_len).le
      _ = Real.pi / 2 / (t - s) := (div_eq_inv_mul _ _).symm
  have hsol : IsLevinsSolOn c e p (Ici 0) := fun t _ ↦
    (hasDerivWithinAt_const t (Ici 0) (1 / 2 : ℝ)).congr_deriv (by dsimp only [p, c, e]; ring)
  have hliminf_p : Filter.liminf p atTop = 1 / 2 := Filter.liminf_const (1 / 2)
  exact ⟨hc_cont, he_cont, hc_bounds, he_bounds, hno_cstar, hd_tend.liminf_eq, hd_tend.limsup_eq,
    hsol, ⟨by norm_num, by norm_num⟩, hliminf_p, by rw [hliminf_p]; norm_num⟩

end ErrataAndSharpness

end Papers.arxiv_2504_20396
