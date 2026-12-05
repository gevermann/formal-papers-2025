module

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2512_08601.FVIMainTheorems
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# FVI Uniform Constants and Finite-Sample / PGD Complexity Corollary (`rem:fvi_consts`, `coro:fvi`)

Formalization of Remark `rem:fvi_consts` (`L1316–1343`) and Corollary `coro:fvi` (`L1345–1368`,
Appendix A.2 `L2126–2207`) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), under
standard Lean axioms:

- Geometric accuracy decay schedule `fviGeomEps`, sample counts `fviSampleCount`, PGD step counts
  `fviPgdSteps`, and repaired outer horizon `fviCoroHorizon`.
- `rem_fvi_consts_sample_bound`: uniform `(ω, κ_hat, ν)` choice and `β = ∞` Cramér regime.
- `coro_fvi`: finite-horizon `ε`-expected error bound `E[‖V_{θ̃_{T(ε)}} - Ṽ*‖_{τ, ∞}] ≤ ε` and
  explicit / `Asymptotics.IsBigO` (`=O[𝓝[>] 0]`) bounds on total samples and PGD steps.

## Formalization Notes

- In `coro:fvi` (`L1349, L2181–2185`), `fviCoroHorizon` uses the repaired `+ 1` horizon
  `Int.toNat ⌈a₀ log_{1+δ}((ρ_init + ρ') / ε)⌉ + 1` so both even and odd `T` satisfy the
  half-index error bound.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_08601

section UniformConstsAndCorollary

/-- Geometric error decay schedule `ε_t = ε₀ / (1 + δ)^t` (`coro:fvi`, `L1347`). -/
noncomputable def fviGeomEps (ε₀ δ : ℝ) (t : ℕ) : ℝ :=
  ε₀ / (1 + δ) ^ t

theorem fviGeomEps_pos {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) (t : ℕ) :
    0 < fviGeomEps ε₀ δ t := by
  dsimp only [fviGeomEps]; positivity

theorem fviGeomEps_lt_quarter {ε₀ δ : ℝ} (hε₀ : ε₀ < 1 / 4) (hδ : 0 < δ) (t : ℕ) :
    fviGeomEps ε₀ δ t < 1 / 4 := by
  dsimp only [fviGeomEps]
  have h1δ : (1 : ℝ) ≤ (1 + δ) ^ t := one_le_pow₀ (by linarith)
  by_cases h0 : 0 ≤ ε₀
  · exact (div_le_self h0 h1δ).trans_lt hε₀
  · have hnp : ε₀ / (1 + δ) ^ t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

theorem fviGeomEps_antitone {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) :
    Antitone (fviGeomEps ε₀ δ) := by
  intro i j hij
  dsimp only [fviGeomEps]
  exact div_le_div_of_nonneg_left hε₀.le (by positivity)
    (pow_le_pow_right₀ (by linarith) hij)

theorem fviGeomEps_tendsto_zero {ε₀ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fviGeomEps ε₀ δ) atTop (𝓝 0) := by
  have hinv_lt : (1 + δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).const_mul ε₀
  simpa only [mul_zero] using hlim.congr fun x ↦ by simp [fviGeomEps, div_eq_mul_inv, inv_pow]

/-- Sample-count choice `n_t` matching `rem:fvi_consts` (`L1337`). -/
noncomputable def fviSampleCount (N : ℕ) (ω κ_hat ν D_Θ ε_t : ℝ) : ℕ :=
  Nat.ceil (max 1 ((32 * ω ^ 2 / ε_t ^ 2) *
    ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / ε_t) + (1 / 2 : ℝ) * Real.log (1 / ε_t))))

theorem one_le_fviSampleCount (N : ℕ) (ω κ_hat ν D_Θ ε_t : ℝ) :
    1 ≤ fviSampleCount N ω κ_hat ν D_Θ ε_t :=
  Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem hoeff_le_fviSampleCount (N : ℕ) (ω κ_hat ν D_Θ ε_t : ℝ) :
    (32 * ω ^ 2 / ε_t ^ 2) *
        ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / ε_t) + (1 / 2 : ℝ) * Real.log (1 / ε_t)) ≤
      (fviSampleCount N ω κ_hat ν D_Θ ε_t : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- PGD iteration-count choice `c_t = ⌈D_Θ^2 / (η ε_t)⌉` matching `rem:fvi_consts` (`L1341`). -/
noncomputable def fviPgdSteps (D_Θ η ε_t : ℝ) : ℕ :=
  Nat.ceil (D_Θ ^ 2 / (η * ε_t))

theorem fviPgdSteps_spec {D_Θ η ε_t : ℝ} (hη : 0 < η) (hε : 0 < ε_t) :
    D_Θ ^ 2 ≤ η * ε_t * (fviPgdSteps D_Θ η ε_t : ℝ) := by
  have hle : D_Θ ^ 2 / (η * ε_t) ≤ (fviPgdSteps D_Θ η ε_t : ℝ) := Nat.le_ceil _
  exact (div_le_iff₀' (mul_pos hη hε)).mp hle

/-- Repaired FVI outer horizon `T(ε) = ⌈a₀ log_{1+δ}((ρ_init + ρ') / ε)⌉ + 1` (`coro:fvi`,
`L1349`, Erratum 6c), ensuring both even and odd `T` satisfy `((T : ℝ) - 1) / 2 ≤ T / 2, T - T / 2`.
-/
noncomputable def fviCoroHorizon (γ δ ρ_init ρ' ε : ℝ) : ℕ :=
  let γStar : ℝ := max γ (1 / Real.sqrt (1 + δ))
  let a₀ : ℝ := -(2 / (Real.log γStar / Real.log (1 + δ)))
  Int.toNat ⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ + 1

private lemma log_fviGeomEps_div {N : ℕ} {ν D_Θ κ_hat ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (t : ℕ) (harg : 0 < 16 * ν * D_Θ * κ_hat / ε₀) :
    (N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t) +
        (1 / 2 : ℝ) * Real.log (1 / fviGeomEps ε₀ δ t) =
      ((N : ℝ) + 1 / 2) * Real.log (1 + δ) * (t : ℝ) +
        ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / ε₀) + (1 / 2 : ℝ) * Real.log (1 / ε₀)) := by
  have h1δ_pos : 0 < (1 + δ) ^ t := by positivity
  have harg_t : 16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t =
      (16 * ν * D_Θ * κ_hat / ε₀) * (1 + δ) ^ t := by
    dsimp only [fviGeomEps]; field_simp [hε₀.ne']
  have hε_t : 1 / fviGeomEps ε₀ δ t = (1 / ε₀) * (1 + δ) ^ t := by
    dsimp only [fviGeomEps]; field_simp [hε₀.ne']
  rw [harg_t, hε_t, Real.log_mul harg.ne' h1δ_pos.ne',
    Real.log_mul (one_div_pos.mpr hε₀).ne' h1δ_pos.ne', Real.log_pow]
  ring

private lemma geom_sum_sq_le {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((1 + δ) ^ 2) ^ t ≤ (1 + δ) ^ (2 * T) / δ := by
  have hq : 1 < (1 + δ) ^ 2 := by nlinarith
  have hden : δ ≤ (1 + δ) ^ 2 - 1 := by nlinarith
  rw [geom_sum_eq hq.ne']
  have hnum : ((1 + δ) ^ 2) ^ T - 1 ≤ (1 + δ) ^ (2 * T) := by
    rw [← pow_mul]; linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hδ hden)

private lemma geom_sum_pow_le {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 + δ) ^ t ≤ (1 + δ) ^ T / δ := by
  have hq : 1 < 1 + δ := by linarith
  rw [geom_sum_eq hq.ne', show (1 + δ) - 1 = δ by ring]
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

private lemma fviSampleCount_le_geom {N : ℕ} {ω κ_hat ν D_Θ ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (harg : 0 < 16 * ν * D_Θ * κ_hat / ε₀) (t : ℕ) :
    let B₁ : ℝ := ((N : ℝ) + 1 / 2) * Real.log (1 + δ)
    let B₂ : ℝ := max 0 ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / ε₀) +
      (1 / 2 : ℝ) * Real.log (1 / ε₀))
    (fviSampleCount N ω κ_hat ν D_Θ (fviGeomEps ε₀ δ t) : ℝ) ≤
      2 + (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (t : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t := by
  intro B₁ B₂
  have hlt : (fviSampleCount N ω κ_hat ν D_Θ (fviGeomEps ε₀ δ t) : ℝ) <
      max 1 ((32 * ω ^ 2 / fviGeomEps ε₀ δ t ^ 2) *
        ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t) +
          (1 / 2 : ℝ) * Real.log (1 / fviGeomEps ε₀ δ t))) + 1 :=
    Nat.ceil_lt_add_one (le_trans zero_le_one (le_max_left _ _))
  have hB1 : 0 ≤ B₁ := mul_nonneg (by positivity) (Real.log_pos (by linarith)).le
  have hB2 : 0 ≤ B₂ := le_max_left _ _
  have hlog : (N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t) +
      (1 / 2 : ℝ) * Real.log (1 / fviGeomEps ε₀ δ t) ≤ B₁ * (t : ℝ) + B₂ := by
    rw [log_fviGeomEps_div hε₀ hδ t harg]
    gcongr
    exact le_max_right _ _
  have hinv_sq : 1 / fviGeomEps ε₀ δ t ^ 2 = (1 / ε₀ ^ 2) * ((1 + δ) ^ 2) ^ t := by
    dsimp only [fviGeomEps]; rw [div_pow, one_div_div, ← pow_mul, ← pow_mul, mul_comm 2 t]; ring
  have hcoeff_nn : 0 ≤ (32 * ω ^ 2 / ε₀ ^ 2) * ((1 + δ) ^ 2) ^ t := by positivity
  have hmain : (32 * ω ^ 2 / fviGeomEps ε₀ δ t ^ 2) *
      ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t) +
        (1 / 2 : ℝ) * Real.log (1 / fviGeomEps ε₀ δ t)) ≤
      (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (t : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t := by
    have hcoeff : 32 * ω ^ 2 / fviGeomEps ε₀ δ t ^ 2 =
        (32 * ω ^ 2 / ε₀ ^ 2) * ((1 + δ) ^ 2) ^ t := by
      rw [div_eq_mul_one_div, hinv_sq]; ring
    rw [hcoeff]
    have h1 := mul_le_mul_of_nonneg_left hlog hcoeff_nn
    linarith [show (32 * ω ^ 2 / ε₀ ^ 2) * ((1 + δ) ^ 2) ^ t * (B₁ * (t : ℝ) + B₂) =
      (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (t : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t by ring]
  have hmax : max 1 ((32 * ω ^ 2 / fviGeomEps ε₀ δ t ^ 2) *
      ((N : ℝ) * Real.log (16 * ν * D_Θ * κ_hat / fviGeomEps ε₀ δ t) +
        (1 / 2 : ℝ) * Real.log (1 / fviGeomEps ε₀ δ t))) ≤
      1 + (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (t : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t :=
    max_le (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hB1 (Nat.cast_nonneg t)) hB2)) (by positivity)))
      (hmain.trans (le_add_of_nonneg_left zero_le_one))
  linarith

private lemma sqrt_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    Real.sqrt ((1 + δ) ^ k) = (Real.sqrt (1 + δ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma fviCoroHorizon_bounds {γ δ ρ_init ρ' ε : ℝ} (hδ : 0 < δ) (hρ_sum : 0 < ρ_init + ρ')
    (ha₀ : 0 < -(2 / (Real.log (max γ (1 / Real.sqrt (1 + δ))) / Real.log (1 + δ))))
    (hε_pos : 0 < ε) (hε_rho : ε < ρ_init + ρ') (hε_inv : 1 + δ < 1 / ε) :
    let γStar : ℝ := max γ (1 / Real.sqrt (1 + δ))
    let a₀ : ℝ := -(2 / (Real.log γStar / Real.log (1 + δ)))
    let C_T : ℝ := a₀ + (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) /
      Real.log (1 + δ)
    let C_pow : ℝ := (1 + δ) ^ 2 * (ρ_init + ρ') ^ a₀
    let T : ℕ := fviCoroHorizon γ δ ρ_init ρ' ε
    (T : ℝ) ≤ a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) + 2 ∧
      (T : ℝ) ≤ C_T * (Real.log (1 / ε) / Real.log (1 + δ)) ∧
      (1 + δ) ^ T ≤ C_pow * (1 / ε) ^ a₀ := by
  intro γStar a₀ C_T C_pow T
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog_inv_ge : 1 ≤ Real.log (1 / ε) / Real.log (1 + δ) :=
    (one_le_div hlog1δ_pos).mpr (Real.log_le_log (by linarith) hε_inv.le)
  have harg_log_nn : 0 ≤ a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) :=
    mul_nonneg ha₀.le
      (div_nonneg (Real.log_nonneg ((one_le_div hε_pos).mpr hε_rho.le)) hlog1δ_pos.le)
  have hT_le : (T : ℝ) ≤ a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) + 2 := by
    dsimp only [T, fviCoroHorizon]
    have hceil_nn : 0 ≤ ⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ :=
      Int.ceil_nonneg harg_log_nn
    have htonat : (Int.toNat ⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ : ℝ) =
        (⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hceil_nn
    rw [Nat.cast_add, Nat.cast_one, htonat]
    linarith [Int.ceil_lt_add_one (a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)))]
  have hT_log : (T : ℝ) ≤ C_T * (Real.log (1 / ε) / Real.log (1 + δ)) := by
    have hsplit : Real.log ((ρ_init + ρ') / ε) = Real.log (ρ_init + ρ') + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul hρ_sum.ne' (one_div_pos.mpr hε_pos).ne']
    have hT_le' := hT_le
    rw [hsplit] at hT_le'
    have hconst_nn : 0 ≤ (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) /
        Real.log (1 + δ) := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hlog_inv_ge hconst_nn
    rw [mul_one] at hmul_le
    have hl1 : a₀ * Real.log (ρ_init + ρ') / Real.log (1 + δ) + 2 ≤
        (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) / Real.log (1 + δ) := by
      have ha₀' : 0 < a₀ := ha₀
      have h3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (ρ_init + ρ'))) ha₀'.le)
        hlog1δ_pos.le
      have h4 : (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) / Real.log (1 + δ) =
          a₀ * max 0 (Real.log (ρ_init + ρ')) / Real.log (1 + δ) + 2 := by
        field_simp [hlog1δ_pos.ne']
      linarith
    have hl2 : a₀ * ((Real.log (ρ_init + ρ') + Real.log (1 / ε)) / Real.log (1 + δ)) + 2 =
        a₀ * (Real.log (1 / ε) / Real.log (1 + δ)) +
          (a₀ * Real.log (ρ_init + ρ') / Real.log (1 + δ) + 2) := by ring
    dsimp only [C_T]; linarith
  have h1δ_T : (1 + δ) ^ T ≤ C_pow * (1 / ε) ^ a₀ := by
    have hexp : (1 + δ) ^ T = Real.exp ((T : ℝ) * Real.log (1 + δ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    have hmul_le : (T : ℝ) * Real.log (1 + δ) ≤
        Real.log ((1 + δ) ^ 2) + Real.log (((ρ_init + ρ') / ε) ^ a₀) := by
      have h1 := mul_le_mul_of_nonneg_right hT_le hlog1δ_pos.le
      have h2 : (a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) + 2) *
          Real.log (1 + δ) = Real.log ((1 + δ) ^ 2) + Real.log (((ρ_init + ρ') / ε) ^ a₀) := by
        rw [Real.log_pow, Real.log_rpow (div_pos hρ_sum hε_pos)]
        push_cast
        field_simp [hlog1δ_pos.ne']
        ring
      exact h1.trans_eq h2
    rw [hexp]
    rw [← Real.log_mul (by positivity) (by positivity)] at hmul_le
    have hexp_le := Real.exp_le_exp.mpr hmul_le
    rw [Real.exp_log (by positivity)] at hexp_le
    refine hexp_le.trans_eq ?_
    rw [div_eq_mul_one_div, Real.mul_rpow hρ_sum.le (one_div_pos.mpr hε_pos).le]
    dsimp only [C_pow]; ring
  exact ⟨hT_le, hT_log, h1δ_T⟩

/-- **Remark `rem:fvi_consts` (`L1316–1343`, deterministic-`κ^*` uniform choice)**:
with `ω = omegaUniform`, `κ^* = kappaUniformStar`, `κ_hat = κ^* + δ_κ`, and canonical covering
nets `Net_t` of diameter ratio `ν₀ = 2 + ε₀ / (16 κ_hat D_Θ)`, `n_t = fviSampleCount` satisfies
both the Hoeffding net condition and the `β = ∞` Cramér condition for every step `t : ℕ`. -/
theorem rem_fvi_consts_sample_bound {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] {s_infty : S}
    {P_mdp : S → A → PMF S} {r : S → A → ℝ} {d N K : ℕ} (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) {L : S → ℝ}
    (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    (hD_pos : 0 < Metric.diam scheme.paramSet) {ε₀ δ δ_κ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hδ_κ : 0 < δ_κ) :
    let ω := omegaUniform habs L_layer hτ_seq hanti σ scheme L γ
    let κ_s := kappaUniform habs L_layer hτ_seq hanti σ scheme L γ
    let κ_hat := kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ + δ_κ
    let ν := 2 + ε₀ / (16 * κ_hat * Metric.diam scheme.paramSet)
    0 ≤ ω ∧ 0 < κ_hat ∧ 0 ≤ ν ∧ (∀ s, 0 ≤ κ_s s) ∧ (∀ s, κ_s s < κ_hat) ∧
      (∀ t : ℕ, ∃ Net : Finset (EuclideanSpace ℝ (Fin N)),
        (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet ∧
        Metric.IsCover (Real.toNNReal (fviGeomEps ε₀ δ t / (16 * κ_hat))) scheme.paramSet Net ∧
        ((Net.card : ℝ) ≤ (ν * Metric.diam scheme.paramSet /
          (fviGeomEps ε₀ δ t / (16 * κ_hat))) ^ N)) ∧
      cramerRatePos κ_s σ.toMeasure κ_hat = ⊤ := by
  intro ω κ_s κ_hat ν
  have hω := omegaUniform_nonneg habs L_layer hτ_seq hanti σ hL hcontr.γ_lt_one
  have hκStar_nn : 0 ≤ kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ :=
    mul_nonneg (zetaKappa_nonneg habs L_layer hτ_seq hanti σ scheme L hcontr.γ_lt_one)
      (norm_nonneg L)
  have hκ_hat : 0 < κ_hat := by dsimp only [κ_hat]; linarith
  have hν : 0 ≤ ν := by dsimp only [ν]; positivity
  have hκ_nn := kappaUniform_nonneg habs L_layer hτ_seq hanti σ hL hcontr.γ_lt_one
  have hκ_sup : ∀ s : S, κ_s s < κ_hat := fun s ↦
    (kappaUniform_le_kappaUniformStar habs L_layer hτ_seq hanti σ scheme L
      hcontr.γ_lt_one s).trans_lt (by dsimp only [κ_hat]; linarith)
  refine ⟨hω, hκ_hat, hν, hκ_nn, hκ_sup, fun t ↦ ?_, ?_⟩
  · have hεt := fviGeomEps_pos hε₀ hδ t
    have hδ' : 0 < fviGeomEps ε₀ δ t / (16 * κ_hat) := div_pos hεt (by positivity)
    obtain ⟨Net, hNet_sub, hNet_cov, hNet_card, _⟩ := exists_covering_net_paramSet scheme hδ'
    refine ⟨Net, hNet_sub, hNet_cov, hNet_card.trans (pow_le_pow_left₀ (by positivity) ?_ N)⟩
    have hεt_le : fviGeomEps ε₀ δ t ≤ ε₀ :=
      div_le_self hε₀.le (one_le_pow₀ (by linarith))
    have h1 : 1 ≤ (ε₀ / (16 * κ_hat)) / (fviGeomEps ε₀ δ t / (16 * κ_hat)) :=
      (one_le_div hδ').mpr (div_le_div_of_nonneg_right hεt_le (by positivity))
    have heq : ν * Metric.diam scheme.paramSet / (fviGeomEps ε₀ δ t / (16 * κ_hat)) =
        (ε₀ / (16 * κ_hat)) / (fviGeomEps ε₀ δ t / (16 * κ_hat)) +
          2 * Metric.diam scheme.paramSet / (fviGeomEps ε₀ δ t / (16 * κ_hat)) := by
      dsimp only [ν]
      field_simp [hκ_hat.ne', hD_pos.ne', hεt.ne']
      ring
    linarith
  · obtain ⟨s₀, _⟩ := σ.support_nonempty
    let κ_sup : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ κ_s
    have hlt : κ_sup < κ_hat := (Finset.sup'_lt_iff ⟨s₀, Finset.mem_univ s₀⟩).mpr fun s _ ↦ hκ_sup s
    exact cramerRatePos_eq_top_of_forall_le σ κ_s (fun s ↦ Finset.le_sup' κ_s (Finset.mem_univ s))
      hlt

/-- **Repaired Corollary `coro:fvi` (`L1345–1368`, Appendix A.2 `L2126–2207`, Erratum 6c)**,
generalized to all `ε₀ > 0` without needing `ε₀ < 1 / 4`: using the uniform constants of Remark
`rem:fvi_consts`, geometric accuracy schedule `ε_t = ε₀ / (1 + δ)^t` (`ε₀ > 0`, `δ > 0`), affine
PGD with `0 < η` and `η L_∇ ≤ 1`, and repaired outer horizon
`T(ε) = fviCoroHorizon γ δ ρ_init ρ' ε`:
1. For every `ε > 0`, `E[‖V_{θ̃_{T(ε)}} - Ṽ*‖_{τ, ∞}] ≤ ε`.
2. Asymptotically as `ε → 0⁺`, `∑ t < T(ε), n_t =O[𝓝[>] 0] (log_{1+δ}(1/ε) (1/ε)^{2a₀})` and
   `∑ t < T(ε), c_t =O[𝓝[>] 0] ((1/ε)^{a₀})`. -/
theorem coro_fvi {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {s_infty : S} {P_mdp : S → A → PMF S}
    {r : S → A → ℝ} {d N K : ℕ} (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal)
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (hconv_param : Convex ℝ scheme.paramSet) (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    {γ : ℝ} (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {ρ_init : ℝ} (hρ_nn : 0 ≤ ρ_init)
    (hρ_init : ∀ θ ∈ scheme.paramSet,
      tauNorm (tauFn L_layer.layer τ_seq) (scheme.val θ - pviLimit hcontr) ≤ ρ_init)
    (hD_pos : 0 < Metric.diam scheme.paramSet) {ε₀ δ δ_κ η : ℝ}
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδ_κ : 0 < δ_κ)
    (hη : 0 < η) (hη_lip : η * affineGradLip φ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) :
    let σR : S → ℝ := fun s ↦ (σ s).toReal
    let τ : S → ℝ := tauFn L_layer.layer τ_seq
    let VtildeStar : S → ℝ := pviLimit hcontr
    let ρ' : ℝ := (Real.sqrt ε₀ / (1 - γ)) *
      (2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ)
    let γStar : ℝ := max γ (1 / Real.sqrt (1 + δ))
    let a₀ : ℝ := -(2 / (Real.log γStar / Real.log (1 + δ)))
    let ω : ℝ := omegaUniform habs L_layer hτ_seq hanti σ scheme L γ
    let κ_hat : ℝ := kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ + δ_κ
    let ν : ℝ := 2 + ε₀ / (16 * κ_hat * Metric.diam scheme.paramSet)
    let n_seq : ℕ → ℕ := fun t ↦ fviSampleCount N ω κ_hat ν (Metric.diam scheme.paramSet)
      (fviGeomEps ε₀ δ t)
    let c_seq : ℕ → ℕ := fun t ↦ fviPgdSteps (Metric.diam scheme.paramSet) η (fviGeomEps ε₀ δ t)
    let est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) →
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k Vtarget samples θ_curr ↦
        PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) η θ_curr (c_seq k)
    let T_of : ℝ → ℕ := fun ε ↦ fviCoroHorizon γ δ ρ_init ρ' ε
    (0 < a₀ ∧ γStar < 1 ∧ 0 < ρ') ∧
      (∀ ε : ℝ, 0 < ε →
        ∫ ω_s : ∀ i : Fin (T_of ε), Fin (n_seq i.1) → S,
            tauNorm τ
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s (T_of ε)) -
                VtildeStar)
            ∂fviProdMeasure σ n_seq (T_of ε) ≤ ε) ∧
      ((fun ε : ℝ ↦ ∑ t ∈ Finset.range (T_of ε), (n_seq t : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ (Real.log (1 / ε) / Real.log (1 + δ)) * (1 / ε) ^ (2 * a₀)) ∧
      ((fun ε : ℝ ↦ ∑ t ∈ Finset.range (T_of ε), (c_seq t : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ (1 / ε) ^ a₀) := by
  intro σR τ VtildeStar ρ' γStar a₀ ω κ_hat ν n_seq c_seq est T_of
  have hσ_prob : IsProbDist σR := ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one σ⟩
  have hτ_pos : ∀ s : S, 0 < τ s := tauFn_pos L_layer.layer hτ_seq
  have hc_pos : 0 < cSigmaTau σR τ := cSigmaTau_pos hσ_prob hτ_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hC_pos : 0 < 2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg zero_le_two (tauNorm_nonneg hτ_pos L)) Metric.diam_nonneg)
      (one_div_pos.mpr hc_pos)
  have hρ'_pos : 0 < ρ' := mul_pos (div_pos (Real.sqrt_pos.mpr hε₀) h1γ) hC_pos
  have hρ_sum_pos : 0 < ρ_init + ρ' := add_pos_of_nonneg_of_pos hρ_nn hρ'_pos
  have h1δ_gt : 1 < 1 + δ := by linarith
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos h1δ_gt
  have hγ'_pos : 0 < 1 / Real.sqrt (1 + δ) := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hγ'_lt : 1 / Real.sqrt (1 + δ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hγStar_pos : 0 < γStar := lt_of_lt_of_le hγ'_pos (le_max_right _ _)
  have hγStar_lt : γStar < 1 := max_lt hcontr.γ_lt_one hγ'_lt
  have hlog_γStar_neg : Real.log γStar < 0 := Real.log_neg hγStar_pos hγStar_lt
  have ha₀_pos : 0 < a₀ := by
    have hden_neg : Real.log γStar / Real.log (1 + δ) < 0 :=
      div_neg_of_neg_of_pos hlog_γStar_neg hlog1δ_pos
    dsimp only [a₀]
    exact neg_pos.mpr (div_neg_of_pos_of_neg two_pos hden_neg)
  have ha₀_eq : a₀ = 2 * Real.log (1 + δ) / (-Real.log γStar) := by
    dsimp only [a₀]; field_simp [hlog1δ_pos.ne', hlog_γStar_neg.ne]
  obtain ⟨hω, hκ_hat, hν, hκ_nn, _, hNets, hCram⟩ := rem_fvi_consts_sample_bound habs L_layer
    hτ_seq hanti σ scheme hL hcontr hD_pos hε₀ hδ hδ_κ
  let κ_s := kappaUniform habs L_layer hτ_seq hanti σ scheme L γ
  let Net_seq : ℕ → Finset (EuclideanSpace ℝ (Fin N)) := fun k ↦ (hNets k).choose
  have hNet_sub : ∀ k, (Net_seq k : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet :=
    fun k ↦ (hNets k).choose_spec.1
  have hNet_cov : ∀ k,
      Metric.IsCover (Real.toNNReal (fviGeomEps ε₀ δ k / (16 * κ_hat)))
        scheme.paramSet (Net_seq k) := fun k ↦ (hNets k).choose_spec.2.1
  have hNet_card : ∀ k,
      ((Net_seq k).card : ℝ) ≤
        (ν * Metric.diam scheme.paramSet / (fviGeomEps ε₀ δ k / (16 * κ_hat))) ^ N :=
    fun k ↦ (hNets k).choose_spec.2.2
  have hfvi := (thm_fvi_affine_pgd L_layer hτ_seq σ hσ_pos scheme hconv_param b φ haff hL
    hcontr hρ_init (κ_seq := fun _ ↦ κ_s) n_seq c_seq Net_seq
    (fviGeomEps_pos hε₀ hδ) (fviGeomEps_antitone hε₀ hδ)
    (fviGeomEps_tendsto_zero hδ) (fun _ ↦ hω) (fun _ ↦ hν) (fun _ s ↦ hκ_nn s)
    (fun _ _ hVtilde θ hθ θ' hθ' s ↦
      abs_fviLossSample_sub_le_kappaUniform habs L_layer hτ_seq hanti σ hL hcontr hVtilde hθ hθ' s)
    (fun _ _ hVtilde θ hθ θ' hθ' ↦
      (hasSubgaussianMGF_shapiroCenteredDiff_uniform habs L_layer hτ_seq hanti σ hL hcontr
        hVtilde hθ hθ').2)
    (fun _ ↦ by
      rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]
      obtain ⟨s₀, hs₀⟩ := σ.support_nonempty
      have hlt_sum : ∑ s : S, (σ s).toReal * κ_s s < ∑ s : S, (σ s).toReal * κ_hat :=
        Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left
          ((kappaUniform_le_kappaUniformStar habs L_layer hτ_seq hanti σ scheme L
            hcontr.γ_lt_one s).trans (by dsimp only [κ_hat]; linarith)) ENNReal.toReal_nonneg)
          ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left
            ((kappaUniform_le_kappaUniformStar habs L_layer hτ_seq hanti σ scheme L
              hcontr.γ_lt_one s₀).trans_lt (by dsimp only [κ_hat]; linarith))
            (ENNReal.toReal_pos ((PMF.mem_support_iff σ s₀).mp hs₀) (PMF.apply_ne_top σ s₀))⟩
      simpa only [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] using hlt_sum)
    hNet_sub hNet_cov hNet_card (fun k ↦ one_le_fviSampleCount N ω κ_hat ν _ _)
    (fun k ↦ hoeff_le_fviSampleCount N ω κ_hat ν _ _)
    (fun _ ↦ Or.inl hCram)
    (fun _ ↦ hη) (fun _ ↦ hη_lip)
    (fun k ↦ fviPgdSteps_spec hη (fviGeomEps_pos hε₀ hδ k)) hθ₀).1
  refine ⟨⟨ha₀_pos, hγStar_lt, hρ'_pos⟩, fun ε hε ↦ ?_, ?_, ?_⟩
  · let T : ℕ := T_of ε
    have hT1 : 1 ≤ T := by dsimp only [T, T_of, fviCoroHorizon]; omega
    let t : Fin T := ⟨T / 2, by omega⟩
    have hinf_le := (hfvi T hT1).trans (Finset.inf'_le _ (Finset.mem_univ t))
    have hpow_ge : ((T : ℝ) - 1) / 2 ≤ ((T - t.1 : ℕ) : ℝ) := by
      have hnat : T ≤ 2 * (T - t.1) := by dsimp only [t]; omega
      have hreal : (T : ℝ) ≤ 2 * ((T - t.1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hhalf_ge : ((T : ℝ) - 1) / 2 ≤ (t.1 : ℝ) := by
      have hnat : T - 1 ≤ 2 * t.1 := by dsimp only [t]; omega
      have hreal : ((T - 1 : ℕ) : ℝ) ≤ 2 * (t.1 : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hT1, Nat.cast_one] at hreal
      linarith
    have hγ_le : γ ^ (T - t.1) ≤ γStar ^ (((T : ℝ) - 1) / 2) := by
      calc
        γ ^ (T - t.1) ≤ γStar ^ (T - t.1) :=
          pow_le_pow_left₀ hcontr.γ_nonneg (le_max_left _ _) (T - t.1)
        _ = γStar ^ ((T - t.1 : ℕ) : ℝ) := (Real.rpow_natCast γStar (T - t.1)).symm
        _ ≤ γStar ^ (((T : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hγStar_pos hγStar_lt.le hpow_ge
    have hsqrt_t :
        Real.sqrt (fviGeomEps ε₀ δ t.1) = Real.sqrt ε₀ * (1 / Real.sqrt (1 + δ)) ^ t.1 := by
      rw [fviGeomEps, Real.sqrt_div hε₀.le, sqrt_one_add_pow (by positivity), one_div_pow]
      ring
    have hγ'_le : (1 / Real.sqrt (1 + δ)) ^ t.1 ≤ γStar ^ (((T : ℝ) - 1) / 2) := by
      calc
        (1 / Real.sqrt (1 + δ)) ^ t.1 ≤ γStar ^ t.1 :=
          pow_le_pow_left₀ hγ'_pos.le (le_max_right _ _) t.1
        _ = γStar ^ ((t.1 : ℕ) : ℝ) := (Real.rpow_natCast γStar t.1).symm
        _ ≤ γStar ^ (((T : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hγStar_pos hγStar_lt.le hhalf_ge
    have hT_sub1_ge : a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) ≤ (T : ℝ) - 1 := by
      dsimp only [T, T_of, fviCoroHorizon]
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hceil_real :
          (⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ : ℝ) ≤
            (Int.toNat ⌈a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ))⌉ : ℝ) := by
        exact_mod_cast Int.self_le_toNat _
      exact (Int.le_ceil _).trans hceil_real
    have hlog_bd : Real.log γStar * (((T : ℝ) - 1) / 2) ≤ Real.log (ε / (ρ_init + ρ')) := by
      have hneg_log : 0 < -Real.log γStar := neg_pos.mpr hlog_γStar_neg
      have h1 : Real.log ((ρ_init + ρ') / ε) / (-Real.log γStar) ≤ ((T : ℝ) - 1) / 2 := by
        have h2 := div_le_div_of_nonneg_right hT_sub1_ge zero_le_two
        have heq : a₀ * (Real.log ((ρ_init + ρ') / ε) / Real.log (1 + δ)) / 2 =
            Real.log ((ρ_init + ρ') / ε) / (-Real.log γStar) := by
          rw [ha₀_eq]; field_simp [hlog1δ_pos.ne', hneg_log.ne']
        rwa [heq] at h2
      have hmul := mul_le_mul_of_nonneg_right h1 hneg_log.le
      rw [div_mul_cancel₀ _ hneg_log.ne'] at hmul
      have hinv : Real.log (ε / (ρ_init + ρ')) = -Real.log ((ρ_init + ρ') / ε) := by
        rw [← inv_div (ρ_init + ρ') ε, Real.log_inv]
      linarith
    have hrpow_le : γStar ^ (((T : ℝ) - 1) / 2) ≤ ε / (ρ_init + ρ') := by
      rw [Real.rpow_def_of_pos hγStar_pos, ← Real.exp_log (div_pos hε hρ_sum_pos)]
      exact Real.exp_le_exp.mpr hlog_bd
    calc
      ∫ ω_s : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ
            (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T
          ≤ γ ^ (T - t.1) * ρ_init + (Real.sqrt (fviGeomEps ε₀ δ t.1) / (1 - γ)) *
              (2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ) := hinf_le
      _ = γ ^ (T - t.1) * ρ_init + (1 / Real.sqrt (1 + δ)) ^ t.1 * ρ' := by
          rw [hsqrt_t]; dsimp only [ρ']; ring
      _ ≤ γStar ^ (((T : ℝ) - 1) / 2) * ρ_init + γStar ^ (((T : ℝ) - 1) / 2) * ρ' :=
          add_le_add (mul_le_mul_of_nonneg_right hγ_le hρ_nn)
            (mul_le_mul_of_nonneg_right hγ'_le hρ'_pos.le)
      _ = (ρ_init + ρ') * γStar ^ (((T : ℝ) - 1) / 2) := by ring
      _ ≤ (ρ_init + ρ') * (ε / (ρ_init + ρ')) :=
          mul_le_mul_of_nonneg_left hrpow_le hρ_sum_pos.le
      _ = ε := mul_div_cancel₀ ε hρ_sum_pos.ne'
  · have harg : 0 < 16 * ν * Metric.diam scheme.paramSet * κ_hat / ε₀ := by positivity
    let B₁ : ℝ := ((N : ℝ) + 1 / 2) * Real.log (1 + δ)
    let B₂ : ℝ := max 0 ((N : ℝ) * Real.log (16 * ν * Metric.diam scheme.paramSet * κ_hat / ε₀) +
      (1 / 2 : ℝ) * Real.log (1 / ε₀))
    have hB1 : 0 ≤ B₁ := mul_nonneg (by positivity) hlog1δ_pos.le
    have hB2 : 0 ≤ B₂ := le_max_left _ _
    let C_T : ℝ := a₀ + (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) /
      Real.log (1 + δ)
    have hCT_pos : 0 < C_T := by dsimp only [C_T]; positivity
    let C_pow : ℝ := (1 + δ) ^ 2 * (ρ_init + ρ') ^ a₀
    let C_samp : ℝ := 2 * C_T + (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * C_T + B₂) * (C_pow ^ 2 / δ)
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_samp, ?_⟩
    have hcut : 0 < min (ρ_init + ρ') (1 / (1 + δ)) :=
      lt_min hρ_sum_pos (one_div_pos.mpr (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hcut] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_rho : ε < ρ_init + ρ' := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_inv : 1 + δ < 1 / ε := by
      have := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact (lt_div_iff₀ hε_pos).mpr (by
        have := (lt_div_iff₀ (by positivity : 0 < 1 + δ)).mp this; linarith)
    have hlog_inv_ge : 1 ≤ Real.log (1 / ε) / Real.log (1 + δ) :=
      (one_le_div hlog1δ_pos).mpr (Real.log_le_log (by linarith) hε_inv.le)
    have hlog_inv_pos : 0 < Real.log (1 / ε) / Real.log (1 + δ) :=
      lt_of_lt_of_le zero_lt_one hlog_inv_ge
    obtain ⟨_, hT_log, h1δ_T⟩ := fviCoroHorizon_bounds hδ hρ_sum_pos ha₀_pos hε_pos hε_rho hε_inv
    have h1δ_2T : (1 + δ) ^ (2 * T_of ε) ≤ C_pow ^ 2 * (1 / ε) ^ (2 * a₀) := by
      have hsq := pow_le_pow_left₀ (by positivity) h1δ_T 2
      have hpow_lhs : ((1 + δ) ^ T_of ε) ^ 2 = (1 + δ) ^ (2 * T_of ε) := by
        rw [← pow_mul, mul_comm (T_of ε) 2]
      have heps_sq : ((1 / ε) ^ a₀) ^ 2 = (1 / ε) ^ (2 * a₀) := by
        rw [← Real.rpow_natCast ((1 / ε) ^ a₀) 2, ← Real.rpow_mul (one_div_pos.mpr hε_pos).le,
          Nat.cast_ofNat, mul_comm a₀ 2]
      calc
        (1 + δ) ^ (2 * T_of ε) = ((1 + δ) ^ T_of ε) ^ 2 := hpow_lhs.symm
        _ ≤ (C_pow * (1 / ε) ^ a₀) ^ 2 := hsq
        _ = C_pow ^ 2 * (1 / ε) ^ (2 * a₀) := by rw [mul_pow, heps_sq]
    have h1_le_rpow : (1 : ℝ) ≤ (1 / ε) ^ (2 * a₀) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hsum_bd : ∑ t ∈ Finset.range (T_of ε), (n_seq t : ℝ) ≤
        2 * (T_of ε : ℝ) +
          (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ (2 * T_of ε) / δ) := by
      have hstep : ∀ t ∈ Finset.range (T_of ε), (n_seq t : ℝ) ≤
          2 + (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t := by
        intro t ht
        have ht_le : (t : ℝ) ≤ (T_of ε : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
        refine (fviSampleCount_le_geom hε₀ hδ harg t).trans ?_
        have h1 : B₁ * (t : ℝ) + B₂ ≤ B₁ * (T_of ε : ℝ) + B₂ := by gcongr
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * ω ^ 2 / ε₀ ^ 2)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((1 + δ) ^ 2) ^ t)
        dsimp only [B₁, B₂] at h3 ⊢
        linarith
      calc
        ∑ t ∈ Finset.range (T_of ε), (n_seq t : ℝ)
            ≤ ∑ t ∈ Finset.range (T_of ε),
                (2 + (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ 2) ^ t) :=
              Finset.sum_le_sum hstep
        _ = 2 * (T_of ε : ℝ) +
              (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) *
                ∑ t ∈ Finset.range (T_of ε), ((1 + δ) ^ 2) ^ t := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum]; ring_nf
        _ ≤ _ := by gcongr; exact geom_sum_sq_le hδ (T_of ε)
    have hlin_bd :
        B₁ * (T_of ε : ℝ) + B₂ ≤ (B₁ * C_T + B₂) * (Real.log (1 / ε) / Real.log (1 + δ)) := by
      have h1 : B₁ * (T_of ε : ℝ) ≤ B₁ * (C_T * (Real.log (1 / ε) / Real.log (1 + δ))) :=
        mul_le_mul_of_nonneg_left hT_log hB1
      have h2 : B₂ ≤ B₂ * (Real.log (1 / ε) / Real.log (1 + δ)) := by
        simpa using mul_le_mul_of_nonneg_left hlog_inv_ge hB2
      linarith [show (B₁ * C_T + B₂) * (Real.log (1 / ε) / Real.log (1 + δ)) =
        B₁ * (C_T * (Real.log (1 / ε) / Real.log (1 + δ))) +
          B₂ * (Real.log (1 / ε) / Real.log (1 + δ)) by ring]
    have hmain_rhs : 2 * (T_of ε : ℝ) +
          (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ (2 * T_of ε) / δ) ≤
        C_samp * ((Real.log (1 / ε) / Real.log (1 + δ)) * (1 / ε) ^ (2 * a₀)) := by
      have hpart1 : 2 * (T_of ε : ℝ) ≤
          2 * C_T * ((Real.log (1 / ε) / Real.log (1 + δ)) * (1 / ε) ^ (2 * a₀)) := by
        have h1 : (T_of ε : ℝ) ≤
            (C_T * (Real.log (1 / ε) / Real.log (1 + δ))) * (1 / ε) ^ (2 * a₀) :=
          hT_log.trans (le_mul_of_one_le_right
            (mul_nonneg hCT_pos.le hlog_inv_pos.le) h1_le_rpow)
        linarith
      have hpart2 :
          (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ (2 * T_of ε) / δ) ≤
            (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * C_T + B₂) * (C_pow ^ 2 / δ) *
              ((Real.log (1 / ε) / Real.log (1 + δ)) * (1 / ε) ^ (2 * a₀)) := by
        have hpow_div : (1 + δ) ^ (2 * T_of ε) / δ ≤ (C_pow ^ 2 / δ) * (1 / ε) ^ (2 * a₀) := by
          have hdiv := div_le_div_of_nonneg_right h1δ_2T hδ.le
          have heq : C_pow ^ 2 * (1 / ε) ^ (2 * a₀) / δ =
              (C_pow ^ 2 / δ) * (1 / ε) ^ (2 * a₀) := by ring
          linarith
        calc
          (32 * ω ^ 2 / ε₀ ^ 2) * (B₁ * (T_of ε : ℝ) + B₂) * ((1 + δ) ^ (2 * T_of ε) / δ)
              ≤ (32 * ω ^ 2 / ε₀ ^ 2) *
                  ((B₁ * C_T + B₂) * (Real.log (1 / ε) / Real.log (1 + δ))) *
                  ((C_pow ^ 2 / δ) * (1 / ε) ^ (2 * a₀)) := by gcongr
          _ = _ := by ring
      dsimp only [C_samp]; linarith
    have hnn_L : 0 ≤ ∑ t ∈ Finset.range (T_of ε), (n_seq t : ℝ) :=
      Finset.sum_nonneg fun t _ ↦ Nat.cast_nonneg _
    have hnn_R : 0 ≤ (Real.log (1 / ε) / Real.log (1 + δ)) * (1 / ε) ^ (2 * a₀) :=
      mul_nonneg hlog_inv_pos.le (by positivity)
    rw [Real.norm_of_nonneg hnn_L, Real.norm_of_nonneg hnn_R]
    exact hsum_bd.trans hmain_rhs
  · let C_T : ℝ := a₀ + (a₀ * max 0 (Real.log (ρ_init + ρ')) + 2 * Real.log (1 + δ)) /
      Real.log (1 + δ)
    have hCT_pos : 0 < C_T := by dsimp only [C_T]; positivity
    let C_pow : ℝ := (1 + δ) ^ 2 * (ρ_init + ρ') ^ a₀
    let D_Θ := Metric.diam scheme.paramSet
    let C_pgd : ℝ := (D_Θ ^ 2 / (η * ε₀ * δ)) * C_pow + C_T / (a₀ * Real.log (1 + δ))
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_pgd, ?_⟩
    have hcut : 0 < min (ρ_init + ρ') (1 / (1 + δ)) :=
      lt_min hρ_sum_pos (one_div_pos.mpr (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hcut] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_rho : ε < ρ_init + ρ' := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_inv : 1 + δ < 1 / ε := by
      have := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact (lt_div_iff₀ hε_pos).mpr (by
        have := (lt_div_iff₀ (by positivity : 0 < 1 + δ)).mp this; linarith)
    obtain ⟨_, hT_log, h1δ_T⟩ := fviCoroHorizon_bounds hδ hρ_sum_pos ha₀_pos hε_pos hε_rho hε_inv
    have hT_rpow : (T_of ε : ℝ) ≤ (C_T / (a₀ * Real.log (1 + δ))) * (1 / ε) ^ a₀ := by
      have hlog_le := Real.log_le_rpow_div (one_div_pos.mpr hε_pos).le ha₀_pos
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog1δ_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv hCT_pos.le
      refine hT_log.trans (hmul.trans_eq ?_)
      field_simp [hlog1δ_pos.ne', ha₀_pos.ne']
    have hsum_c : ∑ t ∈ Finset.range (T_of ε), (c_seq t : ℝ) ≤
        (D_Θ ^ 2 / (η * ε₀ * δ)) * (1 + δ) ^ (T_of ε) + (T_of ε : ℝ) := by
      have hterm : ∀ t ∈ Finset.range (T_of ε), (c_seq t : ℝ) ≤
          (D_Θ ^ 2 / (η * ε₀)) * (1 + δ) ^ t + 1 := fun t _ ↦ by
        dsimp only [c_seq, fviPgdSteps]
        have hεt := fviGeomEps_pos hε₀ hδ t
        have hlt := Nat.ceil_lt_add_one (div_nonneg (sq_nonneg D_Θ) (mul_pos hη hεt).le)
        have heq : D_Θ ^ 2 / (η * fviGeomEps ε₀ δ t) = (D_Θ ^ 2 / (η * ε₀)) * (1 + δ) ^ t := by
          dsimp only [fviGeomEps]; field_simp [hη.ne', hε₀.ne']
        linarith
      calc
        ∑ t ∈ Finset.range (T_of ε), (c_seq t : ℝ)
            ≤ ∑ t ∈ Finset.range (T_of ε), ((D_Θ ^ 2 / (η * ε₀)) * (1 + δ) ^ t + 1) :=
              Finset.sum_le_sum hterm
        _ = (D_Θ ^ 2 / (η * ε₀)) * (∑ t ∈ Finset.range (T_of ε), (1 + δ) ^ t) + (T_of ε : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, ← Finset.mul_sum]
        _ ≤ (D_Θ ^ 2 / (η * ε₀)) * ((1 + δ) ^ (T_of ε) / δ) + (T_of ε : ℝ) := by
              gcongr; exact geom_sum_pow_le hδ (T_of ε)
        _ = (D_Θ ^ 2 / (η * ε₀ * δ)) * (1 + δ) ^ (T_of ε) + (T_of ε : ℝ) := by ring
    have hfinal : (D_Θ ^ 2 / (η * ε₀ * δ)) * (1 + δ) ^ (T_of ε) + (T_of ε : ℝ) ≤
        C_pgd * (1 / ε) ^ a₀ := by
      have h1 : (D_Θ ^ 2 / (η * ε₀ * δ)) * (1 + δ) ^ (T_of ε) ≤
          (D_Θ ^ 2 / (η * ε₀ * δ)) * (C_pow * (1 / ε) ^ a₀) :=
        mul_le_mul_of_nonneg_left h1δ_T (by positivity)
      dsimp only [C_pgd]; linarith
    have hnn_L : 0 ≤ ∑ t ∈ Finset.range (T_of ε), (c_seq t : ℝ) :=
      Finset.sum_nonneg fun t _ ↦ Nat.cast_nonneg _
    have hnn_R : 0 ≤ (1 / ε) ^ a₀ := by positivity
    rw [Real.norm_of_nonneg hnn_L, Real.norm_of_nonneg hnn_R]
    exact hsum_c.trans hfinal

end UniformConstsAndCorollary

end Papers.arxiv_2512_08601

end
