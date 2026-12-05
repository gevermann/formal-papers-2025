module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.ExamplesAndSimulations
public import Papers.arxiv_2509_14876.Model
public import Papers.arxiv_2509_14876.SolowExistence
public import Papers.arxiv_2509_14876.WitnessCalculusHelpers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.CapitalConsumptionBounds

/-!
# Analytical Trajectory Witnesses for the Ramsey–Allee Model

Constructive non-constant trajectory witnesses across the dynamical regimes of Wang and Shikhman,
*"Ramsey model of optimal growth with Allee effect"* (`arXiv:2509.14876v1`), formalized in Lean 4
under standard Lean axioms:

1. **Case II intermediate-regime witness (`exists_nonconstant_ramseyAllee_witness`)**:
   Non-constant Pontryagin extremal `(k, c, lam, L)` on `sqrtProd` in `L₀ ∈ (N, M)` with
   `A.r < R.δ`, `0 < c(t) < f(k(t))`, and discounted transversality.
2. **Capital comparison sandwich witness (`exists_ramseyAllee_sandwich_witness`)**:
   Instantiation of `lowerCapTraj` and `solowAlleeHalfCap` on the Case II trajectory verifying
   `k₁(t) ≤ k(t) ≤ k₂(t)` for all `t ≥ 0` via `lowerCap_le_capital` and `capital_le_solowUpper`.
3. **Case I boundary witnesses (`exists_nonconstant_caseI_ramseyAllee_witness`,
   `exists_ramseyAllee_caseI_witness`)**:
   Non-constant zero-consumption trajectory converging to `(k*_0, 0)`.
4. **Sub-threshold capital blow-up witness (`exists_ramseyAllee_blowup_witness`)**:
   Non-constant Ramsey–Allee trajectory with `R.δ < A.r` and `L₀ < A.N`, `0 < c(t) < f(k(t))`
   for all `t ≥ 0`, and `Tendsto k atTop atTop`.
-/

public section
noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

private lemma ratioZ_zero (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (z₀ : ℝ) :
    ratioZ R A L y z₀ 0 = z₀ := by
  rw [ratioZ_apply, ratioMu_apply]; simp

private def caseIIR : RamseyParams := ⟨1 / 16, 7 / 8, 2, by norm_num, by norm_num, by norm_num⟩
private def caseIIA : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private def caseIIL (t : ℝ) : ℝ := 1 + (1 + Real.exp (-caseIIA.r * t)) ^ (-1 / 2 : ℝ)
private def caseIIY (t : ℝ) : ℝ := caseIIL t * Real.exp t * alleePsi 1 1 t

private lemma caseIIL_eq (t : ℝ) : caseIIL t = 1 + 1 / Real.sqrt (1 + Real.exp (-t / 4)) := by
  dsimp [caseIIL, caseIIA]
  rw [show -(1 / 4 : ℝ) * t = -t / 4 by ring, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
private lemma caseIIL_bounds (t : ℝ) : 1 < caseIIL t ∧ caseIIL t < 2 := by
  rw [caseIIL_eq]
  have hw_gt : 1 < Real.sqrt (1 + Real.exp (-t / 4)) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1
      (Real.exp_pos _)))
  exact ⟨lt_add_of_pos_right 1 (by positivity),
    by linarith [(div_lt_one (by positivity : 0 < Real.sqrt (1 + Real.exp (-t / 4)))).mpr hw_gt]⟩
private lemma caseIIL_ge {t : ℝ} (ht : 0 ≤ t) : (17 : ℝ) / 10 < caseIIL t := by
  rw [caseIIL_eq]
  have hexp := Real.exp_le_one_iff.mpr (by linarith : -t / 4 ≤ 0)
  have hw_le : Real.sqrt (1 + Real.exp (-t / 4)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hsq : (7 : ℝ) / 10 < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      show (7 / 10 : ℝ) * Real.sqrt 2 = Real.sqrt ((7 / 10) ^ 2 * 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)], ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [one_div_le_one_div_of_le (by positivity) hw_le]
private lemma caseIIPsi_hasDerivAt (t : ℝ) :
    HasDerivAt (alleePsi 1 1) (-Real.exp (-t) / caseIIL t) t := by
  have hL_ne : 1 + (1 : ℝ) * (1 + (1 : ℝ) * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) ≠ 0 := by
    have h := (caseIIL_bounds t).1; dsimp [caseIIL, caseIIA] at h; ring_nf at h ⊢; linarith
  convert alleePsi_hasDerivAt (ε := 1) (c := 1) (t := t) (by norm_num) one_ne_zero
    (by positivity) hL_ne using 2
  dsimp [caseIIL, caseIIA]; ring_nf
private lemma caseIIY_hasDerivAt (t : ℝ) :
    HasDerivAt caseIIY
      ((caseIIR.δ + 2 * caseIIR.ρ + alleeGrowthRate caseIIA (caseIIL t)) * caseIIY t - 1) t := by
  have hL_d : HasDerivAt caseIIL (caseIIL t * alleeGrowthRate caseIIA (caseIIL t)) t := by
    have h := allee_closedForm_hasDerivAt (A := caseIIA) rfl rfl (ε := 1) (c := 1)
      (by norm_num) (by positivity : 0 < 1 + 1 * Real.exp (-caseIIA.r * t))
    convert h using 2 <;> simp [caseIIL]
  exact prod_exp_hasDerivAt (by norm_num [caseIIR])
    (by linarith [(caseIIL_bounds t).1] : 0 < caseIIL t).ne' hL_d (caseIIPsi_hasDerivAt t)
private lemma caseIIY_bounds {t : ℝ} (ht : 0 ≤ t) :
    (17 / 20 : ℝ) ≤ caseIIY t ∧ caseIIY t ≤ 2 := by
  have hΨ_lim : Tendsto (alleePsi 1 1) atTop (𝓝 0) := alleePsi_tendsto_zero 1 1
  have hlb := tail_exp_linear_nonneg (-1 / 2) 1 caseIIPsi_hasDerivAt hΨ_lim (fun s ↦ by
    have hinv : 1 / 2 < 1 / caseIIL s :=
      one_div_lt_one_div_of_lt (by linarith [(caseIIL_bounds s).1]) (caseIIL_bounds s).2
    rw [show -(-1 / 2 : ℝ) * Real.exp (-s) + 1 * (-Real.exp (-s) / caseIIL s) =
      Real.exp (-s) * (1 / 2 - 1 / caseIIL s) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) t
  have hub := tail_exp_linear_nonneg 1 (-1) caseIIPsi_hasDerivAt hΨ_lim (fun s ↦ by
    have hinv : 1 / caseIIL s < 1 :=
      (div_lt_one (by linarith [(caseIIL_bounds s).1])).mpr (caseIIL_bounds s).1
    rw [show -(1 : ℝ) * Real.exp (-s) + (-1) * (-Real.exp (-s) / caseIIL s) =
      Real.exp (-s) * (1 / caseIIL s - 1) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) t
  have hLt_ge := caseIIL_ge ht; have hLt_lt := (caseIIL_bounds t).2
  have hexp_pos := Real.exp_pos t
  have hcancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_⟩
  · calc (17 / 20 : ℝ) ≤ caseIIL t * (1 / 2) := by linarith
      _ = caseIIL t * Real.exp t * ((1 / 2) * Real.exp (-t)) := by
        rw [mul_assoc, mul_left_comm (Real.exp t), hcancel, mul_one]
      _ ≤ caseIIL t * Real.exp t * alleePsi 1 1 t :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_pos (by linarith) hexp_pos).le
  · calc caseIIL t * Real.exp t * alleePsi 1 1 t
        ≤ caseIIL t * Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_pos (by linarith) hexp_pos).le
      _ = caseIIL t := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ 2 := hLt_lt.le

private lemma caseII_witness_core :
    let z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
    let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / caseIIY t
    caseIIA.r < caseIIR.δ ∧ caseIIL 0 ∈ Ioo caseIIA.N caseIIA.M ∧
      IsRamseyAlleeSolOn sqrtProd caseIIR caseIIA k c caseIIL 0 ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t)) ∧
      (∀ t ≥ (0 : ℝ), z t ≤ 8 / 11) ∧ caseIIL 0 ≠ caseIIL 1 ∧ k 0 ≠ k 1 := by
  have hL_sol := allee_regime_two_closedForm (A := caseIIA) rfl rfl
  have hyC : Continuous caseIIY :=
    continuous_iff_continuousAt.mpr fun t ↦ (caseIIY_hasDerivAt t).continuousAt
  obtain ⟨hsol, hz_pos, hk_pos, hc_pos, _, _⟩ := ramseyAllee_of_ratio_ode (R := caseIIR) rfl
    (A := caseIIA) (L := caseIIL) (y := caseIIY) (z₀ := 1 / 5) (by norm_num) hL_sol.1
    hyC.continuousOn
    (fun t ht ↦ lt_of_lt_of_le (by norm_num) (caseIIY_bounds (mem_Ici.mp ht)).1)
    (fun t _ ↦ caseIIY_hasDerivAt t)
  set z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
  let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / caseIIY t
  have hqC := ratioQ_continuousOn (R := caseIIR) (A := caseIIA)
    ((isAlleePopulationOn_iff caseIIA caseIIL 0).mp hL_sol.1).1 hyC.continuousOn
    (fun t ht ↦ lt_of_lt_of_le (by norm_num) (caseIIY_bounds (mem_Ici.mp ht)).1)
  have hq_lb : ∀ s ≥ (0 : ℝ), (11 / 8 : ℝ) ≤ ratioQ caseIIR caseIIA caseIIL caseIIY s :=
    fun s hs ↦ by
      have hn_pos : 0 < alleeGrowthRate caseIIA (caseIIL s) := by
        rw [alleeGrowthRate_apply]; have hM_pos : 0 < caseIIA.M := by norm_num [caseIIA]
        exact mul_pos (mul_pos caseIIA.r_pos (sub_pos.mpr ((div_lt_one hM_pos).mpr
          (caseIIL_bounds s).2))) (sub_pos.mpr ((one_lt_div caseIIA.N_pos).mpr
          (caseIIL_bounds s).1))
      have hy_inv := one_div_le_one_div_of_le
        (by linarith [(caseIIY_bounds hs).1]) (caseIIY_bounds hs).2
      change (11 / 8 : ℝ) ≤ 7 / 8 + alleeGrowthRate caseIIA (caseIIL s) + 1 / caseIIY s; linarith
  have hz_ub : ∀ t ≥ (0 : ℝ), z t ≤ 8 / 11 := fun t ht ↦ by
    simpa [z] using ratioZ_le_inv_of_ratioQ_ge (by norm_num) (by norm_num) hqC hq_lb ht
  have hcf_lt : ∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t) := fun t ht ↦ by
    refine ⟨hc_pos t ht, ?_⟩; have hzt := hz_pos t ht
    rw [perCapitaOutput_sqrtProd (hk_pos t ht).le, Real.sqrt_sq hzt.le]
    have hzy : z t < caseIIY t :=
      lt_of_le_of_lt (hz_ub t ht) (by linarith [(caseIIY_bounds ht).1])
    dsimp [c, k]; rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) (caseIIY_bounds ht).1)]; nlinarith
  have hk_ne : k 0 ≠ k 1 := by
    have hz_d := ratioZ_hasDerivAt hqC (1 / 5)
    let h : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * (z s - 1 / 5) - (1 / 10 : ℝ) * s
    have hh_d : ∀ s : ℝ, HasDerivAt h
        (Real.exp (2 * s) * (1 / 10 +
          (2 - ratioQ caseIIR caseIIA caseIIL caseIIY (max s 0) / 2) * z s) - 1 / 10) s :=
      fun s ↦ (((hasDerivAt_exp_mul (a := 2) s).mul ((hz_d s).sub_const (1 / 5))).sub
        ((hasDerivAt_id s).const_mul (1 / 10 : ℝ))).congr_deriv (by ring)
    have hgle := le_of_hasDerivAt_nonneg (a := 0) (b := 1) zero_le_one
      (fun s _ ↦ hh_d s) fun s hs ↦ by
        rw [max_eq_left hs.1.le]
        have hn_ub : alleeGrowthRate caseIIA (caseIIL s) ≤ 1 / 32 := by
          rw [alleeGrowthRate_apply]; norm_num [caseIIA]; nlinarith [sq_nonneg (caseIIL s - 3 / 2)]
        have hy_inv : 1 / caseIIY s ≤ 20 / 17 :=
          (one_div_le_one_div_of_le (by norm_num) (caseIIY_bounds hs.1.le).1).trans_eq
            (by norm_num)
        have hqs_le : ratioQ caseIIR caseIIA caseIIL caseIIY s ≤ 337 / 160 := by
          change 7 / 8 + alleeGrowthRate caseIIA (caseIIL s) + 1 / caseIIY s ≤ 337 / 160; linarith
        have hterm := mul_nonneg
          (by linarith : 0 ≤ 2 - ratioQ caseIIR caseIIA caseIIL caseIIY s / 2)
          (hz_pos s hs.1.le).le
        nlinarith [Real.one_le_exp (by linarith [hs.1] : 0 ≤ 2 * s)]
    have hz0 : z 0 = 1 / 5 := ratioZ_zero ..
    have hz1_gt : 1 / 5 < z 1 := by
      dsimp [h] at hgle; rw [hz0] at hgle; have hexp2 := Real.exp_pos 2; nlinarith
    dsimp [k]; rw [hz0]; nlinarith
  have hL_ne : caseIIL 0 ≠ caseIIL 1 := by
    have hlt : caseIIL 0 < caseIIL 1 := by
      rw [caseIIL_eq 0, caseIIL_eq 1]
      have hexp := Real.exp_lt_exp.mpr (by norm_num : (-1 / 4 : ℝ) < 0)
      have hw : Real.sqrt (1 + Real.exp (-1 / 4)) < Real.sqrt (1 + Real.exp (-0 / 4)) := by
        rw [neg_zero, zero_div]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      linarith [one_div_lt_one_div_of_lt (by positivity : 0 < Real.sqrt (1 + Real.exp (-1 / 4))) hw]
    exact hlt.ne
  exact ⟨by norm_num [caseIIA, caseIIR], hL_sol.2.2.1, hsol, hcf_lt, hz_ub, hL_ne, hk_ne⟩

/-- Full non-constant, non-degenerate coupled Ramsey–Allee extremal witness in the regime
`L₀ ∈ (N, M)` satisfying Inada conditions, `A.r < R.δ`, `0 < c(t) < f(k(t))` for all `t ≥ 0`,
Pontryagin optimality, and discounted transversality. -/
theorem exists_nonconstant_ramseyAllee_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k c lam L : ℝ → ℝ),
      HasInadaConditions P ∧ A.r < R.δ ∧ L 0 ∈ Ioo A.N A.M ∧
      IsRamseyAlleeSolOn P R A k c L 0 ∧ IsPontryaginExtremalOn P R A k c lam L 0 ∧
      SatisfiesTransversality R k c ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput P (k t)) ∧ L 0 ≠ L 1 ∧ k 0 ≠ k 1 := by
  obtain ⟨hdr, hL0, hsol, hcf_lt, hz_ub, hL_ne, hk_ne⟩ := caseII_witness_core
  set z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
  let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / caseIIY t
  let lam : ℝ → ℝ := fun t ↦ Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ)
  rcases (isRamseyAlleeSolOn_iff sqrtProd caseIIR caseIIA k c caseIIL 0).mp hsol with
    ⟨_, _, _, hk_pos, _, _, _⟩
  have hz_pos : ∀ t ≥ (0 : ℝ), 0 < z t := fun t ht ↦ ratioZ_pos (by norm_num) ht
  have htrans : SatisfiesTransversality caseIIR k c := by
    rw [satisfiesTransversality_iff]
    have hdom : Tendsto (fun t : ℝ ↦ (8 / 11 : ℝ) * Real.sqrt 2 * Real.exp (-t / 16))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_atTop (a := 1) (b := 16) (by norm_num)
        (by norm_num)).const_mul ((8 / 11 : ℝ) * Real.sqrt 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (rpow_nonneg (hcf_lt t ht).1.le _))
          (hk_pos t ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hzt := hz_pos t ht; have hct := (hcf_lt t ht).1
    have hpow : (c t) ^ (-1 / caseIIR.σ) = Real.sqrt (caseIIY t) / z t := by
      rw [show (-1 / caseIIR.σ : ℝ) = -(1 / 2) by norm_num [caseIIR], rpow_neg hct.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg (z t)), Real.sqrt_sq hzt.le, inv_div]
    have hterm : Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ) * k t =
        z t * Real.sqrt (caseIIY t) * Real.exp (-t / 16) := by
      change Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ) * (z t ^ 2) = _
      rw [hpow, show -caseIIR.ρ * t = -t / 16 by dsimp [caseIIR]; ring]; field_simp [hzt.ne']
    rw [hterm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hz_ub t ht)
      (Real.sqrt_le_sqrt (caseIIY_bounds ht).2) (Real.sqrt_nonneg _) (by norm_num))
      (Real.exp_pos _).le
  exact ⟨sqrtProd, caseIIR, caseIIA, k, c, lam, caseIIL, hasInadaConditions_sqrtProd, hdr, hL0,
    hsol, isPontryaginExtremalOn_of_sol hsol fun t ht ↦ (hcf_lt t ht).1, htrans, hcf_lt, hL_ne,
    hk_ne⟩

private lemma caseIIL_ge_sub_exp {t : ℝ} (ht : 0 ≤ t) :
    2 - (1 / 2 : ℝ) * Real.exp (-t / 4) ≤ caseIIL t := by
  rw [caseIIL_eq]
  set x : ℝ := Real.exp (-t / 4)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_le : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (1 + x) * (1 - x / 2) ^ 2 ≤ 1 := by
    have hpow : 0 ≤ x ^ 2 * (3 - x) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by norm_num)
    linarith [show (1 + x) * (1 - x / 2) ^ 2 = 1 - x ^ 2 * (3 - x) / 4 by ring]
  have h1 : (1 - x / 2) ^ 2 ≤ 1 / (1 + x) := (le_div_iff₀' (by linarith)).mpr hsq
  have h2 : 1 - x / 2 ≤ 1 / Real.sqrt (1 + x) := by
    calc 1 - x / 2 ≤ Real.sqrt ((1 - x / 2) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (1 / (1 + x)) := Real.sqrt_le_sqrt h1
      _ = 1 / Real.sqrt (1 + x) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  linarith

private lemma one_div_caseIIL_le {t : ℝ} (ht : 0 ≤ t) :
    1 / caseIIL t ≤ 1 / 2 + (1 / 6 : ℝ) * Real.exp (-t / 4) := by
  have hL_ge := caseIIL_ge_sub_exp ht
  have hexp_le : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL_pos : 0 < caseIIL t := lt_trans zero_lt_one (caseIIL_bounds t).1
  rw [div_le_iff₀ hL_pos]
  nlinarith [Real.exp_pos (-t / 4)]

private lemma caseIIPsi_le_exp {t : ℝ} (ht : 0 ≤ t) :
    alleePsi 1 1 t ≤ (1 / 2 : ℝ) * Real.exp (-t) + (2 / 15 : ℝ) * Real.exp (-5 * t / 4) := by
  let g : ℝ → ℝ :=
    fun s ↦ (1 / 2 : ℝ) * Real.exp (-s) + (2 / 15 : ℝ) * Real.exp (-5 * s / 4) - alleePsi 1 1 s
  have hg_d : ∀ s : ℝ, HasDerivAt g
      (-(1 / 2 : ℝ) * Real.exp (-s) - (1 / 6 : ℝ) * Real.exp (-5 * s / 4) +
        Real.exp (-s) / caseIIL s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-r))
        (-(1 / 2 : ℝ) * Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg_exp s).const_mul (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (2 / 15 : ℝ) * Real.exp (-5 * r / 4))
        (-(1 / 6 : ℝ) * Real.exp (-5 * s / 4)) s := by
      convert (hasDerivAt_exp_neg_div 5 4 s).const_mul (2 / 15 : ℝ) using 1; ring_nf
    exact ((hd1.add hd2).sub (caseIIPsi_hasDerivAt s)).congr_deriv (by ring)
  have hgC : ContinuousOn g (Ici t) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hg_d s).continuousAt).continuousOn
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_atTop zero_lt_one zero_lt_one).const_mul (1 / 2 : ℝ)
    have h2 : Tendsto (fun s : ℝ ↦ (2 / 15 : ℝ) * Real.exp (-5 * s / 4)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_atTop (a := 5) (b := 4) (by norm_num)
        (by norm_num)).const_mul (2 / 15 : ℝ)
    simpa [g] using (h1.add h2).sub (alleePsi_tendsto_zero 1 1)
  have hg_nn := nonneg_of_hasDerivAt_tail_nonpos hgC (fun s _ ↦ hg_d s) (fun s hs ↦ by
    have hs0 : 0 ≤ s := ht.trans (mem_Ioi.mp hs).le
    have hinv := one_div_caseIIL_le hs0
    have hexp_mul : Real.exp (-s) * Real.exp (-s / 4) = Real.exp (-5 * s / 4) := by
      rw [← Real.exp_add]; ring_nf
    have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-s)).le
    have hrewrite : Real.exp (-s) / caseIIL s = Real.exp (-s) * (1 / caseIIL s) := by ring
    linarith) hg_lim
  change 0 ≤ (1 / 2 : ℝ) * Real.exp (-t) + (2 / 15 : ℝ) * Real.exp (-5 * t / 4) - alleePsi 1 1 t
    at hg_nn
  linarith

private lemma caseIIY_tendsto_one : Tendsto caseIIY atTop (𝓝 1) := by
  have hlo : Tendsto (fun t : ℝ ↦ 1 - (1 / 4 : ℝ) * Real.exp (-t / 4)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_exp_neg_div_atTop zero_lt_one zero_lt_four).const_mul (1 / 4 : ℝ))
  have hhi : Tendsto (fun t : ℝ ↦ 1 + (4 / 15 : ℝ) * Real.exp (-t / 4)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_exp_neg_div_atTop zero_lt_one zero_lt_four).const_mul (4 / 15 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  · have hΨ_lb : (1 / 2 : ℝ) * Real.exp (-t) ≤ alleePsi 1 1 t := by
      have hΨ_lim := alleePsi_tendsto_zero 1 1
      have hlb := tail_exp_linear_nonneg (-1 / 2) 1 caseIIPsi_hasDerivAt hΨ_lim (fun s ↦ by
        have hinv : 1 / 2 < 1 / caseIIL s :=
          one_div_lt_one_div_of_lt (by linarith [(caseIIL_bounds s).1]) (caseIIL_bounds s).2
        rw [show -(-1 / 2 : ℝ) * Real.exp (-s) + 1 * (-Real.exp (-s) / caseIIL s) =
          Real.exp (-s) * (1 / 2 - 1 / caseIIL s) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) t
      linarith
    have hL_ge := caseIIL_ge_sub_exp ht
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 1 - (1 / 4 : ℝ) * Real.exp (-t / 4)
        = (2 - (1 / 2 : ℝ) * Real.exp (-t / 4)) * (1 / 2) := by ring
      _ ≤ caseIIL t * (1 / 2) := by linarith
      _ = caseIIL t * Real.exp t * ((1 / 2 : ℝ) * Real.exp (-t)) := by
        rw [mul_assoc, mul_left_comm (Real.exp t), hcancel, mul_one]
      _ ≤ caseIIY t := mul_le_mul_of_nonneg_left hΨ_lb
        (mul_nonneg (by linarith [(caseIIL_bounds t).1]) (Real.exp_pos t).le)
  · have hΨ_ub := caseIIPsi_le_exp ht
    have hL_lt := (caseIIL_bounds t).2
    have hL_pos : 0 < caseIIL t := lt_trans zero_lt_one (caseIIL_bounds t).1
    have hexp_pos := Real.exp_pos t
    have hcancel1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcancel2 : Real.exp t * Real.exp (-5 * t / 4) = Real.exp (-t / 4) := by
      rw [← Real.exp_add]; ring_nf
    calc caseIIY t = caseIIL t * Real.exp t * alleePsi 1 1 t := rfl
      _ ≤ caseIIL t * Real.exp t *
          ((1 / 2 : ℝ) * Real.exp (-t) + (2 / 15 : ℝ) * Real.exp (-5 * t / 4)) :=
        mul_le_mul_of_nonneg_left hΨ_ub (mul_nonneg hL_pos.le hexp_pos.le)
      _ = caseIIL t * ((1 / 2 : ℝ) + (2 / 15 : ℝ) * Real.exp (-t / 4)) := by
        rw [mul_add, mul_assoc (caseIIL t), mul_left_comm (Real.exp t), hcancel1, mul_one,
          mul_assoc (caseIIL t), mul_left_comm (Real.exp t), hcancel2]; ring
      _ ≤ 2 * ((1 / 2 : ℝ) + (2 / 15 : ℝ) * Real.exp (-t / 4)) :=
        mul_le_mul_of_nonneg_right hL_lt.le (by positivity)
      _ = 1 + (4 / 15 : ℝ) * Real.exp (-t / 4) := by ring

private lemma caseII_z_tendsto :
    Tendsto (ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)) atTop (𝓝 (8 / 15)) := by
  set z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
  have hL_sol := allee_regime_two_closedForm (A := caseIIA) rfl rfl
  have hyC : Continuous caseIIY :=
    continuous_iff_continuousAt.mpr fun t ↦ (caseIIY_hasDerivAt t).continuousAt
  have hqC := ratioQ_continuousOn (R := caseIIR) (A := caseIIA)
    ((isAlleePopulationOn_iff caseIIA caseIIL 0).mp hL_sol.1).1 hyC.continuousOn
    (fun t ht ↦ lt_of_lt_of_le (by norm_num) (caseIIY_bounds (mem_Ici.mp ht)).1)
  have hz_d := ratioZ_hasDerivAt hqC (1 / 5)
  have hzC : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_d t).continuousAt
  have hn_lim : Tendsto (fun t ↦ alleeGrowthRate caseIIA (caseIIL t)) atTop (𝓝 0) := by
    have hL_lim : Tendsto caseIIL atTop (𝓝 caseIIA.M) := hL_sol.2.2.2
    have hcont : Continuous (fun x : ℝ ↦ caseIIA.r * (1 - x / caseIIA.M) * (x / caseIIA.N - 1)) :=
      by fun_prop
    have h := hcont.continuousAt.tendsto.comp hL_lim
    convert h using 1
    · ext t; rw [alleeGrowthRate_apply]; rfl
    · norm_num [caseIIA]
  have hq_lim : Tendsto (ratioQ caseIIR caseIIA caseIIL caseIIY) atTop (𝓝 (15 / 8)) := by
    have h := (tendsto_const_nhds (x := caseIIR.δ).add hn_lim).add
      (caseIIY_tendsto_one.inv₀ one_ne_zero)
    convert h using 1
    · ext s; rw [ratioQ_apply, one_div]
    · norm_num [caseIIR]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  let η : ℝ := (15 / 16 : ℝ) * ε'
  have hη_pos : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hq_lim η hη_pos
  let T : ℝ := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hq_band : ∀ s ≥ T, 15 / 8 - η ≤ ratioQ caseIIR caseIIA caseIIL caseIIY s ∧
      ratioQ caseIIR caseIIA caseIIL caseIIY s ≤ 15 / 8 + η := fun s hs ↦ by
    have hm := hT₀ s ((le_max_left T₀ 0).trans hs)
    rw [Real.dist_eq] at hm
    exact ⟨by linarith [(abs_lt.mp hm).1], by linarith [(abs_lt.mp hm).2]⟩
  let u : ℝ → ℝ := fun s ↦ z s - (8 / 15 + ε' / 2)
  let u' : ℝ → ℝ := fun s ↦ 1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s
  have huC : ContinuousOn u (Ici T) := (hzC.sub continuous_const).continuousOn
  have hu' : ∀ s ∈ Ioi T, HasDerivAt u (u' s) s := fun s hs ↦ by
    have h := (hz_d s).sub_const (8 / 15 + ε' / 2)
    rw [max_eq_left (hT0.trans (mem_Ioi.mp hs).le)] at h
    exact h
  have hu_bar : ∀ s ∈ Ioi T, 0 < u s → u' s ≤ 0 := fun s hs hu_pos ↦ by
    have hsT : T ≤ s := (mem_Ioi.mp hs).le
    have hq_lb : 15 / 8 - η ≤ ratioQ caseIIR caseIIA caseIIL caseIIY s := (hq_band s hsT).1
    have hq_pos : 0 < 15 / 8 - η := by dsimp [η]; linarith
    have hz_gt : 8 / 15 + ε' / 2 < z s := by dsimp [u] at hu_pos; linarith
    have hmul : (15 / 8 - η) * (8 / 15 + ε' / 2) ≤
        ratioQ caseIIR caseIIA caseIIL caseIIY s * z s :=
      mul_le_mul hq_lb hz_gt.le (by positivity) (hq_pos.le.trans hq_lb)
    have hexp : 1 ≤ (15 / 8 - η) * (8 / 15 + ε' / 2) := by
      have hid : (15 / 8 - η) * (8 / 15 + ε' / 2) - 1 =
          ε' * (7 / 16 - (15 / 32 : ℝ) * ε') := by dsimp [η]; ring
      have hfac : 0 ≤ ε' * (7 / 16 - (15 / 32 : ℝ) * ε') :=
        mul_nonneg hε'_pos.le (by linarith)
      linarith
    change 1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s ≤ 0
    linarith
  let v : ℝ → ℝ := fun s ↦ (8 / 15 - ε' / 2) - z s
  let v' : ℝ → ℝ :=
    fun s ↦ -(1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s)
  have hvC : ContinuousOn v (Ici T) := (continuous_const.sub hzC).continuousOn
  have hv' : ∀ s ∈ Ioi T, HasDerivAt v (v' s) s := fun s hs ↦ by
    have h := (hz_d s).const_sub (8 / 15 - ε' / 2)
    rw [max_eq_left (hT0.trans (mem_Ioi.mp hs).le)] at h
    exact h
  have hv_bar : ∀ s ∈ Ioi T, 0 < v s → v' s ≤ 0 := fun s hs hv_pos ↦ by
    have hsT : T ≤ s := (mem_Ioi.mp hs).le
    have hs0 : 0 ≤ s := hT0.trans hsT
    have hq_ub : ratioQ caseIIR caseIIA caseIIL caseIIY s ≤ 15 / 8 + η := (hq_band s hsT).2
    have hz_pos_s : 0 < z s := ratioZ_pos (by norm_num) hs0
    have hz_lt : z s < 8 / 15 - ε' / 2 := by dsimp [v] at hv_pos; linarith
    have hmul : ratioQ caseIIR caseIIA caseIIL caseIIY s * z s ≤
        (15 / 8 + η) * (8 / 15 - ε' / 2) :=
      mul_le_mul hq_ub hz_lt.le hz_pos_s.le (by positivity)
    have hexp : (15 / 8 + η) * (8 / 15 - ε' / 2) ≤ 1 := by
      have hid : 1 - (15 / 8 + η) * (8 / 15 - ε' / 2) =
          ε' * (7 / 16 + (15 / 32 : ℝ) * ε') := by dsimp [η]; ring
      have hfac : 0 ≤ ε' * (7 / 16 + (15 / 32 : ℝ) * ε') := by positivity
      linarith
    change -(1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s) ≤ 0
    linarith
  have hhit_u : ∃ T₁ ≥ T, u T₁ ≤ 0 := by
    by_contra! hno
    have hrate : ∀ s ≥ T, u' s ≤ -(1 / 16 : ℝ) * ε' := fun s hs ↦ by
      have hq_lb : 15 / 8 - η ≤ ratioQ caseIIR caseIIA caseIIL caseIIY s := (hq_band s hs).1
      have hq_pos : 0 < 15 / 8 - η := by dsimp [η]; linarith
      have hz_gt : 8 / 15 + ε' / 2 < z s := by dsimp [u] at hno; linarith [hno s hs]
      have hmul : (15 / 8 - η) * (8 / 15 + ε' / 2) ≤
          ratioQ caseIIR caseIIA caseIIL caseIIY s * z s :=
        mul_le_mul hq_lb hz_gt.le (by positivity) (hq_pos.le.trans hq_lb)
      have hexp : 1 + (1 / 8 : ℝ) * ε' ≤ (15 / 8 - η) * (8 / 15 + ε' / 2) := by
        have hid : (15 / 8 - η) * (8 / 15 + ε' / 2) - (1 + (1 / 8 : ℝ) * ε') =
            ε' * (5 / 16 - (15 / 32 : ℝ) * ε') := by dsimp [η]; ring
        have hfac : 0 ≤ ε' * (5 / 16 - (15 / 32 : ℝ) * ε') :=
          mul_nonneg hε'_pos.le (by linarith)
        linarith
      change 1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s ≤ -(1 / 16 : ℝ) * ε'
      linarith
    let c₀ : ℝ := (1 / 16 : ℝ) * ε'
    have hc₀_pos : 0 < c₀ := by positivity
    let s := T + u T / c₀ + 1
    have hs_gt : T < s := by linarith [div_nonneg (hno T le_rfl).le hc₀_pos.le]
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hs_gt (huC.mono Icc_subset_Ici_self)
      (fun x hx ↦ (hu' x hx.1).differentiableAt.differentiableWithinAt)
    have hu'ξ : deriv u ξ ≤ -c₀ :=
      (hu' ξ hξ.1).deriv.symm ▸ (by dsimp [c₀]; linarith [hrate ξ hξ.1.le])
    rw [hslope, div_le_iff₀ (sub_pos.mpr hs_gt)] at hu'ξ
    have hcs : -c₀ * (s - T) = -u T - c₀ := by dsimp [s]; field_simp [hc₀_pos.ne']; ring
    linarith [hno s hs_gt.le]
  have hhit_v : ∃ T₂ ≥ T, v T₂ ≤ 0 := by
    by_contra! hno
    have hrate : ∀ s ≥ T, v' s ≤ -(1 / 16 : ℝ) * ε' := fun s hs ↦ by
      have hs0 : 0 ≤ s := hT0.trans hs
      have hq_ub : ratioQ caseIIR caseIIA caseIIL caseIIY s ≤ 15 / 8 + η := (hq_band s hs).2
      have hz_pos_s : 0 < z s := ratioZ_pos (by norm_num) hs0
      have hz_lt : z s < 8 / 15 - ε' / 2 := by dsimp [v] at hno; linarith [hno s hs]
      have hmul : ratioQ caseIIR caseIIA caseIIL caseIIY s * z s ≤
          (15 / 8 + η) * (8 / 15 - ε' / 2) :=
        mul_le_mul hq_ub hz_lt.le hz_pos_s.le (by positivity)
      have hexp : (15 / 8 + η) * (8 / 15 - ε' / 2) ≤ 1 - (1 / 8 : ℝ) * ε' := by
        have hid : (1 - (1 / 8 : ℝ) * ε') - (15 / 8 + η) * (8 / 15 - ε' / 2) =
            ε' * (5 / 16 + (15 / 32 : ℝ) * ε') := by dsimp [η]; ring
        have hfac : 0 ≤ ε' * (5 / 16 + (15 / 32 : ℝ) * ε') := by positivity
        linarith
      change -(1 / 2 - (1 / 2) * ratioQ caseIIR caseIIA caseIIL caseIIY s * z s) ≤
        -(1 / 16 : ℝ) * ε'
      linarith
    let c₀ : ℝ := (1 / 16 : ℝ) * ε'
    have hc₀_pos : 0 < c₀ := by positivity
    let s := T + v T / c₀ + 1
    have hs_gt : T < s := by linarith [div_nonneg (hno T le_rfl).le hc₀_pos.le]
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope v hs_gt (hvC.mono Icc_subset_Ici_self)
      (fun x hx ↦ (hv' x hx.1).differentiableAt.differentiableWithinAt)
    have hv'ξ : deriv v ξ ≤ -c₀ :=
      (hv' ξ hξ.1).deriv.symm ▸ (by dsimp [c₀]; linarith [hrate ξ hξ.1.le])
    rw [hslope, div_le_iff₀ (sub_pos.mpr hs_gt)] at hv'ξ
    have hcs : -c₀ * (s - T) = -v T - c₀ := by dsimp [s]; field_simp [hc₀_pos.ne']; ring
    linarith [hno s hs_gt.le]
  obtain ⟨T₁, hT₁, huT₁⟩ := hhit_u
  obtain ⟨T₂, hT₂, hvT₂⟩ := hhit_v
  have hu_le : ∀ t ≥ T₁, u t ≤ 0 := le_const_of_deriv_nonpos_above
    (huC.mono fun _ hx ↦ hT₁.trans hx) (fun s hs ↦ hu' s (hT₁.trans_lt hs)) huT₁
    (fun s hs hpos ↦ hu_bar s (hT₁.trans_lt hs) hpos)
  have hv_le : ∀ t ≥ T₂, v t ≤ 0 := le_const_of_deriv_nonpos_above
    (hvC.mono fun _ hx ↦ hT₂.trans hx) (fun s hs ↦ hv' s (hT₂.trans_lt hs)) hvT₂
    (fun s hs hpos ↦ hv_bar s (hT₂.trans_lt hs) hpos)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have hut : u t ≤ 0 := hu_le t ((le_max_left T₁ T₂).trans ht)
  have hvt : v t ≤ 0 := hv_le t ((le_max_right T₁ T₂).trans ht)
  rw [Real.dist_eq, abs_lt]
  dsimp [u, v] at hut hvt
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- Joint non-vacuity witness for `ramsey_tendsto_steadyState_caseII`,
`ramsey_tendsto_steadyState_dichotomy`, `ramsey_tendsto_steadyState_caseII_and_ratio`, and
`consumptionCapitalRatio_tendsto_and_gt_rho`: the non-constant Case II trajectory converges to
`(ramseySteadyState P R.ρ R.δ n_inf, ramseySteadyConsumption P R n_inf)` with
`n_inf = if L 0 < A.N then -A.r else 0`. -/
theorem exists_ramseyAllee_caseII_convergence_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k c lam L : ℝ → ℝ),
      HasInadaConditions P ∧ A.r < R.δ ∧ L 0 ∈ Ioo A.N A.M ∧
      IsRamseyAlleeSolOn P R A k c L 0 ∧ IsPontryaginExtremalOn P R A k c lam L 0 ∧
      0 < c 0 ∧ SatisfiesTransversality R k c ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput P (k t)) ∧
      Tendsto k atTop (𝓝 (ramseySteadyState P R.ρ R.δ (if L 0 < A.N then -A.r else 0))) ∧
      Tendsto c atTop (𝓝 (ramseySteadyConsumption P R (if L 0 < A.N then -A.r else 0))) ∧
      L 0 ≠ L 1 ∧ k 0 ≠ k 1 := by
  obtain ⟨hdr, hL0, hsol, hcf_lt, hz_ub, hL_ne, hk_ne⟩ := caseII_witness_core
  set z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
  let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / caseIIY t
  let lam : ℝ → ℝ := fun t ↦ Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ)
  rcases (isRamseyAlleeSolOn_iff sqrtProd caseIIR caseIIA k c caseIIL 0).mp hsol with
    ⟨_, _, _, hk_pos, _, _, _⟩
  have hz_pos : ∀ t ≥ (0 : ℝ), 0 < z t := fun t ht ↦ ratioZ_pos (by norm_num) ht
  have htrans : SatisfiesTransversality caseIIR k c := by
    rw [satisfiesTransversality_iff]
    have hdom : Tendsto (fun t : ℝ ↦ (8 / 11 : ℝ) * Real.sqrt 2 * Real.exp (-t / 16))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_atTop (a := 1) (b := 16) (by norm_num)
        (by norm_num)).const_mul ((8 / 11 : ℝ) * Real.sqrt 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (rpow_nonneg (hcf_lt t ht).1.le _))
          (hk_pos t ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hzt := hz_pos t ht; have hct := (hcf_lt t ht).1
    have hpow : (c t) ^ (-1 / caseIIR.σ) = Real.sqrt (caseIIY t) / z t := by
      rw [show (-1 / caseIIR.σ : ℝ) = -(1 / 2) by norm_num [caseIIR], rpow_neg hct.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg (z t)), Real.sqrt_sq hzt.le, inv_div]
    have hterm : Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ) * k t =
        z t * Real.sqrt (caseIIY t) * Real.exp (-t / 16) := by
      change Real.exp (-caseIIR.ρ * t) * (c t) ^ (-1 / caseIIR.σ) * (z t ^ 2) = _
      rw [hpow, show -caseIIR.ρ * t = -t / 16 by dsimp [caseIIR]; ring]; field_simp [hzt.ne']
    rw [hterm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hz_ub t ht)
      (Real.sqrt_le_sqrt (caseIIY_bounds ht).2) (Real.sqrt_nonneg _) (by norm_num))
      (Real.exp_pos _).le
  have hnot : ¬ caseIIL 0 < caseIIA.N := by linarith [hL0.1]
  have hk_ss : ramseySteadyState sqrtProd caseIIR.ρ caseIIR.δ 0 = 64 / 225 := by
    rw [ramseySteadyState_sqrtProd (by norm_num [caseIIR])]; norm_num [caseIIR]
  have hk_lim : Tendsto k atTop
      (𝓝 (ramseySteadyState sqrtProd caseIIR.ρ caseIIR.δ
        (if caseIIL 0 < caseIIA.N then -caseIIA.r else 0))) := by
    simp only [hnot, ↓reduceIte, hk_ss]
    have hz2 : Tendsto (fun t ↦ z t ^ 2) atTop (𝓝 ((8 / 15 : ℝ) ^ 2)) :=
      caseII_z_tendsto.pow 2
    rw [show (8 / 15 : ℝ) ^ 2 = 64 / 225 by norm_num] at hz2
    exact hz2
  have hc_ss : ramseySteadyConsumption sqrtProd caseIIR 0 = 64 / 225 := by
    rw [ramseySteadyConsumption_apply, hk_ss, perCapitaOutput_sqrtProd (by norm_num),
      show (64 / 225 : ℝ) = (8 / 15) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [caseIIR]
  have hc_lim : Tendsto c atTop
      (𝓝 (ramseySteadyConsumption sqrtProd caseIIR
        (if caseIIL 0 < caseIIA.N then -caseIIA.r else 0))) := by
    simp only [hnot, ↓reduceIte, hc_ss]
    have hk_lim' : Tendsto k atTop (𝓝 (64 / 225)) := by simpa [hnot, hk_ss] using hk_lim
    have hdiv : Tendsto (fun t ↦ k t / caseIIY t) atTop (𝓝 ((64 / 225 : ℝ) / 1)) :=
      hk_lim'.div caseIIY_tendsto_one one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  exact ⟨sqrtProd, caseIIR, caseIIA, k, c, lam, caseIIL, hasInadaConditions_sqrtProd, hdr, hL0,
    hsol, isPontryaginExtremalOn_of_sol hsol fun t ht ↦ (hcf_lt t ht).1, (hcf_lt 0 le_rfl).1,
    htrans, hcf_lt, hk_lim, hc_lim, hL_ne, hk_ne⟩

/-- Non-constant capital comparison sandwich witness instantiating `lowerCapTraj` (`k₁`) and
`solowAlleeHalfCap` (`k₂`) on the Case II trajectory from `exists_nonconstant_ramseyAllee_witness`
and verifying `k₁(t) ≤ k(t) ≤ k₂(t)` for all `t ≥ 0`. -/
theorem exists_ramseyAllee_sandwich_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k₁ k k₂ c L : ℝ → ℝ),
      HasInadaConditions P ∧ A.r < R.δ ∧ L 0 ∈ Ioo A.N A.M ∧
      IsLowerCapSolOn R A k₁ L 0 ∧ IsRamseyAlleeSolOn P R A k c L 0 ∧
      IsSolowAlleeSolOn P R A k₂ L 0 ∧
      k₁ 0 = k 0 ∧ k₂ 0 = k 0 ∧
      (∀ t ≥ (0 : ℝ), k₁ t ≤ k t ∧ k t ≤ k₂ t) ∧
      L 0 ≠ L 1 ∧ k 0 ≠ k 1 := by
  obtain ⟨hdr, hL0, hram, hcf, _, hL_ne, hk_ne⟩ := caseII_witness_core
  set z := ratioZ caseIIR caseIIA caseIIL caseIIY (1 / 5)
  let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / caseIIY t
  rcases (isRamseyAlleeSolOn_iff sqrtProd caseIIR caseIIA k c caseIIL 0).mp hram with
    ⟨hL, _, _, hk_pos, _, _, _⟩
  have hL0_pos : 0 < caseIIL 0 := ((isAlleePopulationOn_iff caseIIA caseIIL 0).mp hL).2.2 0 le_rfl
  let k₁ := lowerCapTraj caseIIR caseIIL 0 (k 0)
  let k₂ := solowAlleeHalfCap caseIIR caseIIL 0 (k 0)
  have hk₁_sol : IsLowerCapSolOn caseIIR caseIIA k₁ caseIIL 0 :=
    isLowerCapSolOn_lowerCapTraj caseIIR caseIIA hL (hk_pos 0 self_mem_Ici)
  have hk₂_sol : IsSolowAlleeSolOn sqrtProd caseIIR caseIIA k₂ caseIIL 0 :=
    isSolowAlleeSolOn_solowAlleeHalfCap caseIIR caseIIA hL (hk_pos 0 self_mem_Ici)
  have hk₁0 : k₁ 0 = k 0 := lowerCapTraj_self caseIIR hL0_pos.ne'
  have hk₂0 : k₂ 0 = k 0 := solowAlleeHalfCap_self caseIIR hL0_pos (hk_pos 0 self_mem_Ici)
  have hlow := lowerCap_le_capital hk₁_sol hram (fun t ht ↦ (hcf t ht).2.le) hk₁0.le
  have hup := capital_le_solowUpper hram hk₂_sol hk₂0.ge
  exact ⟨sqrtProd, caseIIR, caseIIA, k₁, k, k₂, c, caseIIL, hasInadaConditions_sqrtProd, hdr, hL0,
    hk₁_sol, hram, hk₂_sol, hk₁0, hk₂0, fun t ht ↦ ⟨hlow t ht, hup t ht⟩, hL_ne, hk_ne⟩

/-- **Case I Boundary Non-Vacuity Witness**: An explicit non-constant Ramsey–Allee trajectory
`(k, c, L)` on `[0, ∞)` with `L(t) ≡ 2 = M` (`n(t) ≡ 0`), zero consumption `c(t) ≡ 0`, and
strictly decreasing positive capital `k(t) = (1 + exp(-t / 2)) ^ 2` converging to the Case I
Solow boundary equilibrium `(k*_0, 0) = (1, 0)`. -/
theorem exists_nonconstant_caseI_ramseyAllee_witness :
    ∃ (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      A.r < R.δ ∧ A.N = 1 ∧ L 0 = 2 ∧
      IsRamseyAlleeSolOn sqrtProd R A k c L 0 ∧
      (∀ t ≥ (0 : ℝ), c t = 0) ∧ (∀ t ≥ (0 : ℝ), 0 < k t) ∧ k 0 ≠ k 1 ∧
      Tendsto k atTop (𝓝 (solowSteadyState sqrtProd R.δ 0)) ∧
      Tendsto c atTop (𝓝 0) := by
  let R : RamseyParams := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := fun t ↦ (1 + Real.exp (-t / 2)) ^ 2
  let c : ℝ → ℝ := fun _ ↦ 0; let L : ℝ → ℝ := fun _ ↦ 2
  have hL : IsAlleePopulationOn A L 0 := by
    refine isAlleePopulationOn_of_hasDerivAt 0 (fun t ↦ ?_) fun _ _ ↦ by norm_num [L]
    rw [show L t * alleeGrowthRate A (L t) = 0 by rw [alleeGrowthRate_apply]; norm_num [L, A]]
    exact hasDerivAt_const t 2
  have hk_pos : ∀ t : ℝ, 0 < k t := fun t ↦ by dsimp [k]; positivity
  have hk_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt k (perCapitaOutput sqrtProd (k t) - (R.δ + alleeGrowthRate A (L t)) * k t -
        c t) t := fun t _ ↦ by
    have he := (hasDerivAt_exp_neg_div 1 2 t).const_add 1
    have hsq : HasDerivAt k
        (2 * (1 + Real.exp (-t / 2)) * (-(1 / 2 : ℝ) * Real.exp (-t / 2))) t := by
      have hm := he.mul he
      rw [show (fun x ↦ 1 + Real.exp (-1 * x / 2)) * (fun x ↦ 1 + Real.exp (-1 * x / 2)) = k by
        ext x; simp [k, pow_two]] at hm
      exact hm.congr_deriv (by simp only [neg_mul, one_mul]; ring)
    have hsqrt : perCapitaOutput sqrtProd (k t) = 1 + Real.exp (-t / 2) := by
      rw [perCapitaOutput_sqrtProd (hk_pos t).le]; exact Real.sqrt_sq (by positivity)
    have hn : alleeGrowthRate A (L t) = 0 := by rw [alleeGrowthRate_apply]; norm_num [L, A]
    refine hsq.congr_deriv ?_; rw [hsqrt, hn]; dsimp [R, c, k]; ring
  have hsol : IsRamseyAlleeSolOn sqrtProd R A k c L 0 :=
    (isRamseyAlleeSolOn_iff sqrtProd R A k c L 0).mpr
      ⟨hL, by fun_prop, continuousOn_const, fun t _ ↦ hk_pos t, fun _ _ ↦ le_rfl, hk_deriv,
        fun t _ ↦ by simpa [c] using hasDerivAt_const t (0 : ℝ)⟩
  have hk01 : k 0 ≠ k 1 := fun heq ↦ by
    have hlt := Real.exp_lt_exp.mpr (by norm_num : (-1 / 2 : ℝ) < 0)
    have hk_lt : k 1 < k 0 := by
      dsimp [k] at *; rw [neg_zero, zero_div, Real.exp_zero] at *; nlinarith [Real.exp_pos (-1 / 2)]
    exact hk_lt.ne heq.symm
  have hk_lim : Tendsto k atTop (𝓝 (solowSteadyState sqrtProd R.δ 0)) := by
    rw [solowSteadyState_sqrtProd (by norm_num [R])]
    simpa [k, R] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_exp_neg_div_atTop zero_lt_one zero_lt_two)).pow 2
  exact ⟨R, A, k, c, L, by norm_num [A, R], rfl, rfl, hsol, fun _ _ ↦ rfl, fun t _ ↦ hk_pos t,
    hk01, hk_lim, tendsto_const_nhds⟩

/-- Case I boundary non-vacuity witness matching `(if L 0 < A.N then -A.r else 0)`. -/
theorem exists_ramseyAllee_caseI_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      HasInadaConditions P ∧ A.r < R.δ ∧ IsRamseyAlleeSolOn P R A k c L 0 ∧
      (∀ t ≥ (0 : ℝ), c t = 0) ∧
      Tendsto k atTop (𝓝 (solowSteadyState P R.δ (if L 0 < A.N then -A.r else 0))) ∧
      Tendsto c atTop (𝓝 0) ∧ k 0 ≠ k 1 := by
  obtain ⟨R, A, k, c, L, hdr, _, _, hsol, hc0, _, hk01, hk_lim, hc_lim⟩ :=
    exists_nonconstant_caseI_ramseyAllee_witness
  have hnot : ¬ L 0 < A.N := by linarith
  refine ⟨sqrtProd, R, A, k, c, L, hasInadaConditions_sqrtProd, hdr, hsol, hc0, ?_, hc_lim, hk01⟩
  simp only [hnot, ↓reduceIte]; exact hk_lim

private def blowupR : RamseyParams := ⟨7 / 16, 1 / 8, 2, by norm_num, by norm_num, by norm_num⟩
private def blowupA : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private def blowupL (t : ℝ) : ℝ := 1 - (1 + 3 * Real.exp (-blowupA.r * t)) ^ (-1 / 2 : ℝ)
private def blowupY (t : ℝ) : ℝ := blowupL t * Real.exp t * (alleePsi (-1) 3 t + 10)

private lemma blowupL_bounds (t : ℝ) : 0 < blowupL t ∧ blowupL t < 1 := by
  have h1 : 1 < 1 + (3 : ℝ) * Real.exp (-blowupA.r * t) :=
    lt_add_of_pos_right 1 (mul_pos (by norm_num) (Real.exp_pos _))
  have h2 := rpow_neg_half_lt_one h1
  have h3 : (0 : ℝ) < (1 + 3 * Real.exp (-blowupA.r * t)) ^ (-1 / 2 : ℝ) := by positivity
  exact ⟨by dsimp [blowupL]; linarith, by dsimp [blowupL]; linarith⟩

private lemma blowupPsi_pos (t : ℝ) : 0 < alleePsi (-1) 3 t := by
  have hw_gt : 1 ≤ Real.sqrt (1 + 3 * Real.exp (-t / 4)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-t / 4)]))
  have hpoly := poly_allee_monotone hw_gt; norm_num at hpoly
  have hexp1 := Real.exp_pos (-t); have hexp2 := Real.exp_pos (-3 * t / 4)
  rw [alleePsi_apply]; linarith

private lemma blowupL_hasDerivAt (t : ℝ) :
    HasDerivAt blowupL (blowupL t * alleeGrowthRate blowupA (blowupL t)) t := by
  have h := allee_closedForm_hasDerivAt (A := blowupA) rfl rfl (ε := -1) (c := 3)
    (by norm_num) (by positivity : 0 < 1 + 3 * Real.exp (-blowupA.r * t))
  convert h using 2 <;> simp [blowupL, sub_eq_add_neg]

private lemma blowupL_ge {t : ℝ} (ht : 0 ≤ t) : (1 / 2 : ℝ) * Real.exp (-t / 4) ≤ blowupL t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / 4) * blowupL s
  have hg_d : ∀ s : ℝ, HasDerivAt g
      (Real.exp (s / 4) * (1 / 4 + alleeGrowthRate blowupA (blowupL s)) * blowupL s) s :=
    fun s ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 4)) ((1 / 4 : ℝ) * Real.exp (s / 4)) s := by
        convert hasDerivAt_exp_mul (a := 1 / 4) s using 1 <;> ring_nf
      exact (he.mul (blowupL_hasDerivAt s)).congr_deriv (by ring)
  have hgle := le_of_hasDerivAt_nonneg ht (fun s _ ↦ hg_d s) fun s _ ↦ by
    obtain ⟨hL_gt0, hL_lt1⟩ := blowupL_bounds s
    have hrate : 0 ≤ 1 / 4 + alleeGrowthRate blowupA (blowupL s) := by
      rw [alleeGrowthRate_apply]; norm_num [blowupA]; nlinarith
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hrate) hL_gt0.le
  have hL0 : blowupL 0 = 1 / 2 := (allee_regime_one_half_closedForm (A := blowupA) rfl rfl).2.1
  have hg0 : g 0 = 1 / 2 := by simp [g, hL0]
  rw [hg0] at hgle
  have h1 := mul_le_mul_of_nonneg_left hgle (Real.exp_pos (-t / 4)).le
  have hcancel : Real.exp (-t / 4) * Real.exp (t / 4) = 1 := by
    rw [← Real.exp_add, show -t / 4 + t / 4 = 0 by ring, Real.exp_zero]
  dsimp [g] at h1; rw [← mul_assoc, hcancel, one_mul] at h1; linarith

private lemma blowupY_ge {t : ℝ} (ht : 0 ≤ t) : 5 * Real.exp (3 * t / 4) ≤ blowupY t := by
  have hL_lb := blowupL_ge ht; have hPsi_gt := blowupPsi_pos t; have hexp2 := Real.exp_pos t
  have hmul : (1 / 2 : ℝ) * Real.exp (-t / 4) * Real.exp t =
      (1 / 2 : ℝ) * Real.exp (3 * t / 4) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h1 : (1 / 2 : ℝ) * Real.exp (3 * t / 4) ≤ blowupL t * Real.exp t := by
    rw [← hmul]; exact mul_le_mul_of_nonneg_right hL_lb hexp2.le
  have h2 : blowupL t * Real.exp t * 10 ≤ blowupY t :=
    mul_le_mul_of_nonneg_left (by linarith : (10 : ℝ) ≤ alleePsi (-1) 3 t + 10)
      (mul_nonneg (blowupL_bounds t).1.le hexp2.le)
  linarith

private lemma blowupY_hasDerivAt (t : ℝ) :
    HasDerivAt blowupY
      ((blowupR.δ + 2 * blowupR.ρ + alleeGrowthRate blowupA (blowupL t)) * blowupY t - 1) t := by
  have hL_gt0 := (blowupL_bounds t).1
  have hL_ne : 1 + (-1 : ℝ) * (1 + (3 : ℝ) * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) ≠ 0 := by
    dsimp [blowupL, blowupA] at hL_gt0; ring_nf at hL_gt0 ⊢; linarith
  have h1 : HasDerivAt (alleePsi (-1) 3) (-Real.exp (-t) / blowupL t) t := by
    convert alleePsi_hasDerivAt (ε := -1) (c := 3) (t := t) (by norm_num) (by norm_num)
      (by positivity) hL_ne using 2
    dsimp [blowupL, blowupA]; ring_nf
  exact prod_exp_hasDerivAt (by norm_num [blowupR]) hL_gt0.ne' (blowupL_hasDerivAt t)
    (by simpa using h1.add_const 10)

private lemma blowupZ_lt
    (hqC : ContinuousOn (ratioQ blowupR blowupA blowupL blowupY) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ratioZ blowupR blowupA blowupL blowupY 1 t < 5 * Real.exp (t / 8) := by
  set z := ratioZ blowupR blowupA blowupL blowupY 1; have hz_d := ratioZ_hasDerivAt hqC 1
  let g : ℝ → ℝ := fun s ↦ -(Real.exp (-s / 8) * z s + 4 * Real.exp (-s / 8))
  have hg_d : ∀ s : ℝ, HasDerivAt g (Real.exp (-s / 8) *
      ((1 / 2 : ℝ) * (ratioQ blowupR blowupA blowupL blowupY (max s 0) + 1 / 4) * z s)) s :=
    fun s ↦ by
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 8))
          (-(1 / 8 : ℝ) * Real.exp (-s / 8)) s := by
        convert hasDerivAt_exp_neg_div 1 8 s using 1 <;> ring_nf
      have he2 : HasDerivAt (fun r : ℝ ↦ 4 * Real.exp (-r / 8))
          (-(1 / 2 : ℝ) * Real.exp (-s / 8)) s := by
        convert (hasDerivAt_exp_neg_div 1 8 s).const_mul 4 using 1 <;> ring_nf
      exact ((he1.mul (hz_d s)).add he2).neg.congr_deriv (by ring)
  have hgle := le_of_hasDerivAt_nonneg ht (fun s _ ↦ hg_d s) fun s hs ↦ by
    have hs0 := hs.1.le; rw [max_eq_left hs0]; obtain ⟨hL_pos, hL_lt1⟩ := blowupL_bounds s
    have hn_gt : -1 / 4 ≤ alleeGrowthRate blowupA (blowupL s) := by
      rw [alleeGrowthRate_apply]; norm_num [blowupA]; nlinarith
    have hy_pos : 0 < blowupY s := lt_of_lt_of_le (by positivity) (blowupY_ge hs0)
    have hq_ge : -(1 / 4 : ℝ) ≤ ratioQ blowupR blowupA blowupL blowupY s := by
      change -(1 / 4 : ℝ) ≤ 1 / 8 + alleeGrowthRate blowupA (blowupL s) + 1 / blowupY s
      linarith [one_div_pos.mpr hy_pos]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (ratioZ_pos one_pos hs0).le)
  have hz0 : z 0 = 1 := ratioZ_zero ..
  have hg0 : g 0 = -5 := by simp [g, hz0]; norm_num
  rw [hg0] at hgle
  have h1 : Real.exp (-t / 8) * z t < 5 := by
    dsimp [g] at hgle; linarith [Real.exp_pos (-t / 8)]
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (t / 8))
  have hcancel : Real.exp (t / 8) * Real.exp (-t / 8) = 1 := by
    rw [← Real.exp_add, show t / 8 + -t / 8 = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul] at h2; linarith

private lemma blowupZ_nonconst
    (hqC : ContinuousOn (ratioQ blowupR blowupA blowupL blowupY) (Ici 0)) :
    ratioZ blowupR blowupA blowupL blowupY 1 0 ^ 2 ≠
      ratioZ blowupR blowupA blowupL blowupY 1 1 ^ 2 := by
  set z := ratioZ blowupR blowupA blowupL blowupY 1
  have hz_d := ratioZ_hasDerivAt hqC 1
  have hz0 : z 0 = 1 := ratioZ_zero ..
  have hq_ub : ∀ s ∈ Icc (0 : ℝ) 1, ratioQ blowupR blowupA blowupL blowupY s ≤ 13 / 40 := by
    intro s hs; obtain ⟨hL_pos, hL_lt1⟩ := blowupL_bounds s
    have hn_neg : alleeGrowthRate blowupA (blowupL s) ≤ 0 := by
      rw [alleeGrowthRate_apply]; norm_num [blowupA]; nlinarith
    have hexp_ge1 : 1 ≤ Real.exp (3 * s / 4) := Real.one_le_exp (by linarith [hs.1])
    have hy_ge : 5 ≤ blowupY s := by linarith [blowupY_ge hs.1]
    have hy_inv : 1 / blowupY s ≤ 1 / 5 :=
      (one_div_le_one_div_of_le (by norm_num) hy_ge).trans_eq (by norm_num)
    change 1 / 8 + alleeGrowthRate blowupA (blowupL s) + 1 / blowupY s ≤ 13 / 40; linarith
  have hz1_gt : 1 < z 1 := by
    by_cases hex : ∃ s ∈ Icc (0 : ℝ) 1, (3 / 2 : ℝ) ≤ z s
    · obtain ⟨s, hs, hzs⟩ := hex
      let w : ℝ → ℝ := fun r ↦ Real.exp (r / 4) * (z r - 3 / 2)
      have hw_d : ∀ r : ℝ, HasDerivAt w (Real.exp (r / 4) *
          (1 / 8 + (1 / 4 - ratioQ blowupR blowupA blowupL blowupY (max r 0) / 2) * z r)) r :=
        fun r ↦ by
          have he : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 4))
              ((1 / 4 : ℝ) * Real.exp (r / 4)) r := by
            convert hasDerivAt_exp_mul (a := 1 / 4) r using 1 <;> ring_nf
          exact (he.mul ((hz_d r).sub_const (3 / 2))).congr_deriv (by ring)
      have hw_le := le_of_hasDerivAt_nonneg hs.2 (fun r _ ↦ hw_d r) fun r hr ↦ by
        have hr0 : 0 ≤ r := hs.1.trans hr.1.le; rw [max_eq_left hr0]
        have hzr : 0 < z r := ratioZ_pos one_pos hr0
        have hterm := mul_nonneg (by linarith [hq_ub r ⟨hr0, hr.2.le⟩] :
          0 ≤ 1 / 4 - ratioQ blowupR blowupA blowupL blowupY r / 2) hzr.le
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hterm])
      have hw1 : 0 ≤ w 1 := (mul_nonneg (Real.exp_pos _).le (by linarith)).trans hw_le
      linarith [nonneg_of_mul_nonneg_right hw1 (Real.exp_pos (1 / 4))]
    · push Not at hex
      let g : ℝ → ℝ := fun r ↦ z r - (1 / 4 : ℝ) * r
      have hg_d : ∀ r : ℝ, HasDerivAt g
          (1 / 2 - (1 / 2) * ratioQ blowupR blowupA blowupL blowupY (max r 0) * z r - 1 / 4) r :=
        fun r ↦ ((hz_d r).sub ((hasDerivAt_id r).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
      have hgle := le_of_hasDerivAt_nonneg (a := 0) (b := 1) zero_le_one
        (fun r _ ↦ hg_d r) fun r hr ↦ by
          have hrIcc : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr; rw [max_eq_left hrIcc.1]
          have hmul1 : ratioQ blowupR blowupA blowupL blowupY r * z r ≤ (13 / 40) * z r :=
            mul_le_mul_of_nonneg_right (hq_ub r hrIcc) (ratioZ_pos one_pos hrIcc.1).le
          have hmul2 : (13 / 40 : ℝ) * z r ≤ (13 / 40) * (3 / 2) :=
            mul_le_mul_of_nonneg_left (hex r hrIcc).le (by norm_num)
          linarith
      dsimp [g] at hgle; rw [hz0] at hgle; linarith
  have hz1_pos : 0 < z 1 := by linarith
  rw [hz0]; nlinarith

/-- Non-constant sub-threshold blow-up witness with `R.δ < A.r` and `L₀ < A.N`,
`0 < c(t) < f(k(t))` for all `t ≥ 0`, and `Tendsto k atTop atTop`. -/
theorem exists_ramseyAllee_blowup_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      R.δ < A.r ∧ L 0 < A.N ∧ IsRamseyAlleeSolOn P R A k c L 0 ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput P (k t)) ∧
      L 0 ≠ L 1 ∧ k 0 ≠ k 1 ∧ Tendsto k atTop atTop := by
  let R := blowupR; let A := blowupA; let L := blowupL; let y := blowupY
  have hL_sol := allee_regime_one_half_closedForm (A := A) rfl rfl
  have hyC : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (blowupY_hasDerivAt t).continuousAt
  obtain ⟨hsol, hz_pos, hk_pos, hc_pos, _, _⟩ := ramseyAllee_of_ratio_ode (R := R) rfl
    (A := A) (L := L) (y := y) (z₀ := 1) one_pos hL_sol.1 hyC.continuousOn
    (fun t ht ↦ lt_of_lt_of_le (by positivity) (blowupY_ge (mem_Ici.mp ht)))
    (fun t _ ↦ blowupY_hasDerivAt t)
  set z := ratioZ R A L y 1; let k : ℝ → ℝ := fun t ↦ z t ^ 2; let c : ℝ → ℝ := fun t ↦ k t / y t
  have hqC := ratioQ_continuousOn (R := R) (A := A)
    ((isAlleePopulationOn_iff A L 0).mp hL_sol.1).1 hyC.continuousOn
    (fun t ht ↦ lt_of_lt_of_le (by positivity) (blowupY_ge (mem_Ici.mp ht)))
  have hcf_lt : ∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t) := fun t ht ↦ by
    refine ⟨hc_pos t ht, ?_⟩; have hzt := hz_pos t ht
    rw [perCapitaOutput_sqrtProd (hk_pos t ht).le, Real.sqrt_sq hzt.le]
    have hexp_lt : Real.exp (t / 8) ≤ Real.exp (3 * t / 4) := Real.exp_le_exp.mpr (by linarith)
    have hzy : z t < y t := by
      have hz := blowupZ_lt hqC ht; have hy := blowupY_ge ht; nlinarith
    dsimp [c, k]; rw [div_lt_iff₀ (lt_of_lt_of_le (by positivity) (blowupY_ge ht))]; nlinarith
  have hL0_lt : L 0 < A.N := by
    change blowupL 0 < blowupA.N; rw [show blowupL 0 = 1 / 2 from hL_sol.2.1]; norm_num [blowupA]
  have hL_ne : L 0 ≠ L 1 := by
    have hexp : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hrp : (4 : ℝ) ^ (-1 / 2 : ℝ) < (1 + 3 * Real.exp (-1 / 4 : ℝ)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by norm_num)
    have h4 : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hL1 : L 1 = 1 - (1 + 3 * Real.exp (-1 / 4 : ℝ)) ^ (-1 / 2 : ℝ) := by
      dsimp [L, blowupL, blowupA]; rw [show -(1 / 4 : ℝ) * 1 = -1 / 4 by ring]
    rw [show L 0 = 1 / 2 from hL_sol.2.1, hL1]; exact ne_of_gt (by linarith)
  have hk_tend : Tendsto k atTop atTop :=
    capital_tendsto_atTop_of_r_gt_delta sqrtProd R A (by norm_num [R, A, blowupR, blowupA])
      hL0_lt hsol fun t ht ↦ (hcf_lt t ht).2.le
  exact ⟨sqrtProd, R, A, k, c, L, by norm_num [R, A, blowupR, blowupA], hL0_lt, hsol,
    hcf_lt, hL_ne, blowupZ_nonconst hqC, hk_tend⟩

end Papers.arxiv_2509_14876

end
