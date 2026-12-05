module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.GlobalStability
public import Papers.arxiv_2512_10919.InvariantSet
public import Papers.arxiv_2512_10919.Linearization
public import Papers.arxiv_2512_10919.LocalStability
public import Papers.arxiv_2512_10919.Lyapunov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Numerical Example 6.1 (Deterministic): Thresholds, `ρ₂` Erratum, and Unstable Points

Deterministic computations and counterexamples for Example 6.1 (`\label{ex:р3с2.5}`, Section 6)
of Braverman and Rodkina, *Global stabilization of the planar Ricker system with noisy PBC*
(`arXiv:2512.10919v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.example61_det_local_stability`: local stability thresholds
  $\alpha_* = 1/7 \in (0.142, 0.143)$ and $\beta_*(0.36) = 3/22 \in (0.13636, 0.13637)$ and
  constant-control local asymptotic stability for all $\alpha \in [0.36, 1)$ and
  $\beta \in (3/22, 1)$.
* `Papers.arxiv_2512_10919.example61_det_global_thresholds`: exact intervals for
  $\tilde\alpha, \rho_1, \tilde\beta = 0, \rho_2 \in (0.2449, 0.2450)$, and deterministic
  global stability on $(\rho_1, 1) \times (\rho_2, 1)$.
* `Papers.arxiv_2512_10919.example61_rho2_typo_lyap_counterexample`: refutes the typo
  $\rho_2 = 0.2249$ (lines 1638, 1644, 1646) by exhibiting a strictly positive state
  $u = (10^{-4}, 7/4) > 0$ where $\Delta V_{0.47, 0.23}(u) > 0$.
* `Papers.arxiv_2512_10919.example61_unstable_deterministic_points`,
  `Papers.arxiv_2512_10919.example61_fig1_filename_stability`: instability of $(0.34, 0.1)$,
  $(0.34, 0.15)$, $(0.3, 0.15)$, and $(0.36, 0.132)$, plus local stability of $(0.34, 0.2)$
  (noting the Figure 1, `.pdf` filename discrepancy).
-/

public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10919

section DeterministicThresholdsAndErratum

private lemma example61_pq :
    RickerParams.example61Params.p = 7 / 3 ∧ RickerParams.example61Params.q = 4 / 3 ∧
      RickerParams.example61Params.a = 1 / 2 ∧ RickerParams.example61Params.b = 1 / 2 ∧
      RickerParams.example61Params.r = 3 ∧ RickerParams.example61Params.s = 5 / 2 := by
  have hr : RickerParams.example61Params.r = 3 := by rw [RickerParams.example61Params_def]
  have hs : RickerParams.example61Params.s = 5 / 2 := by rw [RickerParams.example61Params_def]
  have ha : RickerParams.example61Params.a = 1 / 2 := by rw [RickerParams.example61Params_def]
  have hb : RickerParams.example61Params.b = 1 / 2 := by rw [RickerParams.example61Params_def]
  have hp : RickerParams.example61Params.p = 7 / 3 := by
    rw [RickerParams.p_def, hr, hs, ha, hb]; norm_num
  have hq : RickerParams.example61Params.q = 4 / 3 := by
    rw [RickerParams.q_def, hr, hs, ha, hb]; norm_num
  exact ⟨hp, hq, ha, hb, hr, hs⟩

private lemma exp_half_bounds :
    (1.6487 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 1.6488 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo_sq : (1.6487 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
    rw [hsq]; linarith [Real.exp_one_gt_d9]
  have hhi_sq : Real.exp (1 / 2) ^ 2 < (1.6488 : ℝ) ^ 2 := by
    rw [hsq]; linarith [Real.exp_one_lt_d9]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hlo_sq,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hhi_sq⟩

private lemma exp_quarter_bounds :
    (1.2840 : ℝ) < Real.exp (1 / 4) ∧ Real.exp (1 / 4) < 1.2841 := by
  have hpow : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo_pow : (1.2840 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by
    rw [hpow]; linarith [Real.exp_one_gt_d9]
  have hhi_pow : Real.exp (1 / 4) ^ 4 < (1.2841 : ℝ) ^ 4 := by
    rw [hpow]; linarith [Real.exp_one_lt_d9]
  exact ⟨lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hlo_pow,
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) hhi_pow⟩

private lemma exp_eighth_bounds :
    (1.13 : ℝ) < Real.exp (1 / 8) ∧ Real.exp (1 / 8) < 1.135 := by
  have hpow : Real.exp (1 / 8) ^ 8 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo_pow : (1.13 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 := by
    rw [hpow]; linarith [Real.exp_one_gt_d9]
  have hhi_pow : Real.exp (1 / 8) ^ 8 < (1.135 : ℝ) ^ 8 := by
    rw [hpow]; linarith [Real.exp_one_lt_d9]
  exact ⟨lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le hlo_pow,
    lt_of_pow_lt_pow_left₀ 8 (by norm_num) hhi_pow⟩

/-- Local stabilization bounds for `example61Params`: $\alpha_* = 1/7 \in (0.142, 0.143)$,
$\beta_*(0.36) = 3/22 \in (0.13636, 0.13637)$, and `example61Params.pbcMap α β` is locally
asymptotically stable at $K = (7/3, 4/3)$ for every $\alpha \in [0.36, 1)$ and
$\beta \in (3/22, 1)$. -/
theorem example61_det_local_stability :
    RickerParams.example61Params.alphaStar ∈ Set.Ioo (0.142 : ℝ) 0.143 ∧
      RickerParams.example61Params.betaStar (9 / 25) ∈ Set.Ioo (0.13636 : ℝ) 0.13637 ∧
      ∀ α ∈ Set.Ico (9 / 25 : ℝ) 1, ∀ β ∈ Set.Ioo (3 / 22 : ℝ) 1,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (RickerParams.example61Params.pbcMap α β) RickerParams.example61Params.equilibrium := by
  obtain ⟨hp, hq, ha, hb, _, _⟩ := example61_pq
  have hαs : RickerParams.example61Params.alphaStar = 1 / 7 := by
    rw [RickerParams.alphaStar_def, hp]; norm_num
  have hβs : RickerParams.example61Params.betaStar (9 / 25) = 3 / 22 := by
    rw [RickerParams.betaStar_def, hp, hq, ha, hb]; norm_num
  refine ⟨by rw [hαs]; exact ⟨by norm_num, by norm_num⟩,
    by rw [hβs]; exact ⟨by norm_num, by norm_num⟩, fun α hα β hβ ↦ ?_⟩
  have hpα_pos : 0 < RickerParams.example61Params.pAlpha α :=
    RickerParams.example61Params.pAlpha_pos hα.2
  have hqβ_pos : 0 < RickerParams.example61Params.qBeta β :=
    RickerParams.example61Params.qBeta_pos hβ.2
  have hpα_le : RickerParams.example61Params.pAlpha α ≤ 112 / 75 := by
    rw [RickerParams.pAlpha_def, hp]; nlinarith [hα.1]
  have hqβ_lt : RickerParams.example61Params.qBeta β < 38 / 33 := by
    rw [RickerParams.qBeta_def, hq]; nlinarith [hβ.1]
  have hG_eq : 2 - RickerParams.example61Params.pAlpha α - RickerParams.example61Params.qBeta β +
      RickerParams.example61Params.pAlpha α * RickerParams.example61Params.qBeta β *
        (1 - RickerParams.example61Params.a * RickerParams.example61Params.b) / 2 =
      (2 - RickerParams.example61Params.pAlpha α) -
        RickerParams.example61Params.qBeta β *
          (1 - 3 / 8 * RickerParams.example61Params.pAlpha α) := by
    rw [ha, hb]; ring
  have hfac : 0 < 1 - 3 / 8 * RickerParams.example61Params.pAlpha α := by linarith
  have hcond : RickerParams.example61Params.condIFFPBC α β := by
    rw [RickerParams.condIFFPBC_iff]
    refine ⟨by linarith, ?_⟩
    rw [hG_eq]
    have h1 : RickerParams.example61Params.qBeta β *
        (1 - 3 / 8 * RickerParams.example61Params.pAlpha α) <
        (38 / 33) * (1 - 3 / 8 * RickerParams.example61Params.pAlpha α) :=
      mul_lt_mul_of_pos_right hqβ_lt hfac
    linarith
  exact RickerParams.example61Params.lem_locstPBCpar_a hα.2 hβ.2 hcond

/-- Global stabilization thresholds for `example61Params`: $\tilde\alpha \in (0.443, 0.444)$,
$\rho_1 \in (0.462, 0.463)$, $\frac{e^{1.5} - 6}{e^{1.5} - 2} < 0$ so $\tilde\beta = 0$,
$\rho_2 \in (0.2449, 0.2450)$ (so $0.2249 < \rho_2$), and constant-control global asymptotic
stability holds on $(\rho_1, 1) \times (\rho_2, 1)$. -/
theorem example61_det_global_thresholds :
    RickerParams.example61Params.tildeAlpha ∈ Set.Ioo (0.443 : ℝ) 0.444 ∧
      RickerParams.example61Params.rho1 ∈ Set.Ioo (0.462 : ℝ) 0.463 ∧
      (Real.exp (3 / 2) - 6) / (Real.exp (3 / 2) - 2) < 0 ∧
      RickerParams.example61Params.tildeBeta = 0 ∧
      RickerParams.example61Params.rho2 ∈ Set.Ioo (0.2449 : ℝ) 0.2450 ∧
      (0.2249 : ℝ) < RickerParams.example61Params.rho2 ∧
      ∀ α ∈ Set.Ioo RickerParams.example61Params.rho1 1,
        ∀ β ∈ Set.Ioo RickerParams.example61Params.rho2 1,
          ∀ u₀ : Fin 2 → ℝ, (∀ i : Fin 2, 0 < u₀ i) →
            Tendsto (fun n ↦ (RickerParams.example61Params.pbcMap α β)^[n] u₀)
              atTop (𝓝 RickerParams.example61Params.equilibrium) := by
  obtain ⟨_, _, ha, hb, hr, hs⟩ := example61_pq
  have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2_lo : (7.3890 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith
  have he2_hi : Real.exp 2 < 7.3892 := by rw [he2_eq]; nlinarith
  have hta : RickerParams.example61Params.tildeAlpha ∈ Set.Ioo (0.443 : ℝ) 0.444 := by
    rw [RickerParams.tildeAlpha_def, hr, hs, hb]
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (5 / 2 : ℝ) / (1 / 2) = 5 by norm_num]
    have hdiv : (Real.exp 2 - 5) / (Real.exp 2 - 2) ∈ Set.Ioo (0.443 : ℝ) 0.444 :=
      ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
    rw [max_eq_left (by linarith [hdiv.1])]
    exact hdiv
  have hrho1 : RickerParams.example61Params.rho1 ∈ Set.Ioo (0.462 : ℝ) 0.463 := by
    rw [RickerParams.rho1_def, hr, show (3 : ℝ) - 2 = 1 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  obtain ⟨hhalf_lo, hhalf_hi⟩ := exp_half_bounds
  have he32_eq : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have he32_lo : (4.4 : ℝ) < Real.exp (3 / 2) := by rw [he32_eq]; nlinarith
  have he32_hi : Real.exp (3 / 2) < 4.5 := by rw [he32_eq]; nlinarith
  have hfrac_neg : (Real.exp (3 / 2) - 6) / (Real.exp (3 / 2) - 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have htb : RickerParams.example61Params.tildeBeta = 0 := by
    rw [RickerParams.tildeBeta_def, hr, hs, ha]
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (3 : ℝ) / (1 / 2) = 6 by norm_num]
    exact max_eq_right hfrac_neg.le
  have hrho2 : RickerParams.example61Params.rho2 ∈ Set.Ioo (0.2449 : ℝ) 0.2450 := by
    rw [RickerParams.rho2_def, hs, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  refine ⟨hta, hrho1, hfrac_neg, htb, hrho2, by linarith [hrho2.1],
    fun α hα β hβ u₀ hu₀ ↦ ?_⟩
  have heta1_eq : RickerParams.example61Params.eta1 = RickerParams.example61Params.rho1 := by
    rw [RickerParams.eta1_def]; exact max_eq_right (by linarith [hta.2, hrho1.1])
  have heta2_eq : RickerParams.example61Params.eta2 = RickerParams.example61Params.rho2 := by
    rw [RickerParams.eta2_def, htb]; exact max_eq_right (by linarith [hrho2.1])
  have hα_bar : (α + 1) / 2 ∈ Set.Ioo RickerParams.example61Params.eta1 1 :=
    ⟨by rw [heta1_eq]; linarith [hα.1, hα.2], by linarith [hα.2]⟩
  have hβ_bar : (β + 1) / 2 ∈ Set.Ioo RickerParams.example61Params.eta2 1 :=
    ⟨by rw [heta2_eq]; linarith [hβ.1, hβ.2], by linarith [hβ.2]⟩
  have hα_under : (RickerParams.example61Params.eta1 + α) / 2 ∈
      Set.Ioo RickerParams.example61Params.eta1 ((α + 1) / 2) :=
    ⟨by rw [heta1_eq]; linarith [hα.1], by rw [heta1_eq]; linarith [hα.1, hα.2]⟩
  have hβ_under : (RickerParams.example61Params.eta2 + β) / 2 ∈
      Set.Ioo RickerParams.example61Params.eta2 ((β + 1) / 2) :=
    ⟨by rw [heta2_eq]; linarith [hβ.1], by rw [heta2_eq]; linarith [hβ.1, hβ.2]⟩
  have hgl := RickerParams.example61Params.thm_glstab (by rw [hr]; norm_num) (by rw [hs]; norm_num)
    hα_bar hβ_bar hα_under hβ_under (α := fun _ ↦ α) (β := fun _ ↦ β)
    (fun _ ↦ ⟨by rw [heta1_eq]; linarith [hα.1], by linarith [hα.2]⟩)
    (fun _ ↦ ⟨by rw [heta2_eq]; linarith [hβ.1], by linarith [hβ.2]⟩) hu₀
  simpa only [RickerParams.varTrajectory_const] using hgl

private lemma example61_typo_quad_pos {x' y' : ℝ}
    (hx' : x' ∈ Set.Icc (0.00048 : ℝ) 0.00050) (hy' : y' ∈ Set.Icc (3.254 : ℝ) 3.256) :
    (1 / 2 : ℝ) * (x' - 7 / 3 + (1 / 2) * (y' - 4 / 3)) ^ 2 +
        (1 / 2) * (1 - (1 / 2) * (1 / 2)) * (y' - 4 / 3) ^ 2 -
      ((1 / 2 : ℝ) * (1 / 10000 - 7 / 3 + (1 / 2) * (7 / 4 - 4 / 3)) ^ 2 +
        (1 / 2) * (1 - (1 / 2) * (1 / 2)) * (7 / 4 - 4 / 3) ^ 2) > 0 := by
  have hx1 : (0.00048 : ℝ) ≤ x' := hx'.1
  have hx2 : x' ≤ 0.00050 := hx'.2
  have hy1 : (3.254 : ℝ) ≤ y' := hy'.1
  have hy2 : y' ≤ 3.256 := hy'.2
  nlinarith only [hx1, hx2, hy1, hy2]

/-- Explicit counterexample showing $\Delta V_{0.47, 0.23}(u) > 0$ at $u = (10^{-4}, 7/4) > 0$
for `example61Params`, where $\alpha = 0.47 > 0.46$ and $\beta = 0.23 \in (0.2249, \rho_2)$. -/
theorem example61_rho2_typo_lyap_counterexample :
    ∃ (α β : ℝ) (u : Fin 2 → ℝ),
      (0.46 : ℝ) < α ∧ α < 1 ∧ (0.2249 : ℝ) < β ∧ β < RickerParams.example61Params.rho2 ∧
      (∀ i : Fin 2, 0 < u i) ∧ u ≠ RickerParams.example61Params.equilibrium ∧
      0 < RickerParams.example61Params.deltaLyapV α β u := by
  have hrho2_gt : (0.2449 : ℝ) < RickerParams.example61Params.rho2 :=
    example61_det_global_thresholds.2.2.2.2.1.1
  obtain ⟨hp, hq, ha, hb, hr, hs⟩ := example61_pq
  let u : Fin 2 → ℝ := ![1 / 10000, 7 / 4]
  have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2_lo : (7.3890 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith only [he1_lo]
  have he2_hi : Real.exp 2 < 7.3892 := by rw [he2_eq]; nlinarith only [he1_hi, he1_lo]
  obtain ⟨hhalf_lo, hhalf_hi⟩ := exp_half_bounds
  obtain ⟨hqtr_lo, hqtr_hi⟩ := exp_quarter_bounds
  obtain ⟨heig_lo, heig_hi⟩ := exp_eighth_bounds
  have he34_eq : Real.exp (3 / 4) = Real.exp (1 / 2) * Real.exp (1 / 4) := by
    rw [← Real.exp_add]; norm_num
  have he34_lo : (2.1169 : ℝ) < Real.exp (3 / 4) := by
    rw [he34_eq]; nlinarith only [hhalf_lo, hqtr_lo]
  have he34_hi : Real.exp (3 / 4) < 2.1173 := by
    rw [he34_eq]; nlinarith only [hhalf_lo, hhalf_hi, hqtr_lo, hqtr_hi]
  have hexp_neg : (1 - 1 / 20000 : ℝ) ≤ Real.exp (-1 / 20000) ∧ Real.exp (-1 / 20000) ≤ 1 :=
    ⟨by linarith only [Real.add_one_le_exp (-1 / 20000 : ℝ)], Real.exp_le_one_iff.mpr (by norm_num)⟩
  have hexp_y : (2.1167 : ℝ) ≤ Real.exp (5 / 2 - 1 / 2 * (1 / 10000) - 7 / 4) ∧
      Real.exp (5 / 2 - 1 / 2 * (1 / 10000) - 7 / 4) ≤ 2.1173 := by
    have heq : Real.exp (5 / 2 - 1 / 2 * (1 / 10000) - 7 / 4) =
        Real.exp (3 / 4) * Real.exp (-1 / 20000) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [heq]
    exact ⟨by nlinarith only [he34_lo, hexp_neg.1],
      by nlinarith only [he34_lo, he34_hi, hexp_neg.1, hexp_neg.2]⟩
  have hexp_x : (8.3 : ℝ) ≤ Real.exp (3 - (1 / 10000) - 1 / 2 * (7 / 4)) ∧
      Real.exp (3 - (1 / 10000) - 1 / 2 * (7 / 4)) ≤ 8.4 := by
    have he2125 : Real.exp (2 + 1 / 8) = Real.exp 2 * Real.exp (1 / 8) := Real.exp_add 2 (1 / 8)
    have h2125_lo : (8.34 : ℝ) ≤ Real.exp (2 + 1 / 8) := by
      rw [he2125]; nlinarith only [he2_lo, heig_lo]
    have h2125_hi : Real.exp (2 + 1 / 8) ≤ 8.39 := by
      rw [he2125]; nlinarith only [he2_lo, he2_hi, heig_lo, heig_hi]
    have hneg_x : (1 - 1 / 10000 : ℝ) ≤ Real.exp (-1 / 10000) ∧ Real.exp (-1 / 10000) ≤ 1 :=
      ⟨by linarith only [Real.add_one_le_exp (-1 / 10000 : ℝ)],
        Real.exp_le_one_iff.mpr (by norm_num)⟩
    have heq : Real.exp (3 - (1 / 10000) - 1 / 2 * (7 / 4)) =
        Real.exp (2 + 1 / 8) * Real.exp (-1 / 10000) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [heq]
    exact ⟨by nlinarith only [h2125_lo, hneg_x.1],
      by nlinarith only [h2125_lo, h2125_hi, hneg_x.1, hneg_x.2]⟩
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hu_ne : u ≠ RickerParams.example61Params.equilibrium := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [RickerParams.equilibrium_zero, hp] at h0; norm_num [u] at h0
  refine ⟨47 / 100, 23 / 100, u, by norm_num, by norm_num, by norm_num, by linarith only [hrho2_gt],
    hu_pos, hu_ne, ?_⟩
  rw [RickerParams.deltaLyapV_def]
  have hdiff : RickerParams.example61Params.lyapV
        (RickerParams.example61Params.pbcMap (47 / 100) (23 / 100) u) -
      RickerParams.example61Params.lyapV u =
      (RickerParams.example61Params.lyapV
          (RickerParams.example61Params.pbcMap (47 / 100) (23 / 100) u) -
        RickerParams.example61Params.lyapV RickerParams.example61Params.equilibrium) -
      (RickerParams.example61Params.lyapV u -
        RickerParams.example61Params.lyapV RickerParams.example61Params.equilibrium) := by ring
  rw [hdiff, RickerParams.lyapV_sub_equilibrium, RickerParams.lyapV_sub_equilibrium,
    RickerParams.pbcMap_zero, RickerParams.pbcMap_one, RickerParams.f_def, RickerParams.g_def,
    hp, hq, ha, hb, hr, hs]
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
  set E₁ := Real.exp (3 - 1 / 10000 - 1 / 2 * (7 / 4))
  set E₂ := Real.exp (5 / 2 - 1 / 2 * (1 / 10000) - 7 / 4)
  set x' := (1 / 10000 : ℝ) * ((1 - 47 / 100) * E₁ + 47 / 100)
  set y' := (7 / 4 : ℝ) * ((1 - 23 / 100) * E₂ + 23 / 100)
  have hx' : x' ∈ Set.Icc (0.00048 : ℝ) 0.00050 :=
    ⟨by dsimp [x']; linarith only [hexp_x.1], by dsimp [x']; linarith only [hexp_x.2]⟩
  have hy' : y' ∈ Set.Icc (3.254 : ℝ) 3.256 :=
    ⟨by dsimp [y']; linarith only [hexp_y.1], by dsimp [y']; linarith only [hexp_y.2]⟩
  exact example61_typo_quad_pos hx' hy'

end DeterministicThresholdsAndErratum

section UnstableDeterministicPoints

private lemma example61_not_stable_of_G_neg {α β : ℝ} (hα : α < 1) (hβ : β < 1)
    (hG : RickerParams.example61Params.G_fn
      (RickerParams.example61Params.pAlpha α) (RickerParams.example61Params.qBeta β) < 0) :
    ¬ RickerParams.example61Params.condIFFPBC α β ∧
      ¬ (RickerParams.example61Params.pbcJacobian α β).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (RickerParams.example61Params.pbcMap α β)
        RickerParams.example61Params.equilibrium := by
  have hfail : ¬ RickerParams.example61Params.condIFFPBC α β := fun h ↦ by
    rw [RickerParams.condIFFPBC_iff] at h
    rw [RickerParams.G_fn_apply] at hG
    linarith [h.2]
  exact ⟨hfail, (RickerParams.example61Params.isSchurStable_pbcJacobian_iff hα hβ).not.mpr hfail,
    fun hlyap ↦ by
      linarith [(RickerParams.example61Params.isDiscreteLyapunovStable_imp_G_fn_nonneg
        hα hβ hlyap).2]⟩

private lemma example61_pbcEigenvalueMin_mem_Ioo {α β lo hi : ℝ}
    (hlo : 2 - RickerParams.example61Params.pAlpha α - RickerParams.example61Params.qBeta β -
        2 * hi <
      √((RickerParams.example61Params.pAlpha α - RickerParams.example61Params.qBeta β) ^ 2 +
        4 * RickerParams.example61Params.a * RickerParams.example61Params.b *
          RickerParams.example61Params.pAlpha α * RickerParams.example61Params.qBeta β))
    (hhi : √((RickerParams.example61Params.pAlpha α - RickerParams.example61Params.qBeta β) ^ 2 +
        4 * RickerParams.example61Params.a * RickerParams.example61Params.b *
          RickerParams.example61Params.pAlpha α * RickerParams.example61Params.qBeta β) <
      2 - RickerParams.example61Params.pAlpha α - RickerParams.example61Params.qBeta β -
        2 * lo) :
    RickerParams.example61Params.pbcEigenvalueMin α β ∈ Set.Ioo lo hi := by
  rw [RickerParams.pbcEigenvalueMin_def]; exact ⟨by linarith, by linarith⟩

/-- Deterministic instability checks on `example61Params`: `(0.34, 0.1)`, `(0.34, 0.15)` (with
explicit Jacobian entries and $\lambda_1 \in (-1.028, -1.027)$), `(0.3, 0.15)`, and `(0.36, 0.132)`
(with $\lambda_1 \in (-1.004, -1.003)$) all fail `condIFFPBC`, `IsSchurStable`, and
`IsDiscreteLyapunovStable`. -/
theorem example61_unstable_deterministic_points :
    (¬ RickerParams.example61Params.condIFFPBC (17 / 50) (1 / 10) ∧
      ¬ (RickerParams.example61Params.pbcJacobian (17 / 50) (1 / 10)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (RickerParams.example61Params.pbcMap (17 / 50) (1 / 10))
        RickerParams.example61Params.equilibrium) ∧
    (RickerParams.example61Params.pbcJacobian (17 / 50) (3 / 20) =
        Matrix.of (fun (i j : Fin 2) ↦ match i, j with
          | 0, 0 => -27 / 50
          | 0, 1 => -77 / 100
          | 1, 0 => -17 / 30
          | 1, 1 => -2 / 15) ∧
      RickerParams.example61Params.pbcEigenvalueMin (17 / 50) (3 / 20) ∈
        Set.Ioo (-1.028 : ℝ) (-1.027) ∧
      ¬ RickerParams.example61Params.condIFFPBC (17 / 50) (3 / 20) ∧
      ¬ (RickerParams.example61Params.pbcJacobian (17 / 50) (3 / 20)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (RickerParams.example61Params.pbcMap (17 / 50) (3 / 20))
        RickerParams.example61Params.equilibrium) ∧
    (¬ RickerParams.example61Params.condIFFPBC (3 / 10) (3 / 20) ∧
      ¬ (RickerParams.example61Params.pbcJacobian (3 / 10) (3 / 20)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (RickerParams.example61Params.pbcMap (3 / 10) (3 / 20))
        RickerParams.example61Params.equilibrium) ∧
    (RickerParams.example61Params.pbcEigenvalueMin (9 / 25) (33 / 250) ∈
        Set.Ioo (-1.004 : ℝ) (-1.003) ∧
      ¬ RickerParams.example61Params.condIFFPBC (9 / 25) (33 / 250) ∧
      ¬ (RickerParams.example61Params.pbcJacobian (9 / 25) (33 / 250)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (RickerParams.example61Params.pbcMap (9 / 25) (33 / 250))
        RickerParams.example61Params.equilibrium) := by
  obtain ⟨hp, hq, ha, hb, _, _⟩ := example61_pq
  have h1 := example61_not_stable_of_G_neg (α := 17 / 50) (β := 1 / 10)
    (by norm_num) (by norm_num) (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  have hJ2 : RickerParams.example61Params.pbcJacobian (17 / 50) (3 / 20) =
      Matrix.of (fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => -27 / 50
        | 0, 1 => -77 / 100
        | 1, 0 => -17 / 30
        | 1, 1 => -2 / 15) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hlam2 : RickerParams.example61Params.pbcEigenvalueMin (17 / 50) (3 / 20) ∈
      Set.Ioo (-1.028 : ℝ) (-1.027) := by
    refine example61_pbcEigenvalueMin_mem_Ioo ?_ ?_
    · rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    · rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 := example61_not_stable_of_G_neg (α := 17 / 50) (β := 3 / 20)
    (by norm_num) (by norm_num) (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  have h3 := example61_not_stable_of_G_neg (α := 3 / 10) (β := 3 / 20)
    (by norm_num) (by norm_num) (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  have hlam4 : RickerParams.example61Params.pbcEigenvalueMin (9 / 25) (33 / 250) ∈
      Set.Ioo (-1.004 : ℝ) (-1.003) := by
    refine example61_pbcEigenvalueMin_mem_Ioo ?_ ?_
    · rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    · rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h4 := example61_not_stable_of_G_neg (α := 9 / 25) (β := 33 / 250)
    (by norm_num) (by norm_num) (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  exact ⟨h1, ⟨hJ2, hlam2, h2⟩, h3, ⟨hlam4, h4⟩⟩

/-- At `example61Params` with `(α, β) = (0.34, 0.2)`, `condIFFPBC` and Schur stability hold and
`K` is locally asymptotically stable, contrasting with the instability at `(0.34, 0.1)`. -/
theorem example61_fig1_filename_stability :
    RickerParams.example61Params.condIFFPBC (17 / 50) (1 / 5) ∧
      (RickerParams.example61Params.pbcJacobian (17 / 50) (1 / 5)).IsSchurStable ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (RickerParams.example61Params.pbcMap (17 / 50) (1 / 5))
        RickerParams.example61Params.equilibrium := by
  obtain ⟨hp, hq, ha, hb, _, _⟩ := example61_pq
  have hcond : RickerParams.example61Params.condIFFPBC (17 / 50) (1 / 5) := by
    rw [RickerParams.condIFFPBC_iff, RickerParams.pAlpha_def, RickerParams.qBeta_def,
      hp, hq, ha, hb]
    norm_num
  exact ⟨hcond, (RickerParams.example61Params.isSchurStable_pbcJacobian_iff
    (by norm_num) (by norm_num)).mpr hcond,
    RickerParams.example61Params.lem_locstPBCpar_a (by norm_num) (by norm_num) hcond⟩

end UnstableDeterministicPoints

end Papers.arxiv_2512_10919
