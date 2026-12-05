module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.LogConvexity
public import Papers.arxiv_2506_06894.StaircaseExpansions
public import Papers.arxiv_2506_06894.StaircaseZ

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Point Inverse Diffeomorphism, Parameters, and Asymptotics

This module formalizes the inverse $h_\ell^{-1} : (0, \ell - 1) \to (0, \infty)$ of the
saddle-point ratio $h_\ell(t) = (\ell - 1) Z_{\ell - 1}^{[\ell]}(t) / Z_\ell^{[\ell]}(t)$,
the optimal saddle parameters $t_n, \rho_n, \lambda_n, \mu_n$, the exact finite-$n$ saddle
equations (including the simplified formula for $\ln \mathscr{M}_\ell(t_n, \rho_n)$), and their
asymptotics along $k_n \sim s n^{(\ell - 1)/\ell}$ ($s \in (0, 1)$, $\ell \ge 2$) in Abdelmalek
Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting permutations*
(`arXiv:2506.06894v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06894.tendsto_saddleRatio_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.saddleRatio_bijOn`,
  `Papers.arxiv_2506_06894.saddleRatioInv`,
  `Papers.arxiv_2506_06894.strictMonoOn_saddleRatioInv`,
  `Papers.arxiv_2506_06894.continuousOn_saddleRatioInv`,
  `Papers.arxiv_2506_06894.hasDerivAt_saddleRatioInv`,
  `Papers.arxiv_2506_06894.tendsto_saddleRatioInv_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.tendsto_saddleRatioInv_div_id`: bijection and inverse diffeomorphism
  $h_\ell^{-1}$ on $(0, \ell - 1)$ together with its small-$v$ linear asymptotic.
- `Papers.arxiv_2506_06894.saddleT`, `Papers.arxiv_2506_06894.saddleRho`,
  `Papers.arxiv_2506_06894.saddleLambda`, `Papers.arxiv_2506_06894.saddleMu`,
  `Papers.arxiv_2506_06894.saddleAsympRho`,
  `Papers.arxiv_2506_06894.saddleRatio_saddleT`,
  `Papers.arxiv_2506_06894.saddleRho_mul_staircaseZ_self`,
  `Papers.arxiv_2506_06894.saddleRho_mul_staircaseZ_pred`,
  `Papers.arxiv_2506_06894.log_contourMaxModulus_saddle`: optimal saddle parameters and exact
  finite-$n$ saddle equations.
- `Papers.arxiv_2506_06894.tendsto_staircaseZ_self_mul_pow_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.tendsto_staircaseZ_pred_mul_pow_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.eventually_pos_lt_of_tendsto`,
  `Papers.arxiv_2506_06894.tendsto_saddleT_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.tendsto_saddleT_div_ratio`,
  `Papers.arxiv_2506_06894.tendsto_saddleT_div_rpow`,
  `Papers.arxiv_2506_06894.tendsto_saddleRho_atTop`,
  `Papers.arxiv_2506_06894.tendsto_saddleLambda_div`,
  `Papers.arxiv_2506_06894.tendsto_saddleMu_div`,
  `Papers.arxiv_2506_06894.tendsto_saddleT_div_saddleLambda_atTop`,
  `Papers.arxiv_2506_06894.tendsto_inv_saddleMu_atTop`,
  `Papers.arxiv_2506_06894.tendsto_saddleLambda_mul_saddleMu_mul_n`: leading asymptotics for
  $t_n, \rho_n, \lambda_n, \mu_n$ and auxiliary scaling limits.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 361--383:
  `Papers.arxiv_2506_06894.saddleRatio_bijOn`, `Papers.arxiv_2506_06894.saddleRatioInv`,
  `Papers.arxiv_2506_06894.saddleT`, `Papers.arxiv_2506_06894.saddleRho`,
  `Papers.arxiv_2506_06894.eventually_pos_lt_of_tendsto`,
  `Papers.arxiv_2506_06894.saddleRho_mul_staircaseZ_self`,
  `Papers.arxiv_2506_06894.saddleRho_mul_staircaseZ_pred`.
- Lines 831--862:
  `Papers.arxiv_2506_06894.tendsto_saddleRatio_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.hasDerivAt_saddleRatioInv`,
  `Papers.arxiv_2506_06894.tendsto_saddleT_div_rpow`,
  `Papers.arxiv_2506_06894.saddleAsympRho`,
  `Papers.arxiv_2506_06894.tendsto_saddleRho_atTop`,
  `Papers.arxiv_2506_06894.saddleLambda`, `Papers.arxiv_2506_06894.saddleMu`,
  `Papers.arxiv_2506_06894.tendsto_saddleLambda_div`,
  `Papers.arxiv_2506_06894.tendsto_saddleMu_div`.
- Lines 1313--1319:
  `Papers.arxiv_2506_06894.log_contourMaxModulus_saddle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Topology

/-! ### Inverse diffeomorphism $h_\ell^{-1}$ of the saddle-point ratio -/

/-- Small-$t$ limit $\lim_{t \to 0^+} h_\ell(t) = 0$ for all $\ell \ge 2$. -/
theorem tendsto_saddleRatio_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (saddleRatio ℓ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ (saddleRatio ℓ t / t) * t) (𝓝[>] (0 : ℝ)) (𝓝 (1 * 0)) :=
    (tendsto_saddleRatio_div_id hℓ).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_mul_cancel₀ _ ht.ne'

/-- Bijectivity of $h_\ell : (0, \infty) \to (0, \ell - 1)$ for every $\ell \ge 2$. -/
theorem saddleRatio_bijOn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Set.BijOn (saddleRatio ℓ) (Set.Ioi 0) (Set.Ioo 0 ((ℓ : ℝ) - 1)) := by
  refine ⟨fun t (ht : 0 < t) ↦ saddleRatio_mem_Ioo hℓ ht,
    (strictMonoOn_saddleRatio hℓ).injOn, fun v hv ↦ ?_⟩
  have ha_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ saddleRatio ℓ t < v :=
    eventually_and.mpr ⟨self_mem_nhdsWithin,
      (tendsto_saddleRatio_nhdsGT_zero hℓ).eventually (Iio_mem_nhds hv.1)⟩
  obtain ⟨a, ha_pos, ha_lt⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ t : ℝ in atTop, a ≤ t ∧ v < saddleRatio ℓ t :=
    eventually_and.mpr ⟨eventually_ge_atTop a,
      (tendsto_saddleRatio_atTop hℓ).eventually (Ioi_mem_nhds hv.2)⟩
  obtain ⟨b, hab, hb_gt⟩ := hb_ev.exists
  have hcont : ContinuousOn (saddleRatio ℓ) (Set.Icc a b) :=
    (contDiffOn_saddleRatio hℓ).continuousOn.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hv_mem : v ∈ Set.Icc (saddleRatio ℓ a) (saddleRatio ℓ b) := ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hab hcont hv_mem
  exact ⟨t, lt_of_lt_of_le ha_pos ht_mem.1, ht_eq⟩

/-- Inverse function $h_\ell^{-1} : (0, \ell - 1) \to (0, \infty)$ of the saddle-point ratio
$h_\ell$ on $(0, \infty)$. -/
noncomputable def saddleRatioInv (ℓ : ℕ) (v : ℝ) : ℝ :=
  Function.invFunOn (saddleRatio ℓ) (Set.Ioi 0) v

theorem saddleRatioInv_def (ℓ : ℕ) :
    saddleRatioInv ℓ = Function.invFunOn (saddleRatio ℓ) (Set.Ioi 0) := by rfl

theorem saddleRatioInv_apply (ℓ : ℕ) (v : ℝ) :
    saddleRatioInv ℓ v = Function.invFunOn (saddleRatio ℓ) (Set.Ioi 0) v := by rfl

/-- Positivity $h_\ell^{-1}(v) > 0$ for every $\ell \ge 2$ and $v \in (0, \ell - 1)$. -/
theorem saddleRatioInv_mem_Ioi {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {v : ℝ}
    (hv : v ∈ Set.Ioo 0 ((ℓ : ℝ) - 1)) : 0 < saddleRatioInv ℓ v :=
  Function.invFunOn_mem ((saddleRatio_bijOn hℓ).surjOn hv)

/-- Right-inverse identity $h_\ell(h_\ell^{-1}(v)) = v$ for $\ell \ge 2$ and
$v \in (0, \ell - 1)$. -/
theorem saddleRatio_saddleRatioInv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {v : ℝ}
    (hv : v ∈ Set.Ioo 0 ((ℓ : ℝ) - 1)) : saddleRatio ℓ (saddleRatioInv ℓ v) = v :=
  Function.invFunOn_eq ((saddleRatio_bijOn hℓ).surjOn hv)

/-- Left-inverse identity $h_\ell^{-1}(h_\ell(t)) = t$ for $\ell \ge 2$ and $t > 0$. -/
theorem saddleRatioInv_saddleRatio {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    saddleRatioInv ℓ (saddleRatio ℓ t) = t := by
  have hv : saddleRatio ℓ t ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := saddleRatio_mem_Ioo hℓ ht
  exact (strictMonoOn_saddleRatio hℓ).injOn
    (saddleRatioInv_mem_Ioi hℓ hv) ht (saddleRatio_saddleRatioInv hℓ hv)

/-- Strict monotonicity of $h_\ell^{-1}$ on $(0, \ell - 1)$ for $\ell \ge 2$. -/
theorem strictMonoOn_saddleRatioInv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    StrictMonoOn (saddleRatioInv ℓ) (Set.Ioo 0 ((ℓ : ℝ) - 1)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  by_contra hle
  have hle' : saddleRatioInv ℓ v₂ ≤ saddleRatioInv ℓ v₁ := not_lt.mp hle
  have hmono := (strictMonoOn_saddleRatio hℓ).monotoneOn
    (saddleRatioInv_mem_Ioi hℓ hv₂) (saddleRatioInv_mem_Ioi hℓ hv₁) hle'
  rw [saddleRatio_saddleRatioInv hℓ hv₂, saddleRatio_saddleRatioInv hℓ hv₁] at hmono
  exact absurd hmono (not_le.mpr hlt)

/-- Continuity of $h_\ell^{-1}$ on $(0, \ell - 1)$ for $\ell \ge 2$. -/
theorem continuousOn_saddleRatioInv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ContinuousOn (saddleRatioInv ℓ) (Set.Ioo 0 ((ℓ : ℝ) - 1)) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro v₀ hv₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t₀ : ℝ := saddleRatioInv ℓ v₀
  have ht₀_pos : 0 < t₀ := saddleRatioInv_mem_Ioi hℓ hv₀
  set t₁ : ℝ := max (t₀ / 2) (t₀ - ε / 2)
  set t₂ : ℝ := t₀ + ε / 2
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (sub_lt_self t₀ (half_pos hε))
  have ht₂_gt : t₀ < t₂ := lt_add_of_pos_right t₀ (half_pos hε)
  have ht₂_pos : 0 < t₂ := lt_trans ht₀_pos ht₂_gt
  set v₁ : ℝ := saddleRatio ℓ t₁
  set v₂ : ℝ := saddleRatio ℓ t₂
  have hv₁_mem : v₁ ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := saddleRatio_mem_Ioo hℓ ht₁_pos
  have hv₂_mem : v₂ ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := saddleRatio_mem_Ioo hℓ ht₂_pos
  have hv₁_lt : v₁ < v₀ := by
    rw [← saddleRatio_saddleRatioInv hℓ hv₀]
    exact strictMonoOn_saddleRatio hℓ ht₁_pos ht₀_pos ht₁_lt
  have hv₂_gt : v₀ < v₂ := by
    rw [← saddleRatio_saddleRatioInv hℓ hv₀]
    exact strictMonoOn_saddleRatio hℓ ht₀_pos ht₂_pos ht₂_gt
  refine ⟨min (v₀ - v₁) (v₂ - v₀), lt_min (sub_pos.mpr hv₁_lt) (sub_pos.mpr hv₂_gt),
    fun v hv ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hv
  have hv_lo : v₁ < v := by linarith [min_le_left (v₀ - v₁) (v₂ - v₀)]
  have hv_hi : v < v₂ := by linarith [min_le_right (v₀ - v₁) (v₂ - v₀)]
  have hv_mem : v ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) :=
    ⟨lt_trans hv₁_mem.1 hv_lo, lt_trans hv_hi hv₂_mem.2⟩
  have ht_lo : t₁ < saddleRatioInv ℓ v := by
    rw [← saddleRatioInv_saddleRatio hℓ ht₁_pos]
    exact strictMonoOn_saddleRatioInv hℓ hv₁_mem hv_mem hv_lo
  have ht_hi : saddleRatioInv ℓ v < t₂ := by
    rw [← saddleRatioInv_saddleRatio hℓ ht₂_pos]
    exact strictMonoOn_saddleRatioInv hℓ hv_mem hv₂_mem hv_hi
  have ht₀_sub : t₀ - ε / 2 ≤ t₁ := le_max_right _ _
  have ht₂_eq : t₂ = t₀ + ε / 2 := rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma sub_one_pos_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (0 : ℝ) < (ℓ : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  linarith

/-- Small-$v$ limit $h_\ell^{-1}(v) \to 0^+$ as $v \to 0^+$ for all $\ell \ge 2$. -/
theorem tendsto_saddleRatioInv_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (saddleRatioInv ℓ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := saddleRatio ℓ (ε / 2)
    have hδ_mem : δ ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := saddleRatio_mem_Ioo hℓ (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ_mem.1] with v hv
    have hv_mem : v ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := ⟨hv.1, lt_trans hv.2 hδ_mem.2⟩
    have ht_pos : 0 < saddleRatioInv ℓ v := saddleRatioInv_mem_Ioi hℓ hv_mem
    have ht_lt : saddleRatioInv ℓ v < ε / 2 := by
      rw [← saddleRatioInv_saddleRatio hℓ (half_pos hε)]
      exact strictMonoOn_saddleRatioInv hℓ hv_mem hδ_mem hv.2
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT hℓ_pos] with v hv
    exact saddleRatioInv_mem_Ioi hℓ hv

private lemma saddleRatio_deriv_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    0 < ((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) + 1) t * staircaseZ ℓ ((ℓ : ℤ) - 1) t -
      staircaseZ ℓ (ℓ : ℤ) t ^ 2) / staircaseZ ℓ (ℓ : ℤ) t ^ 2 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  have hsq : staircaseZ ℓ (ℓ : ℤ) t ^ 2 <
      staircaseZ ℓ ((ℓ : ℤ) - 1) t * staircaseZ ℓ ((ℓ : ℤ) + 1) t :=
    staircaseZ_sq_lt (by omega : 1 ≤ ℓ) (ℓ : ℤ) ht
  have hnum_pos : 0 < staircaseZ ℓ ((ℓ : ℤ) + 1) t * staircaseZ ℓ ((ℓ : ℤ) - 1) t -
      staircaseZ ℓ (ℓ : ℤ) t ^ 2 := by
    linarith [mul_comm (staircaseZ ℓ ((ℓ : ℤ) + 1) t) (staircaseZ ℓ ((ℓ : ℤ) - 1) t)]
  exact div_pos (mul_pos hℓ_pos hnum_pos) (pow_pos (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht) 2)

/-- Derivative of the inverse diffeomorphism $h_\ell^{-1}$ on $(0, \ell - 1)$ for $\ell \ge 2$. -/
theorem hasDerivAt_saddleRatioInv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {v : ℝ}
    (hv : v ∈ Set.Ioo 0 ((ℓ : ℝ) - 1)) :
    HasDerivAt (saddleRatioInv ℓ)
      ((((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleRatioInv ℓ v) *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleRatioInv ℓ v) -
          staircaseZ ℓ (ℓ : ℤ) (saddleRatioInv ℓ v) ^ 2) /
        staircaseZ ℓ (ℓ : ℤ) (saddleRatioInv ℓ v) ^ 2)⁻¹) v := by
  have ht : 0 < saddleRatioInv ℓ v := saddleRatioInv_mem_Ioi hℓ hv
  have hcont : ContinuousAt (saddleRatioInv ℓ) v :=
    (continuousOn_saddleRatioInv hℓ).continuousAt (isOpen_Ioo.mem_nhds hv)
  have hf : HasDerivAt (saddleRatio ℓ) _ (saddleRatioInv ℓ v) := hasDerivAt_saddleRatio hℓ ht
  have hf_ne : _ ≠ (0 : ℝ) := (saddleRatio_deriv_pos hℓ ht).ne'
  have hinv : ∀ᶠ y : ℝ in 𝓝 v, saddleRatio ℓ (saddleRatioInv ℓ y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
    exact saddleRatio_saddleRatioInv hℓ hy
  exact HasDerivAt.of_local_left_inverse hcont hf hf_ne hinv

/-- Linear asymptotic $h_\ell^{-1}(v) / v \to 1$ as $v \to 0^+$ for all $\ell \ge 2$. -/
theorem tendsto_saddleRatioInv_div_id {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun v : ℝ ↦ saddleRatioInv ℓ v / v) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  have hcomp : Tendsto (fun v : ℝ ↦ (saddleRatio ℓ (saddleRatioInv ℓ v) / saddleRatioInv ℓ v)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
    ((tendsto_saddleRatio_div_id hℓ).comp (tendsto_saddleRatioInv_nhdsGT_zero hℓ)).inv₀ one_ne_zero
  rw [inv_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hℓ_pos] with v hv
  rw [saddleRatio_saddleRatioInv hℓ hv, inv_div]

/-! ### Optimal saddle parameters and finite-$n$ saddle equations -/

/-- Optimal saddle parameter $t_n := h_\ell^{-1}\bigl((\ell - 1) k / n\bigr)$. -/
noncomputable def saddleT (ℓ n k : ℕ) : ℝ :=
  saddleRatioInv ℓ (((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ))

theorem saddleT_def : saddleT = fun ℓ n k : ℕ ↦
    saddleRatioInv ℓ (((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ)) := by rfl

@[simp]
theorem saddleT_apply (ℓ n k : ℕ) :
    saddleT ℓ n k = saddleRatioInv ℓ (((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ)) := by rfl

/-- Optimal saddle parameter $\rho_n := n / Z_\ell^{[\ell]}(t_n)$. -/
noncomputable def saddleRho (ℓ n k : ℕ) : ℝ :=
  (n : ℝ) / staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k)

theorem saddleRho_def : saddleRho = fun ℓ n k : ℕ ↦
    (n : ℝ) / staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) := by rfl

@[simp]
theorem saddleRho_apply (ℓ n k : ℕ) :
    saddleRho ℓ n k = (n : ℝ) / staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) := by rfl

/-- Rescaling parameter $\lambda_n := Z_{\ell + 1}^{[\ell]}(t_n)^{-1/2}$. -/
noncomputable def saddleLambda (ℓ n k : ℕ) : ℝ :=
  (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k)))⁻¹

theorem saddleLambda_def : saddleLambda = fun ℓ n k : ℕ ↦
    (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k)))⁻¹ := by rfl

@[simp]
theorem saddleLambda_apply (ℓ n k : ℕ) :
    saddleLambda ℓ n k = (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k)))⁻¹ := by rfl

/-- Rescaling parameter $\mu_n := Z_{\ell - 1}^{[\ell]}(t_n)^{-1/2}$. -/
noncomputable def saddleMu (ℓ n k : ℕ) : ℝ :=
  (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k)))⁻¹

theorem saddleMu_def : saddleMu = fun ℓ n k : ℕ ↦
    (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k)))⁻¹ := by rfl

@[simp]
theorem saddleMu_apply (ℓ n k : ℕ) :
    saddleMu ℓ n k = (Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k)))⁻¹ := by rfl

/-- Limiting saddle parameter $\rho_\infty := (\ell - 1)^\ell s^\ell / \mathcal{K}_\ell$. -/
noncomputable def saddleAsympRho (ℓ : ℕ) (s : ℝ) : ℝ :=
  ((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ / zetaProdConst ℓ

theorem saddleAsympRho_def : saddleAsympRho = fun (ℓ : ℕ) (s : ℝ) ↦
    ((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ / zetaProdConst ℓ := by rfl

@[simp]
theorem saddleAsympRho_apply (ℓ : ℕ) (s : ℝ) :
    saddleAsympRho ℓ s = ((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ / zetaProdConst ℓ := by rfl

/-- Strict positivity $\rho_\infty > 0$ for $\ell \ge 2$ and $s > 0$. -/
theorem saddleAsympRho_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs : 0 < s) :
    0 < saddleAsympRho ℓ s := by
  rw [saddleAsympRho_apply]
  exact div_pos (mul_pos (pow_pos (sub_one_pos_of_two_le hℓ) ℓ) (pow_pos hs ℓ))
    (zetaProdConst_pos ℓ)

private lemma saddleRatio_arg_mem_Ioo {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    ((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ) ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hkn_r : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  refine ⟨div_pos (mul_pos hℓ_pos hk_pos) hn_pos, ?_⟩
  rw [div_lt_iff₀ hn_pos]
  exact mul_lt_mul_of_pos_left hkn_r hℓ_pos

/-- Positivity $t_n > 0$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem saddleT_pos {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    0 < saddleT ℓ n k :=
  saddleRatioInv_mem_Ioi hℓ (saddleRatio_arg_mem_Ioo hℓ hk hkn)

/-- Positivity $\rho_n > 0$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem saddleRho_pos {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    0 < saddleRho ℓ n k := by
  rw [saddleRho_apply]
  exact div_pos (Nat.cast_pos.mpr (lt_trans hk hkn))
    (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) (saddleT_pos hℓ hk hkn))

/-- Positivity $\lambda_n > 0$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem saddleLambda_pos {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    0 < saddleLambda ℓ n k := by
  rw [saddleLambda_apply]
  exact inv_pos.mpr (Real.sqrt_pos.mpr
    (staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) + 1) (saddleT_pos hℓ hk hkn)))

/-- Positivity $\mu_n > 0$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem saddleMu_pos {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    0 < saddleMu ℓ n k := by
  rw [saddleMu_apply]
  exact inv_pos.mpr (Real.sqrt_pos.mpr
    (staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) - 1) (saddleT_pos hℓ hk hkn)))

/-- Ratio saddle equation $h_\ell(t_n) = (\ell - 1) k / n$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem saddleRatio_saddleT {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    saddleRatio ℓ (saddleT ℓ n k) = ((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ) :=
  saddleRatio_saddleRatioInv hℓ (saddleRatio_arg_mem_Ioo hℓ hk hkn)

/-- First saddle equation $\rho_n Z_\ell^{[\ell]}(t_n) = n$ for $\ell \ge 2$ and
$0 < k < n$. -/
theorem saddleRho_mul_staircaseZ_self {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    saddleRho ℓ n k * staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) = (n : ℝ) := by
  rw [saddleRho_apply]
  exact div_mul_cancel₀ _ (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) (saddleT_pos hℓ hk hkn)).ne'

/-- Second saddle equation $\rho_n Z_{\ell - 1}^{[\ell]}(t_n) = k$ for $\ell \ge 2$ and
$0 < k < n$. -/
theorem saddleRho_mul_staircaseZ_pred {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    saddleRho ℓ n k * staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) = (k : ℝ) := by
  have hratio := saddleRatio_saddleT hℓ hk hkn
  rw [saddleRatio_apply] at hratio
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hℓ).ne'
  have hZ : staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) ≠ 0 :=
    (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) (saddleT_pos hℓ hk hkn)).ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk hkn).ne'
  rw [saddleRho_apply]
  calc (n : ℝ) / staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) *
        staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k)
      = ((n : ℝ) / ((ℓ : ℝ) - 1)) *
          (((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) /
            staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k)) := by
        field_simp [hℓ1, hZ]
    _ = ((n : ℝ) / ((ℓ : ℝ) - 1)) * (((ℓ : ℝ) - 1) * (k : ℝ) / (n : ℝ)) := by rw [hratio]
    _ = (k : ℝ) := by field_simp [hℓ1, hn]

/-- Simplified logarithm of the contour maximum modulus at $(t_n, \rho_n)$ (`betterlogMeq`):
$\ln \mathscr{M}_\ell(t_n, \rho_n) = n t_n - k \ln \rho_n + k$. -/
theorem log_contourMaxModulus_saddle {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    Real.log (contourMaxModulus ℓ n k (saddleT ℓ n k) (saddleRho ℓ n k)) =
      (n : ℝ) * saddleT ℓ n k - (k : ℝ) * Real.log (saddleRho ℓ n k) + (k : ℝ) := by
  rw [contourMaxModulus_eq ℓ n k (saddleT_pos hℓ hk hkn) (saddleRho_pos hℓ hk hkn),
    Real.log_exp, saddleRho_mul_staircaseZ_pred hℓ hk hkn]

/-! ### Leading small-$t$ limits for $Z_\ell^{[\ell]}$ and $Z_{\ell-1}^{[\ell]}$ -/

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ r)) :=
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto
  rw [Real.zero_rpow hr.ne'] at h0
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_pow_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ t ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ ↦ t ^ k) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k)) :=
    (continuous_pow k).continuousAt.tendsto
  rw [zero_pow (by omega)] at hp
  exact hp.mono_left nhdsWithin_le_nhds

private lemma tendsto_pow_mul_neg_log_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ t ^ k * (-Real.log t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : (fun t : ℝ ↦ -Real.log t) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_nhdsGT_zero (r := -1 / 2) (by norm_num)).neg_left
  have hmul : (fun t : ℝ ↦ t ^ k * (-Real.log t)) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ k * t ^ (-1 / 2 : ℝ)) :=
    (isBigO_refl (fun t : ℝ ↦ t ^ k) (𝓝[>] (0 : ℝ))).mul_isLittleO hlog
  have hbd : (fun t : ℝ ↦ t ^ k * t ^ (-1 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    rw [one_mul, norm_one, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le k)
        (Real.rpow_pos_of_pos ht0 _).le), ← Real.rpow_natCast t k, ← Real.rpow_add ht0]
    exact Real.rpow_le_one ht0.le ht1.le (by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith)
  exact (isLittleO_one_iff (F := ℝ)).mp (hmul.trans_isBigO hbd)

private lemma tendsto_pow_mul_isBigO_half_nhdsGT_zero {f : ℝ → ℝ} (a : ℕ)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (((0 : ℕ) : ℝ) + 1 - 1 / 2))) :
    Tendsto (fun t : ℝ ↦ t ^ a * f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hrem := (isBigO_refl (fun t : ℝ ↦ t ^ a) (𝓝[>] (0 : ℝ))).mul hf
  have hscale : (fun t : ℝ ↦ t ^ a * t ^ (((0 : ℕ) : ℝ) + 1 - 1 / 2)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    refine (tendsto_rpow_nhdsGT_zero (r := (a : ℝ) + 1 / 2) (by positivity)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_natCast t a, ← Real.rpow_add ht]
    congr 1; simp; ring
  exact (isLittleO_one_iff (F := ℝ)).mp (hrem.trans_isLittleO hscale)

/-- Leading small-$t$ asymptotic $t^\ell Z_\ell^{[\ell]}(t) \to \mathcal{K}_\ell$ as $t \to 0^+$
for all $\ell \ge 2$. -/
theorem tendsto_staircaseZ_self_mul_pow_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ (ℓ : ℤ) t * t ^ ℓ) (𝓝[>] (0 : ℝ))
      (𝓝 (zetaProdConst ℓ)) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ3
  · have hrem := tendsto_pow_mul_isBigO_half_nhdsGT_zero 2
      (staircaseZ_two_self_expansion 0 (ε := 1 / 2) (by norm_num))
    have hmain : Tendsto (fun t : ℝ ↦
        realZeta 2 + realZeta 0 * t + realZeta (-1) * realZeta 0 * t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst 2)) := by
      have h1 := (tendsto_const_nhds (x := realZeta 2)).add
        ((tendsto_pow_nhdsGT_zero (k := 1) le_rfl).const_mul (realZeta 0))
      have h2 := h1.add ((tendsto_pow_nhdsGT_zero (k := 2) (by decide)).const_mul
        (realZeta (-1) * realZeta 0))
      simpa [zetaProdConst_two] using h2
    have htot := hrem.add hmain
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hp2 : t ^ 2 * t ^ (-2 : ℤ) = 1 := by
      rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
    have hp1 : t ^ 2 * t ^ (-1 : ℤ) = t := by
      rw [zpow_neg, zpow_one, show t ^ 2 * t⁻¹ = t * (t * t⁻¹) by ring,
        mul_inv_cancel₀ ht.ne', mul_one]
    linear_combination -realZeta 2 * hp2 - realZeta 0 * hp1
  · have hrem := tendsto_pow_mul_isBigO_half_nhdsGT_zero ℓ
      (staircaseZ_self_expansion_high (by omega : 3 ≤ ℓ) 0 (ε := 1 / 2) (by norm_num))
    have hmain : Tendsto (fun t : ℝ ↦
        zetaProdConst ℓ + realZeta 0 * zetaProdConst (ℓ - 1) * t +
          realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) * t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst ℓ)) := by
      have h1 := (tendsto_const_nhds (x := zetaProdConst ℓ)).add
        ((tendsto_pow_nhdsGT_zero (k := 1) le_rfl).const_mul (realZeta 0 * zetaProdConst (ℓ - 1)))
      have h2 := h1.add ((tendsto_pow_nhdsGT_zero (k := 2) (by decide)).const_mul
        (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2)))
      simpa using h2
    have htot := hrem.add hmain
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hp0 : t ^ ℓ * t ^ (-(ℓ : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero ℓ ht.ne')]
    have hp1 : t ^ ℓ * t ^ (-(ℓ : ℤ) + 1) = t := by
      rw [← zpow_natCast t ℓ, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) + (-(ℓ : ℤ) + 1)) = 1 by ring, zpow_one]
    have hp2 : t ^ ℓ * t ^ (-(ℓ : ℤ) + 2) = t ^ 2 := by
      rw [← zpow_natCast t ℓ, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) + (-(ℓ : ℤ) + 2)) = ((2 : ℕ) : ℤ) by ring, zpow_natCast]
    linear_combination -zetaProdConst ℓ * hp0 - (realZeta 0 * zetaProdConst (ℓ - 1)) * hp1 -
      (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2)) * hp2

/-- Leading small-$t$ asymptotic $t^{\ell - 1} Z_{\ell - 1}^{[\ell]}(t) \to \mathcal{K}_\ell /
(\ell - 1)$ as $t \to 0^+$ for all $\ell \ge 2$. -/
theorem tendsto_staircaseZ_pred_mul_pow_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ ((ℓ : ℤ) - 1) t * t ^ (ℓ - 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (zetaProdConst ℓ / ((ℓ : ℝ) - 1))) := by
  rcases Nat.lt_or_ge ℓ 4 with hlt4 | hℓ4
  · have h23 : ℓ = 2 ∨ ℓ = 3 := by omega
    rcases h23 with rfl | rfl
    · have hrem := tendsto_pow_mul_isBigO_half_nhdsGT_zero 1
        (staircaseZ_two_one_expansion 0 (ε := 1 / 2) (by norm_num))
      have hlim : realZeta 2 = zetaProdConst 2 / (((2 : ℕ) : ℝ) - 1) := by
        rw [zetaProdConst_two]; norm_num
      have hmain : Tendsto (fun t : ℝ ↦
          realZeta 2 + realZeta 0 * (t * (-Real.log t)) + deriv realZeta 0 * t -
            realZeta (-1) * realZeta 0 * t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst 2 / (((2 : ℕ) : ℝ) - 1))) := by
        have h1 := (tendsto_const_nhds (x := realZeta 2)).add
          ((tendsto_pow_mul_neg_log_nhdsGT_zero (k := 1) le_rfl).const_mul (realZeta 0))
        have h2 := h1.add ((tendsto_pow_nhdsGT_zero (k := 1) le_rfl).const_mul (deriv realZeta 0))
        have h3 := h2.sub ((tendsto_pow_nhdsGT_zero (k := 2) (by decide)).const_mul
          (realZeta (-1) * realZeta 0))
        simpa [hlim] using h3
      have htot := hrem.add hmain
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hp1 : t * t ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg, zpow_one, mul_inv_cancel₀ ht.ne']
      rw [show ((2 : ℕ) : ℤ) - 1 = 1 by decide, show 2 - 1 = 1 by decide]
      linear_combination -realZeta 2 * hp1
    · have hrem := tendsto_pow_mul_isBigO_half_nhdsGT_zero 2
        (staircaseZ_three_two_expansion 0 (ε := 1 / 2) (by norm_num))
      have hlim : realZeta 2 * realZeta 3 = zetaProdConst 3 / (((3 : ℕ) : ℝ) - 1) := by
        rw [zetaProdConst_three]; norm_num; ring
      have hmain : Tendsto (fun t : ℝ ↦
          realZeta 2 * realZeta 3 + realZeta 0 * realZeta 2 * t +
            realZeta (-1) * realZeta 0 * (t ^ 2 * (-Real.log t)) +
            (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0) * t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst 3 / (((3 : ℕ) : ℝ) - 1))) := by
        have h1 := (tendsto_const_nhds (x := realZeta 2 * realZeta 3)).add
          ((tendsto_pow_nhdsGT_zero (k := 1) le_rfl).const_mul (realZeta 0 * realZeta 2))
        have h2 := h1.add ((tendsto_pow_mul_neg_log_nhdsGT_zero (k := 2) (by decide)).const_mul
          (realZeta (-1) * realZeta 0))
        have h3 := h2.add ((tendsto_pow_nhdsGT_zero (k := 2) (by decide)).const_mul
          (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0))
        simpa [hlim] using h3
      have htot := hrem.add hmain
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hp2 : t ^ 2 * t ^ (-2 : ℤ) = 1 := by
        rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
      have hp1 : t ^ 2 * t ^ (-1 : ℤ) = t := by
        rw [zpow_neg, zpow_one, show t ^ 2 * t⁻¹ = t * (t * t⁻¹) by ring,
          mul_inv_cancel₀ ht.ne', mul_one]
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by decide, show 3 - 1 = 2 by decide]
      linear_combination -(realZeta 2 * realZeta 3) * hp2 - (realZeta 0 * realZeta 2) * hp1
  · have hrem := tendsto_pow_mul_isBigO_half_nhdsGT_zero (ℓ - 1)
      (staircaseZ_pred_expansion_high hℓ4 0 (ε := 1 / 2) (by norm_num))
    have hmain : Tendsto (fun t : ℝ ↦
        zetaProdConst ℓ / ((ℓ : ℝ) - 1) +
          realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2) * t +
          realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3) * t ^ 2 +
          staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0 * t ^ (ℓ - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst ℓ / ((ℓ : ℝ) - 1))) := by
      have h1 := (tendsto_const_nhds (x := zetaProdConst ℓ / ((ℓ : ℝ) - 1))).add
        ((tendsto_pow_nhdsGT_zero (k := 1) le_rfl).const_mul
          (realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2)))
      have h2 := h1.add ((tendsto_pow_nhdsGT_zero (k := 2) (by decide)).const_mul
        (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3)))
      have h3 := h2.add ((tendsto_pow_nhdsGT_zero (k := ℓ - 1) (by omega)).const_mul
        (staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0))
      simpa using h3
    have htot := hrem.add hmain
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have hp0 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 1) = 1 := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 1)) = 0 by ring, zpow_zero]
    have hp1 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 2) = t := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 2)) = 1 by ring, zpow_one]
    have hp2 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 3) = t ^ 2 := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 3)) = ((2 : ℕ) : ℤ) by ring, zpow_natCast]
    linear_combination -(zetaProdConst ℓ / ((ℓ : ℝ) - 1)) * hp0 -
      (realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2)) * hp1 -
      (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3)) * hp2

/-! ### Asymptotics along $k_n \sim s\, n^{(\ell - 1)/\ell}$ -/

/-- Eventual strict bounds $0 < k_n < n$ when $k_n \sim s\, n^{(\ell - 1)/\ell}$ with
$\ell \ge 2$ and $s \in (0, 1)$. -/
theorem eventually_pos_lt_of_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
  have hs_mem : Set.Ioo (s / 2) 1 ∈ 𝓝 s := Ioo_mem_nhds (half_lt_self hs0) hs1
  filter_upwards [eventually_ge_atTop 1, hk.eventually hs_mem] with n hn hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hexp_le : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ 1 := by
    rw [div_le_one hℓ_pos]; linarith
  have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_le : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ (n : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  have hk_pos_r : (0 : ℝ) < (k n : ℝ) := by
    have hs2 : 0 < (s / 2) * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := mul_pos (half_pos hs0) hrpow_pos
    have hlt : (s / 2) * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) < (k n : ℝ) :=
      (lt_div_iff₀ hrpow_pos).mp hkn.1
    linarith
  have hk_lt_r : (k n : ℝ) < (n : ℝ) := by
    have hlt : (k n : ℝ) < 1 * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
      (div_lt_iff₀ hrpow_pos).mp hkn.2
    linarith
  exact ⟨Nat.cast_pos.mp hk_pos_r, Nat.cast_lt.mp hk_lt_r⟩

private lemma rpow_neg_one_div_eq {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) = (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : -(1 : ℝ) / (ℓ : ℝ) = ((ℓ : ℝ) - 1) / (ℓ : ℝ) - 1 := by
    field_simp [hℓ_ne]; ring
  rw [hexp, Real.rpow_sub hn_pos, Real.rpow_one]

private lemma tendsto_saddleRatio_arg_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ((ℓ : ℝ) - 1) * (k n : ℝ) / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hrpow_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) =
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (ℓ : ℝ))) by ext n; congr 1; ring]
    exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hℓ_pos)).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦
      (((ℓ : ℝ) - 1) * ((k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))) *
        (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) atTop (𝓝 ((((ℓ : ℝ) - 1) * s) * 0)) :=
    (hk.const_mul ((ℓ : ℝ) - 1)).mul hrpow_neg
  rw [mul_zero] at hmul
  have htend0 : Tendsto (fun n : ℕ ↦ ((ℓ : ℝ) - 1) * (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_ne : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    rw [rpow_neg_one_div_eq hℓ hn]
    field_simp [hn_pos.ne', hrpow_ne]
  rw [tendsto_nhdsWithin_iff]
  refine ⟨htend0, ?_⟩
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  exact (saddleRatio_arg_mem_Ioo hℓ hk_pos hkn).1

/-- Right-hand zero limit $t_n \to 0^+$ as $n \to \infty$ along $k_n \sim s\, n^{(\ell - 1)/\ell}$.
-/
theorem tendsto_saddleT_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleT ℓ n (k n)) atTop (𝓝[>] (0 : ℝ)) :=
  (tendsto_saddleRatioInv_nhdsGT_zero hℓ).comp (tendsto_saddleRatio_arg_nhdsGT_zero hℓ hs0 hs1 hk)

/-- Ratio asymptotic $t_n / \bigl((\ell - 1) k_n / n\bigr) \to 1$ as $n \to \infty$. -/
theorem tendsto_saddleT_div_ratio {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleT ℓ n (k n) / (((ℓ : ℝ) - 1) * (k n : ℝ) / (n : ℝ)))
      atTop (𝓝 1) :=
  (tendsto_saddleRatioInv_div_id hℓ).comp (tendsto_saddleRatio_arg_nhdsGT_zero hℓ hs0 hs1 hk)

/-- Leading asymptotic for $t_n$ (`tnasymeq`):
$t_n / \bigl((\ell - 1) s\, n^{-1/\ell}\bigr) \to 1$ as $n \to \infty$. -/
theorem tendsto_saddleT_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      saddleT ℓ n (k n) / (((ℓ : ℝ) - 1) * s * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)))) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦
      (saddleT ℓ n (k n) / (((ℓ : ℝ) - 1) * (k n : ℝ) / (n : ℝ))) *
        ((k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) / s) atTop (𝓝 (1 * s / s)) :=
    ((tendsto_saddleT_div_ratio hℓ hs0 hs1 hk).mul hk).div_const s
  rw [one_mul, div_self hs0.ne'] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with
    n hn ⟨hk_pos, hkn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk_pos hkn)
  have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hℓ).ne'
  have hrpow_ne : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [rpow_neg_one_div_eq hℓ hn]
  field_simp [hn_pos.ne', hk_ne, hℓ1_ne, hs0.ne', hrpow_ne]

private lemma tendsto_natCast_mul_saddleT_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * saddleT ℓ n (k n) ^ ℓ) atTop
      (𝓝 (((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ)) := by
  have hpow := ((tendsto_saddleT_div_rpow hℓ hs0 hs1 hk).pow ℓ).const_mul
    (((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ)
  rw [one_pow, mul_one] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow_pow : ((n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) ℓ, ← Real.rpow_mul hn_pos.le,
      show (-(1 : ℝ) / (ℓ : ℝ)) * (ℓ : ℝ) = -1 by field_simp [hℓ_ne], Real.rpow_neg_one]
  rw [div_pow, mul_pow, mul_pow, hrpow_pow]
  have hℓ1_ne : ((ℓ : ℝ) - 1) ^ ℓ ≠ 0 := (pow_pos (sub_one_pos_of_two_le hℓ) ℓ).ne'
  have hs_ne : s ^ ℓ ≠ 0 := (pow_pos hs0 ℓ).ne'
  field_simp [hn_pos.ne', hℓ1_ne, hs_ne]

/-- Limit of the saddle parameter $\rho_n \to \rho_\infty$ as $n \to \infty$ (`rhonlimeq`). -/
theorem tendsto_saddleRho_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleRho ℓ n (k n)) atTop (𝓝 (saddleAsympRho ℓ s)) := by
  have hnum := tendsto_natCast_mul_saddleT_pow hℓ hs0 hs1 hk
  have hden := (tendsto_staircaseZ_self_mul_pow_nhdsGT_zero hℓ).comp
    (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
  have hquot := hnum.div hden (zetaProdConst_ne_zero ℓ)
  rw [← saddleAsympRho_apply] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [saddleRho_apply, mul_div_mul_right _ _ (pow_pos ht_pos ℓ).ne']

/-- Leading asymptotic for $\lambda_n$ (`lambdaasymeq`):
$\lambda_n / \bigl((\ell \mathcal{K}_\ell)^{-1/2} t_n^{(\ell + 1)/2}\bigr) \to 1$ as
$n \to \infty$. -/
theorem tendsto_saddleLambda_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      saddleLambda ℓ n (k n) /
        ((Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ * (saddleT ℓ n (k n)) ^ (((ℓ : ℝ) + 1) / 2)))
      atTop (𝓝 1) := by
  set C : ℝ := (ℓ : ℝ) * zetaProdConst ℓ
  have hC_pos : 0 < C := mul_pos (by positivity) (zetaProdConst_pos ℓ)
  have hsqrtC_ne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
  have hZ := (tendsto_staircaseZ_succ_mul_pow_nhdsGT_zero hℓ).comp
    (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hZ).inv₀ hsqrtC_ne
  have hlim := hsqrt.const_mul (Real.sqrt C)
  rw [mul_inv_cancel₀ hsqrtC_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hZ_pos : 0 < staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) :=
    staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) + 1) ht_pos
  have hsqrt_pow : Real.sqrt (saddleT ℓ n (k n) ^ (ℓ + 1)) =
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (saddleT ℓ n (k n)) (ℓ + 1),
      ← Real.rpow_mul ht_pos.le]
    congr 1; push_cast; ring
  have hsqrt_mul : Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) *
      saddleT ℓ n (k n) ^ (ℓ + 1)) =
      Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n))) *
        saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) := by
    rw [Real.sqrt_mul hZ_pos.le, hsqrt_pow]
  have ht_rpow_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  have hZ_sqrt_ne : Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n))) ≠ 0 :=
    (Real.sqrt_pos.mpr hZ_pos).ne'
  dsimp only [Function.comp_def]
  rw [saddleLambda_apply, hsqrt_mul]
  field_simp [hsqrtC_ne, ht_rpow_ne, hZ_sqrt_ne]

/-- Leading asymptotic for $\mu_n$ (`muasymeq`):
$\mu_n / \bigl(\sqrt{(\ell - 1) / \mathcal{K}_\ell}\, t_n^{(\ell - 1)/2}\bigr) \to 1$ as
$n \to \infty$. -/
theorem tendsto_saddleMu_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      saddleMu ℓ n (k n) /
        (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) *
          (saddleT ℓ n (k n)) ^ (((ℓ : ℝ) - 1) / 2)))
      atTop (𝓝 1) := by
  set C : ℝ := zetaProdConst ℓ / ((ℓ : ℝ) - 1)
  have hC_pos : 0 < C := div_pos (zetaProdConst_pos ℓ) (sub_one_pos_of_two_le hℓ)
  have hsqrtC_ne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
  have hZ := (tendsto_staircaseZ_pred_mul_pow_nhdsGT_zero hℓ).comp
    (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hZ).inv₀ hsqrtC_ne
  have hC_inv : (Real.sqrt C)⁻¹ = Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) := by
    rw [← Real.sqrt_inv, inv_div]
  have hlim := hsqrt.const_mul (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ))⁻¹
  rw [← hC_inv, inv_mul_cancel₀ (inv_ne_zero hsqrtC_ne)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hZ_pos : 0 < staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) :=
    staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) - 1) ht_pos
  have hsqrt_pow : Real.sqrt (saddleT ℓ n (k n) ^ (ℓ - 1)) =
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (saddleT ℓ n (k n)) (ℓ - 1),
      ← Real.rpow_mul ht_pos.le, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    congr 1; ring
  have hsqrt_mul : Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) *
      saddleT ℓ n (k n) ^ (ℓ - 1)) =
      Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))) *
        saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by
    rw [Real.sqrt_mul hZ_pos.le, hsqrt_pow]
  have ht_rpow_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  have hZ_sqrt_ne : Real.sqrt (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))) ≠ 0 :=
    (Real.sqrt_pos.mpr hZ_pos).ne'
  dsimp only [Function.comp_def]
  rw [saddleMu_apply, hsqrt_mul, ← hC_inv]
  field_simp [hsqrtC_ne, ht_rpow_ne, hZ_sqrt_ne]

private lemma tendsto_inv_saddleT_rpow_half_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ((saddleT ℓ n (k n)) ^ (((ℓ : ℝ) - 1) / 2))⁻¹) atTop atTop := by
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / 2 := half_pos (sub_one_pos_of_two_le hℓ)
  have hrpow0 : Tendsto (fun n : ℕ ↦ (saddleT ℓ n (k n)) ^ (((ℓ : ℝ) - 1) / 2))
      atTop (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero hexp_pos).comp (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
  refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hrpow0, ?_⟩)
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  exact Real.rpow_pos_of_pos (saddleT_pos hℓ hk_pos hkn) _

/-- Divergence $t_n / \lambda_n \to \infty$ as $n \to \infty$, used to enlarge the rescaled
major-arc $\Theta$-interval. -/
theorem tendsto_saddleT_div_saddleLambda_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleT ℓ n (k n) / saddleLambda ℓ n (k n)) atTop atTop := by
  set C : ℝ := (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹
  have hC_pos : 0 < C :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (zetaProdConst_pos ℓ)))
  have hinv_ratio : Tendsto (fun n : ℕ ↦
      C⁻¹ * (saddleLambda ℓ n (k n) / (C * (saddleT ℓ n (k n)) ^ (((ℓ : ℝ) + 1) / 2)))⁻¹)
      atTop (𝓝 (C⁻¹ * 1⁻¹)) :=
    ((tendsto_saddleLambda_div hℓ hs0 hs1 hk).inv₀ one_ne_zero).const_mul C⁻¹
  rw [inv_one, mul_one] at hinv_ratio
  have hmul := hinv_ratio.pos_mul_atTop (inv_pos.mpr hC_pos)
    (tendsto_inv_saddleT_rpow_half_atTop hℓ hs0 hs1 hk)
  refine hmul.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hlam_ne : saddleLambda ℓ n (k n) ≠ 0 := (saddleLambda_pos hℓ hk_pos hkn).ne'
  have hrpow1 : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) =
      saddleT ℓ n (k n) * saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by
    rw [show (((ℓ : ℝ) + 1) / 2) = 1 + (((ℓ : ℝ) - 1) / 2) by ring, Real.rpow_add ht_pos,
      Real.rpow_one]
  have hrpow2_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  rw [inv_div, hrpow1]
  field_simp [hC_pos.ne', hlam_ne, hrpow2_ne]

/-- Divergence $\mu_n^{-1} \to \infty$ as $n \to \infty$, used to enlarge the rescaled
major-arc $\Omega$-interval. -/
theorem tendsto_inv_saddleMu_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (saddleMu ℓ n (k n))⁻¹) atTop atTop := by
  set C : ℝ := Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)
  have hC_pos : 0 < C :=
    Real.sqrt_pos.mpr (div_pos (sub_one_pos_of_two_le hℓ) (zetaProdConst_pos ℓ))
  have hinv_ratio : Tendsto (fun n : ℕ ↦
      C⁻¹ * (saddleMu ℓ n (k n) / (C * (saddleT ℓ n (k n)) ^ (((ℓ : ℝ) - 1) / 2)))⁻¹)
      atTop (𝓝 (C⁻¹ * 1⁻¹)) :=
    ((tendsto_saddleMu_div hℓ hs0 hs1 hk).inv₀ one_ne_zero).const_mul C⁻¹
  rw [inv_one, mul_one] at hinv_ratio
  have hmul := hinv_ratio.pos_mul_atTop (inv_pos.mpr hC_pos)
    (tendsto_inv_saddleT_rpow_half_atTop hℓ hs0 hs1 hk)
  refine hmul.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hmu_ne : saddleMu ℓ n (k n) ≠ 0 := (saddleMu_pos hℓ hk_pos hkn).ne'
  have hrpow_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  rw [inv_div]
  field_simp [hC_pos.ne', hmu_ne, hrpow_ne]

/-- Prefactor scaling limit $n \lambda_n \mu_n \to \sqrt{(\ell - 1) / \ell} \cdot
\bigl((\ell - 1)^\ell s^\ell / \mathcal{K}_\ell\bigr)$ as $n \to \infty$. -/
theorem tendsto_saddleLambda_mul_saddleMu_mul_n {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n)) atTop
      (𝓝 (Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        (((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ / zetaProdConst ℓ))) := by
  have hK_pos : 0 < zetaProdConst ℓ := zetaProdConst_pos ℓ
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  set C1 : ℝ := (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹
  set C2 : ℝ := Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)
  have hC_eq : C1 * C2 = Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) / zetaProdConst ℓ := by
    dsimp only [C1, C2]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      show ((ℓ : ℝ) * zetaProdConst ℓ)⁻¹ * (((ℓ : ℝ) - 1) / zetaProdConst ℓ) =
        (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * ((zetaProdConst ℓ)⁻¹ ^ 2) by
        field_simp [hK_pos.ne', (show (ℓ : ℝ) ≠ 0 by positivity)],
      Real.sqrt_mul (div_pos hℓ1_pos (by positivity)).le,
      Real.sqrt_sq (inv_pos.mpr hK_pos).le, ← div_eq_mul_inv]
  have hprod := (((tendsto_natCast_mul_saddleT_pow hℓ hs0 hs1 hk).mul
    (tendsto_saddleLambda_div hℓ hs0 hs1 hk)).mul
    (tendsto_saddleMu_div hℓ hs0 hs1 hk)).const_mul (C1 * C2)
  have hlim_eq : C1 * C2 * (((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ * 1 * 1) =
      Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        (((ℓ : ℝ) - 1) ^ ℓ * s ^ ℓ / zetaProdConst ℓ) := by
    rw [hC_eq]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hrpow1_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  have hrpow2_ne : saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  have hrpow_mul : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) = saddleT ℓ n (k n) ^ ℓ := by
    rw [← Real.rpow_add ht_pos, show (((ℓ : ℝ) + 1) / 2 + ((ℓ : ℝ) - 1) / 2) = (ℓ : ℝ) by ring,
      Real.rpow_natCast]
  have hsqrt1_ne : Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by positivity) hK_pos)).ne'
  have hsqrt2_ne : Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hℓ1_pos hK_pos)).ne'
  dsimp only [C1, C2]
  rw [← hrpow_mul]
  field_simp [hsqrt1_ne, hsqrt2_ne, hrpow1_ne, hrpow2_ne]

end Papers.arxiv_2506_06894
