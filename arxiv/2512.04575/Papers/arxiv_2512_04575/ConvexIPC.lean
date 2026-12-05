/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04575.Algorithms
public import Papers.arxiv_2512_04575.Preliminaries

/-!
# Convex Improved Prediction-Correction Algorithm (Algorithm 3)

This module formalizes the convex improved prediction-correction algorithm (`convex-IPC`,
Algorithm 3) on general real inner product spaces `[NormedAddCommGroup E]`
`[InnerProductSpace ℝ E]`, including its descent direction inequality, uniform positive lower bound
on the adaptive correction stepsize `alpha_k`, Fejér monotonicity, global convergence in proper
spaces, ergodic `O(1 / K)` gradient-norm-squared convergence rate, and exact alignment with the
constant-stepsize `ipcStep` family at prediction stepsize `h = 0.9 / L`.

## Main declarations

- `Papers.arxiv_2512_04575.IsConvexOptProblem`,
  `Papers.arxiv_2512_04575.isConvexOptProblem_def`,
  `Papers.arxiv_2512_04575.isConvexOptProblem_iff`: smooth convex optimization problem
  assumption.
- `Papers.arxiv_2512_04575.inner_sub_smul_grad_ge`,
  `Papers.arxiv_2512_04575.alg3_inner_sub_dir_ge_alphaNum`,
  `Papers.arxiv_2512_04575.alg3Kappa3_at_pos`,
  `Papers.arxiv_2512_04575.alg3_inner_sub_dir_ge_kappa3`: descent direction inner product
  inequalities for Algorithm 3.
- `Papers.arxiv_2512_04575.alg3AlphaMin`, `Papers.arxiv_2512_04575.alg3AlphaMin_def`,
  `Papers.arxiv_2512_04575.alg3AlphaMin_pos`,
  `Papers.arxiv_2512_04575.alg3_alphaAt_ge_alphaMin`: uniform positive lower bound on the
  correction stepsize `alpha_k`.
- `Papers.arxiv_2512_04575.alg3Kappa4`, `Papers.arxiv_2512_04575.alg3Kappa4_def`,
  `Papers.arxiv_2512_04575.alg3Kappa4_pos`, `Papers.arxiv_2512_04575.alg3_fejer_decrease`,
  `Papers.arxiv_2512_04575.alg3_isFejerMonotone`: squared-distance Fejér decrease and Fejér
  monotonicity of Algorithm 3.
- `Papers.arxiv_2512_04575.alg3Hmin`, `Papers.arxiv_2512_04575.alg3Hmin_def`,
  `Papers.arxiv_2512_04575.alg3Hmin_pos`, `Papers.arxiv_2512_04575.alg3_h_ge_hmin`,
  `Papers.arxiv_2512_04575.alg3HminPaper`, `Papers.arxiv_2512_04575.alg3HminPaper_def`,
  `Papers.arxiv_2512_04575.alg3HminPaper_pos`,
  `Papers.arxiv_2512_04575.alg3HminPaper_eq_alg3Hmin`,
  `Papers.arxiv_2512_04575.alg3_sum_grad_norm_sq_le`,
  `Papers.arxiv_2512_04575.alg3_tendsto_norm_grad_zero`,
  `Papers.arxiv_2512_04575.alg3_tendsto_grad_zero`,
  `Papers.arxiv_2512_04575.alg3_finite_termination`,
  `Papers.arxiv_2512_04575.alg3_tendsto_stationary`,
  `Papers.arxiv_2512_04575.alg3_ergodic_rate`,
  `Papers.arxiv_2512_04575.alg3_ergodic_rate_of_one_le`: line-search lower bounds, global
  convergence, finite termination, and ergodic convergence rates.
- `Papers.arxiv_2512_04575.alg3Dir_fixed_step_ne_zero`,
  `Papers.arxiv_2512_04575.alg3AlphaNum_fixed_step_eq`,
  `Papers.arxiv_2512_04575.alg3Alpha_fixed_step_eq_of_ne_zero`,
  `Papers.arxiv_2512_04575.alg3Alpha_fixed_step_eq`,
  `Papers.arxiv_2512_04575.alg3_fixed_step_margin_pos`,
  `Papers.arxiv_2512_04575.half_lt_alg3Alpha_fixed_step`,
  `Papers.arxiv_2512_04575.alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep`,
  `Papers.arxiv_2512_04575.alg3_fixed_step_zero_beta`,
  `Papers.arxiv_2512_04575.alg3_fixed_step_one_beta`,
  `Papers.arxiv_2512_04575.alg3_fixed_step_half_beta`: fixed stepsize `h = 0.9 / L` identity,
  `1 / 2 < alpha_k` bound, and exact correspondence with `ipcStep` at `beta in {0, 1, 1 / 2}`.

## Source correspondence

Anchored to `cas-sc-sample.tex`, Sections 3.2 and 3.3:

- `\label{as2}`: `IsConvexOptProblem`, `isConvexOptProblem_def`, `isConvexOptProblem_iff`.
- `\label{lem3-4}` (`\label{eqn3-8}`, `\label{eqn3-14}`, `\label{eqn3-36}`):
  `inner_sub_smul_grad_ge`, `alg3_inner_sub_dir_ge_alphaNum`, `alg3Kappa3_at_pos`,
  `alg3_inner_sub_dir_ge_kappa3`.
- `\label{lem3-5}`: `alg3AlphaMin`, `alg3AlphaMin_def`, `alg3AlphaMin_pos`,
  `alg3_alphaAt_ge_alphaMin`.
- `\label{prop3-2}`: `alg3Kappa4`, `alg3Kappa4_def`, `alg3Kappa4_pos`, `alg3_fejer_decrease`,
  `alg3_isFejerMonotone`.
- `\label{the3-4}`: `alg3_tendsto_norm_grad_zero`, `alg3_tendsto_grad_zero`,
  `alg3_finite_termination`, `alg3_tendsto_stationary`.
- `\label{the3-6}`: `alg3Hmin`, `alg3HminPaper`, `alg3_sum_grad_norm_sq_le`, `alg3_ergodic_rate`,
  `alg3_ergodic_rate_of_one_le`.
- Section 3.3 (`\label{eqn3-22}`, `\label{eqn3-223}`, relation of Algorithm 3 to `\label{eqn1-11}`):
  `alg3Dir_fixed_step_ne_zero`, `alg3AlphaNum_fixed_step_eq`,
  `alg3Alpha_fixed_step_eq_of_ne_zero`, `alg3Alpha_fixed_step_eq`, `alg3_fixed_step_margin_pos`,
  `half_lt_alg3Alpha_fixed_step`, `alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep`,
  `alg3_fixed_step_zero_beta`, `alg3_fixed_step_one_beta`, `alg3_fixed_step_half_beta`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04575

/-! ### Standing Assumption for Convex Optimization -/

section StandingAssumption

/-- Standing convexity and smoothness assumption for Algorithm 3: the stationary set of `g` is
nonempty, `f` is convex on `Set.univ`, and `(f, g)` has `L`-Lipschitz Fréchet gradient. -/
def IsConvexOptProblem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  (stationarySet g).Nonempty ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g

/-- Definitional formula for `IsConvexOptProblem`. -/
lemma isConvexOptProblem_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) :
    IsConvexOptProblem L f g =
      ((stationarySet g).Nonempty ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g) :=
  rfl

/-- Logical equivalence unfolding `IsConvexOptProblem`. -/
@[simp, grind =]
lemma isConvexOptProblem_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} :
    IsConvexOptProblem L f g ↔
      (stationarySet g).Nonempty ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g :=
  Iff.rfl

/-- Nonemptiness of `stationarySet g` from `IsConvexOptProblem`. -/
lemma IsConvexOptProblem.nonempty_stationarySet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsConvexOptProblem L f g) : (stationarySet g).Nonempty :=
  h.1

/-- Global convexity of `f` from `IsConvexOptProblem`. -/
lemma IsConvexOptProblem.convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsConvexOptProblem L f g) : ConvexOn ℝ Set.univ f :=
  h.2.1

/-- `L`-Lipschitz Fréchet gradient continuity from `IsConvexOptProblem`. -/
lemma IsConvexOptProblem.hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsConvexOptProblem L f g) : TauCeti.HasLipschitzGrad L f g :=
  h.2.2

end StandingAssumption

/-! ### Descent Direction Inner Product and Stepsize Lower Bounds -/

section DescentAndAlphaMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma alg3D_eq_alg3Dir (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3D g p x0 k = alg3Dir g p.beta (alg3H g p x0 k) (alg3X g p x0 k) := by
  rw [alg3D_eq, alg3Dir_def, alg3Z_eq, lineSearchZ_def]

private lemma alg3Kappa3_antitone_h {L β ν h₁ h₂ : ℝ} (hL : 0 ≤ L) (hβ1 : β ≤ 1)
    (hh : h₁ ≤ h₂) :
    alg3Kappa3 L β ν h₂ ≤ alg3Kappa3 L β ν h₁ := by
  rw [alg3Kappa3_def, alg3Kappa3_def]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hmul : L * h₁ / 4 ≤ L * h₂ / 4 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL) (by norm_num)
  nlinarith

/-- Coercive inner product inequality for a single gradient prediction step `z = x - h • g x`
under global convexity and `L`-Lipschitz gradient continuity (`0 < L`, `0 ≤ h`, `g xStar = 0`):
`(1 - L * h / 4) * ‖x - z‖ ^ 2 ≤ ⟪x - xStar, h • g x⟫_ℝ`. -/
theorem inner_sub_smul_grad_ge {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hxStar : g xStar = 0) (x : E) {h : ℝ} (hh : 0 ≤ h) :
    (1 - L * h / 4) * ‖x - (x - h • g x)‖ ^ 2 ≤ ⟪x - xStar, h • g x⟫_ℝ := by
  have hco := lem2_3_cocoercive_of_convex hL hf hsmooth x xStar
  rw [hxStar, sub_zero, real_inner_comm] at hco
  have hmul : (h / L) * ‖g x‖ ^ 2 ≤ ⟪x - xStar, h • g x⟫_ℝ := by
    rw [real_inner_smul_right]
    calc (h / L) * ‖g x‖ ^ 2 = h * ((1 / L) * ‖g x‖ ^ 2) := by ring
      _ ≤ h * ⟪x - xStar, g x⟫_ℝ := mul_le_mul_of_nonneg_left hco hh
  have hxz : ‖x - (x - h • g x)‖ ^ 2 = h ^ 2 * ‖g x‖ ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hh, mul_pow]
  have hsq : 0 ≤ (h / L) * (1 - L * h / 2) ^ 2 * ‖g x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hh hL.le) (sq_nonneg _)) (sq_nonneg _)
  have hid : (h / L) * (1 - L * h / 2) ^ 2 = h / L - (1 - L * h / 4) * h ^ 2 := by
    field_simp [hL.ne']
    ring
  rw [hid] at hsq
  have hcmp : (1 - L * h / 4) * (h ^ 2 * ‖g x‖ ^ 2) ≤ (h / L) * ‖g x‖ ^ 2 := by linarith
  rw [hxz]
  exact hcmp.trans hmul

/-- First descent inner product inequality for Algorithm 3:
`alg3AlphaNum g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k) ≤ ⟪x^k - xStar, d^k⟫_ℝ`. -/
theorem alg3_inner_sub_dir_ge_alphaNum {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    alg3AlphaNum g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k) ≤
      ⟪alg3X g p x0 k - xStar, alg3D g p x0 k⟫_ℝ := by
  set x := alg3X g p x0 k
  set h := alg3H g p x0 k
  set z := alg3Z g p x0 k
  have hz_eq : z = lineSearchZ g x h := by
    dsimp only [x, h, z]
    rw [alg3Z_eq, lineSearchZ_def]
  have hxStar0 : g xStar = 0 := (mem_stationarySet_iff).mp hxStar
  have hh_pos : 0 < h := alg3H_pos g p x0 k
  have hdir_split : alg3D g p x0 k = (1 - p.beta) • (h • g x) + p.beta • (h • g z) := by
    rw [alg3D_eq]
    change h • (g x - p.beta • (g x - g z)) = (1 - p.beta) • (h • g x) + p.beta • (h • g z)
    module
  have hinner_split :
      ⟪x - xStar, alg3D g p x0 k⟫_ℝ =
        (1 - p.beta) * ⟪x - xStar, h • g x⟫_ℝ + p.beta * ⟪x - xStar, h • g z⟫_ℝ := by
    simp only [hdir_split, inner_add_right, real_inner_smul_right]
  have hterm1 : (1 - p.L * h / 4) * ‖x - z‖ ^ 2 ≤ ⟪x - xStar, h • g x⟫_ℝ := by
    have hbase := inner_sub_smul_grad_ge p.L_pos hf hsmooth hxStar0 x hh_pos.le
    simpa only [z, alg3Z_eq] using hbase
  have hmono_z : 0 ≤ ⟪z - xStar, h • g z⟫_ℝ := by
    have hm := lem2_1_monotone hf hsmooth.hasFDerivAt z (Set.mem_univ z) xStar (Set.mem_univ xStar)
    rw [hxStar0, sub_zero, real_inner_comm] at hm
    rw [real_inner_smul_right]
    exact mul_nonneg hh_pos.le hm
  have hterm2 : ⟪x - z, h • g z⟫_ℝ ≤ ⟪x - xStar, h • g z⟫_ℝ := by
    have hadd : x - xStar = (z - xStar) + (x - z) := by abel
    rw [hadd, inner_add_left]
    linarith
  have hmul1 : (1 - p.beta) * ((1 - p.L * h / 4) * ‖x - z‖ ^ 2) ≤
      (1 - p.beta) * ⟪x - xStar, h • g x⟫_ℝ :=
    mul_le_mul_of_nonneg_left hterm1 (sub_nonneg.mpr p.beta_le_one)
  have hmul2 : p.beta * ⟪x - z, h • g z⟫_ℝ ≤ p.beta * ⟪x - xStar, h • g z⟫_ℝ :=
    mul_le_mul_of_nonneg_left hterm2 p.beta_nonneg
  rw [alg3AlphaNum_def, ← hz_eq]
  linarith

/-- Positivity of the coercive lower coefficient `alg3Kappa3` at every iteration of Algorithm 3. -/
theorem alg3Kappa3_at_pos (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    0 < alg3Kappa3 p.L p.beta p.nu (alg3H g p x0 k) :=
  alg3Kappa3_pos p.L_pos (alg3H_lt_four_div_L g p x0 k) p.beta_nonneg p.beta_le_one p.nu_lt_one

/-- Coercive inner product inequality for Algorithm 3:
`alg3Kappa3 p.L p.beta p.nu (alg3H g p x0 k) * ‖x^k - z^k‖ ^ 2 ≤ ⟪x^k - xStar, d^k⟫_ℝ`. -/
theorem alg3_inner_sub_dir_ge_kappa3 {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    alg3Kappa3 p.L p.beta p.nu (alg3H g p x0 k) * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 ≤
      ⟪alg3X g p x0 k - xStar, alg3D g p x0 k⟫_ℝ :=
  (alg3AlphaNumAt_ge hsmooth.lipschitz p x0 k).trans
    (alg3_inner_sub_dir_ge_alphaNum hf hsmooth x0 hxStar k)

/-- Uniform positive lower bound `alpha_min` on the adaptive correction stepsize `alpha_k` in
Algorithm 3. -/
noncomputable def alg3AlphaMin (p : Alg3Params) : ℝ :=
  alg3Kappa3 p.L p.beta p.nu p.overlineH / (2 + 2 * p.beta ^ 2 * p.nu ^ 2)

/-- Definitional formula for `alg3AlphaMin`. -/
lemma alg3AlphaMin_def (p : Alg3Params) :
    alg3AlphaMin p =
      alg3Kappa3 p.L p.beta p.nu p.overlineH / (2 + 2 * p.beta ^ 2 * p.nu ^ 2) :=
  rfl

/-- Strict positivity of `alg3AlphaMin p`. -/
theorem alg3AlphaMin_pos (p : Alg3Params) : 0 < alg3AlphaMin p := by
  rw [alg3AlphaMin_def]
  have hkappa : 0 < alg3Kappa3 p.L p.beta p.nu p.overlineH :=
    alg3Kappa3_pos p.L_pos p.overlineH_lt p.beta_nonneg p.beta_le_one p.nu_lt_one
  exact div_pos hkappa (by positivity)

/-- Uniform lower bound `alg3AlphaMin p ≤ alg3AlphaAt g p x0 k` at any non-stationary iterate
`g (alg3X g p x0 k) ≠ 0` when `g` is `p.L`-Lipschitz. -/
theorem alg3_alphaAt_ge_alphaMin {g : E → E} (p : Alg3Params)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ p.L * ‖u - v‖) (x0 : E) (k : ℕ)
    (hgx : g (alg3X g p x0 k) ≠ 0) :
    alg3AlphaMin p ≤ alg3AlphaAt g p x0 k := by
  set x := alg3X g p x0 k
  set h := alg3H g p x0 k
  set z := alg3Z g p x0 k
  set d := alg3D g p x0 k
  have hz_eq : z = lineSearchZ g x h := by
    dsimp only [x, h, z]
    rw [alg3Z_eq, lineSearchZ_def]
  have hh_pos : 0 < h := alg3H_pos g p x0 k
  have hxz_pos : 0 < ‖x - z‖ ^ 2 := by
    rw [alg3X_sub_alg3Z, norm_smul, Real.norm_of_nonneg hh_pos.le]
    exact sq_pos_of_pos (mul_pos hh_pos (norm_pos_iff.mpr hgx))
  have hd_ne : d ≠ 0 := alg3D_ne_zero hg p x0 k hgx
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hkappa_over_pos : 0 < alg3Kappa3 p.L p.beta p.nu p.overlineH :=
    alg3Kappa3_pos p.L_pos p.overlineH_lt p.beta_nonneg p.beta_le_one p.nu_lt_one
  have hkappa_le : alg3Kappa3 p.L p.beta p.nu p.overlineH ≤ alg3Kappa3 p.L p.beta p.nu h :=
    alg3Kappa3_antitone_h p.L_pos.le p.beta_le_one (alg3H_le_overlineH g p x0 k)
  have hnum_low :
      alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2 ≤ alg3AlphaNum g p.L p.beta h x :=
    (mul_le_mul_of_nonneg_right hkappa_le (sq_nonneg _)).trans (alg3AlphaNumAt_ge hg p x0 k)
  have hnum_nn : 0 ≤ alg3AlphaNum g p.L p.beta h x :=
    (mul_nonneg hkappa_over_pos.le (sq_nonneg _)).trans hnum_low
  have hden_upp : ‖d‖ ^ 2 ≤ (2 + 2 * p.beta ^ 2 * p.nu ^ 2) * ‖x - z‖ ^ 2 := by
    have hdir := norm_alg3Dir_sq_le p.beta_nonneg hh_pos.le (alg3Ratio_le hg p x0 k)
    rwa [← alg3D_eq_alg3Dir, ← hz_eq] at hdir
  have hc_pos : 0 < 2 + 2 * p.beta ^ 2 * p.nu ^ 2 := by positivity
  rw [alg3AlphaMin_def, alg3AlphaAt_eq]
  calc alg3Kappa3 p.L p.beta p.nu p.overlineH / (2 + 2 * p.beta ^ 2 * p.nu ^ 2)
      = (alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2) /
          ((2 + 2 * p.beta ^ 2 * p.nu ^ 2) * ‖x - z‖ ^ 2) :=
        (mul_div_mul_right _ _ hxz_pos.ne').symm
    _ ≤ alg3AlphaNum g p.L p.beta h x / ((2 + 2 * p.beta ^ 2 * p.nu ^ 2) * ‖x - z‖ ^ 2) :=
        div_le_div_of_nonneg_right hnum_low (mul_pos hc_pos hxz_pos).le
    _ ≤ alg3AlphaNum g p.L p.beta h x / ‖d‖ ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn hd_pos hden_upp

end DescentAndAlphaMin

/-! ### Fejér Monotonicity, Global Convergence, and Ergodic Convergence Rate -/

section FejerAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fejér descent coefficient `kappa_4` for Algorithm 3:
`p.eta * (2 - p.eta) * alg3AlphaMin p * alg3Kappa3 p.L p.beta p.nu p.overlineH`. -/
noncomputable def alg3Kappa4 (p : Alg3Params) : ℝ :=
  p.eta * (2 - p.eta) * alg3AlphaMin p * alg3Kappa3 p.L p.beta p.nu p.overlineH

/-- Definitional formula for `alg3Kappa4`. -/
lemma alg3Kappa4_def (p : Alg3Params) :
    alg3Kappa4 p =
      p.eta * (2 - p.eta) * alg3AlphaMin p * alg3Kappa3 p.L p.beta p.nu p.overlineH :=
  rfl

/-- Strict positivity of `alg3Kappa4 p`. -/
theorem alg3Kappa4_pos (p : Alg3Params) : 0 < alg3Kappa4 p := by
  rw [alg3Kappa4_def]
  have h2eta : 0 < 2 - p.eta := sub_pos.mpr p.eta_lt_two
  have hamin : 0 < alg3AlphaMin p := alg3AlphaMin_pos p
  have hkappa : 0 < alg3Kappa3 p.L p.beta p.nu p.overlineH :=
    alg3Kappa3_pos p.L_pos p.overlineH_lt p.beta_nonneg p.beta_le_one p.nu_lt_one
  exact mul_pos (mul_pos (mul_pos p.eta_pos h2eta) hamin) hkappa

/-- Squared-distance Fejér descent inequality for Algorithm 3 at every stationary point
`xStar ∈ stationarySet g`. Holds unconditionally without excluding `g (alg3X g p x0 k) = 0`. -/
theorem alg3_fejer_decrease {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (k : ℕ) :
    ‖alg3X g p x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖alg3X g p x0 k - xStar‖ ^ 2 - alg3Kappa4 p * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 := by
  by_cases hgx : g (alg3X g p x0 k) = 0
  · have hz_eq : alg3Z g p x0 k = alg3X g p x0 k := by
      rw [alg3Z_eq, hgx, smul_zero, sub_zero]
    have hd_eq : alg3D g p x0 k = 0 := by
      rw [alg3D_eq, hz_eq, hgx, sub_self, smul_zero, sub_zero, smul_zero]
    have hx_eq : alg3X g p x0 (k + 1) = alg3X g p x0 k := by
      rw [alg3X_succ, hd_eq, smul_zero, sub_zero]
    rw [hx_eq, hz_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
  · set x := alg3X g p x0 k
    set z := alg3Z g p x0 k
    set d := alg3D g p x0 k
    set α := alg3AlphaAt g p x0 k
    set h := alg3H g p x0 k
    have hd_ne : d ≠ 0 := alg3D_ne_zero hsmooth.lipschitz p x0 k hgx
    have hα_min : alg3AlphaMin p ≤ α :=
      alg3_alphaAt_ge_alphaMin p hsmooth.lipschitz x0 k hgx
    have hα_pos : 0 < α := (alg3AlphaMin_pos p).trans_le hα_min
    have hnum_sq : α ^ 2 * ‖d‖ ^ 2 = α * alg3AlphaNum g p.L p.beta h x := by
      calc α ^ 2 * ‖d‖ ^ 2 = α * (α * ‖d‖ ^ 2) := by ring
        _ = α * alg3AlphaNum g p.L p.beta h x := by rw [alg3AlphaAt_mul_norm_sq hd_ne]
    have hexpand :
        ‖alg3X g p x0 (k + 1) - xStar‖ ^ 2 =
          ‖x - xStar‖ ^ 2 - 2 * p.eta * α * ⟪x - xStar, d⟫_ℝ +
            p.eta ^ 2 * (α * alg3AlphaNum g p.L p.beta h x) := by
      rw [alg3X_succ, sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (mul_nonneg p.eta_pos.le hα_pos.le), mul_pow, ← hnum_sq]
      ring
    have hinner := alg3_inner_sub_dir_ge_alphaNum hf hsmooth x0 hxStar k
    have hquad :
        ‖alg3X g p x0 (k + 1) - xStar‖ ^ 2 ≤
          ‖x - xStar‖ ^ 2 - p.eta * (2 - p.eta) * α * alg3AlphaNum g p.L p.beta h x := by
      have hmul :
          2 * p.eta * α * alg3AlphaNum g p.L p.beta h x ≤
            2 * p.eta * α * ⟪x - xStar, d⟫_ℝ :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg (mul_nonneg (by norm_num) p.eta_pos.le)
          hα_pos.le)
      linarith
    have hkappa_over_pos : 0 < alg3Kappa3 p.L p.beta p.nu p.overlineH :=
      alg3Kappa3_pos p.L_pos p.overlineH_lt p.beta_nonneg p.beta_le_one p.nu_lt_one
    have hkappa_le : alg3Kappa3 p.L p.beta p.nu p.overlineH ≤ alg3Kappa3 p.L p.beta p.nu h :=
      alg3Kappa3_antitone_h p.L_pos.le p.beta_le_one (alg3H_le_overlineH g p x0 k)
    have hnum_low :
        alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2 ≤ alg3AlphaNum g p.L p.beta h x :=
      (mul_le_mul_of_nonneg_right hkappa_le (sq_nonneg _)).trans
        (alg3AlphaNumAt_ge hsmooth.lipschitz p x0 k)
    have heta2_pos : 0 < p.eta * (2 - p.eta) := mul_pos p.eta_pos (sub_pos.mpr p.eta_lt_two)
    have hprod_low :
        alg3Kappa4 p * ‖x - z‖ ^ 2 ≤
          p.eta * (2 - p.eta) * α * alg3AlphaNum g p.L p.beta h x := by
      rw [alg3Kappa4_def]
      have h1 : alg3AlphaMin p * (alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2) ≤
          α * alg3AlphaNum g p.L p.beta h x :=
        mul_le_mul hα_min hnum_low (mul_nonneg hkappa_over_pos.le (sq_nonneg _)) hα_pos.le
      calc p.eta * (2 - p.eta) * alg3AlphaMin p *
              alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2
          = p.eta * (2 - p.eta) * (alg3AlphaMin p *
              (alg3Kappa3 p.L p.beta p.nu p.overlineH * ‖x - z‖ ^ 2)) := by ring
        _ ≤ p.eta * (2 - p.eta) * (α * alg3AlphaNum g p.L p.beta h x) :=
            mul_le_mul_of_nonneg_left h1 heta2_pos.le
        _ = p.eta * (2 - p.eta) * α * alg3AlphaNum g p.L p.beta h x := by ring
    linarith

/-- Fejér monotonicity of Algorithm 3 iterates with respect to `stationarySet g`. -/
theorem alg3_isFejerMonotone {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g) (x0 : E) :
    Metric.IsFejerMonotone (stationarySet g) (alg3X g p x0) := by
  rw [Metric.isFejerMonotone_iff]
  intro xStar hxStar k
  have hdec := alg3_fejer_decrease hf hsmooth x0 hxStar k
  have hdrop : 0 ≤ alg3Kappa4 p * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 :=
    mul_nonneg (alg3Kappa4_pos p).le (sq_nonneg _)
  have hsq : ‖alg3X g p x0 (k + 1) - xStar‖ ^ 2 ≤ ‖alg3X g p x0 k - xStar‖ ^ 2 := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Sharp unconditional positive lower bound `h_min` on the accepted line-search stepsizes
`alg3H g p x0 k` for any `p.L`-Lipschitz gradient field. -/
noncomputable def alg3Hmin (p : Alg3Params) : ℝ :=
  min p.underlineH (min (p.nu * p.theta / p.L) (p.nu * p.theta / (p.overlineH * p.L ^ 2)))

/-- Definitional formula for `alg3Hmin`. -/
lemma alg3Hmin_def (p : Alg3Params) :
    alg3Hmin p =
      min p.underlineH (min (p.nu * p.theta / p.L) (p.nu * p.theta / (p.overlineH * p.L ^ 2))) :=
  rfl

/-- Strict positivity of `alg3Hmin p`. -/
theorem alg3Hmin_pos (p : Alg3Params) : 0 < alg3Hmin p := by
  rw [alg3Hmin_def]
  exact lt_min p.underlineH_pos
    (lt_min (div_pos (mul_pos p.nu_pos p.theta_pos) p.L_pos)
      (div_pos (mul_pos p.nu_pos p.theta_pos)
        (mul_pos p.overlineH_pos (sq_pos_of_pos p.L_pos))))

/-- Uniform lower bound `alg3Hmin p ≤ alg3H g p x0 k` when `g` is `p.L`-Lipschitz. -/
theorem alg3_h_ge_hmin {g : E → E} (p : Alg3Params)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ p.L * ‖u - v‖) (x0 : E) (k : ℕ) :
    alg3Hmin p ≤ alg3H g p x0 k :=
  alg3H_ge_min p hg x0 k

/-- Simplified positive lower bound `min underlineH (nu * theta / (overlineH * L ^ 2))`
agreeing with `alg3Hmin p` when `1 ≤ p.overlineH * p.L`. -/
noncomputable def alg3HminPaper (p : Alg3Params) : ℝ :=
  min p.underlineH (p.nu * p.theta / (p.overlineH * p.L ^ 2))

/-- Definitional formula for `alg3HminPaper`. -/
lemma alg3HminPaper_def (p : Alg3Params) :
    alg3HminPaper p = min p.underlineH (p.nu * p.theta / (p.overlineH * p.L ^ 2)) :=
  rfl

/-- Strict positivity of `alg3HminPaper p`. -/
theorem alg3HminPaper_pos (p : Alg3Params) : 0 < alg3HminPaper p := by
  rw [alg3HminPaper_def]
  exact lt_min p.underlineH_pos
    (div_pos (mul_pos p.nu_pos p.theta_pos)
      (mul_pos p.overlineH_pos (sq_pos_of_pos p.L_pos)))

/-- Identification `alg3HminPaper p = alg3Hmin p` under `1 ≤ p.overlineH * p.L`. -/
theorem alg3HminPaper_eq_alg3Hmin (p : Alg3Params) (h1oL : 1 ≤ p.overlineH * p.L) :
    alg3HminPaper p = alg3Hmin p := by
  have hle : p.nu * p.theta / (p.overlineH * p.L ^ 2) ≤ p.nu * p.theta / p.L := by
    have hL2 : p.L ≤ p.overlineH * p.L ^ 2 := by nlinarith [p.L_pos]
    exact div_le_div_of_nonneg_left (mul_nonneg p.nu_pos.le p.theta_pos.le) p.L_pos hL2
  rw [alg3HminPaper_def, alg3Hmin_def, min_eq_right hle]

/-- Partial-sum bound on squared gradient norms along Algorithm 3 without completeness or
properness assumptions. -/
theorem alg3_sum_grad_norm_sq_le {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) (K : ℕ) :
    ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / (alg3Kappa4 p * (alg3Hmin p) ^ 2) := by
  have htel := MonotoneEquation.sum_le_norm_sub_sq_sub_of_fejer_decrease
    (fun k ↦ alg3_fejer_decrease hf hsmooth x0 hxStar k) K
  rw [alg3X_zero] at htel
  have hstep_pos : 0 < alg3Kappa4 p * (alg3Hmin p) ^ 2 :=
    mul_pos (alg3Kappa4_pos p) (sq_pos_of_pos (alg3Hmin_pos p))
  have hterm : ∀ k ∈ Finset.range K,
      alg3Kappa4 p * (alg3Hmin p) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 ≤
        alg3Kappa4 p * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 := fun k _ ↦ by
    have hh_ge : alg3Hmin p ≤ alg3H g p x0 k := alg3_h_ge_hmin p hsmooth.lipschitz x0 k
    have hh_sq : (alg3Hmin p) ^ 2 ≤ (alg3H g p x0 k) ^ 2 :=
      pow_le_pow_left₀ (alg3Hmin_pos p).le hh_ge 2
    have hxz : ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 =
        (alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 := by
      rw [alg3X_sub_alg3Z, norm_smul, Real.norm_of_nonneg (alg3H_pos g p x0 k).le, mul_pow]
    rw [hxz]
    calc alg3Kappa4 p * (alg3Hmin p) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2
        ≤ alg3Kappa4 p * (alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 := by
          gcongr
          exact (alg3Kappa4_pos p).le
      _ = alg3Kappa4 p * ((alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2) := by ring
  have hsum_le :
      alg3Kappa4 p * (alg3Hmin p) ^ 2 * ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2 ≤
        ‖x0 - xStar‖ ^ 2 := by
    calc alg3Kappa4 p * (alg3Hmin p) ^ 2 * ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2
        = ∑ k ∈ Finset.range K, alg3Kappa4 p * (alg3Hmin p) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range K, alg3Kappa4 p * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ‖x0 - xStar‖ ^ 2 - ‖alg3X g p x0 K - xStar‖ ^ 2 := htel
      _ ≤ ‖x0 - xStar‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  exact (le_div_iff₀' hstep_pos).mpr hsum_le

/-- Vanishing of the gradient norms `‖g (alg3X g p x0 k)‖ → 0` for Algorithm 3 without assuming
`ProperSpace E`. -/
theorem alg3_tendsto_norm_grad_zero {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    Tendsto (fun k ↦ ‖g (alg3X g p x0 k)‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hfejer := MonotoneEquation.tendsto_zero_of_fejer_decrease
    (fun k ↦ mul_nonneg (alg3Kappa4_pos p).le (sq_nonneg ‖alg3X g p x0 k - alg3Z g p x0 k‖))
    (fun k ↦ alg3_fejer_decrease hf hsmooth x0 hxStar k)
  have hstep_pos : 0 < alg3Kappa4 p * (alg3Hmin p) ^ 2 :=
    mul_pos (alg3Kappa4_pos p) (sq_pos_of_pos (alg3Hmin_pos p))
  have hsq_tend : Tendsto (fun k ↦ ‖g (alg3X g p x0 k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hfejer.div_const (alg3Kappa4 p * (alg3Hmin p) ^ 2))
    have hh_sq : (alg3Hmin p) ^ 2 ≤ (alg3H g p x0 k) ^ 2 :=
      pow_le_pow_left₀ (alg3Hmin_pos p).le (alg3_h_ge_hmin p hsmooth.lipschitz x0 k) 2
    have hxz : ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 =
        (alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 := by
      rw [alg3X_sub_alg3Z, norm_smul, Real.norm_of_nonneg (alg3H_pos g p x0 k).le, mul_pow]
    rw [le_div_iff₀' hstep_pos, hxz]
    calc alg3Kappa4 p * (alg3Hmin p) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2
        ≤ alg3Kappa4 p * (alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2 := by
          gcongr
          exact (alg3Kappa4_pos p).le
      _ = alg3Kappa4 p * ((alg3H g p x0 k) ^ 2 * ‖g (alg3X g p x0 k)‖ ^ 2) := by ring
  simpa only [Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0 |>.comp hsq_tend).congr fun k ↦
      Real.sqrt_sq (norm_nonneg _)

/-- Vanishing of the gradients `g (alg3X g p x0 k) → 0` for Algorithm 3 without assuming
`ProperSpace E`. -/
theorem alg3_tendsto_grad_zero {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    Tendsto (fun k ↦ g (alg3X g p x0 k)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (alg3_tendsto_norm_grad_zero hf hsmooth hne x0)

/-- Finite termination of Algorithm 3 for every tolerance `0 < ε` without assuming
`ProperSpace E`. -/
theorem alg3_finite_termination {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    ∀ {ε : ℝ}, 0 < ε → ∃ k, alg3StoppedAt g p x0 ε k :=
  fun hε ↦ exists_alg3StoppedAt_of_tendsto (alg3_tendsto_norm_grad_zero hf hsmooth hne x0) hε

/-- Global convergence of Algorithm 3 iterates to a stationary point in `stationarySet g` on
proper real inner product spaces. -/
theorem alg3_tendsto_stationary [ProperSpace E] {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (hne : (stationarySet g).Nonempty) (x0 : E) :
    ∃ xStar ∈ stationarySet g, Tendsto (alg3X g p x0) atTop (𝓝 xStar) := by
  simp_rw [stationarySet_eq_zeroSet] at hne ⊢
  refine MonotoneEquation.exists_mem_zeroSet_tendsto_of_isFejerMonotone hsmooth.continuous_grad
    ?_ hne ?_
  · rw [← stationarySet_eq_zeroSet]
    exact alg3_isFejerMonotone hf hsmooth x0
  · rintro ⟨ε, hε, N, hN⟩
    have hzero := alg3_tendsto_norm_grad_zero hf hsmooth
      (by rwa [stationarySet_eq_zeroSet]) x0
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hzero.eventually (Iio_mem_nhds hε))
    have hlt := hM (max N M) (le_max_right N M)
    have hge := hN (max N M) (le_max_left N M)
    linarith

/-- Ergodic `O(1 / K)` convergence rate of Algorithm 3 for squared gradient norms (`0 < K`). -/
theorem alg3_ergodic_rate {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg3Kappa4 p * (alg3Hmin p) ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum := alg3_sum_grad_norm_sq_le hf hsmooth x0 hxStar K
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2
      ≤ (1 / (K : ℝ)) * (‖x0 - xStar‖ ^ 2 / (alg3Kappa4 p * (alg3Hmin p) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hK_pos.le)
    _ = ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg3Kappa4 p * (alg3Hmin p) ^ 2) := by ring

/-- Ergodic convergence rate of Algorithm 3 in terms of `alg3HminPaper` when
`1 ≤ p.overlineH * p.L` and `0 < K`. -/
theorem alg3_ergodic_rate_of_one_le {f : E → ℝ} {g : E → E} {p : Alg3Params}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad p.L f g)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ stationarySet g)
    (h1oL : 1 ≤ p.overlineH * p.L) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (alg3X g p x0 k)‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / ((K : ℝ) * alg3Kappa4 p * (alg3HminPaper p) ^ 2) := by
  rw [alg3HminPaper_eq_alg3Hmin p h1oL]
  exact alg3_ergodic_rate hf hsmooth x0 hxStar hK

end FejerAndConvergence

/-! ### Fixed Stepsize `h = 0.9 / L` and Correspondence with `ipcStep` -/

section FixedStepCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonvanishing of the correction direction `alg3Dir g β ((9 / 10 : ℝ) / L) x` for any
`L`-Lipschitz gradient field (`0 < L`), `0 ≤ β ≤ 1`, and non-stationary point `g x ≠ 0`. -/
theorem alg3Dir_fixed_step_ne_zero {L β : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : E} (hgx : g x ≠ 0) :
    alg3Dir g β ((9 / 10 : ℝ) / L) x ≠ 0 := by
  have hh_pos : 0 < (9 / 10 : ℝ) / L := div_pos (by norm_num) hL
  have hrat : lineSearchRatio g x ((9 / 10 : ℝ) / L) ≤ 9 / 10 := by
    have hmul := lineSearchRatio_le_mul_of_lipschitz hL.le hg x hh_pos.le
    calc lineSearchRatio g x ((9 / 10 : ℝ) / L) ≤ ((9 / 10 : ℝ) / L) * L := hmul
      _ = 9 / 10 := div_mul_cancel₀ _ hL.ne'
  exact alg3Dir_ne_zero hβ0 hβ1 hh_pos (by norm_num : (9 / 10 : ℝ) < 1) hgx hrat

/-- Exact numerator identity for `alg3AlphaNum` at fixed prediction stepsize `h = (9 / 10) / L`. -/
theorem alg3AlphaNum_fixed_step_eq {L β : ℝ} (hL : 0 < L) (g : E → E) (x : E) :
    let z := lineSearchZ g x ((9 / 10 : ℝ) / L)
    alg3AlphaNum g L β ((9 / 10 : ℝ) / L) x =
      (1 / 2 : ℝ) *
        (‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2 +
          (((11 / 10 + (9 / 10) * β) / 2) * ‖x - z‖ ^ 2 -
            (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2)) := by
  intro z
  have hL0 : L ≠ 0 := hL.ne'
  set h : ℝ := (9 / 10 : ℝ) / L
  have hz_sub : x - z = h • g x := by simp only [z, h, lineSearchZ_def, sub_sub_cancel]
  have hgz : h • g z = (x - z) - h • (g x - g z) := by
    rw [hz_sub]
    module
  have hnum_expand :
      alg3AlphaNum g L β h x =
        ((1 - β) * (1 - L * h / 4) + β) * ‖x - z‖ ^ 2 -
          (β * h) * ⟪x - z, g x - g z⟫_ℝ := by
    rw [alg3AlphaNum_def]
    change (1 - β) * (1 - L * h / 4) * ‖x - z‖ ^ 2 + β * ⟪x - z, h • g z⟫_ℝ = _
    rw [hgz, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    ring
  have hdir_sq :
      ‖alg3Dir g β h x‖ ^ 2 =
        ‖x - z‖ ^ 2 - 2 * (β * h) * ⟪x - z, g x - g z⟫_ℝ +
          (β * h) ^ 2 * ‖g x - g z‖ ^ 2 := by
    rw [alg3Dir_eq_sub]
    change ‖(x - z) - (β * h) • (g x - g z)‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnum_expand, hdir_sq]
  have hc1 : (1 - β) * (1 - L * h / 4) + β = (1 / 2 : ℝ) * (1 + (11 / 10 + (9 / 10) * β) / 2) := by
    dsimp only [h]
    field_simp [hL0]
    ring
  have hc2 : (β * h) ^ 2 = (81 / 100 : ℝ) / L ^ 2 * β ^ 2 := by
    dsimp only [h]
    field_simp [hL0]
    ring
  rw [hc1, hc2]
  ring

/-- Exact fixed-stepsize formula for `alg3Alpha g L β ((9 / 10 : ℝ) / L) x` whenever
`alg3Dir g β ((9 / 10 : ℝ) / L) x ≠ 0`. -/
theorem alg3Alpha_fixed_step_eq_of_ne_zero {L β : ℝ} (hL : 0 < L) {g : E → E} {x : E}
    (hd : alg3Dir g β ((9 / 10 : ℝ) / L) x ≠ 0) :
    let z := lineSearchZ g x ((9 / 10 : ℝ) / L)
    alg3Alpha g L β ((9 / 10 : ℝ) / L) x =
      (1 / 2 : ℝ) *
        (1 +
          (((11 / 10 + (9 / 10) * β) / 2) * ‖x - z‖ ^ 2 -
            (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2) /
          ‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2) := by
  intro z
  have hd_sq : ‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  rw [alg3Alpha_eq_div_norm_sq, alg3AlphaNum_fixed_step_eq hL g x, mul_div_assoc, add_div,
    div_self hd_sq]

/-- Exact fixed-stepsize identity for `alg3Alpha` at `h = (9 / 10 : ℝ) / L` when `g` is
`L`-Lipschitz, `0 ≤ β ≤ 1`, and `g x ≠ 0`. -/
theorem alg3Alpha_fixed_step_eq {L β : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : E} (hgx : g x ≠ 0) :
    let z := lineSearchZ g x ((9 / 10 : ℝ) / L)
    alg3Alpha g L β ((9 / 10 : ℝ) / L) x =
      (1 / 2 : ℝ) *
        (1 +
          (((11 / 10 + (9 / 10) * β) / 2) * ‖x - z‖ ^ 2 -
            (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2) /
          ‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2) :=
  alg3Alpha_fixed_step_eq_of_ne_zero hL (alg3Dir_fixed_step_ne_zero hL hg hβ0 hβ1 hgx)

/-- Strict positivity of the fixed-stepsize margin `(11 / 10 + (9 / 10) * β) / 2 - (81 / 100) * β^2`
throughout the entire interval `β ∈ [0, 1]`. -/
theorem alg3_fixed_step_margin_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 < (11 / 10 + (9 / 10) * β) / 2 - (81 / 100 : ℝ) * β ^ 2 := by
  nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr hβ1)]

/-- Strict lower bound `1 / 2 < alg3Alpha g L β ((9 / 10 : ℝ) / L) x` at fixed prediction
stepsize `h = (9 / 10) / L` for any `L`-Lipschitz gradient field (`0 < L`), `0 ≤ β ≤ 1`, and
`g x ≠ 0`. -/
theorem half_lt_alg3Alpha_fixed_step {L β : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : E} (hgx : g x ≠ 0) :
    1 / 2 < alg3Alpha g L β ((9 / 10 : ℝ) / L) x := by
  set z := lineSearchZ g x ((9 / 10 : ℝ) / L)
  have hd_ne : alg3Dir g β ((9 / 10 : ℝ) / L) x ≠ 0 :=
    alg3Dir_fixed_step_ne_zero hL hg hβ0 hβ1 hgx
  have hd_sq_pos : 0 < ‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hh_pos : 0 < (9 / 10 : ℝ) / L := div_pos (by norm_num) hL
  have hxz_pos : 0 < ‖x - z‖ ^ 2 := by
    have hxz : x - z = ((9 / 10 : ℝ) / L) • g x := by
      simp only [z, lineSearchZ_def, sub_sub_cancel]
    rw [hxz, norm_smul, Real.norm_of_nonneg hh_pos.le]
    exact sq_pos_of_pos (mul_pos hh_pos (norm_pos_iff.mpr hgx))
  have hlip_sq : ‖g x - g z‖ ^ 2 ≤ L ^ 2 * ‖x - z‖ ^ 2 := by
    have h1 : ‖g x - g z‖ ≤ L * ‖x - z‖ := hg x z
    calc ‖g x - g z‖ ^ 2 ≤ (L * ‖x - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = L ^ 2 * ‖x - z‖ ^ 2 := by ring
  have htail_le :
      (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2 ≤
        (81 / 100 : ℝ) * β ^ 2 * ‖x - z‖ ^ 2 := by
    have hcoeff_nn : 0 ≤ (81 / 100 : ℝ) / L ^ 2 * β ^ 2 := by positivity
    calc (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2
        ≤ (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * (L ^ 2 * ‖x - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlip_sq hcoeff_nn
      _ = (81 / 100 : ℝ) * β ^ 2 * ‖x - z‖ ^ 2 := by
          field_simp [hL.ne']
  have hmargin_pos :
      0 < ((11 / 10 + (9 / 10) * β) / 2 - (81 / 100 : ℝ) * β ^ 2) * ‖x - z‖ ^ 2 :=
    mul_pos (alg3_fixed_step_margin_pos hβ0 hβ1) hxz_pos
  have hnum_pos :
      0 < ((11 / 10 + (9 / 10) * β) / 2) * ‖x - z‖ ^ 2 -
        (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2 := by
    linarith
  have hdiv_pos :
      0 < (((11 / 10 + (9 / 10) * β) / 2) * ‖x - z‖ ^ 2 -
        (81 / 100 : ℝ) / L ^ 2 * β ^ 2 * ‖g x - g z‖ ^ 2) /
        ‖alg3Dir g β ((9 / 10 : ℝ) / L) x‖ ^ 2 :=
    div_pos hnum_pos hd_sq_pos
  rw [alg3Alpha_fixed_step_eq hL hg hβ0 hβ1 hgx]
  linarith

/-- At fixed stepsize `h = (9 / 10) / L`, choosing `η := α⁻¹` gives `η ∈ Set.Ioo 0 2`,
`η * α = 1`, and reduces `scaledIpcStep` to `ipcStep ((9 / 10 : ℝ) / L) β g x`. -/
theorem alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep {L β : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : E} (hgx : g x ≠ 0) :
    let α := alg3Alpha g L β ((9 / 10 : ℝ) / L) x
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧ η * α = 1 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / L) β g x = ipcStep ((9 / 10 : ℝ) / L) β g x := by
  intro α η
  have hα_half : 1 / 2 < α := half_lt_alg3Alpha_fixed_step hL hg hβ0 hβ1 hgx
  have hα_pos : 0 < α := lt_trans (by norm_num) hα_half
  have hη_pos : 0 < η := inv_pos.mpr hα_pos
  have hη_lt : η < 2 := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ hα_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hα_half
  have hηα : η * α = 1 := inv_mul_cancel₀ hα_pos.ne'
  refine ⟨⟨hη_pos, hη_lt⟩, hηα, ?_⟩
  rw [scaledIpcStep_def, ipcStep_def, hηα, one_mul]

/-- Gradient-descent specialization (`β = 0`) of the fixed-stepsize equivalence with `ipcStep`. -/
theorem alg3_fixed_step_zero_beta {L : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) {x : E} (hgx : g x ≠ 0) :
    let α := alg3Alpha g L 0 ((9 / 10 : ℝ) / L) x
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / L) 0 g x = x - ((9 / 10 : ℝ) / L) • g x := by
  have h := alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep hL hg le_rfl zero_le_one hgx
  refine ⟨h.1, ?_⟩
  simpa only [ipcStep_zero_beta] using h.2.2

/-- Extragradient specialization (`β = 1`) of the fixed-stepsize equivalence with `ipcStep`. -/
theorem alg3_fixed_step_one_beta {L : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) {x : E} (hgx : g x ≠ 0) :
    let α := alg3Alpha g L 1 ((9 / 10 : ℝ) / L) x
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / L) 1 g x =
        x - ((9 / 10 : ℝ) / L) • g (x - ((9 / 10 : ℝ) / L) • g x) := by
  have h := alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep hL hg zero_le_one le_rfl hgx
  refine ⟨h.1, ?_⟩
  simpa only [ipcStep_one_beta] using h.2.2

/-- Trapezoidal predictor-corrector specialization (`β = 1 / 2`) of the fixed-stepsize equivalence
with `ipcStep`. -/
theorem alg3_fixed_step_half_beta {L : ℝ} (hL : 0 < L) {g : E → E}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) {x : E} (hgx : g x ≠ 0) :
    let α := alg3Alpha g L (1 / 2) ((9 / 10 : ℝ) / L) x
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / L) (1 / 2) g x =
        x - (((9 / 10 : ℝ) / L) / 2) • (g x + g (x - ((9 / 10 : ℝ) / L) • g x)) := by
  have h := alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep (β := 1 / 2) hL hg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hgx
  refine ⟨h.1, ?_⟩
  simpa only [ipcStep_half_beta] using h.2.2

end FixedStepCorrespondence

end Papers.arxiv_2512_04575
