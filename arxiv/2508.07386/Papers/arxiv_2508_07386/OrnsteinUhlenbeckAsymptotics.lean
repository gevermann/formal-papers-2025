/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.BrownianLaplaceBridge
public import Papers.arxiv_2508_07386.OrnsteinUhlenbeck
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Analysis.SpecialFunctions.Mehler
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Ornstein--Uhlenbeck Splitting Asymptotics, Mehler Bridge, and Positivity

Asymptotics, probabilistic representation, strict positivity, small-domain concentration, and
Figure 2 witness for Section 3.2 (`\label{ss:ou}`, lines 337--363) of Sezik, Knight, Alston,
Roberts, Bertrand, Pruessner, and Cocconi, *Conditional splitting probabilities for hidden-state
inference in drift-diffusive processes* (arXiv:2508.07386), under standard Lean axioms:

1. **Asymptotic steady-state factorizations (`\label{eq:decoupled_factorisation}`, `main.tex:348`,
   Fig. 2)**: vanishing-diffusivity (`D → 0⁺`) and large-domain (`L → ∞`) limits of `ouJointSplit`
   and `ouCondSplitPointwise`, plus stationary-prior collapse (`condSplitPrior`).
2. **Probabilistic Mehler--Laplace bridge, strict positivity & small-domain concentration
   (`L → 0⁺`, `main.tex:348`, Fig. 2)**: exact Mehler spectral expansion of the OU transition
   density (`hasSum_ouTransitionDensity`), expectation identity
   `ouJointSplit_eq_expectation_ouTransitionPDF`, unconditional strict positivity of
   `ouJointSplit` and `ouCondSplitPointwise` on `(-L / 2, L / 2)`, and small-length Dirac
   concentration (`L → 0⁺`) away from and around the initial state `y`.
3. **Figure 2 non-vacuity witness**: `(D = 1, D_Y = 1, μ = 1, x = 0, y = 1, L = 1)`.

## Main declarations

* `Papers.«arxiv-2508.07386».tendsto_ouJointSplit_zero_diffusivity`,
  `Papers.«arxiv-2508.07386».tendsto_ouCondSplitPointwise_zero_diffusivity`,
  `Papers.«arxiv-2508.07386».tendsto_ouJointSplit_large_length`,
  `Papers.«arxiv-2508.07386».tendsto_ouCondSplitPointwise_large_length`,
  `Papers.«arxiv-2508.07386».tendsto_ouCondSplitPointwise_center_large_length`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ouJointSplit_of_ae_Icc`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ouJointSplit_dirac`.
* `Papers.«arxiv-2508.07386».hasSum_ouTransitionDensity`,
  `Papers.«arxiv-2508.07386».ouJointSplit_eq_expectation_ouTransitionPDF`,
  `Papers.«arxiv-2508.07386».ouJointSplit_pos`,
  `Papers.«arxiv-2508.07386».ouCondSplitPointwise_pos`,
  `Papers.«arxiv-2508.07386».tendsto_ouCondSplitPointwise_small_length_ne`,
  `Papers.«arxiv-2508.07386».tendsto_setIntegral_ouCondSplitPointwise_small_length`,
  `Papers.«arxiv-2508.07386».tendsto_ouCondSplitPointwise_center_small_length_ne`,
  `Papers.«arxiv-2508.07386».tendsto_setIntegral_ouCondSplitPointwise_center_small_length`.
* `Papers.«arxiv-2508.07386».exists_ou_splitting_witness`.

## Source correspondence

* `main.tex` (`\label{ss:ou}`, lines 337--363;
  `\label{eq:decoupled_factorisation}`):
  * Vanishing-diffusivity (`D → 0⁺`), large-domain (`L → ∞`), and stationary-prior limits
    (lines 278--279, 348, 354--361): `tendsto_ouJointSplit_zero_diffusivity`,
    `tendsto_ouCondSplitPointwise_zero_diffusivity`, `tendsto_ouJointSplit_large_length`,
    `tendsto_ouCondSplitPointwise_large_length`,
    `tendsto_ouCondSplitPointwise_center_large_length`,
    `condSplitPrior_ouJointSplit_of_ae_Icc`, `condSplitPrior_ouJointSplit_dirac`.
  * Mehler--Laplace bridge, strict positivity, and small-domain concentration (`L → 0⁺`,
    line 348, Fig. 2): `hasSum_ouTransitionDensity`,
    `ouJointSplit_eq_expectation_ouTransitionPDF`, `ouJointSplit_pos`, `ouCondSplitPointwise_pos`,
    `tendsto_ouCondSplitPointwise_small_length_ne`,
    `tendsto_setIntegral_ouCondSplitPointwise_small_length`,
    `tendsto_ouCondSplitPointwise_center_small_length_ne`,
    `tendsto_setIntegral_ouCondSplitPointwise_center_small_length`.
  * Figure 2 parameter witness (lines 356--360): `exists_ou_splitting_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 4. Asymptotic Factorizations (`D → 0⁺`, `L → ∞`) and Stationary-Prior Collapse -/

section AsymptoticsAndPrior

/-- Vanishing-diffusivity factorization (`\label{eq:decoupled_factorisation}`): as `D → 0⁺` for
`x ∈ (-L / 2, L / 2)`, `ouJointSplit` converges to the product of the stationary OU Gaussian
density and the Brownian marginal splitting probability. -/
theorem tendsto_ouJointSplit_zero_diffusivity {L D_Y mu : ℝ} (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : ℝ) :
    Tendsto (fun D ↦ ouJointSplit D L D_Y mu s y_exit x y) (𝓝[>] 0)
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
        ((L / 2 + s.sign * x) / L))) := by
  have hδ : 0 < L / 2 - s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  let C : ℝ := Real.exp ((y ^ 2 - y_exit ^ 2) / (4 * ouLengthScale D_Y mu ^ 2)) /
    (ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi))
  let bound : ℕ → ℝ := fun n ↦
    C * (((n : ℝ) + 2) ^ 2 *
      Real.exp (-(Real.sqrt mu * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ)))
  have hbound_sum : Summable bound :=
    (summable_sq_add_two_mul_exp_neg_mul_sqrt (mul_pos (Real.sqrt_pos.mpr hmu) hδ)).mul_left C
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
      ((L / 2 + s.sign * x) / L) else 0
  have hg_sum : ∑' n : ℕ, g n = gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
      ((L / 2 + s.sign * x) / L) := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [g, hn])]; simp [g]
  rw [← hg_sum]; simp_rw [ouJointSplit_apply]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      simp only [g, ↓reduceIte, ouEigval_zero, decoupledDirichletMode_zero, ouRightEig_zero,
        mul_one, ouLeftEig_zero_eq_gaussianPDFReal hDY hmu]
      exact tendsto_const_nhds
    | succ m =>
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hlam_pos : 0 < ouEigval mu (m + 1) := ouEigval_pos hmu (Nat.succ_pos m)
      have ha_top : Tendsto (fun D : ℝ ↦ Real.sqrt (ouEigval mu (m + 1) / D)) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv, Function.comp_def] using
          Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hlam_pos)
      have hexp0 : Tendsto (fun D : ℝ ↦
          Real.exp (-Real.sqrt (ouEigval mu (m + 1) / D) * (L / 2 - s.sign * x)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_mul, Function.comp_def] using Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (ha_top.atTop_mul_const hδ))
      have hmode0 : Tendsto (fun D : ℝ ↦ decoupledDirichletMode D L (ouEigval mu (m + 1)) s x)
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
          (eventually_nhdsWithin_of_forall fun D hD ↦
            (decoupledDirichletMode_mem_Icc (mem_Ioi.mp hD) hL _ s ⟨hx.1.le, hx.2.le⟩).1)
          (eventually_nhdsWithin_of_forall fun D hD ↦
            decoupledDirichletMode_le_exp (mem_Ioi.mp hD) hL hlam_pos.le s ⟨hx.1.le, hx.2.le⟩)
      simpa only [mul_zero] using hmode0.const_mul
        (ouLeftEig D_Y mu (m + 1) y_exit * ouRightEig D_Y mu (m + 1) y)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with D hD n
    rw [Real.norm_eq_abs]
    refine (abs_ouTerm_le hD.1 hL hDY hmu s y_exit ⟨hx.1.le, hx.2.le⟩ y n).trans ?_
    have hsqrt_ge : Real.sqrt mu ≤ Real.sqrt (mu / D) :=
      Real.sqrt_le_sqrt ((le_div_iff₀ hD.1).mpr (by nlinarith [hD.2]))
    have hC_nn : 0 ≤ C := by dsimp [C]; have := ouLengthScale_pos hDY hmu; positivity
    dsimp [bound]; gcongr

/-- Zero-diffusivity steady-state limit of `ouCondSplitPointwise` (`main.tex:348`). -/
theorem tendsto_ouCondSplitPointwise_zero_diffusivity {L D_Y mu : ℝ} (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    Tendsto (fun D ↦ ouCondSplitPointwise D L D_Y mu s y_exit x y) (𝓝[>] 0)
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit)) := by
  have hm_pos : 0 < (L / 2 + s.sign * x) / L := by
    have : 0 < L / 2 + s.sign * x := by
      cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
    exact div_pos this hL
  have hdiv := (tendsto_ouJointSplit_zero_diffusivity hL hDY hmu s y_exit hx y).div_const
    ((L / 2 + s.sign * x) / L)
  rw [mul_div_cancel_right₀ _ hm_pos.ne'] at hdiv
  exact hdiv.congr' (eventually_nhdsWithin_of_forall fun D hD ↦
    (ouCondSplitPointwise_eq (mem_Ioi.mp hD) hL hDY hmu s y_exit hx y).symm)

/-- Large-domain factorization (`main.tex:348`, Fig. 2): as `L → ∞` at fixed relative position
`x = r * L` with `r ∈ (-1 / 2, 1 / 2)`, `ouJointSplit` converges to the stationary OU Gaussian
density times `1 / 2 + s.sign * r`. -/
theorem tendsto_ouJointSplit_large_length {D D_Y mu : ℝ} (hD : 0 < D) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (y : ℝ) :
    Tendsto (fun L ↦ ouJointSplit D L D_Y mu s y_exit (r * L) y) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
        (1 / 2 + s.sign * r))) := by
  set ρ : ℝ := 1 / 2 - s.sign * r
  have hρ : 0 < ρ := by
    dsimp [ρ]; cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;>
      linarith [hr.1, hr.2]
  let C : ℝ := Real.exp ((y ^ 2 - y_exit ^ 2) / (4 * ouLengthScale D_Y mu ^ 2)) /
    (ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi))
  let bound : ℕ → ℝ := fun n ↦
    C * (((n : ℝ) + 2) ^ 2 * Real.exp (-(Real.sqrt (mu / D) * ρ) * Real.sqrt (n : ℝ)))
  have hbound_sum : Summable bound :=
    (summable_sq_add_two_mul_exp_neg_mul_sqrt
      (mul_pos (Real.sqrt_pos.mpr (div_pos hmu hD)) hρ)).mul_left C
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit * (1 / 2 + s.sign * r)
    else 0
  have hg_sum : ∑' n : ℕ, g n = gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
      (1 / 2 + s.sign * r) := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [g, hn])]; simp [g]
  rw [← hg_sum]; simp_rw [ouJointSplit_apply]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      simp only [g, ↓reduceIte, ouEigval_zero, decoupledDirichletMode_zero, ouRightEig_zero,
        mul_one, ouLeftEig_zero_eq_gaussianPDFReal hDY hmu]
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ ?_)
      congr 1; field_simp [hL.ne']
    | succ m =>
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hlam_pos : 0 < ouEigval mu (m + 1) := ouEigval_pos hmu (Nat.succ_pos m)
      have ha_pos : 0 < Real.sqrt (ouEigval mu (m + 1) / D) :=
        Real.sqrt_pos.mpr (div_pos hlam_pos hD)
      have hexp0 : Tendsto (fun L : ℝ ↦
          Real.exp (-Real.sqrt (ouEigval mu (m + 1) / D) * (ρ * L))) atTop (𝓝 0) := by
        simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp ((tendsto_id.const_mul_atTop hρ).const_mul_atTop ha_pos))
      have hmode0 : Tendsto (fun L : ℝ ↦
          decoupledDirichletMode D L (ouEigval mu (m + 1)) s (r * L)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
          ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦
            (decoupledDirichletMode_mem_Icc hD hL _ s
              ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩).1)
          ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦
            (decoupledDirichletMode_le_exp hD hL hlam_pos.le s
              ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩).trans_eq (by congr 1; dsimp [ρ]; ring))
      simpa only [mul_zero] using hmode0.const_mul
        (ouLeftEig D_Y mu (m + 1) y_exit * ouRightEig D_Y mu (m + 1) y)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL n
    rw [Real.norm_eq_abs]
    refine (abs_ouTerm_le hD (lt_of_lt_of_le zero_lt_one hL) hDY hmu s y_exit
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ y n).trans ?_
    have hC_nn : 0 ≤ C := by dsimp [C]; have := ouLengthScale_pos hDY hmu; positivity
    have hle_ρ : ρ ≤ L / 2 - s.sign * (r * L) := by
      rw [show L / 2 - s.sign * (r * L) = ρ * L by dsimp [ρ]; ring]; nlinarith
    dsimp [bound]; gcongr

/-- Large-domain steady-state convergence of `ouCondSplitPointwise` (`main.tex:348`, Fig. 2). -/
theorem tendsto_ouCondSplitPointwise_large_length {D D_Y mu : ℝ} (hD : 0 < D) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (y : ℝ) :
    Tendsto (fun L ↦ ouCondSplitPointwise D L D_Y mu s y_exit (r * L) y) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit)) := by
  have hm_pos : 0 < 1 / 2 + s.sign * r := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hr.1, hr.2]
  have hdiv := (tendsto_ouJointSplit_large_length hD hDY hmu s y_exit hr y).div_const
    (1 / 2 + s.sign * r)
  rw [mul_div_cancel_right₀ _ hm_pos.ne'] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ ?_)
  dsimp only
  rw [ouCondSplitPointwise_eq hD hL hDY hmu s y_exit ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ y]
  congr 1; field_simp [hL.ne']

/-- Figure 2 specialization (`x = 0`): for a particle initialized at the interval center,
`ouCondSplitPointwise D L D_Y mu s y_exit 0 y` converges to the OU steady-state Gaussian density
as `L → ∞` (`main.tex:348, 354--361`). -/
theorem tendsto_ouCondSplitPointwise_center_large_length {D D_Y mu : ℝ} (hD : 0 < D)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit y : ℝ) :
    Tendsto (fun L ↦ ouCondSplitPointwise D L D_Y mu s y_exit 0 y) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit)) := by
  simpa using tendsto_ouCondSplitPointwise_large_length hD hDY hmu s y_exit (r := 0)
    (by constructor <;> norm_num) y

/-- Stationary-prior factorization (`main.tex:278--279`, `\eqref{eq:cond_split_def2}`): for any
initial position probability measure `μX` supported on `[a, b] ⊂ (-L/2, L/2)` and stationary
initial hidden OU state `π_OU`, `condSplitPrior` collapses to the stationary OU Gaussian
density. -/
theorem condSplitPrior_ouJointSplit_of_ae_Icc {D L D_Y mu a b : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (ha : -L / 2 < a) (hb : b < L / 2)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hμX : ∀ᵐ x ∂μX, x ∈ Icc a b)
    (s : SplitSide) (y_exit : ℝ) :
    condSplitPrior volume
        (μX.prod
          (ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))))
        (ouJointSplit D L D_Y mu) s y_exit =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit := by
  set πOU : Measure ℝ :=
    ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))
  set δ₀ : ℝ := min (L / 2 + a) (L / 2 - b)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hIoo : ∀ᵐ x ∂μX, x ∈ Ioo (-L / 2) (L / 2) :=
    hμX.mono fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hmode_int : ∀ n : ℕ, Integrable (decoupledDirichletMode D L (ouEigval mu n) s) μX :=
    fun n ↦ Integrable.of_bound
      (contDiff_decoupledDirichletMode D L (ouEigval mu n) s).continuous.aestronglyMeasurable 1
      (hIoo.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le
        (abs_decoupledDirichletMode_le_one hD hL _ s ⟨hx.1.le, hx.2.le⟩))
  have hF_int : ∀ n : ℕ, Integrable (fun p : ℝ × ℝ ↦
      ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n p.2 *
        decoupledDirichletMode D L (ouEigval mu n) s p.1) (μX.prod πOU) := fun n ↦
    ((hmode_int n).smul_prod
      ((integrable_ouRightEig_stationary hDY hmu n).const_mul (ouLeftEig D_Y mu n y_exit))).congr
      (Eventually.of_forall fun p ↦ by dsimp only; rw [smul_eq_mul]; ring)
  set C : ℝ := Real.exp (-(y_exit ^ 2 / (4 * ouLengthScale D_Y mu ^ 2))) /
    (ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
      ‖ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n p.2 *
        decoupledDirichletMode D L (ouEigval mu n) s p.1‖ ∂(μX.prod πOU)) := by
    refine ((summable_sq_add_two_mul_exp_neg_mul_sqrt
        (mul_pos (Real.sqrt_pos.mpr (div_pos hmu hD)) hδ₀)).mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [show (fun p : ℝ × ℝ ↦ ‖ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n p.2 *
          decoupledDirichletMode D L (ouEigval mu n) s p.1‖) =
        fun p ↦ (fun x ↦ |decoupledDirichletMode D L (ouEigval mu n) s x|) p.1 *
          (fun y ↦ |ouLeftEig D_Y mu n y_exit| * |ouRightEig D_Y mu n y|) p.2 from
        funext fun p ↦ by rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring,
      integral_prod_mul (fun x ↦ |decoupledDirichletMode D L (ouEigval mu n) s x|)
        (fun y ↦ |ouLeftEig D_Y mu n y_exit| * |ouRightEig D_Y mu n y|),
      integral_const_mul]
    have hX_le : ∫ x, |decoupledDirichletMode D L (ouEigval mu n) s x| ∂μX ≤
        Real.exp (-(Real.sqrt (mu / D) * δ₀) * Real.sqrt (n : ℝ)) := by
      simpa using integral_mono_ae (hmode_int n).abs (integrable_const _) (hμX.mono fun x hx ↦ by
        dsimp only
        have hxIcc : x ∈ Icc (-L / 2) (L / 2) := ⟨(ha.trans_le hx.1).le, (hx.2.trans_lt hb).le⟩
        rw [abs_of_nonneg (decoupledDirichletMode_mem_Icc hD hL _ s hxIcc).1]
        refine (decoupledDirichletMode_le_exp hD hL (ouEigval_nonneg hmu.le n) s hxIcc).trans ?_
        rw [Real.exp_le_exp, ouEigval_apply, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
        have hδ_le : δ₀ ≤ L / 2 - s.sign * x := by
          dsimp [δ₀]; cases s with
          | left =>
            simp only [SplitSide.sign_left]
            linarith [min_le_left (L / 2 + a) (L / 2 - b), hx.1]
          | right =>
            simp only [SplitSide.sign_right]
            linarith [min_le_right (L / 2 + a) (L / 2 - b), hx.2]
        have hmul := mul_le_mul_of_nonneg_left hδ_le
          (mul_nonneg (Real.sqrt_nonneg (mu / D)) (Real.sqrt_nonneg (n : ℝ)))
        linarith)
    have hY_le : |ouLeftEig D_Y mu n y_exit| * ∫ y, |ouRightEig D_Y mu n y| ∂πOU ≤
        C * ((n : ℝ) + 2) := by
      set ℓ : ℝ := ouLengthScale D_Y mu; have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
      set sf : ℝ := Real.sqrt (n.factorial : ℝ)
      have hsf_ne : sf ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
      have h1 := mul_le_mul_of_nonneg_left (integral_abs_ouRightEig_stationary_le hDY hmu n)
        (abs_nonneg (ouLeftEig D_Y mu n y_exit))
      have h2 : |ouLeftEig D_Y mu n y_exit| * sf =
          (|Polynomial.aeval (y_exit / ℓ) (Polynomial.hermite n)| / sf) *
            (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) := by
        rw [ouLeftEig_apply, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity [Nat.factorial_pos n, Real.pi_pos] :
            0 < (n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi)),
          show (n.factorial : ℝ) = sf ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg _)).symm]
        have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        dsimp [ℓ]; field_simp [hsf_ne, hℓ_pos.ne', hpi]
      rw [h2] at h1
      calc _ ≤ (|Polynomial.aeval (y_exit / ℓ) (Polynomial.hermite n)| / sf) *
              (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) := h1
        _ ≤ (((n : ℝ) + 2) * Real.exp ((y_exit / ℓ) ^ 2 / 4)) *
              (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) := by
            have hh := abs_hermite_div_sqrt_factorial_le n (y_exit / ℓ); gcongr
        _ = C * ((n : ℝ) + 2) := by
            have hexp : Real.exp ((y_exit / ℓ) ^ 2 / 4) * Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) =
                Real.exp (-(y_exit ^ 2 / (4 * ℓ ^ 2))) := by
              rw [← Real.exp_add]; congr 1; field_simp [hℓ_pos.ne']; ring
            dsimp [C, ℓ]; rw [← hexp]; ring
    have hC_nn : 0 ≤ C := by dsimp [C]; have := ouLengthScale_pos hDY hmu; positivity
    have hlin_le_sq : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc _ ≤ Real.exp (-(Real.sqrt (mu / D) * δ₀) * Real.sqrt (n : ℝ)) * (C * ((n : ℝ) + 2)) :=
          mul_le_mul hX_le hY_le
            (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
            (Real.exp_pos _).le
      _ = C * (((n : ℝ) + 2) * Real.exp (-(Real.sqrt (mu / D) * δ₀) * Real.sqrt (n : ℝ))) := by
          ring
      _ ≤ _ := by gcongr
  rw [condSplitPrior_apply]
  have hnum : ∫ p : ℝ × ℝ, ouJointSplit D L D_Y mu s y_exit p.1 p.2 ∂(μX.prod πOU) =
      gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
        ∫ x, decoupledDirichletMode D L 0 s x ∂μX := by
    simp_rw [ouJointSplit_apply]
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : ∀ n : ℕ, ∫ p : ℝ × ℝ, ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n p.2 *
        decoupledDirichletMode D L (ouEigval mu n) s p.1 ∂(μX.prod πOU) =
        if n = 0 then gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit *
          ∫ x, decoupledDirichletMode D L 0 s x ∂μX else 0 := fun n ↦ by
      rw [show (fun p : ℝ × ℝ ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n p.2 *
            decoupledDirichletMode D L (ouEigval mu n) s p.1) =
          fun p ↦ (fun x ↦ decoupledDirichletMode D L (ouEigval mu n) s x) p.1 *
            (fun y ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y) p.2 from
          funext fun _ ↦ by ring,
        integral_prod_mul (fun x ↦ decoupledDirichletMode D L (ouEigval mu n) s x)
          (fun y ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y),
        integral_const_mul, integral_ouRightEig_stationary hDY hmu n]
      cases n with
      | zero =>
        simp only [↓reduceIte, mul_one, ouEigval_zero, ouLeftEig_zero_eq_gaussianPDFReal hDY hmu]
        ring
      | succ _ => simp
    simp_rw [hterm]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  have hmarg_ae : (fun p : ℝ × ℝ ↦ marginalSplit volume (ouJointSplit D L D_Y mu) s p.1 p.2) =ᵐ[
      μX.prod πOU] fun p : ℝ × ℝ ↦ decoupledDirichletMode D L 0 s p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae hIoo).mono fun p hx ↦ by
      dsimp only
      rw [marginalSplit_ouJointSplit hD hL hDY hmu s hx p.2, decoupledDirichletMode_zero]
  have hden : ∫ p : ℝ × ℝ,
      marginalSplit volume (ouJointSplit D L D_Y mu) s p.1 p.2 ∂(μX.prod πOU) =
      ∫ x, decoupledDirichletMode D L 0 s x ∂μX := by
    rw [integral_congr_ae hmarg_ae]
    simpa using integral_fun_fst (μ := μX) (ν := πOU) (decoupledDirichletMode D L 0 s)
  have hden_pos : 0 < ∫ x, decoupledDirichletMode D L 0 s x ∂μX := by
    have hlow : ∀ᵐ x ∂μX, δ₀ / L ≤ decoupledDirichletMode D L 0 s x :=
      hμX.mono fun x hx ↦ by
        rw [decoupledDirichletMode_zero]; refine div_le_div_of_nonneg_right ?_ hL.le
        dsimp [δ₀]; cases s with
        | left =>
          simp only [SplitSide.sign_left]; linarith [min_le_right (L / 2 + a) (L / 2 - b), hx.2]
        | right =>
          simp only [SplitSide.sign_right]; linarith [min_le_left (L / 2 + a) (L / 2 - b), hx.1]
    have hle := integral_mono_ae (integrable_const (δ₀ / L))
      (by simpa [ouEigval_zero] using hmode_int 0) hlow
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (div_pos hδ₀ hL) hle
  rw [hnum, hden, mul_div_cancel_right₀ _ hden_pos.ne']

/-- Stationary-prior factorization for deterministic interior `x ∈ (-L / 2, L / 2)` and stationary
initial hidden OU state (`main.tex:278--279`). -/
theorem condSplitPrior_ouJointSplit_dirac {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    condSplitPrior volume
        ((Measure.dirac x).prod
          (ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))))
        (ouJointSplit D L D_Y mu) s y_exit =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y_exit :=
  condSplitPrior_ouJointSplit_of_ae_Icc hD hL hDY hmu hx.1 hx.2 (μX := Measure.dirac x)
    (by simp) s y_exit

end AsymptoticsAndPrior

/-! ### 5. Mehler--Laplace Probabilistic Bridge and Strict Positivity -/

section MehlerBridgeAndPositivity

/-- Exact Mehler spectral expansion of the Ornstein--Uhlenbeck transition density at time `t > 0`,
identifying the Hermite bilinear series with the Gaussian transition density of
`ProbabilityTheory.ornsteinUhlenbeckKernel`. -/
theorem hasSum_ouTransitionDensity {D_Y mu t : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (ht : 0 < t)
    (y y_exit : ℝ) :
    HasSum
      (fun n : ℕ ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        Real.exp (-(ouEigval mu n) * t))
      (ProbabilityTheory.gaussianPDFReal
        (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
        (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) y_exit) := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  have hℓ_sq : ℓ ^ 2 = D_Y / mu := ouLengthScale_sq hDY.le hmu
  set w : ℝ := Real.exp (-mu * t)
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_lt : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1w2_pos : 0 < 1 - w ^ 2 := by nlinarith
  have hw2 : w ^ 2 = Real.exp (-2 * mu * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hbil := (Real.hasSum_hermite_bilinear (by rwa [abs_of_pos hw_pos] : |w| < 1)
    (y_exit / ℓ) (y / ℓ)).mul_left
    (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi)))
  have hfun_eq : (fun n : ℕ ↦
      (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) *
        (w ^ n / (n.factorial : ℝ) * Polynomial.aeval (y_exit / ℓ) (Polynomial.hermite n) *
          Polynomial.aeval (y / ℓ) (Polynomial.hermite n))) =
      fun n : ℕ ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        Real.exp (-(ouEigval mu n) * t) := funext fun n ↦ by
    have hwn : w ^ n = Real.exp (-(ouEigval mu n) * t) := by
      dsimp [w]; rw [← Real.exp_nat_mul, ouEigval_apply]; congr 1; ring
    rw [hwn, ouLeftEig_apply, ouRightEig_apply]; dsimp [ℓ]; ring
  have hsum_eq : Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi)) *
      (1 / Real.sqrt (1 - w ^ 2) * Real.exp (-((w ^ 2 * ((y_exit / ℓ) ^ 2 + (y / ℓ) ^ 2) -
        2 * w * (y_exit / ℓ) * (y / ℓ)) / (2 * (1 - w ^ 2))))) =
      ProbabilityTheory.gaussianPDFReal
        (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
        (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) y_exit := by
    rw [gaussianPDFReal_def, ornsteinUhlenbeckMean_apply, sub_zero, zero_add,
      coe_ornsteinUhlenbeckVar hmu ht.le (Real.sqrt (2 * D_Y)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y), mul_div_mul_left _ _ two_ne_zero, ← hw2]
    have hpref : (ℓ * Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - w ^ 2))⁻¹ =
        (Real.sqrt (2 * Real.pi * (D_Y / mu * (1 - w ^ 2))))⁻¹ := by
      rw [← mul_inv, mul_comm ℓ, mul_assoc,
        show ℓ = Real.sqrt (D_Y / mu) from ouLengthScale_apply D_Y mu,
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ D_Y / mu),
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hexp : -(y_exit ^ 2 / (2 * ℓ ^ 2)) +
        -((w ^ 2 * ((y_exit / ℓ) ^ 2 + (y / ℓ) ^ 2) - 2 * w * (y_exit / ℓ) * (y / ℓ)) /
          (2 * (1 - w ^ 2))) = -(y_exit - w * y) ^ 2 / (2 * (D_Y / mu * (1 - w ^ 2))) := by
      rw [← hℓ_sq]; field_simp [hℓ_pos.ne', h1w2_pos.ne']; ring
    calc _ = ((ℓ * Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - w ^ 2))⁻¹) *
          (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) *
            Real.exp (-((w ^ 2 * ((y_exit / ℓ) ^ 2 + (y / ℓ) ^ 2) -
              2 * w * (y_exit / ℓ) * (y / ℓ)) / (2 * (1 - w ^ 2))))) := by
            simp only [div_eq_mul_inv, one_mul]; ring
      _ = _ := by rw [hpref, ← Real.exp_add, hexp]
  rwa [hfun_eq, hsum_eq] at hbil

private lemma measurable_eval_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX_adp : Adapted ℱ X)
    (hX_cont : ∀ ω, Continuous (X · ω)) (L : ℝ) :
    let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    Measurable τ ∧ Measurable (fun ω ↦ X ((τ ω).untopD 0) ω) := by
  intro τ
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ (hX_adp t).mono (ℱ.le t) le_rfl
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_Ioo
  refine ⟨measurable_firstExitTime hX_meas hX_cont isOpen_Ioo, ?_⟩
  have hstep : ∀ k : ℕ, Measurable (fun ω ↦ X ((TauCeti.dyadicCeilTime k (τ ω)).untopD 0) ω) := by
    intro k A hA
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ TauCeti.dyadicCeilTime k (τ ω)
    have hσ_meas : Measurable σ := measurable_of_Iic fun a ↦ by
      cases a with | top => simp | coe t => exact ℱ.le t _ ((hτ_st.dyadicCeilTime k) t)
    have heq : (fun ω ↦ X ((σ ω).untopD 0) ω) ⁻¹' A =
        ({ω | σ ω = ⊤} ∩ X 0 ⁻¹' A) ∪
          ⋃ j : ℕ, ({ω | σ ω = (((j : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0)} ∩
            X ((j : ℝ≥0) / 2 ^ k) ⁻¹' A) := by
      ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion]; constructor
      · intro hω; cases hτ_val : τ ω with
        | top =>
          have htop : σ ω = ⊤ := by simp [σ, hτ_val]
          rw [show (σ ω).untopD 0 = 0 by rw [htop]; rfl] at hω; exact Or.inl ⟨htop, hω⟩
        | coe r =>
          have hcoe : σ ω = (((⌈r * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0) := by
            simpa [σ, hτ_val] using TauCeti.dyadicCeilTime_coe k r
          rw [show (σ ω).untopD 0 = (⌈r * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k by rw [hcoe]; rfl] at hω
          exact Or.inr ⟨⌈r * 2 ^ k⌉₊, hcoe, hω⟩
      · rintro (⟨htop, hmem⟩ | ⟨j, hj, hmem⟩)
        · rwa [show (σ ω).untopD 0 = 0 by rw [htop]; rfl]
        · rwa [show (σ ω).untopD 0 = (j : ℝ≥0) / 2 ^ k by rw [hj]; rfl]
    rw [heq]
    exact ((hσ_meas (measurableSet_singleton ⊤)).inter (hX_meas 0 hA)).union
      (MeasurableSet.iUnion fun j ↦ (hσ_meas (measurableSet_singleton _)).inter (hX_meas _ hA))
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.mpr fun ω ↦
    ((hX_cont ω).tendsto _).comp ?_)
  cases hτ_val : τ ω with
  | top => simp
  | coe r =>
    have hev : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
      filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with z hz
      cases z with | top => exact absurd rfl hz | coe _ => rfl
    exact ((WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' hev.symm).comp
      (TauCeti.tendsto_dyadicCeilTime (r : WithTop ℝ≥0))

private lemma ouTransitionPDF_bridge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω))
    {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y) (hmu : 0 < mu)
    (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    let X := brownianIntervalProcess x D B
    let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    let X_τ := fun ω ↦ X ((τ ω).untopD 0) ω
    let g : Ω → ℝ := fun ω ↦
      if X_τ ω = s.coord (-L / 2) (L / 2) then
        ProbabilityTheory.gaussianPDFReal
          (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 (((τ ω).untopD 0 : ℝ≥0) : ℝ) y)
          (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
            (((τ ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
      else 0
    Integrable g P ∧ (∀ᵐ ω ∂P, 0 < (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ∧
      ouJointSplit D L D_Y mu s y_exit x y = ∫ ω, g ω ∂P := by
  intro X τ X_τ g
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_bm : IsBrownianReal B P := ⟨hB.toIsPreBrownianReal, Eventually.of_forall hcont⟩
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ by
    rw [show (fun t ↦ X t ω) = fun t ↦ x + Real.sqrt (2 * D) * B t ω from
      funext fun t ↦ brownianIntervalProcess_apply x D B t ω]
    exact continuous_const.add (continuous_const.mul (hcont ω))
  have hX_adp : Adapted ℱ X := fun t ↦ by
    rw [show X t = fun ω ↦ x + Real.sqrt (2 * D) * B t ω from
      funext fun ω ↦ brownianIntervalProcess_apply x D B t ω]
    exact ((hB.adapted t).const_mul (Real.sqrt (2 * D))).const_add x
  obtain ⟨hτ_meas, hXτ_meas⟩ := measurable_eval_firstExitTime hX_adp hX_cont L
  let G : ℕ → Ω → ℝ := fun n ω ↦
    if X_τ ω = s.coord (-L / 2) (L / 2) then
      Real.exp (-(ouEigval mu n) * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0
  let F : ℕ → Ω → ℝ := fun n ω ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y * G n ω
  have hG_nn : ∀ n ω, 0 ≤ G n ω := fun n ω ↦ by
    dsimp [G]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hG_int : ∀ n, Integrable (G n) P := fun n ↦
    Integrable.of_bound
      (Measurable.ite (hXτ_meas (measurableSet_singleton _))
        (Real.continuous_exp.measurable.comp
          ((continuous_const.mul NNReal.continuous_coe).measurable.comp (hτ_meas.untopD 0)))
        measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn n ω)]; dsimp [G]; split_ifs
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (ouEigval_nonneg hmu.le n)) (NNReal.coe_nonneg _))
        · exact zero_le_one)
  have hG_exp : ∀ n, ∫ ω, G n ω ∂P = decoupledDirichletMode D L (ouEigval mu n) s x := fun n ↦
    integral_exit_exp_neg_mul_firstExitTime_brownianIntervalProcess hB hcont hD hL hx
      (ouEigval_nonneg hmu.le n) s
  have hF_int : ∀ n, Integrable (F n) P := fun n ↦ (hG_int n).const_mul _
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ ω, ‖F n ω‖ ∂P) := by
    refine (summable_norm_ouJointSplit_terms hD hL hDY hmu s y_exit hx y).congr fun n ↦ ?_
    rw [show (fun ω ↦ ‖F n ω‖) = fun ω ↦ |ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y| *
          G n ω from funext fun ω ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn n ω)],
      integral_const_mul, hG_exp n, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (decoupledDirichletMode_mem_Icc hD hL _ s ⟨hx.1.le, hx.2.le⟩).1]
  have hτ_pos_ae : ∀ᵐ ω ∂P, 0 < (((τ ω).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [hB.eval_zero_ae_eq_zero,
      ae_mem_frontier_firstExitTime_brownianIntervalProcess hB_bm hD hx] with ω hB0 hfront
    by_contra hle
    have h0 : ((τ ω).untopD 0 : ℝ≥0) = 0 :=
      NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg _))
    have hX0 : X ((τ ω).untopD 0) ω = x := by simp [X, h0, brownianIntervalProcess_apply, hB0]
    rcases hfront with hL_eq | hR_eq
    · linarith [hx.1, hX0.symm.trans hL_eq]
    · linarith [hx.2, hX0.symm.trans hR_eq]
  have hhasSum_ae : ∀ᵐ ω ∂P, HasSum (fun n : ℕ ↦ F n ω) (g ω) :=
    hτ_pos_ae.mono fun ω hτ_pos ↦ by
      dsimp [g]; by_cases hs : X_τ ω = s.coord (-L / 2) (L / 2)
      · simp only [hs, ↓reduceIte]
        have : (fun n : ℕ ↦ F n ω) = fun n : ℕ ↦
            ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
              Real.exp (-(ouEigval mu n) * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
          funext fun n ↦ by simp [F, G, hs]
        rw [this]; exact hasSum_ouTransitionDensity hDY hmu hτ_pos y y_exit
      · simp only [hs, ↓reduceIte]
        have : (fun n : ℕ ↦ F n ω) = fun _ ↦ 0 := funext fun n ↦ by simp [F, G, hs]
        rw [this]; exact hasSum_zero
  have hg_meas : AEStronglyMeasurable g P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦
        (hF_int n).aestronglyMeasurable)
      (hhasSum_ae.mono fun ω hω ↦ by simpa only [Finset.sum_apply] using hω.tendsto_sum_nat)
  have hg_fin : HasFiniteIntegral g P := by
    have hle_ae : ∀ᵐ ω ∂P, ‖g ω‖ₑ ≤ ∑' n : ℕ, ‖F n ω‖ₑ :=
      hhasSum_ae.mono fun ω hω ↦ le_of_tendsto ((continuous_eNorm.tendsto (g ω)).comp
        hω.tendsto_sum_nat) (Eventually.of_forall fun N ↦
          (eNorm_sum_le (Finset.range N) (fun n ↦ F n ω)).trans (sum_le_tsum _))
    have htsum_lt : ∑' n : ℕ, ∫⁻ ω, ‖F n ω‖ₑ ∂P < ⊤ := by
      simp_rw [fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hF_norm_sum]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt ((lintegral_mono_ae hle_ae).trans_eq
      (lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm)) htsum_lt
  refine ⟨⟨hg_meas, hg_fin⟩, hτ_pos_ae, ?_⟩
  rw [ouJointSplit_apply]
  have heq_sum : (∑' n : ℕ, ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
      decoupledDirichletMode D L (ouEigval mu n) s x) = ∑' n : ℕ, ∫ ω, F n ω ∂P := by
    congr 1; ext n; rw [integral_const_mul, hG_exp n]
  rw [heq_sum, integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  exact integral_congr_ae (hhasSum_ae.mono fun ω hω ↦ hω.tsum_eq)

/-- **Probabilistic Mehler--Laplace representation of `ouJointSplit`**: for any filtered
continuous 1D Brownian motion `B`, `ouJointSplit D L D_Y mu s y_exit x y` equals the expected OU
transition density at the Brownian first exit time `τ` restricted to exit through side `s`. -/
theorem ouJointSplit_eq_expectation_ouTransitionPDF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω))
    {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y) (hmu : 0 < mu)
    (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    let X := brownianIntervalProcess x D B
    let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    let X_τ := fun ω ↦ X ((τ ω).untopD 0) ω
    ouJointSplit D L D_Y mu s y_exit x y =
      ∫ ω, (if X_τ ω = s.coord (-L / 2) (L / 2) then
          ProbabilityTheory.gaussianPDFReal
            (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 (((τ ω).untopD 0 : ℝ≥0) : ℝ) y)
            (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
              (((τ ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
        else 0) ∂P :=
  (ouTransitionPDF_bridge hB hcont hD hL hDY hmu s y_exit hx y).2.2

private lemma stronglyMeasurable_gluedWienerProcess (t : ℝ≥0) :
    StronglyMeasurable (ProbabilityTheory.gluedWienerProcess t) :=
  (ProbabilityTheory.measurable_gluedWienerProcess t).stronglyMeasurable

private lemma isFilteredPreBrownianReal_gluedWienerProcess :
    TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural ProbabilityTheory.gluedWienerProcess
        stronglyMeasurable_gluedWienerProcess)
      ProbabilityTheory.gluedWienerProcess ProbabilityTheory.stdWienerInfinitePi :=
  ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    stronglyMeasurable_gluedWienerProcess

private def wienerExitTime (x D L : ℝ) : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 :=
  firstExitTime (brownianIntervalProcess x D ProbabilityTheory.gluedWienerProcess)
    (Ioo (-L / 2) (L / 2))

private def wienerExitEval (x D L : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  brownianIntervalProcess x D ProbabilityTheory.gluedWienerProcess
    ((wienerExitTime x D L ω).untopD 0) ω

private lemma wiener_ouTransitionPDF_bridge {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    Integrable (fun ω ↦
        if wienerExitEval x D L ω = s.coord (-L / 2) (L / 2) then
          ProbabilityTheory.gaussianPDFReal
            (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
              (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ) y)
            (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
              (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
        else 0) ProbabilityTheory.stdWienerInfinitePi ∧
      (∀ᵐ ω ∂ProbabilityTheory.stdWienerInfinitePi,
        0 < (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)) ∧
      ouJointSplit D L D_Y mu s y_exit x y =
        ∫ ω, (if wienerExitEval x D L ω = s.coord (-L / 2) (L / 2) then
          ProbabilityTheory.gaussianPDFReal
            (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
              (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ) y)
            (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
              (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
        else 0) ∂ProbabilityTheory.stdWienerInfinitePi := by
  dsimp only [wienerExitEval, wienerExitTime]
  exact ouTransitionPDF_bridge isFilteredPreBrownianReal_gluedWienerProcess
    ProbabilityTheory.continuous_gluedWienerProcess hD hL hDY hmu s y_exit hx y

private lemma brownianInterval_exit_setup {D L : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide)
    {c : ℝ} (hc : c ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) (δ : ℝ) :
    c * L ∈ Ioo (-L / 2) (L / 2) ∧
      Measurable (wienerExitTime (c * L) D L) ∧
      MeasurableSet {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} ∧
      MeasurableSet {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)} ∧
      ProbabilityTheory.stdWienerInfinitePi.real
        {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} = 1 / 2 + s.sign * c := by
  dsimp only [wienerExitEval, wienerExitTime]
  have hx : c * L ∈ Ioo (-L / 2) (L / 2) := ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
  let B := ProbabilityTheory.gluedWienerProcess
  let X := brownianIntervalProcess (c * L) D B
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ by
    rw [show (fun t ↦ X t ω) = fun t ↦ c * L + Real.sqrt (2 * D) * B t ω from
      funext fun t ↦ brownianIntervalProcess_apply (c * L) D B t ω]
    exact continuous_const.add
      (continuous_const.mul (ProbabilityTheory.continuous_gluedWienerProcess ω))
  have hX_adp : Adapted
      (Filtration.natural B stronglyMeasurable_gluedWienerProcess) X := fun t ↦ by
    rw [show X t = fun ω ↦ c * L + Real.sqrt (2 * D) * B t ω from
      funext fun ω ↦ brownianIntervalProcess_apply (c * L) D B t ω]
    exact ((isFilteredPreBrownianReal_gluedWienerProcess.adapted t).const_mul
      (Real.sqrt (2 * D))).const_add (c * L)
  obtain ⟨hτ_meas, hXτ_meas⟩ := measurable_eval_firstExitTime hX_adp hX_cont L
  have hprob := probReal_exit_firstExitTime_brownianIntervalProcess
    isFilteredPreBrownianReal_gluedWienerProcess ProbabilityTheory.continuous_gluedWienerProcess
    hD hL hx s
  refine ⟨hx, hτ_meas, hXτ_meas (measurableSet_singleton _),
    (NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)) isOpen_Ioi.measurableSet, ?_⟩
  rw [hprob, decoupledDirichletMode_zero]
  field_simp [hL.ne']

/-- Unconditional strict positivity of `ouJointSplit` on `(-L / 2, L / 2)` for all `y, y_exit`. -/
theorem ouJointSplit_pos {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : ℝ) :
    0 < ouJointSplit D L D_Y mu s y_exit x y := by
  let P := ProbabilityTheory.stdWienerInfinitePi
  obtain ⟨hg_int, hτ_pos_ae, hrepr⟩ := wiener_ouTransitionPDF_bridge hD hL hDY hmu s y_exit hx y
  rw [hrepr]
  let g : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    if wienerExitEval x D L ω = s.coord (-L / 2) (L / 2) then
      ProbabilityTheory.gaussianPDFReal
        (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
          (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ) y)
        (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
          (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
    else 0
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    dsimp only [g]; split_ifs <;> [exact gaussianPDFReal_nonneg _ _ _; exact le_rfl]
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int]
  have hsub : {ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} ∩
      {ω | 0 < (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)} ⊆ Function.support g := by
    rintro ω ⟨hs, hτ_pos⟩
    have hs' : wienerExitEval x D L ω = s.coord (-L / 2) (L / 2) := hs
    have hτ' : 0 < (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ) := hτ_pos
    simp only [Function.mem_support, g, hs', ↓reduceIte]
    have hv_ne : ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
        (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ) ≠ 0 := by
      intro hz
      have hcoe := coe_ornsteinUhlenbeckVar hmu hτ'.le (Real.sqrt (2 * D_Y))
      rw [hz, NNReal.coe_zero, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y)] at hcoe
      have hpos : 0 < (2 * D_Y) / (2 * mu) *
          (1 - Real.exp (-2 * mu * (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ))) :=
        mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
      linarith
    exact (gaussianPDFReal_pos _ _ _ hv_ne).ne'
  have hprob_pos : 0 < P.real {ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} := by
    dsimp only [wienerExitEval, wienerExitTime]
    rw [probReal_exit_firstExitTime_brownianIntervalProcess
        isFilteredPreBrownianReal_gluedWienerProcess
        ProbabilityTheory.continuous_gluedWienerProcess hD hL hx s,
      decoupledDirichletMode_zero]
    have : 0 < L / 2 + s.sign * x := by
      cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
    exact div_pos this hL
  have hmeas_pos : 0 < P {ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} := by
    by_contra hle
    have hz : P {ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hle)
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hprob_pos
    exact lt_irrefl 0 hprob_pos
  have hinter_eq : P ({ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} ∩
      {ω | 0 < (((wienerExitTime x D L ω).untopD 0 : ℝ≥0) : ℝ)}) =
      P {ω | wienerExitEval x D L ω = s.coord (-L / 2) (L / 2)} :=
    measure_congr (hτ_pos_ae.mono fun _ hω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩)
  exact lt_of_lt_of_le (hinter_eq ▸ hmeas_pos) (measure_mono hsub)

/-- Unconditional strict positivity of `ouCondSplitPointwise` on `(-L / 2, L / 2)`. -/
theorem ouCondSplitPointwise_pos {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : ℝ) :
    0 < ouCondSplitPointwise D L D_Y mu s y_exit x y := by
  rw [ouCondSplitPointwise_eq hD hL hDY hmu s y_exit hx y]
  have hnum : 0 < L / 2 + s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  exact div_pos (ouJointSplit_pos hD hL hDY hmu s y_exit hx y) (div_pos hnum hL)

private lemma tendsto_sinh_mul_div_self_ou (a : ℝ) :
    Tendsto (fun L : ℝ ↦ Real.sinh (L * a) / L) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun L : ℝ ↦ Real.sinh (L * a)) a 0 := by
    simpa [Real.cosh_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const a).sinh
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt (mem_Ioi.mp h))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L _; simp [slope_def_field]

private lemma tendsto_decoupledDirichletMode_one_small_length {D : ℝ} (hD : 0 < D) (s : SplitSide)
    (c : ℝ) :
    Tendsto (fun L ↦ decoupledDirichletMode D L 1 s (c * L)) (𝓝[>] 0)
      (𝓝 (1 / 2 + s.sign * c)) := by
  have h1 : 0 < Real.sqrt (1 / D) := Real.sqrt_pos.mpr (by positivity)
  have hlim : Tendsto (fun L ↦ Real.sinh (L * (Real.sqrt (1 / D) * (1 / 2 + s.sign * c))) /
      Real.sinh (L * Real.sqrt (1 / D))) (𝓝[>] 0) (𝓝 (1 / 2 + s.sign * c)) := by
    have hq := (tendsto_sinh_mul_div_self_ou (Real.sqrt (1 / D) * (1 / 2 + s.sign * c))).div
      (tendsto_sinh_mul_div_self_ou (Real.sqrt (1 / D))) h1.ne'
    rw [mul_div_cancel_left₀ _ h1.ne'] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L hL
    rw [Pi.div_apply, div_div_div_cancel_right₀ (mem_Ioi.mp hL).ne']
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L _
  simp only [decoupledDirichletMode_apply, show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
  congr 1 <;> congr 1 <;> ring

private lemma ouExitTail_small_length {D : ℝ} (hD : 0 < D) (s : SplitSide)
    {c : ℝ} (hc : c ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L ↦ ProbabilityTheory.stdWienerInfinitePi.real
      ({ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} ∩
        {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)})) (𝓝[>] 0) (𝓝 0) := by
  let P := ProbabilityTheory.stdWienerInfinitePi
  have h1e_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hub_lim : Tendsto (fun L ↦ ((1 / 2 + s.sign * c) -
      decoupledDirichletMode D L 1 s (c * L)) / (1 - Real.exp (-δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_self, zero_div] using ((tendsto_const_nhds (x := 1 / 2 + s.sign * c)).sub
      (tendsto_decoupledDirichletMode_one_small_length hD s c)).div_const (1 - Real.exp (-δ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_lim
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hL_pos : 0 < L := mem_Ioi.mp hL
  obtain ⟨hx, hτ_meas, hE_meas, hT_meas, hprob_eq⟩ :=
    brownianInterval_exit_setup hD hL_pos s hc δ
  have hlap : ∫ ω, (if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
      Real.exp (-(1 : ℝ) * (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ))
      else 0) ∂P = decoupledDirichletMode D L 1 s (c * L) := by
    dsimp only [wienerExitEval, wienerExitTime, P]
    exact integral_exit_exp_neg_mul_firstExitTime_brownianIntervalProcess
      isFilteredPreBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess hD hL_pos hx (lam := 1) zero_le_one s
  let f : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
      1 - Real.exp (-(1 : ℝ) * (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ))
    else 0
  have hf_int : Integrable f P := by
    have hfm : AEStronglyMeasurable f P :=
      (Measurable.ite hE_meas (measurable_const.sub (Real.continuous_exp.measurable.comp
        ((continuous_const.mul NNReal.continuous_coe).measurable.comp (hτ_meas.untopD 0))))
        measurable_const).aestronglyMeasurable
    refine Integrable.of_bound hfm 1 (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f]; split_ifs
    · have hexp_le : Real.exp (-(1 : ℝ) *
          (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by linarith [NNReal.coe_nonneg ((wienerExitTime (c * L) D L ω).untopD 0)])
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hexp_le)]
      linarith [Real.exp_pos (-(1 : ℝ) *
        (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ))]
    · simp
  have hf_eq : ∫ ω, f ω ∂P = (1 / 2 + s.sign * c) - decoupledDirichletMode D L 1 s (c * L) := by
    have hsplit : f = fun ω ↦
        {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)}.indicator
          (fun _ ↦ (1 : ℝ)) ω -
        (if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
          Real.exp (-(1 : ℝ) * (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ))
        else 0) :=
      funext fun ω ↦ by
        dsimp only [f]
        by_cases h : wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)
        · rw [Set.indicator_of_mem
            (show ω ∈ {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} from h)]
          simp only [h, ↓reduceIte]
        · rw [Set.indicator_of_notMem
            (show ω ∉ {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} from h)]
          simp only [h, ↓reduceIte, sub_zero]
    have h2_int : Integrable (fun ω ↦
        if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
          Real.exp (-(1 : ℝ) * (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ))
        else 0) P := by
      refine Integrable.of_bound
        ((Measurable.ite hE_meas (Real.continuous_exp.measurable.comp
          ((continuous_const.mul NNReal.continuous_coe).measurable.comp (hτ_meas.untopD 0)))
          measurable_const).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        linarith [NNReal.coe_nonneg ((wienerExitTime (c * L) D L ω).untopD 0)]
      · simp
    rw [hsplit, integral_sub ((integrable_const (1 : ℝ)).indicator hE_meas) h2_int,
      integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one, hprob_eq, hlap]
  have hmono : ∫ ω, ({ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} ∩
        {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)}).indicator
          (fun _ ↦ 1 - Real.exp (-δ)) ω ∂P ≤ ∫ ω, f ω ∂P := by
    refine integral_mono ((integrable_const _).indicator (hE_meas.inter hT_meas)) hf_int
      fun ω ↦ ?_
    by_cases hmem : ω ∈ {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)} ∩
        {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)}
    · rw [Set.indicator_of_mem hmem]
      have hE : wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) := hmem.1
      have hT : δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ) := hmem.2
      simp only [f, hE, ↓reduceIte, neg_mul, one_mul]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hT.le)]
    · rw [Set.indicator_of_notMem hmem]
      dsimp only [f]; split_ifs
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by linarith [NNReal.coe_nonneg ((wienerExitTime (c * L) D L ω).untopD 0)]))
      · exact le_rfl
  rw [integral_indicator_const _ (hE_meas.inter hT_meas), smul_eq_mul, hf_eq] at hmono
  exact (le_div_iff₀ h1e_pos).mpr hmono

/-- **Small-domain concentration away from initial state (`L → 0⁺`, `main.tex:348`, Fig. 2)**:
for fixed relative starting position `c ∈ (-1/2, 1/2)` (`x = c L`) and every `y_exit ≠ y`, the
OU conditional splitting density at `y_exit` vanishes as `L → 0⁺`. -/
theorem tendsto_ouCondSplitPointwise_small_length_ne {D D_Y mu : ℝ}
    (hD : 0 < D) (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide)
    {c : ℝ} (hc : c ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) {y_exit y : ℝ} (hne : y_exit ≠ y) :
    Tendsto (fun L ↦ ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y) (𝓝[>] 0) (𝓝 0) := by
  let P := ProbabilityTheory.stdWienerInfinitePi
  have hp_pos : 0 < 1 / 2 + s.sign * c := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hc.1, hc.2]
  have hd_pos : 0 < |y_exit - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm_cont : ContinuousAt (fun t : ℝ ↦ Real.exp (-mu * t) * y) 0 :=
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
      continuousAt_const
  have hm_ev := (hm_cont.tendsto.eventually (Metric.ball_mem_nhds (Real.exp (-mu * 0) * y)
    (show 0 < |y_exit - y| / 2 by positivity)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hm_ev
  have hv_cont : ContinuousAt (fun t : ℝ ↦ (8 / (|y_exit - y| ^ 2 * Real.sqrt (2 * Real.pi))) *
      Real.sqrt ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))) 0 :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)))))
  have hv_ev := hv_cont.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hv_ev
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hvδ_pos : 0 < (D_Y / mu) * (1 - Real.exp (-2 * mu * δ)) :=
    mul_pos (div_pos hDY hmu) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  set M := (Real.sqrt (2 * Real.pi * ((D_Y / mu) * (1 - Real.exp (-2 * mu * δ)))))⁻¹
  have hM_pos : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have htail := (ouExitTail_small_length hD s hc hδ_pos).eventually
    (Iio_mem_nhds (show 0 < (ε / 2) * (1 / 2 + s.sign * c) / M by positivity))
  filter_upwards [self_mem_nhdsWithin, htail] with L hL htail_L
  have hL_pos : 0 < L := mem_Ioi.mp hL
  obtain ⟨hx, _, hE_meas, hT_meas, hprob_eq⟩ :=
    brownianInterval_exit_setup hD hL_pos s hc δ
  rw [Real.dist_eq, sub_zero,
    abs_of_pos (ouCondSplitPointwise_pos hD hL_pos hDY hmu s y_exit hx y)]
  obtain ⟨hg_int, hτ_pos_ae, hrepr⟩ :=
    wiener_ouTransitionPDF_bridge hD hL_pos hDY hmu s y_exit hx y
  set E : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)}
  set T : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)}
  have hdom : ∀ᵐ ω ∂P, (if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
      ProbabilityTheory.gaussianPDFReal
        (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
          (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ) y)
        (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
          (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
      else 0) ≤ E.indicator (fun _ ↦ ε / 2) ω + (E ∩ T).indicator (fun _ ↦ M) ω := by
    filter_upwards [hτ_pos_ae] with ω ht_pos
    set t : ℝ := (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)
    by_cases hE : wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)
    · simp only [hE, ↓reduceIte]
      rw [Set.indicator_of_mem (show ω ∈ E from hE)]
      have hvar_coe : ((ProbabilityTheory.ornsteinUhlenbeckVar mu
          (Real.sqrt (2 * D_Y)) t : ℝ≥0) : ℝ) =
          (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) := by
        rw [coe_ornsteinUhlenbeckVar hmu ht_pos.le (Real.sqrt (2 * D_Y)),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y), mul_div_mul_left _ _ two_ne_zero]
      have hvt_pos : 0 < (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) :=
        mul_pos (div_pos hDY hmu) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
      by_cases ht_gt : δ < t
      · rw [Set.indicator_of_mem (show ω ∈ E ∩ T from ⟨hE, ht_gt⟩)]
        have hvt_ge : (D_Y / mu) * (1 - Real.exp (-2 * mu * δ)) ≤
            (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) (by positivity)
        have hpdf_le : ProbabilityTheory.gaussianPDFReal
            (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
            (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) y_exit ≤ M := by
          rw [gaussianPDFReal_def, hvar_coe]
          have hexp_le : Real.exp (-(y_exit - ornsteinUhlenbeckMean mu 0 t y) ^ 2 /
              (2 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          calc (Real.sqrt (2 * Real.pi * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))))⁻¹ *
                Real.exp (-(y_exit - ornsteinUhlenbeckMean mu 0 t y) ^ 2 /
                  (2 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))))
              ≤ (Real.sqrt (2 * Real.pi * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))))⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ ≤ M := by
                rw [mul_one]
                exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvt_ge (by positivity)))
        linarith
      · have ht_le : t ≤ δ := not_lt.mp ht_gt
        rw [Set.indicator_of_notMem (fun h : ω ∈ E ∩ T ↦ ht_gt h.2), add_zero]
        have hm_close : |Real.exp (-mu * t) * y - y| < |y_exit - y| / 2 := by
          have h1 := hδ₁ (show dist t 0 < δ₁ by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
            exact lt_of_le_of_lt ht_le ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)))
          simpa [Real.dist_eq] using h1
        have hdist_ge : |y_exit - y| / 2 ≤ |y_exit - Real.exp (-mu * t) * y| := by
          have htri : |y_exit - y| ≤ |y_exit - Real.exp (-mu * t) * y| +
              |Real.exp (-mu * t) * y - y| := by
            simpa [sub_add_sub_cancel] using
              abs_add_le (y_exit - Real.exp (-mu * t) * y) (Real.exp (-mu * t) * y - y)
          linarith
        have hsq_ge : |y_exit - y| ^ 2 / 4 ≤ (y_exit - Real.exp (-mu * t) * y) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hdist_ge 2
          rw [div_pow, sq_abs (y_exit - Real.exp (-mu * t) * y)] at hsq
          linarith
        have hexp_le : Real.exp (-(y_exit - Real.exp (-mu * t) * y) ^ 2 /
            (2 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))))) ≤
            8 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) / |y_exit - y| ^ 2 := by
          set u := |y_exit - y| ^ 2 / (8 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))))
          have hu_pos : 0 < u := by positivity
          have hu_le : u ≤ (y_exit - Real.exp (-mu * t) * y) ^ 2 /
              (2 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          calc Real.exp (-(y_exit - Real.exp (-mu * t) * y) ^ 2 /
                (2 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t)))))
              ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by
                rw [neg_div]; exact neg_le_neg hu_le)
            _ = (Real.exp u)⁻¹ := Real.exp_neg u
            _ ≤ u⁻¹ := inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp u])
            _ = 8 * ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) / |y_exit - y| ^ 2 := by
                simp only [u, inv_div]
        have hpdf_le : ProbabilityTheory.gaussianPDFReal
            (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
            (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) y_exit ≤
            (8 / (|y_exit - y| ^ 2 * Real.sqrt (2 * Real.pi))) *
              Real.sqrt ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) := by
          rw [gaussianPDFReal_def, hvar_coe, ornsteinUhlenbeckMean_apply, sub_zero, zero_add]
          refine (mul_le_mul_of_nonneg_left hexp_le
            (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
          generalize (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) = v at hvt_pos ⊢
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv]
          have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvt_pos
          field_simp [hsq_pos.ne',
            (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne', hd_pos.ne']
          rw [Real.sq_sqrt hvt_pos.le]
        have hv_small : (8 / (|y_exit - y| ^ 2 * Real.sqrt (2 * Real.pi))) *
            Real.sqrt ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) < ε / 2 := by
          have h1 := hδ₂ (show dist t 0 < δ₂ by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
            exact lt_of_le_of_lt ht_le ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)))
          simp only [Real.dist_eq, mul_zero, Real.exp_zero, sub_self, Real.sqrt_zero,
            sub_zero] at h1
          rwa [abs_of_nonneg (by positivity)] at h1
        exact hpdf_le.trans hv_small.le
    · simp only [hE, ↓reduceIte]
      rw [Set.indicator_of_notMem (show ω ∉ E from hE),
        Set.indicator_of_notMem (fun h : ω ∈ E ∩ T ↦ hE h.1), add_zero]
  have hint_ub := integral_mono_ae hg_int
    (((integrable_const (ε / 2)).indicator hE_meas).add
      ((integrable_const M).indicator (hE_meas.inter hT_meas))) hdom
  simp only [Pi.add_apply] at hint_ub
  rw [← hrepr, integral_add ((integrable_const (ε / 2)).indicator hE_meas)
      ((integrable_const M).indicator (hE_meas.inter hT_meas)),
    integral_indicator_const _ hE_meas, integral_indicator_const _ (hE_meas.inter hT_meas),
    smul_eq_mul, smul_eq_mul, hprob_eq] at hint_ub
  rw [ouCondSplitPointwise_eq hD hL_pos hDY hmu s y_exit hx y,
    show (L / 2 + s.sign * (c * L)) / L = 1 / 2 + s.sign * c by field_simp [hL_pos.ne']]
  rw [div_lt_iff₀ hp_pos]
  have htail_mul : P.real (E ∩ T) * M < (ε / 2) * (1 / 2 + s.sign * c) :=
    (lt_div_iff₀ hM_pos).mp htail_L
  linarith

/-- **Small-domain mass concentration around initial state (`L → 0⁺`, `main.tex:348`, Fig. 2)**:
for fixed relative starting position `c ∈ (-1/2, 1/2)` and every radius `r > 0`, the conditional
splitting mass inside `(y - r, y + r)` tends to `1` as `L → 0⁺` (weak convergence to `δ_y`). -/
theorem tendsto_setIntegral_ouCondSplitPointwise_small_length {D D_Y mu : ℝ}
    (hD : 0 < D) (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide)
    {c : ℝ} (hc : c ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L ↦ ∫ y_exit in Ioo (y - r) (y + r),
      ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y) (𝓝[>] 0) (𝓝 1) := by
  let P := ProbabilityTheory.stdWienerInfinitePi
  have hp_pos : 0 < 1 / 2 + s.sign * c := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hc.1, hc.2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm_cont : ContinuousAt (fun t : ℝ ↦ Real.exp (-mu * t) * y) 0 :=
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
      continuousAt_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (hm_cont.tendsto.eventually (Metric.ball_mem_nhds (Real.exp (-mu * 0) * y) (half_pos hr)))
  have hv_cont : ContinuousAt (fun t : ℝ ↦ ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) /
      (r / 2) ^ 2) 0 :=
    (continuousAt_const.mul (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)))).div_const _
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (hv_cont.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have htail := (ouExitTail_small_length hD s hc hδ_pos).eventually
    (Iio_mem_nhds (show 0 < (ε / 2) * (1 / 2 + s.sign * c) by positivity))
  filter_upwards [self_mem_nhdsWithin, htail] with L hL htail_L
  have hL_pos : 0 < L := mem_Ioi.mp hL
  obtain ⟨hx, hτ_meas, hE_meas, hT_meas, hprob_eq⟩ :=
    brownianInterval_exit_setup hD hL_pos s hc δ
  have hcond_int_one := integral_ouCondSplitPointwise_eq_one hD hL_pos hDY hmu s hx y
  have hcond_integrable : Integrable (fun y_exit ↦ ouCondSplitPointwise D L D_Y mu s y_exit
      (c * L) y) volume := integrable_of_integral_eq_one hcond_int_one
  have hjoint_integrable : Integrable (fun y_exit ↦ ouJointSplit D L D_Y mu s y_exit
      (c * L) y) volume := by
    have hmul : (fun y_exit ↦ ouJointSplit D L D_Y mu s y_exit (c * L) y) =
        fun y_exit ↦ (1 / 2 + s.sign * c) * ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y :=
      funext fun y_exit ↦ by
        rw [ouCondSplitPointwise_eq hD hL_pos hDY hmu s y_exit hx y,
          show (L / 2 + s.sign * (c * L)) / L = 1 / 2 + s.sign * c by field_simp [hL_pos.ne'],
          mul_div_cancel₀ _ hp_pos.ne']
    rw [hmul]; exact hcond_integrable.const_mul _
  have hsplit_int : ∫ y_exit in Ioo (y - r) (y + r),
        ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y =
      1 - ∫ y_exit in (Ioo (y - r) (y + r))ᶜ,
        ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y := by
    have hadd :=
      integral_add_compl (isOpen_Ioo (a := y - r) (b := y + r)).measurableSet hcond_integrable
    rw [hcond_int_one] at hadd; linarith
  have hcompl_nn : 0 ≤ ∫ y_exit in (Ioo (y - r) (y + r))ᶜ,
      ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y :=
    setIntegral_nonneg isOpen_Ioo.measurableSet.compl fun y_exit _ ↦
      (ouCondSplitPointwise_pos hD hL_pos hDY hmu s y_exit hx y).le
  rw [hsplit_int, Real.dist_eq, show 1 - (∫ y_exit in (Ioo (y - r) (y + r))ᶜ,
      ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y) - 1 =
      -(∫ y_exit in (Ioo (y - r) (y + r))ᶜ,
      ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y) by ring,
    abs_neg, abs_of_nonneg hcompl_nn]
  have hcompl_eq : ∫ y_exit in (Ioo (y - r) (y + r))ᶜ,
        ouCondSplitPointwise D L D_Y mu s y_exit (c * L) y =
      (∫ y_exit in (Ioo (y - r) (y + r))ᶜ, ouJointSplit D L D_Y mu s y_exit (c * L) y) /
        (1 / 2 + s.sign * c) := by
    rw [← integral_div]
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet.compl fun y_exit _ ↦ ?_
    rw [ouCondSplitPointwise_eq hD hL_pos hDY hmu s y_exit hx y,
      show (L / 2 + s.sign * (c * L)) / L = 1 / 2 + s.sign * c by field_simp [hL_pos.ne']]
  rw [hcompl_eq, div_lt_iff₀ hp_pos]
  obtain ⟨_, hτ_pos_ae, _⟩ := wiener_ouTransitionPDF_bridge hD hL_pos hDY hmu s y hx y
  set E : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)}
  set T : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | δ < (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)}
  let A : Set ℝ := (Ioo (y - r) (y + r))ᶜ
  let G : (ℕ → C(unitInterval, ℝ)) → ℝ → ℝ≥0∞ := fun ω y_exit ↦
    if wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2) then
      ProbabilityTheory.gaussianPDF
        (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
          (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ) y)
        (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
          (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)) y_exit
    else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hmean_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        ProbabilityTheory.ornsteinUhlenbeckMean mu 0
          (((wienerExitTime (c * L) D L p.1).untopD 0 : ℝ≥0) : ℝ) y) := by
      have hm : Continuous (fun t : ℝ ↦ ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y) := by
        simp only [ornsteinUhlenbeckMean_def]
        exact continuous_const.add ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul continuous_const)
      exact hm.measurable.comp ((NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)).comp
        measurable_fst)
    have hvar_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
          (((wienerExitTime (c * L) D L p.1).untopD 0 : ℝ≥0) : ℝ)) := by
      have hv : Continuous (fun t : ℝ ↦
          ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) := by
        simp only [ornsteinUhlenbeckVar_def]
        exact continuous_real_toNNReal.comp (continuous_const.mul (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      exact hv.measurable.comp ((NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)).comp
        measurable_fst)
    have hpdf_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        ProbabilityTheory.gaussianPDF
          (ProbabilityTheory.ornsteinUhlenbeckMean mu 0
            (((wienerExitTime (c * L) D L p.1).untopD 0 : ℝ≥0) : ℝ) y)
          (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y))
            (((wienerExitTime (c * L) D L p.1).untopD 0 : ℝ≥0) : ℝ)) p.2) :=
      ProbabilityTheory.measurable_uncurry_gaussianPDF.comp
        (hmean_m.prodMk (hvar_m.prodMk measurable_snd))
    exact Measurable.ite (measurable_fst hE_meas) hpdf_m measurable_const
  have hofReal_eq : ENNReal.ofReal (∫ y_exit in A, ouJointSplit D L D_Y mu s y_exit (c * L) y) =
      ∫⁻ ω, (∫⁻ y_exit in A, G ω y_exit) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hjoint_integrable.integrableOn
      (Eventually.of_forall fun y_exit ↦ (ouJointSplit_pos hD hL_pos hDY hmu s y_exit hx y).le)]
    have hinner : ∀ y_exit : ℝ, ENNReal.ofReal (ouJointSplit D L D_Y mu s y_exit (c * L) y) =
        ∫⁻ ω, G ω y_exit ∂P := fun y_exit ↦ by
      obtain ⟨hg_int, _, hrepr⟩ :=
        wiener_ouTransitionPDF_bridge hD hL_pos hDY hmu s y_exit hx y
      rw [hrepr, ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun ω ↦ by
        dsimp only; split_ifs <;> [exact gaussianPDFReal_nonneg _ _ _; exact le_rfl])]
      refine lintegral_congr fun ω ↦ ?_
      dsimp only [G]
      split_ifs
      · rw [ProbabilityTheory.gaussianPDF_def]
      · exact ENNReal.ofReal_zero
    simp_rw [hinner]
    exact (lintegral_lintegral_swap hG_meas.aemeasurable).symm
  have hle_enn : ENNReal.ofReal (∫ y_exit in A, ouJointSplit D L D_Y mu s y_exit (c * L) y) ≤
      ENNReal.ofReal ((ε / 2) * (1 / 2 + s.sign * c) + P.real (E ∩ T)) := by
    rw [hofReal_eq]
    have hbound_ae : ∀ᵐ ω ∂P, (∫⁻ y_exit in A, G ω y_exit) ≤
        E.indicator (fun _ ↦ ENNReal.ofReal (ε / 2)) ω +
        (E ∩ T).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      filter_upwards [hτ_pos_ae] with ω ht_pos
      set t : ℝ := (((wienerExitTime (c * L) D L ω).untopD 0 : ℝ≥0) : ℝ)
      by_cases hE : wienerExitEval (c * L) D L ω = s.coord (-L / 2) (L / 2)
      · rw [Set.indicator_of_mem (show ω ∈ E from hE)]
        have hvar_coe : ((ProbabilityTheory.ornsteinUhlenbeckVar mu
            (Real.sqrt (2 * D_Y)) t : ℝ≥0) : ℝ) =
            (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) := by
          rw [coe_ornsteinUhlenbeckVar hmu ht_pos.le (Real.sqrt (2 * D_Y)),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y), mul_div_mul_left _ _ two_ne_zero]
        have hv_ne : ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t ≠ 0 := by
          intro hz
          have hpos : 0 < (D_Y / mu) * (1 - Real.exp (-2 * mu * t)) :=
            mul_pos (div_pos hDY hmu) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
          rw [hz, NNReal.coe_zero] at hvar_coe; linarith
        have hgauss_eq : ∫⁻ y_exit in A, G ω y_exit =
            ProbabilityTheory.gaussianReal (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
              (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t) A := by
          simp only [G, hE, ↓reduceIte]
          exact (ProbabilityTheory.gaussianReal_apply _ hv_ne A).symm
        rw [hgauss_eq]
        by_cases ht_gt : δ < t
        · rw [Set.indicator_of_mem (show ω ∈ E ∩ T from ⟨hE, ht_gt⟩)]
          exact (prob_le_one (μ := ProbabilityTheory.gaussianReal _ _)).trans le_add_self
        · have ht_le : t ≤ δ := not_lt.mp ht_gt
          rw [Set.indicator_of_notMem (fun h : ω ∈ E ∩ T ↦ ht_gt h.2), add_zero]
          have hm_close : |Real.exp (-mu * t) * y - y| < r / 2 := by
            have h1 := hδ₁ (show dist t 0 < δ₁ by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
              exact lt_of_le_of_lt ht_le ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)))
            simpa [Real.dist_eq] using h1
          have hsub : A ⊆ {z : ℝ |
              r / 2 ≤ |z - ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y|} := by
            intro z hz
            simp only [Set.mem_ofPred_eq]
            have hzr : r ≤ |z - y| := by
              by_contra hlt
              push Not at hlt
              exact hz (by rw [abs_lt] at hlt; constructor <;> linarith)
            rw [ornsteinUhlenbeckMean_apply, sub_zero, zero_add]
            have htri : |z - y| ≤
                |z - Real.exp (-mu * t) * y| + |Real.exp (-mu * t) * y - y| := by
              simpa [sub_add_sub_cancel] using
                abs_add_le (z - Real.exp (-mu * t) * y) (Real.exp (-mu * t) * y - y)
            linarith
          have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
            (μ := ProbabilityTheory.gaussianReal
              (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
              (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t))
            (ProbabilityTheory.memLp_id_gaussianReal 2) (half_pos hr)
          rw [show (∫ x : ℝ, id x ∂ProbabilityTheory.gaussianReal
              (ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y)
              (ProbabilityTheory.ornsteinUhlenbeckVar mu (Real.sqrt (2 * D_Y)) t)) =
              ProbabilityTheory.ornsteinUhlenbeckMean mu 0 t y from
              ProbabilityTheory.integral_id_gaussianReal,
            ProbabilityTheory.variance_id_gaussianReal, hvar_coe] at hcheb
          dsimp only [id_eq] at hcheb
          have hv_small : ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) / (r / 2) ^ 2 < ε / 2 := by
            have h1 := hδ₂ (show dist t 0 < δ₂ by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
              exact lt_of_le_of_lt ht_le ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)))
            simp only [Real.dist_eq, mul_zero, Real.exp_zero, sub_self, zero_div, sub_zero] at h1
            have hnn : 0 ≤ ((D_Y / mu) * (1 - Real.exp (-2 * mu * t))) / (r / 2) ^ 2 :=
              div_nonneg (mul_nonneg (by positivity)
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))) (sq_nonneg _)
            rwa [abs_of_nonneg hnn] at h1
          exact (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hv_small.le))
      · simp only [G, hE, ↓reduceIte, lintegral_zero]
        exact zero_le
    calc ∫⁻ ω, (∫⁻ y_exit in A, G ω y_exit) ∂P
        ≤ ∫⁻ ω, (E.indicator (fun _ ↦ ENNReal.ofReal (ε / 2)) ω +
            (E ∩ T).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
          lintegral_mono_ae hbound_ae
      _ = ENNReal.ofReal (ε / 2) * P E + P (E ∩ T) := by
          rw [lintegral_add_left (measurable_const.indicator hE_meas),
            lintegral_indicator_const hE_meas, lintegral_indicator_const (hE_meas.inter hT_meas),
            one_mul]
      _ = ENNReal.ofReal ((ε / 2) * (1 / 2 + s.sign * c) + P.real (E ∩ T)) := by
          rw [ENNReal.ofReal_add (by positivity) measureReal_nonneg,
            ENNReal.ofReal_mul (half_pos hε).le, ← hprob_eq, measureReal_def, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top P _),
            ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hle_real : ∫ y_exit in A, ouJointSplit D L D_Y mu s y_exit (c * L) y ≤
      (ε / 2) * (1 / 2 + s.sign * c) + P.real (E ∩ T) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  linarith

/-- Center specialization (`x = 0`) of small-domain concentration away from `y`
(`main.tex:348`). -/
theorem tendsto_ouCondSplitPointwise_center_small_length_ne {D D_Y mu : ℝ}
    (hD : 0 < D) (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) {y_exit y : ℝ}
    (hne : y_exit ≠ y) :
    Tendsto (fun L ↦ ouCondSplitPointwise D L D_Y mu s y_exit 0 y) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_ouCondSplitPointwise_small_length_ne hD hDY hmu s
    (show (0 : ℝ) ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) by constructor <;> norm_num) hne

/-- Center specialization (`x = 0`) of small-domain mass concentration around `y` (`main.tex:348`,
Fig. 2). -/
theorem tendsto_setIntegral_ouCondSplitPointwise_center_small_length {D D_Y mu : ℝ}
    (hD : 0 < D) (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L ↦ ∫ y_exit in Ioo (y - r) (y + r),
      ouCondSplitPointwise D L D_Y mu s y_exit 0 y) (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_setIntegral_ouCondSplitPointwise_small_length hD hDY hmu s
    (show (0 : ℝ) ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) by constructor <;> norm_num) y hr

end MehlerBridgeAndPositivity

/-! ### 6. Concrete Non-Vacuity Witness (Figure 2 Parameter Regime) -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on the Figure 2 parameter regime
(`D = 1, D_Y = 1, μ = 1, x = 0, y = 1, L = 1`, `main.tex:356--360`). -/
theorem exists_ou_splitting_witness :
    ouLengthScale 1 1 = 1 ∧
    ProbabilityTheory.ornsteinUhlenbeckGenerator 1 0 (Real.sqrt 2) (ouRightEig 1 1 2) 1 =
      -(2 : ℝ) * ouRightEig 1 1 2 1 ∧
    forwardDriftDiffusionOp 1 (fun z ↦ -1 * z) (ouLeftEig 1 1 1) 1 =
      -(1 : ℝ) * ouLeftEig 1 1 1 1 ∧
    (∫ y : ℝ, ouLeftEig 1 1 1 y * ouRightEig 1 1 1 y) = 1 ∧
    (∫ y : ℝ, ouLeftEig 1 1 1 y * ouRightEig 1 1 0 y) = 0 ∧
    0 < ouJointSplit 1 1 1 1 .left 1 0 1 ∧
    marginalSplit volume (ouJointSplit 1 1 1 1) .left 0 1 = 1 / 2 ∧
    (∫ y_exit : ℝ, ouCondSplitPointwise 1 1 1 1 .left y_exit 0 1) = 1 ∧
    Tendsto (fun L ↦ ouCondSplitPointwise 1 L 1 1 .left 1 0 1) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 1)) ∧
    condSplitPrior volume
        ((Measure.dirac 0).prod
          (ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure 1 0 (Real.sqrt 2)))
        (ouJointSplit 1 1 1 1) .left 1 =
      ProbabilityTheory.gaussianPDFReal 0 1 1 := by
  have hx : (0 : ℝ) ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) := by constructor <;> norm_num
  have h1 : (Real.toNNReal ((1 : ℝ) / 1)) = (1 : ℝ≥0) := by norm_num
  refine ⟨by norm_num [ouLengthScale_apply], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ouEigval_apply] using
      ornsteinUhlenbeckGenerator_ouRightEig (D_Y := 1) (mu := 1) zero_lt_one zero_lt_one 2 1
  · simpa [ouEigval_apply] using
      forwardDriftDiffusionOp_ouLeftEig (D_Y := 1) (mu := 1) zero_lt_one zero_lt_one 1 1
  · simpa using integral_ouLeftEig_mul_ouRightEig (D_Y := 1) (mu := 1) zero_lt_one zero_lt_one 1 1
  · simpa using integral_ouLeftEig_mul_ouRightEig (D_Y := 1) (mu := 1) zero_lt_one zero_lt_one 1 0
  · exact ouJointSplit_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one .left 1 hx 1
  · rw [marginalSplit_ouJointSplit zero_lt_one zero_lt_one zero_lt_one zero_lt_one .left hx 1]
    norm_num
  · exact integral_ouCondSplitPointwise_eq_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      .left hx 1
  · simpa [h1] using
      tendsto_ouCondSplitPointwise_center_large_length (D := 1) (D_Y := 1) (mu := 1)
        zero_lt_one zero_lt_one zero_lt_one .left 1 1
  · simpa [h1] using
      condSplitPrior_ouJointSplit_dirac (D := 1) (L := 1) (D_Y := 1) (mu := 1)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one .left 1 hx

end NonVacuityWitness

end Papers.arxiv_2508_07386

end
