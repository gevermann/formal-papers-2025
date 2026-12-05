/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2504_19428.SingleFounderSampling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital

/-!
# Near-Critical Linear Birth-Death Limits and Split-Time Parameter Matching

Formalizes the rescaled linear birth-death generator convergence to the Feller branching diffusion
generator `fellerDiffGenerator`, near-critical offspring mean/variance and total-rate asymptotics,
and exact algebraic parameter matching with the O'Connell and Harris-Johnston-Roberts two-sample
split-time formulas in Burden and Griffiths, *The Feller diffusion conditioned on a single
ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms in
`Papers.«arxiv-2504.19428»`.

## Main declarations

* Rescaled linear birth-death generator convergence:
  `Papers.«arxiv-2504.19428».bdRescaledGenerator`,
  `Papers.«arxiv-2504.19428».bdRescaledGenerator_def`,
  `Papers.«arxiv-2504.19428».bdRescaledGenerator_apply`,
  `Papers.«arxiv-2504.19428».tendsto_bdRescaledGenerator`.
* Near-critical birth-death offspring and total-rate asymptotics:
  `Papers.«arxiv-2504.19428».bdOffspringMean_isBigO_sq`,
  `Papers.«arxiv-2504.19428».bdOffspringVar_tendsto_one`,
  `Papers.«arxiv-2504.19428».bdTotalRate_isBigO`.
* Parameter matching with O'Connell and Harris-Johnston-Roberts split-time formulas:
  `Papers.«arxiv-2504.19428».fellerBeta_ratio_eq_hjr`,
  `Papers.«arxiv-2504.19428».fellerBeta_ratio_eq_oConnell`,
  `Papers.«arxiv-2504.19428».mrca_two_eq_hjr_oConnell`,
  `Papers.«arxiv-2504.19428».hjr_splitTime_printed_line1388_counterexample`.

## Source correspondence

* Section 2.2 (`\label{sec:DiffusionLimits}`, `\label{BDlimit}`):
  `bdRescaledGenerator`, `tendsto_bdRescaledGenerator`.
* Appendix C (`\label{sec:connectionOC_HJR}`, `\label{BDlimit}`, `\label{muOverTScaling}`,
  `\label{rTScaling}`, `\label{tab:HOparameters}`):
  `bdOffspringMean_isBigO_sq`, `bdOffspringVar_tendsto_one`, `bdTotalRate_isBigO`,
  `fellerBeta_ratio_eq_hjr`, `fellerBeta_ratio_eq_oConnell`, `mrca_two_eq_hjr_oConnell`.

## Formalization notes

* In Appendix C (`\label{rTScaling}`, line 1379 of `paper_SingleFounder_v56_arxiv.tex`), the birth
  and death rates are printed as $\hat\lambda(\mu) + \hat\mu(\mu)$ instead of
  $\hat\lambda(\epsilon) + \hat\mu(\epsilon)$, and line 1388 writes
  $\mathcal{S}^n_k(T) / T = t - T^{(n)}_{k + 1}$ rather than the dimensionless ratio
  $(t - T^{(n)}_{k + 1}) / t = 1 - s / t$ used in Table 1 (`\label{tab:HOparameters}`); see
  `hjr_splitTime_printed_line1388_counterexample`.
-/

public section

noncomputable section

open Asymptotics Filter Polynomial Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_2504_19428

/-! ### Rescaled Linear Birth-Death Generator Convergence -/

/-- Infinitesimal generator of the rescaled linear birth-death process
$X(t) = \epsilon M_\epsilon(t)$ with birth rate $\hat\lambda(\epsilon)$ and death rate
$\hat\mu(\epsilon)$:
$$(\mathcal{L}_\epsilon u)(x) = \frac{x}{\epsilon}\Big(\hat\lambda(\epsilon)\big(u(x + \epsilon) -
u(x)\big) + \hat\mu(\epsilon)\big(u(x - \epsilon) - u(x)\big)\Big).$$ -/
def bdRescaledGenerator (lam μ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x / ε) * (lam ε * (u (x + ε) - u x) + μ ε * (u (x - ε) - u x))

/-- Definitional unfolding of `bdRescaledGenerator`. -/
theorem bdRescaledGenerator_def (lam μ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) :
    bdRescaledGenerator lam μ ε u =
      fun x ↦ (x / ε) * (lam ε * (u (x + ε) - u x) + μ ε * (u (x - ε) - u x)) := (rfl)

/-- Pointwise evaluation of `bdRescaledGenerator`. -/
@[simp, grind =]
theorem bdRescaledGenerator_apply (lam μ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    bdRescaledGenerator lam μ ε u x =
      (x / ε) * (lam ε * (u (x + ε) - u x) + μ ε * (u (x - ε) - u x)) := (rfl)

private lemma tendsto_centralDiff_nhdsGT {v : ℝ → ℝ} {v' x : ℝ} (hv : HasDerivAt v v' x) :
    Tendsto (fun ε ↦ (v (x + ε) - v (x - ε)) / ε) (𝓝[>] 0) (𝓝 (2 * v')) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hv
  have hsub_ne : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
    fun _ hε ↦ mem_compl_singleton_iff.mpr (mem_Ioi.mp hε).ne'
  have hpos : Tendsto (fun ε : ℝ ↦ (v (x + ε) - v x) / ε) (𝓝[>] 0) (𝓝 v') := by
    refine (hslope.mono_left (nhdsWithin_mono 0 hsub_ne)).congr fun ε ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hneg_map : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (mem_Ioi.mp hε).ne'))
  have hneg : Tendsto (fun ε : ℝ ↦ (v x - v (x - ε)) / ε) (𝓝[>] 0) (𝓝 v') := by
    refine (hslope.comp hneg_map).congr fun ε ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg]; ring
  refine (hpos.add hneg).congr (fun ε ↦ by ring) |>.trans ?_
  rw [two_mul]

private lemma tendsto_secondDiff_nhdsGT {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    Tendsto (fun ε ↦ (u (x + ε) + u (x - ε) - 2 * u x) / ε ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv u) x)) := by
  have hu1 : Differentiable ℝ u :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) u from hu)).1
  have hu2 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  refine HasDerivAt.lhopital_zero_right_on_Ioo (a := 0) (b := 1)
    (f' := fun ε ↦ deriv u (x + ε) - deriv u (x - ε)) (g' := fun ε ↦ 2 * ε) zero_lt_one ?_ ?_ ?_
    ?_ ?_ ?_
  · intro ε _
    have h1 := (hu1 (x + ε)).hasDerivAt.comp ε ((hasDerivAt_id ε).const_add x)
    have h2 := (hu1 (x - ε)).hasDerivAt.comp ε ((hasDerivAt_id ε).const_sub x)
    convert (h1.add h2).sub_const (2 * u x) using 1
    · ext t; simp only [Pi.add_apply, Function.comp_apply]
    · ring
  · intro ε _
    simpa using hasDerivAt_pow 2 ε
  · intro ε hε
    exact mul_ne_zero two_ne_zero hε.1.ne'
  · have hc : Continuous (fun ε : ℝ ↦ u (x + ε) + u (x - ε) - 2 * u x) :=
      ((hu.continuous.comp (continuous_const.add continuous_id)).add
        (hu.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
    have h0 : u x + u x - 2 * u x = 0 := by ring
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hc := (tendsto_centralDiff_nhdsGT (hu2 x).hasDerivAt).div_const 2
    refine (hc.congr fun ε ↦ ?_).trans ?_
    · ring
    · rw [mul_div_cancel_left₀ _ two_ne_zero]

/-- Pointwise convergence of the rescaled linear birth-death generator `bdRescaledGenerator` to the
Feller branching diffusion generator `fellerDiffGenerator`: if
$\hat\lambda(\epsilon) = \frac{1}{2\epsilon} + \frac{\alpha}{2} + \mathcal{O}(\epsilon)$ and
$\hat\mu(\epsilon) = \frac{1}{2\epsilon} - \frac{\alpha}{2} + \mathcal{O}(\epsilon)$ as
$\epsilon \to 0^+$, then for every $C^2$ test function $u : \mathbb{R} \to \mathbb{R}$ and
$x \in \mathbb{R}$, $\lim_{\epsilon \to 0^+} (\mathcal{L}_\epsilon u)(x) = (\mathcal{L} u)(x)$. -/
theorem tendsto_bdRescaledGenerator {lam μ : ℝ → ℝ} {α : ℝ}
    (hlam : (fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)) =O[𝓝[>] 0] id)
    (hμ : (fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)) =O[𝓝[>] 0] id)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    Tendsto (fun ε ↦ bdRescaledGenerator lam μ ε u x) (𝓝[>] 0)
      (𝓝 (fellerDiffGenerator α u x)) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr1 : Tendsto (fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)) (𝓝[>] 0) (𝓝 0) :=
    hlam.trans_tendsto hid
  have hr2 : Tendsto (fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)) (𝓝[>] 0) (𝓝 0) :=
    hμ.trans_tendsto hid
  have hdiff_rate : Tendsto (fun ε ↦ (lam ε - μ ε) / 2) (𝓝[>] 0) (𝓝 (α / 2)) := by
    have hsub : Tendsto (fun ε ↦ ((lam ε - (1 / (2 * ε) + α / 2)) -
        (μ ε - (1 / (2 * ε) - α / 2)) + α) / 2) (𝓝[>] 0) (𝓝 (α / 2)) := by
      simpa using ((hr1.sub hr2).add (tendsto_const_nhds (x := α))).div_const 2
    exact hsub.congr fun ε ↦ by ring
  have hsum_rate : Tendsto (fun ε ↦ ε * (lam ε + μ ε)) (𝓝[>] 0) (𝓝 1) := by
    have hadd : Tendsto (fun ε ↦ 1 + ε * ((lam ε - (1 / (2 * ε) + α / 2)) +
        (μ ε - (1 / (2 * ε) - α / 2)))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul (hr1.add hr2))
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']; ring
  have hu1 : Differentiable ℝ u :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) u from hu)).1
  have hterm2 : Tendsto (fun ε ↦ (x / 2) * (ε * (lam ε + μ ε)) *
      ((u (x + ε) + u (x - ε) - 2 * u x) / ε ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * x * deriv (deriv u) x)) := by
    have h := (hsum_rate.const_mul (x / 2)).mul (tendsto_secondDiff_nhdsGT hu x)
    convert h using 2; ring
  have hterm1 : Tendsto (fun ε ↦ x * ((lam ε - μ ε) / 2) *
      ((u (x + ε) - u (x - ε)) / ε)) (𝓝[>] 0) (𝓝 (α * x * deriv u x)) := by
    have h := (hdiff_rate.const_mul x).mul (tendsto_centralDiff_nhdsGT (hu1 x).hasDerivAt)
    convert h using 2; ring
  rw [fellerDiffGenerator_def]
  refine (hterm2.add hterm1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [bdRescaledGenerator_apply]
  field_simp [hε.ne']; ring

/-! ### Near-Critical Birth-Death Asymptotics and Split-Time Parameter Matching -/

/-- Near-critical birth-death offspring mean expansion: if
$\hat\lambda(\epsilon) = \frac{1}{2\epsilon} + \frac{\alpha}{2} + \mathcal{O}(\epsilon)$ and
$\hat\mu(\epsilon) = \frac{1}{2\epsilon} - \frac{\alpha}{2} + \mathcal{O}(\epsilon)$ as
$\epsilon \to 0^+$, then
$$\frac{2\hat\lambda(\epsilon)}{\hat\lambda(\epsilon) + \hat\mu(\epsilon)} =
1 + \alpha\epsilon + \mathcal{O}(\epsilon^2) \qquad (\epsilon \to 0^+).$$ -/
theorem bdOffspringMean_isBigO_sq {lam μ : ℝ → ℝ} {α : ℝ}
    (hlam : (fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)) =O[𝓝[>] 0] id)
    (hμ : (fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)) =O[𝓝[>] 0] id) :
    (fun ε ↦ 2 * lam ε / (lam ε + μ ε) - (1 + α * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  let r₁ : ℝ → ℝ := fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)
  let r₂ : ℝ → ℝ := fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)
  have hr_sum : (fun ε ↦ r₁ ε + r₂ ε) =O[𝓝[>] 0] id := hlam.add hμ
  have hmul_sum : (fun ε ↦ ε * (r₁ ε + r₂ ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    ((isBigO_refl (id : ℝ → ℝ) (𝓝[>] 0)).mul hr_sum).congr_right fun ε ↦ by simp [sq]
  have hmul_sub : (fun ε ↦ ε * (r₁ ε - r₂ ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    ((isBigO_refl (id : ℝ → ℝ) (𝓝[>] 0)).mul (hlam.sub hμ)).congr_right fun ε ↦ by simp [sq]
  have hmul_cube : (fun ε ↦ α * ε ^ 2 * (r₁ ε + r₂ ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    have hlim_zero : Tendsto (fun ε ↦ r₁ ε + r₂ ε) (𝓝[>] 0) (𝓝 0) :=
      hr_sum.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    exact ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0)).mul
      ((hlim_zero.const_mul α).isBigO_one ℝ)).congr (fun ε ↦ by ring) (fun ε ↦ by ring)
  have hnum : (fun ε ↦ ε * (r₁ ε - r₂ ε) - α * ε ^ 2 * (r₁ ε + r₂ ε)) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := hmul_sub.sub hmul_cube
  have hden_tend : Tendsto (fun ε ↦ 1 + ε * (r₁ ε + r₂ ε)) (𝓝[>] 0) (𝓝 1) := by
    have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hmul_sum.trans_tendsto hsq)
  have hden_ge : ∀ᶠ ε in 𝓝[>] 0, (1 / 2 : ℝ) ≤ 1 + ε * (r₁ ε + r₂ ε) :=
    hden_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  obtain ⟨C, hC⟩ := hnum
  refine ⟨2 * max C 0, ?_⟩
  filter_upwards [hC, hden_ge, self_mem_nhdsWithin] with ε hε hden (hε_pos : 0 < ε)
  have hden_pos : 0 < 1 + ε * (r₁ ε + r₂ ε) := by linarith
  have hlam_eq : lam ε = 1 / (2 * ε) + α / 2 + r₁ ε := by dsimp [r₁]; ring
  have hμ_eq : μ ε = 1 / (2 * ε) - α / 2 + r₂ ε := by dsimp [r₂]; ring
  have hsum_eq : lam ε + μ ε = (1 + ε * (r₁ ε + r₂ ε)) / ε := by
    rw [hlam_eq, hμ_eq]; field_simp [hε_pos.ne']; ring
  have halg : 2 * lam ε / (lam ε + μ ε) - (1 + α * ε) =
      (ε * (r₁ ε - r₂ ε) - α * ε ^ 2 * (r₁ ε + r₂ ε)) / (1 + ε * (r₁ ε + r₂ ε)) := by
    rw [hsum_eq, hlam_eq]; field_simp [hε_pos.ne', hden_pos.ne']; ring
  rw [halg, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  rw [Real.norm_eq_abs] at hε ⊢
  calc
    |ε * (r₁ ε - r₂ ε) - α * ε ^ 2 * (r₁ ε + r₂ ε)| / (1 + ε * (r₁ ε + r₂ ε))
      ≤ (max C 0 * |ε ^ 2|) / (1 / 2 : ℝ) := div_le_div₀ (by positivity)
        (hε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))) (by norm_num) hden
    _ = 2 * max C 0 * |ε ^ 2| := by ring

/-- Near-critical birth-death offspring variance limit: under the same near-critical scaling as
`bdOffspringMean_isBigO_sq`, the offspring variance
$\mathrm{Var}_\epsilon(L) = 4\hat\lambda(\epsilon)\hat\mu(\epsilon) /
(\hat\lambda(\epsilon) + \hat\mu(\epsilon))^2$ converges to $1$ as $\epsilon \to 0^+$. -/
theorem bdOffspringVar_tendsto_one {lam μ : ℝ → ℝ} {α : ℝ}
    (hlam : (fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)) =O[𝓝[>] 0] id)
    (hμ : (fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)) =O[𝓝[>] 0] id) :
    Tendsto (fun ε ↦ 4 * lam ε * μ ε / (lam ε + μ ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hsq_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hdiff_zero : Tendsto (fun ε ↦ 2 * lam ε / (lam ε + μ ε) - (1 + α * ε)) (𝓝[>] 0) (𝓝 0) :=
    (bdOffspringMean_isBigO_sq hlam hμ).trans_tendsto hsq_zero
  have hlin : Tendsto (fun ε ↦ 1 + α * ε) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ ↦ 1 + α * ε) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmean : Tendsto (fun ε ↦ 2 * lam ε / (lam ε + μ ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hdiff_zero.add hlin
  have hvar : Tendsto (fun ε ↦ (2 * lam ε / (lam ε + μ ε)) *
      (2 - 2 * lam ε / (lam ε + μ ε))) (𝓝[>] 0) (𝓝 1) := by
    have h := hmean.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hmean)
    norm_num at h; exact h
  have hsum_ne : ∀ᶠ ε in 𝓝[>] 0, lam ε + μ ε ≠ 0 := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun ε ↦ ε * (lam ε - (1 / (2 * ε) + α / 2) +
        (μ ε - (1 / (2 * ε) - α / 2)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul ((hlam.add hμ).trans_tendsto hid)
    have hpos_ev : ∀ᶠ ε in 𝓝[>] 0, (0 : ℝ) <
        1 + ε * (lam ε - (1 / (2 * ε) + α / 2) + (μ ε - (1 / (2 * ε) - α / 2))) := by
      have h1 : Tendsto (fun ε ↦ 1 + ε * (lam ε - (1 / (2 * ε) + α / 2) +
          (μ ε - (1 / (2 * ε) - α / 2)))) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hmul
      exact h1.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with ε hpos (hε : 0 < ε)
    have heq : lam ε + μ ε =
        (1 + ε * (lam ε - (1 / (2 * ε) + α / 2) + (μ ε - (1 / (2 * ε) - α / 2)))) / ε := by
      field_simp [hε.ne']; ring
    rw [heq]; exact div_ne_zero hpos.ne' hε.ne'
  refine hvar.congr' ?_
  filter_upwards [hsum_ne] with ε hne; field_simp [hne]; ring

/-- Near-critical total branching rate scaling: under the same near-critical scaling as
`bdOffspringMean_isBigO_sq`, $(\hat\lambda(\epsilon) + \hat\mu(\epsilon))\,t =
t / \epsilon + \mathcal{O}(\epsilon)$ as $\epsilon \to 0^+$. -/
theorem bdTotalRate_isBigO {lam μ : ℝ → ℝ} {α : ℝ} (t : ℝ)
    (hlam : (fun ε ↦ lam ε - (1 / (2 * ε) + α / 2)) =O[𝓝[>] 0] id)
    (hμ : (fun ε ↦ μ ε - (1 / (2 * ε) - α / 2)) =O[𝓝[>] 0] id) :
    (fun ε ↦ (lam ε + μ ε) * t - t / ε) =O[𝓝[>] 0] id := by
  have h := (hlam.add hμ).const_mul_left t
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne']; ring

/-- Algebraic parameter matching between `fellerBeta α s / fellerBeta α t` and the
Harris-Johnston-Roberts parameterization $r\mu = \alpha t$, $s_{\mathrm{HJR}} = 1 - s / t$ for
$\alpha \ne 0$ and $0 < s < t$. -/
theorem fellerBeta_ratio_eq_hjr {α s t : ℝ} (hα : α ≠ 0) (hs : 0 < s) (hst : s < t) :
    let s_HJR := 1 - s / t
    let rmu := α * t
    fellerBeta α s / fellerBeta α t =
      (Real.exp (rmu * (1 - s_HJR)) - 1) / (Real.exp rmu - 1) := by
  have ht : 0 < t := lt_trans hs hst; dsimp only
  rw [show α * t * (1 - (1 - s / t)) = α * s by field_simp [ht.ne']; ring,
    fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα,
    div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hα)]

/-- Algebraic parameter matching between `fellerBeta α s / fellerBeta α t` and O'Connell's
parameter $q_r = (e^{-r\mu s_{\mathrm{HJR}}} - e^{-r\mu}) / (1 - e^{-r\mu})$ with $r\mu = \alpha t$
and $s_{\mathrm{HJR}} = 1 - s / t$ for $\alpha \ne 0$ and $0 < s < t$. -/
theorem fellerBeta_ratio_eq_oConnell {α s t : ℝ} (hα : α ≠ 0) (hs : 0 < s) (hst : s < t) :
    let s_HJR := 1 - s / t
    let rmu := α * t
    fellerBeta α s / fellerBeta α t =
      (Real.exp (-(rmu * s_HJR)) - Real.exp (-rmu)) / (1 - Real.exp (-rmu)) := by
  have ht : 0 < t := lt_trans hs hst
  rw [fellerBeta_ratio_eq_hjr hα hs hst]; dsimp only
  have hden1 : Real.exp (α * t) - 1 ≠ 0 := fun h ↦ by
    have := Real.exp_injective (by linarith [Real.exp_zero] : Real.exp (α * t) = Real.exp 0)
    rcases mul_eq_zero.mp this with rfl | ht0
    · exact hα rfl
    · exact ht.ne' ht0
  have hden2 : 1 - Real.exp (-(α * t)) ≠ 0 := fun h ↦ by
    have := Real.exp_injective (by linarith [Real.exp_zero] : Real.exp (-(α * t)) = Real.exp 0)
    rcases mul_eq_zero.mp (show α * t = 0 by linarith) with rfl | ht0
    · exact hα rfl
    · exact ht.ne' ht0
  have hmul1 : Real.exp (α * t) * Real.exp (-(α * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul2 : Real.exp (α * t) * Real.exp (-(α * t * (1 - s / t))) =
      Real.exp (α * t * (1 - (1 - s / t))) := by rw [← Real.exp_add]; congr 1; ring
  rw [div_eq_div_iff hden1 hden2]
  refine mul_right_cancel₀ (Real.exp_pos (α * t)).ne' ?_
  calc
    (Real.exp (α * t * (1 - (1 - s / t))) - 1) * (1 - Real.exp (-(α * t))) * Real.exp (α * t)
      = (Real.exp (α * t * (1 - (1 - s / t))) - 1) *
          (Real.exp (α * t) - Real.exp (α * t) * Real.exp (-(α * t))) := by ring
    _ = (Real.exp (α * t) * Real.exp (-(α * t * (1 - s / t))) -
          Real.exp (α * t) * Real.exp (-(α * t))) * (Real.exp (α * t) - 1) := by rw [hmul1, hmul2]
    _ = _ := by ring

/-- Equivalence between the $n = 2$ unconditioned single-founder MRCA distribution
`singleFounderUncondSampleAncestorProb α t s 2 1` and the O'Connell / Harris-Johnston-Roberts
split-time formula for $\alpha \ne 0$ and $0 < s < t$, with $r\mu = \alpha t$ and
$s_{\mathrm{HJR}} = 1 - s / t$. -/
theorem mrca_two_eq_hjr_oConnell {α s t : ℝ} (hα : α ≠ 0) (hs : 0 < s) (hst : s < t) :
    let s_HJR := 1 - s / t
    let rmu := α * t
    singleFounderUncondSampleAncestorProb α t s 2 1 =
      2 * ((Real.exp (rmu * (1 - s_HJR)) - 1) / (Real.exp (rmu * (1 - s_HJR)) - Real.exp rmu)) +
        2 * ((Real.exp rmu - 1) * (Real.exp (rmu * (1 - s_HJR)) - 1) /
          (Real.exp (rmu * (1 - s_HJR)) - Real.exp rmu) ^ 2) *
          Real.log ((Real.exp rmu - 1) / (Real.exp (rmu * (1 - s_HJR)) - 1)) := by
  have ht : 0 < t := lt_trans hs hst
  rw [theorem_uncondSample_mrca_two α hs hst]; dsimp only
  rw [show α * t * (1 - (1 - s / t)) = α * s by field_simp [ht.ne']; ring,
    fellerBeta_of_ne_zero hα s, fellerBeta_of_ne_zero hα t]
  have h2α : (2 : ℝ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
  rw [div_div_div_cancel_right₀ h2α]
  have hdiff_ne : Real.exp (α * s) - Real.exp (α * t) ≠ 0 := fun h ↦ by
    have := Real.exp_injective (sub_eq_zero.mp h)
    rcases mul_eq_zero.mp (show α * (t - s) = 0 by linarith) with rfl | hts
    · exact hα rfl
    · exact (sub_pos.mpr hst).ne' hts
  rw [show (Real.exp (α * s) - 1) / (2 * α) - (Real.exp (α * t) - 1) / (2 * α) =
      (Real.exp (α * s) - Real.exp (α * t)) / (2 * α) by field_simp [h2α]; ring]
  field_simp [h2α, hdiff_ne]

/-- Concrete witness at $\alpha = 1$, $t = 2$, and $s = 3 / 2 \in (0, t)$ showing that substituting
the unscaled time difference $s_{\mathrm{unscaled}} = t - s = 1 / 2 \in (0, 1)$ in place of the
dimensionless ratio $s_{\mathrm{HJR}} = 1 - s / t = 1 / 4$ into the two-sample split-time
expression disagrees strictly with `singleFounderUncondSampleAncestorProb 1 2 (3 / 2) 2 1`. -/
theorem hjr_splitTime_printed_line1388_counterexample :
    let α : ℝ := 1
    let t : ℝ := 2
    let s : ℝ := 3 / 2
    let s_unscaled : ℝ := t - s
    let rmu : ℝ := α * t
    s_unscaled ∈ Set.Ioo 0 1 ∧
      singleFounderUncondSampleAncestorProb α t s 2 1 ≠
        2 * ((Real.exp (rmu * (1 - s_unscaled)) - 1) /
            (Real.exp (rmu * (1 - s_unscaled)) - Real.exp rmu)) +
          2 * ((Real.exp rmu - 1) * (Real.exp (rmu * (1 - s_unscaled)) - 1) /
            (Real.exp (rmu * (1 - s_unscaled)) - Real.exp rmu) ^ 2) *
            Real.log ((Real.exp rmu - 1) / (Real.exp (rmu * (1 - s_unscaled)) - 1)) := by
  intro α t s s_unscaled rmu
  refine ⟨by norm_num [s_unscaled, t, s], ?_⟩
  have heq_s1 : singleFounderUncondSampleAncestorProb 1 2 1 2 1 =
      2 * ((Real.exp (rmu * (1 - s_unscaled)) - 1) /
          (Real.exp (rmu * (1 - s_unscaled)) - Real.exp rmu)) +
        2 * ((Real.exp rmu - 1) * (Real.exp (rmu * (1 - s_unscaled)) - 1) /
          (Real.exp (rmu * (1 - s_unscaled)) - Real.exp rmu) ^ 2) *
          Real.log ((Real.exp rmu - 1) / (Real.exp (rmu * (1 - s_unscaled)) - 1)) := by
    have h1 := mrca_two_eq_hjr_oConnell (α := (1 : ℝ)) (s := (1 : ℝ)) (t := (2 : ℝ))
      one_ne_zero (by norm_num) (by norm_num)
    dsimp only [s_unscaled, rmu, α, t, s] at h1 ⊢
    convert h1 using 2 <;> norm_num
  rw [← heq_s1]
  have hval : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      singleFounderUncondSampleAncestorProb 1 2 x 2 1 =
        ∑' l : ℕ, samplingAncestorProb 2 (l + 1) 1 *
          ((fellerBeta 1 x / fellerBeta 1 2) * (1 - fellerBeta 1 x / fellerBeta 1 2) ^ l) := by
    intro x hx
    rw [theorem_uncondSample_mrca_two 1 hx.1 hx.2,
      samplingAncestorProb_geom_two_ratio (fellerBeta_pos 1 hx.1)
        (strictMonoOn_fellerBeta 1 hx.1 two_pos hx.2)]
  let q : ℝ → ℝ := fun x ↦ 1 - fellerBeta 1 x / fellerBeta 1 2
  have hseries : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      HasSum (fun m : ℕ ↦ 2 * q x ^ (m + 1) / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)))
        (1 - singleFounderUncondSampleAncestorProb 1 2 x 2 1) := by
    intro x hx
    have hβx := fellerBeta_pos 1 hx.1
    have hβ2 := fellerBeta_pos 1 two_pos
    have hr0 : 0 < fellerBeta 1 x / fellerBeta 1 2 := div_pos hβx hβ2
    have hr1 : fellerBeta 1 x / fellerBeta 1 2 < 1 := fellerBeta_div_fellerBeta_lt_one 1 hx.1 hx.2
    have hq0 : 0 < q x := sub_pos.mpr hr1
    have hq1 : q x < 1 := by dsimp only [q]; linarith
    have hsA : HasSum (fun l : ℕ ↦ 2 * q x ^ l / ((l + 2 : ℕ) : ℝ))
        (singleFounderUncondSampleAncestorProb 1 2 x 2 1 / (1 - q x)) := by
      have hsum_eq : singleFounderUncondSampleAncestorProb 1 2 x 2 1 =
          2 * (fellerBeta 1 x / fellerBeta 1 2) / (fellerBeta 1 x / fellerBeta 1 2 - 1) +
            2 * (fellerBeta 1 x / fellerBeta 1 2) / (fellerBeta 1 x / fellerBeta 1 2 - 1) ^ 2 *
              Real.log (1 / (fellerBeta 1 x / fellerBeta 1 2)) := by
        rw [hval x hx, tsum_samplingAncestorProb_geom_two hr0 hr1]
      have hbase := (hasSum_samplingAncestorProb_geom_two hr0 hr1).div_const
        (fellerBeta 1 x / fellerBeta 1 2)
      rw [← hsum_eq] at hbase
      rw [show 1 - q x = fellerBeta 1 x / fellerBeta 1 2 by dsimp [q]; ring]
      refine hbase.congr_fun fun l ↦ ?_
      rw [samplingAncestorProb_of_mem le_rfl (Nat.succ_le_succ (Nat.zero_le l)) (by norm_num)]
      simp only [Nat.choose_one_right, Nat.factorial_two, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_ofNat]
      have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hl2 : ((l + 1 : ℕ) : ℝ) + 1 = ((l + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hl2]
      have hl2_ne : ((l + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [q]
      field_simp [hr0.ne', hl1, hl2_ne]
    have hs1 := (hasSum_nat_add_iff' 1).mpr hsA
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.zero_add, Nat.cast_ofNat]
      at hs1
    have hs2 : HasSum (fun m : ℕ ↦ 2 * q x ^ (m + 1) / ((m + 2 : ℕ) : ℝ))
        (q x * (singleFounderUncondSampleAncestorProb 1 2 x 2 1 / (1 - q x))) := by
      refine (hsA.mul_left (q x)).congr_fun fun m ↦ ?_
      rw [pow_succ']; ring
    have hdiff := hs2.sub hs1
    have hrhs_eq : q x * (singleFounderUncondSampleAncestorProb 1 2 x 2 1 / (1 - q x)) -
        (singleFounderUncondSampleAncestorProb 1 2 x 2 1 / (1 - q x) - 2 * 1 / 2) =
        1 - singleFounderUncondSampleAncestorProb 1 2 x 2 1 := by
      have h1q : 1 - q x ≠ 0 := by linarith
      field_simp [h1q]; ring
    rw [hrhs_eq] at hdiff
    refine hdiff.congr_fun fun m ↦ ?_
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm12 : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hm12]
    field_simp [hm2, hm3]
    push_cast
    ring
  have hq_lt : q (3 / 2) < q 1 := by
    dsimp only [q]
    have hmono := strictMonoOn_fellerBeta 1 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) < 3 / 2)
    have hdiv := div_lt_div_of_pos_right hmono (fellerBeta_pos 1 two_pos)
    linarith
  have hq32_pos : 0 < q (3 / 2) :=
    sub_pos.mpr (fellerBeta_div_fellerBeta_lt_one 1 (by norm_num) (by norm_num))
  have hs_32 := hseries (3 / 2) (by norm_num)
  have hs_1 := hseries 1 (by norm_num)
  have hsub_ser := hs_1.sub hs_32
  have hpos_diff : 0 < (1 - singleFounderUncondSampleAncestorProb 1 2 1 2 1) -
      (1 - singleFounderUncondSampleAncestorProb 1 2 (3 / 2) 2 1) := by
    rw [← hsub_ser.tsum_eq]
    have h0_pos : 0 < 2 * q 1 ^ 1 / (((0 + 2 : ℕ) : ℝ) * ((0 + 3 : ℕ) : ℝ)) -
        2 * q (3 / 2) ^ 1 / (((0 + 2 : ℕ) : ℝ) * ((0 + 3 : ℕ) : ℝ)) := by
      norm_num; linarith
    have hnn : ∀ m : ℕ, 0 ≤ 2 * q 1 ^ (m + 1) / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) -
        2 * q (3 / 2) ^ (m + 1) / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := fun m ↦ by
      have hp_le : q (3 / 2) ^ (m + 1) ≤ q 1 ^ (m + 1) :=
        pow_le_pow_left₀ hq32_pos.le hq_lt.le (m + 1)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp_le zero_le_two) (by positivity))
    rw [hsub_ser.summable.tsum_eq_zero_add]
    exact add_pos_of_pos_of_nonneg h0_pos (tsum_nonneg fun m ↦ hnn (m + 1))
  linarith

end Papers.arxiv_2504_19428

end
