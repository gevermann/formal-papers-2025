module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11069.ErgodicExponential
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Standing Averaging Setup, Scaled Mollifier Calculus, and Neumann Operator Inversion

This module formalizes in Lean under standard Lean axioms the standing Section 3 averaging setup,
automatic `C¹` and ergodic-mean regularity of averaged vector fields, uniformly remotely almost
periodic (`RAP`) composition and operator helpers, radial ball retraction and scaled smooth
convolution calculus, Neumann operator inversion `(1 + T)⁻¹`, and a concrete two-dimensional
benchmark system from Diego Jaure and Christopher Maulén, *Existence and uniqueness of Remotely
Almost Periodic solutions of differential equations and applications* (`arXiv:2509.11069v1`).

## Main declarations

- `Papers.arxiv_2509_11069.AveragingSetup`: standing regularity, uniform remote almost
  periodicity, uniform parameter-limit hypotheses (`f_ν → f_0` and `D_x f_ν → D_x f_0` as
  `ν → 0⁺`), and uniform ergodic mean `HasUniformMeanOn` on `Metric.closedBall 0 r_dom`.
- `Papers.arxiv_2509_11069.AveragingSetup.contDiffOn_avg`,
  `Papers.arxiv_2509_11069.AveragingSetup.hasErgodicMean_fderiv_zero`,
  `Papers.arxiv_2509_11069.AveragingSetup.isUniformlyRAPOn_fderiv`: automatic `C¹` regularity
  of the averaged vector field `f_avg` on `Metric.ball 0 r_dom`, ergodic-mean identity for
  `fderiv ℝ f_avg`, and uniform `RAP` regularity of spatial derivatives on closed sub-balls.
- `Papers.arxiv_2509_11069.retractBall`, `Papers.arxiv_2509_11069.scaledConv`,
  `Papers.arxiv_2509_11069.iteratedFDeriv_scaledConv_rap_and_ergodic`: radial ball retraction,
  scaled smooth Bochner convolution, and iterated spatial derivative `RAP`/ergodic preservation.
- `Papers.arxiv_2509_11069.invOneAdd`, `Papers.arxiv_2509_11069.hasFDerivAt_invOneAdd_comp`:
  Neumann operator inversion `(1 + T)⁻¹` on `E →L[ℝ] E` for `‖T‖ ≤ 1 / 2` and Fréchet derivative
  estimates.
- `Papers.arxiv_2509_11069.averagingSetup_twoDim_benchmark`: concrete two-dimensional
  periodic-plus-decaying non-autonomous system inhabiting `AveragingSetup`.

## Source correspondence

- Section 3, lines 632–653: standing hypotheses for `dx/dt = ν f_ν(t, x)` and averaged vector
  field `f_0(x)`.
- Section 3, lines 759–845: mollification and operator-inversion
  prerequisites for the Bogolyubov–Mitropolsky averaging transformation.

## Formalization Notes

- In Section 3, line 635 of `arXiv:2509.11069v1`, the standing assumption is written with right
  hand side `0` (`f_ν(t, x) → 0` and `(∂f_ν/∂x)(t, x) → 0` as `ν → 0`), whereas lines 651–653
  and 910–911 require convergence of `f_ν` and `∂f_ν/∂x` to the unperturbed family `f_0` and
  `∂f_0/∂x` as `ν → 0⁺`, together with uniform ergodic convergence to `f_avg`; `AveragingSetup`
  encodes this repaired formulation (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2509_11069

open MeasureTheory
open scoped ContDiff Convolution NNReal Topology

/-! ### Standing averaging setup and automatic regularity of `f_avg` and `fderiv` -/

/-- Standing Section 3 hypotheses for the parameter-dependent non-autonomous system
`dx/dt = ν • f t x ν` on `Metric.closedBall 0 r_dom × [0, ν_max]` with uniform ergodic mean
`f_avg` at `ν = 0`. -/
structure AveragingSetup {n : ℕ} (r_dom ν_max : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Positivity of the spatial domain radius `r_dom`. -/
  r_pos : 0 < r_dom
  /-- Positivity of the parameter upper bound `ν_max`. -/
  ν_pos : 0 < ν_max
  /-- Joint continuity of `(t, x, ν) ↦ f t x ν` on `ℝ × Metric.closedBall 0 r_dom × [0, ν_max]`. -/
  cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 p.2.1 p.2.2)
    (Set.univ ×ˢ Metric.closedBall 0 r_dom ×ˢ Set.Icc 0 ν_max)
  /-- Uniform remote almost periodicity of `(t, x) ↦ f t x ν` on `Metric.closedBall 0 r_dom`. -/
  rap : ∀ ν ∈ Set.Icc 0 ν_max,
    IsUniformlyRAPOn (Metric.closedBall 0 r_dom) (fun t x ↦ f t x ν)
  /-- Spatial Fréchet differentiability of `z ↦ f t z ν` on `Metric.ball 0 r_dom`. -/
  diff_on : ∀ t : ℝ, ∀ ν ∈ Set.Icc 0 ν_max, ∀ x ∈ Metric.ball 0 r_dom,
    DifferentiableAt ℝ (fun z ↦ f t z ν) x
  /-- Spatial equicontinuity of `fderiv ℝ (fun z ↦ f t z ν)` uniformly in `t ∈ ℝ`. -/
  fderiv_equi : ∀ ν ∈ Set.Icc 0 ν_max, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
    ∀ x ∈ Metric.ball 0 r_dom, ∀ y ∈ Metric.ball 0 r_dom,
      ‖x - y‖ ≤ δ → ‖fderiv ℝ (fun z ↦ f t z ν) x - fderiv ℝ (fun z ↦ f t z ν) y‖ ≤ ε
  /-- Uniform convergence `f t x ν → f t x 0` as `ν → 0⁺` on `ℝ × Metric.closedBall 0 r_dom`. -/
  tendsto_f : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν_max, ν < δ →
    ∀ t : ℝ, ∀ x ∈ Metric.closedBall 0 r_dom, ‖f t x ν - f t x 0‖ ≤ ε
  /-- Uniform convergence of spatial derivatives `D_x f_ν → D_x f_0` as `ν → 0⁺` on
  `ℝ × Metric.ball 0 r_dom`. -/
  tendsto_fderiv : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν_max, ν < δ →
    ∀ t : ℝ, ∀ x ∈ Metric.ball 0 r_dom,
      ‖fderiv ℝ (fun z ↦ f t z ν) x - fderiv ℝ (fun z ↦ f t z 0) x‖ ≤ ε
  /-- Uniform ergodic mean convergence of `(t, x) ↦ f t x 0` to `f_avg` on
  `Metric.closedBall 0 r_dom`. -/
  mean : HasUniformMeanOn (Metric.closedBall 0 r_dom) (fun t x ↦ f t x 0) f_avg

section AveragingSetupAPI

variable {n : ℕ} {r_dom ν_max : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- `0` belongs to `[0, ν_max]` under `AveragingSetup`. -/
lemma AveragingSetup.zero_mem_Icc (h : AveragingSetup r_dom ν_max f f_avg) :
    (0 : ℝ) ∈ Set.Icc 0 ν_max := ⟨le_rfl, h.ν_pos.le⟩

/-- Nonnegative norm bound for `f · · ν` on `ℝ × Metric.closedBall 0 r_dom`. -/
lemma AveragingSetup.exists_nonneg_bound (h : AveragingSetup r_dom ν_max f f_avg)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max) :
    ∃ B ≥ 0, ∀ t : ℝ, ∀ x ∈ Metric.closedBall 0 r_dom, ‖f t x ν‖ ≤ B := by
  rcases (h.rap ν hν).1 with ⟨C, hC⟩
  exact ⟨max 0 C, le_max_left 0 C, fun t x hx ↦ (hC t x hx).trans (le_max_right 0 C)⟩

/-- Uniform continuity of the averaged vector field `f_avg` on `Metric.closedBall 0 r_dom`. -/
theorem AveragingSetup.uniformContinuousOn_avg (h : AveragingSetup r_dom ν_max f f_avg) :
    UniformContinuousOn f_avg (Metric.closedBall 0 r_dom) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r_dom
  have hrap0 := h.rap 0 h.zero_mem_Icc
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  rcases Metric.uniformContinuous_iff.mp hrap0.2.1 (ε / 4) (by positivity) with ⟨δ, hδ, huc⟩
  rcases h.mean (ε / 4) (by positivity) with ⟨T₀, hT₀, hT₀_mean⟩
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hf_c : ∀ z ∈ W, Continuous fun t ↦ f (0 - t) z 0 := fun z hz ↦
    (hrap0.isRemotelyAlmostPeriodic_eval hz).1.1.continuous.comp
      (continuous_const.sub continuous_id)
  have hint_diff : ‖T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) x 0) -
      T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) y 0)‖ ≤ ε / 4 := by
    rw [← smul_sub, ← intervalIntegral.integral_sub ((hf_c x hx).intervalIntegrable 0 T₀)
      ((hf_c y hy).intervalIntegrable 0 T₀), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT₀.le)]
    have hb : ‖∫ u in (0 : ℝ)..T₀, (f (0 - u) x 0 - f (0 - u) y 0)‖ ≤ (ε / 4) * T₀ := by
      simpa only [sub_zero, abs_of_pos hT₀] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T₀) fun u _ ↦ by
          have hlt := huc (a := (0 - u, ⟨x, hx⟩)) (b := (0 - u, ⟨y, hy⟩)) (by
            simpa [Prod.dist_eq, Subtype.dist_eq, dist_self, max_eq_right dist_nonneg] using hxy)
          rw [dist_eq_norm] at hlt; exact hlt.le
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT₀.le)).trans_eq (by field_simp [hT₀.ne'])
  rw [dist_eq_norm, show f_avg x - f_avg y =
    (T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) y 0) - f_avg y) -
    (T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) x 0) - f_avg x) +
    (T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) x 0) -
      T₀⁻¹ • (∫ u in (0 : ℝ)..T₀, f (0 - u) y 0)) by abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hT₀_mean T₀ le_rfl 0 y hy) (hT₀_mean T₀ le_rfl 0 x hx))) hint_diff)).trans_lt
    (by linarith)

/-- Continuity of `f_avg` on `Metric.closedBall 0 r_dom`. -/
theorem AveragingSetup.continuousOn_avg (h : AveragingSetup r_dom ν_max f f_avg) :
    ContinuousOn f_avg (Metric.closedBall 0 r_dom) :=
  h.uniformContinuousOn_avg.continuousOn

/-- Nonnegative norm bound for `f_avg` on `Metric.closedBall 0 r_dom`. -/
lemma AveragingSetup.exists_nonneg_bound_avg (h : AveragingSetup r_dom ν_max f f_avg) :
    ∃ B ≥ 0, ∀ x ∈ Metric.closedBall 0 r_dom, ‖f_avg x‖ ≤ B := by
  rcases h.exists_nonneg_bound h.zero_mem_Icc with ⟨B, _, hB⟩
  rcases h.mean 1 zero_lt_one with ⟨T₀, hT₀, hT₀_mean⟩
  refine ⟨B + 1, by positivity, fun x hx ↦ ?_⟩
  have hint : ‖T₀⁻¹ • ∫ u in (0 : ℝ)..T₀, f (0 - u) x 0‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT₀.le)]
    have hb : ‖∫ u in (0 : ℝ)..T₀, f (0 - u) x 0‖ ≤ B * T₀ := by
      simpa only [sub_zero, abs_of_pos hT₀] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T₀)
          fun u _ ↦ hB (0 - u) x hx
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT₀.le)).trans_eq (by field_simp [hT₀.ne'])
  calc ‖f_avg x‖ = ‖(T₀⁻¹ • ∫ u in (0 : ℝ)..T₀, f (0 - u) x 0) -
      ((T₀⁻¹ • ∫ u in (0 : ℝ)..T₀, f (0 - u) x 0) - f_avg x)‖ := by abel_nf
    _ ≤ B + 1 := (norm_sub_le _ _).trans (add_le_add hint (hT₀_mean T₀ le_rfl 0 x hx))

private lemma opNorm_le_of_unit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : E, ‖w‖ = 1 → ‖T w‖ ≤ C) : ‖T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound T hC fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : E := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      conv_lhs => rw [show v = ‖v‖ • w by
          dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul],
        map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (h w hw) hv_pos.le

private lemma fderiv_finite_diff_le (h : AveragingSetup r_dom ν_max f f_avg)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max) {r₁ η δ step : ℝ}
    (hstep_pos : 0 < step) (hstep_δ : step ≤ δ) (hstep_ball : r₁ + step < r_dom)
    (hδ_equi : ∀ t : ℝ, ∀ x ∈ Metric.ball 0 r_dom, ∀ y ∈ Metric.ball 0 r_dom,
      ‖x - y‖ ≤ δ → ‖fderiv ℝ (fun z ↦ f t z ν) x - fderiv ℝ (fun z ↦ f t z ν) y‖ ≤ η)
    (t : ℝ) {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 r₁) (hw : ‖w‖ ≤ 1) :
    ‖step⁻¹ • (f t (x + step • w) ν - f t x ν) - fderiv ℝ (fun z ↦ f t z ν) x w‖ ≤ η := by
  have hx_norm : ‖x‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsub : Metric.closedBall x step ⊆ Metric.ball 0 r_dom := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖x + (z - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ < r_dom := (add_le_add hx_norm hz).trans_lt hstep_ball
  have hx_in : x ∈ Metric.closedBall x step := Metric.mem_closedBall_self hstep_pos.le
  have hxw_in : x + step • w ∈ Metric.closedBall x step := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hstep_pos.le]
    exact mul_le_of_le_one_right hstep_pos.le hw
  have hmvt := (convex_closedBall x step).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ f t z ν - fderiv ℝ (fun u ↦ f t u ν) x z)
    (f' := fun z ↦ fderiv ℝ (fun u ↦ f t u ν) z - fderiv ℝ (fun u ↦ f t u ν) x)
    (fun z hz ↦ (((h.diff_on t ν hν z (hsub hz)).hasFDerivAt).sub
      (fderiv ℝ (fun u ↦ f t u ν) x).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ hδ_equi t z (hsub hz) x (hsub hx_in)
      ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hz : ‖z - x‖ ≤ step).trans hstep_δ))
    hx_in hxw_in
  rw [show (f t (x + step • w) ν - fderiv ℝ (fun u ↦ f t u ν) x (x + step • w)) -
      (f t x ν - fderiv ℝ (fun u ↦ f t u ν) x x) =
      f t (x + step • w) ν - f t x ν - step • fderiv ℝ (fun u ↦ f t u ν) x w by
    rw [map_add, map_smul]; abel,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hstep_pos.le] at hmvt
  have hη0 : 0 ≤ η := by
    simpa using hδ_equi 0 0 (Metric.mem_ball_self h.r_pos) 0 (Metric.mem_ball_self h.r_pos)
      (by simp [hstep_pos.le.trans hstep_δ])
  rw [← inv_smul_smul₀ hstep_pos.ne' (fderiv ℝ (fun u ↦ f t u ν) x w), ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le)]
  exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hstep_pos.le)).trans
    (by rw [show step⁻¹ * (η * (step * ‖w‖)) = η * ‖w‖ by field_simp [hstep_pos.ne']]
        exact mul_le_of_le_one_right hη0 hw)

/-- Uniform norm bound on `fderiv ℝ (fun z ↦ f t z ν) x` over `ℝ × Metric.closedBall 0 r₁` for any
`r₁ < r_dom`. -/
theorem AveragingSetup.exists_bound_fderiv_on_closedBall
    (h : AveragingSetup r_dom ν_max f f_avg) {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max)
    {r₁ : ℝ} (hr₁_lt : r₁ < r_dom) :
    ∃ M ≥ 0, ∀ t : ℝ, ∀ x ∈ Metric.closedBall 0 r₁,
      ‖fderiv ℝ (fun z ↦ f t z ν) x‖ ≤ M := by
  rcases h.exists_nonneg_bound hν with ⟨B, _, hB⟩
  rcases h.fderiv_equi ν hν 1 zero_lt_one with ⟨δ, hδ, hδ_equi⟩
  let step : ℝ := min δ ((r_dom - r₁) / 2)
  have hstep_pos : 0 < step := lt_min hδ (by linarith)
  have hstep_ball : r₁ + step < r_dom := by linarith [min_le_right δ ((r_dom - r₁) / 2)]
  refine ⟨1 + 2 * B / step, by positivity,
    fun t x hx ↦ opNorm_le_of_unit _ (by positivity) fun w hw ↦ ?_⟩
  have hfd := fderiv_finite_diff_le h hν hstep_pos (min_le_left _ _) hstep_ball
    hδ_equi t hx hw.le
  have hxw_mem : x + step • w ∈ Metric.closedBall 0 r_dom := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc ‖x + step • w‖ ≤ ‖x‖ + ‖step • w‖ := norm_add_le _ _
      _ = ‖x‖ + step := by rw [norm_smul, Real.norm_of_nonneg hstep_pos.le, hw, mul_one]
      _ ≤ r_dom := by linarith
  have hq : ‖step⁻¹ • (f t (x + step • w) ν - f t x ν)‖ ≤ 2 * B / step := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
      linarith [hB t (x + step • w) hxw_mem,
        hB t x (Metric.closedBall_subset_closedBall hr₁_lt.le hx)])) (inv_nonneg.mpr hstep_pos.le)
  have := norm_sub_le (step⁻¹ • (f t (x + step • w) ν - f t x ν))
    (step⁻¹ • (f t (x + step • w) ν - f t x ν) - fderiv ℝ (fun z ↦ f t z ν) x w)
  rw [sub_sub_cancel] at this; linarith

private lemma norm_fderiv_time_sub_le (h : AveragingSetup r_dom ν_max f f_avg)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max) {r₁ η δ step M : ℝ} (hr₁ : r₁ < r_dom)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hstep_pos : 0 < step) (hstep_δ : step ≤ δ)
    (hstep_ball : r₁ + step < r_dom)
    (hδ_equi : ∀ t : ℝ, ∀ x ∈ Metric.ball 0 r_dom, ∀ y ∈ Metric.ball 0 r_dom,
      ‖x - y‖ ≤ δ → ‖fderiv ℝ (fun z ↦ f t z ν) x - fderiv ℝ (fun z ↦ f t z ν) y‖ ≤ η)
    {t₁ t₂ : ℝ} (ht_diff : ∀ z ∈ Metric.closedBall 0 r_dom, ‖f t₁ z ν - f t₂ z ν‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 r₁) :
    ‖fderiv ℝ (fun z ↦ f t₁ z ν) x - fderiv ℝ (fun z ↦ f t₂ z ν) x‖ ≤
      2 * η + 2 * M / step := by
  refine opNorm_le_of_unit _ (by positivity) fun w hw ↦ ?_
  have hfd1 := fderiv_finite_diff_le h hν hstep_pos hstep_δ hstep_ball hδ_equi t₁ hx hw.le
  have hfd2 := fderiv_finite_diff_le h hν hstep_pos hstep_δ hstep_ball hδ_equi t₂ hx hw.le
  have hxw_mem : x + step • w ∈ Metric.closedBall 0 r_dom := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc ‖x + step • w‖ ≤ ‖x‖ + ‖step • w‖ := norm_add_le _ _
      _ = ‖x‖ + step := by rw [norm_smul, Real.norm_of_nonneg hstep_pos.le, hw, mul_one]
      _ ≤ r_dom := by linarith
  have hq : ‖step⁻¹ • (f t₁ (x + step • w) ν - f t₁ x ν) -
      step⁻¹ • (f t₂ (x + step • w) ν - f t₂ x ν)‖ ≤ 2 * M / step := by
    rw [← smul_sub, show (f t₁ (x + step • w) ν - f t₁ x ν) -
        (f t₂ (x + step • w) ν - f t₂ x ν) =
        (f t₁ (x + step • w) ν - f t₂ (x + step • w) ν) - (f t₁ x ν - f t₂ x ν) by abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
      linarith [ht_diff (x + step • w) hxw_mem,
        ht_diff x (Metric.closedBall_subset_closedBall hr₁.le hx)])) (inv_nonneg.mpr hstep_pos.le)
  rw [sub_apply, show fderiv ℝ (fun z ↦ f t₁ z ν) x w -
      fderiv ℝ (fun z ↦ f t₂ z ν) x w =
      (step⁻¹ • (f t₂ (x + step • w) ν - f t₂ x ν) - fderiv ℝ (fun z ↦ f t₂ z ν) x w) -
      (step⁻¹ • (f t₁ (x + step • w) ν - f t₁ x ν) - fderiv ℝ (fun z ↦ f t₁ z ν) x w) +
      (step⁻¹ • (f t₁ (x + step • w) ν - f t₁ x ν) -
        step⁻¹ • (f t₂ (x + step • w) ν - f t₂ x ν)) by abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hfd2 hfd1)) hq)).trans (by linarith)

/-- For any `r₁ < r_dom` and `ν ∈ [0, ν_max]`, the spatial Fréchet derivative family
`(t, x) ↦ fderiv ℝ (fun z ↦ f t z ν) x` is `IsUniformlyRAPOn (Metric.closedBall 0 r₁)`. -/
theorem AveragingSetup.isUniformlyRAPOn_fderiv (h : AveragingSetup r_dom ν_max f f_avg)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max) {r₁ : ℝ} (hr₁_lt : r₁ < r_dom) :
    IsUniformlyRAPOn (Metric.closedBall 0 r₁) (fun t x ↦ fderiv ℝ (fun z ↦ f t z ν) x) := by
  rcases h.exists_bound_fderiv_on_closedBall hν hr₁_lt with ⟨M₀, _, hM₀⟩
  have hrap := h.rap ν hν
  refine ⟨⟨M₀, hM₀⟩, Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases h.fderiv_equi ν hν (ε / 8) (by positivity) with ⟨δ₁, hδ₁, hδ₁_equi⟩
    let step : ℝ := min δ₁ ((r_dom - r₁) / 2)
    have hstep_pos : 0 < step := lt_min hδ₁ (by linarith)
    have hstep_ball : r₁ + step < r_dom := by linarith [min_le_right δ₁ ((r_dom - r₁) / 2)]
    rcases Metric.uniformContinuous_iff.mp hrap.2.1 (ε * step / 8) (by positivity) with
      ⟨δ₂, hδ₂, huc⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p q hpq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hpq
    have ht_diff : ∀ z ∈ Metric.closedBall 0 r_dom, ‖f p.1 z ν - f q.1 z ν‖ ≤ ε * step / 8 :=
      fun z hz ↦ by
        have hlt := huc (a := (p.1, ⟨z, hz⟩)) (b := (q.1, ⟨z, hz⟩))
          (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
            hpq.1.trans_le (min_le_right _ _))
        rw [dist_eq_norm] at hlt; exact hlt.le
    have htime := norm_fderiv_time_sub_le h hν hr₁_lt (by positivity) (by positivity) hstep_pos
      (min_le_left _ _) hstep_ball hδ₁_equi ht_diff p.2.2
    have hspace := hδ₁_equi q.1 p.2.1 (Metric.closedBall_subset_ball hr₁_lt p.2.2)
      q.2.1 (Metric.closedBall_subset_ball hr₁_lt q.2.2)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using (hpq.2.trans_le (min_le_left _ _)).le)
    rw [dist_eq_norm]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htime hspace)).trans_lt
      (by rw [show (2 * (ε / 8) + 2 * (ε * step / 8) / step) + ε / 8 = 5 * ε / 8 by
            field_simp [hstep_pos.ne']; ring]; linarith)
  · rcases h.fderiv_equi ν hν (ε / 6) (by positivity) with ⟨δ₁, hδ₁, hδ₁_equi⟩
    let step : ℝ := min δ₁ ((r_dom - r₁) / 2)
    have hstep_pos : 0 < step := lt_min hδ₁ (by linarith)
    have hstep_ball : r₁ + step < r_dom := by linarith [min_le_right δ₁ ((r_dom - r₁) / 2)]
    refine (hrap.2.2 (ε * step / 6) (by positivity)).mono ?_
    rintro τ ⟨ε', hε', R, hR, hbound⟩
    refine ⟨2 * (ε / 6) + 2 * (max 0 ε') / step, ?_, R, hR, fun t ht x hx ↦ ?_⟩
    · have hlt : 2 * (max 0 ε') / step < 2 * (ε * step / 6) / step :=
        div_lt_div_of_pos_right (by linarith [max_lt (by positivity : 0 < ε * step / 6) hε'])
          hstep_pos
      rw [show 2 * (ε * step / 6) / step = ε / 3 by field_simp [hstep_pos.ne']; ring] at hlt
      linarith
    exact norm_fderiv_time_sub_le h hν hr₁_lt (by positivity) (le_max_left 0 ε') hstep_pos
      (min_le_left _ _) hstep_ball hδ₁_equi
      (fun z hz ↦ (hbound t ht z hz).trans (le_max_right 0 ε')) hx

/-- Time continuity of `t ↦ fderiv ℝ (fun z ↦ f t z ν) x` for any `x ∈ Metric.ball 0 r_dom`. -/
theorem AveragingSetup.continuous_fderiv_time (h : AveragingSetup r_dom ν_max f f_avg)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 ν_max) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 r_dom) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fun z ↦ f t z ν) x) := by
  have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact ((h.isUniformlyRAPOn_fderiv hν hx_norm).isRemotelyAlmostPeriodic_eval
    (by simp [Metric.mem_closedBall, dist_zero_right])).1.1.continuous

/-- Differentiability, continuity of `fderiv ℝ f_avg`, and ergodic-mean representation of
`fderiv ℝ f_avg` on `Metric.ball 0 r_dom`. -/
theorem AveragingSetup.hasFDerivAt_and_ergodicMean_avg (h : AveragingSetup r_dom ν_max f f_avg) :
    ContinuousOn (fderiv ℝ f_avg) (Metric.ball 0 r_dom) ∧
      ∀ x ∈ Metric.ball 0 r_dom,
        HasErgodicMean (fun t ↦ fderiv ℝ (fun z ↦ f t z 0) x) (fderiv ℝ f_avg x) ∧
        HasFDerivAt f_avg (fderiv ℝ f_avg x) x := by
  have hlocal : ∀ r₁ : ℝ, 0 < r₁ → r₁ < r_dom →
      ContinuousOn (fderiv ℝ f_avg) (Metric.ball 0 r₁) ∧
      ∀ x ∈ Metric.ball 0 r₁,
        HasErgodicMean (fun t ↦ fderiv ℝ (fun z ↦ f t z 0) x) (fderiv ℝ f_avg x) ∧
        HasFDerivAt f_avg (fderiv ℝ f_avg x) x := by
    intro r₁ hr₁_pos hr₁_lt
    have hsub_cb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ Metric.ball 0 r_dom :=
      Metric.closedBall_subset_ball hr₁_lt
    have hsub_b : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ Metric.ball 0 r_dom :=
      Metric.ball_subset_ball hr₁_lt.le
    rcases (h.mean.mono (Metric.closedBall_subset_closedBall hr₁_lt.le)).exists_hasFDerivAt
      hr₁_pos
      (fun x hx ↦ ((h.rap 0 h.zero_mem_Icc).isRemotelyAlmostPeriodic_eval
        (Metric.closedBall_subset_closedBall hr₁_lt.le hx)).1.1.continuous)
      (fun t x hx ↦ (h.diff_on t 0 h.zero_mem_Icc x (hsub_b hx)).hasFDerivAt)
      (fun x hx ↦ h.continuous_fderiv_time h.zero_mem_Icc (hsub_b hx))
      (fun ε hε ↦ let ⟨δ, hδ, heq⟩ := h.fderiv_equi 0 h.zero_mem_Icc ε hε
        ⟨δ, hδ, fun t x hx y hy hxy ↦ heq t x (hsub_cb hx) y (hsub_cb hy) hxy⟩) with
      ⟨Df_avg, hDf_cont, hDf_spec⟩
    have heq_on : Set.EqOn Df_avg (fderiv ℝ f_avg) (Metric.ball 0 r₁) :=
      fun x hx ↦ ((hDf_spec x hx).2.fderiv).symm
    exact ⟨hDf_cont.congr heq_on.symm, fun x hx ↦ by rw [← heq_on hx]; exact hDf_spec x hx⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let r₁ : ℝ := (‖x‖ + r_dom) / 2
    have hx_r₁ : x ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [r₁]; linarith
    exact ((hlocal r₁ (by dsimp [r₁]; linarith [norm_nonneg x]) (by dsimp [r₁]; linarith)).1
      x hx_r₁).continuousAt (Metric.isOpen_ball.mem_nhds hx_r₁) |>.continuousWithinAt
  · have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let r₁ : ℝ := (‖x‖ + r_dom) / 2
    exact (hlocal r₁ (by dsimp [r₁]; linarith [norm_nonneg x]) (by dsimp [r₁]; linarith)).2 x
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [r₁]; linarith)

/-- Automatic `C¹` regularity of `f_avg` on `Metric.ball 0 r_dom`. -/
theorem AveragingSetup.contDiffOn_avg (h : AveragingSetup r_dom ν_max f f_avg) :
    ContDiffOn ℝ 1 f_avg (Metric.ball 0 r_dom) := by
  rcases h.hasFDerivAt_and_ergodicMean_avg with ⟨hcont, hspec⟩
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1) by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn]
  exact ⟨fun hc ↦ by simp at hc, fderiv ℝ f_avg, contDiffOn_zero.mpr hcont,
    fun x hx ↦ (hspec x hx).2.hasFDerivWithinAt⟩

/-- Differentiability of `f_avg` at every point of `Metric.ball 0 r_dom`. -/
theorem AveragingSetup.differentiableAt_avg (h : AveragingSetup r_dom ν_max f f_avg)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r_dom) :
    DifferentiableAt ℝ f_avg x :=
  (h.hasFDerivAt_and_ergodicMean_avg.2 x hx).2.differentiableAt

/-- Ergodic mean of `t ↦ fderiv ℝ (fun z ↦ f t z 0) x` equals `fderiv ℝ f_avg x` on
`Metric.ball 0 r_dom`. -/
theorem AveragingSetup.hasErgodicMean_fderiv_zero (h : AveragingSetup r_dom ν_max f f_avg)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r_dom) :
    HasErgodicMean (fun t ↦ fderiv ℝ (fun z ↦ f t z 0) x) (fderiv ℝ f_avg x) :=
  (h.hasFDerivAt_and_ergodicMean_avg.2 x hx).1

end AveragingSetupAPI

/-! ### Uniformly `RAP` composition, Lipschitz, and operator-application helpers -/

section UniformlyRAPHelpers

/-- A time-independent bounded uniformly continuous map on `K` is `IsUniformlyRAPOn K`. -/
lemma isUniformlyRAPOn_const_fst {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {K : Set X} {g : X → E}
    (hg_uc : UniformContinuousOn g K) (hg_bdd : ∃ C : ℝ, ∀ x ∈ K, ‖g x‖ ≤ C) :
    IsUniformlyRAPOn K (fun _ : ℝ ↦ g) := by
  rcases hg_bdd with ⟨C, hC⟩
  rw [uniformContinuousOn_iff_restrict] at hg_uc
  exact ⟨⟨C, fun _ x hx ↦ hC x hx⟩, hg_uc.comp uniformContinuous_snd, fun ε hε ↦
    isRelativelyDense_univ.mono fun _ _ ↦ ⟨0, hε, 1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩⟩

/-- Post-composition of an `IsUniformlyRAPOn K` family with a bounded Lipschitz map on `S`
preserves `IsUniformlyRAPOn K`. -/
lemma IsUniformlyRAPOn.comp_lipschitzOnWith {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {K : Set X} {S : Set E}
    {f : ℝ → X → E} {Ψ : E → F} {L : ℝ≥0}
    (hf : IsUniformlyRAPOn K f) (hfS : ∀ t : ℝ, ∀ x ∈ K, f t x ∈ S)
    (hΨ_lip : LipschitzOnWith L Ψ S) (hΨ_bdd : ∃ M : ℝ, ∀ u ∈ S, ‖Ψ u‖ ≤ M) :
    IsUniformlyRAPOn K (fun t x ↦ Ψ (f t x)) := by
  rcases hΨ_bdd with ⟨M, hM⟩
  refine ⟨⟨M, fun t x hx ↦ hM (f t x) (hfS t x hx)⟩,
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases Metric.uniformContinuousOn_iff.mp hΨ_lip.uniformContinuousOn ε hε with ⟨δ, hδ, hδ_Ψ⟩
    rcases Metric.uniformContinuous_iff.mp hf.2.1 δ hδ with ⟨η, hη, hη_f⟩
    exact ⟨η, hη, fun p q hpq ↦
      hδ_Ψ (f p.1 p.2.1) (hfS p.1 p.2.1 p.2.2) (f q.1 q.2.1) (hfS q.1 q.2.1 q.2.2) (hη_f hpq)⟩
  · have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    refine (hf.2.2 (ε / ((L : ℝ) + 1)) (div_pos hε hL1)).mono ?_
    rintro τ ⟨ε', hε', R, hR, hbound⟩
    refine ⟨(L : ℝ) * max 0 ε', ?_, R, hR, fun t ht x hx ↦ ?_⟩
    · calc (L : ℝ) * max 0 ε' ≤ ((L : ℝ) + 1) * max 0 ε' :=
            mul_le_mul_of_nonneg_right (by linarith) (le_max_left 0 ε')
        _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (max_lt (div_pos hε hL1) hε') hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
    · have hdist := hΨ_lip.dist_le_mul (f (t + τ) x) (hfS (t + τ) x hx) (f t x) (hfS t x hx)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left
        ((hbound t ht x hx).trans (le_max_right 0 ε')) (NNReal.coe_nonneg L))

/-- Post-composition of an `IsUniformlyRAPOn K` family with a continuous linear map preserves
`IsUniformlyRAPOn K`. -/
lemma IsUniformlyRAPOn.comp_clm {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} {f : ℝ → X → E} (hf : IsUniformlyRAPOn K f) (T : E →L[ℝ] F) :
    IsUniformlyRAPOn K (fun t x ↦ T (f t x)) := by
  rcases hf.1 with ⟨C, hC⟩
  exact hf.comp_lipschitzOnWith (S := {u : E | ‖u‖ ≤ max 0 C})
    (fun t x hx ↦ (hC t x hx).trans (le_max_right 0 C)) T.lipschitzWith.lipschitzOnWith
    ⟨‖T‖ * max 0 C, fun u (hu : ‖u‖ ≤ max 0 C) ↦
      (T.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg T))⟩

/-- Spatial composition `(t, x) ↦ g t (Φ t x)` of `IsUniformlyRAPOn` families preserves
`IsUniformlyRAPOn K` when `Φ` maps `ℝ × K` into `W`. -/
lemma IsUniformlyRAPOn.comp_family {X Y E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup E] {K : Set X} {W : Set Y}
    {g : ℝ → Y → E} {Φ : ℝ → X → Y}
    (hg : IsUniformlyRAPOn W g) (hΦ : IsUniformlyRAPOn K Φ)
    (hΦW : ∀ t : ℝ, ∀ x ∈ K, Φ t x ∈ W) :
    IsUniformlyRAPOn K (fun t x ↦ g t (Φ t x)) := by
  rcases hg.1 with ⟨Cg, hCg⟩
  have hG_rap := hg.isRemotelyAlmostPeriodic_toBCF
  have hΦ_rap := hΦ.isRemotelyAlmostPeriodic_toBCF
  refine ⟨⟨Cg, fun t x hx ↦ hCg t (Φ t x) (hΦW t x hx)⟩,
    hg.2.1.comp (uniformContinuous_fst.prodMk (hΦ.2.1.subtype_mk fun p ↦ hΦW p.1 p.2.1 p.2.2)),
    fun ε hε ↦ ?_⟩
  rcases Metric.uniformContinuous_iff.mp hg.2.1 (ε / 3) (by positivity) with ⟨δ, hδ, hδ_uc⟩
  refine (hG_rap.isRelativelyDense_inter_remoteTranslationSet hΦ_rap
    (by positivity : 0 < min (ε / 3) δ)).mono fun τ ⟨hτG, hτΦ⟩ ↦ ?_
  rcases hG_rap.1.mem_remoteTranslationSet_iff.mp
      (remoteTranslationSet_mono (min_le_left (ε / 3) δ) hτG) with ⟨ε₁, hε₁, R₁, hR₁, hbG⟩
  rcases hΦ_rap.1.mem_remoteTranslationSet_iff.mp
      (remoteTranslationSet_mono (min_le_right (ε / 3) δ) hτΦ) with ⟨δ₁, hδ₁, R₂, hR₂, hbΦ⟩
  refine ⟨2 * ε / 3, by linarith, max R₁ R₂, by positivity, fun t ht x hx ↦ ?_⟩
  have h1 : ‖g (t + τ) (Φ (t + τ) x) - g t (Φ (t + τ) x)‖ ≤ ε₁ := by
    simpa only [FunLike.coe_sub, Pi.sub_apply, IsUniformlyRAPOn.toBCF_apply] using
      (BoundedContinuousFunction.norm_coe_le_norm (hg.toBCF (t + τ) - hg.toBCF t)
        ⟨Φ (t + τ) x, hΦW (t + τ) x hx⟩).trans (hbG t ((le_max_left R₁ R₂).trans ht))
  have h2 : ‖g t (Φ (t + τ) x) - g t (Φ t x)‖ ≤ ε / 3 := by
    have hΦ_diff : ‖Φ (t + τ) x - Φ t x‖ ≤ δ₁ := by
      simpa only [FunLike.coe_sub, Pi.sub_apply, IsUniformlyRAPOn.toBCF_apply] using
        (BoundedContinuousFunction.norm_coe_le_norm (hΦ.toBCF (t + τ) - hΦ.toBCF t)
          ⟨x, hx⟩).trans (hbΦ t ((le_max_right R₁ R₂).trans ht))
    have hlt := hδ_uc (a := (t, ⟨Φ (t + τ) x, hΦW (t + τ) x hx⟩))
      (b := (t, ⟨Φ t x, hΦW t x hx⟩)) (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_eq_norm]
        exact hΦ_diff.trans_lt hδ₁)
    rw [dist_eq_norm] at hlt; exact hlt.le
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

/-- Pointwise evaluation `(t, x) ↦ A t x (v t x)` of an `IsUniformlyRAPOn K` operator family on an
`IsUniformlyRAPOn K` vector family preserves `IsUniformlyRAPOn K`. -/
lemma IsUniformlyRAPOn.clm_apply {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} {A : ℝ → X → E →L[ℝ] F} {v : ℝ → X → E}
    (hA : IsUniformlyRAPOn K A) (hv : IsUniformlyRAPOn K v) :
    IsUniformlyRAPOn K (fun t x ↦ A t x (v t x)) := by
  rcases hA.1 with ⟨CA, hCA⟩; rcases hv.1 with ⟨Cv, hCv⟩
  let BA : ℝ := max 0 CA; let Bv : ℝ := max 0 Cv
  have hBA : ∀ t : ℝ, ∀ x ∈ K, ‖A t x‖ ≤ BA := fun t x hx ↦ (hCA t x hx).trans (le_max_right 0 CA)
  have hBv : ∀ t : ℝ, ∀ x ∈ K, ‖v t x‖ ≤ Bv := fun t x hx ↦ (hCv t x hx).trans (le_max_right 0 Cv)
  have hA_rap := hA.isRemotelyAlmostPeriodic_toBCF
  have hv_rap := hv.isRemotelyAlmostPeriodic_toBCF
  have hdiff : ∀ (T₁ T₂ : E →L[ℝ] F) (u₁ u₂ : E), ‖T₁‖ ≤ BA → ‖u₂‖ ≤ Bv →
      ‖T₁ u₁ - T₂ u₂‖ ≤ BA * ‖u₁ - u₂‖ + ‖T₁ - T₂‖ * Bv := fun T₁ T₂ u₁ u₂ hT₁ hu₂ ↦ by
    rw [show T₁ u₁ - T₂ u₂ = T₁ (u₁ - u₂) + (T₁ - T₂) u₂ by
      rw [sub_apply, map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((T₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT₁ (norm_nonneg _)))
      (((T₁ - T₂).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu₂ (norm_nonneg _))))
  refine ⟨⟨BA * Bv, fun t x hx ↦ ((A t x).le_opNorm (v t x)).trans
      (mul_le_mul (hBA t x hx) (hBv t x hx) (norm_nonneg _) (le_max_left 0 CA))⟩,
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hden : 0 < BA + Bv + 1 := by positivity
    rcases Metric.uniformContinuous_iff.mp hA.2.1 (ε / (BA + Bv + 1)) (div_pos hε hden) with
      ⟨δ₁, hδ₁, hucA⟩
    rcases Metric.uniformContinuous_iff.mp hv.2.1 (ε / (BA + Bv + 1)) (div_pos hε hden) with
      ⟨δ₂, hδ₂, hucv⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p q hpq ↦ ?_⟩
    have hdA := hucA (hpq.trans_le (min_le_left _ _))
    have hdv := hucv (hpq.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at hdA hdv ⊢
    calc ‖A p.1 p.2.1 (v p.1 p.2.1) - A q.1 q.2.1 (v q.1 q.2.1)‖
        ≤ BA * (ε / (BA + Bv + 1)) + (ε / (BA + Bv + 1)) * Bv :=
          (hdiff _ _ _ _ (hBA p.1 p.2.1 p.2.2) (hBv q.1 q.2.1 q.2.2)).trans
            (add_le_add (mul_le_mul_of_nonneg_left hdv.le (le_max_left 0 CA))
              (mul_le_mul_of_nonneg_right hdA.le (le_max_left 0 Cv)))
      _ < (BA + Bv + 1) * (ε / (BA + Bv + 1)) := by linarith [div_pos hε hden]
      _ = ε := mul_div_cancel₀ ε hden.ne'
  · have hden : 0 < BA + Bv + 1 := by positivity
    refine (hA_rap.isRelativelyDense_inter_remoteTranslationSet hv_rap
      (div_pos hε hden)).mono fun τ ⟨hτA, hτv⟩ ↦ ?_
    rcases hA_rap.1.mem_remoteTranslationSet_iff.mp hτA with ⟨ε₁, hε₁, R₁, hR₁, hbA⟩
    rcases hv_rap.1.mem_remoteTranslationSet_iff.mp hτv with ⟨ε₂, hε₂, R₂, hR₂, hbv⟩
    let η : ℝ := max 0 (max ε₁ ε₂)
    have hη_lt : η < ε / (BA + Bv + 1) := max_lt (div_pos hε hden) (max_lt hε₁ hε₂)
    refine ⟨(BA + Bv) * η, ?_, max R₁ R₂, by positivity, fun t ht x hx ↦ ?_⟩
    · calc (BA + Bv) * η ≤ (BA + Bv + 1) * η :=
            mul_le_mul_of_nonneg_right (by linarith) (le_max_left 0 _)
        _ < (BA + Bv + 1) * (ε / (BA + Bv + 1)) := mul_lt_mul_of_pos_left hη_lt hden
        _ = ε := mul_div_cancel₀ ε hden.ne'
    · have hdA : ‖A (t + τ) x - A t x‖ ≤ η :=
        (by simpa using (BoundedContinuousFunction.norm_coe_le_norm
          (hA.toBCF (t + τ) - hA.toBCF t) ⟨x, hx⟩).trans (hbA t ((le_max_left R₁ R₂).trans ht)) :
          ‖A (t + τ) x - A t x‖ ≤ ε₁).trans ((le_max_left ε₁ ε₂).trans (le_max_right 0 _))
      have hdv : ‖v (t + τ) x - v t x‖ ≤ η :=
        (by simpa using (BoundedContinuousFunction.norm_coe_le_norm
          (hv.toBCF (t + τ) - hv.toBCF t) ⟨x, hx⟩).trans (hbv t ((le_max_right R₁ R₂).trans ht)) :
          ‖v (t + τ) x - v t x‖ ≤ ε₂).trans ((le_max_right ε₁ ε₂).trans (le_max_right 0 _))
      exact (hdiff _ _ _ _ (hBA (t + τ) x hx) (hBv t x hx)).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hdv (le_max_left 0 CA))
          (mul_le_mul_of_nonneg_right hdA (le_max_left 0 Cv))).trans_eq (by ring))

/-- Uniform spatial equicontinuity on `K` uniformly in `t ∈ ℝ` for an `IsUniformlyRAPOn K`
family. -/
lemma IsUniformlyRAPOn.equi_space {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {K : Set E} {g : ℝ → E → F} (hg : IsUniformlyRAPOn K g) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ δ → ‖g t x - g t y‖ ≤ ε := by
  intro ε hε
  rcases Metric.uniformContinuous_iff.mp hg.2.1 ε hε with ⟨δ, hδ, huc⟩
  refine ⟨δ / 2, half_pos hδ, fun t x hx y hy hxy ↦ ?_⟩
  have hlt := huc (a := (t, ⟨x, hx⟩)) (b := (t, ⟨y, hy⟩)) (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_eq_norm]
    exact hxy.trans_lt (half_lt_self hδ))
  rw [dist_eq_norm] at hlt; exact hlt.le

/-- Pointwise operator composition `(t, x) ↦ (A t x).comp (B t x)` preserves
`IsUniformlyRAPOn K`. -/
lemma IsUniformlyRAPOn.clm_comp {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set X}
    {A : ℝ → X → F →L[ℝ] G} {B : ℝ → X → E →L[ℝ] F}
    (hA : IsUniformlyRAPOn K A) (hB : IsUniformlyRAPOn K B) :
    IsUniformlyRAPOn K (fun t x ↦ (A t x).comp (B t x)) :=
  (hA.comp_clm (ContinuousLinearMap.compL ℝ E F G)).clm_apply hB

/-- Pointwise flipped bilinear operator evaluation `(t, x) ↦ (A t x).flip (u t x)` preserves
`IsUniformlyRAPOn K`. -/
lemma IsUniformlyRAPOn.clm_flip_apply {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set X}
    {A : ℝ → X → E →L[ℝ] F →L[ℝ] G} {u : ℝ → X → F}
    (hA : IsUniformlyRAPOn K A) (hu : IsUniformlyRAPOn K u) :
    IsUniformlyRAPOn K (fun t x ↦ (A t x).flip (u t x)) :=
  (hu.comp_clm (ContinuousLinearMap.apply ℝ G)).clm_comp hA

end UniformlyRAPHelpers

/-! ### Radial ball retraction and scaled smooth convolution calculus -/

section ScaledConvolution

/-- Radial retraction `(r / max r ‖x‖) • x` of a normed space onto `Metric.closedBall 0 r`. -/
noncomputable def retractBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : E) : E := (r / max r ‖x‖) • x

lemma retractBall_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : E) : retractBall r x = (r / max r ‖x‖) • x := rfl

/-- `retractBall r` is the identity on `Metric.closedBall 0 r` for `r > 0`. -/
lemma retractBall_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ Metric.closedBall 0 r) :
    retractBall r x = x := by
  have hx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  dsimp [retractBall]; rw [max_eq_left hx_le, div_self hr.ne', one_smul]

/-- `retractBall r` maps every point into `Metric.closedBall 0 r` for `r > 0`. -/
lemma retractBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : E) :
    retractBall r x ∈ Metric.closedBall (0 : E) r := by
  rw [Metric.mem_closedBall, dist_zero_right]; dsimp [retractBall]
  have hm_pos : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left r ‖x‖)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hm_pos.le), div_mul_eq_mul_div,
    div_le_iff₀ hm_pos]
  exact mul_le_mul_of_nonneg_left (le_max_right r ‖x‖) hr.le

/-- `retractBall r` is globally `2`-Lipschitz for `r > 0`. -/
lemma lipschitzWith_retractBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    LipschitzWith 2 (retractBall r : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  let mx : ℝ := max r ‖x‖; let my : ℝ := max r ‖y‖
  have hmx : r ≤ mx := le_max_left r ‖x‖; have hmy : r ≤ my := le_max_left r ‖y‖
  have hmx_pos : 0 < mx := lt_of_lt_of_le hr hmx
  have hmy_pos : 0 < my := lt_of_lt_of_le hr hmy
  have h1 : ‖(r / mx) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hmx_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmx_pos).mpr hmx)
  have h2 : ‖(r / mx - r / my) • y‖ ≤ ‖x - y‖ := by
    have hdiff_m : |my - mx| ≤ ‖x - y‖ := by
      dsimp [mx, my]; rw [max_comm r ‖y‖, max_comm r ‖x‖, abs_sub_comm]
      exact (abs_max_sub_max_le_abs ‖x‖ ‖y‖ r).trans (abs_norm_sub_norm_le x y)
    have hprod_pos : 0 < mx * my := mul_pos hmx_pos hmy_pos
    have hry : r * ‖y‖ ≤ mx * my := mul_le_mul hmx (le_max_right r ‖y‖) (norm_nonneg y) hmx_pos.le
    rw [show r / mx - r / my = (r * (my - mx)) / (mx * my) by field_simp [hmx_pos.ne', hmy_pos.ne'],
      norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hprod_pos,
      div_mul_eq_mul_div, div_le_iff₀ hprod_pos]
    calc r * |my - mx| * ‖y‖ = (r * ‖y‖) * |my - mx| := by ring
      _ ≤ ‖x - y‖ * (mx * my) :=
        (mul_le_mul hry hdiff_m (abs_nonneg _) hprod_pos.le).trans_eq (by ring)
  rw [show retractBall r x - retractBall r y = (r / mx) • (x - y) + (r / mx - r / my) • y by
    dsimp [retractBall, mx, my]; rw [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

section ConvLemmas

variable {n : ℕ} {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def scaleKernel (a : ℝ) (h : EuclideanSpace ℝ (Fin n) → E₁)
    (w : EuclideanSpace ℝ (Fin n)) : E₁ :=
  (a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ • h (a⁻¹ • w)

/-- Scaled Bochner convolution `∫ z, L (h z) (g (x - a • z))` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scaledConv (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    (h : EuclideanSpace ℝ (Fin n) → E₁) (g : EuclideanSpace ℝ (Fin n) → E₂)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : F :=
  ∫ z : EuclideanSpace ℝ (Fin n), L (h z) (g (x - a • z))

lemma scaledConv_apply (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    (h : EuclideanSpace ℝ (Fin n) → E₁) (g : EuclideanSpace ℝ (Fin n) → E₂)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledConv L h g a x = ∫ z : EuclideanSpace ℝ (Fin n), L (h z) (g (x - a • z)) := rfl

private lemma hasCompactSupport_scaleKernel {a : ℝ} (ha : 0 < a)
    {h : EuclideanSpace ℝ (Fin n) → E₁} (hh : HasCompactSupport h) :
    HasCompactSupport (scaleKernel a h) :=
  HasCompactSupport.intro (hh.isCompact.image (continuous_const_smul a)) fun w hw ↦ by
    dsimp [scaleKernel]
    rw [image_eq_zero_of_notMem_tsupport (fun hin ↦ hw ⟨a⁻¹ • w, hin, smul_inv_smul₀ ha.ne' w⟩),
      smul_zero]

private lemma contDiff_scaleKernel (a : ℝ) {h : EuclideanSpace ℝ (Fin n) → E₁}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (scaleKernel a h) :=
  (hh.comp ((a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)).const_smul _

private lemma fderiv_scaleKernel (a : ℝ) {h : EuclideanSpace ℝ (Fin n) → E₁}
    (hh : ContDiff ℝ ∞ h) :
    fderiv ℝ (scaleKernel a h) = a⁻¹ • scaleKernel a (fderiv ℝ h) := by
  ext w v
  have hd : HasFDerivAt (scaleKernel a h)
      ((a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ •
        ((fderiv ℝ h (a⁻¹ • w)).comp
          (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) w :=
    (((hh.differentiable (by simp)).differentiableAt.hasFDerivAt).comp w
      (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt).const_smul _
  rw [hd.fderiv]; simp [scaleKernel, smul_comm a⁻¹]

private lemma scaledConv_eq_convolution (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    (h : EuclideanSpace ℝ (Fin n) → E₁) (g : EuclideanSpace ℝ (Fin n) → E₂) {a : ℝ} (ha : 0 < a) :
    scaledConv L h g a = scaleKernel a h ⋆[L, volume] g := by
  ext x; let d : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let Φ : EuclideanSpace ℝ (Fin n) → F := fun z ↦ (a ^ d)⁻¹ • L (h z) (g (x - a • z))
  have hconv : (scaleKernel a h ⋆[L, volume] g) x = ∫ w, Φ (a⁻¹ • w) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      dsimp [Φ, scaleKernel, d]; rw [map_smul, smul_apply, smul_inv_smul₀ ha.ne' w])
  rw [hconv, Measure.integral_comp_inv_smul_of_nonneg (μ := volume) Φ ha.le]
  dsimp [Φ, scaledConv, d]; rw [integral_smul, smul_inv_smul₀ (pow_ne_zero d ha.ne')]

/-- Smoothness `ContDiff ℝ ∞` of `scaledConv L h g a` for `a > 0`, compactly supported smooth `h`,
and continuous `g`. -/
lemma contDiff_scaledConv (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂} {a : ℝ} (ha : 0 < a)
    (hh_supp : HasCompactSupport h) (hh_smooth : ContDiff ℝ ∞ h) (hg_cont : Continuous g) :
    ContDiff ℝ ∞ (scaledConv L h g a) := by
  rw [scaledConv_eq_convolution L h g ha]
  exact (hasCompactSupport_scaleKernel ha hh_supp).contDiff_convolution_left L
    (contDiff_scaleKernel a hh_smooth) (hg_cont.locallyIntegrable : LocallyIntegrable g volume)

/-- Spatial Fréchet derivative `HasFDerivAt` formula for `scaledConv L h g a` when `a > 0`. -/
lemma hasFDerivAt_scaledConv (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂} {a : ℝ} (ha : 0 < a)
    (hh_supp : HasCompactSupport h) (hh_smooth : ContDiff ℝ ∞ h) (hg_cont : Continuous g)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (scaledConv L h g a)
      (a⁻¹ • scaledConv (L.precompL (EuclideanSpace ℝ (Fin n))) (fderiv ℝ h) g a x) x := by
  have hd := (hasCompactSupport_scaleKernel ha hh_supp).hasFDerivAt_convolution_left L
    ((contDiff_scaleKernel a hh_smooth).of_le (by simp))
    (hg_cont.locallyIntegrable : LocallyIntegrable g volume) x
  rw [← scaledConv_eq_convolution L h g ha, fderiv_scaleKernel a hh_smooth] at hd
  have hsmul : ((a⁻¹ • scaleKernel a (fderiv ℝ h)) ⋆[L.precompL _, volume] g) x =
      a⁻¹ • ((scaleKernel a (fderiv ℝ h) ⋆[L.precompL _, volume] g) x) := by
    change ∫ w, L.precompL _ (a⁻¹ • scaleKernel a (fderiv ℝ h) w) (g (x - w)) = _
    simp_rw [map_smul, smul_apply]; exact integral_smul a⁻¹ _
  rwa [hsmul, ← scaledConv_eq_convolution (L.precompL _) (fderiv ℝ h) g ha] at hd

/-- Spatial `fderiv` identity for `scaledConv L h g a` when `a > 0`. -/
lemma fderiv_scaledConv (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂} {a : ℝ} (ha : 0 < a)
    (hh_supp : HasCompactSupport h) (hh_smooth : ContDiff ℝ ∞ h) (hg_cont : Continuous g) :
    fderiv ℝ (scaledConv L h g a) =
      a⁻¹ • scaledConv (L.precompL (EuclideanSpace ℝ (Fin n))) (fderiv ℝ h) g a := by
  ext x v; rw [(hasFDerivAt_scaledConv L ha hh_supp hh_smooth hg_cont x).fderiv, Pi.smul_apply]

/-- Integrability of the `scaledConv` integrand `z ↦ L (h z) (g (x - a • z))` for bounded
continuous `g` and compactly supported continuous `h`. -/
lemma integrable_scaledConv_integrand (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂} {B : ℝ}
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h)
    (hg_cont : Continuous g) (hg_bdd : ∀ w, ‖g w‖ ≤ B)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ L (h z) (g (x - a • z))) volume :=
  (((hh_cont.integrable_of_hasCompactSupport hh_supp).norm.const_mul ‖L‖).mul_const
    (max 0 B)).mono' (L.continuous₂.comp₂ hh_cont
      (hg_cont.comp (continuous_const.sub (continuous_id.const_smul a)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ (L.le_opNorm₂ (h z) (g (x - a • z))).trans
      (mul_le_mul_of_nonneg_left ((hg_bdd _).trans (le_max_right 0 B))
        (mul_nonneg (norm_nonneg L) (norm_nonneg (h z)))))

/-- Pointwise norm bound `‖scaledConv L h g a x‖ ≤ (‖L‖ * ∫ z, ‖h z‖) * M` under `‖g w‖ ≤ M`. -/
lemma norm_scaledConv_le (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂} {M : ℝ}
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h)
    (hg_bdd : ∀ w, ‖g w‖ ≤ M) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖scaledConv L h g a x‖ ≤ (‖L‖ * ∫ z, ‖h z‖) * M := by
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
  calc ‖scaledConv L h g a x‖ ≤ ∫ z, ‖L (h z) (g (x - a • z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (‖L‖ * ‖h z‖) * M := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hh_int.norm.const_mul ‖L‖).mul_const M) (Filter.Eventually.of_forall fun z ↦
          (L.le_opNorm₂ _ _).trans
            (mul_le_mul_of_nonneg_left (hg_bdd _) (mul_nonneg (norm_nonneg L) (norm_nonneg (h z)))))
    _ = (‖L‖ * ∫ z, ‖h z‖) * M := by rw [integral_mul_const, integral_const_mul]

/-- Preservation of `IsUniformlyRAPOn Set.univ` under `scaledConv L h · a`. -/
lemma isUniformlyRAPOn_scaledConv (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁} {g : ℝ → EuclideanSpace ℝ (Fin n) → E₂} (a : ℝ)
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h) (hg : IsUniformlyRAPOn Set.univ g) :
    IsUniformlyRAPOn Set.univ (fun t x ↦ scaledConv L h (g t) a x) := by
  rcases hg with ⟨⟨Cg, hCg⟩, hg_uc, hg_rel⟩
  let Bg : ℝ := max 0 Cg
  have hBg : ∀ t w, ‖g t w‖ ≤ Bg := fun t w ↦ (hCg t w trivial).trans (le_max_right 0 Cg)
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    hg_uc.continuous.comp (continuous_const.prodMk (continuous_id.subtype_mk fun _ ↦ trivial))
  let C_ker : ℝ := ‖L‖ * ∫ z, ‖h z‖
  have hC_ker0 : 0 ≤ C_ker := mul_nonneg (norm_nonneg L) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
  refine ⟨⟨C_ker * Bg, fun t x _ ↦ norm_scaledConv_le L hh_supp hh_cont (hBg t) a x⟩,
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hden : 0 < C_ker + 1 := by positivity
    rcases Metric.uniformContinuous_iff.mp hg_uc (ε / (C_ker + 1)) (div_pos hε hden) with
      ⟨δ, hδ, hδ_uc⟩
    refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
    rw [dist_eq_norm]; dsimp [scaledConv]
    rw [← integral_sub
      (integrable_scaledConv_integrand L hh_supp hh_cont (hg_cont p.1) (hBg p.1) a p.2.1)
      (integrable_scaledConv_integrand L hh_supp hh_cont (hg_cont q.1) (hBg q.1) a q.2.1)]
    calc ‖∫ z, (L (h z) (g p.1 (p.2.1 - a • z)) - L (h z) (g q.1 (q.2.1 - a • z)))‖
        ≤ ∫ z, ‖L (h z) (g p.1 (p.2.1 - a • z)) - L (h z) (g q.1 (q.2.1 - a • z))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (‖L‖ * ‖h z‖) * (ε / (C_ker + 1)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hh_int.norm.const_mul ‖L‖).mul_const _) (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [← map_sub]
          have hlt := hδ_uc (a := (p.1, ⟨p.2.1 - a • z, trivial⟩))
            (b := (q.1, ⟨q.2.1 - a • z, trivial⟩))
            (by simpa [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right]
              using hpq)
          rw [dist_eq_norm] at hlt
          exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left hlt.le
            (mul_nonneg (norm_nonneg L) (norm_nonneg (h z))))
      _ = C_ker * (ε / (C_ker + 1)) := by rw [integral_mul_const, integral_const_mul]
      _ < ε := (mul_lt_mul_of_pos_right (lt_add_one C_ker) (div_pos hε hden)).trans_eq
          (mul_div_cancel₀ ε hden.ne')
  · have hden : 0 < C_ker + 1 := by positivity
    refine (hg_rel (ε / (C_ker + 1)) (div_pos hε hden)).mono ?_
    rintro τ ⟨ε', hε', R, hR, hbound⟩
    refine ⟨C_ker * max 0 ε', ?_, R, hR, fun t ht x _ ↦ ?_⟩
    · calc C_ker * max 0 ε' ≤ (C_ker + 1) * max 0 ε' :=
            mul_le_mul_of_nonneg_right (by linarith) (le_max_left 0 ε')
        _ < ε := (mul_lt_mul_of_pos_left (max_lt (div_pos hε hden) hε') hden).trans_eq
            (mul_div_cancel₀ ε hden.ne')
    · dsimp [scaledConv]
      rw [← integral_sub
        (integrable_scaledConv_integrand L hh_supp hh_cont (hg_cont (t + τ)) (hBg (t + τ)) a x)
        (integrable_scaledConv_integrand L hh_supp hh_cont (hg_cont t) (hBg t) a x)]
      have heq : (∫ z, (L (h z) (g (t + τ) (x - a • z)) - L (h z) (g t (x - a • z)))) =
          scaledConv L h (fun w ↦ g (t + τ) w - g t w) a x := by
        dsimp [scaledConv]; exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
          (map_sub (L (h z)) _ _).symm)
      rw [heq]
      exact norm_scaledConv_le L hh_supp hh_cont
        (fun w ↦ (hbound t ht w trivial).trans (le_max_right 0 ε')) a x

/-- Preservation of zero ergodic mean under `scaledConv L h · a` via Fubini and dominated
convergence. -/
lemma hasErgodicMean_zero_scaledConv [CompleteSpace E₂] [CompleteSpace F]
    (L : E₁ →L[ℝ] E₂ →L[ℝ] F) {h : EuclideanSpace ℝ (Fin n) → E₁}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → E₂} (a : ℝ)
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h)
    (hg_cont : Continuous (Function.uncurry g)) (hg_bdd : ∃ B ≥ 0, ∀ t w, ‖g t w‖ ≤ B)
    (hg_mean : ∀ w, HasErgodicMean (fun t ↦ g t w) 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasErgodicMean (fun t ↦ scaledConv L h (g t) a x) 0 := by
  rcases hg_bdd with ⟨B, _, hB⟩
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
  rw [hasErgodicMean_iff]
  have hswap : ∀ T : ℝ, 0 < T →
      (2 * T)⁻¹ • (∫ t in (-T)..T, scaledConv L h (g t) a x) =
        ∫ z, L (h z) ((2 * T)⁻¹ • ∫ t in (-T)..T, g t (x - a • z)) := by
    intro T hT; have hle : -T ≤ T := by linarith
    let μT : Measure ℝ := volume.restrict (Set.Ioc (-T) T)
    have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
    let Φ : ℝ → EuclideanSpace ℝ (Fin n) → F := fun t z ↦ L (h z) (g t (x - a • z))
    have hΦ_cont : Continuous (Function.uncurry Φ) :=
      L.continuous₂.comp₂ (hh_cont.comp continuous_snd)
        (hg_cont.comp (continuous_fst.prodMk (continuous_const.sub (continuous_snd.const_smul a))))
    have hΦ_int : Integrable (Function.uncurry Φ) (μT.prod volume) :=
      (((hh_int.norm.const_mul ‖L‖).mul_const B).comp_snd μT).mono'
        hΦ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ (L.le_opNorm₂ _ _).trans
          (mul_le_mul_of_nonneg_left (hB p.1 _) (mul_nonneg (norm_nonneg L) (norm_nonneg (h p.2)))))
    rw [intervalIntegral.integral_of_le hle,
      show (∫ t in Set.Ioc (-T) T, scaledConv L h (g t) a x) = ∫ t, (∫ z, Φ t z) ∂μT from rfl,
      integral_integral_swap hΦ_int, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hg_t : Continuous fun t ↦ g t (x - a • z) :=
      hg_cont.comp (continuous_id.prodMk continuous_const)
    change (2 * T)⁻¹ • (∫ t in Set.Ioc (-T) T, L (h z) (g t (x - a • z))) = _
    rw [← intervalIntegral.integral_of_le hle,
      ContinuousLinearMap.intervalIntegral_comp_comm (L (h z))
        (hg_t.intervalIntegrable (-T) T)]
    dsimp only; rw [← map_smul]
  have htend : Filter.Tendsto
      (fun T : ℝ ↦ ∫ z, L (h z) ((2 * T)⁻¹ • ∫ t in (-T)..T, g t (x - a • z)))
      Filter.atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin n), (0 : F))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (‖L‖ * ‖h z‖) * B) ?_ ?_ ((hh_int.norm.const_mul ‖L‖).mul_const B) ?_
    · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
      have hcont_avg : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
          ∫ t in (-T)..T, g t (x - a • z) := by
        have hle : -T ≤ T := by linarith
        simp_rw [intervalIntegral.integral_of_le hle]
        refine continuous_iff_continuousAt.mpr fun _ ↦ ?_
        let μT : Measure ℝ := volume.restrict (Set.Ioc (-T) T)
        have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
        exact continuousAt_of_dominated (bound := fun _ : ℝ ↦ B)
          (Filter.Eventually.of_forall fun _ ↦ (hg_cont.comp
            (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun t ↦ hB t _)
          (integrable_const B)
          (Filter.Eventually.of_forall fun _ ↦ (hg_cont.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_id.const_smul a)))).continuousAt)
      exact (L.continuous₂.comp₂ hh_cont (hcont_avg.const_smul (2 * T)⁻¹)).aestronglyMeasurable
    · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
      refine Filter.Eventually.of_forall fun z ↦ ?_
      have havg_le : ‖(2 * T)⁻¹ • ∫ t in (-T)..T, g t (x - a • z)‖ ≤ B := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hb : ‖∫ t in (-T)..T, g t (x - a • z)‖ ≤ B * (2 * T) := by
          simpa only [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * T)] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
              (f := fun t ↦ g t (x - a • z)) fun t _ ↦ hB t (x - a • z)
        exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hT.ne'])
      exact (L.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_left havg_le (mul_nonneg (norm_nonneg L) (norm_nonneg (h z))))
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      have hc := ((L (h z)).continuous.tendsto (0 : E₂)).comp (hg_mean (x - a • z))
      rwa [map_zero] at hc
  rw [integral_zero] at htend
  exact htend.congr' (by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T); exact (hswap T hT).symm)

/-- Joint continuity on `ℝ × EuclideanSpace ℝ (Fin n) × (0, ∞)` of a parameter-dependent scaled
convolution `∫ z, L (h z) (G_p (t, x - a ν • z, ν))`. -/
lemma continuousOn_scaledConv_param (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {h : EuclideanSpace ℝ (Fin n) → E₁}
    {G_p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ → E₂} {a : ℝ → ℝ}
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h)
    (ha_cont : ContinuousOn a (Set.Ioi 0))
    (hG_cont : ContinuousOn G_p (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hG_bdd : ∀ ν₀ > 0, ∃ B ≥ 0, ∀ t w ν, ν₀ / 2 < ν → ‖G_p (t, w, ν)‖ ≤ B) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        scaledConv L h (fun w ↦ G_p (p.1, w, p.2.2)) (a p.2.2) p.2.1)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) := by
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
  rintro ⟨t₀, x₀, ν₀⟩ ⟨-, -, hν₀ : 0 < ν₀⟩
  rcases hG_bdd ν₀ hν₀ with ⟨B, _, hB⟩
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hS_open : IsOpen (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (ν₀ / 2) :
      Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)
  have hmem : Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (ν₀ / 2) ∈ nhdsWithin (t₀, x₀, ν₀) S :=
    nhdsWithin_le_nhds (hS_open.mem_nhds ⟨trivial, trivial, half_lt_self hν₀⟩)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (‖L‖ * ‖h z‖) * B) ?_ ?_ ((hh_int.norm.const_mul ‖L‖).mul_const B) ?_
  · filter_upwards [hmem] with p hp
    have hpν0 : 0 < p.2.2 := (half_pos hν₀).trans hp.2.2
    have hc_z : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
        G_p (p.1, p.2.1 - a p.2.2 • z, p.2.2) :=
      hG_cont.comp_continuous (continuous_const.prodMk
        ((continuous_const.sub (continuous_id.const_smul (a p.2.2))).prodMk continuous_const))
        fun _ ↦ ⟨trivial, trivial, hpν0⟩
    exact (L.continuous₂.comp₂ hh_cont hc_z).aestronglyMeasurable
  · filter_upwards [hmem] with p hp
    exact Filter.Eventually.of_forall fun z ↦ (L.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_left (hB p.1 _ p.2.2 hp.2.2)
        (mul_nonneg (norm_nonneg L) (norm_nonneg (h z))))
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have ha_lim : Filter.Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ a p.2.2)
        (nhdsWithin (t₀, x₀, ν₀) S) (nhds (a ν₀)) :=
      (ha_cont ν₀ hν₀).tendsto.comp
        (continuousWithinAt_snd.snd.tendsto_nhdsWithin fun p hp ↦ hp.2.2)
    have harg : Filter.Tendsto
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, p.2.1 - a p.2.2 • z, p.2.2))
        (nhdsWithin (t₀, x₀, ν₀) S) (nhdsWithin (t₀, x₀ - a ν₀ • z, ν₀) S) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousWithinAt_fst.tendsto.prodMk_nhds
          ((continuousWithinAt_snd.fst.tendsto.sub (ha_lim.smul_const z)).prodMk_nhds
            continuousWithinAt_snd.snd.tendsto))
        (Filter.mem_of_superset self_mem_nhdsWithin fun p hp ↦ ⟨trivial, trivial, hp.2.2⟩)
    exact ((L (h z)).continuous.tendsto _).comp
      ((hG_cont (t₀, x₀ - a ν₀ • z, ν₀) ⟨trivial, trivial, hν₀⟩).tendsto.comp harg)

end ConvLemmas

private lemma hasErgodicMean_zero_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : ℝ → E} (hu_cont : Continuous u) (hu : HasErgodicMean u 0) (T : E →L[ℝ] F) :
    HasErgodicMean (fun t ↦ T (u t)) 0 := by
  have hc := (T.continuous.tendsto 0).comp hu
  rw [map_zero] at hc
  exact hc.congr fun R ↦ by
    dsimp only [Function.comp_apply]
    rw [map_smul, ← T.intervalIntegral_comp_comm (hu_cont.intervalIntegrable (-R) R)]

/-- All iterated spatial Fréchet derivatives `iteratedFDeriv ℝ k (scaledConv L h (g t) a)` of a
scaled smooth convolution of a zero-mean `IsUniformlyRAPOn Set.univ` family remain
`IsUniformlyRAPOn Set.univ` with zero ergodic mean. -/
lemma iteratedFDeriv_scaledConv_rap_and_ergodic {n : ℕ} {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {g : ℝ → EuclideanSpace ℝ (Fin n) → E₂} {a : ℝ} (ha : 0 < a)
    (hg : IsUniformlyRAPOn Set.univ g) (hg_mean : ∀ w, HasErgodicMean (fun t ↦ g t w) 0) :
    ∀ (k : ℕ) {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (L : E₁ →L[ℝ] E₂ →L[ℝ] F) {h : EuclideanSpace ℝ (Fin n) → E₁},
      HasCompactSupport h → ContDiff ℝ ∞ h →
      IsUniformlyRAPOn Set.univ
        (fun t x ↦ iteratedFDeriv ℝ k (scaledConv L h (g t) a) x) ∧
      ∀ x, HasErgodicMean (fun t ↦ iteratedFDeriv ℝ k (scaledConv L h (g t) a) x) 0 := by
  have hg_cont_uncurry : Continuous (Function.uncurry g) :=
    hg.2.1.continuous.comp (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ ↦ trivial))
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    hg_cont_uncurry.comp (continuous_const.prodMk continuous_id)
  rcases hg.1 with ⟨Cg, hCg⟩
  have hg_bdd : ∃ B ≥ 0, ∀ t w, ‖g t w‖ ≤ B :=
    ⟨max 0 Cg, le_max_left 0 Cg, fun t w ↦ (hCg t w trivial).trans (le_max_right 0 Cg)⟩
  intro k; induction k with
  | zero =>
    intro E₁ F _ _ _ _ _ L h hh_supp hh_smooth
    let e0 := (continuousMultilinearCurryFin0 ℝ
      (EuclideanSpace ℝ (Fin n)) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hbase_rap := isUniformlyRAPOn_scaledConv L a hh_supp hh_smooth.continuous hg
    have hbase_erg := fun x ↦
      hasErgodicMean_zero_scaledConv L a hh_supp hh_smooth.continuous hg_cont_uncurry hg_bdd
        hg_mean x
    have heq0 : (fun t x ↦ iteratedFDeriv ℝ 0 (scaledConv L h (g t) a) x) =
        fun t x ↦ e0 (scaledConv L h (g t) a x) := by ext t x m; rfl
    refine ⟨heq0 ▸ hbase_rap.comp_clm e0, fun x ↦ ?_⟩
    simpa only [congrFun (congrFun heq0 _) x] using hasErgodicMean_zero_comp_clm
      ((hbase_rap.isRemotelyAlmostPeriodic_eval trivial).1.1.continuous) (hbase_erg x) e0
  | succ k ih =>
    intro E₁ F _ _ _ _ _ L h hh_supp hh_smooth
    let L' := a⁻¹ • L.precompL (EuclideanSpace ℝ (Fin n))
    rcases ih L' (hh_supp.fderiv ℝ) (hh_smooth.fderiv_right (by simp)) with ⟨ih_rap, ih_erg⟩
    have hfderiv_eq : ∀ t,
        fderiv ℝ (scaledConv L h (g t) a) = scaledConv L' (fderiv ℝ h) (g t) a := fun t ↦ by
      rw [fderiv_scaledConv L ha hh_supp hh_smooth (hg_cont t)]
      ext x v; simp [scaledConv, L', integral_smul]
    let ek := (continuousMultilinearCurryRightEquiv' ℝ k
      (EuclideanSpace ℝ (Fin n)) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have heq_fn : (fun t x ↦ iteratedFDeriv ℝ (k + 1) (scaledConv L h (g t) a) x) =
        fun t x ↦ ek (iteratedFDeriv ℝ k (scaledConv L' (fderiv ℝ h) (g t) a) x) := by
      ext t x m; rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq t]; rfl
    refine ⟨heq_fn ▸ ih_rap.comp_clm ek, fun x ↦ ?_⟩
    simpa only [congrFun (congrFun heq_fn _) x] using hasErgodicMean_zero_comp_clm
      ((ih_rap.isRemotelyAlmostPeriodic_eval trivial).1.1.continuous) (ih_erg x) ek

end ScaledConvolution

/-! ### Neumann operator inversion `(1 + T)⁻¹` on `E →L[ℝ] E` -/

section OperatorInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Ring inverse `(1 + T)⁻¹` of `1 + T` in the Banach algebra `E →L[ℝ] E`. -/
noncomputable def invOneAdd (T : E →L[ℝ] E) : E →L[ℝ] E := Ring.inverse (1 + T)

private noncomputable def unitOneAdd {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) : (E →L[ℝ] E)ˣ :=
  Units.oneSub (-T) (by rw [norm_neg]; linarith)

private lemma val_unitOneAdd {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) :
    ((unitOneAdd hT : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 + T := by
  simp [unitOneAdd]

private lemma isUnit_one_add {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) : IsUnit (1 + T) :=
  val_unitOneAdd hT ▸ (unitOneAdd hT).isUnit

/-- Right inverse identity `(1 + T) * invOneAdd T = 1` when `‖T‖ ≤ 1 / 2`. -/
lemma mul_invOneAdd {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) : (1 + T) * invOneAdd T = 1 :=
  Ring.mul_inverse_cancel (1 + T) (isUnit_one_add hT)

/-- Left inverse identity `invOneAdd T * (1 + T) = 1` when `‖T‖ ≤ 1 / 2`. -/
lemma invOneAdd_mul {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) : invOneAdd T * (1 + T) = 1 :=
  Ring.inverse_mul_cancel (1 + T) (isUnit_one_add hT)

/-- Operator norm bound `‖invOneAdd T‖ ≤ 2` when `‖T‖ ≤ 1 / 2`. -/
lemma norm_invOneAdd_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) : ‖invOneAdd T‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
    have hv : (1 + T) (invOneAdd T v) = v := by
      simpa [mul_apply_eq_comp] using ContinuousLinearMap.ext_iff.mp (mul_invOneAdd hT) v
    have hsplit : invOneAdd T v = v - T (invOneAdd T v) := by
      rw [add_apply, one_apply_eq_self] at hv; exact eq_sub_of_add_eq hv
    have hle : ‖invOneAdd T v‖ ≤ ‖v‖ + (1 / 2) * ‖invOneAdd T v‖ := by
      calc ‖invOneAdd T v‖ = ‖v - T (invOneAdd T v)‖ := congrArg norm hsplit
        _ ≤ ‖v‖ + ‖T (invOneAdd T v)‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + (1 / 2) * ‖invOneAdd T v‖ := add_le_add le_rfl
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
    linarith

/-- Deviation bound `‖invOneAdd T - 1‖ ≤ 2 * ‖T‖` when `‖T‖ ≤ 1 / 2`. -/
lemma norm_invOneAdd_sub_one_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) :
    ‖invOneAdd T - 1‖ ≤ 2 * ‖T‖ := by
  have heq : invOneAdd T - 1 = -(invOneAdd T * T) := by
    calc invOneAdd T - 1 = invOneAdd T * 1 - invOneAdd T * (1 + T) := by
            rw [mul_one, invOneAdd_mul hT]
      _ = -(invOneAdd T * T) := by rw [mul_add, mul_one]; abel
  rw [heq, norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_invOneAdd_le hT) (norm_nonneg _))

/-- Perturbation bound `‖invOneAdd T₁ - invOneAdd T₂‖ ≤ 4 * ‖T₁ - T₂‖` on the `1 / 2`-ball. -/
lemma norm_invOneAdd_sub_le {T₁ T₂ : E →L[ℝ] E}
    (hT₁ : ‖T₁‖ ≤ 1 / 2) (hT₂ : ‖T₂‖ ≤ 1 / 2) :
    ‖invOneAdd T₁ - invOneAdd T₂‖ ≤ 4 * ‖T₁ - T₂‖ := by
  have heq : invOneAdd T₁ - invOneAdd T₂ = invOneAdd T₁ * (T₂ - T₁) * invOneAdd T₂ := by
    calc invOneAdd T₁ - invOneAdd T₂
        = invOneAdd T₁ * ((1 + T₂) * invOneAdd T₂) - (invOneAdd T₁ * (1 + T₁)) * invOneAdd T₂ := by
            rw [mul_invOneAdd hT₂, invOneAdd_mul hT₁, mul_one, one_mul]
      _ = invOneAdd T₁ * (T₂ - T₁) * invOneAdd T₂ := by noncomm_ring
  rw [heq, norm_sub_rev T₁ T₂]
  calc ‖invOneAdd T₁ * (T₂ - T₁) * invOneAdd T₂‖
      ≤ ‖invOneAdd T₁‖ * ‖T₂ - T₁‖ * ‖invOneAdd T₂‖ :=
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ ≤ 2 * ‖T₂ - T₁‖ * 2 := mul_le_mul
        (mul_le_mul_of_nonneg_right (norm_invOneAdd_le hT₁) (norm_nonneg _))
        (norm_invOneAdd_le hT₂) (norm_nonneg _) (by positivity)
    _ = 4 * ‖T₂ - T₁‖ := by ring

/-- `invOneAdd` is `4`-Lipschitz on `Metric.closedBall 0 (1 / 2)`. -/
lemma lipschitzOnWith_invOneAdd :
    LipschitzOnWith 4 (invOneAdd (E := E)) (Metric.closedBall 0 (1 / 2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun T₁ hT₁ T₂ hT₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hT₁ hT₂
  simpa [dist_eq_norm] using norm_invOneAdd_sub_le hT₁ hT₂

/-- Chain rule for `z ↦ invOneAdd (M z)` when `‖M y‖ ≤ 1 / 2`. -/
lemma hasFDerivAt_invOneAdd_comp {M : E → E →L[ℝ] E} {M' : E →L[ℝ] E →L[ℝ] E} {y : E}
    (hM : HasFDerivAt M M' y) (hb : ‖M y‖ ≤ 1 / 2) :
    HasFDerivAt (fun z ↦ invOneAdd (M z))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (invOneAdd (M y)) (invOneAdd (M y))).comp M') y := by
  let u := unitOneAdd hb
  have hu_inv : ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = invOneAdd (M y) := by
    dsimp [invOneAdd]; rw [← val_unitOneAdd hb, Ring.inverse_unit]
  have hd_inv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [val_unitOneAdd hb, hu_inv] at hd_inv
  exact hd_inv.comp y ((hasFDerivAt_const (1 : E →L[ℝ] E) y).add hM |>.congr_fderiv (zero_add M'))

/-- Operator norm bound `4 * ‖M'‖` on the Fréchet derivative of `z ↦ invOneAdd (M z)` when
`‖T‖ ≤ 1 / 2`. -/
lemma norm_invOneAdd_fderiv_le {T : E →L[ℝ] E} {M' : E →L[ℝ] E →L[ℝ] E}
    (hT : ‖T‖ ≤ 1 / 2) :
    ‖(-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
      (invOneAdd T) (invOneAdd T)).comp M'‖ ≤ 4 * ‖M'‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, norm_neg]
    calc ‖invOneAdd T * M' v * invOneAdd T‖
        ≤ ‖invOneAdd T‖ * ‖M' v‖ * ‖invOneAdd T‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * (‖M'‖ * ‖v‖) * 2 := mul_le_mul
          (mul_le_mul (norm_invOneAdd_le hT) (M'.le_opNorm v) (norm_nonneg _) (by norm_num))
          (norm_invOneAdd_le hT) (norm_nonneg _) (by positivity)
      _ = 4 * ‖M'‖ * ‖v‖ := by ring

end OperatorInversion

/-! ### Parametric exponential-filter continuity and joint Fréchet differentiability -/

section JointCalculusHelpers

/-- Joint continuity of `(t, w, ν) ↦ expFilter H t w ν` on
`ℝ × EuclideanSpace ℝ (Fin n) × (0, ∞)` for a bounded continuous field `H`. -/
lemma continuousOn_expFilter_param {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hH_cont : Continuous (Function.uncurry H)) (hB0 : 0 ≤ B) (hH_bdd : ∀ t w, ‖H t w‖ ≤ B) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ expFilter H p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) := by
  rintro ⟨t₀, w₀, ν₀⟩ ⟨-, -, hν₀ : 0 < ν₀⟩
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hS_open : IsOpen (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (ν₀ / 2) :
      Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)
  have hmem : Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (ν₀ / 2) ∈ nhdsWithin (t₀, w₀, ν₀) S :=
    nhdsWithin_le_nhds (hS_open.mem_nhds ⟨trivial, trivial, half_lt_self hν₀⟩)
  have hdom_int : Integrable (fun u : ℝ ↦ B * Real.exp (-(ν₀ / 2) * u))
      (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(ν₀ / 2) < 0) 0).const_mul B
  have htend : Filter.Tendsto
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∫ u in Set.Ioi 0, Real.exp (-p.2.2 * u) • H (p.1 - u) p.2.1)
      (nhdsWithin (t₀, w₀, ν₀) S)
      (nhds (∫ u in Set.Ioi 0, Real.exp (-ν₀ * u) • H (t₀ - u) w₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ B * Real.exp (-(ν₀ / 2) * u)) ?_ ?_ hdom_int ?_
    · filter_upwards [hmem] with p _
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (hH_cont.comp ((continuous_const.sub continuous_id).prodMk
          continuous_const))).aestronglyMeasurable
    · filter_upwards [hmem] with p hp
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hpν : ν₀ / 2 < p.2.2 := hp.2.2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul (hH_bdd _ _) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le hB0
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
      exact ((Real.continuous_exp.tendsto _).comp
        (continuousWithinAt_snd.snd.neg.tendsto.mul tendsto_const_nhds)).smul
        ((hH_cont.tendsto _).comp
          ((continuousWithinAt_fst.tendsto.sub tendsto_const_nhds).prodMk_nhds
            continuousWithinAt_snd.fst.tendsto))
  rw [← expFilter_eq_Ioi H t₀ w₀ ν₀] at htend
  exact htend.congr (fun p ↦ (expFilter_eq_Ioi H p.1 p.2.1 p.2.2).symm)

/-- Joint Fréchet differentiability of `(t, y) ↦ U t y` at `(t₀, y₀)` from a jointly continuous
time derivative `Ut` and spatial Fréchet derivative `Uy` at `(t₀, y₀)`. -/
lemma hasFDerivAt_joint_of_partials {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → E → F} {Ut : ℝ → E → F} {Uy : E →L[ℝ] F} {t₀ : ℝ} {y₀ : E}
    (hUt_deriv : ∀ t y, HasDerivAt (fun s ↦ U s y) (Ut t y) t)
    (hUt_cont : ContinuousAt (Function.uncurry Ut) (t₀, y₀))
    (hUy : HasFDerivAt (U t₀) Uy y₀) :
    HasFDerivAt (Function.uncurry U)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (Ut t₀ y₀) +
        Uy.comp (ContinuousLinearMap.snd ℝ ℝ E)) (t₀, y₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  rcases Metric.continuousAt_iff.mp hUt_cont (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hUt_near⟩
  rcases Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hUy)
        (half_pos hε)) with ⟨δ₂, hδ₂, hUy_near⟩
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun d hd ↦ ?_⟩
  rw [dist_zero_right] at hd
  have hdt : |d.1| < δ₁ := (le_max_left |d.1| ‖d.2‖).trans_lt (hd.trans_le (min_le_left _ _))
  have hdy₁ : ‖d.2‖ < δ₁ := (le_max_right |d.1| ‖d.2‖).trans_lt (hd.trans_le (min_le_left _ _))
  have hdy₂ : ‖d.2‖ < δ₂ := (le_max_right |d.1| ‖d.2‖).trans_lt (hd.trans_le (min_le_right _ _))
  have hmvt := (convex_uIcc t₀ (t₀ + d.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ U s (y₀ + d.2) - (s - t₀) • Ut t₀ y₀)
    (f' := fun s ↦ Ut s (y₀ + d.2) - Ut t₀ y₀)
    (fun s _ ↦ ((hUt_deriv s (y₀ + d.2)).sub
      (((hasDerivAt_id s).sub_const t₀).smul_const (Ut t₀ y₀) |>.congr_deriv
        (by simp))).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs_dist : |s - t₀| ≤ |d.1| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { rw [abs_le]; constructor <;> linarith [le_abs_self d.1, neg_abs_le d.1] }
      have hlt := hUt_near (x := (s, y₀ + d.2)) (by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left]
        exact max_lt (hs_dist.trans_lt hdt) hdy₁)
      rw [dist_eq_norm] at hlt; exact hlt.le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hmvt' : ‖U (t₀ + d.1) (y₀ + d.2) - U t₀ (y₀ + d.2) - d.1 • Ut t₀ y₀‖ ≤ (ε / 2) * |d.1| := by
    rw [sub_right_comm]; simpa [sub_self] using hmvt
  have hy' : ‖U t₀ (y₀ + d.2) - U t₀ y₀ - Uy d.2‖ ≤ (ε / 2) * ‖d.2‖ :=
    hUy_near (by simpa [dist_zero_right] using hdy₂)
  change ‖U (t₀ + d.1) (y₀ + d.2) - U t₀ y₀ - (d.1 • Ut t₀ y₀ + Uy d.2)‖ ≤ ε * ‖d‖
  rw [show U (t₀ + d.1) (y₀ + d.2) - U t₀ y₀ - (d.1 • Ut t₀ y₀ + Uy d.2) =
    (U (t₀ + d.1) (y₀ + d.2) - U t₀ (y₀ + d.2) - d.1 • Ut t₀ y₀) +
    (U t₀ (y₀ + d.2) - U t₀ y₀ - Uy d.2) by abel]
  calc ‖(U (t₀ + d.1) (y₀ + d.2) - U t₀ (y₀ + d.2) - d.1 • Ut t₀ y₀) +
          (U t₀ (y₀ + d.2) - U t₀ y₀ - Uy d.2)‖
      ≤ (ε / 2) * |d.1| + (ε / 2) * ‖d.2‖ := (norm_add_le _ _).trans (add_le_add hmvt' hy')
    _ ≤ (ε / 2) * ‖d‖ + (ε / 2) * ‖d‖ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left |d.1| ‖d.2‖) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right |d.1| ‖d.2‖) (by positivity))
    _ = ε * ‖d‖ := by ring

end JointCalculusHelpers

/-! ### Non-degenerate two-dimensional benchmark witness for `AveragingSetup` -/

section Benchmark

/-- Concrete non-autonomous two-dimensional vector field on `EuclideanSpace ℝ (Fin 2)` combining
periodic oscillation `cos t`, decaying perturbation `(1 + t^2)⁻¹`, and parameter shift `ν`. -/
noncomputable def twoDimBenchmarkField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (-1 + Real.cos t + (1 + t ^ 2)⁻¹ + ν) • x

/-- Concrete averaged vector field `-x` for `twoDimBenchmarkField` at `ν = 0`. -/
noncomputable def twoDimBenchmarkAvg (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := -x

/-- `twoDimBenchmarkField` satisfies `AveragingSetup 1 1` with averaged field `-x` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem averagingSetup_twoDim_benchmark :
    AveragingSetup 1 1 twoDimBenchmarkField twoDimBenchmarkAvg := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let W : Set E₂ := Metric.closedBall 0 1
  let c : ℝ → ℝ → ℝ := fun t ν ↦ -1 + Real.cos t + (1 + t ^ 2)⁻¹ + ν
  have hcos_rap : IsRemotelyAlmostPeriodic Real.cos :=
    isRemotelyAlmostPeriodic_of_odeIsBohrAlmostPeriodic
      (odeIsBohrAlmostPeriodic_of_periodic Real.cos_periodic Real.two_pi_pos Real.continuous_cos)
  have hc_rap : ∀ ν : ℝ, IsRemotelyAlmostPeriodic (fun t ↦ c t ν) := fun ν ↦
    (((isRemotelyAlmostPeriodic_const (-1 : ℝ)).add hcos_rap).add
      isRemotelyAlmostPeriodic_inv_one_add_sq).add (isRemotelyAlmostPeriodic_const ν)
  have hfderiv_c : ∀ t ν (x : E₂),
      HasFDerivAt (fun z ↦ twoDimBenchmarkField t z ν) (c t ν • ContinuousLinearMap.id ℝ E₂) x :=
    fun t ν x ↦ ((hasFDerivAt_id x).const_smul (c t ν)).congr_fderiv (by ext v; simp)
  refine
    { r_pos := zero_lt_one
      ν_pos := zero_lt_one
      cont := ?_
      rap := ?_
      diff_on := fun t ν _ x _ ↦ (hfderiv_c t ν x).differentiableAt
      fderiv_equi := fun ν _ ε hε ↦ ⟨1, zero_lt_one, fun t x _ y _ _ ↦ by
        rw [(hfderiv_c t ν x).fderiv, (hfderiv_c t ν y).fderiv, sub_self, norm_zero]; exact hε.le⟩
      tendsto_f := fun ε hε ↦ ⟨ε, hε, fun ν hν hν_lt t x hx ↦ by
        have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hsub : twoDimBenchmarkField t x ν - twoDimBenchmarkField t x 0 = ν • x := by
          dsimp [twoDimBenchmarkField]; rw [← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hν.1]
        exact (mul_le_of_le_one_right hν.1 hx1).trans hν_lt.le⟩
      tendsto_fderiv := fun ε hε ↦ ⟨ε / (‖ContinuousLinearMap.id ℝ E₂‖ + 1), by positivity,
        fun ν hν hν_lt t x _ ↦ by
          have hden : 0 < ‖ContinuousLinearMap.id ℝ E₂‖ + 1 := by positivity
          rw [(hfderiv_c t ν x).fderiv, (hfderiv_c t 0 x).fderiv, ← sub_smul,
            show c t ν - c t 0 = ν by dsimp [c]; ring, norm_smul, Real.norm_of_nonneg hν.1]
          calc ν * ‖ContinuousLinearMap.id ℝ E₂‖
              ≤ (ε / (‖ContinuousLinearMap.id ℝ E₂‖ + 1)) * (‖ContinuousLinearMap.id ℝ E₂‖ + 1) :=
                mul_le_mul hν_lt.le (by linarith) (norm_nonneg _) (div_pos hε hden).le
            _ = ε := div_mul_cancel₀ ε hden.ne'⟩
      mean := ?_ }
  · have hc_cont : Continuous (fun p : ℝ × E₂ × ℝ ↦ c p.1 p.2.2) :=
      (((continuous_const.add (Real.continuous_cos.comp continuous_fst)).add
        ((continuous_const.add (continuous_fst.pow 2)).inv₀
          fun p ↦ by dsimp; linarith [sq_nonneg p.1])).add
        (continuous_snd.comp continuous_snd))
    exact (hc_cont.smul (continuous_fst.comp continuous_snd)).continuousOn
  · intro ν _
    have hc_W := (hc_rap ν).isUniformlyRAPOn_const_snd W
    have hid_W : IsUniformlyRAPOn W (fun _ x ↦ x) :=
      isUniformlyRAPOn_const_fst uniformContinuous_id.uniformContinuousOn
        ⟨1, fun x hx ↦ by dsimp [W] at hx; rwa [Metric.mem_closedBall, dist_zero_right] at hx⟩
    exact (hc_W.comp_clm (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply hid_W
  · have hm := hasUniformMeanOn_periodic_add_tendsto_zero (W := W)
      (P := 2 * Real.pi) Real.two_pi_pos
      (f_per := fun t (x : E₂) ↦ (-1 + Real.cos t) • x)
      (f_van := fun t (x : E₂) ↦ (1 + t ^ 2)⁻¹ • x)
      (fun t x _ ↦ by simp [Real.cos_add_two_pi])
      (fun x _ ↦ (continuous_const.add Real.continuous_cos).smul continuous_const)
      ⟨2, fun t _ x hx ↦ by
        dsimp [W] at hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |-1 + Real.cos t| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
        exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans habs⟩
      (fun x _ ↦ ((continuous_const.add (continuous_id.pow 2)).inv₀
        fun t ↦ by dsimp; linarith [sq_nonneg t]).smul continuous_const)
      ⟨1, fun t x hx ↦ by
        dsimp [W] at hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) hx).trans
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))⟩
      (fun ε hε ↦ ⟨Real.sqrt (ε⁻¹) + 1, by positivity, fun t ht x hx ↦ by
        dsimp [W] at hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hsq : ε⁻¹ ≤ 1 + t ^ 2 := by
          have h1 : Real.sqrt (ε⁻¹) ≤ |t| := by linarith
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rw [Real.sq_sqrt (by positivity), sq_abs] at h2; linarith
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) hx).trans (inv_le_of_inv_le₀ hε hsq)⟩)
    have havg_eq : (fun x : E₂ ↦ (2 * Real.pi)⁻¹ •
        ∫ t in (0 : ℝ)..(2 * Real.pi), (-1 + Real.cos t) • x) = twoDimBenchmarkAvg := by
      ext x i
      have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), (-1 + Real.cos t) = -(2 * Real.pi) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (Real.continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const,
          integral_cos, Real.sin_two_pi, Real.sin_zero]
        simp
      have hsmul_int : (∫ t in (0 : ℝ)..(2 * Real.pi), (-1 + Real.cos t) • x) =
          (∫ t in (0 : ℝ)..(2 * Real.pi), (-1 + Real.cos t)) • x := by
        simp
      rw [hsmul_int, hcos_int, smul_smul]
      have hcoef : (2 * Real.pi)⁻¹ * -(2 * Real.pi) = -1 := by
        field_simp [Real.two_pi_pos.ne']
      rw [hcoef, neg_one_smul]; rfl
    rw [havg_eq] at hm
    refine fun ε hε ↦ ?_
    rcases hm ε hε with ⟨T₀, hT₀, hT₀_m⟩
    refine ⟨T₀, hT₀, fun T hT s x hx ↦ ?_⟩
    have heq_f : ∀ u, twoDimBenchmarkField (s - u) x 0 =
        (-1 + Real.cos (s - u)) • x + (1 + (s - u) ^ 2)⁻¹ • x := fun u ↦ by
      dsimp [twoDimBenchmarkField]; rw [← add_smul]; congr 1; ring
    simpa only [heq_f] using hT₀_m T hT s x hx

end Benchmark

end Papers.arxiv_2509_11069
