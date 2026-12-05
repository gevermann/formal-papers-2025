module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Bechihi, Aristotelis Kapnopoulos,
   "Region of Attraction Estimate Learning and Verification for Nonlinear Systems using
   Neural-Network-based Lyapunov Functions", arXiv:2511.11026 (v1),
   https://arxiv.org/abs/2511.11026. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Papers.arxiv_2511_11026.Candidate
public import Papers.arxiv_2511_11026.Preliminaries

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Origin-Neighborhood Stability Analysis and SMT-Based Region of Attraction Verification

This module formalizes Subsection III-C (Verification of the Lyapunov Function Properties) of
Bechihi and Kapnopoulos (`arXiv:2511.11026v1`) under standard Lean axioms on
`EuclideanSpace ℝ (Fin n)`:

1. **Smoothness bounds of the nonlinear dynamics**: first-order Taylor decomposition
   `f(x) = A x + g(x)` (`nonlinearRemainder`), little-`o` decay at `0`, ray and closed-ball
   smoothness constants `rayJacobianBound`, `rayHessianBound`, `ballJacobianBound`, and
   `ballHessianBound`, positivity of $C_f$ for Hurwitz linearizations, and Taylor ball bounds.
2. **Remainder bounds for the one-hidden-layer `tanh` network**: remainders `neuralRemainderR` and
   `neuralGradRemainderS`, origin limits, sharp rational bounds with constants $2/5$ and $4/5$, and
   operator-norm bounds $|r(x)| \le \|W_2\| \|W_1\|^2 \|x\|^2$ and
   $\|s(x)\| \le \|W_2\| \|W_1\|^2 \|x\|$.
3. **Quadratic matrix design $P_\theta$ and strict decay near the origin**: continuous Lyapunov
   matrix `lyapunovIdentityMatrix` ($A^\top P_1 + P_1 A = -I$), threshold `alphaUnderline`,
   `constructedPMatrix` ($P_\theta = \alpha P_1 - (W_2 D W_1)^\top (W_2 D W_1)$), orbital remainder
   `lyapunovRemainderRho`, and strict decay on $\mathcal{B}_\varepsilon$ (`originDecayRadius`,
   `strict_decay_on_origin_ball`).
4. **Continuous verification via $\ell_\infty$ hypercubes and SMT pruning**: `linftyHypercube`,
   `violationFormula`, level-closed grid pruning `pruneGridByVerification`, continuous soundness and
   automatic sublevel compactness (`verified_sublevelSet_subset_regionOfAttraction`), positive
   certified sublevel existence (`exists_pos_certified_sublevel_neuralLyapunov`,
   `certified_origin_and_smt_roa_neuralLyapunov`), and a 2D cubic nonlinear benchmark witness.

## Main declarations

* `Papers.arxiv_2511_11026.nonlinearRemainder`,
  `Papers.arxiv_2511_11026.nonlinearRemainder_isLittleO`,
  `Papers.arxiv_2511_11026.rayJacobianBound`, `Papers.arxiv_2511_11026.rayHessianBound`,
  `Papers.arxiv_2511_11026.ballJacobianBound`, `Papers.arxiv_2511_11026.ballHessianBound`,
  `Papers.arxiv_2511_11026.ballJacobianBound_pos_of_isHurwitzStable`,
  `Papers.arxiv_2511_11026.norm_apply_and_nonlinearRemainder_le_on_closedBall`
* `Papers.arxiv_2511_11026.neuralRemainderR`, `Papers.arxiv_2511_11026.neuralGradRemainderS`,
  `Papers.arxiv_2511_11026.l2_opNorm_neuralGradRemainderS_le_four_fifths`,
  `Papers.arxiv_2511_11026.abs_neuralRemainderR_le_two_fifths`,
  `Papers.arxiv_2511_11026.abs_neuralRemainderR_le`,
  `Papers.arxiv_2511_11026.l2_opNorm_neuralGradRemainderS_le`
* `Papers.arxiv_2511_11026.lyapunovIdentityMatrix`,
  `Papers.arxiv_2511_11026.lyapunovIdentityMatrix_posDef`,
  `Papers.arxiv_2511_11026.transpose_mul_lyapunovIdentityMatrix_add`,
  `Papers.arxiv_2511_11026.eq_lyapunovIdentityMatrix_of_lyapunov_eq`,
  `Papers.arxiv_2511_11026.alphaUnderline`, `Papers.arxiv_2511_11026.constructedPMatrix`,
  `Papers.arxiv_2511_11026.constructedPMatrix_posDef`,
  `Papers.arxiv_2511_11026.lyapunovRemainderRho`, `Papers.arxiv_2511_11026.epsilonDelta`,
  `Papers.arxiv_2511_11026.originDecayRadius`,
  `Papers.arxiv_2511_11026.strict_decay_on_origin_ball`
* `Papers.arxiv_2511_11026.linftyHypercube`, `Papers.arxiv_2511_11026.violationFormula`,
  `Papers.arxiv_2511_11026.pruneGridByVerification`,
  `Papers.arxiv_2511_11026.strict_decay_on_verified_hypercube_union`,
  `Papers.arxiv_2511_11026.verified_sublevelSet_subset_regionOfAttraction`,
  `Papers.arxiv_2511_11026.exists_pos_certified_sublevel_neuralLyapunov`,
  `Papers.arxiv_2511_11026.certified_origin_and_smt_roa_neuralLyapunov`,
  `Papers.arxiv_2511_11026.cubicDamping_origin_and_smt_witness`

## Source correspondence

* Source file: `root.tex` (`arXiv:2511.11026v1`), Subsection III-C
  (lines 290–376).
* `\label{sec:analysis_origin}`, `\label{eq:Cf_and_Cg}` (lines 293–313): `nonlinearRemainder`,
  `rayJacobianBound`, `rayHessianBound`, `ballJacobianBound`, `ballHessianBound`,
  `norm_apply_and_nonlinearRemainder_le_on_closedBall`.
* `\label{eq:bound_r}`, `\label{eq:bound_s}` (lines 315–336): `neuralRemainderR`,
  `neuralGradRemainderS`, `abs_neuralRemainderR_le`, `l2_opNorm_neuralGradRemainderS_le`.
* Design of $P_\theta$ and strict decay in $\mathcal{B}_\varepsilon$ (lines 338–357):
  `lyapunovIdentityMatrix`, `alphaUnderline`, `constructedPMatrix`, `lyapunovRemainderRho`,
  `epsilonDelta`, `originDecayRadius`, `strict_decay_on_origin_ball`.
* `\label{sec:verification}`, `\label{eq:violation_formula}` (lines 359–376): `linftyHypercube`,
  `violationFormula`, `pruneGridByVerification`, `strict_decay_on_verified_hypercube_union`,
  `verified_sublevelSet_subset_regionOfAttraction`, `exists_pos_certified_sublevel_neuralLyapunov`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_11026

/-! ### 1. Smoothness Bounds of the Dynamics Model -/

/-- Nonlinear Taylor remainder $g(x) = f(x) - A x$ of `f` around the origin, where
$A = \frac{\partial f}{\partial x}(0)$ is `jacobianMatrix f 0`. -/
noncomputable def nonlinearRemainder {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f 0) x

/-- Definitional unfolding of `nonlinearRemainder`. -/
theorem nonlinearRemainder_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearRemainder f x = f x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f 0) x := by rfl

/-- Equivalent expression for `nonlinearRemainder` using `fderiv ℝ f 0`. -/
theorem nonlinearRemainder_eq_sub_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearRemainder f x = f x - fderiv ℝ f 0 x := by
  rw [nonlinearRemainder_def, toEuclideanCLM_jacobianMatrix]

/-- First-order decomposition $f(x) = A x + g(x)$ around the origin. -/
theorem apply_eq_linear_add_nonlinearRemainder {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    f x = Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f 0) x + nonlinearRemainder f x := by
  simp [nonlinearRemainder_def]

/-- When `f 0 = 0`, `nonlinearRemainder f` vanishes at the origin. -/
theorem nonlinearRemainder_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf0 : f 0 = 0) :
    nonlinearRemainder f 0 = 0 := by
  simp [nonlinearRemainder_def, hf0]

/-- Little-`o` decay `g(x) = o(x)` at the origin when `f 0 = 0` and `f` is differentiable at `0`. -/
theorem nonlinearRemainder_isLittleO {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (hdiff : DifferentiableAt ℝ f 0) :
    nonlinearRemainder f =o[nhds 0] id :=
  hdiff.hasFDerivAt.isLittleO.congr'
    (Eventually.of_forall fun _ ↦ by simp [nonlinearRemainder_eq_sub_fderiv, hf0])
    (Eventually.of_forall fun _ ↦ sub_zero _)

/-- Quotient limit `‖g(x)‖ / ‖x‖ → 0` as `x → 0` when `f 0 = 0` and `f` is differentiable at `0`. -/
theorem tendsto_norm_nonlinearRemainder_div_norm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (hdiff : DifferentiableAt ℝ f 0) :
    Tendsto (fun x ↦ ‖nonlinearRemainder f x‖ / ‖x‖) (nhds 0) (nhds 0) := by
  simpa using (nonlinearRemainder_isLittleO hf0 hdiff).norm_norm.tendsto_div_nhds_zero

/-- Pointwise ray Jacobian supremum $C_f(x) = \sup_{t \in [0, 1]} \|Df(t x)\|$. -/
noncomputable def rayJacobianBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖fderiv ℝ f (t • x)‖) '' Set.Icc 0 1)

/-- Definitional unfolding of `rayJacobianBound`. -/
theorem rayJacobianBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    rayJacobianBound f x = sSup ((fun t : ℝ ↦ ‖fderiv ℝ f (t • x)‖) '' Set.Icc 0 1) := by rfl

/-- Pointwise ray second-derivative supremum
$C_g(x) = \frac{1}{2} \sup_{t \in [0, 1]} \|D^2 f(tx)\|$. -/
noncomputable def rayHessianBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * sSup ((fun t : ℝ ↦ ‖fderiv ℝ (fderiv ℝ f) (t • x)‖) '' Set.Icc 0 1)

/-- Definitional unfolding of `rayHessianBound`. -/
theorem rayHessianBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    rayHessianBound f x =
      (1 / 2) * sSup ((fun t : ℝ ↦ ‖fderiv ℝ (fderiv ℝ f) (t • x)‖) '' Set.Icc 0 1) := by rfl

/-- Uniform closed-ball Jacobian bound $C_f = \sup_{\|x\| \le \delta} C_f(x)$. -/
noncomputable def ballJacobianBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  sSup ((rayJacobianBound f) '' Metric.closedBall 0 δ)

/-- Definitional unfolding of `ballJacobianBound`. -/
theorem ballJacobianBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ballJacobianBound f δ = sSup ((rayJacobianBound f) '' Metric.closedBall 0 δ) := by rfl

/-- Uniform closed-ball Hessian bound $C_g = \sup_{\|x\| \le \delta} C_g(x)$. -/
noncomputable def ballHessianBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  sSup ((rayHessianBound f) '' Metric.closedBall 0 δ)

/-- Definitional unfolding of `ballHessianBound`. -/
theorem ballHessianBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ballHessianBound f δ = sSup ((rayHessianBound f) '' Metric.closedBall 0 δ) := by rfl

private lemma smul_mem_closedBall_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {δ t : ℝ}
    (hx : x ∈ Metric.closedBall 0 δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x ∈ Metric.closedBall 0 δ := by
  have hx_norm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans hx_norm

private lemma continuousAt_comp_ray {n : ℕ} {α : Type*} [TopologicalSpace α]
    {G : EuclideanSpace ℝ (Fin n) → α} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hG : ContinuousAt G (t • x)) : ContinuousAt (fun s : ℝ ↦ G (s • x)) t :=
  ContinuousAt.comp (g := G) (f := fun s : ℝ ↦ s • x) hG
    ((continuous_id.smul continuous_const : Continuous fun s : ℝ ↦ s • x).continuousAt)

private lemma contDiffAt_fderiv_of_contDiffOn_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hz : z ∈ D) :
    ContDiffAt ℝ 1 (fderiv ℝ f) z :=
  (hf.contDiffAt (hD.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)

private lemma continuousAt_fderiv_fderiv_of_contDiffOn_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hz : z ∈ D) :
    ContinuousAt (fderiv ℝ (fderiv ℝ f)) z :=
  ((contDiffAt_fderiv_of_contDiffOn_two hD hf hz).fderiv_right (m := 0) (by norm_num)).continuousAt

private lemma bddAbove_rayJacobian_set {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hx : x ∈ Metric.closedBall 0 δ) :
    BddAbove ((fun t : ℝ ↦ ‖fderiv ℝ f (t • x)‖) '' Set.Icc 0 1) :=
  isCompact_Icc.bddAbove_image fun _ ht ↦
    ((continuousAt_comp_ray (contDiffAt_fderiv_of_contDiffOn_two hD hf
      (hsub (smul_mem_closedBall_zero hx ht))).continuousAt).norm).continuousWithinAt

private lemma bddAbove_rayHessian_set {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hx : x ∈ Metric.closedBall 0 δ) :
    BddAbove ((fun t : ℝ ↦ ‖fderiv ℝ (fderiv ℝ f) (t • x)‖) '' Set.Icc 0 1) :=
  isCompact_Icc.bddAbove_image fun _ ht ↦
    ((continuousAt_comp_ray (continuousAt_fderiv_fderiv_of_contDiffOn_two hD hf
      (hsub (smul_mem_closedBall_zero hx ht)))).norm).continuousWithinAt

private lemma bddAbove_ballJacobian_set {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) :
    BddAbove ((rayJacobianBound f) '' Metric.closedBall 0 δ) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 δ).image_of_continuousOn fun z hz ↦
    ((contDiffAt_fderiv_of_contDiffOn_two hD hf (hsub hz)).continuousAt.norm).continuousWithinAt
    ).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine csSup_le ⟨‖fderiv ℝ f ((0 : ℝ) • x)‖, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hM ⟨t • x, smul_mem_closedBall_zero hx ht, rfl⟩).trans (le_max_left M 0)

private lemma bddAbove_ballHessian_set {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) :
    BddAbove ((rayHessianBound f) '' Metric.closedBall 0 δ) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 δ).image_of_continuousOn fun z hz ↦
    ((continuousAt_fderiv_fderiv_of_contDiffOn_two hD hf
      (hsub hz)).norm).continuousWithinAt).bddAbove
  refine ⟨(1 / 2) * max M 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine csSup_le ⟨‖fderiv ℝ (fderiv ℝ f) ((0 : ℝ) • x)‖, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hM ⟨t • x, smul_mem_closedBall_zero hx ht, rfl⟩).trans (le_max_left M 0)

/-- For any `x` in the closed ball of radius `δ`, `rayJacobianBound f x ≤ ballJacobianBound f δ`. -/
theorem rayJacobianBound_le_ballJacobianBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hx : x ∈ Metric.closedBall 0 δ) :
    rayJacobianBound f x ≤ ballJacobianBound f δ :=
  le_csSup (bddAbove_ballJacobian_set hD hf hsub) ⟨x, hx, rfl⟩

/-- For any `x` in the closed ball of radius `δ`, `rayHessianBound f x ≤ ballHessianBound f δ`. -/
theorem rayHessianBound_le_ballHessianBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hx : x ∈ Metric.closedBall 0 δ) :
    rayHessianBound f x ≤ ballHessianBound f δ :=
  le_csSup (bddAbove_ballHessian_set hD hf hsub) ⟨x, hx, rfl⟩

/-- The operator norm of `fderiv ℝ f 0` is bounded above by `ballJacobianBound f δ`. -/
theorem opNorm_fderiv_zero_le_ballJacobianBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hδ : 0 ≤ δ)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) :
    ‖fderiv ℝ f 0‖ ≤ ballJacobianBound f δ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ
  have hray : ‖fderiv ℝ f 0‖ ≤ rayJacobianBound f 0 :=
    le_csSup (bddAbove_rayJacobian_set hD hf hsub h0) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  exact hray.trans (rayJacobianBound_le_ballJacobianBound hD hf hsub h0)

/-- Nonnegativity of `ballJacobianBound f δ` on a $C^2$ closed ball around the origin. -/
theorem ballJacobianBound_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hδ : 0 ≤ δ)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) :
    0 ≤ ballJacobianBound f δ :=
  (norm_nonneg (fderiv ℝ f 0)).trans (opNorm_fderiv_zero_le_ballJacobianBound hD hf hδ hsub)

/-- Nonnegativity of `ballHessianBound f δ` on a $C^2$ closed ball around the origin. -/
theorem ballHessianBound_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hδ : 0 ≤ δ)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) :
    0 ≤ ballHessianBound f δ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ
  have hray : 0 ≤ rayHessianBound f 0 :=
    mul_nonneg (by positivity) ((norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans
      (le_csSup (bddAbove_rayHessian_set hD hf hsub h0) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩))
  exact hray.trans (rayHessianBound_le_ballHessianBound hD hf hsub h0)

/-- When `n ≠ 0` and `jacobianMatrix f 0` is Hurwitz stable, `ballJacobianBound f δ > 0`. -/
theorem ballJacobianBound_pos_of_isHurwitzStable {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hδ : 0 ≤ δ)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hHurwitz : (jacobianMatrix f 0).IsHurwitzStable) : 0 < ballJacobianBound f δ := by
  have hne : fderiv ℝ f 0 ≠ 0 := fun hzero ↦ by
    have hmat : jacobianMatrix f 0 = 0 := by rw [jacobianMatrix_def, hzero, map_zero]
    have hroots := (isHurwitzStable_iff_charpoly_roots_re_neg (jacobianMatrix f 0)).mp hHurwitz 0
    rw [hmat, Matrix.map_zero _ (map_zero _), Matrix.charpoly_zero, Fintype.card_fin,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (NeZero.ne n)] at hroots
    exact absurd (hroots rfl) (by simp)
  exact (norm_pos_iff.mpr hne).trans_le (opNorm_fderiv_zero_le_ballJacobianBound hD hf hδ hsub)

private lemma norm_sub_le_of_unit_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ φ' : ℝ → E} {b : ℝ → ℝ}
    (hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc 0 1)) (hb_int : IntervalIntegrable b volume 0 1)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t‖ ≤ b t) :
    ‖φ 1 - φ 0‖ ≤ ∫ t in (0 : ℝ)..1, b t := by
  have hint : IntervalIntegrable φ' volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hb t ⟨ht.1.le, ht.2⟩) hb_int

/-- Pointwise first-order ray bound `‖f x‖ ≤ rayJacobianBound f x * ‖x‖`. -/
theorem norm_apply_le_rayJacobianBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hf0 : f 0 = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 δ) :
    ‖f x‖ ≤ rayJacobianBound f x * ‖x‖ := by
  let evalX := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) x
  have h := norm_sub_le_of_unit_hasDerivAt
    (φ := fun s ↦ f (s • x)) (φ' := fun t ↦ fderiv ℝ f (t • x) x)
    (b := fun _ ↦ rayJacobianBound f x * ‖x‖)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hzD : t • x ∈ D := hsub (smul_mem_closedBall_zero hx ht)
      exact (((hf.contDiffAt (hD.mem_nhds hzD)).differentiableAt (by norm_num)).hasFDerivAt
        ).comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x))
    (fun t ht ↦ (evalX.continuous.continuousAt.comp (continuousAt_comp_ray
      (contDiffAt_fderiv_of_contDiffOn_two hD hf
        (hsub (smul_mem_closedBall_zero hx ht))).continuousAt)).continuousWithinAt)
    intervalIntegrable_const
    (fun t ht ↦ (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_rayJacobian_set hD hf hsub hx) ⟨t, ht, rfl⟩) (norm_nonneg x)))
  simpa [hf0] using h

/-- Pointwise second-order ray bound `‖nonlinearRemainder f x‖ ≤ rayHessianBound f x * ‖x‖ ^ 2`. -/
theorem norm_nonlinearRemainder_le_rayHessianBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hf0 : f 0 = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 δ) :
    ‖nonlinearRemainder f x‖ ≤ rayHessianBound f x * ‖x‖ ^ 2 := by
  let M_H : ℝ := sSup ((fun s : ℝ ↦ ‖fderiv ℝ (fderiv ℝ f) (s • x)‖) '' Set.Icc 0 1)
  have hMH_bdd := bddAbove_rayHessian_set hD hf hsub hx
  let evalX := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) x
  have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (t • x) x - fderiv ℝ f 0 x‖ ≤ M_H * ‖x‖ ^ 2 * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have hst : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t ∈ Set.Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    let evalTX := evalX.comp (ContinuousLinearMap.apply ℝ _ (t • x))
    have hs := norm_sub_le_of_unit_hasDerivAt
      (φ := fun r ↦ fderiv ℝ f ((r * t) • x) x)
      (φ' := fun s ↦ (fderiv ℝ (fderiv ℝ f) ((s * t) • x) (t • x)) x)
      (b := fun _ ↦ M_H * ‖x‖ ^ 2 * t)
      (fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hzD : (s * t) • x ∈ D := hsub (smul_mem_closedBall_zero hx (hst s hs))
        have hfd2 := ((contDiffAt_fderiv_of_contDiffOn_two hD hf hzD).differentiableAt
          one_ne_zero).hasFDerivAt
        have hsmul : HasDerivAt (fun r : ℝ ↦ (r * t) • x) (t • x) s := by
          simpa [mul_smul] using ((hasDerivAt_id s).mul_const t).smul_const x
        exact evalX.hasFDerivAt.comp_hasDerivAt s (hfd2.comp_hasDerivAt s hsmul))
      (fun s hs ↦ by
        have hzD : (s * t) • x ∈ D := hsub (smul_mem_closedBall_zero hx (hst s hs))
        have hc_inner : ContinuousAt (fun r : ℝ ↦ fderiv ℝ (fderiv ℝ f) ((r * t) • x)) s := by
          simpa [mul_smul] using continuousAt_comp_ray (x := t • x) (t := s)
            (by simpa [mul_smul] using continuousAt_fderiv_fderiv_of_contDiffOn_two hD hf hzD)
        exact (evalTX.continuous.continuousAt.comp hc_inner).continuousWithinAt)
      intervalIntegrable_const
      (fun s hs ↦ by
        have hMH_le : ‖fderiv ℝ (fderiv ℝ f) ((s * t) • x)‖ ≤ M_H :=
          le_csSup hMH_bdd ⟨s * t, hst s hs, rfl⟩
        calc ‖(fderiv ℝ (fderiv ℝ f) ((s * t) • x) (t • x)) x‖
            ≤ ‖fderiv ℝ (fderiv ℝ f) ((s * t) • x) (t • x)‖ * ‖x‖ :=
              ContinuousLinearMap.le_opNorm _ x
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) ((s * t) • x)‖ * ‖t • x‖) * ‖x‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ (t • x)
          _ ≤ (M_H * (t * ‖x‖)) * ‖x‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht0]; gcongr
          _ = M_H * ‖x‖ ^ 2 * t := by ring)
    simpa using hs
  have hstep2 := norm_sub_le_of_unit_hasDerivAt
    (φ := fun s ↦ f (s • x) - fderiv ℝ f 0 (s • x))
    (φ' := fun t ↦ fderiv ℝ f (t • x) x - fderiv ℝ f 0 x)
    (b := fun t ↦ M_H * ‖x‖ ^ 2 * t)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hzD : t • x ∈ D := hsub (smul_mem_closedBall_zero hx ht)
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact ((((hf.contDiffAt (hD.mem_nhds hzD)).differentiableAt
        (by norm_num)).hasFDerivAt).comp_hasDerivAt t hsmul).sub
        ((fderiv ℝ f 0).hasFDerivAt.comp_hasDerivAt t hsmul))
    (ContinuousOn.sub (fun t ht ↦ (evalX.continuous.continuousAt.comp (continuousAt_comp_ray
      (contDiffAt_fderiv_of_contDiffOn_two hD hf
        (hsub (smul_mem_closedBall_zero hx ht))).continuousAt)).continuousWithinAt)
      continuousOn_const)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hstep1
  rw [nonlinearRemainder_eq_sub_fderiv]
  calc ‖f x - fderiv ℝ f 0 x‖
      ≤ ∫ t in (0 : ℝ)..1, M_H * ‖x‖ ^ 2 * t := by simpa [hf0] using hstep2
    _ = (M_H * ‖x‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := intervalIntegral.integral_const_mul _ _
    _ = rayHessianBound f x * ‖x‖ ^ 2 := by rw [integral_id, rayHessianBound_def]; ring

/-- Uniform closed-ball smoothness bounds: on `Metric.closedBall 0 δ`,
`‖f x‖ ≤ ballJacobianBound f δ * ‖x‖` and
`‖nonlinearRemainder f x‖ ≤ ballHessianBound f δ * ‖x‖ ^ 2`. -/
theorem norm_apply_and_nonlinearRemainder_le_on_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D) (hf0 : f 0 = 0) :
    ∀ x ∈ Metric.closedBall 0 δ,
      ‖f x‖ ≤ ballJacobianBound f δ * ‖x‖ ∧
        ‖nonlinearRemainder f x‖ ≤ ballHessianBound f δ * ‖x‖ ^ 2 := fun x hx ↦
  ⟨(norm_apply_le_rayJacobianBound hD hf hsub hf0 hx).trans
    (mul_le_mul_of_nonneg_right (rayJacobianBound_le_ballJacobianBound hD hf hsub hx)
      (norm_nonneg x)),
   (norm_nonlinearRemainder_le_rayHessianBound hD hf hsub hf0 hx).trans
    (mul_le_mul_of_nonneg_right (rayHessianBound_le_ballHessianBound hD hf hsub hx)
      (sq_nonneg ‖x‖))⟩

/-! ### 2. Bounds of the Neural Network Model -/

/-- Second-order Taylor remainder $r(x) = \varphi_\theta(x) - \varphi_\theta(0) - W_2 D W_1 x$ of
`neuralNet θ` around the origin. -/
noncomputable def neuralRemainderR {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  neuralNet θ x - neuralNet θ 0 - (neuralLinearMatrix θ *ᵥ x.ofLp) 0

/-- Definitional unfolding of `neuralRemainderR`. -/
theorem neuralRemainderR_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralRemainderR θ x = neuralNet θ x - neuralNet θ 0 - (neuralLinearMatrix θ *ᵥ x.ofLp) 0 := by
  rfl

/-- At `x = 0`, `neuralRemainderR θ 0` vanishes. -/
@[simp, grind =]
theorem neuralRemainderR_zero {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    neuralRemainderR θ 0 = 0 := by simp [neuralRemainderR_def]

/-- First-order expansion $\varphi_\theta(x) - \varphi_\theta(0) = W_2 D W_1 x + r(x)$. -/
theorem neuralNet_sub_zero_eq {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralNet θ x - neuralNet θ 0 = (neuralLinearMatrix θ *ᵥ x.ofLp) 0 + neuralRemainderR θ x := by
  simp [neuralRemainderR_def]

/-- First-order Jacobian remainder $s(x) = \frac{\partial \varphi_\theta}{\partial x}(x) -
W_2 D W_1 \in \mathbb{R}^{1 \times n}$ of `neuralNet θ` around the origin. -/
noncomputable def neuralGradRemainderS {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 1) (Fin n) ℝ :=
  neuralGradRow θ x - neuralLinearMatrix θ

/-- Definitional unfolding of `neuralGradRemainderS`. -/
theorem neuralGradRemainderS_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralGradRemainderS θ x = neuralGradRow θ x - neuralLinearMatrix θ := by rfl

/-- At `x = 0`, `neuralGradRemainderS θ 0` vanishes. -/
@[simp, grind =]
theorem neuralGradRemainderS_zero {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    neuralGradRemainderS θ 0 = 0 := by simp [neuralGradRemainderS_def]

/-- Decomposition $\frac{\partial \varphi_\theta}{\partial x}(x) = W_2 D W_1 + s(x)$. -/
theorem neuralGradRow_eq {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralGradRow θ x = neuralLinearMatrix θ + neuralGradRemainderS θ x := by
  simp [neuralGradRemainderS_def]

private lemma abs_deriv_one_sub_tanh_sq_le_four_fifths (ξ : ℝ) :
    |-2 * Real.tanh ξ * (1 - Real.tanh ξ ^ 2)| ≤ 4 / 5 := by
  set u := Real.tanh ξ
  set v := u ^ 2
  have hv_le_one : v ≤ 1 := by
    have hpos : 0 ≤ 1 - Real.tanh ξ ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    linarith [show v = Real.tanh ξ ^ 2 from rfl]
  have hsq27 : 27 * v * (1 - v) ^ 2 ≤ 4 := by
    have hpoly : 0 ≤ (3 * v - 1) ^ 2 * (4 - 3 * v) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show 4 - 27 * v * (1 - v) ^ 2 = (3 * v - 1) ^ 2 * (4 - 3 * v) by ring]
  have hsq : (-2 * u * (1 - u ^ 2)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    linarith [show (-2 * u * (1 - u ^ 2)) ^ 2 = 4 * (v * (1 - v) ^ 2) by dsimp [v]; ring]
  exact (sq_le_sq.mp hsq).trans_eq (by norm_num)

private lemma abs_one_sub_tanh_sq_sub_le_four_fifths (a b : ℝ) :
    |(1 - Real.tanh (a + b) ^ 2) - (1 - Real.tanh b ^ 2)| ≤ (4 / 5) * |a| := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun ξ : ℝ ↦ 1 - Real.tanh ξ ^ 2)
        (-2 * Real.tanh z * (1 - Real.tanh z ^ 2)) z := fun z ↦ by
    have ht : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
      simpa only [Real.one_sub_tanh_sq] using Real.hasDerivAt_tanh z
    exact ((hasDerivAt_const z (1 : ℝ)).sub (ht.pow 2)).congr_deriv (by ring)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hderiv z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_one_sub_tanh_sq_le_four_fifths z)
    (Set.mem_univ b) (Set.mem_univ (a + b))
  simpa [Real.norm_eq_abs, add_sub_cancel_right] using hmvt

open scoped Matrix.Norms.L2Operator in
private lemma abs_mulVec_apply_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    |(M *ᵥ v.ofLp) i| ≤ ‖M‖ * ‖v‖ := by
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M *ᵥ v.ofLp)
  have hi : |(M *ᵥ v.ofLp) i| ≤ ‖y‖ := by simpa [y, Real.norm_eq_abs] using PiLp.norm_apply_le y i
  exact hi.trans (M.l2_opNorm_mulVec v)

open scoped Matrix.Norms.L2Operator in
/-- Sharp Euclidean operator-norm bound
`‖neuralGradRemainderS θ x‖ ≤ (4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖`. -/
theorem l2_opNorm_neuralGradRemainderS_le_four_fifths {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖neuralGradRemainderS θ x‖ ≤ (4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ := by
  let d : Fin N → ℝ := fun i ↦
    (1 - Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i) ^ 2) - (1 - Real.tanh (θ.b₁ i) ^ 2)
  have hfact : neuralGradRemainderS θ x = θ.W₂ * Matrix.diagonal d * θ.W₁ := by
    rw [neuralGradRemainderS_def, neuralGradRow_def, neuralLinearMatrix_def,
      ← Matrix.sub_mul, ← Matrix.mul_sub, tanhActivationDiag_def, tanhActivationDiag_def,
      Matrix.diagonal_sub]
  have hdiag : ‖Matrix.diagonal d‖ ≤ (4 / 5) * ‖θ.W₁‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_one_sub_tanh_sq_sub_le_four_fifths ((θ.W₁ *ᵥ x.ofLp) i) (θ.b₁ i)).trans <|
      (mul_le_mul_of_nonneg_left (abs_mulVec_apply_le θ.W₁ x i) (by positivity)).trans_eq (by ring)
  rw [hfact]
  calc ‖θ.W₂ * Matrix.diagonal d * θ.W₁‖
      ≤ ‖θ.W₂ * Matrix.diagonal d‖ * ‖θ.W₁‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖θ.W₂‖ * ‖Matrix.diagonal d‖) * ‖θ.W₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖θ.W₂‖ * ((4 / 5) * ‖θ.W₁‖ * ‖x‖)) * ‖θ.W₁‖ := by gcongr
    _ = (4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Sharp scalar remainder bound
`|neuralRemainderR θ x| ≤ (2 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2`. -/
theorem abs_neuralRemainderR_le_two_fifths {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    |neuralRemainderR θ x| ≤ (2 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2 := by
  let C : ℝ := (4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2
  have hcont : Continuous (fun t : ℝ ↦ (neuralGradRemainderS θ (t • x) *ᵥ x.ofLp) 0) := by
    rw [show (fun t : ℝ ↦ (neuralGradRemainderS θ (t • x) *ᵥ x.ofLp) 0) =
      fun t ↦ fderiv ℝ (neuralNet θ) (t • x) x - (neuralLinearMatrix θ *ᵥ x.ofLp) 0 from
      funext fun _ ↦ by simp [neuralGradRemainderS_def, Matrix.sub_mulVec, fderiv_neuralNet_apply]]
    have hfd := ((contDiff_neuralNet θ).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_fderiv
      one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp
      (hfd.comp (continuous_id.smul continuous_const))).sub continuous_const
  have hftc := norm_sub_le_of_unit_hasDerivAt
    (φ := fun t ↦ neuralNet θ (t • x) - neuralNet θ 0 - t * (neuralLinearMatrix θ *ᵥ x.ofLp) 0)
    (φ' := fun t ↦ (neuralGradRemainderS θ (t • x) *ᵥ x.ofLp) 0) (b := fun t ↦ C * t)
    (fun t _ ↦ by
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hnet : HasDerivAt (fun s : ℝ ↦ neuralNet θ (s • x))
          ((neuralGradRow θ (t • x) *ᵥ x.ofLp) 0) t :=
        ((hasFDerivAt_neuralNet θ (t • x)).comp_hasDerivAt t hsmul).congr_deriv rfl
      have hlin : HasDerivAt (fun s : ℝ ↦ s * (neuralLinearMatrix θ *ᵥ x.ofLp) 0)
          ((neuralLinearMatrix θ *ᵥ x.ofLp) 0) t := by
        simpa using (hasDerivAt_id t).mul_const ((neuralLinearMatrix θ *ᵥ x.ofLp) 0)
      exact ((hnet.sub_const (neuralNet θ 0)).sub hlin).congr_deriv
        (by simp [neuralGradRemainderS_def, Matrix.sub_mulVec]))
    hcont.continuousOn ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_mulVec_apply_le _ x 0).trans <|
        (mul_le_mul_of_nonneg_right (l2_opNorm_neuralGradRemainderS_le_four_fifths θ (t • x))
          (norm_nonneg x)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht.1]; dsimp [C]; ring))
  calc |neuralRemainderR θ x|
      ≤ ∫ t in (0 : ℝ)..1, C * t := by simpa [neuralRemainderR_def, Real.norm_eq_abs] using hftc
    _ = C * ∫ t in (0 : ℝ)..1, t := intervalIntegral.integral_const_mul C _
    _ = (2 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2 := by rw [integral_id]; dsimp [C]; ring

open scoped Matrix.Norms.L2Operator in
/-- Second-order Taylor bound `|neuralRemainderR θ x| ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2`. -/
theorem abs_neuralRemainderR_le {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    |neuralRemainderR θ x| ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2 := by
  linarith [abs_neuralRemainderR_le_two_fifths θ x,
    (by positivity : 0 ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2)]

open scoped Matrix.Norms.L2Operator in
/-- First-order Jacobian bound `‖neuralGradRemainderS θ x‖ ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖`. -/
theorem l2_opNorm_neuralGradRemainderS_le {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : ‖neuralGradRemainderS θ x‖ ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ := by
  linarith [l2_opNorm_neuralGradRemainderS_le_four_fifths θ x,
    (by positivity : 0 ≤ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖)]

/-- Origin limit `|neuralRemainderR θ x| / ‖x‖ → 0` as `x → 0`. -/
theorem tendsto_abs_neuralRemainderR_div_norm {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    Tendsto (fun x ↦ |neuralRemainderR θ x| / ‖x‖) (nhds 0) (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (nhds 0) (nhds 0) := by
    simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
  have hg : Tendsto g (nhds 0) (nhds 0) := by
    simpa [g] using (tendsto_const_nhds (x := ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2)).mul hnorm
  refine squeeze_zero (fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _)) (fun x ↦ ?_) hg
  by_cases hx : ‖x‖ = 0
  · simp [g, hx]
  · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))]
    exact (abs_neuralRemainderR_le θ x).trans_eq (by dsimp [g]; ring)

open scoped Matrix.Norms.L2Operator in
/-- Origin limit `‖neuralGradRemainderS θ x‖ → 0` as `x → 0`. -/
theorem tendsto_l2_opNorm_neuralGradRemainderS {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    Tendsto (fun x ↦ ‖neuralGradRemainderS θ x‖) (nhds 0) (nhds 0) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (nhds 0) (nhds 0) := by
    simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
  have hg : Tendsto g (nhds 0) (nhds 0) := by
    simpa [g] using (tendsto_const_nhds (x := ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2)).mul hnorm
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (l2_opNorm_neuralGradRemainderS_le θ) hg

/-! ### 3. Design of Matrix $P_\theta$ and Strict Origin-Neighborhood Decay -/

/-- Canonical continuous Lyapunov matrix $P_1 = \int_0^\infty e^{v A^\top} e^{v A}\,dv$ solving
$A^\top P_1 + P_1 A = -I$ when $A$ is Hurwitz stable. -/
noncomputable def lyapunovIdentityMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `lyapunovIdentityMatrix`. -/
theorem lyapunovIdentityMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovIdentityMatrix A =
      Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- `lyapunovIdentityMatrix A` is symmetric. -/
theorem lyapunovIdentityMatrix_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (lyapunovIdentityMatrix A).IsSymm := by
  rw [lyapunovIdentityMatrix_def]
  exact Matrix.isSymm_infiniteControllabilityGramian Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `lyapunovIdentityMatrix A` is Hermitian over `ℝ`. -/
theorem lyapunovIdentityMatrix_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (lyapunovIdentityMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (lyapunovIdentityMatrix_isSymm A).eq

/-- When `A` is Hurwitz stable, `lyapunovIdentityMatrix A` is positive definite. -/
theorem lyapunovIdentityMatrix_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) : (lyapunovIdentityMatrix A).PosDef := by
  rw [lyapunovIdentityMatrix_def]
  refine hA.transpose.posDef_infiniteControllabilityGramian ?_
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  exact fun v hv ↦ by simpa using hv 0

/-- When `A` is Hurwitz stable, `lyapunovIdentityMatrix A` solves `Aᵀ * P₁ + P₁ * A = -1`. -/
theorem transpose_mul_lyapunovIdentityMatrix_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    Aᵀ * lyapunovIdentityMatrix A + lyapunovIdentityMatrix A * A = -1 := by
  rw [lyapunovIdentityMatrix_def]
  simpa using hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Uniqueness of the continuous Lyapunov solution: for Hurwitz-stable `A`, any matrix `P` solving
`Aᵀ * P + P * A = -1` equals `lyapunovIdentityMatrix A`. -/
theorem eq_lyapunovIdentityMatrix_of_lyapunov_eq {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hP : Aᵀ * P + P * A = -1) : P = lyapunovIdentityMatrix A := by
  rw [lyapunovIdentityMatrix_def]
  refine hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (B := (1 : Matrix (Fin n) (Fin n) ℝ)) ?_
  simpa using hP

open scoped Matrix.Norms.L2Operator in
/-- Critical spectral threshold
$\underline{\alpha} = \frac{\|W_1\|^2 \|W_2\|^2}{\lambda_{\min}(P_1)}$. -/
noncomputable def alphaUnderline {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) : ℝ :=
  ‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2 / minEigenvalue P₁ hP₁

open scoped Matrix.Norms.L2Operator in
/-- Definitional unfolding of `alphaUnderline`. -/
theorem alphaUnderline_def {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) :
    alphaUnderline θ P₁ hP₁ = ‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2 / minEigenvalue P₁ hP₁ := by rfl

/-- Strict positivity of `alphaUnderline` when `P₁.PosDef`, `θ.W₁ ≠ 0`, and `θ.W₂ ≠ 0`. -/
theorem alphaUnderline_pos {n N : ℕ} [NeZero n] {θ : NeuralLyapunovParams n N}
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.PosDef)
    (hW₁ : θ.W₁ ≠ 0) (hW₂ : θ.W₂ ≠ 0) :
    0 < alphaUnderline θ P₁ hP₁.isHermitian := by
  open scoped Matrix.Norms.L2Operator in
  rw [alphaUnderline_def]
  have hw₁ : 0 < ‖θ.W₁‖ := norm_pos_iff.mpr hW₁
  have hw₂ : 0 < ‖θ.W₂‖ := norm_pos_iff.mpr hW₂
  have hmin : 0 < minEigenvalue P₁ hP₁.isHermitian := minEigenvalue_pos_of_posDef hP₁
  positivity

/-- Designed quadratic Lyapunov matrix $P_\theta = \alpha P_1 - (W_2 D W_1)^\top (W_2 D W_1)$. -/
noncomputable def constructedPMatrix {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • P₁ - (neuralLinearMatrix θ)ᵀ * neuralLinearMatrix θ

/-- Definitional unfolding of `constructedPMatrix`. -/
theorem constructedPMatrix_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    constructedPMatrix θ P₁ α = α • P₁ - (neuralLinearMatrix θ)ᵀ * neuralLinearMatrix θ := by rfl

/-- Symmetry of `constructedPMatrix θ P₁ α` whenever `P₁` is symmetric. -/
theorem constructedPMatrix_isSymm {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.IsSymm) (α : ℝ) :
    (constructedPMatrix θ P₁ α).IsSymm := by
  rw [Matrix.IsSymm, constructedPMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP₁.eq]

/-- Positive definiteness of `constructedPMatrix θ P₁ α` whenever `P₁.PosDef` and
`alphaUnderline θ P₁ hP₁.isHermitian < α`. -/
theorem constructedPMatrix_posDef {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.PosDef) {α : ℝ}
    (hα : alphaUnderline θ P₁ hP₁.isHermitian < α) :
    (constructedPMatrix θ P₁ α).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  have hsymmP₁ : P₁.IsSymm := by
    have h := hP₁.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hmin : 0 < minEigenvalue P₁ hP₁.isHermitian := minEigenvalue_pos_of_posDef hP₁
  have hα_nn : 0 ≤ alphaUnderline θ P₁ hP₁.isHermitian := by rw [alphaUnderline_def]; positivity
  have hα_pos : 0 < α := hα_nn.trans_lt hα
  have hlt_prod : ‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2 < α * minEigenvalue P₁ hP₁.isHermitian := by
    rwa [alphaUnderline_def, div_lt_iff₀ hmin] at hα
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (constructedPMatrix_isSymm θ hsymmP₁ α).eq
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hx_sq_pos : 0 < ‖x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
    rw [star_trivial, constructedPMatrix_def, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hL_quad : v ⬝ᵥ ((neuralLinearMatrix θ)ᵀ * neuralLinearMatrix θ) *ᵥ v =
        ((neuralLinearMatrix θ *ᵥ x.ofLp) 0) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
      simp [dotProduct, sq, x]
    have hL_le : v ⬝ᵥ ((neuralLinearMatrix θ)ᵀ * neuralLinearMatrix θ) *ᵥ v ≤
        ‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [hL_quad]
      have habs : |(neuralLinearMatrix θ *ᵥ x.ofLp) 0| ≤ ‖θ.W₂‖ * ‖θ.W₁‖ * ‖x‖ :=
        (abs_mulVec_apply_le (neuralLinearMatrix θ) x 0).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_neuralLinearMatrix_le θ) (norm_nonneg x))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have hP₁_ge : α * (minEigenvalue P₁ hP₁.isHermitian * ‖x‖ ^ 2) ≤ α * (v ⬝ᵥ P₁ *ᵥ v) :=
      mul_le_mul_of_nonneg_left (minEigenvalue_mul_norm_sq_le_dotProduct_mulVec hP₁.isHermitian x)
        hα_pos.le
    linarith [mul_lt_mul_of_pos_right hlt_prod hx_sq_pos]

/-- Positive definiteness of `constructedPMatrix` for $\alpha = \beta \underline{\alpha}$ with
$\beta > 1$ and nonzero network weights $W_1, W_2$. -/
theorem constructedPMatrix_posDef_of_beta {n N : ℕ} [NeZero n] {θ : NeuralLyapunovParams n N}
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.PosDef)
    (hW₁ : θ.W₁ ≠ 0) (hW₂ : θ.W₂ ≠ 0) {β : ℝ} (hβ : 1 < β) :
    (constructedPMatrix θ P₁ (β * alphaUnderline θ P₁ hP₁.isHermitian)).PosDef :=
  constructedPMatrix_posDef θ hP₁
    (lt_mul_of_one_lt_left (alphaUnderline_pos hP₁ hW₁ hW₂) hβ)

/-- Higher-order orbital derivative remainder $\rho(x) = \dot{V}_\theta(x) + \alpha \|x\|^2$ for
`neuralLyapunov θ (constructedPMatrix θ P₁ α)`. -/
noncomputable def lyapunovRemainderRho {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lieDeriv (neuralLyapunov θ (constructedPMatrix θ P₁ α)) f x + α * ‖x‖ ^ 2

/-- Definitional unfolding of `lyapunovRemainderRho`. -/
theorem lyapunovRemainderRho_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovRemainderRho θ P₁ α f x =
      lieDeriv (neuralLyapunov θ (constructedPMatrix θ P₁ α)) f x + α * ‖x‖ ^ 2 := by rfl

/-- Orbital derivative decomposition $\dot{V}_\theta(x) = -\alpha \|x\|^2 + \rho(x)$. -/
theorem lieDeriv_neuralLyapunov_constructedPMatrix_eq {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (neuralLyapunov θ (constructedPMatrix θ P₁ α)) f x =
      -α * ‖x‖ ^ 2 + lyapunovRemainderRho θ P₁ α f x := by
  rw [lyapunovRemainderRho_def]; ring

/-- Exact algebraic expansion of `lyapunovRemainderRho` when `P₁` is symmetric and solves
`Aᵀ * P₁ + P₁ * A = -1` for `A = jacobianMatrix f 0`. -/
theorem lyapunovRemainderRho_eq {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.IsSymm) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hLyap : (jacobianMatrix f 0)ᵀ * P₁ + P₁ * jacobianMatrix f 0 = -1)
    (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovRemainderRho θ P₁ α f x =
      2 * (((neuralLinearMatrix θ *ᵥ x.ofLp) 0 * (neuralGradRemainderS θ x *ᵥ (f x).ofLp) 0 +
        neuralRemainderR θ x * (neuralLinearMatrix θ *ᵥ (f x).ofLp) 0 +
        neuralRemainderR θ x * (neuralGradRemainderS θ x *ᵥ (f x).ofLp) 0) +
        α * (x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp)) := by
  let A := jacobianMatrix f 0
  let L := neuralLinearMatrix θ
  rw [lyapunovRemainderRho_def, lieDeriv_apply,
    fderiv_neuralLyapunov_apply θ (constructedPMatrix_isSymm θ hP₁ α) x (f x),
    neuralNet_sub_zero_eq θ x, neuralGradRow_eq θ x, Matrix.add_mulVec, Pi.add_apply]
  have hLL : x.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ (f x).ofLp = (L *ᵥ x.ofLp) 0 * (L *ᵥ (f x).ofLp) 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    simp [dotProduct]
  have hPθ_dot : x.ofLp ⬝ᵥ constructedPMatrix θ P₁ α *ᵥ (f x).ofLp =
      α * (x.ofLp ⬝ᵥ P₁ *ᵥ (f x).ofLp) - (L *ᵥ x.ofLp) 0 * (L *ᵥ (f x).ofLp) 0 := by
    rw [constructedPMatrix_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hLL]
  have hf_decomp : (f x).ofLp = A *ᵥ x.ofLp + (nonlinearRemainder f x).ofLp := by
    have h := congrArg WithLp.ofLp (apply_eq_linear_add_nonlinearRemainder f x)
    rwa [WithLp.ofLp_add, Matrix.ofLp_toEuclideanCLM] at h
  have hP₁_fx : x.ofLp ⬝ᵥ P₁ *ᵥ (f x).ofLp =
      x.ofLp ⬝ᵥ P₁ *ᵥ (A *ᵥ x.ofLp) + x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp := by
    rw [hf_decomp, Matrix.mulVec_add, dotProduct_add]
  have hLyap_quad : 2 * (x.ofLp ⬝ᵥ P₁ *ᵥ (A *ᵥ x.ofLp)) = -‖x‖ ^ 2 := by
    have hsymm_term : x.ofLp ⬝ᵥ (Aᵀ * P₁) *ᵥ x.ofLp = x.ofLp ⬝ᵥ P₁ *ᵥ (A *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hP₁.eq, dotProduct_comm]
    have hsum : x.ofLp ⬝ᵥ (Aᵀ * P₁ + P₁ * A) *ᵥ x.ofLp =
        2 * (x.ofLp ⬝ᵥ P₁ *ᵥ (A *ᵥ x.ofLp)) := by
      rw [Matrix.add_mulVec, dotProduct_add, hsymm_term, ← Matrix.mulVec_mulVec]; ring
    have hneg : x.ofLp ⬝ᵥ (Aᵀ * P₁ + P₁ * A) *ᵥ x.ofLp = -‖x‖ ^ 2 := by
      rw [hLyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg,
        EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    linarith
  rw [hPθ_dot, hP₁_fx]
  dsimp only [L]
  linear_combination α * hLyap_quad

open scoped Matrix.Norms.L2Operator in
private lemma abs_lyapunovRemainderRho_le {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.IsSymm) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hLyap : (jacobianMatrix f 0)ᵀ * P₁ + P₁ * jacobianMatrix f 0 = -1)
    (x : EuclideanSpace ℝ (Fin n)) :
    |lyapunovRemainderRho θ P₁ α f x| ≤
      2 * ((‖neuralLinearMatrix θ‖ * ‖x‖ * ‖neuralGradRemainderS θ x‖ +
        |neuralRemainderR θ x| * ‖neuralLinearMatrix θ‖ +
        |neuralRemainderR θ x| * ‖neuralGradRemainderS θ x‖) * ‖f x‖ +
        |α| * |x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp|) := by
  let L := neuralLinearMatrix θ
  let S := neuralGradRemainderS θ x
  let R := neuralRemainderR θ x
  rw [lyapunovRemainderRho_eq θ hP₁ α hLyap x, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ht1 : |(L *ᵥ x.ofLp) 0 * (S *ᵥ (f x).ofLp) 0| ≤ ‖L‖ * ‖x‖ * ‖S‖ * ‖f x‖ := by
    rw [abs_mul]
    exact (mul_le_mul (abs_mulVec_apply_le L x 0) (abs_mulVec_apply_le S (f x) 0)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |R * (L *ᵥ (f x).ofLp) 0| ≤ |R| * ‖L‖ * ‖f x‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_mulVec_apply_le L (f x) 0) (abs_nonneg R)).trans_eq
      (by ring)
  have ht3 : |R * (S *ᵥ (f x).ofLp) 0| ≤ |R| * ‖S‖ * ‖f x‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_mulVec_apply_le S (f x) 0) (abs_nonneg R)).trans_eq
      (by ring)
  have ha1 := abs_add_le ((L *ᵥ x.ofLp) 0 * (S *ᵥ (f x).ofLp) 0 + R * (L *ᵥ (f x).ofLp) 0 +
      R * (S *ᵥ (f x).ofLp) 0) (α * (x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp))
  have ha2 := abs_add_le ((L *ᵥ x.ofLp) 0 * (S *ᵥ (f x).ofLp) 0 + R * (L *ᵥ (f x).ofLp) 0)
      (R * (S *ᵥ (f x).ofLp) 0)
  have ha3 := abs_add_le ((L *ᵥ x.ofLp) 0 * (S *ᵥ (f x).ofLp) 0) (R * (L *ᵥ (f x).ofLp) 0)
  rw [abs_mul] at ha1
  dsimp only [L, S, R] at ht1 ht2 ht3 ha1 ha2 ha3
  linarith

/-- Second-order asymptotic vanishing `lyapunovRemainderRho θ P₁ α f x / ‖x‖ ^ 2 → 0` along
`nhdsWithin 0 {0}ᶜ`. -/
theorem lyapunovRemainderRho_tendsto_div_norm_sq_zero {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P₁ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.IsSymm) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (hdiff : DifferentiableAt ℝ f 0)
    (hLyap : (jacobianMatrix f 0)ᵀ * P₁ + P₁ * jacobianMatrix f 0 = -1) :
    Tendsto (fun x ↦ lyapunovRemainderRho θ P₁ α f x / ‖x‖ ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  let L := neuralLinearMatrix θ
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖fderiv ℝ f 0‖ + ‖nonlinearRemainder f x‖ / ‖x‖
  have hfx_le : ∀ x, ‖f x‖ ≤ q x * ‖x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx, hf0]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hdecomp : f x = fderiv ℝ f 0 x + nonlinearRemainder f x := by
        simpa [toEuclideanCLM_jacobianMatrix] using apply_eq_linear_add_nonlinearRemainder f x
      calc ‖f x‖ ≤ ‖fderiv ℝ f 0 x‖ + ‖nonlinearRemainder f x‖ := hdecomp ▸ norm_add_le _ _
        _ ≤ ‖fderiv ℝ f 0‖ * ‖x‖ + (‖nonlinearRemainder f x‖ / ‖x‖) * ‖x‖ := by
            rw [div_mul_cancel₀ _ hxpos.ne']; gcongr; exact ContinuousLinearMap.le_opNorm _ x
        _ = q x * ‖x‖ := by dsimp [q]; ring
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    2 * ((‖L‖ * ‖neuralGradRemainderS θ x‖ + ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖L‖ * ‖x‖ +
      ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖neuralGradRemainderS θ x‖ * ‖x‖) * q x +
      |α| * ‖P₁‖ * (‖nonlinearRemainder f x‖ / ‖x‖))
  have hB_tend : Tendsto B (nhds 0) (nhds 0) := by
    have hq_tend := (tendsto_const_nhds (x := ‖fderiv ℝ f 0‖)).add
      (tendsto_norm_nonlinearRemainder_div_norm hf0 hdiff)
    have hS_tend := tendsto_l2_opNorm_neuralGradRemainderS θ
    have hx_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (nhds 0) (nhds 0) := by
      simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
    have hc1 := (tendsto_const_nhds (x := ‖L‖)).mul hS_tend
    have hc2 := (tendsto_const_nhds (x := ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖L‖)).mul hx_tend
    have hc3 := ((tendsto_const_nhds (x := ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2)).mul hS_tend).mul hx_tend
    have hc4 := (tendsto_const_nhds (x := |α| * ‖P₁‖)).mul
      (tendsto_norm_nonlinearRemainder_div_norm hf0 hdiff)
    simpa [B] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((((hc1.add hc2).add hc3).mul hq_tend).add hc4)
  refine (tendsto_zero_iff_norm_tendsto_zero.mpr ?_).mono_left nhdsWithin_le_nhds
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hB_tend
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
  by_cases hx : x = 0
  · have hq0 : 0 ≤ q 0 := by dsimp [q]; positivity
    simpa [hx] using (by dsimp [B]; positivity : 0 ≤ B 0)
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [div_le_iff₀ (sq_pos_of_pos hxpos)]
    have hbase := abs_lyapunovRemainderRho_le θ hP₁ α hLyap x
    have hdot : |x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp| ≤
        ‖P₁‖ * ‖x‖ * ‖nonlinearRemainder f x‖ := by
      rw [← Matrix.inner_toEuclideanCLM P₁]
      exact (abs_real_inner_le_norm x _).trans <|
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg x)).trans_eq
          (by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring)
    have hR := abs_neuralRemainderR_le θ x
    have hterm1 : (‖L‖ * ‖x‖ * ‖neuralGradRemainderS θ x‖ +
        |neuralRemainderR θ x| * ‖L‖ + |neuralRemainderR θ x| * ‖neuralGradRemainderS θ x‖) *
        ‖f x‖ ≤ (‖L‖ * ‖neuralGradRemainderS θ x‖ + ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖L‖ * ‖x‖ +
          ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖neuralGradRemainderS θ x‖ * ‖x‖) * q x * ‖x‖ ^ 2 :=
      (mul_le_mul (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hR (norm_nonneg L)))
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (hfx_le x) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hterm2 := (mul_le_mul_of_nonneg_left hdot (abs_nonneg α)).trans_eq
      (by field_simp [hxpos.ne'] : |α| * (‖P₁‖ * ‖x‖ * ‖nonlinearRemainder f x‖) =
        |α| * ‖P₁‖ * (‖nonlinearRemainder f x‖ / ‖x‖) * ‖x‖ ^ 2)
    dsimp only [B, L] at hbase ⊢
    linarith

open scoped Matrix.Norms.L2Operator in
/-- Origin-neighborhood remainder threshold
$\varepsilon_\delta = \frac{\beta}{2(\lambda_{\min}(P_1)(2 + \|W_1\| \delta)\|W_1\| C_f +
\lambda_{\max}(P_1) \beta C_g)}$. -/
noncomputable def epsilonDelta {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) (β δ C_f C_g : ℝ) : ℝ :=
  β / (2 * (minEigenvalue P₁ hP₁ * (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ * C_f +
    maxEigenvalue P₁ hP₁ * β * C_g))

open scoped Matrix.Norms.L2Operator in
/-- Definitional unfolding of `epsilonDelta`. -/
theorem epsilonDelta_def {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) (β δ C_f C_g : ℝ) :
    epsilonDelta θ P₁ hP₁ β δ C_f C_g =
      β / (2 * (minEigenvalue P₁ hP₁ * (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ * C_f +
        maxEigenvalue P₁ hP₁ * β * C_g)) := by rfl

/-- Certified origin-neighborhood radius $\varepsilon = \min(\delta, \varepsilon_\delta)$. -/
noncomputable def originDecayRadius {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) (β δ C_f C_g : ℝ) : ℝ :=
  min δ (epsilonDelta θ P₁ hP₁ β δ C_f C_g)

/-- Definitional unfolding of `originDecayRadius`. -/
theorem originDecayRadius_def {n N : ℕ} [NeZero n] (θ : NeuralLyapunovParams n N)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) (hP₁ : P₁.IsHermitian) (β δ C_f C_g : ℝ) :
    originDecayRadius θ P₁ hP₁ β δ C_f C_g = min δ (epsilonDelta θ P₁ hP₁ β δ C_f C_g) := by rfl

/-- **Strict Lyapunov decay on the origin ball**: for a $C^2$ system with Hurwitz linearization at
the origin, closed ball $\mathcal{B}_\delta \subseteq D$ (`δ > 0`), nonzero network weights
`θ.W₁ ≠ 0`, `θ.W₂ ≠ 0`, and scaling `1 < β`, the radius
`ε = originDecayRadius θ P₁ hP₁ β δ C_f C_g` satisfies `0 < ε`,
`Metric.closedBall 0 ε ⊆ D`, `P_θ.PosDef`, and for every `x ∈ Metric.closedBall 0 ε` with `x ≠ 0`,
`|lyapunovRemainderRho θ P₁ α f x| < α * ‖x‖ ^ 2` and `lieDeriv (neuralLyapunov θ P_θ) f x < 0`. -/
theorem strict_decay_on_origin_ball {n N : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {θ : NeuralLyapunovParams n N} {δ β : ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hf0 : f 0 = 0)
    (hHurwitz : (jacobianMatrix f 0).IsHurwitzStable)
    (hδ : 0 < δ) (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hW₁ : θ.W₁ ≠ 0) (hW₂ : θ.W₂ ≠ 0) (hβ : 1 < β) :
    let P₁ := lyapunovIdentityMatrix (jacobianMatrix f 0)
    let hP₁ := (lyapunovIdentityMatrix_posDef hHurwitz).isHermitian
    let α := β * alphaUnderline θ P₁ hP₁
    let P_θ := constructedPMatrix θ P₁ α
    let C_f := ballJacobianBound f δ
    let C_g := ballHessianBound f δ
    let ε := originDecayRadius θ P₁ hP₁ β δ C_f C_g
    (0 < ε ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ⊆ D) ∧ P_θ.PosDef ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, x ≠ 0 →
        |lyapunovRemainderRho θ P₁ α f x| < α * ‖x‖ ^ 2 ∧
          lieDeriv (neuralLyapunov θ P_θ) f x < 0 := by
  open scoped Matrix.Norms.L2Operator in
  intro P₁ hP₁ α P_θ C_f C_g ε
  have hP₁_pd := lyapunovIdentityMatrix_posDef hHurwitz
  have hP₁_symm := lyapunovIdentityMatrix_isSymm (jacobianMatrix f 0)
  have hLyap := transpose_mul_lyapunovIdentityMatrix_add hHurwitz
  have hmin := minEigenvalue_pos_of_posDef hP₁_pd
  have hmax := maxEigenvalue_pos_of_posDef hP₁_pd
  have hw₁ : 0 < ‖θ.W₁‖ := norm_pos_iff.mpr hW₁
  have hw₂ : 0 < ‖θ.W₂‖ := norm_pos_iff.mpr hW₂
  have hCf_pos : 0 < C_f := ballJacobianBound_pos_of_isHurwitzStable hD hf hδ.le hsub hHurwitz
  have hCg_nonneg : 0 ≤ C_g := ballHessianBound_nonneg hD hf hδ.le hsub
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hαu_pos : 0 < alphaUnderline θ P₁ hP₁ := alphaUnderline_pos hP₁_pd hW₁ hW₂
  have hα_pos : 0 < α := mul_pos hβ_pos hαu_pos
  let Den := 2 * (minEigenvalue P₁ hP₁ * (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ * C_f +
    maxEigenvalue P₁ hP₁ * β * C_g)
  have hDen_pos : 0 < Den := by
    have ht1 : 0 < minEigenvalue P₁ hP₁ * (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ * C_f := by positivity
    have ht2 : 0 ≤ maxEigenvalue P₁ hP₁ * β * C_g := by positivity
    dsimp [Den]; linarith
  have hε_pos : 0 < ε := lt_min hδ (div_pos hβ_pos hDen_pos)
  have hε_le_δ : ε ≤ δ := min_le_left δ _
  have hε_le_ed : ε ≤ epsilonDelta θ P₁ hP₁ β δ C_f C_g := min_le_right δ _
  refine ⟨⟨hε_pos, (Metric.closedBall_subset_closedBall hε_le_δ).trans hsub⟩,
    constructedPMatrix_posDef_of_beta hP₁_pd hW₁ hW₂ hβ, fun x hx hx0 ↦ ?_⟩
  have hx_ε : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx_δ : ‖x‖ ≤ δ := hx_ε.trans hε_le_δ
  have hx_ed : ‖x‖ ≤ epsilonDelta θ P₁ hP₁ β δ C_f C_g := hx_ε.trans hε_le_ed
  obtain ⟨hfx, hgx⟩ := norm_apply_and_nonlinearRemainder_le_on_closedBall hD hf hsub hf0 x
    (Metric.closedBall_subset_closedBall hε_le_δ hx)
  have hfx' : ‖f x‖ ≤ C_f * ‖x‖ := hfx
  have hgx' : ‖nonlinearRemainder f x‖ ≤ C_g * ‖x‖ ^ 2 := hgx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hbase := abs_lyapunovRemainderRho_le θ hP₁_symm α hLyap x
  have hL_norm := l2_opNorm_neuralLinearMatrix_le θ
  have hS_norm := l2_opNorm_neuralGradRemainderS_le_four_fifths θ x
  have hR_abs := abs_neuralRemainderR_le_two_fifths θ x
  have hneural :
      (‖neuralLinearMatrix θ‖ * ‖x‖ * ‖neuralGradRemainderS θ x‖ +
        |neuralRemainderR θ x| * ‖neuralLinearMatrix θ‖ +
        |neuralRemainderR θ x| * ‖neuralGradRemainderS θ x‖) * ‖f x‖ <
      (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f * ‖x‖ ^ 3 := by
    have hc1 : (‖neuralLinearMatrix θ‖ * ‖x‖ * ‖neuralGradRemainderS θ x‖ +
        |neuralRemainderR θ x| * ‖neuralLinearMatrix θ‖ +
        |neuralRemainderR θ x| * ‖neuralGradRemainderS θ x‖) * ‖f x‖ ≤
        (6 / 5 + (8 / 25) * ‖θ.W₁‖ * ‖x‖) * ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f * ‖x‖ ^ 3 := by
      calc (‖neuralLinearMatrix θ‖ * ‖x‖ * ‖neuralGradRemainderS θ x‖ +
            |neuralRemainderR θ x| * ‖neuralLinearMatrix θ‖ +
            |neuralRemainderR θ x| * ‖neuralGradRemainderS θ x‖) * ‖f x‖
          ≤ ((‖θ.W₂‖ * ‖θ.W₁‖) * ‖x‖ * ((4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖) +
              ((2 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2) * (‖θ.W₂‖ * ‖θ.W₁‖) +
              ((2 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖ ^ 2) *
                ((4 / 5) * ‖θ.W₂‖ * ‖θ.W₁‖ ^ 2 * ‖x‖)) * (C_f * ‖x‖) := by gcongr
        _ = (6 / 5 + (8 / 25) * ‖θ.W₁‖ * ‖x‖) * ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f * ‖x‖ ^ 3 := by ring
    have hpos_cubic : 0 < ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f * ‖x‖ ^ 3 := by positivity
    have hcoef_lt : 6 / 5 + (8 / 25) * ‖θ.W₁‖ * ‖x‖ < 2 + ‖θ.W₁‖ * δ := by
      linarith [mul_le_mul_of_nonneg_left hx_δ hw₁.le, (by positivity : 0 ≤ ‖θ.W₁‖ * ‖x‖)]
    linarith [mul_lt_mul_of_pos_right hcoef_lt hpos_cubic]
  have h4 : |α| * |x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp| ≤
      α * maxEigenvalue P₁ hP₁ * C_g * ‖x‖ ^ 3 := by
    rw [abs_of_pos hα_pos]
    have hcs := abs_dotProduct_mulVec_le_maxEigenvalue_of_posSemidef hP₁_pd.posSemidef x
      (nonlinearRemainder f x)
    calc α * |x.ofLp ⬝ᵥ P₁ *ᵥ (nonlinearRemainder f x).ofLp|
        ≤ α * (maxEigenvalue P₁ hP₁ * ‖x‖ * ‖nonlinearRemainder f x‖) := by gcongr
      _ ≤ α * (maxEigenvalue P₁ hP₁ * ‖x‖ * (C_g * ‖x‖ ^ 2)) := by gcongr
      _ = α * maxEigenvalue P₁ hP₁ * C_g * ‖x‖ ^ 3 := by ring
  have hrho_lt : |lyapunovRemainderRho θ P₁ α f x| < α * ‖x‖ ^ 2 := by
    have hw_eq : ‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2 = alphaUnderline θ P₁ hP₁ * minEigenvalue P₁ hP₁ := by
      rw [alphaUnderline_def, div_mul_cancel₀ _ hmin.ne']
    have hrhs_eq :
        2 * ((2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f * ‖x‖ ^ 3 +
          α * maxEigenvalue P₁ hP₁ * C_g * ‖x‖ ^ 3) =
        alphaUnderline θ P₁ hP₁ * (Den * ‖x‖) * ‖x‖ ^ 2 := by
      have hfactor : (2 + ‖θ.W₁‖ * δ) * ‖θ.W₁‖ ^ 3 * ‖θ.W₂‖ ^ 2 * C_f =
          (2 + ‖θ.W₁‖ * δ) * (‖θ.W₁‖ ^ 2 * ‖θ.W₂‖ ^ 2) * ‖θ.W₁‖ * C_f := by ring
      rw [hfactor, hw_eq]; dsimp [α, Den]; ring
    have hDen_x : Den * ‖x‖ ≤ β := (le_div_iff₀' hDen_pos).mp hx_ed
    have hub : alphaUnderline θ P₁ hP₁ * (Den * ‖x‖) * ‖x‖ ^ 2 ≤ α * ‖x‖ ^ 2 := by
      have hsq_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      calc alphaUnderline θ P₁ hP₁ * (Den * ‖x‖) * ‖x‖ ^ 2
          ≤ alphaUnderline θ P₁ hP₁ * β * ‖x‖ ^ 2 := by gcongr
        _ = α * ‖x‖ ^ 2 := by dsimp [α]; ring
    linarith
  refine ⟨hrho_lt, ?_⟩
  rw [lieDeriv_neuralLyapunov_constructedPMatrix_eq θ P₁ α f x]
  linarith [le_abs_self (lyapunovRemainderRho θ P₁ α f x)]

/-! ### 4. Region of Attraction Verification via $\ell_\infty$ Hypercubes and SMT Pruning -/

/-- Closed $\ell_\infty$ hypercube $\mathcal{C}_\gamma(x_i) = \{y \in \mathbb{R}^n \mid
\|y - x_i\|_\infty \le \frac{\gamma}{2}\}$ of side length `γ` centered at `x_i`. -/
def linftyHypercube {n : ℕ} (x_i : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y : EuclideanSpace ℝ (Fin n) | ‖WithLp.toLp ⊤ (y.ofLp - x_i.ofLp)‖ ≤ γ / 2}

/-- Definitional unfolding of `linftyHypercube`. -/
theorem linftyHypercube_def {n : ℕ} (x_i : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    linftyHypercube x_i γ =
      {y : EuclideanSpace ℝ (Fin n) | ‖WithLp.toLp ⊤ (y.ofLp - x_i.ofLp)‖ ≤ γ / 2} := by rfl

/-- Membership characterization for `linftyHypercube`. -/
@[simp, grind =]
theorem mem_linftyHypercube_iff {n : ℕ} {x_i y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} :
    y ∈ linftyHypercube x_i γ ↔ ‖WithLp.toLp ⊤ (y.ofLp - x_i.ofLp)‖ ≤ γ / 2 := Iff.rfl

private lemma mem_linftyHypercube_iff_pi_norm {n : ℕ} {x_i y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} :
    y ∈ linftyHypercube x_i γ ↔ ‖y.ofLp - x_i.ofLp‖ ≤ γ / 2 := by
  rw [mem_linftyHypercube_iff, PiLp.norm_toLp]

/-- Coordinatewise characterization of `linftyHypercube` for `0 ≤ γ`. -/
theorem mem_linftyHypercube_iff_forall {n : ℕ} {x_i y : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 ≤ γ) :
    y ∈ linftyHypercube x_i γ ↔ ∀ k : Fin n, |y k - x_i k| ≤ γ / 2 := by
  rw [mem_linftyHypercube_iff_pi_norm, pi_norm_le_iff_of_nonneg (div_nonneg hγ zero_le_two)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- For `0 ≤ γ`, the center `x_i` belongs to `linftyHypercube x_i γ`. -/
theorem self_mem_linftyHypercube {n : ℕ} (x_i : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ) :
    x_i ∈ linftyHypercube x_i γ :=
  (mem_linftyHypercube_iff_forall hγ).mpr fun _ ↦ by simp [div_nonneg hγ zero_le_two]

/-- Every `linftyHypercube x_i γ` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_linftyHypercube {n : ℕ} (x_i : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    IsClosed (linftyHypercube x_i γ) := by
  rw [show linftyHypercube x_i γ = {y | ‖y.ofLp - x_i.ofLp‖ ≤ γ / 2} from
    Set.ext fun _ ↦ mem_linftyHypercube_iff_pi_norm]
  exact isClosed_le (((EuclideanSpace.equiv (Fin n) ℝ).continuous.sub continuous_const).norm)
    continuous_const

/-- Every `linftyHypercube x_i γ` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_linftyHypercube {n : ℕ} (x_i : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    IsCompact (linftyHypercube x_i γ) := by
  let R : ℝ := Real.sqrt (n : ℝ) * max (γ / 2) 0
  refine (isCompact_closedBall x_i R).of_isClosed_subset (isClosed_linftyHypercube x_i γ)
    fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsup : ‖y.ofLp - x_i.ofLp‖ ≤ max (γ / 2) 0 :=
    (mem_linftyHypercube_iff_pi_norm.mp hy).trans (le_max_left _ _)
  have hsq : ‖y - x_i‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin n, ‖(y - x_i) k‖ ^ 2
        ≤ ∑ _k : Fin n, (max (γ / 2) 0) ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (y.ofLp - x_i.ofLp) k).trans hsup) 2
      _ = R ^ 2 := by simp [R, Finset.sum_const, nsmul_eq_mul, mul_pow]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Any finite union of `linftyHypercube`s is compact. -/
theorem isCompact_biUnion_linftyHypercube {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (γ : ℝ) :
    IsCompact (⋃ x_i ∈ S, linftyHypercube x_i γ) :=
  S.isCompact_biUnion fun x_i _ ↦ isCompact_linftyHypercube x_i γ

/-- SMT counterexample predicate $\Phi(x) = (\|x\| \ge \varepsilon) \land (\dot{V}(x) \ge 0)$. -/
def violationFormula {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop := ε ≤ ‖x‖ ∧ 0 ≤ lieDeriv V f x

/-- Definitional unfolding of `violationFormula`. -/
theorem violationFormula_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    violationFormula V f ε x = (ε ≤ ‖x‖ ∧ 0 ≤ lieDeriv V f x) := by rfl

/-- Characterization of `violationFormula`. -/
@[simp, grind =]
theorem violationFormula_iff {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    violationFormula V f ε x ↔ ε ≤ ‖x‖ ∧ 0 ≤ lieDeriv V f x := Iff.rfl

/-- Level-based SMT verification pruning: removes from `S` every grid point `x_j` for which some
`x_i ∈ S` with `V x_i ≤ V x_j` has a counterexample in `linftyHypercube x_i γ`. -/
noncomputable def pruneGridByVerification {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact S.filter fun x_j ↦
    ∀ x_i ∈ S, V x_i ≤ V x_j → ¬ ∃ y ∈ linftyHypercube x_i γ, violationFormula V f ε y

/-- Membership characterization for `pruneGridByVerification`. -/
@[simp, grind =]
theorem mem_pruneGridByVerification_iff {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ ε : ℝ}
    {x_j : EuclideanSpace ℝ (Fin n)} :
    x_j ∈ pruneGridByVerification S V f γ ε ↔ x_j ∈ S ∧ ∀ x_i ∈ S, V x_i ≤ V x_j →
      ¬ ∃ y ∈ linftyHypercube x_i γ, violationFormula V f ε y := by
  classical simp [pruneGridByVerification]

/-- `pruneGridByVerification S V f γ ε` is a subset of `S`. -/
theorem pruneGridByVerification_subset {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) :
    pruneGridByVerification S V f γ ε ⊆ S := fun _ hx ↦ (mem_pruneGridByVerification_iff.mp hx).1

/-- Every point retained in `pruneGridByVerification S V f γ ε` has a violation-free hypercube. -/
theorem not_exists_violationFormula_of_mem_pruneGridByVerification {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ ε : ℝ}
    {x_j : EuclideanSpace ℝ (Fin n)} (hx_j : x_j ∈ pruneGridByVerification S V f γ ε) :
    ¬ ∃ y ∈ linftyHypercube x_j γ, violationFormula V f ε y :=
  let ⟨hxS, hall⟩ := mem_pruneGridByVerification_iff.mp hx_j; hall x_j hxS le_rfl

/-- `pruneGridByVerification S V f γ ε` is downward-closed in `S` with respect to `V`. -/
theorem pruneGridByVerification_downward {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ ε : ℝ}
    {x_j x_k : EuclideanSpace ℝ (Fin n)}
    (hx_j : x_j ∈ pruneGridByVerification S V f γ ε) (hx_k : x_k ∈ S) (hle : V x_k ≤ V x_j) :
    x_k ∈ pruneGridByVerification S V f γ ε :=
  let ⟨_, hall⟩ := mem_pruneGridByVerification_iff.mp hx_j
  mem_pruneGridByVerification_iff.mpr ⟨hx_k, fun x_i hx_i hle_i ↦ hall x_i hx_i (hle_i.trans hle)⟩

/-- **Continuous strict-decay soundness across verified hypercubes**: if `lieDeriv V f < 0` on
`Metric.closedBall 0 ε \ {0}` and no `linftyHypercube x_i γ` (`x_i ∈ S`) contains a state
satisfying `violationFormula V f ε`, then `lieDeriv V f y < 0` holds at every nonzero point `y` of
`⋃ x_i ∈ S, linftyHypercube x_i γ`. -/
theorem strict_decay_on_verified_hypercube_union {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ ε : ℝ}
    (horigin : ∀ x ∈ Metric.closedBall 0 ε, x ≠ 0 → lieDeriv V f x < 0)
    (hverif : ∀ x_i ∈ S, ¬ ∃ y ∈ linftyHypercube x_i γ, violationFormula V f ε y) :
    ∀ y ∈ ⋃ x_i ∈ S, linftyHypercube x_i γ, y ≠ 0 → lieDeriv V f y < 0 := fun y hy hy0 ↦ by
  obtain ⟨x_i, hx_i, hy_cube⟩ := Set.mem_iUnion₂.mp hy
  rcases lt_or_ge ‖y‖ ε with hlt | hge
  · exact horigin y (by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le) hy0
  · exact by_contra fun hnot ↦ hverif x_i hx_i ⟨y, hy_cube, hge, not_lt.mp hnot⟩

/-- Inclusion of a verified hypercube union in `strictDecayRegion D V f`. -/
theorem verified_hypercube_union_subset_strictDecayRegion {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ ε : ℝ}
    (hUD : (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ D)
    (horigin : ∀ x ∈ Metric.closedBall 0 ε, x ≠ 0 → lieDeriv V f x < 0)
    (hverif : ∀ x_i ∈ S, ¬ ∃ y ∈ linftyHypercube x_i γ, violationFormula V f ε y) :
    (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ strictDecayRegion D V f := fun y hy ↦
  if hy0 : y = 0 then mem_strictDecayRegion_iff.mpr (Or.inr hy0)
  else mem_strictDecayRegion_iff.mpr
    (Or.inl ⟨hUD hy, strict_decay_on_verified_hypercube_union horigin hverif y hy hy0⟩)

/-- Automatic compactness of any sublevel set `sublevelSet D V c` contained in a finite hypercube
union inside `D` when `V` is continuous on `D`. -/
theorem isCompact_sublevelSet_of_subset_hypercube_union {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {γ c : ℝ} (hV : ContinuousOn V D)
    (hUD : (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ D)
    (hsub : sublevelSet D V c ⊆ ⋃ x_i ∈ S, linftyHypercube x_i γ) :
    IsCompact (sublevelSet D V c) := by
  let K := ⋃ x_i ∈ S, linftyHypercube x_i γ
  have hK := isCompact_biUnion_linftyHypercube S γ
  rw [show sublevelSet D V c = K ∩ V ⁻¹' Set.Iic c from
    Set.ext fun _ ↦ ⟨fun hx ↦ ⟨hsub hx, hx.2⟩, fun ⟨hxK, hVc⟩ ↦ ⟨hUD hxK, hVc⟩⟩]
  exact hK.of_isClosed_subset
    ((hV.mono hUD).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left

/-- **Verified sublevel region-of-attraction soundness**: any sublevel set `sublevelSet D V c`
contained in a verified hypercube union inside `D` is automatically compact, positively invariant,
and contained in `regionOfAttraction f D t₀`. -/
theorem verified_sublevelSet_subset_regionOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {γ ε c : ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (horigin : ∀ x ∈ Metric.closedBall 0 ε, x ≠ 0 → lieDeriv V f x < 0)
    (hverif : ∀ x_i ∈ S, ¬ ∃ y ∈ linftyHypercube x_i γ, violationFormula V f ε y)
    (hUD : (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ D)
    (hsub : sublevelSet D V c ⊆ ⋃ x_i ∈ S, linftyHypercube x_i γ) (t₀ : ℝ) :
    IsCompact (sublevelSet D V c) ∧ IsPositivelyInvariant f D (sublevelSet D V c) ∧
      sublevelSet D V c ⊆ regionOfAttraction f D t₀ := by
  have hcomp := isCompact_sublevelSet_of_subset_hypercube_union hV.continuousOn hUD hsub
  have hH := hsub.trans (verified_hypercube_union_subset_strictDecayRegion hUD horigin hverif)
  exact ⟨hcomp, isPositivelyInvariant_sublevelSet hD h0 hlip heq hV hV0 hVpos hcomp hH,
    (sublevelSet_subset_regionOfAttraction hD h0 hlip heq hV hV0 hVpos hcomp hH t₀).1⟩

/-- **Existence of a positive certified sublevel for `neuralLyapunov`**: whenever `0` lies in the
interior of a verified hypercube union `U = ⋃ x_i ∈ S, linftyHypercube x_i γ ⊆ D` and `P.PosDef`,
radial coercivity produces `c > 0` whose sublevel set `sublevelSet D (neuralLyapunov θ P) c` is a
neighborhood of `0`, lies inside `U`, is compact and positively invariant, belongs to
`admissibleLevelSet`, and is certified inside `regionOfAttraction f D t₀`. -/
theorem exists_pos_certified_sublevel_neuralLyapunov {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {θ : NeuralLyapunovParams n N} {P : Matrix (Fin n) (Fin n) ℝ} {γ ε : ℝ}
    (hD : IsOpen D) (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0) (hP : P.PosDef)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (⋃ x_i ∈ S, linftyHypercube x_i γ))
    (hUD : (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ D)
    (horigin : ∀ x ∈ Metric.closedBall 0 ε, x ≠ 0 → lieDeriv (neuralLyapunov θ P) f x < 0)
    (hverif : ∀ x_i ∈ S, ¬ ∃ y ∈ linftyHypercube x_i γ,
      violationFormula (neuralLyapunov θ P) f ε y) (t₀ : ℝ) :
    ∃ c > 0, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sublevelSet D (neuralLyapunov θ P) c) ∧
      sublevelSet D (neuralLyapunov θ P) c ⊆ ⋃ x_i ∈ S, linftyHypercube x_i γ ∧
      c ∈ admissibleLevelSet D (neuralLyapunov θ P) f ∧
      IsCompact (sublevelSet D (neuralLyapunov θ P) c) ∧
      IsPositivelyInvariant f D (sublevelSet D (neuralLyapunov θ P) c) ∧
      sublevelSet D (neuralLyapunov θ P) c ⊆ regionOfAttraction f D t₀ := by
  let U := ⋃ x_i ∈ S, linftyHypercube x_i γ
  let V := neuralLyapunov θ P
  have h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D := hUD (interior_subset h0_int)
  have hV_cd : ContDiffOn ℝ 1 V D := ((contDiff_neuralLyapunov θ P).of_le le_top).contDiffOn
  have hV0 : V 0 = 0 := neuralLyapunov_zero θ P
  have hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x := fun _ _ hx0 ↦ neuralLyapunov_pos_of_posDef θ hP hx0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_nhds_iff.mpr ⟨interior U, interior_subset, isOpen_interior, h0_int⟩)
  rcases eq_zero_or_neZero n with rfl | hn
  · have hsubU : sublevelSet D V 1 ⊆ U := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact interior_subset h0_int
    obtain ⟨hcomp, hinv, hroa⟩ := verified_sublevelSet_subset_regionOfAttraction hD h0D hlip heq
      hV_cd hV0 hVpos horigin hverif hUD hsubU t₀
    refine ⟨1, zero_lt_one, ?_, hsubU,
      ⟨zero_lt_one, fun x _ hx0 ↦ (hx0 (Subsingleton.elim x 0)).elim⟩, hcomp, hinv, hroa⟩
    rw [show sublevelSet D V 1 = Set.univ from Set.ext fun x ↦ by
      rw [Subsingleton.elim x 0]; simp [sublevelSet_def, h0D, hV0], interior_univ]
    exact Set.mem_univ 0
  · let c : ℝ := minEigenvalue P hP.isHermitian * r ^ 2
    have hmin_pos : 0 < minEigenvalue P hP.isHermitian := minEigenvalue_pos_of_posDef hP
    have hc_pos : 0 < c := by positivity
    have hsubU : sublevelSet D V c ⊆ U := fun x hx ↦ by
      refine hr_sub ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoerc : minEigenvalue P hP.isHermitian * ‖x‖ ^ 2 ≤ V x := by
        simpa [V, neuralLyapunov_eq_compositeLyapunov] using
          minEigenvalue_mul_norm_sub_sq_le_compositeLyapunov Real.tanh θ.W₁ θ.b₁ θ.W₂ 0 hP 0 x
      exact le_of_sq_le_sq (le_of_mul_le_mul_left (hcoerc.trans hx.2) hmin_pos) hr_pos.le
    have h0_sub_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sublevelSet D V c) :=
      mem_interior.mpr ⟨D ∩ V ⁻¹' Set.Iio c, fun x hx ↦ ⟨hx.1, hx.2.le⟩,
        hV_cd.continuousOn.isOpen_inter_preimage hD isOpen_Iio,
        h0D, by change V 0 < c; rw [hV0]; exact hc_pos⟩
    have hadm : c ∈ admissibleLevelSet D V f :=
      mem_admissibleLevelSet_iff_subset_strictDecayRegion.mpr
        ⟨hc_pos, hsubU.trans (verified_hypercube_union_subset_strictDecayRegion hUD horigin hverif)⟩
    obtain ⟨hcomp, hinv, hroa⟩ := verified_sublevelSet_subset_regionOfAttraction hD h0D hlip heq
      hV_cd hV0 hVpos horigin hverif hUD hsubU t₀
    exact ⟨c, hc_pos, h0_sub_int, hsubU, hadm, hcomp, hinv, hroa⟩

private lemma locallyLipschitzOn_of_contDiffOn_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) :
    LocallyLipschitzOn D f := fun x hx ↦ by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  obtain ⟨K, hK⟩ := ((isCompact_closedBall x r).image_of_continuousOn fun z hz ↦
    ((contDiffAt_fderiv_of_contDiffOn_two hD hf
      (hr_sub hz)).continuousAt.nnNorm).continuousWithinAt).bddAbove
  refine ⟨K, Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr_pos), ?_⟩
  refine (convex_ball x r).lipschitzOnWith_of_nnNorm_fderivWithin_le (𝕜 := ℝ)
    (fun z hz ↦ ((hf.contDiffAt (hD.mem_nhds (hr_sub (Metric.ball_subset_closedBall hz)))
      ).differentiableAt (by norm_num)).differentiableWithinAt) (fun z hz ↦ ?_)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
  exact hK ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

/-- **End-to-end origin-ball plus SMT region-of-attraction certification**: combining
`strict_decay_on_origin_ball` with SMT verification on `pruneGridByVerification S V_θ f γ ε`
yields a positive certified sublevel set inside `regionOfAttraction f D t₀` whenever `0` lies in
the interior of the pruned hypercube union. -/
theorem certified_origin_and_smt_roa_neuralLyapunov {n N : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {θ : NeuralLyapunovParams n N} {δ β γ : ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hf0 : f 0 = 0)
    (hHurwitz : (jacobianMatrix f 0).IsHurwitzStable)
    (hδ : 0 < δ) (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D)
    (hW₁ : θ.W₁ ≠ 0) (hW₂ : θ.W₂ ≠ 0) (hβ : 1 < β)
    (hUD : (⋃ x_i ∈ S, linftyHypercube x_i γ) ⊆ D)
    (h0_int :
      let P₁ := lyapunovIdentityMatrix (jacobianMatrix f 0)
      let hP₁ := (lyapunovIdentityMatrix_posDef hHurwitz).isHermitian
      let P_θ := constructedPMatrix θ P₁ (β * alphaUnderline θ P₁ hP₁)
      let ε := originDecayRadius θ P₁ hP₁ β δ (ballJacobianBound f δ) (ballHessianBound f δ)
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior
        (⋃ x_i ∈ pruneGridByVerification S (neuralLyapunov θ P_θ) f γ ε, linftyHypercube x_i γ))
    (t₀ : ℝ) :
    let P₁ := lyapunovIdentityMatrix (jacobianMatrix f 0)
    let hP₁ := (lyapunovIdentityMatrix_posDef hHurwitz).isHermitian
    let P_θ := constructedPMatrix θ P₁ (β * alphaUnderline θ P₁ hP₁)
    let ε := originDecayRadius θ P₁ hP₁ β δ (ballJacobianBound f δ) (ballHessianBound f δ)
    let S' := pruneGridByVerification S (neuralLyapunov θ P_θ) f γ ε
    0 < ε ∧ P_θ.PosDef ∧ ∃ c > 0,
      sublevelSet D (neuralLyapunov θ P_θ) c ⊆ ⋃ x_i ∈ S', linftyHypercube x_i γ ∧
      IsCompact (sublevelSet D (neuralLyapunov θ P_θ) c) ∧
      IsPositivelyInvariant f D (sublevelSet D (neuralLyapunov θ P_θ) c) ∧
      sublevelSet D (neuralLyapunov θ P_θ) c ⊆ regionOfAttraction f D t₀ := by
  intro P₁ hP₁ P_θ ε S'
  obtain ⟨⟨hε_pos, _⟩, hPθ_pd, horigin_both⟩ :=
    strict_decay_on_origin_ball hD hf hf0 hHurwitz hδ hsub hW₁ hW₂ hβ
  have hS'_sub : (⋃ x_i ∈ S', linftyHypercube x_i γ) ⊆ D :=
    (Set.biUnion_mono (pruneGridByVerification_subset S _ f γ ε) fun _ _ ↦ Subset.rfl).trans hUD
  obtain ⟨c, hc_pos, _, hsub_c, _, hcomp, hinv, hroa⟩ :=
    exists_pos_certified_sublevel_neuralLyapunov hD (locallyLipschitzOn_of_contDiffOn_two hD hf)
      hf0 hPθ_pd h0_int hS'_sub (fun x hx hx0 ↦ (horigin_both x hx hx0).2)
      (fun _ hx_i ↦ not_exists_violationFormula_of_mem_pruneGridByVerification hx_i) t₀
  exact ⟨hε_pos, hPθ_pd, c, hc_pos, hsub_c, hcomp, hinv, hroa⟩

/-! ### 5. Two-Dimensional Nonlinear Benchmark Witness -/

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` with hidden width `N = 2` for the cubic
nonlinear system $f(x_1, x_2) = (-x_1 - x_1^3, -x_2 - x_2^3)$ and a nontrivial `tanh` neural
network: all hypotheses of `certified_origin_and_smt_roa_neuralLyapunov` are jointly satisfied. -/
theorem cubicDamping_origin_and_smt_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ -x - ∑ i : Fin 2, (x i) ^ 3 • EuclideanSpace.single i (1 : ℝ)
    let θ : NeuralLyapunovParams 2 2 := { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }
    (jacobianMatrix f 0).IsHurwitzStable ∧
      ∃ P_θ : Matrix (Fin 2) (Fin 2) ℝ, P_θ.PosDef ∧ ∃ c > 0,
        IsCompact (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
        IsPositivelyInvariant f Set.univ (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
        sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆ regionOfAttraction f Set.univ 0 := by
  intro f θ
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_id.neg.sub <| ContDiff.sum fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 3).smul contDiff_const
  have hf0 : f 0 = 0 := by simp [f]
  have hterm_fd : ∀ i : Fin 2, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 3 • EuclideanSpace.single i (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := fun i ↦ by
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hpow : HasFDerivAt (fun x ↦ (p x) ^ 3) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using p.hasFDerivAt (x := 0) |>.pow 3
    exact hpow.smul_const (EuclideanSpace.single i (1 : ℝ)) |>.congr_fderiv (by simp)
  have hfderiv0 : HasFDerivAt f (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) 0 := by
    have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, (x i) ^ 3 • EuclideanSpace.single i (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm_fd i).congr_fderiv (by simp)
    exact ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).neg.sub hsum).congr_fderiv (sub_zero _)
  have hHurwitz : (jacobianMatrix f 0).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_toEuclideanCLM_iff, toEuclideanCLM_jacobianMatrix, hfderiv0.fderiv]
    exact ContinuousLinearMap.isHurwitzStable_neg_id
  have hW₁ : θ.W₁ ≠ 0 := fun h0 ↦ by
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := congrFun (congrFun h0 0) 0; norm_num at h11
  have hW₂ : θ.W₂ ≠ 0 := fun h0 ↦ by simpa [θ] using congrFun (congrFun h0 0) 0
  let P₁ := lyapunovIdentityMatrix (jacobianMatrix f 0)
  let hP₁ := (lyapunovIdentityMatrix_posDef hHurwitz).isHermitian
  let P_θ := constructedPMatrix θ P₁ ((2 : ℝ) * alphaUnderline θ P₁ hP₁)
  let ε := originDecayRadius θ P₁ hP₁ 2 1 (ballJacobianBound f 1) (ballHessianBound f 1)
  have hε_pos : 0 < ε :=
    (strict_decay_on_origin_ball isOpen_univ ((hf_cd.of_le le_top).contDiffOn) hf0 hHurwitz
      zero_lt_one (Set.subset_univ _) hW₁ hW₂ one_lt_two).1.1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0}
  have h0_pruned : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      pruneGridByVerification S (neuralLyapunov θ P_θ) f ε ε := by
    rw [mem_pruneGridByVerification_iff]
    refine ⟨Finset.mem_singleton_self 0, fun x_i hx_i _ ⟨y, hy_cube, hy_viol⟩ ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx_i] at hy_cube
    have hcoord := (mem_linftyHypercube_iff_forall hε_pos.le).mp hy_cube
    have hy_sq : ‖y‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖y.ofLp 0‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord 0) 2
      have h1 : ‖y.ofLp 1‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord 1) 2
      linarith [sq_pos_of_pos hε_pos]
    exact not_le_of_gt (lt_of_pow_lt_pow_left₀ 2 hε_pos.le hy_sq) hy_viol.1
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior
      (⋃ x_i ∈ pruneGridByVerification S (neuralLyapunov θ P_θ) f ε ε, linftyHypercube x_i ε) := by
    refine mem_interior.mpr ⟨Metric.ball 0 (ε / 2), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hε_pos)⟩
    refine Set.mem_iUnion₂.mpr ⟨0, h0_pruned, (mem_linftyHypercube_iff_forall hε_pos.le).mpr
      fun k ↦ ?_⟩
    have hy_norm : ‖y‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hk : |y k| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y k
    simpa using hk.trans hy_norm.le
  obtain ⟨_, hPθ_pd, c, hc_pos, _, hcomp, hinv, hroa⟩ :=
    certified_origin_and_smt_roa_neuralLyapunov isOpen_univ ((hf_cd.of_le le_top).contDiffOn) hf0
      hHurwitz zero_lt_one (Set.subset_univ _) hW₁ hW₂ one_lt_two (Set.subset_univ _) h0_int 0
  exact ⟨hHurwitz, P_θ, hPθ_pd, c, hc_pos, hcomp, hinv, hroa⟩

end Papers.arxiv_2511_11026
