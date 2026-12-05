module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "On the solvability of
   some systems of quadratic integral equations in dimensions two and three", arXiv:2506.15069
   (v1), https://arxiv.org/abs/2506.15069v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2506_15069/README.md.
-/

public import Papers.arxiv_2506_15069.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic Integral Systems in Dimensions Two and Three: `C¹` Nonlinearities and Integral Systems

Formalizes the closed Sobolev ball `B_ρ`, Euclidean target ball `I`, `C(I)` and `C¹(I, ℝᴺ)` norms,
closed `C¹` ball `D_M`, nonlinearity admissibility (Assumption 1.2), convex mean-value Lipschitz
and sublinear growth bounds, Nemytskii `L²` composition bounds, the auxiliary operator `t_g`, the
contraction constant `σ`, and the integral-equation predicates for Vitali Vougalter,
*On the solvability of some systems of quadratic integral equations in dimensions two and three*
(`arXiv:2506.15069v1`, `int23sf.tex`).

## Main declarations

* Closed Sobolev ball, target Euclidean ball, `C¹` ball norm, and mean-value bounds:
  `sobolevClosedBall`, `targetBallI`, `isCompact_targetBallI`, `convex_targetBallI`,
  `uniqueDiffOn_targetBallI`, `sobolevVecEval_add_mem_targetBallI`, `c0BallNorm`,
  `coordPartialWithin`, `c1ComponentNorm`, `c1BallVecNorm`, `c1BallDM`, `c1BallVecNorm_congr_eqOn`,
  `coordPartialWithin_eq_fderiv`, `exists_mem_eq_c0BallNorm`, `norm_fderivWithin_component_le`,
  `abs_apply_sub_le_c1ComponentNorm`, `abs_apply_sub_le_c1BallVecNorm`,
  `abs_apply_le_c1ComponentNorm_of_map_zero`, `abs_apply_le_c1BallVecNorm_of_map_zero`,
  `IsAdmissibleNonlinearity`, `IsAdmissibleNonlinearity.bound_pos`,
  `IsAdmissibleNonlinearity.congr_eqOn`.
* Nemytskii `L²` composition, auxiliary operator `quadraticAuxMap`, contraction constant, and
  integral equation predicates:
  `nemytskiiComponentL2`, `nemytskiiZeroAtInfty`, `memLp_comp_sobolevVecEval`,
  `zeroAtInfty_comp_sobolevVecEval`, `norm_nemytskiiComponentL2_add_le`,
  `norm_nemytskiiComponentL2_add_le_of_mem_c1BallDM`, `norm_nemytskiiComponentL2_add_sub_le`,
  `norm_nemytskiiComponentL2_add_sub_le_of_mem_c1BallDM`, `norm_nemytskiiComponentL2_sub_le`,
  `quadraticAuxMap`, `sobolevVecEval_quadraticAuxMap_apply`, `integrable_kernel_mul_nemytskii`,
  `IsPerturbedIntegralSolution`, `IsPerturbedIntegralSolution.memLp`,
  `IsPerturbedIntegralSolution.fixedPt`, `isPerturbedIntegralSolution_iff_pointwise`,
  `IsQuadraticIntegralSolution`,
  `isQuadraticIntegralSolution_add_iff_isPerturbedIntegralSolution`,
  `isQuadraticIntegralSolution_add_iff_pointwise`, `IsQuadraticIntegralSolution.ne_zero`,
  `contractionSigma`, `contractionSigma_pos`, `contractionSigma_lt_one_of_le_half_rho`.

## Source correspondence

* `int23sf.tex` (Section 1, Section 2, Section 3):
  * `\label{p}` (Eq. 1.1): `IsQuadraticIntegralSolution`,
    `isQuadraticIntegralSolution_add_iff_pointwise`, `integrable_kernel_mul_nemytskii`.
  * `\label{r}`, `\label{pert}` (Eqs. 1.15, 1.17):
    `IsPerturbedIntegralSolution`, `IsPerturbedIntegralSolution.memLp`,
    `IsPerturbedIntegralSolution.fixedPt`, `isPerturbedIntegralSolution_iff_pointwise`,
    `isQuadraticIntegralSolution_add_iff_isPerturbedIntegralSolution`.
  * `\label{b}`, `\label{aux}` (Eqs. 1.18, 1.19): `sobolevClosedBall`, `quadraticAuxMap`,
    `sobolevVecEval_quadraticAuxMap_apply`.
  * `\label{i}`, `\label{u0pv}` (Eqs. 1.20, 2.8): `targetBallI`,
    `sobolevVecEval_add_mem_targetBallI`.
  * `\label{M}`, `\label{gn2}` (Eqs. 1.21–1.23): `c0BallNorm`,
    `coordPartialWithin`, `c1ComponentNorm`, `c1BallVecNorm`, `c1BallDM`.
  * Assumption 1.2: `IsAdmissibleNonlinearity`.
  * `\label{sig}`, `\label{sigm}` (Eqs. 1.25, 2.27): `contractionSigma`, `contractionSigma_pos`,
    `contractionSigma_lt_one_of_le_half_rho`.
  * `\label{gi}`, `\label{g12u0up2mn}`
    (Eqs. 2.6, 2.9, 2.10, 2.22–2.24, 3.10–3.12):
    `abs_apply_le_c1BallVecNorm_of_map_zero`, `abs_apply_sub_le_c1BallVecNorm`,
    `norm_nemytskiiComponentL2_add_le_of_mem_c1BallDM`,
    `norm_nemytskiiComponentL2_add_sub_le_of_mem_c1BallDM`, `norm_nemytskiiComponentL2_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15069

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology ZeroAtInfty

/-! ### 1. Balls `B_ρ`, `I`, `D_M`, `C¹(I, ℝᴺ)` Norm, Admissible Nonlinearities, and MVT Bounds -/

section BallsAndC1Norm

variable {d N : ℕ}

/-- Closed ball `B_ρ = {v ∈ H²(ℝᵈ, ℝᴺ) | ‖v‖ ≤ ρ}` centered at `0` in `SobolevH2Vec d N`. -/
def sobolevClosedBall (d N : ℕ) (ρ : ℝ) : Set (SobolevH2Vec d N) := Metric.closedBall 0 ρ

/-- Definitional formula for `sobolevClosedBall`. -/
theorem sobolevClosedBall_def (d N : ℕ) (ρ : ℝ) :
    sobolevClosedBall d N ρ = Metric.closedBall (0 : SobolevH2Vec d N) ρ := by rfl

@[simp, grind =] theorem mem_sobolevClosedBall_iff {ρ : ℝ} {v : SobolevH2Vec d N} :
    v ∈ sobolevClosedBall d N ρ ↔ ‖v‖ ≤ ρ := mem_closedBall_zero_iff

/-- For `0 ≤ ρ`, the zero vector function belongs to `sobolevClosedBall d N ρ`. -/
theorem zero_mem_sobolevClosedBall {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : SobolevH2Vec d N) ∈ sobolevClosedBall d N ρ := by simpa using hρ

/-- `sobolevClosedBall d N ρ` is closed in `SobolevH2Vec d N`. -/
theorem isClosed_sobolevClosedBall (d N : ℕ) (ρ : ℝ) :
    IsClosed (sobolevClosedBall d N ρ) := Metric.isClosed_closedBall

/-- `sobolevClosedBall d N ρ` is a complete subset of `SobolevH2Vec d N`. -/
theorem isComplete_sobolevClosedBall (d N : ℕ) (ρ : ℝ) :
    IsComplete (sobolevClosedBall d N ρ) := Metric.isClosed_closedBall.isComplete

/-- For `v ∈ sobolevClosedBall d N ρ` with `ρ ≤ 1`, `‖u₀ + v‖ ≤ ‖u₀‖ + 1`. -/
theorem norm_add_le_norm_add_one (u₀ : SobolevH2Vec d N) {ρ : ℝ} (hρ : ρ ≤ 1)
    {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) : ‖u₀ + v‖ ≤ ‖u₀‖ + 1 :=
  (norm_add_le u₀ v).trans (add_le_add_right ((mem_sobolevClosedBall_iff.mp hv).trans hρ) ‖u₀‖)

/-- Componentwise `H²(ℝᵈ)` bound `‖u₀ m + v m‖ ≤ ‖u₀‖ + 1` for `v ∈ sobolevClosedBall d N ρ`
with `ρ ≤ 1`. -/
theorem norm_apply_add_le_norm_add_one (u₀ : SobolevH2Vec d N) {ρ : ℝ} (hρ : ρ ≤ 1)
    {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖u₀ m + v m‖ ≤ ‖u₀‖ + 1 :=
  (norm_apply_le_sobolevH2Vec (u₀ + v) m).trans (norm_add_le_norm_add_one u₀ hρ hv)

/-- Closed Euclidean ball `I = {z ∈ ℝᴺ | ‖z‖ ≤ c_e (‖u₀‖_{H²(ℝᵈ, ℝᴺ)} + 1)}`. -/
def targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall 0 (sobolevConstCe hd * (‖u₀‖ + 1))

/-- Definitional formula for `targetBallI`. -/
theorem targetBallI_def (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    targetBallI hd u₀ = Metric.closedBall 0 (sobolevConstCe hd * (‖u₀‖ + 1)) := by rfl

@[simp, grind =] theorem mem_targetBallI_iff {hd : d = 2 ∨ d = 3} {u₀ : SobolevH2Vec d N}
    {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ targetBallI hd u₀ ↔ ‖z‖ ≤ sobolevConstCe hd * (‖u₀‖ + 1) := mem_closedBall_zero_iff

private lemma radius_targetBallI_pos (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    0 < sobolevConstCe hd * (‖u₀‖ + 1) :=
  mul_pos (sobolevConstCe_pos hd) (by linarith [norm_nonneg u₀])

/-- The origin `0 ∈ ℝᴺ` belongs to `targetBallI hd u₀`. -/
theorem zero_mem_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ targetBallI hd u₀ := by
  simp [(radius_targetBallI_pos hd u₀).le]

/-- `targetBallI hd u₀` is nonempty. -/
theorem nonempty_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    (targetBallI hd u₀).Nonempty := ⟨0, zero_mem_targetBallI hd u₀⟩

/-- `targetBallI hd u₀` is a neighborhood of `0` in `ℝᴺ`. -/
theorem targetBallI_mem_nhds_zero (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    targetBallI hd u₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall_mem_nhds 0 (radius_targetBallI_pos hd u₀)

/-- Compactness of the finite-dimensional closed Euclidean ball `targetBallI hd u₀`. -/
theorem isCompact_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    IsCompact (targetBallI hd u₀) := isCompact_closedBall 0 (sobolevConstCe hd * (‖u₀‖ + 1))

/-- Convexity of `targetBallI hd u₀`. -/
theorem convex_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    Convex ℝ (targetBallI hd u₀) := convex_closedBall 0 (sobolevConstCe hd * (‖u₀‖ + 1))

private lemma uniqueDiffOn_closedBall_of_pos (x : EuclideanSpace ℝ (Fin N)) {R : ℝ}
    (hR : 0 < R) : UniqueDiffOn ℝ (Metric.closedBall x R) := by
  refine uniqueDiffOn_convex (convex_closedBall x R) ?_
  exact ⟨x, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (mem_ball_self hR)⟩

/-- Unique differentiability on `targetBallI hd u₀`. -/
theorem uniqueDiffOn_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) :
    UniqueDiffOn ℝ (targetBallI hd u₀) :=
  uniqueDiffOn_closedBall_of_pos 0 (radius_targetBallI_pos hd u₀)

/-- Pointwise range inclusion into `targetBallI hd u₀`: for `v ∈ sobolevClosedBall d N ρ` with
`ρ ≤ 1` and every `x ∈ ℝᵈ`, `sobolevVecEval hd (u₀ + v) x ∈ targetBallI hd u₀`. -/
theorem sobolevVecEval_add_mem_targetBallI (hd : d = 2 ∨ d = 3)
    (u₀ : SobolevH2Vec d N) {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N}
    (hv : v ∈ sobolevClosedBall d N ρ) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (u₀ + v) x ∈ targetBallI hd u₀ := by
  rw [mem_targetBallI_iff]
  calc ‖sobolevVecEval hd (u₀ + v) x‖ ≤ sobolevConstCe hd * ‖u₀ + v‖ :=
        norm_sobolevVecEval_le hd (u₀ + v) x
    _ ≤ sobolevConstCe hd * (‖u₀‖ + 1) :=
        mul_le_mul_of_nonneg_left (norm_add_le_norm_add_one u₀ hρ hv) (sobolevConstCe_nonneg hd)

/-- For every `x ∈ ℝᵈ`, `sobolevVecEval hd u₀ x` belongs to `targetBallI hd u₀`. -/
theorem sobolevVecEval_mem_targetBallI (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) : sobolevVecEval hd u₀ x ∈ targetBallI hd u₀ := by
  simpa using sobolevVecEval_add_mem_targetBallI hd u₀ zero_le_one
    (zero_mem_sobolevClosedBall le_rfl) x

section C1Norm

variable {I : Set (EuclideanSpace ℝ (Fin N))}

/-- Uniform `C(I)` norm `sup_{z ∈ I} |ϕ(z)|` of a scalar function `ϕ : ℝᴺ → ℝ` on `I ⊆ ℝᴺ`. -/
def c0BallNorm (I : Set (EuclideanSpace ℝ (Fin N))) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sSup ((fun z ↦ |ϕ z|) '' I)

/-- Definitional formula for `c0BallNorm`. -/
theorem c0BallNorm_def (I : Set (EuclideanSpace ℝ (Fin N))) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c0BallNorm I ϕ = sSup ((fun z ↦ |ϕ z|) '' I) := by rfl

/-- `c0BallNorm I ϕ` depends solely on the restriction of `ϕ` to `I`. -/
theorem c0BallNorm_congr_eqOn {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : Set.EqOn ϕ₁ ϕ₂ I) :
    c0BallNorm I ϕ₁ = c0BallNorm I ϕ₂ :=
  congrArg sSup (Set.image_congr fun _ hz ↦ congrArg abs (h hz))

/-- Pointwise bound `|ϕ z| ≤ c0BallNorm I ϕ` on a compact set `I` for `ContinuousOn ϕ I`. -/
theorem abs_apply_le_c0BallNorm (hI_comp : IsCompact I) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ : ContinuousOn ϕ I) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    |ϕ z| ≤ c0BallNorm I ϕ :=
  le_csSup (hI_comp.image_of_continuousOn (continuous_abs.comp_continuousOn hϕ)).bddAbove
    ⟨z, hz, rfl⟩

/-- Nonnegativity `0 ≤ c0BallNorm I ϕ` on a nonempty compact set `I` when `ContinuousOn ϕ I`. -/
theorem c0BallNorm_nonneg (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContinuousOn ϕ I) : 0 ≤ c0BallNorm I ϕ := by
  obtain ⟨z, hz⟩ := hI_ne; exact (abs_nonneg (ϕ z)).trans (abs_apply_le_c0BallNorm hI_comp hϕ hz)

/-- Attainment of the `C(I)` norm `max_{z ∈ I} |ϕ(z)|` on a nonempty compact set `I`. -/
theorem exists_mem_eq_c0BallNorm (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContinuousOn ϕ I) :
    ∃ z ∈ I, |ϕ z| = c0BallNorm I ϕ := by
  obtain ⟨z, hz, heq⟩ := hI_comp.exists_sSup_image_eq hI_ne (continuous_abs.comp_continuousOn hϕ)
  exact ⟨z, hz, heq.symm⟩

/-- `n`-th coordinate partial derivative `(∂ϕ / ∂z_n)(z)` within `I ⊆ ℝᴺ`. -/
def coordPartialWithin (I : Set (EuclideanSpace ℝ (Fin N)))
    (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) (n : Fin N) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderivWithin ℝ ϕ I z (EuclideanSpace.single n (1 : ℝ))

/-- Definitional formula for `coordPartialWithin`. -/
theorem coordPartialWithin_def (I : Set (EuclideanSpace ℝ (Fin N)))
    (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) (n : Fin N) (z : EuclideanSpace ℝ (Fin N)) :
    coordPartialWithin I ϕ n z = fderivWithin ℝ ϕ I z (EuclideanSpace.single n (1 : ℝ)) := by rfl

/-- On `I`, `coordPartialWithin I ϕ n` depends solely on the restriction of `ϕ` to `I`. -/
theorem coordPartialWithin_congr_eqOn {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn ϕ₁ ϕ₂ I) (n : Fin N) :
    Set.EqOn (coordPartialWithin I ϕ₁ n) (coordPartialWithin I ϕ₂ n) I := fun _ hz ↦ by
  rw [coordPartialWithin_def, coordPartialWithin_def, fderivWithin_congr h (h hz)]

/-- Agreement of `coordPartialWithin I ϕ n z` with `fderiv ℝ ϕ z (e_n)` when `UniqueDiffOn ℝ I`
and `ϕ` is differentiable at `z ∈ I`. -/
theorem coordPartialWithin_eq_fderiv (hI : UniqueDiffOn ℝ I)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I)
    (hϕ : DifferentiableAt ℝ ϕ z) (n : Fin N) :
    coordPartialWithin I ϕ n z = fderiv ℝ ϕ z (EuclideanSpace.single n (1 : ℝ)) := by
  rw [coordPartialWithin_def, hϕ.fderivWithin (hI z hz)]

/-- Continuity on `I` of the `n`-th coordinate partial derivative `coordPartialWithin I ϕ n`
when `UniqueDiffOn ℝ I` and `ContDiffOn ℝ 1 ϕ I`. -/
theorem continuousOn_coordPartialWithin (hI : UniqueDiffOn ℝ I)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContDiffOn ℝ 1 ϕ I) (n : Fin N) :
    ContinuousOn (coordPartialWithin I ϕ n) I :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single n (1 : ℝ))).continuous.comp_continuousOn
    (hϕ.continuousOn_fderivWithin hI le_rfl)

/-- Scalar `C¹(I)` norm `‖ϕ‖_{C(I)} + ∑ n, ‖∂ϕ / ∂z_n‖_{C(I)}`. -/
def c1ComponentNorm (I : Set (EuclideanSpace ℝ (Fin N))) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  c0BallNorm I ϕ + ∑ n : Fin N, c0BallNorm I (coordPartialWithin I ϕ n)

/-- Definitional formula for `c1ComponentNorm`. -/
theorem c1ComponentNorm_def (I : Set (EuclideanSpace ℝ (Fin N)))
    (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c1ComponentNorm I ϕ =
      c0BallNorm I ϕ + ∑ n : Fin N, c0BallNorm I (coordPartialWithin I ϕ n) := by rfl

/-- `c1ComponentNorm I ϕ` depends solely on the restriction of `ϕ` to `I`. -/
theorem c1ComponentNorm_congr_eqOn {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn ϕ₁ ϕ₂ I) : c1ComponentNorm I ϕ₁ = c1ComponentNorm I ϕ₂ := by
  rw [c1ComponentNorm_def, c1ComponentNorm_def, c0BallNorm_congr_eqOn h]
  exact congrArg (c0BallNorm I ϕ₂ + ·)
    (Finset.sum_congr rfl fun n _ ↦ c0BallNorm_congr_eqOn (coordPartialWithin_congr_eqOn h n))

/-- Nonnegativity `0 ≤ c1ComponentNorm I ϕ` on a nonempty compact `UniqueDiffOn` set `I` when
`ContDiffOn ℝ 1 ϕ I`. -/
theorem c1ComponentNorm_nonneg (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    (hI_ud : UniqueDiffOn ℝ I) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContDiffOn ℝ 1 ϕ I) :
    0 ≤ c1ComponentNorm I ϕ :=
  add_nonneg (c0BallNorm_nonneg hI_ne hI_comp hϕ.continuousOn)
    (Finset.sum_nonneg fun n _ ↦
      c0BallNorm_nonneg hI_ne hI_comp (continuousOn_coordPartialWithin hI_ud hϕ n))

/-- Upper bound `c0BallNorm I ϕ ≤ c1ComponentNorm I ϕ` on a nonempty compact `UniqueDiffOn` set `I`
when `ContDiffOn ℝ 1 ϕ I`. -/
theorem c0BallNorm_le_c1ComponentNorm (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    (hI_ud : UniqueDiffOn ℝ I) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContDiffOn ℝ 1 ϕ I) :
    c0BallNorm I ϕ ≤ c1ComponentNorm I ϕ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦
    c0BallNorm_nonneg hI_ne hI_comp (continuousOn_coordPartialWithin hI_ud hϕ n))

/-- Vector `C¹(I, ℝᴺ)` norm `∑ m, ‖g_m‖_{C¹(I)}`. -/
def c1BallVecNorm (I : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ m : Fin N, c1ComponentNorm I (fun z ↦ g z m)

/-- Definitional formula for `c1BallVecNorm`. -/
theorem c1BallVecNorm_def (I : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    c1BallVecNorm I g = ∑ m : Fin N, c1ComponentNorm I (fun z ↦ g z m) := by rfl

/-- `c1BallVecNorm I g` depends solely on the restriction of `g` to `I`. -/
theorem c1BallVecNorm_congr_eqOn
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (h : Set.EqOn g₁ g₂ I) :
    c1BallVecNorm I g₁ = c1BallVecNorm I g₂ :=
  Finset.sum_congr rfl fun m _ ↦
    c1ComponentNorm_congr_eqOn fun _ hz ↦ congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w m) (h hz)

private lemma contDiffOn_component {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g I) (m : Fin N) : ContDiffOn ℝ 1 (fun z ↦ g z m) I := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj m).contDiff.comp_contDiffOn hg

/-- Nonnegativity `0 ≤ c1BallVecNorm I g` on a nonempty compact `UniqueDiffOn` set `I` when
`ContDiffOn ℝ 1 g I`. -/
theorem c1BallVecNorm_nonneg (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    (hI_ud : UniqueDiffOn ℝ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I) :
    0 ≤ c1BallVecNorm I g :=
  Finset.sum_nonneg fun m _ ↦ c1ComponentNorm_nonneg hI_ne hI_comp hI_ud (contDiffOn_component hg m)

/-- Component-to-vector `C¹` bound `c1ComponentNorm I (fun z ↦ g z m) ≤ c1BallVecNorm I g` on a
nonempty compact `UniqueDiffOn` set `I` when `ContDiffOn ℝ 1 g I`. -/
theorem c1ComponentNorm_le_c1BallVecNorm (hI_ne : I.Nonempty) (hI_comp : IsCompact I)
    (hI_ud : UniqueDiffOn ℝ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    (m : Fin N) : c1ComponentNorm I (fun z ↦ g z m) ≤ c1BallVecNorm I g :=
  Finset.single_le_sum
    (fun k _ ↦ c1ComponentNorm_nonneg hI_ne hI_comp hI_ud (contDiffOn_component hg k))
    (Finset.mem_univ m)

/-- Closed ball `D_M = {g : ℝᴺ → ℝᴺ | ContDiffOn ℝ 1 g I ∧ ‖g‖_{C¹(I, ℝᴺ)} ≤ M}`. -/
def c1BallDM (I : Set (EuclideanSpace ℝ (Fin N))) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
  {g | ContDiffOn ℝ 1 g I ∧ c1BallVecNorm I g ≤ M}

/-- Definitional formula for `c1BallDM`. -/
theorem c1BallDM_def (I : Set (EuclideanSpace ℝ (Fin N))) (M : ℝ) :
    c1BallDM I M = {g | ContDiffOn ℝ 1 g I ∧ c1BallVecNorm I g ≤ M} := by rfl

@[simp, grind =] theorem mem_c1BallDM_iff {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    g ∈ c1BallDM I M ↔ ContDiffOn ℝ 1 g I ∧ c1BallVecNorm I g ≤ M := by rfl

/-- Membership in `c1BallDM I M` depends solely on the restriction of `g` to `I`. -/
theorem mem_c1BallDM_congr_eqOn {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (h : Set.EqOn g₁ g₂ I) :
    g₁ ∈ c1BallDM I M ↔ g₂ ∈ c1BallDM I M :=
  ⟨fun ⟨hg₁, hn₁⟩ ↦ ⟨hg₁.congr h.symm, (c1BallVecNorm_congr_eqOn h.symm).trans_le hn₁⟩,
    fun ⟨hg₂, hn₂⟩ ↦ ⟨hg₂.congr h, (c1BallVecNorm_congr_eqOn h).trans_le hn₂⟩⟩

private lemma sum_smul_euclideanSpace_single (w : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, w n • EuclideanSpace.single n (1 : ℝ) = w := by ext k; simp [Pi.single_apply]

private lemma norm_fderivWithin_scalar_le (hI_comp : IsCompact I) (hI_ud : UniqueDiffOn ℝ I)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContDiffOn ℝ 1 ϕ I)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    ‖fderivWithin ℝ ϕ I z‖ ≤ ∑ n : Fin N, c0BallNorm I (coordPartialWithin I ϕ n) := by
  have hI_ne : I.Nonempty := ⟨z, hz⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun n _ ↦
    c0BallNorm_nonneg hI_ne hI_comp (continuousOn_coordPartialWithin hI_ud hϕ n)) fun w ↦ ?_
  have hw_eq : fderivWithin ℝ ϕ I z w = ∑ n : Fin N, w n * coordPartialWithin I ϕ n z := by
    conv_lhs => rw [← sum_smul_euclideanSpace_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordPartialWithin_def]
  rw [hw_eq, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, mul_comm]
  have hcoord : |w n| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w n
  exact mul_le_mul (abs_apply_le_c0BallNorm hI_comp (continuousOn_coordPartialWithin hI_ud hϕ n) hz)
    hcoord (abs_nonneg _) (c0BallNorm_nonneg hI_ne hI_comp
      (continuousOn_coordPartialWithin hI_ud hϕ n))

/-- Operator norm bound on the Fréchet derivative within `I` of the `m`-th component of `g`:
`‖fderivWithin ℝ (fun w ↦ g w m) I z‖` is at most
`∑ n, c0BallNorm I (coordPartialWithin I (fun w ↦ g w m) n)`. -/
theorem norm_fderivWithin_component_le (hI_comp : IsCompact I) (hI_ud : UniqueDiffOn ℝ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    (m : Fin N) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    ‖fderivWithin ℝ (fun w ↦ g w m) I z‖ ≤
      ∑ n : Fin N, c0BallNorm I (coordPartialWithin I (fun w ↦ g w m) n) :=
  norm_fderivWithin_scalar_le hI_comp hI_ud (contDiffOn_component hg m) hz

/-- Componentwise mean-value Lipschitz bound on a compact convex `UniqueDiffOn` set `I`:
`|g z₁ m - g z₂ m| ≤ c1ComponentNorm I (fun w ↦ g w m) * ‖z₁ - z₂‖`. -/
theorem abs_apply_sub_le_c1ComponentNorm (hI_comp : IsCompact I) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    (m : Fin N) {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (hz₁ : z₁ ∈ I) (hz₂ : z₂ ∈ I) :
    |g z₁ m - g z₂ m| ≤ c1ComponentNorm I (fun w ↦ g w m) * ‖z₁ - z₂‖ := by
  have hgm : ContDiffOn ℝ 1 (fun w ↦ g w m) I := contDiffOn_component hg m
  have hmvt := hI_conv.norm_image_sub_le_of_norm_fderivWithin_le hgm.differentiableOn_one
    (fun z hz ↦ norm_fderivWithin_component_le hI_comp hI_ud hg m hz) hz₂ hz₁
  rw [Real.norm_eq_abs] at hmvt
  refine hmvt.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [c1ComponentNorm_def]
  exact le_add_of_nonneg_left (c0BallNorm_nonneg ⟨z₁, hz₁⟩ hI_comp hgm.continuousOn)

/-- Vector-norm mean-value Lipschitz bound on a compact convex `UniqueDiffOn` set `I`:
`|g z₁ m - g z₂ m| ≤ c1BallVecNorm I g * ‖z₁ - z₂‖`. -/
theorem abs_apply_sub_le_c1BallVecNorm (hI_comp : IsCompact I) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    (m : Fin N) {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (hz₁ : z₁ ∈ I) (hz₂ : z₂ ∈ I) :
    |g z₁ m - g z₂ m| ≤ c1BallVecNorm I g * ‖z₁ - z₂‖ :=
  (abs_apply_sub_le_c1ComponentNorm hI_comp hI_conv hI_ud hg m hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_right
      (c1ComponentNorm_le_c1BallVecNorm ⟨z₁, hz₁⟩ hI_comp hI_ud hg m) (norm_nonneg _))

/-- Pointwise sublinear growth bound `|g z m| ≤ c1ComponentNorm I (fun w ↦ g w m) * ‖z‖` when
`0 ∈ I`, `g 0 m = 0`, and `z ∈ I`. -/
theorem abs_apply_le_c1ComponentNorm_of_map_zero (hI_comp : IsCompact I) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    {m : Fin N} (hg0 : g 0 m = 0) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    |g z m| ≤ c1ComponentNorm I (fun w ↦ g w m) * ‖z‖ := by
  simpa only [hg0, sub_zero] using abs_apply_sub_le_c1ComponentNorm hI_comp hI_conv hI_ud hg m hz h0

/-- Pointwise sublinear growth bound `|g z m| ≤ c1BallVecNorm I g * ‖z‖` when `0 ∈ I`, `g 0 m = 0`,
and `z ∈ I`. -/
theorem abs_apply_le_c1BallVecNorm_of_map_zero (hI_comp : IsCompact I) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ I)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hg : ContDiffOn ℝ 1 g I)
    {m : Fin N} (hg0 : g 0 m = 0) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    |g z m| ≤ c1BallVecNorm I g * ‖z‖ := by
  simpa only [hg0, sub_zero] using abs_apply_sub_le_c1BallVecNorm hI_comp hI_conv hI_ud hg m hz h0

end C1Norm

/-- Admissibility condition on the nonlinearity `g : ℝᴺ → ℝᴺ`: `g(0) = 0` componentwise,
`g|_I ∈ D_M` on `I = targetBallI hd u₀`, and `g` does not vanish identically on `I`. -/
def IsAdmissibleNonlinearity (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) (M : ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ m : Fin N, g 0 m = 0) ∧ g ∈ c1BallDM (targetBallI hd u₀) M ∧
    (∃ z ∈ targetBallI hd u₀, g z ≠ 0)

/-- Definitional formula for `IsAdmissibleNonlinearity`. -/
theorem isAdmissibleNonlinearity_def (hd : d = 2 ∨ d = 3) (u₀ : SobolevH2Vec d N) (M : ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    IsAdmissibleNonlinearity hd u₀ M g =
      ((∀ m : Fin N, g 0 m = 0) ∧ g ∈ c1BallDM (targetBallI hd u₀) M ∧
        (∃ z ∈ targetBallI hd u₀, g z ≠ 0)) := by rfl

@[simp, grind =] theorem isAdmissibleNonlinearity_iff {hd : d = 2 ∨ d = 3}
    {u₀ : SobolevH2Vec d N} {M : ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsAdmissibleNonlinearity hd u₀ M g ↔
      (∀ m : Fin N, g 0 m = 0) ∧ g ∈ c1BallDM (targetBallI hd u₀) M ∧
        (∃ z ∈ targetBallI hd u₀, g z ≠ 0) := by rfl

section AdmissibleNonlinearityProjections

variable {hd : d = 2 ∨ d = 3} {u₀ : SobolevH2Vec d N} {M : ℝ}
  {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}

/-- Under `IsAdmissibleNonlinearity`, each component `g 0 m` vanishes at `0`. -/
theorem IsAdmissibleNonlinearity.apply_zero (hg : IsAdmissibleNonlinearity hd u₀ M g) (m : Fin N) :
    g 0 m = 0 := hg.1 m

/-- Under `IsAdmissibleNonlinearity`, `g 0 = 0` in `ℝᴺ`. -/
theorem IsAdmissibleNonlinearity.map_zero (hg : IsAdmissibleNonlinearity hd u₀ M g) : g 0 = 0 :=
  PiLp.ext hg.apply_zero

/-- Under `IsAdmissibleNonlinearity`, `g` belongs to `c1BallDM (targetBallI hd u₀) M`. -/
theorem IsAdmissibleNonlinearity.mem_c1BallDM (hg : IsAdmissibleNonlinearity hd u₀ M g) :
    g ∈ c1BallDM (targetBallI hd u₀) M := hg.2.1

/-- Under `IsAdmissibleNonlinearity`, `g` is `C¹` on `targetBallI hd u₀`. -/
theorem IsAdmissibleNonlinearity.contDiffOn (hg : IsAdmissibleNonlinearity hd u₀ M g) :
    ContDiffOn ℝ 1 g (targetBallI hd u₀) := hg.2.1.1

/-- Under `IsAdmissibleNonlinearity`, `c1BallVecNorm (targetBallI hd u₀) g ≤ M`. -/
theorem IsAdmissibleNonlinearity.c1BallVecNorm_le (hg : IsAdmissibleNonlinearity hd u₀ M g) :
    c1BallVecNorm (targetBallI hd u₀) g ≤ M := hg.2.1.2

/-- Under `IsAdmissibleNonlinearity`, `g` is nonzero at some point of `targetBallI hd u₀`. -/
theorem IsAdmissibleNonlinearity.exists_ne_zero (hg : IsAdmissibleNonlinearity hd u₀ M g) :
    ∃ z ∈ targetBallI hd u₀, g z ≠ 0 := hg.2.2

/-- Any admissible nonlinearity forces strict positivity `0 < M` of the `C¹`-ball radius `M`. -/
theorem IsAdmissibleNonlinearity.bound_pos (hg : IsAdmissibleNonlinearity hd u₀ M g) : 0 < M := by
  obtain ⟨z, hz, hgz⟩ := hg.exists_ne_zero
  obtain ⟨m, hzm⟩ : ∃ m : Fin N, g z m ≠ 0 := by by_contra! hall; exact hgz (PiLp.ext hall)
  have hle0 := abs_apply_le_c0BallNorm (isCompact_targetBallI hd u₀)
    (contDiffOn_component hg.contDiffOn m).continuousOn hz
  have hle1 := c0BallNorm_le_c1ComponentNorm (nonempty_targetBallI hd u₀)
    (isCompact_targetBallI hd u₀) (uniqueDiffOn_targetBallI hd u₀)
    (contDiffOn_component hg.contDiffOn m)
  have hle2 := c1ComponentNorm_le_c1BallVecNorm (nonempty_targetBallI hd u₀)
    (isCompact_targetBallI hd u₀) (uniqueDiffOn_targetBallI hd u₀) hg.contDiffOn m
  exact (abs_pos.mpr hzm).trans_le ((hle0.trans hle1).trans (hle2.trans hg.c1BallVecNorm_le))

/-- `IsAdmissibleNonlinearity hd u₀ M g` depends solely on `g` restricted to `targetBallI hd u₀`. -/
theorem IsAdmissibleNonlinearity.congr_eqOn (hg₁ : IsAdmissibleNonlinearity hd u₀ M g)
    {g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : Set.EqOn g g₂ (targetBallI hd u₀)) : IsAdmissibleNonlinearity hd u₀ M g₂ := by
  refine ⟨fun m ↦ h (zero_mem_targetBallI hd u₀) ▸ hg₁.apply_zero m,
    (mem_c1BallDM_congr_eqOn h).mp hg₁.mem_c1BallDM, ?_⟩
  obtain ⟨z, hz, hne⟩ := hg₁.exists_ne_zero; exact ⟨z, hz, h hz ▸ hne⟩

/-- Equivalence of `IsAdmissibleNonlinearity hd u₀ M` for two maps agreeing on `targetBallI`. -/
theorem isAdmissibleNonlinearity_congr_eqOn
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : Set.EqOn g₁ g₂ (targetBallI hd u₀)) :
    IsAdmissibleNonlinearity hd u₀ M g₁ ↔ IsAdmissibleNonlinearity hd u₀ M g₂ :=
  ⟨fun hg₁ ↦ hg₁.congr_eqOn h, fun hg₂ ↦ hg₂.congr_eqOn h.symm⟩

end AdmissibleNonlinearityProjections

end BallsAndC1Norm

/-! ### 2. Nemytskii `L²` Composition, Auxiliary Map `t_g`, Constant `σ`, and Integral Systems -/

section NemytskiiAndIntegralSystems

variable {d N : ℕ}

/-- `L²(ℝᵈ)` Nemytskii composition `y ↦ g_m(w(y))` for `w : SobolevH2Vec d N` (`d = 2, 3`),
defaulting to `0` outside `MemLp · 2 volume`. -/
def nemytskiiComponentL2 (hd : d = 2 ∨ d = 3)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (w : SobolevH2Vec d N) (m : Fin N) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical exact if hm : MemLp (fun y ↦ g (sobolevVecEval hd w y) m) 2 volume then hm.toLp _ else 0

/-- Definitional formula for `nemytskiiComponentL2`. -/
theorem nemytskiiComponentL2_def (hd : d = 2 ∨ d = 3)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (w : SobolevH2Vec d N) (m : Fin N) :
    nemytskiiComponentL2 hd g w m =
      @dite _ (MemLp (fun y ↦ g (sobolevVecEval hd w y) m) 2 volume) (Classical.propDecidable _)
        (fun hm ↦ hm.toLp _) (fun _ ↦ 0) := by
  classical simp only [nemytskiiComponentL2]

/-- When `y ↦ g (sobolevVecEval hd w y) m` belongs to `L²(ℝᵈ)`, `nemytskiiComponentL2` equals its
`MemLp.toLp` equivalence class. -/
theorem nemytskiiComponentL2_eq_toLp (hd : d = 2 ∨ d = 3)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {w : SobolevH2Vec d N} {m : Fin N}
    (hm : MemLp (fun y ↦ g (sobolevVecEval hd w y) m) 2 volume) :
    nemytskiiComponentL2 hd g w m = hm.toLp (fun y ↦ g (sobolevVecEval hd w y) m) := by
  classical simp only [nemytskiiComponentL2, hm, ↓reduceDIte]

/-- Congruence of `nemytskiiComponentL2` when `g₁` and `g₂` agree on `I` and `sobolevVecEval hd w`
maps into `I`. -/
theorem nemytskiiComponentL2_congr_eqOn (hd : d = 2 ∨ d = 3)
    {I : Set (EuclideanSpace ℝ (Fin N))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : Set.EqOn g₁ g₂ I) {w : SobolevH2Vec d N}
    (hw : ∀ y, sobolevVecEval hd w y ∈ I) (m : Fin N) :
    nemytskiiComponentL2 hd g₁ w m = nemytskiiComponentL2 hd g₂ w m := by
  have hfun : (fun y ↦ g₁ (sobolevVecEval hd w y) m) = fun y ↦ g₂ (sobolevVecEval hd w y) m :=
    funext fun y ↦ congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z m) (h (hw y))
  classical simp only [nemytskiiComponentL2, hfun]

private lemma memLp_and_norm_toLp_le_of_le_mul_sobolevVecEval (hd : d = 2 ∨ d = 3)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous F) (w : SobolevH2Vec d N) {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ y, |F y| ≤ C * ‖sobolevVecEval hd w y‖) :
    ∃ hF : MemLp F 2 volume, ‖hF.toLp F‖ ≤ C * ‖w‖ := by
  have hnn : ∀ y, 0 ≤ C * ‖sobolevVecEval hd w y‖ := fun y ↦
    mul_nonneg hC (norm_nonneg (sobolevVecEval hd w y))
  have hint_sq : Integrable (fun y ↦ ‖F y‖ ^ 2) volume := by
    refine ((integrable_norm_sobolevVecEval_sq hd w).const_mul (C ^ 2)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← mul_pow]
    exact sq_le_sq' (by linarith [abs_nonneg (F y), hnn y]) (hle y)
  have hF : MemLp F 2 volume :=
    (integrable_norm_rpow_iff hcont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hint_sq)
  refine ⟨hF, le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg w))⟩
  calc ‖hF.toLp F‖ ^ 2 = ∫ y, ‖F y‖ ^ 2 := hF.norm_toLp_sq
    _ ≤ ∫ y, C ^ 2 * ‖sobolevVecEval hd w y‖ ^ 2 := by
        refine integral_mono hint_sq
          ((integrable_norm_sobolevVecEval_sq hd w).const_mul (C ^ 2)) fun y ↦ ?_
        rw [Real.norm_eq_abs, ← mul_pow]
        exact sq_le_sq' (by linarith [abs_nonneg (F y), hnn y]) (hle y)
    _ = C ^ 2 * sobolevVecL2Norm w ^ 2 := by
        rw [integral_const_mul, sobolevVecL2Norm_sq_eq_integral_norm_sq hd w]
    _ ≤ (C * ‖w‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [sobolevVecL2Norm_nonneg w, norm_nonneg w])
            (sobolevVecL2Norm_le_norm w))
          (sq_nonneg C)

/-- Continuous representative vanishing at infinity `y ↦ g_m(w(y))` in `C₀(ℝᵈ, ℝ)` whenever
`g` is `C¹` on `targetBallI hd u₀`, vanishes at `0`, and `sobolevVecEval hd w` maps into
`targetBallI hd u₀`. -/
def nemytskiiZeroAtInfty (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {w : SobolevH2Vec d N} (hw : ∀ y, sobolevVecEval hd w y ∈ targetBallI hd u₀)
    (m : Fin N) : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨⟨fun y ↦ g (sobolevVecEval hd w y) m,
      (contDiffOn_component hg m).continuousOn.comp_continuous
        (continuous_sobolevVecEval hd w) hw⟩, by
    have hcont0 : ContinuousAt (fun z ↦ g z m) 0 :=
      ((contDiffOn_component hg m).continuousOn 0 (zero_mem_targetBallI hd u₀)).continuousAt
        (targetBallI_mem_nhds_zero hd u₀)
    simpa only [Function.comp_def, hg0 m] using
      hcont0.tendsto.comp (tendsto_sobolevVecEval_cocompact hd w)⟩

@[simp, grind =] theorem nemytskiiZeroAtInfty_apply (hd : d = 2 ∨ d = 3)
    {u₀ : SobolevH2Vec d N} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {w : SobolevH2Vec d N} (hw : ∀ y, sobolevVecEval hd w y ∈ targetBallI hd u₀)
    (m : Fin N) (y : EuclideanSpace ℝ (Fin d)) :
    nemytskiiZeroAtInfty hd hg hg0 hw m y = g (sobolevVecEval hd w y) m := by rfl

private lemma memLp_and_norm_nemytskii_of_mem_targetBallI (hd : d = 2 ∨ d = 3)
    {u₀ : SobolevH2Vec d N} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {w : SobolevH2Vec d N} (hw : ∀ y, sobolevVecEval hd w y ∈ targetBallI hd u₀)
    (m : Fin N) :
    MemLp (fun y ↦ g (sobolevVecEval hd w y) m) 2 volume ∧
      ‖nemytskiiComponentL2 hd g w m‖ ≤ c1BallVecNorm (targetBallI hd u₀) g * ‖w‖ := by
  have hC : 0 ≤ c1BallVecNorm (targetBallI hd u₀) g :=
    c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
      (uniqueDiffOn_targetBallI hd u₀) hg
  obtain ⟨hF, hnorm⟩ := memLp_and_norm_toLp_le_of_le_mul_sobolevVecEval hd
    (nemytskiiZeroAtInfty hd hg hg0 hw m).continuous w hC fun y ↦
      abs_apply_le_c1BallVecNorm_of_map_zero (isCompact_targetBallI hd u₀)
        (convex_targetBallI hd u₀) (uniqueDiffOn_targetBallI hd u₀)
        (zero_mem_targetBallI hd u₀) hg (hg0 m) (hw y)
  have hF' : MemLp (fun y ↦ g (sobolevVecEval hd w y) m) 2 volume := hF
  have hnorm' : ‖hF'.toLp (fun y ↦ g (sobolevVecEval hd w y) m)‖ ≤
      c1BallVecNorm (targetBallI hd u₀) g * ‖w‖ := hnorm
  rw [← nemytskiiComponentL2_eq_toLp hd hF'] at hnorm'; exact ⟨hF', hnorm'⟩

/-- Square-integrability `MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + v) y) m) 2 volume` for
`v ∈ sobolevClosedBall d N ρ` with `ρ ≤ 1` when `ContDiffOn ℝ 1 g (targetBallI hd u₀)` and
`g(0) = 0`. -/
theorem memLp_comp_sobolevVecEval (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + v) y) m) 2 volume :=
  (memLp_and_norm_nemytskii_of_mem_targetBallI hd hg hg0
    (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m).1

/-- Almost-everywhere agreement of `nemytskiiComponentL2 hd g (u₀ + v) m` with the `C₀(ℝᵈ, ℝ)`
representative `nemytskiiZeroAtInfty` for `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`). -/
theorem zeroAtInfty_comp_sobolevVecEval (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    (nemytskiiComponentL2 hd g (u₀ + v) m : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      nemytskiiZeroAtInfty hd hg hg0 (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m := by
  have hm := memLp_comp_sobolevVecEval hd hg hg0 hρ hv m
  rw [nemytskiiComponentL2_eq_toLp hd hm]; exact hm.coeFn_toLp

/-- Sublinear `L²(ℝᵈ)` Nemytskii growth bound
`‖nemytskiiComponentL2 hd g (u₀ + v) m‖ ≤ c1BallVecNorm (targetBallI hd u₀) g * (‖u₀‖ + 1)`
for `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`). -/
theorem norm_nemytskiiComponentL2_add_le (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖nemytskiiComponentL2 hd g (u₀ + v) m‖ ≤ c1BallVecNorm (targetBallI hd u₀) g * (‖u₀‖ + 1) :=
  (memLp_and_norm_nemytskii_of_mem_targetBallI hd hg hg0
    (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m).2.trans
    (mul_le_mul_of_nonneg_left (norm_add_le_norm_add_one u₀ hρ hv)
      (c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
        (uniqueDiffOn_targetBallI hd u₀) hg))

/-- Sublinear `L²(ℝᵈ)` Nemytskii growth bound
`‖nemytskiiComponentL2 hd g (u₀ + v) m‖ ≤ M * (‖u₀‖ + 1)` when `g ∈ c1BallDM (targetBallI hd u₀) M`
and `g(0) = 0`. -/
theorem norm_nemytskiiComponentL2_add_le_of_mem_c1BallDM (hd : d = 2 ∨ d = 3)
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖nemytskiiComponentL2 hd g (u₀ + v) m‖ ≤ M * (‖u₀‖ + 1) :=
  (norm_nemytskiiComponentL2_add_le hd hg.1 hg0 hρ hv m).trans
    (mul_le_mul_of_nonneg_right hg.2 (by positivity))

/-- `L²(ℝᵈ)` Lipschitz bound on `nemytskiiComponentL2` with respect to the perturbation `v ∈ B_ρ`:
`‖g_m(u₀ + v₁) - g_m(u₀ + v₂)‖_{L²(ℝᵈ)} ≤ c1BallVecNorm (targetBallI hd u₀) g * ‖v₁ - v₂‖`. -/
theorem norm_nemytskiiComponentL2_add_sub_le (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m‖ ≤
      c1BallVecNorm (targetBallI hd u₀) g * ‖v₁ - v₂‖ := by
  have hC := c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
    (uniqueDiffOn_targetBallI hd u₀) hg
  have hw₁ := sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv₁
  have hw₂ := sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv₂
  let ψ : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
    nemytskiiZeroAtInfty hd hg hg0 hw₁ m - nemytskiiZeroAtInfty hd hg hg0 hw₂ m
  obtain ⟨hF, hnorm⟩ := memLp_and_norm_toLp_le_of_le_mul_sobolevVecEval hd
    (F := fun y ↦ ψ y) ψ.continuous (v₁ - v₂) hC fun y ↦ by
      have hsub_eval :
          sobolevVecEval hd (u₀ + v₁) y - sobolevVecEval hd (u₀ + v₂) y =
            sobolevVecEval hd (v₁ - v₂) y := by
        rw [sobolevVecEval_add, sobolevVecEval_add, sobolevVecEval_sub, add_sub_add_left_eq_sub]
      have hψ_val : ψ y =
          g (sobolevVecEval hd (u₀ + v₁) y) m - g (sobolevVecEval hd (u₀ + v₂) y) m := rfl
      rw [hψ_val, ← hsub_eval]
      exact abs_apply_sub_le_c1BallVecNorm (isCompact_targetBallI hd u₀) (convex_targetBallI hd u₀)
        (uniqueDiffOn_targetBallI hd u₀) hg m (hw₁ y) (hw₂ y)
  have hF' : MemLp (ψ : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := hF
  have hnorm' : ‖hF'.toLp (ψ : EuclideanSpace ℝ (Fin d) → ℝ)‖ ≤
      c1BallVecNorm (targetBallI hd u₀) g * ‖v₁ - v₂‖ := hnorm
  have heq : nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m =
      hF'.toLp (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (nemytskiiComponentL2 hd g (u₀ + v₁) m)
        (nemytskiiComponentL2 hd g (u₀ + v₂) m),
      zeroAtInfty_comp_sobolevVecEval hd hg hg0 hρ hv₁ m,
      zeroAtInfty_comp_sobolevVecEval hd hg hg0 hρ hv₂ m, hF'.coeFn_toLp] with y hsub h₁ h₂ hψ
    rw [hsub, Pi.sub_apply, h₁, h₂, hψ]; rfl
  rwa [heq]

/-- `L²(ℝᵈ)` Lipschitz bound `‖g_m(u₀ + v₁) - g_m(u₀ + v₂)‖_{L²(ℝᵈ)} ≤ M * ‖v₁ - v₂‖` when
`g ∈ c1BallDM (targetBallI hd u₀) M` and `g(0) = 0`. -/
theorem norm_nemytskiiComponentL2_add_sub_le_of_mem_c1BallDM (hd : d = 2 ∨ d = 3)
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m‖ ≤
      M * ‖v₁ - v₂‖ :=
  (norm_nemytskiiComponentL2_add_sub_le hd hg.1 hg0 hρ hv₁ hv₂ m).trans
    (mul_le_mul_of_nonneg_right hg.2 (norm_nonneg _))

/-- `L²(ℝᵈ)` stability bound with respect to two nonlinearities `g₁, g₂`:
`‖g_{1,m}(u₀ + v) - g_{2,m}(u₀ + v)‖_{L²(ℝᵈ)}` is at most
`c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * (‖u₀‖ + 1)`. -/
theorem norm_nemytskiiComponentL2_sub_le (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ContDiffOn ℝ 1 g₁ (targetBallI hd u₀)) (hg₂ : ContDiffOn ℝ 1 g₂ (targetBallI hd u₀))
    (hg₁0 : ∀ m : Fin N, g₁ 0 m = 0) (hg₂0 : ∀ m : Fin N, g₂ 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖nemytskiiComponentL2 hd g₁ (u₀ + v) m - nemytskiiComponentL2 hd g₂ (u₀ + v) m‖ ≤
      c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * (‖u₀‖ + 1) := by
  have hg_sub : ContDiffOn ℝ 1 (g₁ - g₂) (targetBallI hd u₀) := hg₁.sub hg₂
  have hg_sub0 : ∀ k : Fin N, (g₁ - g₂) 0 k = 0 := fun k ↦ by simp [hg₁0 k, hg₂0 k]
  have hm₁ := memLp_comp_sobolevVecEval hd hg₁ hg₁0 hρ hv m
  have hm₂ := memLp_comp_sobolevVecEval hd hg₂ hg₂0 hρ hv m
  have hm_sub := memLp_comp_sobolevVecEval hd hg_sub hg_sub0 hρ hv m
  have heq : nemytskiiComponentL2 hd g₁ (u₀ + v) m - nemytskiiComponentL2 hd g₂ (u₀ + v) m =
      nemytskiiComponentL2 hd (g₁ - g₂) (u₀ + v) m := by
    rw [nemytskiiComponentL2_eq_toLp hd hm₁, nemytskiiComponentL2_eq_toLp hd hm₂,
      nemytskiiComponentL2_eq_toLp hd hm_sub]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (hm₁.toLp _) (hm₂.toLp _), hm₁.coeFn_toLp, hm₂.coeFn_toLp,
      hm_sub.coeFn_toLp] with y hsub h₁ h₂ h₃
    rw [hsub, Pi.sub_apply, h₁, h₂, h₃, Pi.sub_apply, PiLp.sub_apply]
  rw [heq]; exact norm_nemytskiiComponentL2_add_le hd hg_sub hg_sub0 hρ hv m

/-- Auxiliary nonlinear operator `t_g : SobolevH2Vec d N → SobolevH2Vec d N` whose `m`-th component
is `[T_m (u_{0,m} + v_m)] · (K_m ⋆ g_m(u₀ + v))` in `SobolevH2 d`. -/
def quadraticAuxMap (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) : SobolevH2Vec d N :=
  WithLp.toLp 2 fun m ↦ sobolevH2Mul hd (T m (u₀ m + v m))
    (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m))

/-- Definitional formula for `quadraticAuxMap`. -/
theorem quadraticAuxMap_def (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) :
    quadraticAuxMap hd T K hK u₀ g v =
      WithLp.toLp 2 fun m ↦ sobolevH2Mul hd (T m (u₀ m + v m))
        (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)) := by rfl

@[simp, grind =] theorem quadraticAuxMap_apply (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    quadraticAuxMap hd T K hK u₀ g v m =
      sobolevH2Mul hd (T m (u₀ m + v m))
        (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)) := by rfl

/-- On `sobolevClosedBall d N ρ` (`ρ ≤ 1`), `quadraticAuxMap` depends solely on the restriction of
`g` to `targetBallI hd u₀`. -/
theorem quadraticAuxMap_congr_eqOn (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : Set.EqOn g₁ g₂ (targetBallI hd u₀)) {ρ : ℝ} (hρ : ρ ≤ 1)
    {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) :
    quadraticAuxMap hd T K hK u₀ g₁ v = quadraticAuxMap hd T K hK u₀ g₂ v := by
  ext m; simp only [quadraticAuxMap_apply]
  rw [nemytskiiComponentL2_congr_eqOn hd h (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m]

private lemma sobolevH2Eval_kernelConvCLM_nemytskii (hd : d = 2 ∨ d = 3)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MemLaplacianL1 K) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {w : SobolevH2Vec d N} (hw : ∀ y, sobolevVecEval hd w y ∈ targetBallI hd u₀)
    (m : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevH2Eval hd (RealFracSobolev.kernelConvCLM hK (nemytskiiComponentL2 hd g w m)) x =
      ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) * g (sobolevVecEval hd w y) m := by
  have hm := (memLp_and_norm_nemytskii_of_mem_targetBallI hd hg hg0 hw m).1
  have hae : (nemytskiiComponentL2 hd g w m : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      nemytskiiZeroAtInfty hd hg hg0 hw m := by
    rw [nemytskiiComponentL2_eq_toLp hd hm]; exact hm.coeFn_toLp
  simpa only [nemytskiiZeroAtInfty_apply] using sobolevH2Eval_kernelConvCLM_apply hd hK hae x

/-- Pointwise everywhere `C₀(ℝᵈ)` formula for `quadraticAuxMap`: for `v ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`), `(t_g v)_m(x) = [T_m(u_{0,m} + v_m)](x) ∫_{ℝᵈ} K_m(x - y) g_m(u₀(y) + v(y)) dy`. -/
theorem sobolevVecEval_quadraticAuxMap_apply (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    sobolevVecEval hd (quadraticAuxMap hd T K hK u₀ g v) x m =
      sobolevH2Eval hd (T m (u₀ m + v m)) x *
        ∫ y : EuclideanSpace ℝ (Fin d), K m (x - y) * g (sobolevVecEval hd (u₀ + v) y) m := by
  rw [sobolevVecEval_apply, quadraticAuxMap_apply, sobolevH2Eval_sobolevH2Mul,
    sobolevH2Eval_kernelConvCLM_nemytskii hd (hK m) hg hg0
      (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m x]

/-- Genuine Lebesgue integrability on `ℝᵈ` of the convolution integrand
`y ↦ K (x - y) * g_m(u₀(y) + v(y))` for `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`), avoiding
Bochner-zero totalization. -/
theorem integrable_kernel_mul_nemytskii (hd : d = 2 ∨ d = 3)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MemLaplacianL1 K) {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (m : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      K (x - y) * g (sobolevVecEval hd (u₀ + v) y) m) volume := by
  let ψ := nemytskiiZeroAtInfty hd hg hg0 (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv) m
  have hC : 0 ≤ c1BallVecNorm (targetBallI hd u₀) g :=
    c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
      (uniqueDiffOn_targetBallI hd u₀) hg
  refine (hK.integrable.comp_sub_left x).mul_bdd
    (c := c1BallVecNorm (targetBallI hd u₀) g * (sobolevConstCe hd * (‖u₀‖ + 1)))
    ψ.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_apply_le_c1BallVecNorm_of_map_zero (isCompact_targetBallI hd u₀)
    (convex_targetBallI hd u₀) (uniqueDiffOn_targetBallI hd u₀)
    (zero_mem_targetBallI hd u₀) hg (hg0 m)
    (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv y)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mem_targetBallI_iff.mp (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hv y)) hC

/-- Solution predicate for the perturbative quadratic integral system `t_g u_p = u_p` in
`SobolevH2Vec d N`, guarded by `L²(ℝᵈ)` membership of each Nemytskii component
`y ↦ g_m(u₀(y) + u_p(y))`. -/
def IsPerturbedIntegralSolution (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u_p : SobolevH2Vec d N) : Prop :=
  (∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + u_p) y) m) 2 volume) ∧
    quadraticAuxMap hd T K hK u₀ g u_p = u_p

/-- Definitional formula for `IsPerturbedIntegralSolution`. -/
theorem isPerturbedIntegralSolution_def (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u_p : SobolevH2Vec d N) :
    IsPerturbedIntegralSolution hd T K hK u₀ g u_p =
      ((∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + u_p) y) m) 2 volume) ∧
        quadraticAuxMap hd T K hK u₀ g u_p = u_p) := by rfl

@[simp, grind =] theorem isPerturbedIntegralSolution_iff {hd : d = 2 ∨ d = 3}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {hK : ∀ m, MemLaplacianL1 (K m)} {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {u_p : SobolevH2Vec d N} :
    IsPerturbedIntegralSolution hd T K hK u₀ g u_p ↔
      (∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + u_p) y) m) 2 volume) ∧
        quadraticAuxMap hd T K hK u₀ g u_p = u_p := by rfl

/-- Under `IsPerturbedIntegralSolution`, each Nemytskii component `y ↦ g_m(u₀(y) + u_p(y))`
belongs to `L²(ℝᵈ)`. -/
theorem IsPerturbedIntegralSolution.memLp {hd : d = 2 ∨ d = 3}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {hK : ∀ m, MemLaplacianL1 (K m)} {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {u_p : SobolevH2Vec d N}
    (h : IsPerturbedIntegralSolution hd T K hK u₀ g u_p) (m : Fin N) :
    MemLp (fun y ↦ g (sobolevVecEval hd (u₀ + u_p) y) m) 2 volume := h.1 m

/-- Under `IsPerturbedIntegralSolution`, `u_p` is a fixed point `t_g u_p = u_p` of
`quadraticAuxMap`. -/
theorem IsPerturbedIntegralSolution.fixedPt {hd : d = 2 ∨ d = 3}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {hK : ∀ m, MemLaplacianL1 (K m)} {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {u_p : SobolevH2Vec d N}
    (h : IsPerturbedIntegralSolution hd T K hK u₀ g u_p) :
    quadraticAuxMap hd T K hK u₀ g u_p = u_p := h.2

/-- On `sobolevClosedBall d N ρ` (`ρ ≤ 1`), `IsPerturbedIntegralSolution` is equivalent to the
pointwise everywhere perturbative integral equation on `ℝᵈ`. -/
theorem isPerturbedIntegralSolution_iff_pointwise (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {u_p : SobolevH2Vec d N} (hup : u_p ∈ sobolevClosedBall d N ρ) :
    IsPerturbedIntegralSolution hd T K hK u₀ g u_p ↔
      ∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        sobolevVecEval hd u_p x m = sobolevH2Eval hd (T m (u₀ m + u_p m)) x *
          ∫ y : EuclideanSpace ℝ (Fin d),
            K m (x - y) * g (sobolevVecEval hd (u₀ + u_p) y) m := by
  rw [isPerturbedIntegralSolution_iff,
    and_iff_right (memLp_comp_sobolevVecEval hd hg hg0 hρ hup),
    ← (sobolevVecEval_injective hd).eq_iff]
  refine ⟨fun heq m x ↦ by
    rw [← heq, sobolevVecEval_quadraticAuxMap_apply hd T K hK u₀ hg hg0 hρ hup x m], fun hpt ↦ ?_⟩
  ext x m; rw [sobolevVecEval_quadraticAuxMap_apply hd T K hK u₀ hg hg0 hρ hup x m, hpt m x]

/-- Solution predicate for the full quadratic integral system
`u_m = u_{0,m} + [T_m u_m] · (K_m ⋆ g_m(u))` in `SobolevH2Vec d N`, guarded by `L²(ℝᵈ)`
membership of each Nemytskii component `y ↦ g_m(u(y))`. -/
def IsQuadraticIntegralSolution (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : SobolevH2Vec d N) : Prop :=
  ∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd u y) m) 2 volume ∧
    u m = u₀ m + sobolevH2Mul hd (T m (u m))
      (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g u m))

/-- Definitional formula for `IsQuadraticIntegralSolution`. -/
theorem isQuadraticIntegralSolution_def (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : SobolevH2Vec d N) :
    IsQuadraticIntegralSolution hd T K hK u₀ g u =
      (∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd u y) m) 2 volume ∧
        u m = u₀ m + sobolevH2Mul hd (T m (u m))
          (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g u m))) := by rfl

@[simp, grind =] theorem isQuadraticIntegralSolution_iff {hd : d = 2 ∨ d = 3}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {hK : ∀ m, MemLaplacianL1 (K m)} {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {u : SobolevH2Vec d N} :
    IsQuadraticIntegralSolution hd T K hK u₀ g u ↔
      ∀ m : Fin N, MemLp (fun y ↦ g (sobolevVecEval hd u y) m) 2 volume ∧
        u m = u₀ m + sobolevH2Mul hd (T m (u m))
          (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g u m)) := by rfl

/-- Exact equivalence between the full quadratic integral system for `u₀ + u_p` and the
perturbative system `IsPerturbedIntegralSolution` for `u_p`. -/
theorem isQuadraticIntegralSolution_add_iff_isPerturbedIntegralSolution (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u_p : SobolevH2Vec d N) :
    IsQuadraticIntegralSolution hd T K hK u₀ g (u₀ + u_p) ↔
      IsPerturbedIntegralSolution hd T K hK u₀ g u_p := by
  rw [isQuadraticIntegralSolution_iff, isPerturbedIntegralSolution_iff]
  refine ⟨fun h ↦ ⟨fun m ↦ (h m).1, PiLp.ext fun m ↦ ?_⟩, fun ⟨hmem, hfp⟩ m ↦ ⟨hmem m, ?_⟩⟩
  · have hm := (h m).2; rw [PiLp.add_apply, add_right_inj] at hm; rw [quadraticAuxMap_apply, ← hm]
  · rw [PiLp.add_apply, add_right_inj, ← quadraticAuxMap_apply, hfp]

/-- Whenever `sobolevVecEval hd u` maps into `targetBallI hd u₀`, `IsQuadraticIntegralSolution` is
equivalent to the pointwise everywhere quadratic integral equation on `ℝᵈ`. -/
theorem isQuadraticIntegralSolution_iff_pointwise_of_mem_targetBallI (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {u : SobolevH2Vec d N} (hu : ∀ y, sobolevVecEval hd u y ∈ targetBallI hd u₀) :
    IsQuadraticIntegralSolution hd T K hK u₀ g u ↔
      ∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        sobolevVecEval hd u x m = sobolevVecEval hd u₀ x m +
          sobolevH2Eval hd (T m (u m)) x *
            ∫ y : EuclideanSpace ℝ (Fin d), K m (x - y) * g (sobolevVecEval hd u y) m := by
  rw [isQuadraticIntegralSolution_iff]
  refine ⟨fun h m x ↦ ?_, fun h m ↦
    ⟨(memLp_and_norm_nemytskii_of_mem_targetBallI hd hg hg0 hu m).1, ?_⟩⟩
  · simpa only [sobolevVecEval_apply, sobolevH2Eval_add, FunLike.coe_add, Pi.add_apply,
      sobolevH2Eval_sobolevH2Mul, sobolevH2Eval_kernelConvCLM_nemytskii hd (hK m) hg hg0 hu m x]
      using congrArg (fun ϕ : SobolevH2 d ↦ sobolevH2Eval hd ϕ x) (h m).2
  · apply sobolevH2Eval_injective hd; ext x
    simpa only [sobolevVecEval_apply, sobolevH2Eval_add, FunLike.coe_add, Pi.add_apply,
      sobolevH2Eval_sobolevH2Mul, sobolevH2Eval_kernelConvCLM_nemytskii hd (hK m) hg hg0 hu m x]
      using h m x

/-- For any `u = u₀ + u_p` with `u_p ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`),
`IsQuadraticIntegralSolution hd T K hK u₀ g (u₀ + u_p)` is equivalent to the pointwise everywhere
quadratic integral equation on `ℝᵈ`. -/
theorem isQuadraticIntegralSolution_add_iff_pointwise (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 1 g (targetBallI hd u₀)) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {u_p : SobolevH2Vec d N} (hup : u_p ∈ sobolevClosedBall d N ρ) :
    IsQuadraticIntegralSolution hd T K hK u₀ g (u₀ + u_p) ↔
      ∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        sobolevVecEval hd (u₀ + u_p) x m = sobolevVecEval hd u₀ x m +
          sobolevH2Eval hd (T m ((u₀ + u_p) m)) x *
            ∫ y : EuclideanSpace ℝ (Fin d),
              K m (x - y) * g (sobolevVecEval hd (u₀ + u_p) y) m :=
  isQuadraticIntegralSolution_iff_pointwise_of_mem_targetBallI hd T K hK u₀ hg hg0
    (sobolevVecEval_add_mem_targetBallI hd u₀ hρ hup)

/-- Every solution `u` of `IsQuadraticIntegralSolution hd T K hK u₀ g u` is nontrivial (`u ≠ 0`)
whenever `u₀` has a nonzero component, because `T_m 0 = 0` by linearity. -/
theorem IsQuadraticIntegralSolution.ne_zero {hd : d = 2 ∨ d = 3}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {hK : ∀ m, MemLaplacianL1 (K m)} {u₀ : SobolevH2Vec d N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {u : SobolevH2Vec d N}
    (hu : IsQuadraticIntegralSolution hd T K hK u₀ g u) (hu₀ : ∃ m : Fin N, u₀ m ≠ 0) :
    u ≠ 0 := by
  obtain ⟨m, hm⟩ := hu₀; intro hu_zero; have heq := (hu m).2
  rw [hu_zero, PiLp.zero_apply, map_zero, sobolevH2Mul_zero_left, add_zero] at heq
  exact hm heq.symm

/-- Contraction constant `σ = 2 c_a Q M (‖u₀‖_{H²(ℝᵈ, ℝᴺ)} + 1)`. -/
def contractionSigma (hd : d = 2 ∨ d = 3) (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH2Vec d N) (M : ℝ) : ℝ :=
  2 * sobolevConstCa hd * kernelOperatorConstQ T K * M * (‖u₀‖ + 1)

/-- Definitional formula for `contractionSigma`. -/
theorem contractionSigma_def (hd : d = 2 ∨ d = 3) (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : SobolevH2Vec d N) (M : ℝ) :
    contractionSigma hd T K u₀ M =
      2 * sobolevConstCa hd * kernelOperatorConstQ T K * M * (‖u₀‖ + 1) := by rfl

/-- Strict positivity `0 < contractionSigma hd T K u₀ M` for `0 < M` and admissible `K, u₀, T`. -/
theorem contractionSigma_pos (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ} (hM : 0 < M) (hT : IsAdmissibleKernelOperator K u₀ T) :
    0 < contractionSigma hd T K u₀ M := by
  rw [contractionSigma_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two (sobolevConstCa_pos hd))
    hT.kernelOperatorConstQ_pos) hM) (by linarith [norm_nonneg u₀])

/-- Strict contractivity bound `contractionSigma hd T K u₀ M < 1` whenever `0 < M`, `ρ ≤ 1`,
`IsAdmissibleKernelOperator K u₀ T`, and `c_a M (‖u₀‖ + 1)² Q ≤ ρ / 2`. -/
theorem contractionSigma_lt_one_of_le_half_rho (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T) (hM : 0 < M) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    contractionSigma hd T K u₀ M < 1 := by
  have hlt := mul_lt_mul_of_pos_left hT.one_lt_norm_u0_add_one (contractionSigma_pos hd hM hT)
  have hid : contractionSigma hd T K u₀ M * (‖u₀‖ + 1) =
      2 * (sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K) := by
    rw [contractionSigma_def]; ring
  linarith

end NemytskiiAndIntegralSystems

end Papers.arxiv_2506_15069
