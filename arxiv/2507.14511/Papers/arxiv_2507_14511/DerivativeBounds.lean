module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import Papers.arxiv_2507_14511.EpigraphDistance
public import Papers.arxiv_2507_14511.SchwarzEstimates

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Vertical and Full Gradient Bounds on Lipschitz Strict Epigraphs

This module formalizes Parts I and II of the proof of the main theorem in Markovi\'c
(`arXiv:2507.14511v1`): for a bounded real-valued harmonic function $U$ on the strict epigraph
$E_\Psi \subseteq \mathbb{R}^{n+1}$ of an $L$-Lipschitz function $\Psi : \mathbb{R}^n \to
\mathbb{R}$, a uniform vertical $\alpha$-H\"older condition ($\alpha \in (0, 1)$) with constant
$C$ implies quantitative boundary-distance derivative bounds
\[
  \left|\frac{\partial U}{\partial x_{n+1}}(x)\right|
    \le C_1\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1},
  \qquad
  \|\nabla U(x)\|
    \le C_2\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}
\]
for every $x \in E_\Psi$, where $C_1 = \mathrm{partOneConst}\ n \cdot C$ and
$C_2 = \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C$ depend linearly on $C$ and are independent
of $U$ and its uniform supremum bound $M$.

## Main declarations

* `Papers.arxiv_2507_14511.partOneConst`, `Papers.arxiv_2507_14511.partOneConst_def`,
  `Papers.arxiv_2507_14511.partOneConst_pos`, `Papers.arxiv_2507_14511.partOneConst_nonneg`,
  `Papers.arxiv_2507_14511.partOneConst_le_add`,
  `Papers.arxiv_2507_14511.partOneConst_le`: the Part I proportionality constant $2 / \gamma_n$
  (independent of $L$, $\alpha$, $U$, $M$, and $C$) with positivity and linear upper bounds
  $8 K_{n+1} + 4$ and $12 K_{n+1}$.
* `Papers.arxiv_2507_14511.partOne_finiteness_bound`: uniform finiteness estimate for the
  weighted vertical derivative of the vertically shifted function
  $U_\lambda(x) = U(x + \lambda \mathbf{e}_{n+1})$ ($\lambda > 0$).
* `Papers.arxiv_2507_14511.partOne_shifted_vertical_deriv_bound`,
  `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound`,
  `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound_of_bddAbove`: Part I vertical partial
  derivative bounds for $U_\lambda$ and $U$ ($M$-bounded and `BddAbove` forms).
* `Papers.arxiv_2507_14511.partTwoConst`, `Papers.arxiv_2507_14511.partTwoConst_def`,
  `Papers.arxiv_2507_14511.partTwoConst_pos`,
  `Papers.arxiv_2507_14511.partTwoConst_nonneg`: the Part II proportionality constant
  $4 K_{n+1}\, C_{1,n} / ((1 - \alpha)\cos(\arctan L)^{2-\alpha})$.
* `Papers.arxiv_2507_14511.partTwo_mixed_second_deriv_bound`,
  `Papers.arxiv_2507_14511.partTwo_directional_deriv_diff_bound`,
  `Papers.arxiv_2507_14511.partTwo_directional_deriv_bound`: mixed second-derivative estimate,
  vertical integral difference bound, and unit-directional derivative estimate.
* `Papers.arxiv_2507_14511.partTwo_fderiv_bound`,
  `Papers.arxiv_2507_14511.partTwo_gradient_bound`,
  `Papers.arxiv_2507_14511.partTwo_fderiv_bound_of_bddAbove`,
  `Papers.arxiv_2507_14511.partTwo_gradient_bound_of_bddAbove`: Part II Fr\'echet-derivative
  and gradient bounds ($M$-bounded and `BddAbove` forms).
* `Papers.arxiv_2507_14511.derivative_bounds_of_harmonic_vertical_holder`,
  `Papers.arxiv_2507_14511.derivative_bounds_of_harmonic_vertical_holder_of_bddAbove`,
  `Papers.arxiv_2507_14511.exists_partOne_vertical_deriv_bound`,
  `Papers.arxiv_2507_14511.exists_derivative_bounds_of_harmonic_vertical_holder`: bundled
  concrete-constant derivative bounds and existential forms exhibiting linear dependence on $C$ with
  universal constants independent of $U$ and $C$.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):

* Section 1, Theorem 1.1 (`\label{TH.MAIN}`, derivative bounds and linear dependence on $C$):
  `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound`,
  `Papers.arxiv_2507_14511.partTwo_gradient_bound`,
  `Papers.arxiv_2507_14511.derivative_bounds_of_harmonic_vertical_holder`,
  `Papers.arxiv_2507_14511.exists_partOne_vertical_deriv_bound`, and
  `Papers.arxiv_2507_14511.exists_derivative_bounds_of_harmonic_vertical_holder`.
* Section 2, Proof of Theorem 1.1, Part I (lines 258--395):
  `Papers.arxiv_2507_14511.partOneConst`,
  `Papers.arxiv_2507_14511.partOne_finiteness_bound`,
  `Papers.arxiv_2507_14511.partOne_shifted_vertical_deriv_bound`,
  `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound`, and
  `Papers.arxiv_2507_14511.partOne_vertical_deriv_bound_of_bddAbove`.
* Section 2, Proof of Theorem 1.1, Part II (lines 396--460):
  `Papers.arxiv_2507_14511.partTwoConst`,
  `Papers.arxiv_2507_14511.partTwo_mixed_second_deriv_bound`,
  `Papers.arxiv_2507_14511.partTwo_directional_deriv_diff_bound`,
  `Papers.arxiv_2507_14511.partTwo_directional_deriv_bound`,
  `Papers.arxiv_2507_14511.partTwo_fderiv_bound`,
  `Papers.arxiv_2507_14511.partTwo_gradient_bound`,
  `Papers.arxiv_2507_14511.partTwo_fderiv_bound_of_bddAbove`, and
  `Papers.arxiv_2507_14511.partTwo_gradient_bound_of_bddAbove`.

## Formalization Notes

In `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`, Section 2, Proof of Theorem 1.1, Part I,
lines 374--381), the unique root $\gamma \in (0, 1)$ of $2\gamma K_{n+1} / (1 - \gamma)^2 = 1/2$
satisfies $7 K_{n+1} < 2 / \gamma$ for all $n \ge 0$ (witnessed in
`Papers.arxiv_2507_14511.SchwarzEstimates`), so the claimed bound $2/\gamma \le 7 K_{n+1}$ does
not hold. We define `partOneConst n := 2 / partOneGamma n`, which satisfies the valid linear
upper bounds `partOneConst n ≤ 8 * harmonicSchwarzConst (n + 1) + 4 ≤ 12 * harmonicSchwarzConst
(n + 1)`.
-/

public section

namespace Papers.arxiv_2507_14511

open Filter MeasureTheory Metric Real Set InnerProductSpace
open scoped Gradient Interval NNReal Topology

/-! ### 1. Part I Proportionality Constant -/

section PartOneConstant

/-- The Part I proportionality constant $2 / \gamma_n$, where $\gamma_n = \mathrm{partOneGamma}\ n$
is the unique root in $(0, 1)$ of $2\gamma K_{n+1} / (1 - \gamma)^2 = 1/2$. -/
noncomputable def partOneConst (n : ℕ) : ℝ :=
  2 / partOneGamma n

/-- Defining formula for `partOneConst`. -/
theorem partOneConst_def (n : ℕ) : partOneConst n = 2 / partOneGamma n := by
  rw [partOneConst]

/-- Positivity of `partOneConst n`. -/
theorem partOneConst_pos (n : ℕ) : 0 < partOneConst n := by
  rw [partOneConst_def]
  exact div_pos two_pos (partOneGamma_pos n)

/-- Nonnegativity of `partOneConst n`. -/
theorem partOneConst_nonneg (n : ℕ) : 0 ≤ partOneConst n :=
  (partOneConst_pos n).le

/-- Sharp additive-linear upper bound `partOneConst n ≤ 8 * K_{n+1} + 4`. -/
theorem partOneConst_le_add (n : ℕ) :
    partOneConst n ≤ 8 * harmonicSchwarzConst (n + 1) + 4 := by
  rw [partOneConst_def]
  exact two_div_partOneGamma_le_add n

/-- Linear upper bound `partOneConst n ≤ 12 * K_{n+1}` for all `n : ℕ`. -/
theorem partOneConst_le (n : ℕ) :
    partOneConst n ≤ 12 * harmonicSchwarzConst (n + 1) := by
  rw [partOneConst_def]
  exact two_div_partOneGamma_le n

end PartOneConstant

/-! ### 2. Part I: Vertical Partial Derivative Estimate -/

section PartOneVerticalBound

private lemma nonneg_of_vertical_holder {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C α : ℝ}
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    0 ≤ C := by
  have h0 := hvert 0 (Ψ 0 + 1) (Ψ 0 + 2) (by linarith) (by linarith)
  have hdiff : |(Ψ 0 + 1) - (Ψ 0 + 2)| = 1 := by norm_num
  rw [hdiff, Real.one_rpow, mul_one] at h0
  exact (abs_nonneg _).trans h0

/-- **Part I finiteness estimate**: for a bounded harmonic function $U$ on the strict epigraph of
an $L$-Lipschitz function $\Psi$ and any positive shift $\lambda > 0$, the weighted vertical
derivative $d(x, \partial E_\Psi)^{1-\alpha} |D U(x_\lambda)(\mathbf{e}_{n+1})|$ is uniformly
bounded on $E_\Psi$ by $\max\{1, \lambda^{-1}\} K_{n+1} M / \cos(\arctan L)$. -/
theorem partOne_finiteness_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 - α) *
        |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
      max 1 lam⁻¹ * (harmonicSchwarzConst (n + 1) * M / Real.cos (Real.arctan (L : ℝ))) := by
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  let Rlam : ℝ := Metric.infDist (verticalShift n x lam) (frontier (strictEpigraph Ψ))
  have hR_pos : 0 < R := infDist_frontier_strictEpigraph_pos hΨ.continuous hx
  have hxlam_mem : verticalShift n x lam ∈ strictEpigraph Ψ :=
    verticalShift_mem_strictEpigraph hx hlam.le
  have hRlam_pos : 0 < Rlam := infDist_frontier_strictEpigraph_pos hΨ.continuous hxlam_mem
  have hM0 : 0 ≤ M := (abs_nonneg (U x)).trans (hbound x hx)
  have hK0 : 0 ≤ harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_nonneg (n + 1)
  have hcos_pos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have hQ0 : 0 ≤ harmonicSchwarzConst (n + 1) * M / Real.cos (Real.arctan (L : ℝ)) := by
    positivity
  have hderiv :
      |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
        harmonicSchwarzConst (n + 1) * M / Rlam :=
    harmonic_directional_deriv_distance_bound_unit_of_le
      (isOpen_strictEpigraph hΨ.continuous) hU hbound hxlam_mem (norm_verticalUnitVec n)
  have hdist : (R + lam) * Real.cos (Real.arctan (L : ℝ)) ≤ Rlam := by
    have hcos := cos_arctan_mul_le_infDist_frontier_verticalShift hΨ hx hlam.le
    simpa only [add_mul] using hcos
  have hRadd_pos : 0 < R + lam := add_pos hR_pos hlam
  have hRlam_le :
      harmonicSchwarzConst (n + 1) * M / Rlam ≤
        harmonicSchwarzConst (n + 1) * M / ((R + lam) * Real.cos (Real.arctan (L : ℝ))) :=
    div_le_div_of_nonneg_left (mul_nonneg hK0 hM0)
      (mul_pos hRadd_pos hcos_pos) hdist
  have hratio : R ^ (1 - α) / (R + lam) ≤ max 1 lam⁻¹ := by
    by_cases hR1 : R < 1
    · have hrpow : R ^ (1 - α) ≤ 1 :=
        Real.rpow_le_one hR_pos.le hR1.le (sub_nonneg.mpr hα₁.le)
      have hdiv1 : R ^ (1 - α) / (R + lam) ≤ 1 / (R + lam) :=
        div_le_div_of_nonneg_right hrpow hRadd_pos.le
      have hdiv2 : 1 / (R + lam) ≤ lam⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hlam (by linarith)
      exact hdiv1.trans (hdiv2.trans (le_max_right 1 lam⁻¹))
    · have hR1' : 1 ≤ R := not_lt.mp hR1
      have hrpow : R ^ (1 - α) ≤ R := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hR1' (by linarith : 1 - α ≤ 1)
      have hdiv1 : R ^ (1 - α) / (R + lam) ≤ R / (R + lam) :=
        div_le_div_of_nonneg_right hrpow hRadd_pos.le
      have hdiv2 : R / (R + lam) ≤ 1 :=
        (div_le_one hRadd_pos).mpr (by linarith)
      exact hdiv1.trans (hdiv2.trans (le_max_left 1 lam⁻¹))
  have hRα0 : 0 ≤ R ^ (1 - α) := Real.rpow_nonneg hR_pos.le (1 - α)
  calc
    R ^ (1 - α) * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|
        ≤ R ^ (1 - α) * (harmonicSchwarzConst (n + 1) * M / Rlam) :=
          mul_le_mul_of_nonneg_left hderiv hRα0
    _ ≤ R ^ (1 - α) *
          (harmonicSchwarzConst (n + 1) * M / ((R + lam) * Real.cos (Real.arctan (L : ℝ)))) :=
          mul_le_mul_of_nonneg_left hRlam_le hRα0
    _ = (R ^ (1 - α) / (R + lam)) *
          (harmonicSchwarzConst (n + 1) * M / Real.cos (Real.arctan (L : ℝ))) := by
          rw [← div_div]
          ring
    _ ≤ max 1 lam⁻¹ * (harmonicSchwarzConst (n + 1) * M / Real.cos (Real.arctan (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hratio hQ0

private lemma partOne_second_deriv_ball_bound {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {α lam A : ℝ} (hA0 : 0 ≤ A) (hα₁ : α < 1)
    (hA_bound : ∀ z ∈ strictEpigraph Ψ,
      Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α) *
        |fderiv ℝ U (verticalShift n z lam) (verticalUnitVec n)| ≤ A)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    (hUlam : HarmonicOnNhd (fun y ↦ U (verticalShift n y lam)) (strictEpigraph Ψ))
    {t : ℝ}
    (ht : t ∈ Ioo (epigraphLast n x - partOneGamma n *
        Metric.infDist x (frontier (strictEpigraph Ψ))) (epigraphLast n x)) :
    |iteratedDeriv 2
        (fun τ ↦ U (verticalShift n (epigraphPoint n (epigraphProj n x) τ) lam)) t| ≤
      harmonicSchwarzConst (n + 1) *
        (A * ((1 - partOneGamma n) / 2 *
          Metric.infDist x (frontier (strictEpigraph Ψ))) ^ (α - 1)) /
        ((1 - partOneGamma n) / 2 *
          Metric.infDist x (frontier (strictEpigraph Ψ))) := by
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  let γ : ℝ := partOneGamma n
  let x' : EuclideanSpace ℝ (Fin n) := epigraphProj n x
  let Ulam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ U (verticalShift n y lam)
  let y : EuclideanSpace ℝ (Fin (n + 1)) := epigraphPoint n x' t
  have hR_pos : 0 < R := infDist_frontier_strictEpigraph_pos hΨ hx
  have hγ_pos : 0 < γ := partOneGamma_pos n
  have hγ_lt : γ < 1 := partOneGamma_lt_one n
  have hy_ball_gamma : y ∈ Metric.ball x (γ * R) := by
    refine epigraphPoint_mem_ball_of_abs_sub_lt ?_
    have ht1 : epigraphLast n x - γ * R < t := ht.1
    have ht2 : t < epigraphLast n x := ht.2
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hy_mem : y ∈ strictEpigraph Ψ :=
    ball_infDist_frontier_strictEpigraph_subset hΨ hx
      ((Metric.ball_subset_ball (by nlinarith)) hy_ball_gamma)
  let r : ℝ := (1 - γ) / 2 * R
  have hr_pos : 0 < r := mul_pos (by linarith) hR_pos
  have hball_outer : Metric.ball x ((1 + γ) / 2 * R) ⊆ strictEpigraph Ψ :=
    (Metric.ball_subset_ball (by nlinarith)).trans
      (ball_infDist_frontier_strictEpigraph_subset hΨ hx)
  have hball_sub : Metric.ball y r ⊆ Metric.ball x ((1 + γ) / 2 * R) := by
    intro z hz
    rw [Metric.mem_ball] at hz hy_ball_gamma ⊢
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < r + γ * R := add_lt_add hz hy_ball_gamma
      _ = (1 + γ) / 2 * R := by dsimp [r]; ring
  have hball_bound :
      ∀ z ∈ Metric.ball y r,
        |fderiv ℝ Ulam z (verticalUnitVec n)| ≤ A * r ^ (α - 1) := by
    intro z hz
    have hz_outer : z ∈ Metric.ball x ((1 + γ) / 2 * R) := hball_sub hz
    have hz_mem : z ∈ strictEpigraph Ψ := hball_outer hz_outer
    have hz_dist_tri : R ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) + dist x z :=
      Metric.infDist_le_infDist_add_dist
    have hxz_lt : dist x z < (1 + γ) / 2 * R := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz_outer
    have hr_le_infDist : r ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) := by
      dsimp [r]
      linarith
    have hinfDist_pos : 0 < Metric.infDist z (frontier (strictEpigraph Ψ)) :=
      hr_pos.trans_le hr_le_infDist
    have hz_A := hA_bound z hz_mem
    rw [← fderiv_comp_verticalShift_fst U z lam] at hz_A
    have hrpow_pos : 0 < Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
      Real.rpow_pos_of_pos hinfDist_pos (α - 1)
    have hmul_back :
        |fderiv ℝ Ulam z (verticalUnitVec n)| ≤
          A * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hz_A hrpow_pos.le
      have hinv :
          Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) *
            Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α) = 1 := by
        rw [← Real.rpow_add hinfDist_pos]
        have hexp : α - 1 + (1 - α) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      calc
        |fderiv ℝ Ulam z (verticalUnitVec n)|
            = (Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) *
                Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α)) *
                |fderiv ℝ Ulam z (verticalUnitVec n)| := by rw [hinv, one_mul]
        _ = Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) *
              (Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α) *
                |fderiv ℝ Ulam z (verticalUnitVec n)|) := by ring
        _ ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) * A := h1
        _ = A * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) := by ring
    have hrpow_mono :
        Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) ≤ r ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hr_le_infDist (by linarith)
    exact hmul_back.trans (mul_le_mul_of_nonneg_left hrpow_mono hA0)
  have hv_harm :
      HarmonicOnNhd (fun z ↦ fderiv ℝ Ulam z (verticalUnitVec n)) (Metric.ball y r) :=
    (hUlam.fderiv_apply (verticalUnitVec n)).mono (hball_sub.trans hball_outer)
  rw [show (fun τ ↦ U (verticalShift n (epigraphPoint n x' τ) lam)) =
      fun τ ↦ Ulam (epigraphPoint n x' τ) from rfl,
    iteratedDeriv_two_comp_epigraphPoint (hUlam y hy_mem)]
  have hball_est := hv_harm.abs_fderiv_le_of_ball hr_pos hball_bound (verticalUnitVec n)
  simpa only [finrank_euclideanSpace_fin, norm_verticalUnitVec, mul_one] using hball_est

private lemma partOne_shifted_pointwise_step {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {C α : ℝ} (hC : 0 ≤ C) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {lam : ℝ} (hlam : 0 < lam)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA_bound : ∀ z ∈ strictEpigraph Ψ,
      Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α) *
        |fderiv ℝ U (verticalShift n z lam) (verticalUnitVec n)| ≤ A)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 - α) *
        |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
      C / partOneGamma n + (1 / 2 : ℝ) * A := by
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  let γ : ℝ := partOneGamma n
  let x' : EuclideanSpace ℝ (Fin n) := epigraphProj n x
  let xN : ℝ := epigraphLast n x
  let s : ℝ := xN - γ * R
  let Ulam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ U (verticalShift n y lam)
  let g : ℝ → ℝ := fun τ ↦ Ulam (epigraphPoint n x' τ)
  have hR_pos : 0 < R := infDist_frontier_strictEpigraph_pos hΨ hx
  have hγ_pos : 0 < γ := partOneGamma_pos n
  have hγ_lt : γ < 1 := partOneGamma_lt_one n
  have hs_lt : s < xN := by dsimp [s]; nlinarith
  have huIcc_eq : uIcc xN s = Icc s xN := uIcc_of_ge hs_lt.le
  have huIoo_eq : uIoo xN s = Ioo s xN := uIoo_of_ge hs_lt.le
  have hIcc_mem : ∀ τ ∈ uIcc xN s, epigraphPoint n x' τ ∈ strictEpigraph Ψ := by
    intro τ hτ
    rw [huIcc_eq] at hτ
    have habs : |τ - xN| < R := by
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · have hs1 : xN - R < s := by dsimp [s]; nlinarith
        linarith [hτ.1]
      · linarith [hτ.2]
    exact epigraphPoint_mem_strictEpigraph_of_abs_sub_lt hΨ hx habs
  have hUlam : HarmonicOnNhd Ulam (strictEpigraph Ψ) :=
    harmonicOnNhd_verticalShift_of_mem_strictEpigraph hU hlam.le
  have hg_cd : ContDiffOn ℝ ((1 : ℕ) + 1) g (uIcc xN s) := by
    refine contDiffOn_harmonic_comp_epigraphPoint hUlam ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hIcc_mem τ hτ
  obtain ⟨t, ht_uIoo, ht_tay⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := s) (x₀ := xN) (n := 1)
      hs_lt.ne' hg_cd
  have ht_Ioo : t ∈ Ioo s xN := huIoo_eq ▸ ht_uIoo
  have hUlam_x : fderiv ℝ Ulam x = fderiv ℝ U (verticalShift n x lam) :=
    fderiv_comp_verticalShift_fst U x lam
  have hdiff_x : DifferentiableAt ℝ Ulam (epigraphPoint n x' xN) := by
    rw [epigraphPoint_epigraphProj_epigraphLast]
    exact (hUlam x hx).1.differentiableAt two_ne_zero
  have hg_deriv :
      iteratedDerivWithin 1 g (uIcc xN s) xN =
        fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n) := by
    have hhas : HasDerivWithinAt g (fderiv ℝ Ulam (epigraphPoint n x' xN) (verticalUnitVec n))
        (uIcc xN s) xN :=
      (hasDerivAt_comp_epigraphPoint hdiff_x).hasDerivWithinAt
    have huniq : UniqueDiffWithinAt ℝ (uIcc xN s) xN := by
      rw [huIcc_eq]
      exact (uniqueDiffOn_Icc hs_lt) xN (right_mem_Icc.mpr hs_lt.le)
    rw [iteratedDerivWithin_one, hhas.derivWithin huniq, epigraphPoint_epigraphProj_epigraphLast,
      hUlam_x]
  have ht_eq :
      γ * R * fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n) =
        (g xN - g s) + iteratedDeriv 2 g t * (γ * R) ^ 2 / 2 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hg_deriv] at ht_tay
    have hsxN : s - xN = -(γ * R) := by dsimp [s]; ring
    rw [hsxN, neg_sq] at ht_tay
    norm_num [Nat.factorial] at ht_tay
    linarith
  have hdiff_gs : |g xN - g s| ≤ C * R ^ α := by
    have hs_mem : epigraphPoint n x' s ∈ strictEpigraph Ψ :=
      hIcc_mem s (huIcc_eq ▸ left_mem_Icc.mpr hs_lt.le)
    have hxN_gt : Ψ x' < xN + lam := by
      have hx' : Ψ x' < xN := (mem_strictEpigraph_iff Ψ x).mp hx
      linarith
    have hs_gt : Ψ x' < s + lam := by
      have hs' : Ψ x' < s := (epigraphPoint_mem_strictEpigraph_iff Ψ x' s).mp hs_mem
      linarith
    have hg_xN : g xN = U (epigraphPoint n x' (xN + lam)) := by
      dsimp [g, Ulam, x', xN]
      rw [epigraphPoint_epigraphProj_epigraphLast, ← verticalShift_epigraphPoint,
        epigraphPoint_epigraphProj_epigraphLast]
    have hg_s : g s = U (epigraphPoint n x' (s + lam)) := by
      dsimp [g, Ulam]
      rw [verticalShift_epigraphPoint]
    have h1 := hvert x' (xN + lam) (s + lam) hxN_gt hs_gt
    have habs_diff : |(xN + lam) - (s + lam)| = γ * R := by
      have hsub : (xN + lam) - (s + lam) = γ * R := by dsimp [s]; ring
      rw [hsub, abs_of_pos (mul_pos hγ_pos hR_pos)]
    rw [← hg_xN, ← hg_s, habs_diff] at h1
    have hrpow : (γ * R) ^ α ≤ R ^ α :=
      Real.rpow_le_rpow (mul_nonneg hγ_pos.le hR_pos.le) (by nlinarith) hα₀.le
    exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC)
  let r : ℝ := (1 - γ) / 2 * R
  have h2_bound :
      |iteratedDeriv 2 g t| ≤
        harmonicSchwarzConst (n + 1) * (A * r ^ (α - 1)) / r :=
    partOne_second_deriv_ball_bound hΨ hA0 hα₁ hA_bound hx hUlam ht_Ioo
  have h1γ_pos : 0 < (1 - γ) / 2 := by linarith
  have h1γ_le : (1 - γ) / 2 ≤ 1 := by linarith
  have hb_rpow : ((1 - γ) / 2) ^ (α - 1) ≤ ((1 - γ) / 2) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h1γ_pos h1γ_le (by linarith)
  have hb_inv : ((1 - γ) / 2) ^ (-1 : ℝ) = 2 / (1 - γ) := by
    rw [Real.rpow_neg_one, inv_div]
  have hr_split : r ^ (α - 1) = ((1 - γ) / 2) ^ (α - 1) * R ^ (α - 1) := by
    dsimp [r]
    exact Real.mul_rpow h1γ_pos.le hR_pos.le
  have hR_split : R ^ α = R ^ (α - 1) * R := by
    conv_rhs => rhs; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]
    congr 1
    ring
  have hγR_pos : 0 < γ * R := mul_pos hγ_pos hR_pos
  have hK0 : 0 ≤ harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_nonneg (n + 1)
  have hRα_pos : 0 < R ^ (α - 1) := Real.rpow_pos_of_pos hR_pos (α - 1)
  have hstep1 :
      γ * R * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
        |g xN - g s| + |iteratedDeriv 2 g t| * ((γ * R) ^ 2 / 2) := by
    have habs := congrArg abs ht_eq
    rw [abs_mul, abs_of_pos hγR_pos] at habs
    calc
      γ * R * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|
          = |(g xN - g s) + iteratedDeriv 2 g t * (γ * R) ^ 2 / 2| := habs
      _ ≤ |g xN - g s| + |iteratedDeriv 2 g t * (γ * R) ^ 2 / 2| :=
          abs_add_le (g xN - g s) (iteratedDeriv 2 g t * (γ * R) ^ 2 / 2)
      _ = |g xN - g s| + |iteratedDeriv 2 g t| * ((γ * R) ^ 2 / 2) := by
          rw [mul_div_assoc, abs_mul, abs_of_nonneg (a := (γ * R) ^ 2 / 2) (by positivity)]
  have hstep2 :
      |iteratedDeriv 2 g t| * ((γ * R) ^ 2 / 2) ≤
        γ * R * ((1 / 2 : ℝ) * A * R ^ (α - 1)) := by
    have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ_lt.ne'
    calc
      |iteratedDeriv 2 g t| * ((γ * R) ^ 2 / 2)
          ≤ (harmonicSchwarzConst (n + 1) * (A * r ^ (α - 1)) / r) * ((γ * R) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h2_bound (by positivity)
      _ = γ * R * (γ * harmonicSchwarzConst (n + 1) / (1 - γ) *
            ((1 - γ) / 2) ^ (α - 1) * A * R ^ (α - 1)) := by
            rw [hr_split]
            dsimp [r]
            field_simp [hR_pos.ne', h1γ_ne]
      _ ≤ γ * R * (γ * harmonicSchwarzConst (n + 1) / (1 - γ) *
            (2 / (1 - γ)) * A * R ^ (α - 1)) := by
            have hcoeff : 0 ≤ γ * harmonicSchwarzConst (n + 1) / (1 - γ) :=
              div_nonneg (mul_nonneg hγ_pos.le hK0) (by linarith)
            gcongr
            exact hb_inv ▸ hb_rpow
      _ = γ * R * ((2 * γ * harmonicSchwarzConst (n + 1) / (1 - γ) ^ 2) * A * R ^ (α - 1)) := by
            field_simp [h1γ_ne]
      _ = γ * R * ((1 / 2 : ℝ) * A * R ^ (α - 1)) := by
            dsimp [γ]
            rw [partOneGamma_eq n]
  have hstep3 :
      γ * R * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
        γ * R * ((C / γ + (1 / 2 : ℝ) * A) * R ^ (α - 1)) := by
    calc
      γ * R * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|
          ≤ C * R ^ α + γ * R * ((1 / 2 : ℝ) * A * R ^ (α - 1)) :=
            hstep1.trans (add_le_add hdiff_gs hstep2)
      _ = γ * R * ((C / γ + (1 / 2 : ℝ) * A) * R ^ (α - 1)) := by
          rw [hR_split]
          field_simp [hγ_pos.ne']
  have hstep4 :
      |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
        (C / γ + (1 / 2 : ℝ) * A) * R ^ (α - 1) :=
    (mul_le_mul_iff_right₀ hγR_pos).mp hstep3
  have hR1α_pos : 0 < R ^ (1 - α) := Real.rpow_pos_of_pos hR_pos (1 - α)
  have hmul1 :
      R ^ (1 - α) * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
        R ^ (1 - α) * ((C / γ + (1 / 2 : ℝ) * A) * R ^ (α - 1)) :=
    mul_le_mul_of_nonneg_left hstep4 hR1α_pos.le
  have hinv' : R ^ (1 - α) * R ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hR_pos]
    have hexp : 1 - α + (α - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc
    R ^ (1 - α) * |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|
        ≤ (C / γ + (1 / 2 : ℝ) * A) * (R ^ (1 - α) * R ^ (α - 1)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hmul1
    _ = C / γ + (1 / 2 : ℝ) * A := by rw [hinv', mul_one]

/-- **Part I vertical derivative estimate (positive shift $\lambda > 0$)**: under the standing
assumptions of the main theorem, for every $\lambda > 0$ and $x \in E_\Psi$,
$$\left|\frac{\partial U}{\partial x_{n+1}}(x_\lambda)\right| \le
  \mathrm{partOneConst}\ n \cdot C \cdot \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partOne_shifted_vertical_deriv_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| ≤
      partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (1 - α) *
      |fderiv ℝ U (verticalShift n z lam) (verticalUnitVec n)|
  let S : Set ℝ := f '' strictEpigraph Ψ
  let A : ℝ := sSup S
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := strictEpigraph_nonempty Ψ
    exact ⟨f x₀, x₀, hx₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨max 1 lam⁻¹ * (harmonicSchwarzConst (n + 1) * M / Real.cos (Real.arctan (L : ℝ))), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact partOne_finiteness_bound hΨ hU hbound hα₀ hα₁ hlam hz
  have hA0 : 0 ≤ A := by
    have hfx : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _) (abs_nonneg _)
    exact hfx.trans (le_csSup hS_bdd ⟨x, hx, rfl⟩)
  have hA_bound : ∀ z ∈ strictEpigraph Ψ, f z ≤ A := fun z hz ↦ le_csSup hS_bdd ⟨z, hz, rfl⟩
  have hstep : ∀ z ∈ strictEpigraph Ψ, f z ≤ C / partOneGamma n + (1 / 2 : ℝ) * A := fun z hz ↦
    partOne_shifted_pointwise_step hΨ.continuous hU hC hα₀ hα₁ hvert hlam hA0 hA_bound hz
  have hA_le_half : A ≤ C / partOneGamma n + (1 / 2 : ℝ) * A := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hstep z hz
  have hA_le : A ≤ partOneConst n * C := by
    rw [partOneConst_def]
    have hA2 : A ≤ 2 * (C / partOneGamma n) := by linarith
    calc
      A ≤ 2 * (C / partOneGamma n) := hA2
      _ = 2 / partOneGamma n * C := by ring
  have hfx_le : f x ≤ partOneConst n * C := (hA_bound x hx).trans hA_le
  have hR_pos : 0 < Metric.infDist x (frontier (strictEpigraph Ψ)) :=
    infDist_frontier_strictEpigraph_pos hΨ.continuous hx
  have hRα_pos : 0 < Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    Real.rpow_pos_of_pos hR_pos (α - 1)
  have hinv :
      Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) *
        Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hR_pos]
    have hexp : α - 1 + (1 - α) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hfx_le hRα_pos.le
  calc
    |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|
        = (Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) *
            Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 - α)) *
            |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)| := by rw [hinv, one_mul]
    _ = f x * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by dsimp [f]; ring
    _ ≤ partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := hmul

/-- **Part I vertical derivative estimate ($M$-bounded form)**: if $U$ is harmonic on
$E_\Psi$ with $|U(y)| \le M$ on $E_\Psi$ and satisfies the uniform vertical $\alpha$-H\"older
condition with constant $C$, then for every $x \in E_\Psi$,
$$\left|\frac{\partial U}{\partial x_{n+1}}(x)\right| \le
  \mathrm{partOneConst}\ n \cdot C \cdot \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partOne_vertical_deriv_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    |fderiv ℝ U x (verticalUnitVec n)| ≤
      partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
  have hshift_cont : Continuous (fun lam : ℝ ↦ verticalShift n x lam) :=
    (continuous_verticalShift n).comp (continuous_const.prodMk continuous_id)
  have hf_cont : ContinuousAt (fderiv ℝ U) (verticalShift n x 0) := by
    rw [verticalShift_zero]
    exact (hU x hx).1.continuousAt_fderiv two_ne_zero
  have hlim :
      Filter.Tendsto
        (fun lam : ℝ ↦ |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|)
        (𝓝[>] (0 : ℝ))
        (𝓝 |fderiv ℝ U x (verticalUnitVec n)|) := by
    have hca :
        ContinuousAt
          (fun lam : ℝ ↦ |fderiv ℝ U (verticalShift n x lam) (verticalUnitVec n)|) 0 := by
      have h1 := (hf_cont.comp hshift_cont.continuousAt).clm_apply
        (continuousAt_const (y := verticalUnitVec n))
      simpa only [Function.comp_def, verticalShift_zero] using h1.abs
    simpa only [verticalShift_zero] using hca.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact partOne_shifted_vertical_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hlam hx

/-- **Part I vertical derivative estimate (`BddAbove` form)**: if $U$ is bounded and harmonic on
$E_\Psi$ and satisfies the uniform vertical $\alpha$-H\"older condition with constant $C$, then
for every $x \in E_\Psi$,
$$\left|\frac{\partial U}{\partial x_{n+1}}(x)\right| \le
  \mathrm{partOneConst}\ n \cdot C \cdot \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partOne_vertical_deriv_bound_of_bddAbove {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    |fderiv ℝ U x (verticalUnitVec n)| ≤
      partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  partOne_vertical_deriv_bound hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hα₀ hα₁ hvert hx

end PartOneVerticalBound

/-! ### 3. Part II Proportionality Constant -/

section PartTwoConstant

/-- The Part II proportionality constant
$4 K_{n+1} C_{1,n} / ((1 - \alpha) \cos(\arctan L)^{2 - \alpha})$. -/
noncomputable def partTwoConst (n : ℕ) (L : ℝ≥0) (α : ℝ) : ℝ :=
  4 * harmonicSchwarzConst (n + 1) * partOneConst n /
    ((1 - α) * Real.cos (Real.arctan (L : ℝ)) ^ (2 - α))

/-- Defining formula for `partTwoConst`. -/
theorem partTwoConst_def (n : ℕ) (L : ℝ≥0) (α : ℝ) :
    partTwoConst n L α =
      4 * harmonicSchwarzConst (n + 1) * partOneConst n /
        ((1 - α) * Real.cos (Real.arctan (L : ℝ)) ^ (2 - α)) := by
  rw [partTwoConst]

/-- Positivity of `partTwoConst n L α` for `α < 1`. -/
theorem partTwoConst_pos {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₁ : α < 1) :
    0 < partTwoConst n L α := by
  rw [partTwoConst_def]
  have hK : 0 < harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_pos (Nat.succ_pos n)
  have hC1 : 0 < partOneConst n := partOneConst_pos n
  have hcos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hrpow : 0 < Real.cos (Real.arctan (L : ℝ)) ^ (2 - α) := Real.rpow_pos_of_pos hcos (2 - α)
  positivity

/-- Nonnegativity of `partTwoConst n L α` for `α < 1`. -/
theorem partTwoConst_nonneg {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₁ : α < 1) :
    0 ≤ partTwoConst n L α :=
  (partTwoConst_pos hα₁).le

end PartTwoConstant

/-! ### 4. Part II: Mixed Second Derivative and Full Gradient Bounds -/

section PartTwoGradientBound

/-- **Part II mixed second-derivative estimate**: for any unit vector $\ell$ and $x \in E_\Psi$,
$$\left|D(D U(\cdot)(\ell))(x)(\mathbf{e}_{n+1})\right| \le
  4 K_{n+1} C_1\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 2}.$$ -/
theorem partTwo_mixed_second_deriv_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    {ℓ : EuclideanSpace ℝ (Fin (n + 1))} (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ (fun y ↦ fderiv ℝ U y ℓ) x (verticalUnitVec n)| ≤
      4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) *
        Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 2) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  have hR_pos : 0 < R := infDist_frontier_strictEpigraph_pos hΨ.continuous hx
  have hhalf_pos : 0 < R / 2 := half_pos hR_pos
  have hsub : Metric.ball x (R / 2) ⊆ strictEpigraph Ψ :=
    (Metric.ball_subset_ball (by linarith)).trans
      (ball_infDist_frontier_strictEpigraph_subset hΨ.continuous hx)
  have hvert_harm :
      HarmonicOnNhd (fun y ↦ fderiv ℝ U y (verticalUnitVec n)) (Metric.ball x (R / 2)) :=
    (hU.fderiv_apply (verticalUnitVec n)).mono hsub
  have hball_bound :
      ∀ y ∈ Metric.ball x (R / 2),
        |fderiv ℝ U y (verticalUnitVec n)| ≤ partOneConst n * C * (R / 2) ^ (α - 1) := by
    intro y hy
    have hy_mem : y ∈ strictEpigraph Ψ := hsub hy
    have htri : R ≤ Metric.infDist y (frontier (strictEpigraph Ψ)) + dist x y :=
      Metric.infDist_le_infDist_add_dist
    have hxy : dist x y < R / 2 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hy
    have hhalf_le : R / 2 ≤ Metric.infDist y (frontier (strictEpigraph Ψ)) := by linarith
    have hy_est := partOne_vertical_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hy_mem
    have hrpow : Metric.infDist y (frontier (strictEpigraph Ψ)) ^ (α - 1) ≤ (R / 2) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf_le (by linarith)
    exact hy_est.trans (mul_le_mul_of_nonneg_left hrpow (mul_nonneg (partOneConst_nonneg n) hC))
  rw [fderiv_apply_comm_of_harmonicAt (hU x hx) ℓ (verticalUnitVec n)]
  have hball_est := hvert_harm.abs_fderiv_le_of_ball hhalf_pos hball_bound ℓ
  rw [finrank_euclideanSpace_fin, hℓ, mul_one] at hball_est
  have hpow2 : (2 : ℝ) ^ (2 - α) ≤ 4 := by
    have hle : (2 : ℝ) ^ (2 - α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using hle
  have hR_split : (R / 2) ^ (α - 1) / (R / 2) = 2 ^ (2 - α) * R ^ (α - 2) := by
    have hdiv : (R / 2) ^ (α - 1) = R ^ (α - 1) / (2 : ℝ) ^ (α - 1) :=
      Real.div_rpow hR_pos.le zero_le_two (α - 1)
    have h2_eq : ((2 : ℝ) ^ (α - 1))⁻¹ * 2 = 2 ^ (2 - α) := by
      rw [← Real.rpow_neg zero_le_two]
      conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    have hR_eq : R ^ (α - 1) * R⁻¹ = R ^ (α - 2) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos]
      congr 1
      ring
    calc
      (R / 2) ^ (α - 1) / (R / 2)
          = (R ^ (α - 1) / (2 : ℝ) ^ (α - 1)) / (R / 2) := by rw [hdiv]
      _ = (((2 : ℝ) ^ (α - 1))⁻¹ * 2) * (R ^ (α - 1) * R⁻¹) := by ring
      _ = 2 ^ (2 - α) * R ^ (α - 2) := by rw [h2_eq, hR_eq]
  have hcoeff0 :
      0 ≤ harmonicSchwarzConst (n + 1) * (partOneConst n * C) * R ^ (α - 2) := by
    have hK0 : 0 ≤ harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_nonneg (n + 1)
    have hC1 : 0 ≤ partOneConst n * C := mul_nonneg (partOneConst_nonneg n) hC
    have hRr : 0 ≤ R ^ (α - 2) := Real.rpow_nonneg hR_pos.le (α - 2)
    positivity
  calc
    |fderiv ℝ (fun y ↦ fderiv ℝ U y (verticalUnitVec n)) x ℓ|
        ≤ harmonicSchwarzConst (n + 1) * (partOneConst n * C * (R / 2) ^ (α - 1)) / (R / 2) :=
          hball_est
    _ = harmonicSchwarzConst (n + 1) * (partOneConst n * C) * ((R / 2) ^ (α - 1) / (R / 2)) := by
          ring
    _ = 2 ^ (2 - α) * (harmonicSchwarzConst (n + 1) * (partOneConst n * C) * R ^ (α - 2)) := by
          rw [hR_split]
          ring
    _ ≤ 4 * (harmonicSchwarzConst (n + 1) * (partOneConst n * C) * R ^ (α - 2)) :=
          mul_le_mul_of_nonneg_right hpow2 hcoeff0
    _ = 4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) * R ^ (α - 2) := by ring

/-- **Part II vertical integral difference bound**: for $x \in E_\Psi$, $\lambda \ge 0$, and any
unit direction $\ell$,
$$\left|\frac{\partial U}{\partial \ell}(x_\lambda) - \frac{\partial U}{\partial \ell}(x)\right|
  \le \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \left(\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1} -
      (\mathrm{dist}(x, \partial E_\Psi) + \lambda)^{\alpha - 1}\right).$$ -/
theorem partTwo_directional_deriv_diff_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : EuclideanSpace ℝ (Fin (n + 1))} (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ U (verticalShift n x lam) ℓ - fderiv ℝ U x ℓ| ≤
      partTwoConst n L α * C *
        (Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) -
          (Metric.infDist x (frontier (strictEpigraph Ψ)) + lam) ^ (α - 1)) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  have hR_pos : 0 < R := infDist_frontier_strictEpigraph_pos hΨ.continuous hx
  let f : ℝ → ℝ := fun t ↦ fderiv ℝ U (verticalShift n x t) ℓ
  let f' : ℝ → ℝ := fun t ↦
    fderiv ℝ (fun y ↦ fderiv ℝ U y ℓ) (verticalShift n x t) (verticalUnitVec n)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) lam, HasDerivAt f (f' t) t := by
    intro t ht
    rw [uIcc_of_le hlam] at ht
    have hxt : verticalShift n x t ∈ strictEpigraph Ψ := verticalShift_mem_strictEpigraph hx ht.1
    exact hasDerivAt_fderiv_comp_verticalShift (hU _ hxt) ℓ
  have hf'_cont : ContinuousOn f' (Icc 0 lam) := by
    have hopen : IsOpen (strictEpigraph Ψ) := isOpen_strictEpigraph hΨ.continuous
    have hcd : ContDiffOn ℝ 2 U (strictEpigraph Ψ) := hU.contDiffOn
    have hcont_dom :
        ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ U z ℓ) y (verticalUnitVec n))
          (strictEpigraph Ψ) :=
      (((hcd.fderiv_of_isOpen hopen (by norm_num)).clm_apply
        contDiffOn_const).continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
        continuousOn_const
    have hshift_cont : Continuous (fun t : ℝ ↦ verticalShift n x t) :=
      (continuous_verticalShift n).comp (continuous_const.prodMk continuous_id)
    exact hcont_dom.comp hshift_cont.continuousOn fun t ht ↦
      verticalShift_mem_strictEpigraph hx ht.1
  have hf'_int : IntervalIntegrable f' volume 0 lam := hf'_cont.intervalIntegrable_of_Icc hlam
  have hftc : ∫ t in (0 : ℝ)..lam, f' t = f lam - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_int
  have hf0 : f 0 = fderiv ℝ U x ℓ := by
    dsimp [f]
    rw [verticalShift_zero]
  let cosL : ℝ := Real.cos (Real.arctan (L : ℝ))
  have hcos_pos : 0 < cosL := Real.cos_arctan_pos _
  let K2 : ℝ := 4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) / cosL ^ (2 - α)
  have hK2_nonneg : 0 ≤ K2 := by
    have hK0 : 0 ≤ harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_nonneg (n + 1)
    have hC1 : 0 ≤ partOneConst n * C := mul_nonneg (partOneConst_nonneg n) hC
    have hcos_pow : 0 < cosL ^ (2 - α) := Real.rpow_pos_of_pos hcos_pos (2 - α)
    positivity
  have hpt_bound : ∀ t ∈ Icc (0 : ℝ) lam, |f' t| ≤ K2 * (R + t) ^ (α - 2) := by
    intro t ht
    have hxt : verticalShift n x t ∈ strictEpigraph Ψ := verticalShift_mem_strictEpigraph hx ht.1
    have hmixed := partTwo_mixed_second_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hxt hℓ
    have hdist_lower :
        (R + t) * cosL ≤ Metric.infDist (verticalShift n x t) (frontier (strictEpigraph Ψ)) := by
      have hcos := cos_arctan_mul_le_infDist_frontier_verticalShift hΨ hx ht.1
      simpa only [add_mul] using hcos
    have hRt_pos : 0 < R + t := add_pos_of_pos_of_nonneg hR_pos ht.1
    have hrpow :
        Metric.infDist (verticalShift n x t) (frontier (strictEpigraph Ψ)) ^ (α - 2) ≤
          ((R + t) * cosL) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hRt_pos hcos_pos) hdist_lower (by linarith)
    have hsplit : ((R + t) * cosL) ^ (α - 2) = (R + t) ^ (α - 2) * (cosL ^ (2 - α))⁻¹ := by
      rw [Real.mul_rpow hRt_pos.le hcos_pos.le, ← Real.rpow_neg hcos_pos.le]
      congr 2
      ring
    have hcoeff : 0 ≤ 4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) := by
      have hK0 : 0 ≤ harmonicSchwarzConst (n + 1) := harmonicSchwarzConst_nonneg (n + 1)
      have hC1 : 0 ≤ partOneConst n * C := mul_nonneg (partOneConst_nonneg n) hC
      positivity
    calc
      |f' t|
          ≤ 4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) *
              Metric.infDist (verticalShift n x t) (frontier (strictEpigraph Ψ)) ^ (α - 2) :=
            hmixed
      _ ≤ 4 * harmonicSchwarzConst (n + 1) * (partOneConst n * C) *
            ((R + t) * cosL) ^ (α - 2) :=
            mul_le_mul_of_nonneg_left hrpow hcoeff
      _ = K2 * (R + t) ^ (α - 2) := by
            rw [hsplit]
            dsimp [K2]
            ring
  have hrhs_cont : ContinuousOn (fun t : ℝ ↦ K2 * (R + t) ^ (α - 2)) (Icc 0 lam) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
    exact Or.inl (add_pos_of_pos_of_nonneg hR_pos ht.1).ne'
  have hint_mono :
      ∫ t in (0 : ℝ)..lam, |f' t| ≤ ∫ t in (0 : ℝ)..lam, K2 * (R + t) ^ (α - 2) :=
    intervalIntegral.integral_mono_on hlam (hf'_cont.abs.intervalIntegrable_of_Icc hlam)
      (hrhs_cont.intervalIntegrable_of_Icc hlam) hpt_bound
  have hint_rpow :
      ∫ t in (0 : ℝ)..lam, (R + t) ^ (α - 2) =
        (R ^ (α - 1) - (R + lam) ^ (α - 1)) / (1 - α) := by
    have hshift :
        (∫ t in (0 : ℝ)..lam, (R + t) ^ (α - 2)) = ∫ u in R..(R + lam), u ^ (α - 2) := by
      have hcomm : (fun t : ℝ ↦ (R + t) ^ (α - 2)) = fun t : ℝ ↦ (t + R) ^ (α - 2) := by
        funext t
        rw [add_comm]
      rw [hcomm, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (α - 2)) R,
        zero_add, add_comm lam R]
    have hnotmem : (0 : ℝ) ∉ uIcc R (R + lam) := by
      rw [uIcc_of_le (by linarith)]
      intro h0
      linarith [h0.1]
    rw [hshift, integral_rpow (Or.inr ⟨by linarith, hnotmem⟩)]
    have hexp : α - 2 + 1 = α - 1 := by ring
    rw [hexp]
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
    have hα1_ne : α - 1 ≠ 0 := by linarith
    field_simp [h1α_ne, hα1_ne]
    ring
  calc
    |fderiv ℝ U (verticalShift n x lam) ℓ - fderiv ℝ U x ℓ|
        = ‖∫ t in (0 : ℝ)..lam, f' t‖ := by
          rw [hftc, hf0, Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..lam, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hlam
    _ = ∫ t in (0 : ℝ)..lam, |f' t| := by
          simp only [Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..lam, K2 * (R + t) ^ (α - 2) := hint_mono
    _ = K2 * ∫ t in (0 : ℝ)..lam, (R + t) ^ (α - 2) := intervalIntegral.integral_const_mul K2 _
    _ = K2 * ((R ^ (α - 1) - (R + lam) ^ (α - 1)) / (1 - α)) := by rw [hint_rpow]
    _ = partTwoConst n L α * C * (R ^ (α - 1) - (R + lam) ^ (α - 1)) := by
          rw [partTwoConst_def]
          dsimp [K2, cosL]
          have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
          have hcos_pow_ne : (Real.cos (Real.arctan (L : ℝ)) ^ (2 - α)) ≠ 0 :=
            (Real.rpow_pos_of_pos hcos_pos (2 - α)).ne'
          field_simp [h1α_ne, hcos_pow_ne]

/-- **Part II directional derivative estimate**: for every $x \in E_\Psi$ and unit vector $\ell$,
$$\left|\frac{\partial U}{\partial \ell}(x)\right| \le
  \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partTwo_directional_deriv_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    {ℓ : EuclideanSpace ℝ (Fin (n + 1))} (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ U x ℓ| ≤
      partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
  let R : ℝ := Metric.infDist x (frontier (strictEpigraph Ψ))
  have hshift_tendsto :
      Filter.Tendsto (fun lam : ℝ ↦ verticalShift n x lam) Filter.atTop
        (Filter.comap (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Metric.infDist y (frontier (strictEpigraph Ψ))) Filter.atTop ⊓
          Filter.principal (strictEpigraph Ψ)) := by
    refine Filter.tendsto_inf.mpr ⟨?_, ?_⟩
    · exact Filter.tendsto_comap_iff.mpr (tendsto_infDist_frontier_verticalShift_atTop hΨ hx)
    · rw [Filter.tendsto_principal]
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact verticalShift_mem_strictEpigraph hx hlam
  have hdir_tendsto :
      Filter.Tendsto (fun lam : ℝ ↦ |fderiv ℝ U (verticalShift n x lam) ℓ|)
        Filter.atTop (𝓝 0) :=
    (tendsto_abs_directional_deriv_infDist_frontier_of_isOpen
      (isOpen_strictEpigraph hΨ.continuous) hU hbound ℓ).comp hshift_tendsto
  have hrpow_tendsto :
      Filter.Tendsto (fun lam : ℝ ↦ (R + lam) ^ (α - 1)) Filter.atTop (𝓝 0) := by
    have hadd : Filter.Tendsto (fun lam : ℝ ↦ R + lam) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop R Filter.tendsto_id
    have hneg : Filter.Tendsto (fun u : ℝ ↦ u ^ (-(1 - α))) Filter.atTop (𝓝 0) :=
      _root_.tendsto_rpow_neg_atTop (sub_pos.mpr hα₁)
    simpa only [Function.comp_def, neg_sub] using hneg.comp hadd
  have hrhs_tendsto :
      Filter.Tendsto
        (fun lam : ℝ ↦
          |fderiv ℝ U (verticalShift n x lam) ℓ| +
            partTwoConst n L α * C * (R ^ (α - 1) - (R + lam) ^ (α - 1)))
        Filter.atTop
        (𝓝 (partTwoConst n L α * C * R ^ (α - 1))) := by
    have hlim_sub :
        Filter.Tendsto
          (fun lam : ℝ ↦ partTwoConst n L α * C * (R ^ (α - 1) - (R + lam) ^ (α - 1)))
          Filter.atTop
          (𝓝 (partTwoConst n L α * C * (R ^ (α - 1) - 0))) :=
      (tendsto_const_nhds.sub hrpow_tendsto).const_mul _
    have hsum := hdir_tendsto.add hlim_sub
    simpa only [zero_add, sub_zero] using hsum
  refine ge_of_tendsto hrhs_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
  have hdiff := partTwo_directional_deriv_diff_bound hΨ hU hbound hα₀ hα₁ hvert hx hlam hℓ
  have htri :
      |fderiv ℝ U x ℓ| ≤
        |fderiv ℝ U (verticalShift n x lam) ℓ| +
          |fderiv ℝ U (verticalShift n x lam) ℓ - fderiv ℝ U x ℓ| := by
    calc
      |fderiv ℝ U x ℓ|
          = |fderiv ℝ U (verticalShift n x lam) ℓ -
              (fderiv ℝ U (verticalShift n x lam) ℓ - fderiv ℝ U x ℓ)| := by ring_nf
      _ ≤ |fderiv ℝ U (verticalShift n x lam) ℓ| +
            |fderiv ℝ U (verticalShift n x lam) ℓ - fderiv ℝ U x ℓ| := abs_sub _ _
  exact htri.trans (add_le_add le_rfl hdiff)

/-- **Part II Fr\'echet-derivative estimate ($M$-bounded form)**: if $U$ is harmonic on $E_\Psi$
with $|U(y)| \le M$ on $E_\Psi$ and satisfies the uniform vertical $\alpha$-H\"older condition
with constant $C$, then for every $x \in E_\Psi$,
$$\left\|D U(x)\right\| \le
  \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partTwo_fderiv_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    ‖fderiv ℝ U x‖ ≤
      partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder hvert
  have hC2 : 0 ≤ partTwoConst n L α := partTwoConst_nonneg hα₁
  have hRr : 0 ≤ Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    Real.rpow_nonneg Metric.infDist_nonneg (α - 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · let ℓ : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
    have hℓ : ‖ℓ‖ = 1 := norm_smul_inv_norm hv
    have hv_eq : v = ‖v‖ • ℓ := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
    have hdir := partTwo_directional_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hx hℓ
    calc
      ‖fderiv ℝ U x v‖
          = ‖fderiv ℝ U x (‖v‖ • ℓ)‖ := by rw [← hv_eq]
      _ = ‖v‖ * |fderiv ℝ U x ℓ| := by
          rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ ≤ ‖v‖ * (partTwoConst n L α * C *
            Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hdir (norm_nonneg v)
      _ = partTwoConst n L α * C *
            Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) * ‖v‖ := by ring

/-- **Part II gradient estimate ($M$-bounded form)**: if $U$ is harmonic on $E_\Psi$ with
$|U(y)| \le M$ on $E_\Psi$ and satisfies the uniform vertical $\alpha$-H\"older condition with
constant $C$, then for every $x \in E_\Psi$,
$$\left\|\nabla U(x)\right\| \le
  \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partTwo_gradient_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    ‖∇ U x‖ ≤
      partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact partTwo_fderiv_bound hΨ hU hbound hα₀ hα₁ hvert hx

/-- **Part II Fr\'echet-derivative estimate (`BddAbove` form)**: if $U$ is bounded and harmonic on
$E_\Psi$ and satisfies the uniform vertical $\alpha$-H\"older condition with constant $C$, then
for every $x \in E_\Psi$,
$$\|D U(x)\| \le
  \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partTwo_fderiv_bound_of_bddAbove {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    ‖fderiv ℝ U x‖ ≤
      partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  partTwo_fderiv_bound hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hα₀ hα₁ hvert hx

/-- **Part II gradient estimate (`BddAbove` form)**: if $U$ is bounded and harmonic on $E_\Psi$
and satisfies the uniform vertical $\alpha$-H\"older condition with constant $C$, then for every
$x \in E_\Psi$,
$$\|\nabla U(x)\| \le
  \mathrm{partTwoConst}\ n\ L\ \alpha \cdot C \cdot
    \mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}.$$ -/
theorem partTwo_gradient_bound_of_bddAbove {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    ‖∇ U x‖ ≤
      partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  partTwo_gradient_bound hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hα₀ hα₁ hvert hx

/-- **Bundled Parts I and II derivative bounds ($M$-bounded form)**: under the assumptions of the
main theorem, every $x \in E_\Psi$ simultaneously satisfies the vertical derivative bound with
constant $\mathrm{partOneConst}\ n \cdot C$ and the gradient and Fr\'echet-derivative bounds with
constant $\mathrm{partTwoConst}\ n\ L\ \alpha \cdot C$. -/
theorem derivative_bounds_of_harmonic_vertical_holder {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    |fderiv ℝ U x (verticalUnitVec n)| ≤
        partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) ∧
      ‖∇ U x‖ ≤
        partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) ∧
      ‖fderiv ℝ U x‖ ≤
        partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  ⟨partOne_vertical_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hx,
    partTwo_gradient_bound hΨ hU hbound hα₀ hα₁ hvert hx,
    partTwo_fderiv_bound hΨ hU hbound hα₀ hα₁ hvert hx⟩

/-- **Bundled Parts I and II derivative bounds (`BddAbove` form)**: under the assumptions of the
main theorem, every $x \in E_\Psi$ simultaneously satisfies the vertical derivative bound with
constant $\mathrm{partOneConst}\ n \cdot C$ and the gradient and Fr\'echet-derivative bounds with
constant $\mathrm{partTwoConst}\ n\ L\ \alpha \cdot C$. -/
theorem derivative_bounds_of_harmonic_vertical_holder_of_bddAbove {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    |fderiv ℝ U x (verticalUnitVec n)| ≤
        partOneConst n * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) ∧
      ‖∇ U x‖ ≤
        partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) ∧
      ‖fderiv ℝ U x‖ ≤
        partTwoConst n L α * C * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  derivative_bounds_of_harmonic_vertical_holder hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)
    hα₀ hα₁ hvert hx

/-- **Universal Part I constant independent of $L$, $\Psi$, $\alpha$, $U$, and $C$**: for every
$n \in \mathbb{N}$ there exists $A_1 \ge 0$ such that for every Lipschitz $\Psi$, bounded
harmonic $U$ on $E_\Psi$, $\alpha \in (0, 1)$, and vertical H\"older constant $C$,
$$|D U(x)(\mathbf{e}_{n+1})| \le (A_1 C)\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1},
  \qquad x \in E_\Psi.$$ -/
theorem exists_partOne_vertical_deriv_bound (n : ℕ) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧
      ∀ {L : ℝ≥0} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith L Ψ →
        ∀ (U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          HarmonicOnNhd U (strictEpigraph Ψ) →
          BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ) →
          ∀ (C : ℝ) {α : ℝ}, 0 < α → α < 1 →
            (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
              Ψ x' < xN → Ψ x' < yN →
                |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) →
            ∀ x ∈ strictEpigraph Ψ,
              |fderiv ℝ U x (verticalUnitVec n)| ≤
                (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  ⟨partOneConst n, partOneConst_nonneg n,
    fun {_} {_} hΨ _ hU hbdd _ {_} hα₀ hα₁ hvert _ hx ↦
      partOne_vertical_deriv_bound_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert hx⟩

/-- **Existential derivative bounds with linear dependence on $C$**: given $n \in \mathbb{N}$,
$L \ge 0$, and $\alpha \in (0, 1)$, there exist constants $A_1, A_2 \ge 0$ (independent of $\Psi$,
$U$, its uniform bound, and $C$) such that for every $L$-Lipschitz $\Psi$, bounded harmonic $U$ on
$E_\Psi$, and vertical $\alpha$-H\"older constant $C$,
$$|D U(x)(\mathbf{e}_{n+1})| \le (A_1 C)\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1},
  \qquad
  \|\nabla U(x)\| \le (A_2 C)\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1},
  \qquad x \in E_\Psi.$$ -/
theorem exists_derivative_bounds_of_harmonic_vertical_holder (n : ℕ) (L : ℝ≥0)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∃ A₂ : ℝ, 0 ≤ A₂ ∧
      ∀ {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith L Ψ →
        ∀ (U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          HarmonicOnNhd U (strictEpigraph Ψ) →
          BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ) →
          ∀ (C : ℝ),
            (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
              Ψ x' < xN → Ψ x' < yN →
                |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) →
            ∀ x ∈ strictEpigraph Ψ,
              |fderiv ℝ U x (verticalUnitVec n)| ≤
                  (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) ∧
                ‖∇ U x‖ ≤
                  (A₂ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
  ⟨partOneConst n, partOneConst_nonneg n, partTwoConst n L α, partTwoConst_nonneg hα₁,
    fun {_} hΨ _ hU hbdd _ hvert _ hx ↦
      ⟨partOne_vertical_deriv_bound_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert hx,
        partTwo_gradient_bound_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert hx⟩⟩

end PartTwoGradientBound

end Papers.arxiv_2507_14511

end
