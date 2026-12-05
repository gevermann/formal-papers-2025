module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Barenblatt
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Regularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Barenblatt–Pattle Solutions, Regularity Trichotomy, and Assessment Metrics (`arXiv:2501.03083v1`)

This module formalizes §2.3 (the Barenblatt–Pattle self-similar family, its moving free-boundary
sphere, Darcy interface velocity, exact porous-medium PDE, and mass conservation) and §4.1 (the
free-boundary regularity trichotomy across $0 < m < 1$, $m = 1$, and $m > 1$, the benchmark
initialization parameters, and the quantitative numerical assessment metrics) of Alexandre Chemin,
Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, *Solving the Porous Medium
Equation with the eXtreme Mesh deformation approach (X-Mesh)* (`arXiv:2501.03083v1`).

Chemin et al. write the Porous Medium Equation with diffusivity $\kappa u^m$ ($m > 0$, $\kappa > 0$)
as $\partial_t u = \nabla \cdot (\kappa u^m \nabla u) = \Delta(\frac{\kappa}{m + 1} u^{m + 1})$.
Under spatial rescaling $y = \sqrt{(m + 1) / \kappa} \, x$ and shifted exponent $m + 1 > 1$, the
Barenblatt–Pattle solution `barenblattPattleSol` bridges directly to
`TauCeti.PDE.barenblattProfile`.

## Main declarations

* **Scaling exponents, front radius, and Barenblatt–Pattle family (§2.3)**:
  * `bpAlpha`, `bpBeta`, `bpKappa`, `bpFrontRadius`, `barenblattPattleSol`: scaling exponents
    $\alpha = \frac{d}{m d + 2}$, $\beta = \frac{1}{m d + 2}$, quadratic coefficient
    $k = \frac{m}{2 \kappa (m d + 2)}$, analytical interface radius
    $f(t) = \sqrt{C / k} \, t^\beta$, and Barenblatt–Pattle solution
    $u_{\mathrm{BP}}(x, t) = t^{-\alpha} ((C - k \|x\|^2 t^{-2\beta})^+)^{1 / m}$.
  * `bpAlpha_eq_porousMediumAlpha`, `bpBeta_eq_porousMediumBeta`,
    `bpKappa_eq_mul_porousMediumKappa`, `bpFrontRadius_eq_mul_barenblattRadius`,
    `barenblattPattleSol_eq_barenblattProfile`: coordinate-scaled bridges to `TauCeti.PDE`.
  * `barenblattPattleSol_nonneg`, `barenblattPattleSol_pos_iff`,
    `support_barenblattPattleSol`, `tsupport_barenblattPattleSol`,
    `frontier_support_barenblattPattleSol`, `deriv_barenblattPattleSol_eq_laplacian_rpow`,
    `integral_barenblattPattleSol_eq_one_time`, `gradient_barenblattPattleSol_rpow_div`,
    `tendsto_darcyVelocity_barenblattPattleSol_frontier`: positivity ball, exact spherical
    interface $\Gamma(u_{\mathrm{BP}}(t))$, interior PDE, Haar mass conservation, and Darcy
    interface velocity limit matching $f'(t)$.
* **Free-boundary regularity trichotomy (§4.1)**:
  * `holderWith_barenblattPattleSol`, `not_differentiableAt_barenblattPattleSol_of_norm_eq`,
    `exists_norm_eq_bpFrontRadius_and_not_differentiableAt`,
    `tendsto_barenblattPattleSol_inward_slope_atTop`: global $1 / m$-Hölder continuity
    for $m \ge 1$, failure of Fréchet differentiability, and infinite inward radial slope at the
    free boundary for $m > 1$.
  * `contDiff_barenblattPattleSol_spatial_of_lt_one`,
    `contDiffOn_barenblattPattleSol_spacetime_of_lt_one`: global spatial $C^1$ and
    positive-time space-time $C^1$ regularity when $0 < m < 1$.
  * `lipschitzWith_barenblattPattleSol_one`,
    `not_differentiableAt_barenblattPattleSol_one_of_norm_eq`,
    `not_differentiableAt_barenblattPattleSol_of_one_le`: global Lipschitz continuity and
    free-boundary corner non-differentiability at $m = 1$ (and all $m \ge 1$).
* **Simulation setup, assessment metrics, and 2D benchmark witnesses (§4.1)**:
  * `bpAlpha_mul_add_two_mul_bpBeta`, `bpInitTime`, `bpInitConstant`,
    `bpInitTime_eq`, `bpFrontRadius_bpInitConstant_bpInitTime`,
    `barenblattPattleSol_bpInit_origin`: exponent partition $\alpha m + 2 \beta = 1$ and
    initial parameter identities $t_0 = k r^2$, $f(t_0) = r$, and $u_{\mathrm{BP}}(0, t_0) = 1$.
  * `relativeInterfaceLocError`, `relativeMassVariation`, `spaceTimeL2Error`: numerical assessment
    metrics with nonnegativity and exact-solution vanishing theorems.
  * `bpBenchmark2D_lt_one`, `bpBenchmark2D_gt_one`: concrete two-dimensional
    ($d = 2$, $\kappa = 1$, $r = 3 / 20$) witnesses at $m = 1 / 2$ ($C^1$) and $m = 2$ (singular).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2501.03083v1`):
* §2.2 (`eq:intVelocity`, line 139) — `gradient_barenblattPattleSol_rpow_div`,
  `tendsto_darcyVelocity_barenblattPattleSol_frontier`.
* §2.3 (`eq:barenblatt`, `eq:bpIntF`, lines 145–169) — `bpAlpha`, `bpBeta`,
  `bpKappa`, `bpFrontRadius`, `barenblattPattleSol`, `frontier_support_barenblattPattleSol`,
  `deriv_barenblattPattleSol_eq_laplacian_rpow`, `integral_barenblattPattleSol_eq_one_time`.
* §4.1 (`eq:valBPsim`, `eq:relativeIntLocError`, `eq:relativeMassVar`, `eq:l2norm`, and regularity
  discussion on lines 704–762) — `bpInitTime`, `bpInitConstant`,
  `relativeInterfaceLocError`, `relativeMassVariation`, `spaceTimeL2Error`,
  `contDiff_barenblattPattleSol_spatial_of_lt_one`, `lipschitzWith_barenblattPattleSol_one`,
  `not_differentiableAt_barenblattPattleSol_one_of_norm_eq`, `holderWith_barenblattPattleSol`,
  `not_differentiableAt_barenblattPattleSol_of_norm_eq`.

## Formalization Notes

In §4.1 (`eq:valBPsim`, `manuscript.tex` line 709), the formula for the initial simulation time is
printed as $t_0 = (k r^2)^{1 / (\alpha m + 2 b)}$ with the undefined symbol $b$ in place of the
spatial spreading exponent $\beta$ (so that $\alpha m + 2 \beta = 1$ yields $t_0 = k r^2$ and
initial front radius $f(t_0) = r$). Here `bpInitTime` uses `2 * bpBeta d m`; see
`README.md#formalization-notes` and `Papers/arxiv_2501_03083/Errata.lean` for the formal
discrepancy note.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_03083

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Topology

/-! ### Scaling exponents, front radius, and bridges to `TauCeti.PDE` -/

/-- The Barenblatt–Pattle mass-decay exponent $\alpha = \frac{d}{m d + 2}$ in spatial dimension
$d$, guarded by $0$ when $m d + 2 = 0$. -/
def bpAlpha (d : ℕ) (m : ℝ) : ℝ :=
  if m * (d : ℝ) + 2 = 0 then 0 else (d : ℝ) / (m * (d : ℝ) + 2)

/-- Definitional unfolding of `bpAlpha`. -/
theorem bpAlpha_def (d : ℕ) (m : ℝ) :
    bpAlpha d m = if m * (d : ℝ) + 2 = 0 then 0 else (d : ℝ) / (m * (d : ℝ) + 2) := by rfl

/-- Evaluation of `bpAlpha` when $m d + 2 \ne 0$. -/
theorem bpAlpha_of_ne_zero {d : ℕ} {m : ℝ} (h : m * (d : ℝ) + 2 ≠ 0) :
    bpAlpha d m = (d : ℝ) / (m * (d : ℝ) + 2) := by simp [bpAlpha, h]

@[simp, grind =]
theorem bpAlpha_zero_dim (m : ℝ) : bpAlpha 0 m = 0 := by simp [bpAlpha]

/-- The Barenblatt–Pattle spatial spreading exponent $\beta = \frac{1}{m d + 2}$, guarded by $0$
when $m d + 2 = 0$. -/
def bpBeta (d : ℕ) (m : ℝ) : ℝ :=
  if m * (d : ℝ) + 2 = 0 then 0 else 1 / (m * (d : ℝ) + 2)

/-- Definitional unfolding of `bpBeta`. -/
theorem bpBeta_def (d : ℕ) (m : ℝ) :
    bpBeta d m = if m * (d : ℝ) + 2 = 0 then 0 else 1 / (m * (d : ℝ) + 2) := by rfl

/-- Evaluation of `bpBeta` when $m d + 2 \ne 0$. -/
theorem bpBeta_of_ne_zero {d : ℕ} {m : ℝ} (h : m * (d : ℝ) + 2 ≠ 0) :
    bpBeta d m = 1 / (m * (d : ℝ) + 2) := by simp [bpBeta, h]

@[simp, grind =]
theorem bpBeta_zero_dim (m : ℝ) : bpBeta 0 m = 2⁻¹ := by norm_num [bpBeta]

/-- The Barenblatt–Pattle quadratic profile coefficient $k = \frac{m}{2 \kappa (m d + 2)}$,
guarded by $0$ when $\kappa = 0$ or $m d + 2 = 0$. -/
def bpKappa (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = 0 ∨ m * (d : ℝ) + 2 = 0 then 0 else m / (2 * κ * (m * (d : ℝ) + 2))

/-- Definitional unfolding of `bpKappa`. -/
theorem bpKappa_def (d : ℕ) (m κ : ℝ) :
    bpKappa d m κ =
      if κ = 0 ∨ m * (d : ℝ) + 2 = 0 then 0 else m / (2 * κ * (m * (d : ℝ) + 2)) := by rfl

/-- Evaluation of `bpKappa` when $\kappa \ne 0$ and $m d + 2 \ne 0$. -/
theorem bpKappa_of_ne_zero {d : ℕ} {m κ : ℝ} (hκ : κ ≠ 0) (h : m * (d : ℝ) + 2 ≠ 0) :
    bpKappa d m κ = m / (2 * κ * (m * (d : ℝ) + 2)) := by simp [bpKappa, hκ, h]

@[simp, grind =]
theorem bpKappa_zero_left (d : ℕ) (κ : ℝ) : bpKappa d 0 κ = 0 := by simp [bpKappa]

@[simp, grind =]
theorem bpKappa_zero_right (d : ℕ) (m : ℝ) : bpKappa d m 0 = 0 := by simp [bpKappa]

private lemma bp_denom_pos (d : ℕ) {m : ℝ} (hm : 0 ≤ m) : 0 < m * (d : ℝ) + 2 := by
  linarith [mul_nonneg hm (Nat.cast_nonneg d)]

/-- Evaluation of `bpAlpha` for $m \ge 0$. -/
theorem bpAlpha_of_nonneg (d : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    bpAlpha d m = (d : ℝ) / (m * (d : ℝ) + 2) :=
  bpAlpha_of_ne_zero (bp_denom_pos d hm).ne'

/-- Evaluation of `bpBeta` for $m \ge 0$. -/
theorem bpBeta_of_nonneg (d : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    bpBeta d m = 1 / (m * (d : ℝ) + 2) :=
  bpBeta_of_ne_zero (bp_denom_pos d hm).ne'

/-- Evaluation of `bpKappa` for $m \ge 0$ and $\kappa \ne 0$. -/
theorem bpKappa_of_nonneg (d : ℕ) {m κ : ℝ} (hm : 0 ≤ m) (hκ : κ ≠ 0) :
    bpKappa d m κ = m / (2 * κ * (m * (d : ℝ) + 2)) :=
  bpKappa_of_ne_zero hκ (bp_denom_pos d hm).ne'

/-- Exact bridge between `bpAlpha` and `TauCeti.PDE.porousMediumAlpha` at shifted exponent
$m + 1$. -/
theorem bpAlpha_eq_porousMediumAlpha (d : ℕ) (m : ℝ) :
    bpAlpha d m = TauCeti.PDE.porousMediumAlpha d (m + 1) := by
  rw [bpAlpha_def, TauCeti.PDE.porousMediumAlpha_def,
    show (d : ℝ) * (m + 1 - 1) + 2 = m * (d : ℝ) + 2 by ring]

/-- Exact bridge between `bpBeta` and `TauCeti.PDE.porousMediumBeta` at shifted exponent
$m + 1$. -/
theorem bpBeta_eq_porousMediumBeta (d : ℕ) (m : ℝ) :
    bpBeta d m = TauCeti.PDE.porousMediumBeta d (m + 1) := by
  rw [bpBeta_def, TauCeti.PDE.porousMediumBeta_def,
    show (d : ℝ) * (m + 1 - 1) + 2 = m * (d : ℝ) + 2 by ring]

/-- Exact coordinate-scaled bridge between `bpKappa` and `TauCeti.PDE.porousMediumKappa` for
$m > 0$: $k = \frac{m + 1}{\kappa} \kappa_{d, m + 1}$. -/
theorem bpKappa_eq_mul_porousMediumKappa (d : ℕ) {m : ℝ} (hm : 0 < m) (κ : ℝ) :
    bpKappa d m κ = (m + 1) / κ * TauCeti.PDE.porousMediumKappa d (m + 1) := by
  have hd : 0 < m * (d : ℝ) + 2 := bp_denom_pos d hm.le
  have heq : (d : ℝ) * (m + 1 - 1) + 2 = m * (d : ℝ) + 2 := by ring
  have hd' : (d : ℝ) * (m + 1 - 1) + 2 ≠ 0 := heq ▸ hd.ne'
  have hm1 : m + 1 ≠ 0 := by linarith
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [bpKappa_of_ne_zero hκ hd.ne', TauCeti.PDE.porousMediumKappa_of_ne_zero hm1 hd', heq]
    field_simp; ring

/-- The scaling exponents satisfy $\alpha = d \beta$ in all dimensions. -/
theorem bpAlpha_eq_mul_bpBeta (d : ℕ) (m : ℝ) :
    bpAlpha d m = (d : ℝ) * bpBeta d m := by
  rw [bpAlpha_eq_porousMediumAlpha, bpBeta_eq_porousMediumBeta]
  exact TauCeti.PDE.porousMediumAlpha_eq_mul_beta d (m + 1)

/-- For $d \ne 0$, the spreading exponent satisfies $\beta = \alpha / d$. -/
theorem bpBeta_eq_bpAlpha_div {d : ℕ} (hd : d ≠ 0) (m : ℝ) :
    bpBeta d m = bpAlpha d m / (d : ℝ) := by
  rw [bpAlpha_eq_mul_bpBeta, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd)]

/-- For $d \ne 0$, the quadratic profile coefficient satisfies $k = \frac{m \alpha}{2 \kappa d}$. -/
theorem bpKappa_eq_mul_bpAlpha_div {d : ℕ} (hd : d ≠ 0) (m κ : ℝ) :
    bpKappa d m κ = m * bpAlpha d m / (2 * κ * (d : ℝ)) := by
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  by_cases hκ : κ = 0
  · subst hκ; simp
  · by_cases hden : m * (d : ℝ) + 2 = 0
    · simp [bpKappa, bpAlpha, hden]
    · rw [bpKappa_of_ne_zero hκ hden, bpAlpha_of_ne_zero hden]; field_simp

/-- Fundamental partition identity $\alpha m + 2 \beta = 1$ whenever $m d + 2 \ne 0$. -/
theorem bpAlpha_mul_add_two_mul_bpBeta {d : ℕ} {m : ℝ} (h : m * (d : ℝ) + 2 ≠ 0) :
    bpAlpha d m * m + 2 * bpBeta d m = 1 := by
  rw [bpAlpha_eq_porousMediumAlpha, bpBeta_eq_porousMediumBeta, mul_comm _ m]
  have h' : (d : ℝ) * (m + 1 - 1) + 2 ≠ 0 := by convert h using 1; ring
  simpa using TauCeti.PDE.sub_one_mul_porousMediumAlpha_add_two_mul_beta h'

/-- Fundamental partition identity $\alpha m + 2 \beta = 1$ for $m > 0$. -/
theorem bpAlpha_mul_add_two_mul_bpBeta_of_pos (d : ℕ) {m : ℝ} (hm : 0 < m) :
    bpAlpha d m * m + 2 * bpBeta d m = 1 :=
  bpAlpha_mul_add_two_mul_bpBeta (bp_denom_pos d hm.le).ne'

/-- Strict positivity of `bpAlpha` when $d \ge 1$ and $m > 0$. -/
theorem bpAlpha_pos {d : ℕ} {m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) : 0 < bpAlpha d m := by
  rw [bpAlpha_eq_porousMediumAlpha]
  exact TauCeti.PDE.porousMediumAlpha_pos hd (by linarith)

/-- Strict positivity of `bpBeta` when $m > 0$. -/
theorem bpBeta_pos (d : ℕ) {m : ℝ} (hm : 0 < m) : 0 < bpBeta d m := by
  rw [bpBeta_eq_porousMediumBeta]
  exact TauCeti.PDE.porousMediumBeta_pos d (by linarith)

/-- Strict positivity of `bpKappa` when $m > 0$ and $\kappa > 0$. -/
theorem bpKappa_pos (d : ℕ) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) : 0 < bpKappa d m κ := by
  rw [bpKappa_eq_mul_porousMediumKappa d hm κ]
  exact mul_pos (div_pos (by linarith) hκ) (TauCeti.PDE.porousMediumKappa_pos d (by linarith))

/-- The analytical Barenblatt–Pattle free-boundary radius
$f(t) = (C / k)^{1 / 2} t^\beta$, guarded by $0$ outside $m > 0$, $\kappa > 0$, $C > 0$, $t > 0$. -/
def bpFrontRadius (d : ℕ) (m κ C t : ℝ) : ℝ :=
  if 0 < m ∧ 0 < κ ∧ 0 < C ∧ 0 < t then
    Real.sqrt (C / bpKappa d m κ) * t ^ bpBeta d m
  else 0

/-- Definitional unfolding of `bpFrontRadius`. -/
theorem bpFrontRadius_def (d : ℕ) (m κ C t : ℝ) :
    bpFrontRadius d m κ C t =
      if 0 < m ∧ 0 < κ ∧ 0 < C ∧ 0 < t then
        Real.sqrt (C / bpKappa d m κ) * t ^ bpBeta d m
      else 0 := by rfl

@[simp, grind =]
theorem bpFrontRadius_of_pos (d : ℕ) {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    bpFrontRadius d m κ C t = Real.sqrt (C / bpKappa d m κ) * t ^ bpBeta d m := by
  simp [bpFrontRadius, hm, hκ, hC, ht]

@[simp, grind =]
theorem bpFrontRadius_of_nonpos_time (d : ℕ) (m κ C : ℝ) {t : ℝ} (ht : t ≤ 0) :
    bpFrontRadius d m κ C t = 0 := by
  simp [bpFrontRadius, not_lt.mpr ht]

/-- The Barenblatt–Pattle front radius is everywhere nonnegative. -/
theorem bpFrontRadius_nonneg (d : ℕ) (m κ C t : ℝ) : 0 ≤ bpFrontRadius d m κ C t := by
  by_cases h : 0 < m ∧ 0 < κ ∧ 0 < C ∧ 0 < t
  · rw [bpFrontRadius_of_pos d h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h.2.2.2.le _)
  · simp [bpFrontRadius, h]

/-- Strict positivity of `bpFrontRadius` in the physical regime $m > 0$, $\kappa > 0$, $C > 0$,
$t > 0$. -/
theorem bpFrontRadius_pos (d : ℕ) {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    0 < bpFrontRadius d m κ C t := by
  rw [bpFrontRadius_of_pos d hm hκ hC ht]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hC (bpKappa_pos d hm hκ))) (Real.rpow_pos_of_pos ht _)

/-- Coordinate-scaled bridge from `bpFrontRadius` to `TauCeti.PDE.barenblattRadius` for $m > 0$
and $\kappa > 0$. -/
theorem bpFrontRadius_eq_mul_barenblattRadius (d : ℕ) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (C t : ℝ) :
    bpFrontRadius d m κ C t =
      Real.sqrt (κ / (m + 1)) * TauCeti.PDE.barenblattRadius d (m + 1) C t := by
  have hm1 : 1 < m + 1 := by linarith
  by_cases hCt : 0 < C ∧ 0 < t
  · rcases hCt with ⟨hC, ht⟩
    have hκm_nn : 0 ≤ κ / (m + 1) := div_nonneg hκ.le (by linarith)
    have hpmk : 0 < TauCeti.PDE.porousMediumKappa d (m + 1) :=
      TauCeti.PDE.porousMediumKappa_pos d hm1
    rw [bpFrontRadius_of_pos d hm hκ hC ht, TauCeti.PDE.barenblattRadius_of_pos d hm1 hC ht,
      bpKappa_eq_mul_porousMediumKappa d hm κ, bpBeta_eq_porousMediumBeta, ← mul_assoc,
      ← Real.sqrt_mul hκm_nn]
    congr 2; field_simp [hκ.ne', hpmk.ne']
  · rcases not_and_or.mp hCt with hC | ht
    · simp [bpFrontRadius_def, TauCeti.PDE.barenblattRadius_def, hC]
    · rw [bpFrontRadius_of_nonpos_time _ _ _ _ (not_lt.mp ht),
        TauCeti.PDE.barenblattRadius_of_nonpos _ _ _ (not_lt.mp ht), mul_zero]

/-- Inverse coordinate-scaled bridge $\sqrt{(m + 1) / \kappa} \, f(t) = R_{d, m + 1, C}(t)$ for
$m > 0$ and $\kappa > 0$. -/
theorem sqrt_mul_bpFrontRadius_eq_barenblattRadius (d : ℕ) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (C t : ℝ) :
    Real.sqrt ((m + 1) / κ) * bpFrontRadius d m κ C t =
      TauCeti.PDE.barenblattRadius d (m + 1) C t := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hcancel : (m + 1) / κ * (κ / (m + 1)) = 1 := by field_simp [hm1_pos.ne', hκ.ne']
  rw [bpFrontRadius_eq_mul_barenblattRadius d hm hκ, ← mul_assoc,
    ← Real.sqrt_mul (div_nonneg hm1_pos.le hκ.le), hcancel, Real.sqrt_one, one_mul]

/-- Time derivative of the analytical Barenblatt–Pattle front radius:
$f'(t) = \frac{\beta}{t} f(t)$ for $m > 0$, $\kappa > 0$, $C > 0$, and $t > 0$. -/
theorem hasDerivAt_bpFrontRadius (d : ℕ) {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    HasDerivAt (bpFrontRadius d m κ C) (bpBeta d m / t * bpFrontRadius d m κ C t) t := by
  set a := Real.sqrt (C / bpKappa d m κ)
  set β := bpBeta d m
  have hrpow : HasDerivAt (fun s : ℝ ↦ a * s ^ β) (a * (β * t ^ (β - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).const_mul a
  have heq : bpFrontRadius d m κ C =ᶠ[𝓝 t] fun s : ℝ ↦ a * s ^ β := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact bpFrontRadius_of_pos d hm hκ hC hs
  have hval : a * (β * t ^ (β - 1)) = β / t * bpFrontRadius d m κ C t := by
    rw [bpFrontRadius_of_pos d hm hκ hC ht, Real.rpow_sub ht, Real.rpow_one]
    dsimp only [a, β]; ring
  exact hval ▸ hrpow.congr_of_eventuallyEq heq

/-- Explicit `deriv` formula for the analytical front radius $f(t)$ when $m > 0$, $\kappa > 0$,
$C > 0$, and $t > 0$. -/
theorem deriv_bpFrontRadius (d : ℕ) {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    deriv (bpFrontRadius d m κ C) t = bpBeta d m / t * bpFrontRadius d m κ C t :=
  (hasDerivAt_bpFrontRadius d hm hκ hC ht).deriv

/-! ### Barenblatt–Pattle solution, support, interface, PDE, and mass conservation -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Barenblatt–Pattle analytical solution
$u_{\mathrm{BP}}(x, t) = t^{-\alpha} ((C - k \|x\|^2 t^{-2\beta})^+)^{1 / m}$ of
$\partial_t u = \nabla \cdot (\kappa u^m \nabla u)$ on a real inner product space $E$
($d = \mathrm{finrank}_{\mathbb{R}} E$), guarded by $0$ outside finite dimension or outside
$m > 0$, $\kappa > 0$, $t > 0$. -/
def barenblattPattleSol (m κ C t : ℝ) (x : E) : ℝ :=
  have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t)
  if FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t then
    t ^ (-bpAlpha (Module.finrank ℝ E) m) *
      max (C - bpKappa (Module.finrank ℝ E) m κ * ‖x‖ ^ 2 *
        t ^ (-(2 * bpBeta (Module.finrank ℝ E) m))) 0 ^ (1 / m)
  else 0

/-- Definitional unfolding of `barenblattPattleSol`. -/
theorem barenblattPattleSol_def (m κ C t : ℝ) (x : E) :
    barenblattPattleSol m κ C t x =
      (have := Classical.propDecidable (FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t)
      if FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t then
        t ^ (-bpAlpha (Module.finrank ℝ E) m) *
          max (C - bpKappa (Module.finrank ℝ E) m κ * ‖x‖ ^ 2 *
            t ^ (-(2 * bpBeta (Module.finrank ℝ E) m))) 0 ^ (1 / m)
      else 0) := by rfl

private lemma barenblattPattleSol_of_not {m κ C t : ℝ} (x : E)
    (h : ¬ (FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t)) :
    barenblattPattleSol m κ C t x = 0 := by
  simp [barenblattPattleSol, h]

@[simp, grind =]
theorem barenblattPattleSol_of_nonpos_time (m κ C : ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    barenblattPattleSol m κ C t x = 0 :=
  barenblattPattleSol_of_not x fun h ↦ not_lt.mpr ht h.2.2.2

@[simp, grind =]
theorem barenblattPattleSol_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E)
    (m κ C t : ℝ) (x : E) :
    barenblattPattleSol m κ C t x = 0 :=
  barenblattPattleSol_of_not x fun h ↦ hE h.1

@[simp, grind =]
theorem barenblattPattleSol_of_pos [FiniteDimensional ℝ E] {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (C : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    barenblattPattleSol m κ C t x =
      t ^ (-bpAlpha (Module.finrank ℝ E) m) *
        max (C - bpKappa (Module.finrank ℝ E) m κ * ‖x‖ ^ 2 *
          t ^ (-(2 * bpBeta (Module.finrank ℝ E) m))) 0 ^ (1 / m) := by
  simp [barenblattPattleSol, hm, hκ, ht, ‹FiniteDimensional ℝ E›]

/-- Exact coordinate-scaled bridge between `barenblattPattleSol` and
`TauCeti.PDE.barenblattProfile` for $m > 0$ and $\kappa > 0$. -/
theorem barenblattPattleSol_eq_barenblattProfile {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (C t : ℝ) (x : E) :
    barenblattPattleSol m κ C t x =
      TauCeti.PDE.barenblattProfile (m + 1) C t (Real.sqrt ((m + 1) / κ) • x) := by
  by_cases hE : FiniteDimensional ℝ E
  · let _ := hE
    by_cases ht : 0 < t
    · rw [barenblattPattleSol_of_pos hm hκ C ht x,
        TauCeti.PDE.barenblattProfile_of_pos (m + 1) C ht,
        bpAlpha_eq_porousMediumAlpha, bpBeta_eq_porousMediumBeta,
        bpKappa_eq_mul_porousMediumKappa _ hm κ, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith) hκ.le),
        show 1 / (m + 1 - 1) = 1 / m by ring]
      congr 3; ring
    · rw [barenblattPattleSol_of_nonpos_time m κ C (not_lt.mp ht),
        TauCeti.PDE.barenblattProfile_of_nonpos (m + 1) C (not_lt.mp ht)]
  · rw [barenblattPattleSol_of_not_finiteDimensional hE,
      TauCeti.PDE.barenblattProfile_of_not_finiteDimensional hE]

/-- The Barenblatt–Pattle solution is everywhere nonnegative. -/
theorem barenblattPattleSol_nonneg (m κ C t : ℝ) (x : E) :
    0 ≤ barenblattPattleSol m κ C t x := by
  classical
  by_cases h : FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ ∧ 0 < t
  · simp only [barenblattPattleSol, h, and_self, ↓reduceIte]
    exact mul_nonneg (Real.rpow_nonneg h.2.2.2.le _) (Real.rpow_nonneg (le_max_right _ _) _)
  · exact (barenblattPattleSol_of_not x h).ge

/-- Every spatial slice $x \mapsto u_{\mathrm{BP}}(x, t)$ is continuous on $E$. -/
theorem continuous_barenblattPattleSol (m κ C t : ℝ) :
    Continuous (barenblattPattleSol (E := E) m κ C t) := by
  by_cases h : FiniteDimensional ℝ E ∧ 0 < m ∧ 0 < κ
  · rcases h with ⟨hE, hm, hκ⟩
    let _ := hE
    have hfn : barenblattPattleSol (E := E) m κ C t = fun x ↦
        TauCeti.PDE.barenblattProfile (m + 1) C t (Real.sqrt ((m + 1) / κ) • x) :=
      funext (barenblattPattleSol_eq_barenblattProfile hm hκ C t)
    rw [hfn]
    exact (TauCeti.PDE.continuous_barenblattProfile (by linarith) C t).comp
      (continuous_const.smul continuous_id)
  · rw [show barenblattPattleSol (E := E) m κ C t = 0 from
      funext fun x ↦ barenblattPattleSol_of_not x fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩]
    exact continuous_zero

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Self-similar scaling of `barenblattPattleSol`: for $\lambda > 0$ and $t > 0$,
$u_{\mathrm{BP}}(\lambda^\beta x, \lambda t) = \lambda^{-\alpha} u_{\mathrm{BP}}(x, t)$. -/
theorem barenblattPattleSol_mul_smul (m κ C : ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (x : E) :
    barenblattPattleSol m κ C (lam * t)
        (lam ^ bpBeta (Module.finrank ℝ E) m • x) =
      lam ^ (-bpAlpha (Module.finrank ℝ E) m) * barenblattPattleSol m κ C t x := by
  by_cases hmκ : 0 < m ∧ 0 < κ
  · rw [barenblattPattleSol_eq_barenblattProfile hmκ.1 hmκ.2,
      barenblattPattleSol_eq_barenblattProfile hmκ.1 hmκ.2,
      bpAlpha_eq_porousMediumAlpha, bpBeta_eq_porousMediumBeta, smul_comm]
    exact TauCeti.PDE.barenblattProfile_mul_smul (m + 1) C hlam ht _
  · rw [barenblattPattleSol_of_not _ fun h ↦ hmκ ⟨h.2.1, h.2.2.1⟩,
      barenblattPattleSol_of_not _ fun h ↦ hmκ ⟨h.2.1, h.2.2.1⟩, mul_zero]

/-- Positivity ball characterization: for $m > 0$, $\kappa > 0$, $C > 0$, and $t > 0$,
$u_{\mathrm{BP}}(x, t) > 0$ if and only if $\|x\| < f(t)$. -/
theorem barenblattPattleSol_pos_iff {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) (x : E) :
    0 < barenblattPattleSol m κ C t x ↔
      ‖x‖ < bpFrontRadius (Module.finrank ℝ E) m κ C t := by
  have hc_pos : 0 < Real.sqrt ((m + 1) / κ) := Real.sqrt_pos.mpr (div_pos (by linarith) hκ)
  rw [barenblattPattleSol_eq_barenblattProfile hm hκ,
    TauCeti.PDE.barenblattProfile_pos_iff (by linarith) hC ht, norm_smul,
    Real.norm_of_nonneg hc_pos.le, ← sqrt_mul_bpFrontRadius_eq_barenblattRadius _ hm hκ,
    mul_lt_mul_iff_right₀ hc_pos]

/-- Strict positivity of `barenblattPattleSol` at the origin $0 \in E$ for $m > 0$, $\kappa > 0$,
$C > 0$, and $t > 0$. -/
theorem barenblattPattleSol_zero_pos {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    0 < barenblattPattleSol (E := E) m κ C t 0 := by
  rw [barenblattPattleSol_pos_iff hm hκ hC ht 0, norm_zero]
  exact bpFrontRadius_pos _ hm hκ hC ht

/-- Algebraic support of $x \mapsto u_{\mathrm{BP}}(x, t)$ (the phase region
$\mathcal{P}_{u_{\mathrm{BP}}(t)}$): for $m > 0$, $\kappa > 0$, $C > 0$, and $t > 0$, it equals
the open ball $B_{f(t)}(0)$. -/
theorem support_barenblattPattleSol {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    Function.support (barenblattPattleSol (E := E) m κ C t) =
      ball 0 (bpFrontRadius (Module.finrank ℝ E) m κ C t) := by
  ext x
  rw [Function.mem_support, mem_ball_zero_iff, ← barenblattPattleSol_pos_iff hm hκ hC ht x]
  exact ⟨fun hne ↦ lt_of_le_of_ne (barenblattPattleSol_nonneg m κ C t x) hne.symm, ne_of_gt⟩

/-- Topological support of $x \mapsto u_{\mathrm{BP}}(x, t)$: for $m > 0$, $\kappa > 0$, $C > 0$,
and $t > 0$, it equals the closed ball $\overline{B}_{f(t)}(0)$. -/
theorem tsupport_barenblattPattleSol {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    tsupport (barenblattPattleSol (E := E) m κ C t) =
      closedBall 0 (bpFrontRadius (Module.finrank ℝ E) m κ C t) := by
  rw [tsupport, support_barenblattPattleSol hm hκ hC ht,
    closure_ball 0 (bpFrontRadius_pos _ hm hκ hC ht).ne']

/-- Exact spherical free-boundary interface $\Gamma(u_{\mathrm{BP}}(t)) = \partial \mathcal{P}$:
for $m > 0$, $\kappa > 0$, $C > 0$, and $t > 0$, the topological frontier of the support of
$u_{\mathrm{BP}}(\cdot, t)$ is $\{x \in E \mid \|x\| = f(t)\}$. -/
theorem frontier_support_barenblattPattleSol {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) :
    frontier (Function.support (barenblattPattleSol (E := E) m κ C t)) =
      {x : E | ‖x‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t} := by
  rw [support_barenblattPattleSol hm hκ hC ht,
    frontier_ball 0 (bpFrontRadius_pos _ hm hκ hC ht).ne']
  ext x; simp

/-- Compact spatial support of `barenblattPattleSol` on any finite-dimensional real inner product
space. -/
theorem hasCompactSupport_barenblattPattleSol (m κ C t : ℝ) :
    HasCompactSupport (barenblattPattleSol (E := E) m κ C t) := by
  by_cases hmκ : 0 < m ∧ 0 < κ
  · rw [show barenblattPattleSol (E := E) m κ C t = fun x ↦
      TauCeti.PDE.barenblattProfile (m + 1) C t (Real.sqrt ((m + 1) / κ) • x) from
      funext (barenblattPattleSol_eq_barenblattProfile hmκ.1 hmκ.2 C t)]
    have hc_ne : Real.sqrt ((m + 1) / κ) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (by linarith [hmκ.1]) hmκ.2)).ne'
    exact (TauCeti.PDE.hasCompactSupport_barenblattProfile (by linarith [hmκ.1]) C t
      ).comp_homeomorph (Homeomorph.smul (Units.mk0 _ hc_ne))
  · rw [show barenblattPattleSol (E := E) m κ C t = 0 from
      funext fun x ↦ barenblattPattleSol_of_not x fun h ↦ hmκ ⟨h.2.1, h.2.2.1⟩]
    exact HasCompactSupport.zero

/-- Haar $L^1$ integrability of every spatial slice $x \mapsto u_{\mathrm{BP}}(x, t)$. -/
theorem integrable_barenblattPattleSol [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (m κ C t : ℝ) :
    Integrable (barenblattPattleSol (E := E) m κ C t) μ :=
  (continuous_barenblattPattleSol m κ C t).integrable_of_hasCompactSupport
    (hasCompactSupport_barenblattPattleSol m κ C t)

/-- Exact Haar mass conservation for the Barenblatt–Pattle solution: for every $t > 0$,
$\int_E u_{\mathrm{BP}}(x, t) \, d\mu(x) = \int_E u_{\mathrm{BP}}(x, 1) \, d\mu(x)$. -/
theorem integral_barenblattPattleSol_eq_one_time [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (m κ C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, barenblattPattleSol m κ C t x ∂μ = ∫ x, barenblattPattleSol m κ C 1 x ∂μ := by
  by_cases hmκ : 0 < m ∧ 0 < κ
  · set c := Real.sqrt ((m + 1) / κ)
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    simp_rw [barenblattPattleSol_eq_barenblattProfile hmκ.1 hmκ.2]
    rw [Measure.integral_comp_smul_of_nonneg μ
        (TauCeti.PDE.barenblattProfile (E := E) (m + 1) C t) c (hR := hc),
      Measure.integral_comp_smul_of_nonneg μ
        (TauCeti.PDE.barenblattProfile (E := E) (m + 1) C 1) c (hR := hc),
      TauCeti.PDE.integral_barenblattProfile_eq_one_time (mu := μ) (m + 1) C ht]
  · have hzero : ∀ s : ℝ, barenblattPattleSol (E := E) m κ C s = 0 := fun s ↦
      funext fun x ↦ barenblattPattleSol_of_not x fun h ↦ hmκ ⟨h.2.1, h.2.2.1⟩
    rw [hzero t, hzero 1]

/-- Strict positivity of total Haar mass for $m > 0$, $\kappa > 0$, $C > 0$, and $t > 0$. -/
theorem integral_barenblattPattleSol_pos [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) :
    0 < ∫ x, barenblattPattleSol m κ C t x ∂μ :=
  (continuous_barenblattPattleSol m κ C t).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_barenblattPattleSol m κ C t)
    (barenblattPattleSol_nonneg m κ C t) (barenblattPattleSol_zero_pos (E := E) hm hκ hC ht).ne'

/-- Exact Porous Medium Equation inside the positivity cone: for $m > 0$, $\kappa > 0$, $C > 0$,
$t > 0$, and $\|x\| < f(t)$,
$\partial_t u_{\mathrm{BP}}(x, t) = \frac{\kappa}{m + 1} \Delta(u_{\mathrm{BP}}^{m + 1})(x)$. -/
theorem deriv_barenblattPattleSol_eq_laplacian_rpow {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) {x : E}
    (hx : ‖x‖ < bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    deriv (fun s ↦ barenblattPattleSol m κ C s x) t =
      κ / (m + 1) * Δ (fun y : E ↦ barenblattPattleSol m κ C t y ^ (m + 1)) x := by
  have hm1_gt : 1 < m + 1 := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  set c := Real.sqrt ((m + 1) / κ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hm1_pos hκ)
  have hcx : ‖c • x‖ < TauCeti.PDE.barenblattRadius (Module.finrank ℝ E) (m + 1) C t := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
      ← sqrt_mul_bpFrontRadius_eq_barenblattRadius _ hm hκ]
    exact mul_lt_mul_of_pos_left hx hc_pos
  have htime : (fun s ↦ barenblattPattleSol m κ C s x) =
      fun s ↦ TauCeti.PDE.barenblattProfile (m + 1) C s (c • x) :=
    funext fun s ↦ barenblattPattleSol_eq_barenblattProfile hm hκ C s x
  have hspace : (fun y : E ↦ barenblattPattleSol m κ C t y ^ (m + 1)) =
      fun y : E ↦ (fun z : E ↦ TauCeti.PDE.barenblattProfile (m + 1) C t z ^ (m + 1)) (c • y) :=
    funext fun y ↦ by rw [barenblattPattleSol_eq_barenblattProfile hm hκ C t y]
  rw [htime, TauCeti.PDE.deriv_barenblattProfile_eq_laplacian_rpow hm1_gt hC ht hcx, hspace,
    congrFun (TauCeti.laplacian_comp_smul_right c
      (fun z : E ↦ TauCeti.PDE.barenblattProfile (m + 1) C t z ^ (m + 1))) x,
    smul_eq_mul, ← mul_assoc, Real.sq_sqrt (div_nonneg hm1_pos.le hκ.le)]
  have hcancel : κ / (m + 1) * ((m + 1) / κ) = 1 := by field_simp [hm1_pos.ne', hκ.ne']
  rw [hcancel, one_mul]

/-- Darcy velocity identity inside the positivity cone: for $m > 0$, $\kappa > 0$, $C > 0$, $t > 0$,
and $\|x\| < f(t)$, the Darcy velocity $-\kappa \nabla(u_{\mathrm{BP}}^m / m)(x)$ equals
$\frac{\beta}{t} x$. -/
theorem gradient_barenblattPattleSol_rpow_div {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) {x : E}
    (hx : ‖x‖ < bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    -κ • ∇ (fun y : E ↦ barenblattPattleSol m κ C t y ^ m / m) x =
      (bpBeta (Module.finrank ℝ E) m / t) • x := by
  set d := Module.finrank ℝ E
  set α := bpAlpha d m
  set β := bpBeta d m
  set k := bpKappa d m κ
  have hopen : IsOpen (ball (0 : E) (bpFrontRadius d m κ C t)) := isOpen_ball
  have hx_mem : x ∈ ball (0 : E) (bpFrontRadius d m κ C t) := by simpa using hx
  have heq : (fun y : E ↦ barenblattPattleSol m κ C t y ^ m / m) =ᶠ[𝓝 x]
      fun y : E ↦ t ^ (-α * m) / m * C - t ^ (-α * m) / m * k * t ^ (-(2 * β)) * ‖y‖ ^ 2 := by
    filter_upwards [hopen.mem_nhds hx_mem] with y hy
    have hy_pos : 0 < barenblattPattleSol m κ C t y :=
      (barenblattPattleSol_pos_iff hm hκ hC ht y).mpr (by simpa using hy)
    rw [barenblattPattleSol_of_pos hm hκ C ht y] at hy_pos ⊢
    have hcore_nn : 0 ≤ C - k * ‖y‖ ^ 2 * t ^ (-(2 * β)) := by
      by_contra hneg
      rw [max_eq_right (le_of_not_ge hneg), Real.zero_rpow (one_div_ne_zero hm.ne'),
        mul_zero] at hy_pos
      exact lt_irrefl 0 hy_pos
    rw [max_eq_left hcore_nn,
      Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hcore_nn _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hcore_nn, one_div_mul_cancel hm.ne', Real.rpow_one]
    ring
  set a₁ : ℝ := t ^ (-α * m) / m * C
  set a₂ : ℝ := t ^ (-α * m) / m * k * t ^ (-(2 * β))
  have hfderiv_quad : HasFDerivAt (fun y : E ↦ a₁ - a₂ * ‖y‖ ^ 2)
      ((-2 * a₂) • toDual ℝ E x) x := by
    convert (hasFDerivAt_const a₁ x).sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a₂)
      using 1
    ext w; simp [innerSL_apply_apply]; ring
  have hfderiv : fderiv ℝ (fun y : E ↦ barenblattPattleSol m κ C t y ^ m / m) x =
      toDual ℝ E ((-2 * a₂) • x) := by
    rw [(hfderiv_quad.congr_of_eventuallyEq heq).fderiv, map_smul]
  have hgrad : ∇ (fun y : E ↦ barenblattPattleSol m κ C t y ^ m / m) x = (-2 * a₂) • x :=
    (toDual ℝ E).injective (by rw [toDual_gradient, hfderiv])
  rw [hgrad, smul_smul]
  congr 1
  have ht_pow : t ^ (-α * m) * t ^ (-(2 * β)) = t⁻¹ := by
    rw [← Real.rpow_add ht,
      show -α * m + -(2 * β) = -1 by linarith [bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm],
      Real.rpow_neg_one]
  have hk_rel : 2 * κ * k / m = β := by
    have hden : 0 < m * (d : ℝ) + 2 := bp_denom_pos d hm.le
    dsimp only [k, β]
    rw [bpKappa_of_ne_zero hκ.ne' hden.ne', bpBeta_of_ne_zero hden.ne']
    field_simp [hm.ne', hκ.ne', hden.ne']
  calc -κ * (-2 * a₂)
      = (2 * κ * k / m) * (t ^ (-α * m) * t ^ (-(2 * β))) := by dsimp only [a₂]; ring
    _ = β / t := by rw [hk_rel, ht_pow, div_eq_mul_inv]

/-- Darcy interface velocity limit (`eq:intVelocity`): as $x$ in the positive phase
$\mathcal{P}_{u_{\mathrm{BP}}(t)}$ approaches any interface point $x_0$ with $\|x_0\| = f(t)$,
$-\kappa \nabla(u_{\mathrm{BP}}^m / m)(x) \to \frac{\beta}{t} x_0$, whose norm equals the front
expansion speed $f'(t)$. -/
theorem tendsto_darcyVelocity_barenblattPattleSol_frontier {m κ C t : ℝ} (hm : 0 < m)
    (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) {x₀ : E}
    (hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    Tendsto (fun x : E ↦ -κ • ∇ (fun y : E ↦ barenblattPattleSol m κ C t y ^ m / m) x)
        (𝓝[{x : E | 0 < barenblattPattleSol m κ C t x}] x₀)
        (𝓝 ((bpBeta (Module.finrank ℝ E) m / t) • x₀)) ∧
      ‖(bpBeta (Module.finrank ℝ E) m / t) • x₀‖ =
        deriv (bpFrontRadius (Module.finrank ℝ E) m κ C) t := by
  set d := Module.finrank ℝ E
  refine ⟨?_, ?_⟩
  · refine (((continuous_const.smul continuous_id).continuousAt (x := x₀)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (gradient_barenblattPattleSol_rpow_div hm hκ hC ht
      ((barenblattPattleSol_pos_iff hm hκ hC ht x).mp hx)).symm
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (bpBeta_pos d hm).le ht.le), hx₀,
      deriv_bpFrontRadius d hm hκ hC ht]

end FiniteDimensional

/-! ### Regularity trichotomy across the free boundary ($m > 1$, $0 < m < 1$, and $m = 1$) -/

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ max w 0 ^ p) (p * max z 0 ^ (p - 1)) z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have heq : (fun w : ℝ ↦ max w 0 ^ p) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hz] with w hw
      rw [max_eq_right hw.le, Real.zero_rpow hp0.ne']
    rw [max_eq_right hz.le, Real.zero_rpow hp1.ne', mul_zero]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, Real.zero_rpow hp1.ne', mul_zero, hasDerivAt_iff_tendsto]
    have htend : Tendsto (fun w : ℝ ↦ |w| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).tendsto 0
    refine squeeze_zero (fun w ↦ by positivity) (fun w ↦ ?_) htend
    simp only [sub_zero, max_self, Real.zero_rpow hp0.ne', smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_max_right w 0) p)]
    by_cases hw : w = 0
    · simp [hw, Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne']
    · have habs_pos : 0 < |w| := abs_pos.mpr hw
      have hmax_le : max w 0 ^ p ≤ |w| ^ p :=
        Real.rpow_le_rpow (le_max_right w 0) (max_le (le_abs_self w) (abs_nonneg w)) hp0.le
      calc |w|⁻¹ * max w 0 ^ p ≤ |w|⁻¹ * |w| ^ p :=
            mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr habs_pos.le)
        _ = |w| ^ (-1 : ℝ) * |w| ^ p := by rw [Real.rpow_neg_one]
        _ = |w| ^ (p - 1) := by rw [← Real.rpow_add habs_pos]; ring_nf
  · have heq : (fun w : ℝ ↦ max w 0 ^ p) =ᶠ[𝓝 z] fun w : ℝ ↦ w ^ p := by
      filter_upwards [lt_mem_nhds hz] with w hw
      rw [max_eq_left hw.le]
    rw [max_eq_left hz.le]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).congr_of_eventuallyEq heq

private lemma contDiff_one_max_zero_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun w : ℝ ↦ max w 0 ^ p) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ max w 0 ^ p) (p * max z 0 ^ (p - 1)) z :=
    hasDerivAt_max_zero_rpow hp
  refine contDiff_one_iff_deriv.mpr ⟨fun z ↦ (hderiv z).differentiableAt, ?_⟩
  rw [show deriv (fun w : ℝ ↦ max w 0 ^ p) = fun z : ℝ ↦ p * max z 0 ^ (p - 1) from
    funext fun z ↦ (hderiv z).deriv]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le)

/-- Global spatial $C^1$ regularity in the sub-linear diffusivity regime $0 < m < 1$: for every
$\kappa, C, t \in \mathbb{R}$, the spatial profile $x \mapsto u_{\mathrm{BP}}(x, t)$ belongs to
$C^1(E, \mathbb{R})$. -/
theorem contDiff_barenblattPattleSol_spatial_of_lt_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (κ C t : ℝ) :
    ContDiff ℝ 1 (barenblattPattleSol (E := E) m κ C t) := by
  by_cases h : FiniteDimensional ℝ E ∧ 0 < κ ∧ 0 < t
  · rcases h with ⟨hE, hκ, ht⟩
    let _ := hE
    rw [show barenblattPattleSol (E := E) m κ C t = fun x : E ↦
        t ^ (-bpAlpha (Module.finrank ℝ E) m) *
          (fun w : ℝ ↦ max w 0 ^ (1 / m))
            (C - bpKappa (Module.finrank ℝ E) m κ * ‖x‖ ^ 2 *
              t ^ (-(2 * bpBeta (Module.finrank ℝ E) m))) from
      funext (barenblattPattleSol_of_pos hm0 hκ C ht)]
    have hφ : ContDiff ℝ 1 (fun x : E ↦
        C - bpKappa (Module.finrank ℝ E) m κ * ‖x‖ ^ 2 *
          t ^ (-(2 * bpBeta (Module.finrank ℝ E) m))) :=
      (contDiff_const.sub
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).mul contDiff_const)).of_le le_top
    exact contDiff_const.mul ((contDiff_one_max_zero_rpow ((one_lt_div hm0).mpr hm1)).comp hφ)
  · rw [show barenblattPattleSol (E := E) m κ C t = fun _ ↦ (0 : ℝ) from
      funext fun x ↦ barenblattPattleSol_of_not x fun h' ↦ h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩]
    exact contDiff_const

/-- Joint space-time $C^1$ regularity on $E \times (0, \infty)$ when $0 < m < 1$, matching
$\mathcal{C}^1(\Omega \times [t_0, T])$ for every $t_0 > 0$. -/
theorem contDiffOn_barenblattPattleSol_spacetime_of_lt_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (κ C : ℝ) :
    ContDiffOn ℝ 1 (fun p : E × ℝ ↦ barenblattPattleSol m κ C p.2 p.1)
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
  by_cases h : FiniteDimensional ℝ E ∧ 0 < κ
  · rcases h with ⟨hE, hκ⟩
    let _ := hE
    set S : Set (E × ℝ) := Set.univ ×ˢ Ioi (0 : ℝ)
    set α := bpAlpha (Module.finrank ℝ E) m
    set β := bpBeta (Module.finrank ℝ E) m
    set k := bpKappa (Module.finrank ℝ E) m κ
    have hsnd_ne : ∀ p ∈ S, p.2 ≠ 0 := fun p hpS ↦ (Set.mem_Ioi.mp hpS.2).ne'
    have ht_pow1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ p.2 ^ (-α)) S :=
      contDiff_snd.contDiffOn.rpow_const_of_ne hsnd_ne
    have ht_pow2 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ p.2 ^ (-(2 * β))) S :=
      contDiff_snd.contDiffOn.rpow_const_of_ne hsnd_ne
    have hnorm_sq : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ ‖p.1‖ ^ 2) S :=
      (((contDiff_norm_sq ℝ).comp contDiff_fst).of_le le_top).contDiffOn
    have hφ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ C - k * ‖p.1‖ ^ 2 * p.2 ^ (-(2 * β))) S :=
      contDiffOn_const.sub ((contDiffOn_const.mul hnorm_sq).mul ht_pow2)
    exact (ht_pow1.mul
      ((contDiff_one_max_zero_rpow ((one_lt_div hm0).mpr hm1)).comp_contDiffOn hφ)).congr
      fun p hpS ↦ barenblattPattleSol_of_pos hm0 hκ C hpS.2 p.1
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun p _ ↦
      barenblattPattleSol_of_not p.1 fun h' ↦ h ⟨h'.1, h'.2.2.1⟩

section FiniteDimensionalTrichotomy

variable [FiniteDimensional ℝ E]

/-- Pointwise spatial $1 / m$-Hölder estimate for `barenblattPattleSol` when $m \ge 1$,
$\kappa > 0$, $C > 0$, and $t > 0$. -/
theorem abs_barenblattPattleSol_sub_le {m κ C t : ℝ} (hm : 1 ≤ m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) (x y : E) :
    |barenblattPattleSol m κ C t x - barenblattPattleSol m κ C t y| ≤
      t ^ (-bpAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (C * bpKappa (Module.finrank ℝ E) m κ) *
          t ^ (-bpBeta (Module.finrank ℝ E) m)) ^ (1 / m) *
        ‖x - y‖ ^ (1 / m) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  set d := Module.finrank ℝ E
  set c := Real.sqrt ((m + 1) / κ)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  rw [barenblattPattleSol_eq_barenblattProfile hm0 hκ C t x,
    barenblattPattleSol_eq_barenblattProfile hm0 hκ C t y]
  have hm2 : 2 ≤ m + 1 := by linarith
  have hbase := TauCeti.PDE.abs_barenblattProfile_sub_le hm2 hC ht (c • x) (c • y)
  rw [show 1 / (m + 1 - 1) = 1 / m by ring, ← bpAlpha_eq_porousMediumAlpha,
    ← bpBeta_eq_porousMediumBeta, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_nn,
    Real.mul_rpow hc_nn (norm_nonneg (x - y))] at hbase
  have hpmk_nn : 0 ≤ TauCeti.PDE.porousMediumKappa d (m + 1) :=
    (TauCeti.PDE.porousMediumKappa_pos d (by linarith)).le
  have hsqrt_id : Real.sqrt (C * TauCeti.PDE.porousMediumKappa d (m + 1)) * c =
      Real.sqrt (C * bpKappa d m κ) := by
    rw [bpKappa_eq_mul_porousMediumKappa d hm0 κ, ← Real.sqrt_mul (mul_nonneg hC.le hpmk_nn)]
    congr 1; ring
  have hfactor :
      (2 * Real.sqrt (C * TauCeti.PDE.porousMediumKappa d (m + 1)) *
          t ^ (-bpBeta d m)) ^ (1 / m) * c ^ (1 / m) =
        (2 * Real.sqrt (C * bpKappa d m κ) * t ^ (-bpBeta d m)) ^ (1 / m) := by
    rw [← Real.mul_rpow (by positivity) hc_nn, ← hsqrt_id]; congr 1; ring
  calc |TauCeti.PDE.barenblattProfile (m + 1) C t (c • x) -
          TauCeti.PDE.barenblattProfile (m + 1) C t (c • y)|
      ≤ t ^ (-bpAlpha d m) *
          ((2 * Real.sqrt (C * TauCeti.PDE.porousMediumKappa d (m + 1)) *
            t ^ (-bpBeta d m)) ^ (1 / m) * c ^ (1 / m)) *
          ‖x - y‖ ^ (1 / m) := by linarith
    _ = t ^ (-bpAlpha d m) *
          (2 * Real.sqrt (C * bpKappa d m κ) * t ^ (-bpBeta d m)) ^ (1 / m) *
          ‖x - y‖ ^ (1 / m) := by rw [hfactor]

/-- Global spatial `HolderWith` regularity of `barenblattPattleSol` with exponent $1 / m$ for
$m \ge 1$, $\kappa > 0$, $C > 0$, and $t > 0$. -/
theorem holderWith_barenblattPattleSol {m κ C t : ℝ} (hm : 1 ≤ m) (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    HolderWith
      (t ^ (-bpAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (C * bpKappa (Module.finrank ℝ E) m κ) *
          t ^ (-bpBeta (Module.finrank ℝ E) m)) ^ (1 / m)).toNNReal
      (1 / m).toNNReal
      (barenblattPattleSol (E := E) m κ C t) := fun x y ↦ by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hγ : 0 ≤ 1 / m := div_nonneg zero_le_one hm0.le
  have hK : 0 ≤ t ^ (-bpAlpha (Module.finrank ℝ E) m) *
      (2 * Real.sqrt (C * bpKappa (Module.finrank ℝ E) m κ) *
        t ^ (-bpBeta (Module.finrank ℝ E) m)) ^ (1 / m) := by positivity
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hγ,
    ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hK,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hγ, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (abs_barenblattPattleSol_sub_le hm hκ hC ht x y)

/-- Global spatial Lipschitz continuity of `barenblattPattleSol` at $m = 1$ for $\kappa > 0$,
$C > 0$, and $t > 0$. -/
theorem lipschitzWith_barenblattPattleSol_one {κ C t : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (ht : 0 < t) :
    LipschitzWith
      (t ^ (-bpAlpha (Module.finrank ℝ E) 1) *
        (2 * Real.sqrt (C * bpKappa (Module.finrank ℝ E) 1 κ) *
          t ^ (-bpBeta (Module.finrank ℝ E) 1))).toNNReal
      (barenblattPattleSol (E := E) 1 κ C t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := abs_barenblattPattleSol_sub_le le_rfl hκ hC ht x y
  simp only [div_self one_ne_zero, Real.rpow_one] at h
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact h

/-- Free-boundary non-differentiability for $m > 1$: at every point $x_0 \in E$ on the interface
$\|x_0\| = f(t)$ ($\kappa > 0$, $C > 0$, $t > 0$), $x \mapsto u_{\mathrm{BP}}(x, t)$ is not
Fréchet differentiable at $x_0$. -/
theorem not_differentiableAt_barenblattPattleSol_of_norm_eq {m κ C t : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) {x₀ : E}
    (hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    ¬ DifferentiableAt ℝ (barenblattPattleSol m κ C t) x₀ := by
  intro hdf
  have hm0 : 0 < m := zero_lt_one.trans hm
  set c := Real.sqrt ((m + 1) / κ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) hκ)
  have hprof : TauCeti.PDE.barenblattProfile (E := E) (m + 1) C t =
      fun y : E ↦ barenblattPattleSol m κ C t (c⁻¹ • y) := by
    ext y
    rw [barenblattPattleSol_eq_barenblattProfile hm0 hκ C t (c⁻¹ • y), smul_smul,
      mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hdf_prof : DifferentiableAt ℝ (TauCeti.PDE.barenblattProfile (m + 1) C t) (c • x₀) := by
    rw [hprof]
    have hpt : c⁻¹ • (c • x₀) = x₀ := inv_smul_smul₀ hc_pos.ne' x₀
    exact (hpt ▸ hdf).comp (c • x₀) (differentiable_id.const_smul c⁻¹).differentiableAt
  have hnorm_cx₀ : ‖c • x₀‖ = TauCeti.PDE.barenblattRadius (Module.finrank ℝ E) (m + 1) C t := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hx₀,
      sqrt_mul_bpFrontRadius_eq_barenblattRadius _ hm0 hκ]
  exact TauCeti.PDE.not_differentiableAt_barenblattProfile_of_norm_eq (by linarith) hC ht
    hnorm_cx₀ hdf_prof

/-- Non-vacuous free-boundary singularity witness on any nontrivial finite-dimensional real inner
product space $E$: for $m > 1$, $\kappa > 0$, $C > 0$, and $t > 0$, there exists $x_0 \in E$ with
$\|x_0\| = f(t)$ where $x \mapsto u_{\mathrm{BP}}(x, t)$ fails to be Fréchet differentiable. -/
theorem exists_norm_eq_bpFrontRadius_and_not_differentiableAt [Nontrivial E] {m κ C t : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) :
    ∃ x₀ : E, ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t ∧
      ¬ DifferentiableAt ℝ (barenblattPattleSol m κ C t) x₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x₀ : E := (bpFrontRadius (Module.finrank ℝ E) m κ C t / ‖v‖) • v
  have hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (bpFrontRadius_nonneg _ m κ C t) hvn.le),
      div_mul_cancel₀ _ hvn.ne']
  exact ⟨x₀, hx₀, not_differentiableAt_barenblattPattleSol_of_norm_eq hm hκ hC ht hx₀⟩

private lemma bpKappa_mul_bpFrontRadius_sq (d : ℕ) {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) :
    bpKappa d m κ * bpFrontRadius d m κ C t ^ 2 * t ^ (-(2 * bpBeta d m)) = C := by
  have hk : 0 < bpKappa d m κ := bpKappa_pos d hm hκ
  rw [bpFrontRadius_of_pos d hm hκ hC ht, mul_pow, Real.sq_sqrt (div_nonneg hC.le hk.le),
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have ht_inv : t ^ (bpBeta d m * 2) * t ^ (-(2 * bpBeta d m)) = 1 := by
    rw [← Real.rpow_add ht]; ring_nf; exact Real.rpow_zero t
  calc bpKappa d m κ * (C / bpKappa d m κ * t ^ (bpBeta d m * 2)) * t ^ (-(2 * bpBeta d m))
      = bpKappa d m κ * (C / bpKappa d m κ) *
          (t ^ (bpBeta d m * 2) * t ^ (-(2 * bpBeta d m))) := by ring
    _ = C := by rw [ht_inv, mul_one, mul_div_cancel₀ _ hk.ne']

/-- Infinite inward radial slope at the interface for $m > 1$: when $\|x_0\| = f(t)$ ($\kappa > 0$,
$C > 0$, $t > 0$), the inward radial difference quotient
$h^{-1} u_{\mathrm{BP}}(x_0 - h x_0, t)$ diverges to $+\infty$ as $h \to 0^+$. -/
theorem tendsto_barenblattPattleSol_inward_slope_atTop {m κ C t : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) {x₀ : E}
    (hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    Tendsto (fun h : ℝ ↦ barenblattPattleSol m κ C t (x₀ - h • x₀) / h) (𝓝[>] 0) atTop := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  set d := Module.finrank ℝ E
  set α := bpAlpha d m
  set β := bpBeta d m
  set k := bpKappa d m κ
  set a := t ^ (-α) * C ^ (1 / m)
  have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hC _)
  have hexp_neg : 1 / m - 1 < 0 := sub_neg.mpr ((div_lt_one hm0).mpr hm)
  have hmul_top : Tendsto (fun h : ℝ ↦ a * h ^ (1 / m - 1)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop ha_pos (tendsto_rpow_neg_nhdsGT_zero hexp_neg)
  refine tendsto_atTop_mono' _ ?_ hmul_top
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  have hR_ident := bpKappa_mul_bpFrontRadius_sq d hm0 hκ hC ht
  have hnorm_sq : ‖x₀ - h • x₀‖ ^ 2 = (1 - h) ^ 2 * bpFrontRadius d m κ C t ^ 2 := by
    rw [show x₀ - h • x₀ = (1 - h) • x₀ by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by linarith), hx₀, mul_pow]
  have hcore_ge : C * h ≤ C - k * ‖x₀ - h • x₀‖ ^ 2 * t ^ (-(2 * β)) := by
    rw [hnorm_sq]; nlinarith [hR_ident, show h ^ 2 ≤ h by nlinarith]
  rw [barenblattPattleSol_of_pos hm0 hκ C ht]
  have hnum_ge : a * h ^ (1 / m) ≤
      t ^ (-α) * max (C - k * ‖x₀ - h • x₀‖ ^ 2 * t ^ (-(2 * β))) 0 ^ (1 / m) := by
    calc a * h ^ (1 / m)
        = t ^ (-α) * (C * h) ^ (1 / m) := by
          dsimp only [a]; rw [Real.mul_rpow hC.le hh0.le, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hC.le hh0.le) (hcore_ge.trans (le_max_left _ _))
            (div_nonneg zero_le_one hm0.le))
          (Real.rpow_nonneg ht.le _)
  calc a * h ^ (1 / m - 1) = (a * h ^ (1 / m)) / h := by
        rw [Real.rpow_sub hh0, Real.rpow_one]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hh0.le

/-- Free-boundary corner non-differentiability at $m = 1$: when $\|x_0\| = f(t)$ ($\kappa > 0$,
$C > 0$, $t > 0$), $x \mapsto u_{\mathrm{BP}}(x, t)$ has radial right derivative $0$ and radial
left derivative $-2 C t^{-\alpha} \ne 0$ along $s \mapsto (1 + s) x_0$, so it is not Fréchet
differentiable at $x_0$. -/
theorem not_differentiableAt_barenblattPattleSol_one_of_norm_eq {κ C t : ℝ} (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) {x₀ : E}
    (hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) 1 κ C t) :
    ¬ DifferentiableAt ℝ (barenblattPattleSol 1 κ C t) x₀ := by
  intro hdf
  set d := Module.finrank ℝ E
  set α := bpAlpha d 1
  set β := bpBeta d 1
  set k := bpKappa d 1 κ
  set γ : ℝ → E := fun s ↦ (1 + s) • x₀
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul_const x₀
  have hcomp : DifferentiableAt ℝ (fun s ↦ barenblattPattleSol 1 κ C t (γ s)) 0 :=
    (hγ0 ▸ hdf).comp 0 hγ_diff
  set D := deriv (fun s ↦ barenblattPattleSol 1 κ C t (γ s)) 0
  have h_right : HasDerivWithinAt (fun s ↦ barenblattPattleSol 1 κ C t (γ s)) 0 (Ici 0) 0 := by
    have hout : ∀ s : ℝ, 0 ≤ s → barenblattPattleSol 1 κ C t (γ s) = 0 := fun s hs ↦ by
      have hge : bpFrontRadius d 1 κ C t ≤ ‖γ s‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hx₀]
        nlinarith [bpFrontRadius_nonneg d 1 κ C t]
      have hnot : ¬ 0 < barenblattPattleSol 1 κ C t (γ s) := by
        rw [barenblattPattleSol_pos_iff zero_lt_one hκ hC ht]; exact not_lt.mpr hge
      exact le_antisymm (not_lt.mp hnot) (barenblattPattleSol_nonneg 1 κ C t _)
    exact (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hout s hs) (hout 0 le_rfl)
  have h_left : HasDerivWithinAt (fun s ↦ barenblattPattleSol 1 κ C t (γ s))
      (-2 * C * t ^ (-α)) (Iic 0) 0 := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ t ^ (-α) * (-C * (2 * s + s ^ 2)))
        (-2 * C * t ^ (-α)) 0 := by
      have h1 :=
        ((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
      convert (h1.const_mul (-C)).const_mul (t ^ (-α)) using 1; norm_num; ring
    have hev : (fun s : ℝ ↦ barenblattPattleSol 1 κ C t (γ s)) =ᶠ[𝓝[≤] 0]
        fun s : ℝ ↦ t ^ (-α) * (-C * (2 * s + s ^ 2)) := by
      have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_oo hs_le
      have hR_ident := bpKappa_mul_bpFrontRadius_sq d zero_lt_one hκ hC ht
      have hnorm_sq : ‖γ s‖ ^ 2 = (1 + s) ^ 2 * bpFrontRadius d 1 κ C t ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs_oo.1]), hx₀, mul_pow]
      have hcore : C - k * ‖γ s‖ ^ 2 * t ^ (-(2 * β)) = -C * (2 * s + s ^ 2) := by
        rw [hnorm_sq]; linear_combination -((1 + s) ^ 2) * hR_ident
      have hs_quad : 2 * s + s ^ 2 ≤ 0 := by
        have hs0 : s ≤ 0 := hs_le
        nlinarith [hs_oo.1, hs0]
      have hcore_nn : 0 ≤ -C * (2 * s + s ^ 2) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC.le) hs_quad
      rw [barenblattPattleSol_of_pos zero_lt_one hκ C ht, hcore, max_eq_left hcore_nn, div_one,
        Real.rpow_one]
    exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      have hR_ident := bpKappa_mul_bpFrontRadius_sq d zero_lt_one hκ hC ht
      rw [hγ0, barenblattPattleSol_of_pos zero_lt_one hκ C ht, hx₀, hR_ident]; simp)
  have hD0 : D = 0 :=
    (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h_right.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hD1 : D = -2 * C * t ^ (-α) :=
    (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (h_left.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith [mul_pos (show 0 < 2 * C by linarith) (Real.rpow_pos_of_pos ht (-α))]

/-- Unified free-boundary non-differentiability across the entire singular regime $m \ge 1$: for
$m \ge 1$, $\kappa > 0$, $C > 0$, $t > 0$, and $\|x_0\| = f(t)$, $x \mapsto u_{\mathrm{BP}}(x, t)$
is not Fréchet differentiable at $x_0$. -/
theorem not_differentiableAt_barenblattPattleSol_of_one_le {m κ C t : ℝ} (hm : 1 ≤ m)
    (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) {x₀ : E}
    (hx₀ : ‖x₀‖ = bpFrontRadius (Module.finrank ℝ E) m κ C t) :
    ¬ DifferentiableAt ℝ (barenblattPattleSol m κ C t) x₀ := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact not_differentiableAt_barenblattPattleSol_one_of_norm_eq hκ hC ht hx₀
  · exact not_differentiableAt_barenblattPattleSol_of_norm_eq hlt hκ hC ht hx₀

end FiniteDimensionalTrichotomy

end InnerProductSpace

/-! ### Simulation setup (`eq:valBPsim`) and quantitative assessment metrics (§4.1) -/

/-- Initial simulation time $t_0 = (k r^2)^{1 / (\alpha m + 2 \beta)}$ for a prescribed initial
interface radius $r$, guarded by $0$ outside $m > 0$, $\kappa > 0$, $r > 0$. -/
def bpInitTime (d : ℕ) (m κ r : ℝ) : ℝ :=
  if 0 < m ∧ 0 < κ ∧ 0 < r then
    (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * bpBeta d m))
  else 0

/-- Definitional unfolding of `bpInitTime`. -/
theorem bpInitTime_def (d : ℕ) (m κ r : ℝ) :
    bpInitTime d m κ r =
      if 0 < m ∧ 0 < κ ∧ 0 < r then
        (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * bpBeta d m))
      else 0 := by rfl

/-- Because $\alpha m + 2 \beta = 1$ for $m > 0$, the initial simulation time simplifies to
$t_0 = k r^2$ when $m > 0$, $\kappa > 0$, and $r > 0$. -/
@[simp, grind =]
theorem bpInitTime_eq (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hr : 0 < r) :
    bpInitTime d m κ r = bpKappa d m κ * r ^ 2 := by
  simp only [bpInitTime, hm, hκ, hr, and_self, ↓reduceIte,
    bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm, div_one, Real.rpow_one]

/-- Strict positivity of `bpInitTime` for $m > 0$, $\kappa > 0$, and $r > 0$. -/
theorem bpInitTime_pos (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hr : 0 < r) :
    0 < bpInitTime d m κ r := by
  rw [bpInitTime_eq d hm hκ hr]
  exact mul_pos (bpKappa_pos d hm hκ) (sq_pos_of_pos hr)

/-- Initial Barenblatt–Pattle profile constant $C = t_0^{\alpha m}$ corresponding to initial front
radius $r$, guarded by $0$ outside $m > 0$, $\kappa > 0$, $r > 0$. -/
def bpInitConstant (d : ℕ) (m κ r : ℝ) : ℝ :=
  if 0 < m ∧ 0 < κ ∧ 0 < r then
    bpInitTime d m κ r ^ (bpAlpha d m * m)
  else 0

/-- Definitional unfolding of `bpInitConstant`. -/
theorem bpInitConstant_def (d : ℕ) (m κ r : ℝ) :
    bpInitConstant d m κ r =
      if 0 < m ∧ 0 < κ ∧ 0 < r then
        bpInitTime d m κ r ^ (bpAlpha d m * m)
      else 0 := by rfl

@[simp, grind =]
theorem bpInitConstant_of_pos (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hr : 0 < r) :
    bpInitConstant d m κ r = bpInitTime d m κ r ^ (bpAlpha d m * m) := by
  simp [bpInitConstant, hm, hκ, hr]

/-- Strict positivity of `bpInitConstant` for $m > 0$, $\kappa > 0$, and $r > 0$. -/
theorem bpInitConstant_pos (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hr : 0 < r) :
    0 < bpInitConstant d m κ r := by
  rw [bpInitConstant_of_pos d hm hκ hr]
  exact Real.rpow_pos_of_pos (bpInitTime_pos d hm hκ hr) _

/-- At the benchmark initialization $(C, t_0) = (\mathrm{bpInitConstant}, \mathrm{bpInitTime})$,
the analytical front radius $f(t_0)$ equals the prescribed radius $r$. -/
theorem bpFrontRadius_bpInitConstant_bpInitTime (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hr : 0 < r) :
    bpFrontRadius d m κ (bpInitConstant d m κ r) (bpInitTime d m κ r) = r := by
  set t₀ := bpInitTime d m κ r
  have ht₀ : 0 < t₀ := bpInitTime_pos d hm hκ hr
  have hC : 0 < bpInitConstant d m κ r := bpInitConstant_pos d hm hκ hr
  have hk : 0 < bpKappa d m κ := bpKappa_pos d hm hκ
  rw [bpFrontRadius_of_pos d hm hκ hC ht₀, bpInitConstant_of_pos d hm hκ hr,
    Real.sqrt_div (Real.rpow_nonneg ht₀.le _), Real.sqrt_eq_rpow (t₀ ^ _),
    ← Real.rpow_mul ht₀.le, div_mul_eq_mul_div, ← Real.rpow_add ht₀]
  have hexp : bpAlpha d m * m * (1 / 2) + bpBeta d m = 1 / 2 := by
    linarith [bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm]
  have ht₀_eq : t₀ = bpKappa d m κ * r ^ 2 := bpInitTime_eq d hm hκ hr
  rw [hexp, ← Real.sqrt_eq_rpow, ht₀_eq, Real.sqrt_mul hk.le,
    Real.sqrt_sq hr.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hk).ne']

/-- At the benchmark initialization $(C, t_0) = (\mathrm{bpInitConstant}, \mathrm{bpInitTime})$,
the peak value of `barenblattPattleSol` at the origin $0 \in E$ equals $1$. -/
theorem barenblattPattleSol_bpInit_origin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hr : 0 < r) :
    barenblattPattleSol m κ (bpInitConstant (Module.finrank ℝ E) m κ r)
      (bpInitTime (Module.finrank ℝ E) m κ r) (0 : E) = 1 := by
  set d := Module.finrank ℝ E
  set t₀ := bpInitTime d m κ r
  have ht₀ : 0 < t₀ := bpInitTime_pos d hm hκ hr
  have hC : 0 < bpInitConstant d m κ r := bpInitConstant_pos d hm hκ hr
  rw [barenblattPattleSol_of_pos hm hκ _ ht₀ 0, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_mul, sub_zero, max_eq_left hC.le, bpInitConstant_of_pos d hm hκ hr,
    ← Real.rpow_mul ht₀.le, mul_assoc, mul_one_div_cancel hm.ne', mul_one]
  change t₀ ^ (-bpAlpha d m) * t₀ ^ bpAlpha d m = 1
  rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]

section NormedAssessmentMetrics

variable {E : Type*} [NormedAddCommGroup E]

/-- Relative interface localization error (`eq:relativeIntLocError`)
$f_r(t) = \frac{1}{|\mathcal{N}|} \sum_{x \in \mathcal{N}} \frac{|\|x\| - f(t)|}{h}$ for a finite
set `nodes` of interface mesh vertices relative to analytical radius `rExact` and mesh size `h`,
guarded by $0$ when `nodes` is empty or $h \le 0$. -/
def relativeInterfaceLocError (nodes : Finset E) (rExact h : ℝ) : ℝ :=
  have := Classical.propDecidable (nodes.Nonempty ∧ 0 < h)
  if nodes.Nonempty ∧ 0 < h then
    (nodes.card : ℝ)⁻¹ * ∑ x ∈ nodes, |‖x‖ - rExact| / h
  else 0

/-- Definitional unfolding of `relativeInterfaceLocError`. -/
theorem relativeInterfaceLocError_def (nodes : Finset E) (rExact h : ℝ) :
    relativeInterfaceLocError nodes rExact h =
      (have := Classical.propDecidable (nodes.Nonempty ∧ 0 < h)
      if nodes.Nonempty ∧ 0 < h then
        (nodes.card : ℝ)⁻¹ * ∑ x ∈ nodes, |‖x‖ - rExact| / h
      else 0) := by rfl

@[simp, grind =]
theorem relativeInterfaceLocError_of_pos {nodes : Finset E} (hnodes : nodes.Nonempty)
    (rExact : ℝ) {h : ℝ} (hh : 0 < h) :
    relativeInterfaceLocError nodes rExact h =
      (nodes.card : ℝ)⁻¹ * ∑ x ∈ nodes, |‖x‖ - rExact| / h := by
  simp [relativeInterfaceLocError, hnodes, hh]

/-- The relative interface localization error is always nonnegative. -/
theorem relativeInterfaceLocError_nonneg (nodes : Finset E) (rExact h : ℝ) :
    0 ≤ relativeInterfaceLocError nodes rExact h := by
  classical
  by_cases hc : nodes.Nonempty ∧ 0 < h
  · rw [relativeInterfaceLocError_of_pos hc.1 rExact hc.2]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) hc.2.le)
  · simp [relativeInterfaceLocError, hc]

/-- For nonempty `nodes` and $h > 0$, `relativeInterfaceLocError` vanishes if and only if every
mesh node lies at exact distance `rExact` from the origin. -/
theorem relativeInterfaceLocError_eq_zero_iff {nodes : Finset E} (hnodes : nodes.Nonempty)
    (rExact : ℝ) {h : ℝ} (hh : 0 < h) :
    relativeInterfaceLocError nodes rExact h = 0 ↔ ∀ x ∈ nodes, ‖x‖ = rExact := by
  rw [relativeInterfaceLocError_of_pos hnodes rExact hh]
  have hcard : (nodes.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hnodes))
  rw [mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) hh.le]
  refine forall₂_congr fun x _ ↦ ?_
  rw [div_eq_zero_iff, or_iff_left hh.ne', abs_eq_zero, sub_eq_zero]

/-- Exact-interface vanishing of `relativeInterfaceLocError`: if every vertex in `nodes` lies on
the analytical Barenblatt–Pattle interface $\Gamma(u_{\mathrm{BP}}(t))$, then
`relativeInterfaceLocError` vanishes. -/
theorem relativeInterfaceLocError_bpFrontRadius_eq_zero [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {nodes : Finset E} {m κ C t : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hC : 0 < C) (ht : 0 < t) (h : ℝ)
    (hmem : ∀ x ∈ nodes, x ∈ frontier (Function.support (barenblattPattleSol (E := E) m κ C t))) :
    relativeInterfaceLocError nodes (bpFrontRadius (Module.finrank ℝ E) m κ C t) h = 0 := by
  classical
  by_cases hc : nodes.Nonempty ∧ 0 < h
  · rw [relativeInterfaceLocError_eq_zero_iff hc.1 _ hc.2]
    intro x hx
    have hfront := hmem x hx
    rwa [frontier_support_barenblattPattleSol hm hκ hC ht, Set.mem_ofPred_eq] at hfront
  · simp [relativeInterfaceLocError, hc]

end NormedAssessmentMetrics

section MeasureAssessmentMetrics

variable {E : Type*} [MeasurableSpace E]

/-- Relative mass variation (`eq:relativeMassVar`)
$M_r(t) = \frac{\int_\Omega u(t) - \int_\Omega u(t_0)}{\int_\Omega u(t_0)}$ on a domain
$\Omega \subseteq E$, guarded by $0$ when the initial mass $\int_\Omega u(t_0) \, d\mu$ vanishes. -/
def relativeMassVariation (u : ℝ → E → ℝ) (Ω : Set E) (t₀ t : ℝ)
    (μ : Measure E := by volume_tac) : ℝ :=
  if ∫ x in Ω, u t₀ x ∂μ = 0 then 0
  else ((∫ x in Ω, u t x ∂μ) - ∫ x in Ω, u t₀ x ∂μ) / ∫ x in Ω, u t₀ x ∂μ

/-- Definitional unfolding of `relativeMassVariation`. -/
theorem relativeMassVariation_def (u : ℝ → E → ℝ) (Ω : Set E) (t₀ t : ℝ) (μ : Measure E) :
    relativeMassVariation u Ω t₀ t μ =
      if ∫ x in Ω, u t₀ x ∂μ = 0 then 0
      else ((∫ x in Ω, u t x ∂μ) - ∫ x in Ω, u t₀ x ∂μ) / ∫ x in Ω, u t₀ x ∂μ := by rfl

@[simp, grind =]
theorem relativeMassVariation_self (u : ℝ → E → ℝ) (Ω : Set E) (t₀ : ℝ) (μ : Measure E) :
    relativeMassVariation u Ω t₀ t₀ μ = 0 := by simp [relativeMassVariation]

/-- Nonnegativity of `|relativeMassVariation|`. -/
theorem abs_relativeMassVariation_nonneg (u : ℝ → E → ℝ) (Ω : Set E) (t₀ t : ℝ)
    (μ : Measure E) :
    0 ≤ |relativeMassVariation u Ω t₀ t μ| := abs_nonneg _

/-- Space-time $L^2(\Omega \times [t_0, T])$ error (`eq:l2norm`)
$e_{L^2}(u) = \left(\int_{t_0}^T \int_\Omega (u(t, x) - u_{\mathrm{exact}}(t, x))^2 \, d\mu(x) \,
dt\right)^{1 / 2}$. -/
def spaceTimeL2Error (u uExact : ℝ → E → ℝ) (Ω : Set E) (t₀ T : ℝ)
    (μ : Measure E := by volume_tac) : ℝ :=
  Real.sqrt (∫ t in Icc t₀ T, ∫ x in Ω, (u t x - uExact t x) ^ 2 ∂μ)

/-- Definitional unfolding of `spaceTimeL2Error`. -/
theorem spaceTimeL2Error_def (u uExact : ℝ → E → ℝ) (Ω : Set E) (t₀ T : ℝ) (μ : Measure E) :
    spaceTimeL2Error u uExact Ω t₀ T μ =
      Real.sqrt (∫ t in Icc t₀ T, ∫ x in Ω, (u t x - uExact t x) ^ 2 ∂μ) := by rfl

/-- The space-time $L^2$ error is everywhere nonnegative. -/
theorem spaceTimeL2Error_nonneg (u uExact : ℝ → E → ℝ) (Ω : Set E) (t₀ T : ℝ) (μ : Measure E) :
    0 ≤ spaceTimeL2Error u uExact Ω t₀ T μ := Real.sqrt_nonneg _

@[simp, grind =]
theorem spaceTimeL2Error_self (u : ℝ → E → ℝ) (Ω : Set E) (t₀ T : ℝ) (μ : Measure E) :
    spaceTimeL2Error u u Ω t₀ T μ = 0 := by simp [spaceTimeL2Error]

/-- Symmetry of `spaceTimeL2Error`. -/
theorem spaceTimeL2Error_symm (u v : ℝ → E → ℝ) (Ω : Set E) (t₀ T : ℝ) (μ : Measure E) :
    spaceTimeL2Error u v Ω t₀ T μ = spaceTimeL2Error v u Ω t₀ T μ := by
  simp only [spaceTimeL2Error]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  congr 1 with x; ring

end MeasureAssessmentMetrics

section BarenblattAssessmentMetrics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Exact-solution vanishing of `spaceTimeL2Error` for `barenblattPattleSol`. -/
theorem spaceTimeL2Error_barenblattPattleSol_self (m κ C : ℝ) (Ω : Set E) (t₀ T : ℝ)
    (μ : Measure E) :
    spaceTimeL2Error (barenblattPattleSol m κ C) (barenblattPattleSol m κ C) Ω t₀ T μ = 0 :=
  spaceTimeL2Error_self _ Ω t₀ T μ

/-- Exact-solution vanishing of `relativeMassVariation` (with strictly positive initial mass, so
outside the zero-denominator guard) on any computational domain $\Omega \subseteq E$ containing the
positivity balls at times $t_0 > 0$ and $t > 0$. -/
theorem relativeMassVariation_barenblattPattleSol_eq_zero [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {m κ C t₀ t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht₀ : 0 < t₀) (ht : 0 < t) {Ω : Set E}
    (hΩ₀ : ball 0 (bpFrontRadius (Module.finrank ℝ E) m κ C t₀) ⊆ Ω)
    (hΩt : ball 0 (bpFrontRadius (Module.finrank ℝ E) m κ C t) ⊆ Ω) :
    0 < (∫ x in Ω, barenblattPattleSol m κ C t₀ x ∂μ) ∧
      relativeMassVariation (barenblattPattleSol m κ C) Ω t₀ t μ = 0 := by
  have hint_eq : ∀ {s : ℝ}, 0 < s →
      ball 0 (bpFrontRadius (Module.finrank ℝ E) m κ C s) ⊆ Ω →
      ∫ x in Ω, barenblattPattleSol m κ C s x ∂μ = ∫ x, barenblattPattleSol m κ C s x ∂μ :=
    fun {s} hs hsub ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      by_contra hne
      exact hx (hsub ((support_barenblattPattleSol (E := E) hm hκ hC hs) ▸ hne))
  have hm₀_eq := hint_eq ht₀ hΩ₀
  have hmt_eq := hint_eq ht hΩt
  have hm₀_pos : 0 < ∫ x in Ω, barenblattPattleSol m κ C t₀ x ∂μ :=
    hm₀_eq ▸ integral_barenblattPattleSol_pos (μ := μ) hm hκ hC ht₀
  refine ⟨hm₀_pos, ?_⟩
  simp [relativeMassVariation_def, hm₀_eq, hmt_eq,
    integral_barenblattPattleSol_eq_one_time (μ := μ) m κ C ht,
    integral_barenblattPattleSol_eq_one_time (μ := μ) m κ C ht₀]

/-- Non-vacuity and integrability witness for `spaceTimeL2Error`: for $m > 0$, $\kappa > 0$,
$C > 0$, and $0 < t_0 < T$, the space-time $L^2$ distance between $0$ and `barenblattPattleSol`
over $E \times [t_0, T]$ is strictly positive. -/
theorem spaceTimeL2Error_zero_barenblattPattleSol_pos [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {m κ C t₀ T : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 < C)
    (ht₀ : 0 < t₀) (hT : t₀ < T) :
    0 < spaceTimeL2Error (fun _ _ ↦ 0) (barenblattPattleSol (E := E) m κ C) Set.univ t₀ T μ := by
  set d := Module.finrank ℝ E
  set α := bpAlpha d m
  set β := bpBeta d m
  set M₂ := ∫ y : E, barenblattPattleSol m κ C 1 y ^ 2 ∂μ
  have hM₂_pos : 0 < M₂ :=
    ((continuous_barenblattPattleSol (E := E) m κ C 1).pow 2
      ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ((hasCompactSupport_barenblattPattleSol (E := E) m κ C 1).comp_left (zero_pow two_ne_zero))
      (fun _ ↦ sq_nonneg _)
      (sq_pos_of_pos (barenblattPattleSol_zero_pos (E := E) hm hκ hC zero_lt_one)).ne'
  have hslice : ∀ t : ℝ, 0 < t →
      (∫ x : E in Set.univ, ((0 : ℝ) - barenblattPattleSol m κ C t x) ^ 2 ∂μ) =
        t ^ (-α) * M₂ := fun t ht ↦ by
    rw [Measure.restrict_univ]
    have hpt : ∀ x : E, ((0 : ℝ) - barenblattPattleSol m κ C t x) ^ 2 =
        t ^ (-(2 * α)) * barenblattPattleSol m κ C 1 (t ^ (-β) • x) ^ 2 := fun x ↦ by
      have hsim := barenblattPattleSol_mul_smul m κ C ht zero_lt_one (t ^ (-β) • x)
      have hsmul : t ^ β • (t ^ (-β) • x) = x := by
        rw [smul_smul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul]
      rw [mul_one, hsmul] at hsim
      rw [zero_sub, neg_sq, hsim, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      dsimp only [α, d]; ring_nf
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg μ
        (fun y : E ↦ barenblattPattleSol m κ C 1 y ^ 2) (t ^ (-β))
        (hR := Real.rpow_nonneg ht.le _),
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      show -(2 * α) + -(-β * (d : ℝ)) = -α by linarith [bpAlpha_eq_mul_bpBeta d m]]
  have heq_on : EqOn
      (fun t : ℝ ↦ ∫ x : E in Set.univ, ((0 : ℝ) - barenblattPattleSol m κ C t x) ^ 2 ∂μ)
      (fun t : ℝ ↦ t ^ (-α) * M₂) (Icc t₀ T) :=
    fun t ht ↦ hslice t (ht₀.trans_le ht.1)
  rw [spaceTimeL2Error_def, Real.sqrt_pos, setIntegral_congr_fun measurableSet_Icc heq_on]
  have hcont_on : ContinuousOn (fun t : ℝ ↦ t ^ (-α) * M₂) (Icc t₀ T) :=
    ((continuousOn_id (s := Icc t₀ T)).rpow_const fun t ht ↦
      Or.inl (ht₀.trans_le ht.1).ne').mul continuousOn_const
  set c_min := min (t₀ ^ (-α)) (T ^ (-α)) * M₂
  have hc_pos : 0 < c_min :=
    mul_pos (lt_min (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_pos_of_pos (ht₀.trans hT) _)) hM₂_pos
  have hlower : ∀ t ∈ Icc t₀ T, c_min ≤ t ^ (-α) * M₂ := fun t ht ↦ by
    refine mul_le_mul_of_nonneg_right ?_ hM₂_pos.le
    by_cases hα : 0 ≤ -α
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow ht₀.le ht.1 hα)
    · push Not at hα
      exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (ht₀.trans_le ht.1) ht.2 hα.le)
  have hpos_rhs : 0 < ∫ _ in Icc t₀ T, c_min := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hT) hc_pos
  exact hpos_rhs.trans_le (setIntegral_mono_on (integrableOn_const (hs := by simp))
    hcont_on.integrableOn_Icc measurableSet_Icc hlower)

end BarenblattAssessmentMetrics

/-! ### Concrete 2D benchmark witnesses ($d = 2$, $\kappa = 1$, $r = 3 / 20$) -/

/-- Concrete two-dimensional sub-linear benchmark ($d = 2$, $\kappa = 1$, $r = 3 / 20$, $m = 1 / 2$
from §4.1): explicit parameter evaluation $t_0 = 3 / 1600$, initial front radius $3 / 20$, unit
origin height, and global spatial $C^1$ smoothness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bpBenchmark2D_lt_one :
    let m : ℝ := 1 / 2
    let κ : ℝ := 1
    let r : ℝ := 3 / 20
    let t₀ := bpInitTime 2 m κ r
    let C := bpInitConstant 2 m κ r
    t₀ = 3 / 1600 ∧
      bpFrontRadius 2 m κ C t₀ = 3 / 20 ∧
      barenblattPattleSol m κ C t₀ (0 : EuclideanSpace ℝ (Fin 2)) = 1 ∧
      ContDiff ℝ 1 (barenblattPattleSol (E := EuclideanSpace ℝ (Fin 2)) m κ C t₀) := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hκ : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 / 20 := by norm_num
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨?_, bpFrontRadius_bpInitConstant_bpInitTime 2 hm hκ hr, ?_,
    contDiff_barenblattPattleSol_spatial_of_lt_one hm hm1 1 _ _⟩
  · rw [bpInitTime_eq 2 hm hκ hr, bpKappa_of_nonneg 2 hm.le hκ.ne']; norm_num
  · simpa [hdim] using
      barenblattPattleSol_bpInit_origin (E := EuclideanSpace ℝ (Fin 2)) hm hκ hr

/-- Concrete two-dimensional porous-medium benchmark ($d = 2$, $\kappa = 1$, $r = 3 / 20$, $m = 2$
from §4.1): explicit parameter evaluation $t_0 = 3 / 800$, initial front radius $3 / 20$, unit
origin height, and an explicit interface point $(3 / 20, 0) \in \mathbb{R}^2$ where
$u_{\mathrm{BP}}(\cdot, t_0)$ is not Fréchet differentiable. -/
theorem bpBenchmark2D_gt_one :
    let m : ℝ := 2
    let κ : ℝ := 1
    let r : ℝ := 3 / 20
    let t₀ := bpInitTime 2 m κ r
    let C := bpInitConstant 2 m κ r
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 20)
    t₀ = 3 / 800 ∧
      bpFrontRadius 2 m κ C t₀ = 3 / 20 ∧
      barenblattPattleSol m κ C t₀ (0 : EuclideanSpace ℝ (Fin 2)) = 1 ∧
      ‖x₀‖ = 3 / 20 ∧
      ¬ DifferentiableAt ℝ (barenblattPattleSol m κ C t₀) x₀ := by
  have hm0 : (0 : ℝ) < 2 := by norm_num
  have hm1 : (1 : ℝ) < 2 := one_lt_two
  have hκ : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 / 20 := by norm_num
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ht₀ : 0 < bpInitTime 2 2 1 (3 / 20) := bpInitTime_pos 2 hm0 hκ hr
  have hC : 0 < bpInitConstant 2 2 1 (3 / 20) := bpInitConstant_pos 2 hm0 hκ hr
  have hR : bpFrontRadius 2 2 1 (bpInitConstant 2 2 1 (3 / 20)) (bpInitTime 2 2 1 (3 / 20)) =
      3 / 20 := bpFrontRadius_bpInitConstant_bpInitTime 2 hm0 hκ hr
  have hx₀ : ‖(EuclideanSpace.single (0 : Fin 2) (3 / 20 : ℝ))‖ = 3 / 20 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hr.le]
  refine ⟨?_, hR, ?_, hx₀, ?_⟩
  · rw [bpInitTime_eq 2 hm0 hκ hr, bpKappa_of_nonneg 2 hm0.le hκ.ne']; norm_num
  · simpa [hdim] using
      barenblattPattleSol_bpInit_origin (E := EuclideanSpace ℝ (Fin 2)) hm0 hκ hr
  · refine not_differentiableAt_barenblattPattleSol_of_norm_eq hm1 hκ hC ht₀ ?_
    rw [hdim, hR, hx₀]

end Papers.arxiv_2501_03083
