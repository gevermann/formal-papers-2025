module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import Papers.arxiv_2501_18721.FellerReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stationary and Separable Exact Solutions of the Feller and CEV Equations

Formalization of the stationary solutions, non-existence of non-trivial bounded stationary
solutions on $(0, \infty)$, and separable Bessel solutions `\eqref{sep}` of the zero-drift Feller
divergence equation $u_t = (2 y u)_{yy} - (c u)_y$ ($b = 0$) and their CEV pullbacks under
$y = \frac{4\nu^2}{\sigma^2} x^{-1/\nu}$ from Section 3 (and Section 2, line 240) of Ekaterina A.
Ladykova and Olga S. Rozanova, *On non-uniqueness in the option valuation problem*
(`arXiv:2501.18721v1`).

## Main declarations

- **Stationary solutions**:
  - `Papers.arxiv_2501_18721.fellerStationarySol`,
    `Papers.arxiv_2501_18721.fellerStationarySol_solvesFellerEqOn`,
    `Papers.arxiv_2501_18721.eq_zero_of_bddAbove_fellerStationarySol`,
    `Papers.arxiv_2501_18721.fellerStationarySol_comp_fellerCoord`,
    `Papers.arxiv_2501_18721.cevStationarySol`,
    `Papers.arxiv_2501_18721.cevStationarySol_solvesCEVPDEOn`.
- **Separable solutions (`\eqref{sep}`)**:
  - `Papers.arxiv_2501_18721.printedFellerSeparableSol`,
    `Papers.arxiv_2501_18721.not_solvesFellerEqOn_printed_separable` (Erratum 3a),
    `Papers.arxiv_2501_18721.fellerSeparableSol`,
    `Papers.arxiv_2501_18721.fellerSeparableSol_solvesFellerEqOn`,
    `Papers.arxiv_2501_18721.tendsto_fellerSeparableSol_atTop_time`,
    `Papers.arxiv_2501_18721.cevSeparableSol`,
    `Papers.arxiv_2501_18721.cevSeparableSol_solvesCEVPDEOn`.

## Source correspondence

- **Bounded stationary solutions** (Section 2, `main.tex` line 240):
  `Papers.arxiv_2501_18721.eq_zero_of_bddAbove_fellerStationarySol`.
- **Stationary Feller and CEV solutions** (Section 3,
  `main.tex` lines 274--276, 294):
  `Papers.arxiv_2501_18721.fellerStationarySol`,
  `Papers.arxiv_2501_18721.fellerStationarySol_solvesFellerEqOn`,
  `Papers.arxiv_2501_18721.fellerStationarySol_comp_fellerCoord`,
  `Papers.arxiv_2501_18721.cevStationarySol`,
  `Papers.arxiv_2501_18721.cevStationarySol_solvesCEVPDEOn`.
- **Separable solutions (`\eqref{sep}`)** (Section 3,
  `main.tex` lines 278--283, 294):
  `Papers.arxiv_2501_18721.printedFellerSeparableSol`,
  `Papers.arxiv_2501_18721.not_solvesFellerEqOn_printed_separable`,
  `Papers.arxiv_2501_18721.fellerSeparableSol`,
  `Papers.arxiv_2501_18721.fellerSeparableSol_solvesFellerEqOn`,
  `Papers.arxiv_2501_18721.tendsto_fellerSeparableSol_atTop_time`,
  `Papers.arxiv_2501_18721.cevSeparableSol`,
  `Papers.arxiv_2501_18721.cevSeparableSol_solvesCEVPDEOn`.

## Formalization Notes

- **Section 3, eq. `\eqref{sep}`, line 281 of `arXiv:2501.18721v1` (Bessel argument)**:
  The printed separable ansatz evaluates $J_{-\nu}$ and $Y_{-\nu}$ at $\sqrt{2 c y}$ using the
  equation drift parameter $c$ rather than the separation constant $k$. Taking $\alpha = 2$
  ($c_{\mathrm{back}}(2) = 1$, $\nu = 1/2$) and $K = 1, k = 2, C_1 = 1, C_2 = 0$ fails Feller's
  PDE on $(0, 1)$ (`Papers.arxiv_2501_18721.not_solvesFellerEqOn_printed_separable`). Replacing
  $\sqrt{2 c y}$ by $\sqrt{2 k y}$ yields `Papers.arxiv_2501_18721.fellerSeparableSol` for all
  $\alpha \ne 1$ and $k > 0$.
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Stationary Solutions of Feller's Equation and the CEV PDE -/

/-- Stationary solution $u(y) = C_1 + C_2 y^{-\nu}$ of Feller's divergence equation
\eqref{FellerEq} with $b = 0$. -/
noncomputable def fellerStationarySol (α C₁ C₂ y : ℝ) : ℝ :=
  C₁ + C₂ * y ^ (-fellerNu α)

/-- Unfolding formula for `fellerStationarySol`. -/
theorem fellerStationarySol_def (α C₁ C₂ y : ℝ) :
    fellerStationarySol α C₁ C₂ y = C₁ + C₂ * y ^ (-fellerNu α) := by rfl

@[simp, grind =]
theorem fellerStationarySol_apply (α C₁ C₂ y : ℝ) :
    fellerStationarySol α C₁ C₂ y = C₁ + C₂ * y ^ (-fellerNu α) := by rfl

private lemma hasDerivAt_fellerStationarySol {α C₁ C₂ y : ℝ} (hy : 0 < y) :
    HasDerivAt (fellerStationarySol α C₁ C₂)
      (C₂ * (-fellerNu α) * y ^ (-fellerNu α - 1)) y :=
  ((hasDerivAt_const y C₁).add
    ((Real.hasDerivAt_rpow_const (p := -fellerNu α) (Or.inl hy.ne')).const_mul C₂)).congr_deriv
    (by ring)

private lemma hasDerivAt_deriv_fellerStationarySol {α C₁ C₂ y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fellerStationarySol α C₁ C₂))
      (C₂ * (-fellerNu α) * (-fellerNu α - 1) * y ^ (-fellerNu α - 2)) y := by
  have hev : deriv (fellerStationarySol α C₁ C₂) =ᶠ[𝓝 y]
      fun z ↦ C₂ * (-fellerNu α) * z ^ (-fellerNu α - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using (hasDerivAt_fellerStationarySol hz).deriv
  refine (((Real.hasDerivAt_rpow_const (p := -fellerNu α - 1) (Or.inl hy.ne')).const_mul
    (C₂ * (-fellerNu α))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show -fellerNu α - 1 - 1 = -fellerNu α - 2 by ring]; ring

/-- For $\alpha \ne 1$, $(t, y) \mapsto C_1 + C_2 y^{-\nu}$ solves Feller's divergence equation
\eqref{FellerEq} with $a = 2$, $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem fellerStationarySol_solvesFellerEqOn {α : ℝ} (hα : α ≠ 1) (C₁ C₂ : ℝ) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) Set.univ
      (fun _ y ↦ fellerStationarySol α C₁ C₂ y) := by
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t _ y hy
  have hd1 := hasDerivAt_fellerStationarySol (α := α) (C₁ := C₁) (C₂ := C₂) hy
  have hd2 := hasDerivAt_deriv_fellerStationarySol (α := α) (C₁ := C₁) (C₂ := C₂) hy
  refine ⟨differentiableAt_const _, hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [deriv_const, hd1.deriv, hd2.deriv, fellerBackwardC_eq_two_mul hα]
  have hpow : y * y ^ (-fellerNu α - 2) = y ^ (-fellerNu α - 1) := by
    nth_rw 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy, show (1 : ℝ) + (-fellerNu α - 2) = -fellerNu α - 1 by ring]
  calc
    (0 : ℝ) = 2 * C₂ * (-fellerNu α) * ((-fellerNu α - 1) + (1 + fellerNu α)) *
        y ^ (-fellerNu α - 1) := by ring
    _ = 2 * y * (C₂ * (-fellerNu α) * (-fellerNu α - 1) * y ^ (-fellerNu α - 2)) +
        (2 * 2 - 2 * (1 - fellerNu α)) * (C₂ * (-fellerNu α) * y ^ (-fellerNu α - 1)) := by
      rw [← hpow]; ring

/-- For $\alpha \ne 1$, any stationary solution $y \mapsto C_1 + C_2 y^{-\nu}$ bounded on
$(0, \infty)$ is constant ($C_2 = 0$). -/
theorem eq_zero_of_bddAbove_fellerStationarySol {α C₁ C₂ M : ℝ} (hα : α ≠ 1)
    (hbdd : ∀ y > 0, |fellerStationarySol α C₁ C₂ y| ≤ M) : C₂ = 0 := by
  by_contra hC₂
  set B : ℝ := (M + |C₁|) / |C₂|
  have hbound : ∀ y > 0, y ^ (-fellerNu α) ≤ B := by
    intro y hy
    have htri : |C₂| * y ^ (-fellerNu α) ≤ |C₁ + C₂ * y ^ (-fellerNu α)| + |C₁| := by
      have h1 : |C₂ * y ^ (-fellerNu α)| ≤ |C₁ + C₂ * y ^ (-fellerNu α)| + |C₁| := by
        simpa [add_sub_cancel_left] using abs_sub (C₁ + C₂ * y ^ (-fellerNu α)) C₁
      rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le _)] at h1
    have hbddy : |C₁ + C₂ * y ^ (-fellerNu α)| ≤ M := by
      simpa [fellerStationarySol_def] using hbdd y hy
    exact (le_div_iff₀' (abs_pos.mpr hC₂)).mpr (by linarith)
  rcases (neg_ne_zero.mpr (fellerNu_ne_zero hα)).lt_or_gt with hneg | hpos
  · have hlim : Tendsto (fun y : ℝ ↦ y ^ (-fellerNu α)) (𝓝[>] 0) atTop := by
      have h1 : (fun y : ℝ ↦ y ^ (-fellerNu α)) =ᶠ[𝓝[>] 0] fun y : ℝ ↦ (y⁻¹) ^ (fellerNu α) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
      exact ((tendsto_rpow_atTop (by linarith : 0 < fellerNu α)).comp
        tendsto_inv_nhdsGT_zero).congr' h1.symm
    obtain ⟨y, hyB, hy0⟩ := ((hlim.eventually_gt_atTop B).and self_mem_nhdsWithin).exists
    exact not_lt_of_ge (hbound y hy0) hyB
  · obtain ⟨y, hyB, hy0⟩ := ((tendsto_rpow_atTop hpos).eventually_gt_atTop B |>.and
      (eventually_gt_atTop (0 : ℝ))).exists
    exact not_lt_of_ge (hbound y hy0) hyB

/-- Stationary CEV solution obtained by pulling back `fellerStationarySol` along
$y = \mathrm{fellerCoord}(\sigma, \alpha, x)$. -/
noncomputable def cevStationarySol (σ α C₁ C₂ x : ℝ) : ℝ :=
  fellerStationarySol α C₁ C₂ (fellerCoord σ α x)

/-- Unfolding formula for `cevStationarySol`. -/
theorem cevStationarySol_def (σ α C₁ C₂ x : ℝ) :
    cevStationarySol σ α C₁ C₂ x = fellerStationarySol α C₁ C₂ (fellerCoord σ α x) := by rfl

@[simp, grind =]
theorem cevStationarySol_apply (σ α C₁ C₂ x : ℝ) :
    cevStationarySol σ α C₁ C₂ x = fellerStationarySol α C₁ C₂ (fellerCoord σ α x) := by rfl

/-- Under $y = \frac{4\nu^2}{\sigma^2} x^{-1/\nu}$, the stationary Feller solution pulls back to
an affine function of $x > 0$. -/
theorem fellerStationarySol_comp_fellerCoord {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    cevStationarySol σ α C₁ C₂ x =
      C₁ + C₂ * (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α) * x := by
  have hν : fellerNu α ≠ 0 := fellerNu_ne_zero hα
  rw [cevStationarySol_def, fellerStationarySol_def, fellerCoord_eq_nu_form hα,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    show (-1 / fellerNu α) * (-fellerNu α) = (1 : ℝ) by field_simp, Real.rpow_one]
  ring

/-- Pulling back `fellerStationarySol` along `fellerCoord σ α` produces a classical solution of the
zero-rate forward CEV PDE on $\mathbb{R} \times (0, \infty)$. -/
theorem cevStationarySol_solvesCEVPDEOn {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (C₁ C₂ : ℝ) :
    SolvesCEVPDEOn σ α Set.univ (fun _ x ↦ cevStationarySol σ α C₁ C₂ x) :=
  (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr
    (fellerStationarySol_solvesFellerEqOn hα C₁ C₂)

/-! ### 2. Separable Solutions `\eqref{sep}` and Source Erratum 3a -/

/-- Literal printed separable formula \eqref{sep} of `arXiv:2501.18721v1` (Section 3, line 281),
which evaluates the Bessel functions at $\sqrt{2 c_{\mathrm{back}}(\alpha) y}$ rather than
$\sqrt{2 k y}$. -/
noncomputable def printedFellerSeparableSol (α K k C₁ C₂ t y : ℝ) : ℝ :=
  K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
    (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re +
      C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re))

/-- Unfolding formula for `printedFellerSeparableSol`. -/
theorem printedFellerSeparableSol_def (α K k C₁ C₂ t y : ℝ) :
    printedFellerSeparableSol α K k C₁ C₂ t y =
      K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re)) := by
  rfl

@[simp, grind =]
theorem printedFellerSeparableSol_apply (α K k C₁ C₂ t y : ℝ) :
    printedFellerSeparableSol α K k C₁ C₂ t y =
      K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * fellerBackwardC α * y))).re)) := by
  rfl

/-- Corrected separable solution $u(t, y) = K e^{-k t} y^{-\nu/2}
(C_1 J_{-\nu}(\sqrt{2 k y}) + C_2 Y_{-\nu}(\sqrt{2 k y}))$ of Feller's divergence equation
\eqref{FellerEq} with $a = 2$, $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$. -/
noncomputable def fellerSeparableSol (α K k C₁ C₂ t y : ℝ) : ℝ :=
  K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
    (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * y))).re +
      C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * y))).re))

/-- Unfolding formula for `fellerSeparableSol`. -/
theorem fellerSeparableSol_def (α K k C₁ C₂ t y : ℝ) :
    fellerSeparableSol α K k C₁ C₂ t y =
      K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * y))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * y))).re)) := by
  rfl

@[simp, grind =]
theorem fellerSeparableSol_apply (α K k C₁ C₂ t y : ℝ) :
    fellerSeparableSol α K k C₁ C₂ t y =
      K * Real.exp (-k * t) * (y ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * y))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * y))).re)) := by
  rfl

private lemma hasDerivAt_re_of_slitPlane {F : ℂ → ℂ} {F' : ℂ} {r : ℝ}
    (hF : HasDerivAt F F' (r : ℂ)) : HasDerivAt (fun s : ℝ ↦ (F (s : ℂ)).re) F'.re r := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hF.comp_ofReal

private lemma hasDerivAt_besselY_re {μ r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (Complex.besselY (μ : ℂ) (s : ℂ)).re)
      (deriv (Complex.besselY (μ : ℂ)) (r : ℂ)).re r := by
  have hd := Complex.hasDerivAt_besselY_div (μ : ℂ) (Complex.ofReal_mem_slitPlane.mpr hr)
  exact hd.deriv ▸ hasDerivAt_re_of_slitPlane hd

private lemma hasDerivAt_deriv_besselY_re {μ r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (fun s : ℝ ↦ (Complex.besselY (μ : ℂ) (s : ℂ)).re))
      (deriv (deriv (Complex.besselY (μ : ℂ))) (r : ℂ)).re r := by
  have hz : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hev : deriv (fun s : ℝ ↦ (Complex.besselY (μ : ℂ) (s : ℂ)).re) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (deriv (Complex.besselY (μ : ℂ)) (s : ℂ)).re := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hasDerivAt_besselY_re hs).deriv
  have hd2 : HasDerivAt (deriv (Complex.besselY (μ : ℂ)))
      (deriv (deriv (Complex.besselY (μ : ℂ))) (r : ℂ)) (r : ℂ) := by
    have hevC : deriv (Complex.besselY (μ : ℂ)) =ᶠ[𝓝 (r : ℂ)]
        fun w : ℂ ↦ (Complex.besselY ((μ : ℂ) - 1) w - Complex.besselY ((μ : ℂ) + 1) w) / 2 := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
      exact Complex.deriv_besselY_eq_sub_div (μ : ℂ) hw
    have hd := (((Complex.hasDerivAt_besselY_div ((μ : ℂ) - 1) hz).sub
      (Complex.hasDerivAt_besselY_div ((μ : ℂ) + 1) hz)).div_const 2).congr_of_eventuallyEq hevC
    exact hd.deriv ▸ hd
  exact (hasDerivAt_re_of_slitPlane hd2).congr_of_eventuallyEq hev

private lemma sq_mul_deriv_deriv_besselY_re_add {μ r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fun s : ℝ ↦ (Complex.besselY (μ : ℂ) (s : ℂ)).re)) r +
      r * deriv (fun s : ℝ ↦ (Complex.besselY (μ : ℂ) (s : ℂ)).re) r +
      (r ^ 2 - μ ^ 2) * (Complex.besselY (μ : ℂ) (r : ℂ)).re = 0 := by
  have hz : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hode := congrArg Complex.re (Complex.sq_mul_deriv_deriv_besselY_add (μ : ℂ) hz)
  rw [(hasDerivAt_deriv_besselY_re hr).deriv, (hasDerivAt_besselY_re hr).deriv]
  have hc1 : ((r : ℂ) ^ 2 * deriv (deriv (Complex.besselY (μ : ℂ))) (r : ℂ)).re =
      r ^ 2 * (deriv (deriv (Complex.besselY (μ : ℂ))) (r : ℂ)).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hc2 : ((r : ℂ) * deriv (Complex.besselY (μ : ℂ)) (r : ℂ)).re =
      r * (deriv (Complex.besselY (μ : ℂ)) (r : ℂ)).re := Complex.re_ofReal_mul _ _
  have hc3 : (((r : ℂ) ^ 2 - (μ : ℂ) ^ 2) * Complex.besselY (μ : ℂ) (r : ℂ)).re =
      (r ^ 2 - μ ^ 2) * (Complex.besselY (μ : ℂ) (r : ℂ)).re := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  simpa [Complex.add_re, hc1, hc2, hc3] using hode

private lemma feller_eigen_deriv2_alg {ν k y r f₀ f₁ f₂ : ℝ}
    (hy : y ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) (hr_sq : r ^ 2 = 2 * k * y) :
    (-ν / 2 * y ^ (-ν / 2 - 1)) * (-ν / (2 * y) * f₀ + k / r * f₁) +
      y ^ (-ν / 2) * ((ν / (2 * y ^ 2) * f₀ + -ν / (2 * y) * (f₁ * (k / r))) +
        (-(k ^ 2 / r ^ 3) * f₁ + k / r * (f₂ * (k / r)))) =
    y ^ (-ν / 2) * (ν * (ν + 2) / (4 * y ^ 2) * f₀ -
      (2 * ν + 1) * k / (2 * y * r) * f₁ + k / (2 * y) * f₂) := by
  have hy_sub : y ^ (-ν / 2 - 1) = y ^ (-ν / 2) * y⁻¹ := Real.rpow_sub_one hy (-ν / 2)
  have hf1 : -(k ^ 2 / r ^ 3) * f₁ = -(k / (2 * y * r)) * f₁ := by
    rw [show r ^ 3 = r ^ 2 * r by ring, hr_sq]
    field_simp [hy, hr, hk]
  have hf2 : k / r * (f₂ * (k / r)) = k / (2 * y) * f₂ := by
    rw [show k / r * (f₂ * (k / r)) = k ^ 2 / r ^ 2 * f₂ by ring, hr_sq]
    field_simp [hy, hk]
  rw [hy_sub, hf1, hf2]
  field_simp [hy, hr, hk]
  ring

private lemma feller_eigen_eval_alg {ν k y r f₀ f₁ f₂ p : ℝ}
    (hy : y ≠ 0) (hr : r ≠ 0) (hr_sq : r ^ 2 = 2 * k * y)
    (hode : r ^ 2 * f₂ + r * f₁ + (r ^ 2 - (-ν) ^ 2) * f₀ = 0) :
    2 * y * (p * (ν * (ν + 2) / (4 * y ^ 2) * f₀ -
        (2 * ν + 1) * k / (2 * y * r) * f₁ + k / (2 * y) * f₂)) +
      (2 * 2 - 2 * (1 - ν)) * (p * (-ν / (2 * y) * f₀ + k / r * f₁)) =
      -k * (p * f₀) := by
  have h1 : k / r = r / (2 * y) := by field_simp [hy, hr]; linarith [hr_sq]
  have h2 : (2 * ν + 1) * k / (2 * y * r) = (2 * ν + 1) * r / (4 * y ^ 2) := by
    calc (2 * ν + 1) * k / (2 * y * r) = (2 * ν + 1) / (2 * y) * (k / r) := by ring
      _ = (2 * ν + 1) / (2 * y) * (r / (2 * y)) := by rw [h1]
      _ = (2 * ν + 1) * r / (4 * y ^ 2) := by ring
  have h3 : k / (2 * y) = r ^ 2 / (4 * y ^ 2) := by
    rw [hr_sq, show 2 * k * y / (4 * y ^ 2) = k / (2 * y) * (y / y) by ring, div_self hy, mul_one]
  have hode' : r ^ 2 * f₂ + r * f₁ - ν ^ 2 * f₀ = -r ^ 2 * f₀ := by
    rw [show (-ν) ^ 2 = ν ^ 2 by ring] at hode; linarith
  rw [h1, h2, h3]
  calc
    2 * y * (p * (ν * (ν + 2) / (4 * y ^ 2) * f₀ -
        (2 * ν + 1) * r / (4 * y ^ 2) * f₁ + r ^ 2 / (4 * y ^ 2) * f₂)) +
      (2 * 2 - 2 * (1 - ν)) * (p * (-ν / (2 * y) * f₀ + r / (2 * y) * f₁))
      = (p / (2 * y)) * (r ^ 2 * f₂ + r * f₁ - ν ^ 2 * f₀) := by
          field_simp [hy]; ring
    _ = (p / (2 * y)) * (-r ^ 2 * f₀) := by rw [hode']
    _ = -k * (p * f₀) := by rw [hr_sq]; field_simp [hy]

private lemma feller_eigen_of_bessel_ode {α k : ℝ} (hα : α ≠ 1) (hk : 0 < k) {f : ℝ → ℝ}
    (hf1 : ∀ r > 0, DifferentiableAt ℝ f r) (hf2 : ∀ r > 0, DifferentiableAt ℝ (deriv f) r)
    (hode : ∀ r > 0, r ^ 2 * deriv (deriv f) r + r * deriv f r +
      (r ^ 2 - (-fellerNu α) ^ 2) * f r = 0) :
    ∀ y > 0,
      DifferentiableAt ℝ (fun z ↦ z ^ (-fellerNu α / 2) * f (Real.sqrt (2 * k * z))) y ∧
        DifferentiableAt ℝ
          (deriv (fun z ↦ z ^ (-fellerNu α / 2) * f (Real.sqrt (2 * k * z)))) y ∧
        fellerDivOp 2 0 (fellerBackwardC α)
          (fun z ↦ z ^ (-fellerNu α / 2) * f (Real.sqrt (2 * k * z))) y =
          -k * (y ^ (-fellerNu α / 2) * f (Real.sqrt (2 * k * y))) := by
  let ν : ℝ := fellerNu α
  let w : ℝ → ℝ := fun z ↦ z ^ (-ν / 2) * f (Real.sqrt (2 * k * z))
  have hr_deriv : ∀ z > 0, HasDerivAt (fun u ↦ Real.sqrt (2 * k * u))
      (k / Real.sqrt (2 * k * z)) z := by
    intro z hz
    have hsq : Real.sqrt (2 * k * z) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    refine (((hasDerivAt_id' z).const_mul (2 * k)).sqrt (by positivity)).congr_deriv ?_
    field_simp [hsq]
  have hw1 : ∀ z > 0, HasDerivAt w
      (z ^ (-ν / 2) * (-ν / (2 * z) * f (Real.sqrt (2 * k * z)) +
        k / Real.sqrt (2 * k * z) * deriv f (Real.sqrt (2 * k * z)))) z := by
    intro z hz
    have hr_pos : 0 < Real.sqrt (2 * k * z) := Real.sqrt_pos.mpr (by positivity)
    have hp := Real.hasDerivAt_rpow_const (p := -ν / 2) (Or.inl hz.ne')
    have hg := (hf1 _ hr_pos).hasDerivAt.comp z (hr_deriv z hz)
    refine (hp.mul hg).congr_deriv ?_
    have hz_ne : z ≠ 0 := hz.ne'
    rw [Real.rpow_sub_one hz_ne (-ν / 2)]
    dsimp only [Function.comp_apply]
    field_simp [hz_ne]
  have hw2 : ∀ y > 0, HasDerivAt (deriv w)
      (y ^ (-ν / 2) * (ν * (ν + 2) / (4 * y ^ 2) * f (Real.sqrt (2 * k * y)) -
        (2 * ν + 1) * k / (2 * y * Real.sqrt (2 * k * y)) * deriv f (Real.sqrt (2 * k * y)) +
        k / (2 * y) * deriv (deriv f) (Real.sqrt (2 * k * y)))) y := by
    intro y hy
    have hr_pos : 0 < Real.sqrt (2 * k * y) := Real.sqrt_pos.mpr (by positivity)
    have hev : deriv w =ᶠ[𝓝 y] fun z ↦
        z ^ (-ν / 2) * (-ν / (2 * z) * f (Real.sqrt (2 * k * z)) +
          k / Real.sqrt (2 * k * z) * deriv f (Real.sqrt (2 * k * z))) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (hw1 z hz).deriv
    have hp := Real.hasDerivAt_rpow_const (p := -ν / 2) (Or.inl hy.ne')
    have hy_ne : y ≠ 0 := hy.ne'
    have hr_ne : Real.sqrt (2 * k * y) ≠ 0 := hr_pos.ne'
    have hterm1 : HasDerivAt (fun z ↦ -ν / (2 * z) * f (Real.sqrt (2 * k * z)))
        (ν / (2 * y ^ 2) * f (Real.sqrt (2 * k * y)) +
          (-ν / (2 * y)) * (deriv f (Real.sqrt (2 * k * y)) * (k / Real.sqrt (2 * k * y)))) y := by
      have ha : HasDerivAt (fun z : ℝ ↦ -ν / (2 * z)) (ν / (2 * y ^ 2)) y := by
        refine (((hasDerivAt_id' y).const_mul (2 : ℝ)).inv (by positivity)
          |>.const_mul (-ν)).congr_deriv ?_
        field_simp [hy_ne]
      exact ha.mul ((hf1 _ hr_pos).hasDerivAt.comp y (hr_deriv y hy))
    have hterm2 : HasDerivAt (fun z ↦ k / Real.sqrt (2 * k * z) * deriv f (Real.sqrt (2 * k * z)))
        (-(k ^ 2 / Real.sqrt (2 * k * y) ^ 3) * deriv f (Real.sqrt (2 * k * y)) +
          (k / Real.sqrt (2 * k * y)) *
            (deriv (deriv f) (Real.sqrt (2 * k * y)) * (k / Real.sqrt (2 * k * y)))) y := by
      have ha : HasDerivAt (fun z : ℝ ↦ k / Real.sqrt (2 * k * z))
          (-(k ^ 2 / Real.sqrt (2 * k * y) ^ 3)) y := by
        refine ((hr_deriv y hy).inv hr_ne |>.const_mul k).congr_deriv ?_
        field_simp [hr_ne]
      have hb : HasDerivAt (fun z ↦ deriv f (Real.sqrt (2 * k * z)))
          (deriv (deriv f) (Real.sqrt (2 * k * y)) * (k / Real.sqrt (2 * k * y))) y :=
        (hf2 _ hr_pos).hasDerivAt.comp (h₂ := deriv f) y (hr_deriv y hy)
      exact ha.mul hb
    refine ((hp.mul (hterm1.add hterm2)).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Pi.add_apply]
    exact feller_eigen_deriv2_alg hy_ne hr_ne hk.ne' (Real.sq_sqrt (by positivity))
  intro y hy
  have hnhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using (hw1 z hz).differentiableAt
  refine ⟨(hw1 y hy).differentiableAt, (hw2 y hy).differentiableAt, ?_⟩
  rw [fellerDivOp_zero_drift_eq_expanded hnhds (hw2 y hy).differentiableAt,
    (hw1 y hy).deriv, (hw2 y hy).deriv, fellerBackwardC_eq_two_mul hα]
  have hr_pos : 0 < Real.sqrt (2 * k * y) := Real.sqrt_pos.mpr (by positivity)
  exact feller_eigen_eval_alg hy.ne' hr_pos.ne' (Real.sq_sqrt (by positivity))
    (hode _ hr_pos)

private lemma fellerSeparableSol_basisJ {α k : ℝ} (hα : α ≠ 1) (hk : 0 < k) :
    ∀ y > 0,
      DifferentiableAt ℝ (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * z))).re) y ∧
      DifferentiableAt ℝ (deriv (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * z))).re)) y ∧
      fellerDivOp 2 0 (fellerBackwardC α) (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * z))).re) y =
        -k * (y ^ (-fellerNu α / 2) *
          (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * y))).re) := by
  have heq : (fun r : ℝ ↦ (Complex.besselJ ((-fellerNu α : ℝ) : ℂ) (r : ℂ)).re) =
      Real.besselJ (-fellerNu α) := funext fun r ↦ (Real.besselJ_eq_re (-fellerNu α) r).symm
  have hbase := feller_eigen_of_bessel_ode (f := fun r : ℝ ↦
      (Complex.besselJ ((-fellerNu α : ℝ) : ℂ) (r : ℂ)).re) hα hk
    (fun r hr ↦ by rw [heq]; exact (Real.hasDerivAt_besselJ_div _ hr).differentiableAt)
    (fun r hr ↦ by
      rw [heq]
      have hev : deriv (Real.besselJ (-fellerNu α)) =ᶠ[𝓝 r]
          fun s ↦ (Real.besselJ (-fellerNu α - 1) s - Real.besselJ (-fellerNu α + 1) s) / 2 := by
        filter_upwards [Ioi_mem_nhds hr] with s hs using Real.deriv_besselJ_eq_sub_div _ hs
      exact (((Real.hasDerivAt_besselJ_div _ hr).sub
        (Real.hasDerivAt_besselJ_div _ hr)).div_const 2).congr_of_eventuallyEq hev
        |>.differentiableAt)
    (fun r hr ↦ by rw [heq]; exact Real.sq_mul_deriv_deriv_besselJ_add _ hr)
  intro y hy; simpa only [Complex.ofReal_neg] using hbase y hy

private lemma fellerSeparableSol_basisY {α k : ℝ} (hα : α ≠ 1) (hk : 0 < k) :
    ∀ y > 0,
      DifferentiableAt ℝ (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * z))).re) y ∧
      DifferentiableAt ℝ (deriv (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * z))).re)) y ∧
      fellerDivOp 2 0 (fellerBackwardC α) (fun z ↦ z ^ (-fellerNu α / 2) *
        (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * z))).re) y =
        -k * (y ^ (-fellerNu α / 2) *
          (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * y))).re) := by
  have hbase := feller_eigen_of_bessel_ode (f := fun r : ℝ ↦
      (Complex.besselY ((-fellerNu α : ℝ) : ℂ) (r : ℂ)).re) hα hk
    (fun r hr ↦ (hasDerivAt_besselY_re hr).differentiableAt)
    (fun r hr ↦ (hasDerivAt_deriv_besselY_re hr).differentiableAt)
    (fun r hr ↦ sq_mul_deriv_deriv_besselY_re_add hr)
  intro y hy; simpa only [Complex.ofReal_neg] using hbase y hy

private lemma fellerDivOp_zero_drift_linear_comb {c C₁ C₂ : ℝ} {w₁ w₂ : ℝ → ℝ} {y : ℝ}
    (hw₁ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w₁ z) (hw₂ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w₂ z)
    (hdw₁ : DifferentiableAt ℝ (deriv w₁) y) (hdw₂ : DifferentiableAt ℝ (deriv w₂) y) :
    fellerDivOp 2 0 c (fun z ↦ C₁ * w₁ z + C₂ * w₂ z) y =
      C₁ * fellerDivOp 2 0 c w₁ y + C₂ * fellerDivOp 2 0 c w₂ y := by
  have hd : deriv (fun z ↦ C₁ * w₁ z + C₂ * w₂ z) =ᶠ[𝓝 y]
      fun z ↦ C₁ * deriv w₁ z + C₂ * deriv w₂ z := by
    filter_upwards [hw₁, hw₂] with z hz₁ hz₂
    rw [deriv_fun_add (hz₁.const_mul C₁) (hz₂.const_mul C₂),
      deriv_const_mul_field C₁, deriv_const_mul_field C₂]
  have hd2 : deriv (deriv (fun z ↦ C₁ * w₁ z + C₂ * w₂ z)) y =
      C₁ * deriv (deriv w₁) y + C₂ * deriv (deriv w₂) y := by
    rw [hd.deriv_eq, deriv_fun_add (hdw₁.const_mul C₁) (hdw₂.const_mul C₂),
      deriv_const_mul_field C₁, deriv_const_mul_field C₂]
  have hnhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun u ↦ C₁ * w₁ u + C₂ * w₂ u) z := by
    filter_upwards [hw₁, hw₂] with z hz₁ hz₂ using (hz₁.const_mul C₁).add (hz₂.const_mul C₂)
  rw [fellerDivOp_zero_drift_eq_expanded hnhds
      (((hdw₁.const_mul C₁).add (hdw₂.const_mul C₂)).congr_of_eventuallyEq hd),
    fellerDivOp_zero_drift_eq_expanded hw₁ hdw₁,
    fellerDivOp_zero_drift_eq_expanded hw₂ hdw₂, hd2, hd.self_of_nhds]
  ring

/-- **Source Erratum 3a**: Under $\sigma > 0$ and $\alpha > 0$, taking $\alpha = 2$
($c_{\mathrm{back}}(2) = 1$, $\nu = 1/2$) and $K = 1, k = 2, C_1 = 1, C_2 = 0$, the literal printed
separable formula `\eqref{sep}` using $\sqrt{2 c_{\mathrm{back}}(\alpha) y}$ fails to satisfy
Feller's equation on $(0, 1)$. -/
theorem not_solvesFellerEqOn_printed_separable :
    ¬ SolvesFellerEqOn 2 0 (fellerBackwardC 2) (Set.Ioo 0 1)
      (printedFellerSeparableSol 2 1 2 1 0) := by
  rw [solvesFellerEqOn_iff]
  intro hsol
  have hc2 : fellerBackwardC 2 = 1 := by rw [fellerBackwardC_def]; norm_num
  have hν2 : fellerNu 2 = 1 / 2 := by rw [fellerNu_def]; norm_num
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  set y : ℝ := Real.pi ^ 2 / 32
  have hy_pos : 0 < y := by positivity
  have hy_lt : y < 1 := by dsimp only [y]; nlinarith [Real.pi_pos]
  obtain ⟨_, _, _, hpde⟩ := hsol (1 / 2) ⟨by norm_num, by norm_num⟩ y hy_pos
  let u₂ : ℝ → ℝ := fun z ↦ z ^ (-fellerNu 2 / 2) *
    (Complex.besselJ (-fellerNu 2) (Real.sqrt (2 * 1 * z))).re
  have hslice : printedFellerSeparableSol 2 1 2 1 0 (1 / 2) =
      fun z ↦ Real.exp (-1) * u₂ z := by
    ext z
    rw [printedFellerSeparableSol_def, hc2]
    dsimp only [u₂]
    norm_num
  have htime : (fun s ↦ printedFellerSeparableSol 2 1 2 1 0 s y) =
      fun s ↦ Real.exp (-2 * s) * u₂ y := by
    ext s
    rw [printedFellerSeparableSol_def, hc2]
    dsimp only [u₂]
    ring
  have hdt : deriv (fun s ↦ Real.exp (-2 * s) * u₂ y) (1 / 2) =
      -2 * Real.exp (-1) * u₂ y := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s) * u₂ y)
        (Real.exp (-2 * (1 / 2)) * (-2) * u₂ y) (1 / 2) :=
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (-2 : ℝ)).exp.mul_const (u₂ y)).congr_deriv
        (by ring)
    rw [hd.deriv]; ring_nf
  have hbasis :=
    (fellerSeparableSol_basisJ (α := 2) (k := 1) (by norm_num) zero_lt_one y hy_pos).2.2
  have hspat : fellerDivOp 2 0 (fellerBackwardC 2) (fun z ↦ Real.exp (-1) * u₂ z) y =
      -Real.exp (-1) * u₂ y := by
    have hnhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u₂ z := by
      filter_upwards [Ioi_mem_nhds hy_pos] with z hz
      exact (fellerSeparableSol_basisJ (α := 2) (k := 1) (by norm_num) zero_lt_one z hz).1
    have hdu₂ : DifferentiableAt ℝ (deriv u₂) y :=
      (fellerSeparableSol_basisJ (α := 2) (k := 1) (by norm_num) zero_lt_one y hy_pos).2.1
    have hd_fun : deriv (fun z ↦ Real.exp (-1) * u₂ z) = fun z ↦ Real.exp (-1) * deriv u₂ z :=
      funext fun _ ↦ deriv_const_mul_field _
    change fellerDivOp 2 0 (fellerBackwardC 2) u₂ y = -1 * u₂ y at hbasis
    have hspat' : fellerDivOp 2 0 (fellerBackwardC 2) (fun z ↦ Real.exp (-1) * u₂ z) y =
        Real.exp (-1) * fellerDivOp 2 0 (fellerBackwardC 2) u₂ y := by
      rw [fellerDivOp_zero_drift_eq_expanded (hnhds.mono fun _ hz ↦ hz.const_mul _)
          (by rw [hd_fun]; exact hdu₂.const_mul _),
        fellerDivOp_zero_drift_eq_expanded hnhds hdu₂,
        deriv_const_mul_field, hd_fun, deriv_const_mul_field]
      ring
    rw [hspat', hbasis]; ring
  rw [htime, hslice, hdt, hspat] at hpde
  have hu₂_zero : u₂ y = 0 := by
    have hmul : Real.exp (-1) * u₂ y = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _)
  have hsqrt_eq : Real.sqrt (2 * 1 * y) = Real.pi / 4 := by
    rw [show 2 * 1 * y = (Real.pi / 4) ^ 2 by dsimp only [y]; ring, Real.sqrt_sq (by positivity)]
  have hJ : (Complex.besselJ (-fellerNu 2) (Real.sqrt (2 * 1 * y))).re =
      Real.sqrt (2 / (Real.pi * (Real.pi / 4))) * Real.cos (Real.pi / 4) := by
    have hcast : (-fellerNu 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by rw [hν2]; push_cast; ring
    rw [hcast, ← Real.besselJ_eq_re, hsqrt_eq, Real.besselJ_neg_one_half (by positivity)]
  have hu₂_pos : 0 < u₂ y := by
    dsimp only [u₂]; rw [hJ]
    have h1 : 0 < y ^ (-fellerNu 2 / 2) := Real.rpow_pos_of_pos hy_pos _
    have h2 : 0 < Real.sqrt (2 / (Real.pi * (Real.pi / 4))) := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    positivity
  linarith

/-- For $\alpha \ne 1$ and $k > 0$, `fellerSeparableSol` is a classical solution of Feller's
divergence equation \eqref{FellerEq} with $a = 2$, $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem fellerSeparableSol_solvesFellerEqOn {α : ℝ} (hα : α ≠ 1) (K : ℝ) {k : ℝ} (hk : 0 < k)
    (C₁ C₂ : ℝ) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) Set.univ (fellerSeparableSol α K k C₁ C₂) := by
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  let w₁ : ℝ → ℝ := fun z ↦ z ^ (-fellerNu α / 2) *
    (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * z))).re
  let w₂ : ℝ → ℝ := fun z ↦ z ^ (-fellerNu α / 2) *
    (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * z))).re
  let u₂ : ℝ → ℝ := fun z ↦ C₁ * w₁ z + C₂ * w₂ z
  have hu₂_prop : ∀ y > 0, DifferentiableAt ℝ u₂ y ∧ DifferentiableAt ℝ (deriv u₂) y ∧
      fellerDivOp 2 0 (fellerBackwardC α) u₂ y = -k * u₂ y := by
    intro y hy
    have h1 := fellerSeparableSol_basisJ hα hk
    have h2 := fellerSeparableSol_basisY hα hk
    have hw₁_nhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w₁ z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (h1 z hz).1
    have hw₂_nhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ w₂ z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (h2 z hz).1
    have hd : deriv u₂ =ᶠ[𝓝 y] fun z ↦ C₁ * deriv w₁ z + C₂ * deriv w₂ z := by
      filter_upwards [hw₁_nhds, hw₂_nhds] with z hz₁ hz₂
      rw [deriv_fun_add (hz₁.const_mul C₁) (hz₂.const_mul C₂),
        deriv_const_mul_field C₁, deriv_const_mul_field C₂]
    refine ⟨((hw₁_nhds.self_of_nhds).const_mul C₁).add ((hw₂_nhds.self_of_nhds).const_mul C₂),
      (((h1 y hy).2.1.const_mul C₁).add ((h2 y hy).2.1.const_mul C₂)).congr_of_eventuallyEq hd,
      ?_⟩
    rw [fellerDivOp_zero_drift_linear_comb hw₁_nhds hw₂_nhds (h1 y hy).2.1 (h2 y hy).2.1,
      (h1 y hy).2.2, (h2 y hy).2.2]
    dsimp only [u₂]; ring
  intro t _ y hy
  have htime : (fun s ↦ fellerSeparableSol α K k C₁ C₂ s y) =
      fun s ↦ K * Real.exp (-k * s) * u₂ y := by
    ext s; rw [fellerSeparableSol_def]; dsimp only [u₂, w₁, w₂]; ring
  have hspace : fellerSeparableSol α K k C₁ C₂ t = fun z ↦ (K * Real.exp (-k * t)) * u₂ z := by
    ext z; rw [fellerSeparableSol_def]; dsimp only [u₂, w₁, w₂]; ring
  have hdt : HasDerivAt (fun s ↦ K * Real.exp (-k * s) * u₂ y)
      (K * (Real.exp (-k * t) * (-k)) * u₂ y) t :=
    ((((hasDerivAt_id' t).const_mul (-k)).exp.const_mul K).mul_const (u₂ y)).congr_deriv (by ring)
  obtain ⟨hdu₂, hd2u₂, heig⟩ := hu₂_prop y hy
  have hnhds_u₂ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u₂ z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using (hu₂_prop z hz).1
  have hd_space : deriv (fun z ↦ (K * Real.exp (-k * t)) * u₂ z) =
      fun z ↦ (K * Real.exp (-k * t)) * deriv u₂ z := funext fun _ ↦ deriv_const_mul_field _
  refine ⟨by rw [htime]; exact hdt.differentiableAt,
    by rw [hspace]; exact hdu₂.const_mul _,
    by rw [hspace, hd_space]; exact hd2u₂.const_mul _, ?_⟩
  rw [htime, hdt.deriv, hspace,
    ← fellerDivOp_zero_drift_eq_expanded (hnhds_u₂.mono fun _ hz ↦ hz.const_mul _)
      (by rw [hd_space]; exact hd2u₂.const_mul _)]
  have hlin : fellerDivOp 2 0 (fellerBackwardC α) (fun z ↦ (K * Real.exp (-k * t)) * u₂ z) y =
      (K * Real.exp (-k * t)) * fellerDivOp 2 0 (fellerBackwardC α) u₂ y := by
    rw [fellerDivOp_zero_drift_eq_expanded (hnhds_u₂.mono fun _ hz ↦ hz.const_mul _)
        (by rw [hd_space]; exact hd2u₂.const_mul _),
      fellerDivOp_zero_drift_eq_expanded hnhds_u₂ hd2u₂,
      deriv_const_mul_field, hd_space, deriv_const_mul_field]
    ring
  rw [hlin, heig]; ring

/-- For $k > 0$ and any fixed $y \in \mathbb{R}$, the separable solution \eqref{sep} decays to $0$
as $t \to +\infty$. -/
theorem tendsto_fellerSeparableSol_atTop_time (α K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ C₂ y : ℝ) :
    Tendsto (fun t ↦ fellerSeparableSol α K k C₁ C₂ t y) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  simpa [fellerSeparableSol_def] using (tendsto_const_nhds.mul hexp).mul_const _

/-- Separable CEV solution obtained by pulling back `fellerSeparableSol` along
$y = \mathrm{fellerCoord}(\sigma, \alpha, x)$. -/
noncomputable def cevSeparableSol (σ α K k C₁ C₂ t x : ℝ) : ℝ :=
  fellerSeparableSol α K k C₁ C₂ t (fellerCoord σ α x)

/-- Unfolding formula for `cevSeparableSol`. -/
theorem cevSeparableSol_def (σ α K k C₁ C₂ t x : ℝ) :
    cevSeparableSol σ α K k C₁ C₂ t x =
      fellerSeparableSol α K k C₁ C₂ t (fellerCoord σ α x) := by rfl

@[simp, grind =]
theorem cevSeparableSol_apply (σ α K k C₁ C₂ t x : ℝ) :
    cevSeparableSol σ α K k C₁ C₂ t x =
      fellerSeparableSol α K k C₁ C₂ t (fellerCoord σ α x) := by rfl

/-- For $\sigma > 0$, $\alpha \ne 1$, and $k > 0$, `cevSeparableSol` solves the zero-rate forward
CEV PDE on $\mathbb{R} \times (0, \infty)$. -/
theorem cevSeparableSol_solvesCEVPDEOn {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (K : ℝ) {k : ℝ}
    (hk : 0 < k) (C₁ C₂ : ℝ) :
    SolvesCEVPDEOn σ α Set.univ (cevSeparableSol σ α K k C₁ C₂) :=
  (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr
    (fellerSeparableSol_solvesFellerEqOn hα K hk C₁ C₂)

end Papers.arxiv_2501_18721
