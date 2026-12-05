module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import Papers.arxiv_2510_04558.PeriodEquation
public import Papers.arxiv_2510_04558.EllipticPullback
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Solution to the New Inversion Problem

This module formalizes Section 7 (Main Theorem, lines 555–573) and its link to Section 5
(diagram `(*)`, lines 245–291) of Kyoji Saito's preprint *Winding quotients for virtual period
maps of rank 1* (`arXiv:2510.04558`, CC0 1.0).

Given `τ ∈ ℍ` and `q = monodromyMultiplier τ = exp(2πi τ)`, the functions
`X(w) = (2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ)` (`windingX`) and
`Y(w) = (2πi)^3 w ∂_w 𝒲(w, q)` (`windingY`) define a `q^ℤ`-invariant holomorphic projective
morphism `ℂ_w^× → E_τ ⊂ ℙ²` (extending holomorphically across the poles `1 - w q^m = 0` via
`(0 : 1 : 0)`) that identifies `ℂ_w^× ⧸ q^ℤ` with `E_τ(ℂ)` and makes diagram `(*)` of
Section 5 commute.

## Main declarations

* `Papers.arxiv_2510_04558.windingX`, `Papers.arxiv_2510_04558.windingY`:
  the coordinate functions `(2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ)` and `(2πi)^3 w ∂_w 𝒲(w, q)`,
  their `q`-periodicity, `w ↦ w⁻¹` symmetries, holomorphy off poles, and the Weierstrass cubic
  `Y^2 = 4 X^3 - g_2 X - g_3` (`windingX_windingY_equation`).
* `Papers.arxiv_2510_04558.windingCurveCoords`,
  `Papers.arxiv_2510_04558.windingProjectiveCoords`,
  `Papers.arxiv_2510_04558.windingProjectiveCurvePoint`,
  `Papers.arxiv_2510_04558.windingCurvePoint`, `Papers.arxiv_2510_04558.windingProjectivePoint`:
  homogeneous coordinates and maps `ℂ_w^× → E_τ(ℂ)` and `ℂ_w^× → ℙ²(ℂ)`.
* `Papers.arxiv_2510_04558.windingCurvePoint_eq_rangeToEllipticCurve`,
  `Papers.arxiv_2510_04558.diagram_star_commutative`,
  `Papers.arxiv_2510_04558.windingCurvePoint_surjective`: commutativity of diagram `(*)` and
  surjectivity onto `E_τ(ℂ)`.
* `Papers.arxiv_2510_04558.exists_analyticAt_windingCurveCoords`,
  `Papers.arxiv_2510_04558.exists_analyticAt_windingProjectivePoint`,
  `Papers.arxiv_2510_04558.continuous_windingProjectiveCurvePoint`,
  `Papers.arxiv_2510_04558.continuous_windingProjectivePoint`: holomorphy and continuity on all of
  `ℂ_w^×`, including across the poles `w = q^(-m)`.
* `Papers.arxiv_2510_04558.section7_inversion_theorem`: combined statement of the Main Theorem
  in Section 7.
* `Papers.arxiv_2510_04558.witness_inversionProblem_I`: joint non-vacuity witness at `τ = i`
  on both a regular 2-torsion point `w = -1` and the pole `w = 1`.

## Source correspondence

Formalizes Section 7 (lines 555–573) and its connection to Section 5 diagram `(*)` (lines
245–282) of `WindMorphism12_5Final.tex`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped LinearAlgebra.Projectivization Real

namespace Papers.arxiv_2510_04558

/-! ### Private analytic and algebraic helpers -/

private lemma analyticAt_vecCons3 {f g h : ℂ → ℂ} {w₀ : ℂ}
    (hf : AnalyticAt ℂ f w₀) (hg : AnalyticAt ℂ g w₀) (hh : AnalyticAt ℂ h w₀) :
    AnalyticAt ℂ (fun w ↦ ![f w, g w, h w]) w₀ := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> assumption

private lemma cexp_two_pi_I_mul_div_two_pi_I {w : ℂ} (hw : w ≠ 0) :
    cexp (2 * π * Complex.I * (Complex.log w / (2 * π * Complex.I))) = w := by
  rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hw]

private lemma localU_analyticAt (w₀ : ℂ) (hw₀ : w₀ ≠ 0) :
    AnalyticAt ℂ
      (fun w : ℂ ↦ Complex.log w₀ / (2 * π * Complex.I) +
        Complex.log (w / w₀) / (2 * π * Complex.I)) w₀ := by
  have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / w₀) w₀ := analyticAt_id.div_const
  have hlog : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (w / w₀)) w₀ := by
    refine hdiv.clog ?_
    rw [div_self hw₀]
    exact Complex.one_mem_slitPlane
  exact analyticAt_const.add hlog.div_const

private lemma cexp_two_pi_I_mul_localU_eventually (w₀ : ℂ) (hw₀ : w₀ ≠ 0) :
    ∀ᶠ w in 𝓝 w₀,
      w ≠ 0 ∧
      cexp (2 * π * Complex.I * (Complex.log w₀ / (2 * π * Complex.I) +
        Complex.log (w / w₀) / (2 * π * Complex.I))) = w := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hw₀] with w hw
  have hdiv0 : w / w₀ ≠ 0 := div_ne_zero hw hw₀
  refine ⟨hw, ?_⟩
  rw [mul_add, Complex.exp_add, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero,
    mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hw₀, Complex.exp_log hdiv0,
    mul_div_cancel₀ _ hw₀]

/-! ### The coordinate functions `X(w)` and `Y(w)` -/

/-- The first coordinate function
`X_τ(w) = (2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ)` (`q = exp(2πi τ)`) on `ℂ_w^×`. -/
def windingX (τ : ℍ) (w : ℂ) : ℂ :=
  (2 * π * Complex.I) ^ 2 * windingW w (monodromyMultiplier τ) -
    π ^ 2 / 3 * EisensteinSeries.E2 τ

theorem windingX_def (τ : ℍ) (w : ℂ) :
    windingX τ w = (2 * π * Complex.I) ^ 2 * windingW w (monodromyMultiplier τ) -
      π ^ 2 / 3 * EisensteinSeries.E2 τ := by rfl

/-- The second coordinate function
`Y_τ(w) = (2πi)^3 w ∂_w 𝒲(w, q)` (`q = exp(2πi τ)`) on `ℂ_w^×`. -/
def windingY (τ : ℍ) (w : ℂ) : ℂ :=
  (2 * π * Complex.I) ^ 3 * (w * deriv (fun z : ℂ ↦ windingW z (monodromyMultiplier τ)) w)

theorem windingY_def (τ : ℍ) (w : ℂ) :
    windingY τ w =
      (2 * π * Complex.I) ^ 3 * (w * deriv (fun z : ℂ ↦ windingW z (monodromyMultiplier τ)) w) := by
  rfl

/-- Pullback identity for `windingX` along `w = exp(2πi u)`: `X_τ(exp(2πi u)) = ℘(u, τ)`. -/
theorem windingX_cexp (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    windingX τ (cexp (2 * π * Complex.I * u)) = τ.periodPair.weierstrassP u :=
  (weierstrassP_periodPair_eq τ hu).symm

/-- Pullback identity for `windingY` along `w = exp(2πi u)`: `Y_τ(exp(2πi u)) = ℘'(u, τ)`. -/
theorem windingY_cexp (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    windingY τ (cexp (2 * π * Complex.I * u)) = τ.periodPair.derivWeierstrassP u :=
  (derivWeierstrassP_periodPair_eq τ hu).symm

private lemma hdiv_zpow_mul {τ : ℍ} {w : ℂ}
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) (r m : ℤ) :
    1 - (monodromyMultiplier τ ^ r * w) * monodromyMultiplier τ ^ m ≠ 0 := by
  have heq : (monodromyMultiplier τ ^ r * w) * monodromyMultiplier τ ^ m =
      w * monodromyMultiplier τ ^ (r + m) := by
    rw [zpow_add₀ (monodromyMultiplier_ne_zero τ)]
    ring
  rw [heq]
  exact hdiv (r + m)

/-- Multiplicative `q`-periodicity of `windingX`: `X_τ(q w) = X_τ(w)` for `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingX_mul_monodromy (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingX τ (monodromyMultiplier τ * w) = windingX τ w := by
  rw [windingX_def, windingX_def, windingW_mul_left hw (monodromyMultiplier_ne_zero τ)
    (norm_monodromyMultiplier_lt_one τ) hdiv]

/-- Multiplicative `q`-periodicity of `windingY`: `Y_τ(q w) = Y_τ(w)` for `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingY_mul_monodromy (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingY τ (monodromyMultiplier τ * w) = windingY τ w := by
  let q : ℂ := monodromyMultiplier τ
  have hq0 : q ≠ 0 := monodromyMultiplier_ne_zero τ
  have hq : ‖q‖ < 1 := norm_monodromyMultiplier_lt_one τ
  have hqw : q * w ≠ 0 := mul_ne_zero hq0 hw
  have hdiv_qw : ∀ m : ℤ, 1 - (q * w) * q ^ m ≠ 0 := fun m ↦ by
    have heq : (q * w) * q ^ m = w * q ^ (m + 1) := by rw [zpow_add_one₀ hq0]; ring
    rw [heq]
    exact hdiv (m + 1)
  have hf : DifferentiableAt ℂ (fun z : ℂ ↦ windingW z q) (q * w) :=
    (analyticAt_windingW hqw hq0 hq hdiv_qw).differentiableAt
  have hfg : (fun z : ℂ ↦ windingW z q) =ᶠ[𝓝 w] fun z : ℂ ↦ windingW (q * z) q := by
    filter_upwards [eventually_nhds_one_sub_zpow_ne_zero hw hq0 hq hdiv] with z ⟨hz0, hzdiv⟩
    exact (windingW_mul_left hz0 hq0 hq hzdiv).symm
  have hg_hd : HasDerivAt (fun z : ℂ ↦ q * z) q w := by
    simpa using (hasDerivAt_id w).const_mul q
  have hc : HasDerivAt (fun z : ℂ ↦ windingW (q * z) q)
      (deriv (fun z : ℂ ↦ windingW z q) (q * w) * q) w :=
    hf.hasDerivAt.comp w hg_hd
  have heq : deriv (fun z : ℂ ↦ windingW z q) w =
      deriv (fun z : ℂ ↦ windingW z q) (q * w) * q :=
    (hc.congr_of_eventuallyEq hfg).deriv
  have hderiv : q * w * deriv (fun z : ℂ ↦ windingW z q) (q * w) =
      w * deriv (fun z : ℂ ↦ windingW z q) w := by
    rw [heq]
    ring
  rw [windingY_def, windingY_def]
  exact congr_arg ((2 * π * Complex.I) ^ 3 * ·) hderiv

/-- `q^ℤ`-invariance of `windingX`: `X_τ(q^n w) = X_τ(w)` for `n ∈ ℤ` and `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingX_zpow_mul_monodromy (τ : ℍ) (n : ℤ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingX τ (monodromyMultiplier τ ^ n * w) = windingX τ w := by
  have hq0 : monodromyMultiplier τ ≠ 0 := monodromyMultiplier_ne_zero τ
  induction n using Int.induction_on generalizing w with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hq0, mul_comm (monodromyMultiplier τ ^ (k : ℤ)), mul_assoc,
      windingX_mul_monodromy τ (mul_ne_zero (zpow_ne_zero _ hq0) hw) (hdiv_zpow_mul hdiv (k : ℤ)),
      ih hw hdiv]
  | pred k ih =>
    have hstep := windingX_mul_monodromy τ (mul_ne_zero (zpow_ne_zero _ hq0) hw)
      (hdiv_zpow_mul hdiv (-(k : ℤ) - 1))
    rw [← mul_assoc, ← zpow_one_add₀ hq0,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at hstep
    exact hstep.symm.trans (ih hw hdiv)

/-- `q^ℤ`-invariance of `windingY`: `Y_τ(q^n w) = Y_τ(w)` for `n ∈ ℤ` and `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingY_zpow_mul_monodromy (τ : ℍ) (n : ℤ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingY τ (monodromyMultiplier τ ^ n * w) = windingY τ w := by
  have hq0 : monodromyMultiplier τ ≠ 0 := monodromyMultiplier_ne_zero τ
  induction n using Int.induction_on generalizing w with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hq0, mul_comm (monodromyMultiplier τ ^ (k : ℤ)), mul_assoc,
      windingY_mul_monodromy τ (mul_ne_zero (zpow_ne_zero _ hq0) hw) (hdiv_zpow_mul hdiv (k : ℤ)),
      ih hw hdiv]
  | pred k ih =>
    have hstep := windingY_mul_monodromy τ (mul_ne_zero (zpow_ne_zero _ hq0) hw)
      (hdiv_zpow_mul hdiv (-(k : ℤ) - 1))
    rw [← mul_assoc, ← zpow_one_add₀ hq0,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at hstep
    exact hstep.symm.trans (ih hw hdiv)

/-- Inversion symmetry of `windingX`: `X_τ(w⁻¹) = X_τ(w)` for `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingX_inv (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingX τ w⁻¹ = windingX τ w := by
  rw [windingX_def, windingX_def, windingW_inv hw (monodromyMultiplier_ne_zero τ)
    (norm_monodromyMultiplier_lt_one τ) hdiv]

/-- Antisymmetry of `windingY` under inversion: `Y_τ(w⁻¹) = -Y_τ(w)` for `w ≠ 0` away from
`{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingY_inv (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingY τ w⁻¹ = -windingY τ w := by
  let q : ℂ := monodromyMultiplier τ
  have hq0 : q ≠ 0 := monodromyMultiplier_ne_zero τ
  have hq : ‖q‖ < 1 := norm_monodromyMultiplier_lt_one τ
  have hdiv_inv : ∀ m : ℤ, 1 - w⁻¹ * q ^ m ≠ 0 := fun m h0 ↦ hdiv (-m) (by
    have h1 : w⁻¹ * q ^ m = 1 := (sub_eq_zero.mp h0).symm
    have hqm : q ^ m ≠ 0 := zpow_ne_zero m hq0
    have heq : w * q ^ (-m) = 1 := by
      rw [zpow_neg]
      field_simp [hw, hqm] at h1 ⊢
      exact h1.symm
    rw [heq, sub_self])
  have hf : DifferentiableAt ℂ (fun z : ℂ ↦ windingW z q) w⁻¹ :=
    (analyticAt_windingW (inv_ne_zero hw) hq0 hq hdiv_inv).differentiableAt
  have hinv_eq : ∀ᶠ z in 𝓝 w, windingW z q = windingW z⁻¹ q := by
    filter_upwards [eventually_nhds_one_sub_zpow_ne_zero hw hq0 hq hdiv] with z ⟨hz0, hzdiv⟩
    exact (windingW_inv hz0 hq0 hq hzdiv).symm
  have hc : HasDerivAt (fun z : ℂ ↦ windingW z⁻¹ q)
      (deriv (fun z : ℂ ↦ windingW z q) w⁻¹ * (-(w ^ 2)⁻¹)) w :=
    hf.hasDerivAt.comp w (hasDerivAt_inv hw)
  have heq : deriv (fun z : ℂ ↦ windingW z q) w =
      deriv (fun z : ℂ ↦ windingW z q) w⁻¹ * (-(w ^ 2)⁻¹) :=
    (hc.congr_of_eventuallyEq hinv_eq).deriv
  have hderiv : w⁻¹ * deriv (fun z : ℂ ↦ windingW z q) w⁻¹ =
      -(w * deriv (fun z : ℂ ↦ windingW z q) w) := by
    rw [heq]
    field_simp [hw]
  rw [windingY_def, windingY_def, hderiv]
  ring

/-- `windingX τ` is analytic at every `w ≠ 0` avoiding the poles `1 - w q^m = 0`. -/
theorem analyticAt_windingX (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    AnalyticAt ℂ (windingX τ) w := by
  have hW := analyticAt_windingW hw (monodromyMultiplier_ne_zero τ)
    (norm_monodromyMultiplier_lt_one τ) hdiv
  exact (analyticAt_const.mul hW).sub analyticAt_const

/-- `windingY τ` is analytic at every `w ≠ 0` avoiding the poles `1 - w q^m = 0`. -/
theorem analyticAt_windingY (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    AnalyticAt ℂ (windingY τ) w := by
  have hW := analyticAt_windingW hw (monodromyMultiplier_ne_zero τ)
    (norm_monodromyMultiplier_lt_one τ) hdiv
  exact analyticAt_const.mul (analyticAt_id.mul hW.deriv)

/-- Away from the poles `1 - w q^m = 0`, `(X_τ(w), Y_τ(w))` satisfies the Weierstrass cubic
differential equation `Y^2 = 4 X^3 - g_2 X - g_3`. -/
theorem windingX_windingY_equation (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingY τ w ^ 2 =
      4 * windingX τ w ^ 3 - τ.periodPair.g₂ * windingX τ w - τ.periodPair.g₃ := by
  let u : ℂ := Complex.log w / (2 * π * Complex.I)
  have hexp : cexp (2 * π * Complex.I * u) = w := cexp_two_pi_I_mul_div_two_pi_I hw
  have hu : u ∉ τ.periodPair.lattice := by
    rw [mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero]
    push Not
    simpa only [hexp] using hdiv
  rw [← hexp, windingX_cexp τ hu, windingY_cexp τ hu]
  have heq := τ.periodPair.equation_weierstrassP hu
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
    PeriodPair.weierstrassCurve_a₆] at heq
  linear_combination 4 * heq

/-- Away from the poles `1 - w q^m = 0`, `(X_τ(w), Y_τ(w) / 2)` is a nonsingular affine point on
`τ.periodPair.weierstrassCurve`. -/
theorem weierstrassCurve_affine_nonsingular_winding (τ : ℍ) {w : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    τ.periodPair.weierstrassCurve.toAffine.Nonsingular (windingX τ w) (windingY τ w / 2) := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
    PeriodPair.weierstrassCurve_a₆]
  linear_combination (windingX_windingY_equation τ hw hdiv) / 4

/-! ### Homogeneous coordinates and morphisms to `E_τ(ℂ)` and `ℙ²(ℂ)` -/

/-- Homogeneous coordinates on `τ.periodPair.weierstrassCurve.toProjective` (`y = ℘' / 2`):
`![0, 1, 0]` at a pole `1 - w q^m = 0`, and `![X_τ(w), Y_τ(w) / 2, 1]` elsewhere. -/
def windingCurveCoords (τ : ℍ) (w : ℂ) : Fin 3 → ℂ := by
  classical
  exact if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
  else ![windingX τ w, windingY τ w / 2, 1]

theorem windingCurveCoords_of_pole {τ : ℍ} {w : ℂ}
    (hpole : ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0) :
    windingCurveCoords τ w = ![0, 1, 0] := by
  classical
  change (if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
    else ![windingX τ w, windingY τ w / 2, 1]) = ![0, 1, 0]
  split_ifs
  rfl

theorem windingCurveCoords_of_not_pole {τ : ℍ} {w : ℂ}
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingCurveCoords τ w = ![windingX τ w, windingY τ w / 2, 1] := by
  classical
  change (if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
    else ![windingX τ w, windingY τ w / 2, 1]) = ![windingX τ w, windingY τ w / 2, 1]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact absurd hm (hdiv m)
  · rfl

/-- For every `w ≠ 0`, `windingCurveCoords τ w` is a nonsingular projective point representative on
`τ.periodPair.weierstrassCurve.toProjective`. -/
theorem windingCurveCoords_nonsingular (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    τ.periodPair.weierstrassCurve.toProjective.Nonsingular (windingCurveCoords τ w) := by
  by_cases hpole : ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0
  · rw [windingCurveCoords_of_pole hpole]
    exact WeierstrassCurve.Projective.nonsingular_zero
  · have hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0 := by
      push Not at hpole
      exact hpole
    rw [windingCurveCoords_of_not_pole hdiv, WeierstrassCurve.Projective.nonsingular_some]
    exact weierstrassCurve_affine_nonsingular_winding τ hw hdiv

/-- Projective homogeneous coordinates from Section 7:
`((2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ) : (2πi)^3 w ∂_w 𝒲(w, q) : 1)` away from the poles
`1 - w q^m = 0`, and `(0 : 1 : 0)` at the poles. -/
def windingProjectiveCoords (τ : ℍ) (w : ℂ) : Fin 3 → ℂ := by
  classical
  exact if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
  else ![windingX τ w, windingY τ w, 1]

theorem windingProjectiveCoords_of_pole {τ : ℍ} {w : ℂ}
    (hpole : ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0) :
    windingProjectiveCoords τ w = ![0, 1, 0] := by
  classical
  change (if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
    else ![windingX τ w, windingY τ w, 1]) = ![0, 1, 0]
  split_ifs
  rfl

theorem windingProjectiveCoords_of_not_pole {τ : ℍ} {w : ℂ}
    (hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0) :
    windingProjectiveCoords τ w = ![windingX τ w, windingY τ w, 1] := by
  classical
  change (if ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0 then ![0, 1, 0]
    else ![windingX τ w, windingY τ w, 1]) = ![windingX τ w, windingY τ w, 1]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact absurd hm (hdiv m)
  · rfl

theorem windingProjectiveCoords_ne_zero (τ : ℍ) (w : ℂ) :
    windingProjectiveCoords τ w ≠ 0 := by
  by_cases hpole : ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0
  · rw [windingProjectiveCoords_of_pole hpole]
    intro h0
    have h1 := congrFun h0 1
    simp at h1
  · have hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0 := by
      push Not at hpole
      exact hpole
    rw [windingProjectiveCoords_of_not_pole hdiv]
    intro h0
    have h2 := congrFun h0 2
    simp at h2

/-- For every `w ≠ 0`, `windingProjectiveCoords τ w` satisfies the homogeneous Weierstrass cubic
`Y^2 Z = 4 X^3 - g_2 X Z^2 - g_3 Z^3` in `ℙ²(ℂ)`. -/
theorem windingProjectiveCoords_equation (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    let P := windingProjectiveCoords τ w
    P 1 ^ 2 * P 2 =
      4 * P 0 ^ 3 - τ.periodPair.g₂ * P 0 * P 2 ^ 2 - τ.periodPair.g₃ * P 2 ^ 3 := by
  intro P
  dsimp only [P]
  by_cases hpole : ∃ m : ℤ, 1 - w * monodromyMultiplier τ ^ m = 0
  · rw [windingProjectiveCoords_of_pole hpole]
    simp
  · have hdiv : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0 := by
      push Not at hpole
      exact hpole
    rw [windingProjectiveCoords_of_not_pole hdiv]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one] using
      windingX_windingY_equation τ hw hdiv

/-- The projective Weierstrass curve morphism `ℂ_w^× → E_τ(ℂ)` valued in
`τ.periodPair.weierstrassCurve.toProjective.Point`. -/
def windingProjectiveCurvePoint (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    τ.periodPair.weierstrassCurve.toProjective.Point :=
  WeierstrassCurve.Projective.Point.mk
    ((WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
      (windingCurveCoords_nonsingular τ w.2))

theorem windingProjectiveCurvePoint_def (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingProjectiveCurvePoint τ w =
      WeierstrassCurve.Projective.Point.mk
        ((WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
          (windingCurveCoords_nonsingular τ w.2)) := by rfl

/-- The affine Weierstrass curve morphism `ℂ_w^× → E_τ(ℂ)` induced by `windingProjectiveCurvePoint`.
-/
def windingCurvePoint (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    τ.periodPair.weierstrassCurve.toAffine.Point :=
  WeierstrassCurve.Projective.Point.toAffineLift (windingProjectiveCurvePoint τ w)

theorem windingCurvePoint_def (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingCurvePoint τ w =
      WeierstrassCurve.Projective.Point.toAffineLift (windingProjectiveCurvePoint τ w) := by rfl

@[simp]
theorem windingCurvePoint_of_pole {τ : ℍ} {w : {w : ℂ // w ≠ 0}}
    (hpole : ∃ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m = 0) :
    windingCurvePoint τ w = 0 := by
  rw [windingCurvePoint_def, windingProjectiveCurvePoint_def,
    WeierstrassCurve.Projective.Point.toAffineLift_eq, windingCurveCoords_of_pole hpole,
    WeierstrassCurve.Projective.Point.toAffine_zero]

theorem windingCurvePoint_of_not_pole {τ : ℍ} {w : {w : ℂ // w ≠ 0}}
    (hdiv : ∀ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m ≠ 0) :
    windingCurvePoint τ w =
      WeierstrassCurve.Affine.Point.some _ _
        (weierstrassCurve_affine_nonsingular_winding τ w.2 hdiv) := by
  rw [windingCurvePoint_def, windingProjectiveCurvePoint_def,
    WeierstrassCurve.Projective.Point.toAffineLift_eq, windingCurveCoords_of_not_pole hdiv,
    WeierstrassCurve.Projective.Point.toAffine_some
      ((WeierstrassCurve.Projective.nonsingular_some _ _).mpr
        (weierstrassCurve_affine_nonsingular_winding τ w.2 hdiv))]

@[simp]
theorem windingProjectiveCurvePoint_of_pole {τ : ℍ} {w : {w : ℂ // w ≠ 0}}
    (hpole : ∃ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m = 0) :
    windingProjectiveCurvePoint τ w = 0 := by
  rw [windingProjectiveCurvePoint_def, WeierstrassCurve.Projective.Point.ext_iff,
    WeierstrassCurve.Projective.Point.mk_point,
    WeierstrassCurve.Projective.Point.zero_point, windingCurveCoords_of_pole hpole]

/-- The projective-space morphism `ℂ_w^× → ℙ²(ℂ)` given in Section 7 by
`((2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ) : (2πi)^3 w ∂_w 𝒲(w, q) : 1)` off the poles and `(0 : 1 : 0)`
at the poles. -/
def windingProjectivePoint (τ : ℍ) (w : {w : ℂ // w ≠ 0}) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (windingProjectiveCoords τ w.1) (windingProjectiveCoords_ne_zero τ w.1)

theorem windingProjectivePoint_def (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingProjectivePoint τ w =
      Projectivization.mk ℂ (windingProjectiveCoords τ w.1)
        (windingProjectiveCoords_ne_zero τ w.1) := by rfl

/-- Rescaling `(X, Y, Z) ↦ (X, 2 Y, Z)` on `Fin 3 → ℂ` identifying the canonical model
`y = ℘' / 2` of `E_τ` with the `(℘ : ℘' : 1)` embedding into `ℙ²(ℂ)`. -/
def weierstrassScaleEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 0, 2 * v 1, v 2]
  invFun v := ![v 0, v 1 / 2, v 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
    ring
  map_add' v w := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

theorem weierstrassScaleEquiv_apply (v : Fin 3 → ℂ) :
    weierstrassScaleEquiv v = ![v 0, 2 * v 1, v 2] := by rfl

/-- `windingProjectivePoint τ` is the image of
`(windingProjectiveCurvePoint τ w).toProjectivization`
under the linear isomorphism `(X : y : Z) ↦ (X : 2 y : Z)` of `ℙ²(ℂ)`. -/
theorem windingProjectivePoint_eq_map_toProjectivization (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingProjectivePoint τ w =
      Projectivization.map (weierstrassScaleEquiv : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
        weierstrassScaleEquiv.injective
        (windingProjectiveCurvePoint τ w).toProjectivization := by
  rw [windingProjectivePoint_def, windingProjectiveCurvePoint_def,
    WeierstrassCurve.Projective.Point.toProjectivization_mk, Projectivization.map_mk]
  rw [Projectivization.mk_eq_mk_iff]
  by_cases hpole : ∃ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m = 0
  · refine ⟨Units.mk0 (2⁻¹ : ℂ) (by norm_num), ?_⟩
    rw [windingProjectiveCoords_of_pole hpole, windingCurveCoords_of_pole hpole]
    ext i
    fin_cases i <;> simp [weierstrassScaleEquiv_apply]
  · have hdiv : ∀ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m ≠ 0 := by
      push Not at hpole
      exact hpole
    refine ⟨1, ?_⟩
    rw [one_smul, windingProjectiveCoords_of_not_pole hdiv, windingCurveCoords_of_not_pole hdiv]
    ext i
    fin_cases i <;> simp [weierstrassScaleEquiv_apply]
    ring

/-! ### Identification with `rangeToEllipticCurve`, diagram `(*)`, and surjectivity -/

/-- Exact identification of the analytic Section 7 morphism `windingCurvePoint τ` with the
abstract quotient morphism `rangeToEllipticCurve τ : ℂ_w^× → E_τ(ℂ)` from Section 5. -/
theorem windingCurvePoint_eq_rangeToEllipticCurve (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingCurvePoint τ w = rangeToEllipticCurve τ w := by
  let u : ℂ := Complex.log w.1 / (2 * π * Complex.I)
  have hexp : cexp (2 * π * Complex.I * u) = w.1 := cexp_two_pi_I_mul_div_two_pi_I w.2
  have hlift : virtualPeriodLift τ (2 * π * Complex.I * u / (τ : ℂ)) = w.1 := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, hexp]
  have hres : rescaledCoord τ (2 * π * Complex.I * u / (τ : ℂ)) = u := by
    rw [rescaledCoord_def]
    field_simp [Complex.two_pi_I_ne_zero, τ.ne_zero]
  rw [rangeToEllipticCurve_eq_of_virtualPeriodLift_eq τ hlift, ellipticCurvePoint_def, hres]
  by_cases hpole : ∃ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m = 0
  · have hu : u ∈ τ.periodPair.lattice := by
      rw [mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero]
      simpa only [hexp] using hpole
    rw [windingCurvePoint_of_pole hpole, τ.periodPair.weierstrassPoint_of_mem hu]
  · have hdiv : ∀ m : ℤ, 1 - w.1 * monodromyMultiplier τ ^ m ≠ 0 := by
      push Not at hpole
      exact hpole
    have hu : u ∉ τ.periodPair.lattice := by
      rw [mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero]
      push Not
      simpa only [hexp] using hdiv
    rw [windingCurvePoint_of_not_pole hdiv, τ.periodPair.weierstrassPoint_of_notMem hu,
      WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · rw [← hexp, windingX_cexp τ hu]
    · rw [← hexp, windingY_cexp τ hu]

/-- `q`-invariance of `windingCurvePoint τ` on `ℂ_w^×`. -/
theorem windingCurvePoint_mul_monodromy (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    windingCurvePoint τ
        ⟨monodromyMultiplier τ * w.1, mul_ne_zero (monodromyMultiplier_ne_zero τ) w.2⟩ =
      windingCurvePoint τ w := by
  rw [windingCurvePoint_eq_rangeToEllipticCurve, windingCurvePoint_eq_rangeToEllipticCurve,
    rangeToEllipticCurve_mul_monodromyMultiplier]

/-- `q^ℤ`-invariance of `windingCurvePoint τ` on `ℂ_w^×`. -/
theorem windingCurvePoint_zpow_mul_monodromy (τ : ℍ) (w : {w : ℂ // w ≠ 0}) (n : ℤ) :
    windingCurvePoint τ
        ⟨monodromyMultiplier τ ^ n * w.1,
          mul_ne_zero (zpow_ne_zero n (monodromyMultiplier_ne_zero τ)) w.2⟩ =
      windingCurvePoint τ w := by
  rw [windingCurvePoint_eq_rangeToEllipticCurve, windingCurvePoint_eq_rangeToEllipticCurve,
    rangeToEllipticCurve_zpow_mul_monodromyMultiplier]

/-- Two points in `ℂ_w^×` have the same image under `windingCurvePoint τ` if and only if they lie
in the same `q^ℤ`-orbit. -/
theorem windingCurvePoint_eq_iff (τ : ℍ) (w₁ w₂ : {w : ℂ // w ≠ 0}) :
    windingCurvePoint τ w₁ = windingCurvePoint τ w₂ ↔
      ∃ n : ℤ, w₁.1 = monodromyMultiplier τ ^ n * w₂.1 := by
  rw [windingCurvePoint_eq_rangeToEllipticCurve, windingCurvePoint_eq_rangeToEllipticCurve,
    rangeToEllipticCurve_eq_iff]

/-- Compatibility with the lifted coordinate `u ∈ ℂ_{Log z}`:
`windingCurvePoint τ (exp(τ u)) = ellipticCurvePoint τ u`. -/
@[simp]
theorem windingCurvePoint_virtualPeriodLift (τ : ℍ) (u : ℂ) :
    windingCurvePoint τ ⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ =
      ellipticCurvePoint τ u := by
  rw [windingCurvePoint_eq_rangeToEllipticCurve, rangeToEllipticCurve_virtualPeriodLift]

/-- **Commutativity and Cartesian property of diagram `(*)` in Section 5** with the explicit
analytic morphism `windingCurvePoint τ`:
1. `windingCurvePoint τ (exp(τ u)) = domainToEllipticCurve τ (exp u)` for all `u ∈ ℂ`;
2. for any `w, z ∈ ℂ \ {0}`, `windingCurvePoint τ w = domainToEllipticCurve τ z` if and only if
   there exists a unique common lift `u ∈ ℂ` with `virtualPeriodLift τ u = w` and `exp u = z`. -/
theorem diagram_star_commutative (τ : ℍ) :
    (∀ u : ℂ,
      windingCurvePoint τ ⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ =
        domainToEllipticCurve τ ⟨cexp u, Complex.exp_ne_zero u⟩) ∧
    (∀ w z : {x : ℂ // x ≠ 0},
      windingCurvePoint τ w = domainToEllipticCurve τ z ↔
        ∃! u : ℂ, virtualPeriodLift τ u = w.1 ∧ cexp u = z.1) := by
  refine ⟨fun u ↦ ?_, fun w z ↦ ?_⟩
  · rw [windingCurvePoint_virtualPeriodLift, domainToEllipticCurve_exp]
  · rw [windingCurvePoint_eq_rangeToEllipticCurve]
    refine ⟨diagram_cartesian τ w z, ?_⟩
    rintro ⟨u, ⟨hw, hz⟩, -⟩
    have hwf : (⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ : {x : ℂ // x ≠ 0}) = w :=
      Subtype.ext hw
    have hzf : (⟨cexp u, Complex.exp_ne_zero u⟩ : {x : ℂ // x ≠ 0}) = z := Subtype.ext hz
    rw [← hwf, ← hzf, rangeToEllipticCurve_virtualPeriodLift, domainToEllipticCurve_exp]

/-- Surjectivity of `windingCurvePoint τ : ℂ_w^× → E_τ(ℂ)`. -/
theorem windingCurvePoint_surjective (τ : ℍ) : Function.Surjective (windingCurvePoint τ) := by
  intro P
  obtain ⟨u, hu⟩ := ellipticCurvePoint_surjective τ P
  exact ⟨⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩,
    (windingCurvePoint_virtualPeriodLift τ u).trans hu⟩

/-- Surjectivity of `windingProjectiveCurvePoint τ : ℂ_w^× → E_τ^proj(ℂ)`. -/
theorem windingProjectiveCurvePoint_surjective (τ : ℍ) :
    Function.Surjective (windingProjectiveCurvePoint τ) := by
  intro P
  classical
  obtain ⟨w, hw⟩ := windingCurvePoint_surjective τ
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv _ P)
  refine ⟨w, (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective ?_⟩
  simpa [windingCurvePoint_def] using hw

/-! ### Holomorphy across poles and continuity on `ℂ_w^×` -/

/-- Near every `w₀ ∈ ℂ \ {0}` (including the poles `w₀ = q^(-m)`), `windingProjectiveCurvePoint τ`
admits a locally analytic homogeneous lift `P : ℂ → Fin 3 → ℂ` into
`τ.periodPair.weierstrassCurve.toProjective`. -/
theorem exists_analyticAt_windingCurveCoords (τ : ℍ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ P : ℂ → Fin 3 → ℂ, AnalyticAt ℂ P w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∃ hw : w ≠ 0, ∃ h : τ.periodPair.weierstrassCurve.toProjective.Nonsingular
        (P w), WeierstrassCurve.Projective.Point.mk
          ((WeierstrassCurve.Projective.nonsingularLift_iff (P w)).mpr h) =
          windingProjectiveCurvePoint τ ⟨w, hw⟩ := by
  let localU : ℂ → ℂ := fun w ↦
    Complex.log w₀ / (2 * π * Complex.I) + Complex.log (w / w₀) / (2 * π * Complex.I)
  obtain ⟨P₀, hP₀_an, hP₀_ev⟩ :=
    τ.periodPair.exists_analyticAt_toAffine_eq_weierstrassPoint (localU w₀)
  have hU_an : AnalyticAt ℂ localU w₀ := localU_analyticAt w₀ hw₀
  refine ⟨fun w ↦ P₀ (localU w), hP₀_an.comp hU_an, ?_⟩
  filter_upwards [hU_an.continuousAt.eventually hP₀_ev, cexp_two_pi_I_mul_localU_eventually w₀ hw₀]
    with w ⟨hNons, hAffine⟩ ⟨hw, hexp⟩
  refine ⟨hw, hNons, ?_⟩
  classical
  apply (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).injective
  simp only [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
    WeierstrassCurve.Projective.Point.toAffineLift_eq, ← windingCurvePoint_def, hAffine]
  have hlift : virtualPeriodLift τ (2 * π * Complex.I * localU w / (τ : ℂ)) = w := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, hexp]
  have hres : rescaledCoord τ (2 * π * Complex.I * localU w / (τ : ℂ)) = localU w := by
    rw [rescaledCoord_def]
    field_simp [Complex.two_pi_I_ne_zero, τ.ne_zero]
  rw [windingCurvePoint_eq_rangeToEllipticCurve,
    rangeToEllipticCurve_eq_of_virtualPeriodLift_eq τ hlift, ellipticCurvePoint_def, hres]

/-- Near every `w₀ ∈ ℂ \ {0}` (including the poles `w₀ = q^(-m)`), `windingProjectivePoint τ` admits
a locally analytic nonzero homogeneous lift `Q : ℂ → Fin 3 → ℂ` satisfying the homogeneous cubic
`Y^2 Z = 4 X^3 - g_2 X Z^2 - g_3 Z^3` on a neighborhood of `w₀`. -/
theorem exists_analyticAt_windingProjectivePoint (τ : ℍ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ Q : ℂ → Fin 3 → ℂ, AnalyticAt ℂ Q w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∃ hw : w ≠ 0, ∃ hQ : Q w ≠ 0,
        Q w 1 ^ 2 * Q w 2 =
          4 * Q w 0 ^ 3 - τ.periodPair.g₂ * Q w 0 * Q w 2 ^ 2 -
            τ.periodPair.g₃ * Q w 2 ^ 3 ∧
        Projectivization.mk ℂ (Q w) hQ = windingProjectivePoint τ ⟨w, hw⟩ := by
  obtain ⟨P, hP_an, hP_ev⟩ := exists_analyticAt_windingCurveCoords τ hw₀
  refine ⟨fun w ↦ weierstrassScaleEquiv (P w), ?_, ?_⟩
  · exact analyticAt_vecCons3
      ((analyticAt_pi_iff.mp hP_an) 0)
      (analyticAt_const.mul ((analyticAt_pi_iff.mp hP_an) 1))
      ((analyticAt_pi_iff.mp hP_an) 2)
  · filter_upwards [hP_ev] with w ⟨hw, hNons, hmk⟩
    have hPne : P w ≠ 0 := WeierstrassCurve.Projective.ne_zero_of_nonsingular hNons
    have hQne : weierstrassScaleEquiv (P w) ≠ 0 :=
      (map_ne_zero_iff _ weierstrassScaleEquiv.injective).mpr hPne
    refine ⟨hw, hQne, ?_, ?_⟩
    · have heq := hNons.left
      rw [WeierstrassCurve.Projective.equation_iff] at heq
      simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
        PeriodPair.weierstrassCurve_a₆] at heq
      simp only [weierstrassScaleEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination 4 * heq
    · have hproj := congrArg WeierstrassCurve.Projective.Point.toProjectivization hmk
      rw [WeierstrassCurve.Projective.Point.toProjectivization_mk] at hproj
      rw [windingProjectivePoint_eq_map_toProjectivization, ← hproj, Projectivization.map_mk]
      rfl

/-- Away from the poles `1 - w q^m = 0`, `windingProjectiveCoords τ` itself is analytic at `w₀`. -/
theorem analyticAt_windingProjectiveCoords_of_not_pole (τ : ℍ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hdiv : ∀ m : ℤ, 1 - w₀ * monodromyMultiplier τ ^ m ≠ 0) :
    AnalyticAt ℂ (windingProjectiveCoords τ) w₀ := by
  let localU : ℂ → ℂ := fun w ↦
    Complex.log w₀ / (2 * π * Complex.I) + Complex.log (w / w₀) / (2 * π * Complex.I)
  have hlocalU₀ : localU w₀ = Complex.log w₀ / (2 * π * Complex.I) := by
    simp [localU, div_self hw₀]
  have hu₀ : localU w₀ ∉ τ.periodPair.lattice := by
    rw [mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero, hlocalU₀,
      cexp_two_pi_I_mul_div_two_pi_I hw₀]
    push Not
    exact hdiv
  have hU_open : ∀ᶠ w in 𝓝 w₀, localU w ∉ τ.periodPair.lattice :=
    (localU_analyticAt w₀ hw₀).continuousAt.eventually
      (τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hu₀)
  refine (analyticAt_vecCons3 (analyticAt_windingX τ hw₀ hdiv) (analyticAt_windingY τ hw₀ hdiv)
    (analyticAt_const (v := (1 : ℂ)))).congr ?_
  filter_upwards [hU_open, cexp_two_pi_I_mul_localU_eventually w₀ hw₀] with w hu ⟨_, hexp⟩
  have hdiv_w : ∀ m : ℤ, 1 - w * monodromyMultiplier τ ^ m ≠ 0 := by
    rw [← hexp]
    exact one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem τ hu
  exact (windingProjectiveCoords_of_not_pole hdiv_w).symm

/-- `windingProjectiveCurvePoint τ : ℂ_w^× → E_τ^proj(ℂ)` is continuous on all of `ℂ_w^×`
(including at the poles `1 - w q^m = 0`). -/
theorem continuous_windingProjectiveCurvePoint (τ : ℍ) :
    Continuous (windingProjectiveCurvePoint τ) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  obtain ⟨P, hP_an, hP_ev⟩ := exists_analyticAt_windingCurveCoords τ w₀.2
  have hP_cont : ContinuousAt (fun w : {w : ℂ // w ≠ 0} ↦ P w.1) w₀ :=
    hP_an.continuousAt.comp continuous_subtype_val.continuousAt
  refine WeierstrassCurve.Projective.Point.continuousAt_of_eventually_eq_mk hP_cont ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually hP_ev] with w ⟨_, hNons, hmk⟩
  exact ⟨hNons, hmk⟩

/-- `windingProjectivePoint τ : ℂ_w^× → ℙ²(ℂ)` is continuous on all of `ℂ_w^×` (including at the
poles `1 - w q^m = 0`). -/
theorem continuous_windingProjectivePoint (τ : ℍ) :
    Continuous (windingProjectivePoint τ) := by
  have hfun : windingProjectivePoint τ =
      (Projectivization.map (weierstrassScaleEquiv : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
        weierstrassScaleEquiv.injective) ∘
        WeierstrassCurve.Projective.Point.toProjectivization ∘
          windingProjectiveCurvePoint τ := by
    ext1 w
    exact windingProjectivePoint_eq_map_toProjectivization τ w
  rw [hfun]
  have hlin : Continuous (weierstrassScaleEquiv : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (Projectivization.continuous_map weierstrassScaleEquiv.injective hlin).comp
    (WeierstrassCurve.Projective.Point.continuous_toProjectivization.comp
      (continuous_windingProjectiveCurvePoint τ))

/-! ### Section 7 Main Theorem -/

/-- **Section 7 Main Theorem**: For each `τ ∈ ℍ` with `q = exp(2πi τ)`, the pair
`((2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ) : (2πi)^3 w ∂_w 𝒲(w, q) : 1)` (extended by `(0 : 1 : 0)` at
the poles `1 - w q^m = 0`) defines a `q^ℤ`-invariant, surjective, locally holomorphic morphism
`ℂ_w^× → E_τ ⊂ ℙ²(ℂ)` making diagram `(*)` of Section 5 commute. -/
theorem section7_inversion_theorem (τ : ℍ) :
    Continuous (windingProjectiveCurvePoint τ) ∧
      Continuous (windingProjectivePoint τ) ∧
      Function.Surjective (windingCurvePoint τ) ∧
      Function.Surjective (windingProjectiveCurvePoint τ) ∧
      (∀ w : {w : ℂ // w ≠ 0},
        (windingProjectiveCoords τ w.1 1) ^ 2 * windingProjectiveCoords τ w.1 2 =
          4 * (windingProjectiveCoords τ w.1 0) ^ 3 -
            τ.periodPair.g₂ * windingProjectiveCoords τ w.1 0 *
              (windingProjectiveCoords τ w.1 2) ^ 2 -
            τ.periodPair.g₃ * (windingProjectiveCoords τ w.1 2) ^ 3) ∧
      (∀ w₀ : {w : ℂ // w ≠ 0}, ∃ Q : ℂ → Fin 3 → ℂ, AnalyticAt ℂ Q w₀.1 ∧
        ∀ᶠ w in 𝓝 w₀.1, ∃ hw : w ≠ 0, ∃ hQ : Q w ≠ 0,
          Q w 1 ^ 2 * Q w 2 =
            4 * Q w 0 ^ 3 - τ.periodPair.g₂ * Q w 0 * Q w 2 ^ 2 -
              τ.periodPair.g₃ * Q w 2 ^ 3 ∧
          Projectivization.mk ℂ (Q w) hQ = windingProjectivePoint τ ⟨w, hw⟩) ∧
      (∀ w : {w : ℂ // w ≠ 0}, ∀ n : ℤ,
        windingCurvePoint τ
            ⟨monodromyMultiplier τ ^ n * w.1,
              mul_ne_zero (zpow_ne_zero n (monodromyMultiplier_ne_zero τ)) w.2⟩ =
          windingCurvePoint τ w) ∧
      (∀ u : ℂ,
        windingCurvePoint τ ⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ =
          domainToEllipticCurve τ ⟨cexp u, Complex.exp_ne_zero u⟩) ∧
      (∀ w z : {x : ℂ // x ≠ 0},
        windingCurvePoint τ w = domainToEllipticCurve τ z ↔
          ∃! u : ℂ, virtualPeriodLift τ u = w.1 ∧ cexp u = z.1) := by
  refine ⟨continuous_windingProjectiveCurvePoint τ, continuous_windingProjectivePoint τ,
    windingCurvePoint_surjective τ, windingProjectiveCurvePoint_surjective τ,
    fun w ↦ windingProjectiveCoords_equation τ w.2,
    fun w₀ ↦ exists_analyticAt_windingProjectivePoint τ w₀.2,
    windingCurvePoint_zpow_mul_monodromy τ,
    (diagram_star_commutative τ).1, (diagram_star_commutative τ).2⟩

/-! ### Non-vacuity witness at `τ = i` -/

/-- Joint non-vacuity witness at `τ = UpperHalfPlane.I`:
* at the regular point `w = -1`, all poles `1 - (-1) q^m` are avoided,
  `(X(-1), Y(-1)) = (℘(1 / 2, i), 0)` satisfies `0 = 4 ℘(1 / 2, i)^3 - g_2 ℘(1 / 2, i) - g_3`,
  `windingCurvePoint i (-1) = domainToEllipticCurve i (exp π) ≠ 0`, and `u = π` is the unique
  common lift in diagram `(*)`;
* at the pole `w = 1`, `windingProjectivePoint i 1 = [0 : 1 : 0]`, `windingCurvePoint i 1 = 0`,
  and `windingCurvePoint i 1 = domainToEllipticCurve i 1`. -/
theorem witness_inversionProblem_I :
    let τ : ℍ := UpperHalfPlane.I
    let wReg : {w : ℂ // w ≠ 0} := ⟨-1, by norm_num⟩
    let wPole : {w : ℂ // w ≠ 0} := ⟨1, one_ne_zero⟩
    (∀ m : ℤ, 1 - wReg.1 * monodromyMultiplier τ ^ m ≠ 0) ∧
      windingX τ wReg.1 = τ.periodPair.weierstrassP (1 / 2) ∧
      windingY τ wReg.1 = 0 ∧
      windingCurvePoint τ wReg ≠ 0 ∧
      windingCurvePoint τ wReg =
        domainToEllipticCurve τ ⟨cexp π, Complex.exp_ne_zero π⟩ ∧
      (∃! u : ℂ, virtualPeriodLift τ u = wReg.1 ∧ cexp u = cexp π) ∧
      windingCurvePoint τ wPole = 0 ∧
      windingProjectivePoint τ wPole =
        Projectivization.mk ℂ ![0, 1, 0] (by
          intro h0
          have h1 := congrFun h0 1
          simp at h1) ∧
      windingCurvePoint τ wPole = domainToEllipticCurve τ ⟨1, one_ne_zero⟩ := by
  intro τ wReg wPole
  have hq : monodromyMultiplier τ = cexp (-2 * π) := by
    rw [monodromyMultiplier_def, UpperHalfPlane.coe_I]
    congr 1
    rw [mul_assoc, Complex.I_mul_I]
    ring
  have hdiv : ∀ m : ℤ, 1 - wReg.1 * monodromyMultiplier τ ^ m ≠ 0 := by
    intro m h0
    have hexp1 : cexp (-2 * (π : ℂ)) = ((Real.exp (-2 * π) : ℝ) : ℂ) := by
      rw [show (-2 : ℂ) * (π : ℂ) = ((-2 * π : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    have hexp : cexp (-2 * (π : ℂ)) ^ m = ((Real.exp (-2 * π) ^ m : ℝ) : ℂ) := by
      rw [hexp1]
      push_cast
      rfl
    rw [hq, hexp] at h0
    have hre := congrArg Complex.re h0
    have hpos : 0 < Real.exp (-2 * π) ^ m := zpow_pos (Real.exp_pos _) m
    simp only [wReg, neg_one_mul, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu_reg : (1 / 2 : ℂ) ∉ τ.periodPair.lattice := by
    simpa [τ, UpperHalfPlane.periodPair_ω₂] using
      UpperHalfPlane.I.periodPair.ω₂_div_two_notMem_lattice
  have hcexp_half : cexp (2 * π * Complex.I * (1 / 2 : ℂ)) = wReg.1 := by
    simp only [wReg, show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hX : windingX τ wReg.1 = τ.periodPair.weierstrassP (1 / 2) := by
    rw [← hcexp_half, windingX_cexp τ hu_reg]
  have hY : windingY τ wReg.1 = 0 := by
    have hderiv0 : deriv (fun z : ℂ ↦ windingW z (monodromyMultiplier τ)) (-1) = 0 :=
      witness_ellipticPullback_I.2.2.2.1
    simp [windingY_def, wReg, τ, hderiv0]
  have hv_pi : virtualPeriodLift τ π = wReg.1 := by
    rw [virtualPeriodLift_def, UpperHalfPlane.coe_I, mul_comm, Complex.exp_pi_mul_I]
  have hres_pi : rescaledCoord τ π = 1 / 2 := by
    rw [rescaledCoord_def, UpperHalfPlane.coe_I]
    field_simp [hpi, Complex.I_ne_zero]
  have hdiag_reg :
      windingCurvePoint τ wReg = domainToEllipticCurve τ ⟨cexp π, Complex.exp_ne_zero π⟩ := by
    have hw_eq : (⟨virtualPeriodLift τ π, virtualPeriodLift_ne_zero τ π⟩ : {x : ℂ // x ≠ 0}) =
        wReg := Subtype.ext hv_pi
    rw [← hw_eq]
    exact (diagram_star_commutative τ).1 π
  have hne : windingCurvePoint τ wReg ≠ 0 := by
    rw [hdiag_reg, domainToEllipticCurve_exp, ellipticCurvePoint_def, hres_pi, ne_eq,
      τ.periodPair.weierstrassPoint_eq_zero_iff]
    exact hu_reg
  have huniq : ∃! u : ℂ, virtualPeriodLift τ u = wReg.1 ∧ cexp u = cexp π :=
    ((diagram_star_commutative τ).2 wReg ⟨cexp π, Complex.exp_ne_zero π⟩).mp hdiag_reg
  have hpole : ∃ m : ℤ, 1 - wPole.1 * monodromyMultiplier τ ^ m = 0 :=
    ⟨0, by simp [wPole]⟩
  have hpt_pole : windingCurvePoint τ wPole = 0 := windingCurvePoint_of_pole hpole
  have hproj_pole :
      windingProjectivePoint τ wPole =
        Projectivization.mk ℂ ![0, 1, 0] (by
          intro h0
          have h1 := congrFun h0 1
          simp at h1) := by
    rw [windingProjectivePoint_def]
    simp only [windingProjectiveCoords_of_pole hpole]
  have hdiag_pole : windingCurvePoint τ wPole = domainToEllipticCurve τ ⟨1, one_ne_zero⟩ := by
    have h1 : (⟨virtualPeriodLift τ 0, virtualPeriodLift_ne_zero τ 0⟩ : {x : ℂ // x ≠ 0}) =
        wPole := Subtype.ext (virtualPeriodLift_zero τ)
    have h2 : (⟨cexp 0, Complex.exp_ne_zero 0⟩ : {x : ℂ // x ≠ 0}) = ⟨1, one_ne_zero⟩ :=
      Subtype.ext Complex.exp_zero
    rw [← h1, ← h2]
    exact (diagram_star_commutative τ).1 0
  exact ⟨hdiv, hX, hY, hne, hdiag_reg, huniq, hpt_pole, hproj_pole, hdiag_pole⟩

end Papers.arxiv_2510_04558

end
