module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, Iskander A. Taimanov, "The
   Ozawa solution to the Davey--Stewartson II equations and surface theory", arXiv:2505.12841
   (v1), https://arxiv.org/abs/2505.12841v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2505_12841.DiracWeierstrass
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Ozawa Blowup Solution to the Davey--Stewartson II Equations

This module formalizes the stationary radial potential `U(z) = (1 + |z|^2)^{-1}` and the
pseudo-conformal Ozawa blowup solution `\widetilde{U}(z, t)` of Sections 1, 2, and 3 of Huang
and Taimanov (`arXiv:2505.12841v1`):

* Smoothness (`C^\infty`) of the stationary radial potential `U(z) = (1 + |z|^2)^{-1}` and its
  companion field `V(z) = -2 \bar{z}^2 (1 + |z|^2)^{-2}`, and verification that `(U, V)` is a
  stationary solution of the Davey--Stewartson II (DSII) system.
* Definition and properties of the Ozawa blowup potential: smoothness for
  `t \neq 0`, pointwise decay `|\widetilde{U}(z, t)| \to 0` as `t \to 0` for `z \neq 0`, exact
  conservation of squared `L^2` norm `\int_{\mathbb{C}} |\widetilde{U}(z, t)|^2 \, dx\,dy = \pi`,
  non-integrability (`U, \widetilde{U}(\cdot, t) \notin L^1(\mathbb{C})`), and weak-`*`
  concentration `|\widetilde{U}(\cdot, t)|^2 \to \pi \delta_0` as `t \to 0`.
* Full DSII verification for the pseudo-conformal Ozawa solution (`\alpha = 1/4`) paired with
  `\widetilde{V}(z, t) = t^{-2} V(z/t)` for all `t \neq 0`.

## Main declarations

* `Papers.arxiv_2505_12841.stationaryPotential`,
  `Papers.arxiv_2505_12841.stationaryCompanionV`: the stationary radial potential and companion
  field.
* `Papers.arxiv_2505_12841.stationary_isDSIISolution`: `(stationaryPotential,
  stationaryCompanionV)` solves the stationary DSII system.
* `Papers.arxiv_2505_12841.ozawaPotential`, `Papers.arxiv_2505_12841.ozawaPotentialDSII`,
  `Papers.arxiv_2505_12841.ozawaCompanionV`: the Ozawa blowup potential and companion field.
* `Papers.arxiv_2505_12841.integral_norm_stationaryPotential_sq`,
  `Papers.arxiv_2505_12841.integral_norm_ozawaPotential_sq`: exact `L^2` norm conservation
  `\int |\widetilde{U}|^2 = \pi`.
* `Papers.arxiv_2505_12841.not_integrable_stationaryPotential`,
  `Papers.arxiv_2505_12841.not_integrable_ozawaPotential`: non-integrability (`\notin L^1`).
* `Papers.arxiv_2505_12841.tendsto_integral_mul_norm_ozawaPotential_sq`: weak-`*` convergence
  `|\widetilde{U}(\cdot, t)|^2 \to \pi \delta_0` as `t \to 0`.
* `Papers.arxiv_2505_12841.ozawaPotentialDSII_isDSIISolution`: full DSII verification for
  `(ozawaPotentialDSII, ozawaCompanionV)` for all `t \neq 0`.

## Source correspondence

* Equation `\label{ozawa}` (Section 1) and Section 2: `ozawaPotential`,
  `ozawaPotential_eq_div_sq`, `ozawaPotential_contDiff`, `norm_ozawaPotential_sq`,
  `tendsto_ozawaPotential_zero`, `integral_norm_stationaryPotential_sq`,
  `integral_norm_ozawaPotential_sq`, `tendsto_integral_mul_norm_ozawaPotential_sq`.
* Equation `\label{dsii}` (Section 1) and Section 2: `stationaryPotential`,
  `stationaryCompanionV`, `stationary_isDSIISolution`, `ozawaPotentialDSII`, `ozawaCompanionV`,
  `ozawaPotentialDSII_isDSIISolution`.
* Section 3, Remark 1: `not_integrable_stationaryPotential`, `not_integrable_ozawaPotential`.

## Formalization Notes

* In Equation `\label{ozawa}`, the exponential phase factor in the compiled source reads
  `e^{-i(z^2+\bar{z}^2)/8}` (missing `t` in the denominator, whereas Section 2 writes
  `e^{-i(z^2+\bar{z}^2)/(8t)}`), and solving Equation `\label{dsii}` verbatim under
  `\partial = \frac{1}{2}(\partial_x - i\partial_y)` requires phase `\alpha = 1/4`
  (`ozawaPotentialDSII`); see `Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Topology
open scoped ContDiff

namespace Papers.arxiv_2505_12841

/-! ### Stationary radial potential and DSII verification -/

/-- The stationary radial potential `U(z) = \frac{1}{1 + |z|^2}` on `\mathbb{C}`. -/
noncomputable def stationaryPotential (z : ℂ) : ℂ :=
  1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

theorem stationaryPotential_apply (z : ℂ) :
    stationaryPotential z = 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  unfold stationaryPotential
  rfl

/-- The companion field `V(z) = \frac{-2\bar{z}^2}{(1 + |z|^2)^2}` pairing with
`stationaryPotential` in the stationary Davey--Stewartson II equations. -/
noncomputable def stationaryCompanionV (z : ℂ) : ℂ :=
  -2 * conj z ^ 2 / (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)

theorem stationaryCompanionV_apply (z : ℂ) :
    stationaryCompanionV z = -2 * conj z ^ 2 / (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  unfold stationaryCompanionV
  rfl

/-- Complex-conjugate coordinate representation `U(z) = \frac{1}{1 + z\bar{z}}`. -/
theorem stationaryPotential_eq_div_one_add_mul_conj (z : ℂ) :
    stationaryPotential z = 1 / (1 + z * conj z) := by
  have h : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
  rw [stationaryPotential, h]

private lemma stationaryCompanionV_eq_div_one_add_mul_conj (z : ℂ) :
    stationaryCompanionV z = -2 * conj z ^ 2 / (1 + z * conj z) ^ 2 := by
  have h : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
  rw [stationaryCompanionV, h, ← Complex.ofReal_pow]

private lemma one_add_norm_sq_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by
  have h : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  linarith

private lemma one_add_mul_conj_ne_zero (z : ℂ) : 1 + z * conj z ≠ 0 := by
  have h : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (one_add_norm_sq_pos z).ne'

/-- Smoothness (`C^\infty`) of the stationary radial potential on `\mathbb{C}`. -/
theorem stationaryPotential_contDiff : ContDiff ℝ ∞ stationaryPotential := by
  have heq : stationaryPotential = fun z : ℂ ↦ (((1 + ‖z‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    ext z; simp [stationaryPotential]
  rw [heq]
  have hdenom : ContDiff ℝ ∞ (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))
  exact hdenom.inv fun z ↦
    Complex.ofReal_ne_zero.mpr (one_add_norm_sq_pos z).ne'

/-- Smoothness (`C^\infty`) of the stationary companion field `V` on `\mathbb{C}`. -/
theorem stationaryCompanionV_contDiff : ContDiff ℝ ∞ stationaryCompanionV := by
  have heq : stationaryCompanionV =
      fun z : ℂ ↦ (-2 * conj z ^ 2) * ((((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ))⁻¹ := by
    ext z; simp [stationaryCompanionV, div_eq_mul_inv]
  rw [heq]
  have hnum : ContDiff ℝ ∞ (fun z : ℂ ↦ -2 * conj z ^ 2) :=
    (contDiff_const (𝕜 := ℝ)).mul ((Complex.conjCLE.contDiff).pow 2)
  have hdenom : ContDiff ℝ ∞ (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)
  exact hnum.mul (hdenom.inv fun z ↦
    Complex.ofReal_ne_zero.mpr (pow_pos (one_add_norm_sq_pos z) 2).ne')

private lemma planarWirtingerDeriv_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z =
      -planarWirtingerDeriv f z / (f z) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z := hf.inv hfz
  have hprod : (fun w ↦ (f w)⁻¹ * f w) =ᶠ[nhds z] fun _ : ℂ ↦ (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
    exact inv_mul_cancel₀ hw
  have hd : planarWirtingerDeriv (fun w ↦ (f w)⁻¹ * f w) z = 0 := by
    rw [hprod.planarWirtingerDeriv]
    exact planarWirtingerDeriv_const 1 z
  rw [planarWirtingerDeriv_mul hinv hf] at hd
  have hsolve : planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z * f z =
      -(f z)⁻¹ * planarWirtingerDeriv f z := by linear_combination hd
  rw [eq_div_iff (pow_ne_zero 2 hfz)]
  calc planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z * f z ^ 2
      = (planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z * f z) * f z := by ring
    _ = (-(f z)⁻¹ * planarWirtingerDeriv f z) * f z := by rw [hsolve]
    _ = -planarWirtingerDeriv f z * ((f z)⁻¹ * f z) := by ring
    _ = -planarWirtingerDeriv f z := by rw [inv_mul_cancel₀ hfz, mul_one]

private lemma planarWirtingerDerivBar_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z =
      -planarWirtingerDerivBar f z / (f z) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z := hf.inv hfz
  have hprod : (fun w ↦ (f w)⁻¹ * f w) =ᶠ[nhds z] fun _ : ℂ ↦ (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
    exact inv_mul_cancel₀ hw
  have hd : planarWirtingerDerivBar (fun w ↦ (f w)⁻¹ * f w) z = 0 := by
    rw [hprod.planarWirtingerDerivBar]
    exact planarWirtingerDerivBar_const 1 z
  rw [planarWirtingerDerivBar_mul hinv hf] at hd
  have hsolve : planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z * f z =
      -(f z)⁻¹ * planarWirtingerDerivBar f z := by linear_combination hd
  rw [eq_div_iff (pow_ne_zero 2 hfz)]
  calc planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z * f z ^ 2
      = (planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z * f z) * f z := by ring
    _ = (-(f z)⁻¹ * planarWirtingerDerivBar f z) * f z := by rw [hsolve]
    _ = -planarWirtingerDerivBar f z * ((f z)⁻¹ * f z) := by ring
    _ = -planarWirtingerDerivBar f z := by rw [inv_mul_cancel₀ hfz, mul_one]

private lemma differentiable_one_add_mul_conj :
    Differentiable ℝ (fun w : ℂ ↦ 1 + w * conj w) :=
  (differentiable_const (𝕜 := ℝ) (1 : ℂ)).add
    ((differentiable_id (𝕜 := ℝ)).mul Complex.conjCLE.differentiable)

private lemma planarWirtingerDeriv_one_add_mul_conj (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ 1 + w * conj w) z = conj z := by
  have hm : DifferentiableAt ℝ (fun w : ℂ ↦ w * conj w) z :=
    (differentiableAt_id (𝕜 := ℝ)).mul conjCLE.differentiableAt
  rw [planarWirtingerDeriv_add (differentiableAt_const 1) hm,
    planarWirtingerDeriv_const,
    planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
      (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
    planarWirtingerDeriv_id, planarWirtingerDeriv_conj]
  ring

private lemma planarWirtingerDerivBar_one_add_mul_conj (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ 1 + w * conj w) z = z := by
  have hm : DifferentiableAt ℝ (fun w : ℂ ↦ w * conj w) z :=
    (differentiableAt_id (𝕜 := ℝ)).mul conjCLE.differentiableAt
  rw [planarWirtingerDerivBar_add (differentiableAt_const 1) hm,
    planarWirtingerDerivBar_const,
    planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
      (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
    planarWirtingerDerivBar_id, planarWirtingerDerivBar_conj, zero_add, mul_one, zero_mul, add_zero]

private lemma planarWirtingerDeriv_stationaryPotential (z : ℂ) :
    planarWirtingerDeriv stationaryPotential z = -conj z / (1 + z * conj z) ^ 2 := by
  have heq : stationaryPotential = fun w : ℂ ↦ (1 + w * conj w)⁻¹ := by
    ext w
    rw [stationaryPotential_eq_div_one_add_mul_conj, one_div]
  rw [heq, planarWirtingerDeriv_inv (differentiable_one_add_mul_conj z)
    (one_add_mul_conj_ne_zero z), planarWirtingerDeriv_one_add_mul_conj]

private lemma planarWirtingerDerivBar_stationaryPotential (z : ℂ) :
    planarWirtingerDerivBar stationaryPotential z = -z / (1 + z * conj z) ^ 2 := by
  have heq : stationaryPotential = fun w : ℂ ↦ (1 + w * conj w)⁻¹ := by
    ext w
    rw [stationaryPotential_eq_div_one_add_mul_conj, one_div]
  rw [heq, planarWirtingerDerivBar_inv (differentiable_one_add_mul_conj z)
    (one_add_mul_conj_ne_zero z), planarWirtingerDerivBar_one_add_mul_conj]

private lemma planarWirtingerDeriv2_stationaryPotential (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv stationaryPotential w) z =
      2 * conj z ^ 2 / (1 + z * conj z) ^ 3 := by
  have heq : (fun w ↦ planarWirtingerDeriv stationaryPotential w) =
      fun w ↦ -conj w * ((1 + w * conj w) ^ 2)⁻¹ := by
    ext w
    rw [planarWirtingerDeriv_stationaryPotential, div_eq_mul_inv]
  have hd : Differentiable ℝ (fun w : ℂ ↦ (1 + w * conj w) ^ 2) :=
    differentiable_one_add_mul_conj.pow 2
  have hne : ∀ w : ℂ, (1 + w * conj w) ^ 2 ≠ 0 :=
    fun w ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero w)
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ -conj w) z := Complex.conjCLE.differentiable.neg z
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 + w * conj w) ^ 2)⁻¹) z := (hd z).inv (hne z)
  have hneg : (fun w : ℂ ↦ -conj w) = fun w ↦ (-1 : ℂ) * conj w := by ext w; ring
  have hsq : (fun w : ℂ ↦ (1 + w * conj w) ^ 2) =
      fun w ↦ (1 + w * conj w) * (1 + w * conj w) := by ext w; ring
  rw [heq, planarWirtingerDeriv_mul h1 h2, hneg, planarWirtingerDeriv_const_mul,
    planarWirtingerDeriv_conj, mul_zero, zero_mul, add_zero,
    planarWirtingerDeriv_inv (hd z) (hne z), hsq,
    planarWirtingerDeriv_mul (differentiable_one_add_mul_conj z)
      (differentiable_one_add_mul_conj z), planarWirtingerDeriv_one_add_mul_conj]
  have hD := one_add_mul_conj_ne_zero z
  field_simp [hD]
  ring

private lemma planarWirtingerDerivBar2_stationaryPotential (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ planarWirtingerDerivBar stationaryPotential w) z =
      2 * z ^ 2 / (1 + z * conj z) ^ 3 := by
  have heq : (fun w ↦ planarWirtingerDerivBar stationaryPotential w) =
      fun w ↦ -w * ((1 + w * conj w) ^ 2)⁻¹ := by
    ext w
    rw [planarWirtingerDerivBar_stationaryPotential, div_eq_mul_inv]
  have hd : Differentiable ℝ (fun w : ℂ ↦ (1 + w * conj w) ^ 2) :=
    differentiable_one_add_mul_conj.pow 2
  have hne : ∀ w : ℂ, (1 + w * conj w) ^ 2 ≠ 0 :=
    fun w ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero w)
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ -w) z :=
    (differentiable_id (𝕜 := ℝ)).neg z
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 + w * conj w) ^ 2)⁻¹) z := (hd z).inv (hne z)
  have hneg : (fun w : ℂ ↦ -w) = fun w ↦ (-1 : ℂ) * w := by ext w; ring
  have hsq : (fun w : ℂ ↦ (1 + w * conj w) ^ 2) =
      fun w ↦ (1 + w * conj w) * (1 + w * conj w) := by ext w; ring
  rw [heq, planarWirtingerDerivBar_mul h1 h2, hneg, planarWirtingerDerivBar_const_mul,
    planarWirtingerDerivBar_id, mul_zero, zero_mul, add_zero,
    planarWirtingerDerivBar_inv (hd z) (hne z),
    hsq, planarWirtingerDerivBar_mul (differentiable_one_add_mul_conj z)
      (differentiable_one_add_mul_conj z), planarWirtingerDerivBar_one_add_mul_conj]
  have hD := one_add_mul_conj_ne_zero z
  field_simp [hD]
  ring

private lemma planarWirtingerDerivBar_stationaryCompanionV (z : ℂ) :
    planarWirtingerDerivBar stationaryCompanionV z = -4 * conj z / (1 + z * conj z) ^ 3 := by
  have heq : stationaryCompanionV =
      fun w : ℂ ↦ (-2 : ℂ) * (conj w ^ 2 * ((1 + w * conj w) ^ 2)⁻¹) := by
    ext w
    rw [stationaryCompanionV_eq_div_one_add_mul_conj, div_eq_mul_inv]
    ring
  have hd : Differentiable ℝ (fun w : ℂ ↦ (1 + w * conj w) ^ 2) :=
    differentiable_one_add_mul_conj.pow 2
  have hne : ∀ w : ℂ, (1 + w * conj w) ^ 2 ≠ 0 :=
    fun w ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero w)
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ conj w ^ 2) z :=
    (Complex.conjCLE.differentiable.pow 2) z
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 + w * conj w) ^ 2)⁻¹) z := (hd z).inv (hne z)
  have hcsq : (fun w : ℂ ↦ conj w ^ 2) = fun w ↦ conj w * conj w := by ext w; ring
  have hsq : (fun w : ℂ ↦ (1 + w * conj w) ^ 2) =
      fun w ↦ (1 + w * conj w) * (1 + w * conj w) := by ext w; ring
  rw [heq, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_mul h1 h2,
    hcsq, planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ conj w) (g := fun w : ℂ ↦ conj w)
      (Complex.conjCLE.differentiable z) (Complex.conjCLE.differentiable z),
    planarWirtingerDerivBar_conj,
    planarWirtingerDerivBar_inv (hd z) (hne z),
    hsq, planarWirtingerDerivBar_mul (differentiable_one_add_mul_conj z)
      (differentiable_one_add_mul_conj z), planarWirtingerDerivBar_one_add_mul_conj]
  have hD := one_add_mul_conj_ne_zero z
  field_simp [hD]
  ring

private lemma planarWirtingerDeriv_norm_stationaryPotential_sq (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ)) z =
      -2 * conj z / (1 + z * conj z) ^ 3 := by
  have heq : (fun w ↦ ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ)) =
      fun w : ℂ ↦ ((1 + w * conj w) ^ 2)⁻¹ := by
    ext w
    have hd : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) = 1 + w * conj w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
    have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
    rw [stationaryPotential, one_div, norm_inv, inv_pow, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Complex.ofReal_inv, Complex.ofReal_pow, hd]
  have hd : Differentiable ℝ (fun w : ℂ ↦ (1 + w * conj w) ^ 2) :=
    differentiable_one_add_mul_conj.pow 2
  have hne : ∀ w : ℂ, (1 + w * conj w) ^ 2 ≠ 0 :=
    fun w ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero w)
  have hsq : (fun w : ℂ ↦ (1 + w * conj w) ^ 2) =
      fun w ↦ (1 + w * conj w) * (1 + w * conj w) := by ext w; ring
  rw [heq, planarWirtingerDeriv_inv (hd z) (hne z),
    hsq, planarWirtingerDeriv_mul (differentiable_one_add_mul_conj z)
      (differentiable_one_add_mul_conj z), planarWirtingerDeriv_one_add_mul_conj]
  have hD := one_add_mul_conj_ne_zero z
  field_simp [hD]
  ring

/-- The pair `(stationaryPotential, stationaryCompanionV)` is a stationary solution of the
Davey--Stewartson II system. -/
theorem stationary_isDSIISolution (z : ℂ) :
    IsDSIISolution (fun _ ↦ stationaryPotential) (fun _ ↦ stationaryCompanionV) 0 z := by
  rw [isDSIISolution_iff]
  constructor
  · rw [deriv_const, planarWirtingerDeriv2_stationaryPotential,
      planarWirtingerDerivBar2_stationaryPotential,
      stationaryCompanionV_eq_div_one_add_mul_conj,
      stationaryPotential_eq_div_one_add_mul_conj]
    have hconjD : conj (1 + z * conj z) = 1 + z * conj z := by
      simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_pow,
      RingHomCompTriple.comp_apply, RingHom.id_apply, hconjD]
    have hD := one_add_mul_conj_ne_zero z
    field_simp [hD]
    ring
  · rw [planarWirtingerDerivBar_stationaryCompanionV,
      planarWirtingerDeriv_norm_stationaryPotential_sq]
    ring

/-! ### The Ozawa blowup potential and its analytic properties -/

/-- The Ozawa blowup potential obtained by applying the Section 2
pseudo-conformal transformation (`\alpha = -1/8`) to `stationaryPotential`. -/
noncomputable def ozawaPotential (t : ℝ) (z : ℂ) : ℂ :=
  pseudoConformalPotential stationaryPotential t z

theorem ozawaPotential_apply (t : ℝ) (z : ℂ) :
    ozawaPotential t z = pseudoConformalPotential stationaryPotential t z := by
  unfold ozawaPotential
  rfl

/-- The pseudo-conformal Ozawa potential with phase `\alpha = 1/4`, solving Equation
`\label{dsii}` verbatim for all `t \neq 0`. -/
noncomputable def ozawaPotentialDSII (t : ℝ) (z : ℂ) : ℂ :=
  pseudoConformalPotentialPhase (1 / 4) stationaryPotential t z

/-- The pseudo-conformal companion field `\widetilde{V}(z, t) = t^{-2} V(z/t)` pairing with
`ozawaPotentialDSII` in the Davey--Stewartson II system. -/
noncomputable def ozawaCompanionV (t : ℝ) (z : ℂ) : ℂ :=
  (1 / ((t ^ 2 : ℝ) : ℂ)) * stationaryCompanionV (z / (t : ℂ))

theorem ozawaCompanionV_apply (t : ℝ) (z : ℂ) :
    ozawaCompanionV t z = (1 / ((t ^ 2 : ℝ) : ℂ)) * stationaryCompanionV (z / (t : ℂ)) := by
  unfold ozawaCompanionV
  rfl

/-- Explicit coordinate formula for the Ozawa blowup potential. -/
theorem ozawaPotential_eq_div_sq (t : ℝ) (z : ℂ) :
    ozawaPotential t z =
      (1 / (t : ℂ)) * Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ))) *
        (1 / (1 + ((‖z‖ ^ 2 / t ^ 2 : ℝ) : ℂ))) := by
  have hn : ‖z / (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / t ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [ozawaPotential, pseudoConformalPotential_apply, stationaryPotential, hn,
    Complex.ofReal_add, Complex.ofReal_one]

/-- **Property 1 of `\label{ozawa}`**: for every `t \neq 0`, `ozawaPotential t` is `C^\infty`
smooth on `\mathbb{C}`. -/
theorem ozawaPotential_contDiff {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (ozawaPotential t) := by
  have _ := ht
  have heq : ozawaPotential t = fun z : ℂ ↦
      (1 / (t : ℂ)) * Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ))) *
        stationaryPotential (z / (t : ℂ)) := by
    ext z
    rw [ozawaPotential_eq_div_sq, stationaryPotential, norm_div, Complex.norm_real,
      Real.norm_eq_abs, div_pow, sq_abs, Complex.ofReal_add, Complex.ofReal_one]
  rw [heq]
  have hphase : ContDiff ℝ ∞
      (fun z : ℂ ↦ Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ)))) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul
      ((contDiff_id.pow 2).add (Complex.conjCLE.contDiff.pow 2))).div_const _)
  have hdiv : ContDiff ℝ ∞ (fun z : ℂ ↦ z / (t : ℂ)) :=
    contDiff_id.div_const (t : ℂ)
  exact (contDiff_const.mul hphase).mul (stationaryPotential_contDiff.comp hdiv)

private lemma norm_exp_imag_phase_eq_one (α t : ℝ) (z : ℂ) :
    ‖Complex.exp (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (I * (α : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ)).re = 0 := by
    have hsum : z ^ 2 + conj z ^ 2 = ((2 * (z ^ 2).re : ℝ) : ℂ) := by
      have h1 : z ^ 2 + conj (z ^ 2) = ((2 * (z ^ 2).re : ℝ) : ℂ) := Complex.add_conj (z ^ 2)
      rw [map_pow] at h1
      exact h1
    rw [hsum]
    have hreal : ((α : ℂ) * ((2 * (z ^ 2).re : ℝ) : ℂ) / (t : ℂ)) =
        (((α * (2 * (z ^ 2).re) / t : ℝ)) : ℂ) := by
      push_cast
      rfl
    have heq : I * (α : ℂ) * ((2 * (z ^ 2).re : ℝ) : ℂ) / (t : ℂ) =
        (((α * (2 * (z ^ 2).re) / t : ℝ)) : ℂ) * I := by
      calc I * (α : ℂ) * ((2 * (z ^ 2).re : ℝ) : ℂ) / (t : ℂ)
          = ((α : ℂ) * ((2 * (z ^ 2).re : ℝ) : ℂ) / (t : ℂ)) * I := by ring
        _ = (((α * (2 * (z ^ 2).re) / t : ℝ)) : ℂ) * I := by rw [hreal]
    rw [heq]
    simp
  rw [hre, Real.exp_zero]

private lemma norm_ozawaPotential_eq_div {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ‖ozawaPotential t z‖ = |t| / (t ^ 2 + ‖z‖ ^ 2) := by
  rw [ozawaPotential_eq_div_sq]
  have hphase : ‖Complex.exp (-I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ)))‖ = 1 := by
    have heq : -I * (z ^ 2 + conj z ^ 2) / (8 * (t : ℂ)) =
        I * ((-1 / 8 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2) / (t : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact norm_exp_imag_phase_eq_one (-1 / 8) t z
  have hden : 1 + ((‖z‖ ^ 2 / t ^ 2 : ℝ) : ℂ) = ((1 + ‖z‖ ^ 2 / t ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpos : 0 < 1 + ‖z‖ ^ 2 / t ^ 2 := by
    have h1 : 0 ≤ ‖z‖ ^ 2 / t ^ 2 := div_nonneg (sq_nonneg ‖z‖) (sq_nonneg t)
    linarith
  rw [norm_mul, norm_mul, hphase, mul_one, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, hden, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  have hden2 : t ^ 2 + ‖z‖ ^ 2 ≠ 0 := by
    have : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
    exact this.ne'
  field_simp [ht2, habs, hden2]
  rw [sq_abs]

/-- Exact modulus-squared formula `|\widetilde{U}(z, t)|^2 = \frac{t^2}{(t^2 + |z|^2)^2}`
for all `t \neq 0`. -/
theorem norm_ozawaPotential_sq {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ‖ozawaPotential t z‖ ^ 2 = t ^ 2 / (t ^ 2 + ‖z‖ ^ 2) ^ 2 := by
  rw [norm_ozawaPotential_eq_div ht, div_pow, sq_abs]

/-- **Property 2 of `\label{ozawa}`**: for every `z \neq 0`, `\widetilde{U}(z, t) \to 0` as
`t \to 0` (`t \neq 0`). -/
theorem tendsto_ozawaPotential_zero {z : ℂ} (hz : z ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ ozawaPotential t z) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, ‖ozawaPotential t z‖ ≤ |t| / ‖z‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_ozawaPotential_eq_div ht]
    apply div_le_div_of_nonneg_left (abs_nonneg t) hz2
    linarith [sq_nonneg t]
  have hlim : Tendsto (fun t : ℝ ↦ |t| / ‖z‖ ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ |t| / ‖z‖ ^ 2) (nhds (0 : ℝ)) (nhds (|0| / ‖z‖ ^ 2)) :=
      (continuous_abs.tendsto (0 : ℝ)).div_const (‖z‖ ^ 2)
    rw [abs_zero, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ norm_nonneg (ozawaPotential t z)) hbound

/-! ### Exact `L²` norm, non-integrability (`∉ L¹`), and weak-`*` delta limit -/

private lemma stationaryPotential_continuous : Continuous stationaryPotential := by
  have heq : stationaryPotential = fun z : ℂ ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := rfl
  rw [heq]
  exact continuous_const.div
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2)))
    (fun z ↦ Complex.ofReal_ne_zero.mpr (one_add_norm_sq_pos z).ne')

private lemma norm_stationaryPotential_sq (z : ℂ) :
    ‖stationaryPotential z‖ ^ 2 = 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
  rw [stationaryPotential, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_pow, one_pow]

private lemma radial_integrand_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 / (2 * (1 + x ^ 2)))) (r / (1 + r ^ 2) ^ 2) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    have h := (hasDerivAt_id r).pow 2
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h
    exact h
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x ^ 2)) (2 * (2 * r)) r :=
    (hsq.const_add 1).const_mul 2
  have h2 := (h1.inv (by positivity : 2 * (1 + r ^ 2) ≠ 0)).neg
  have heq : (fun x : ℝ ↦ -(1 / (2 * (1 + x ^ 2)))) = fun x : ℝ ↦ -((2 * (1 + x ^ 2))⁻¹) := by
    ext x
    rw [one_div]
  rw [heq]
  convert h2 using 1
  have hne : 1 + r ^ 2 ≠ 0 := hpos.ne'
  field_simp [hne]

private lemma radial_antideriv_tendsto_zero :
    Tendsto (fun r : ℝ ↦ -(1 / (2 * (1 + r ^ 2)))) atTop (nhds 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hden : Tendsto (fun r : ℝ ↦ 2 * (1 + r ^ 2)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 hsq).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hinv : Tendsto (fun r : ℝ ↦ (2 * (1 + r ^ 2))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hneg := hinv.neg
  rw [neg_zero] at hneg
  simpa only [one_div] using hneg

private lemma integrableOn_radial_integrand :
    IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun r _ ↦ radial_integrand_hasDerivAt r)
    (fun r hr ↦ div_nonneg hr.out.le (by positivity))
    radial_antideriv_tendsto_zero

private lemma integral_Ioi_radial_integrand :
    ∫ r in Set.Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 2 = 1 / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ radial_integrand_hasDerivAt r)
    integrableOn_radial_integrand
    radial_antideriv_tendsto_zero]
  norm_num

private lemma integrable_norm_stationaryPotential_sq :
    Integrable (fun z : ℂ ↦ ‖stationaryPotential z‖ ^ 2) volume := by
  refine ⟨(stationaryPotential_continuous.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnonneg : ∀ z : ℂ, ENNReal.ofReal ‖‖stationaryPotential z‖ ^ 2‖ =
      ENNReal.ofReal (‖stationaryPotential z‖ ^ 2) := fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [hnonneg]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have htarget : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal (‖stationaryPotential (Complex.polarCoord.symm p)‖ ^ 2) =
        ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) := by
    intro p hp
    rw [Complex.polarCoord_target, Set.mem_prod] at hp
    have hr : 0 < p.1 := hp.1
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hr.le, norm_stationaryPotential_sq,
      Complex.norm_polarCoord_symm, sq_abs]
    congr 1
    ring
  change ∫⁻ p in Complex.polarCoord.target,
    ENNReal.ofReal p.1 • ENNReal.ofReal (‖stationaryPotential (Complex.polarCoord.symm p)‖ ^ 2) < ⊤
  rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet htarget,
    Complex.polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hrad_fin : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) < ⊤ := by
      have h := integrableOn_radial_integrand.2
      rw [hasFiniteIntegral_iff_norm] at h
      have hnn : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal ‖r / (1 + r ^ 2) ^ 2‖ = ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) :=
        fun r hr ↦ by rw [Real.norm_of_nonneg (div_nonneg hr.out.le (by positivity))]
      rwa [setLIntegral_congr_fun measurableSet_Ioi hnn] at h
    exact ENNReal.mul_lt_top hrad_fin ENNReal.ofReal_lt_top
  · exact (ENNReal.continuous_ofReal.comp
      ((continuous_fst (X := ℝ) (Y := ℝ)).div
        ((continuous_const.add ((continuous_fst (X := ℝ) (Y := ℝ)).pow 2)).pow 2)
        (fun p ↦ by dsimp; have := sq_nonneg p.1; positivity))).aemeasurable

/-- Exact `L^2` norm of the stationary radial potential:
`\int_{\mathbb{C}} |U(z)|^2 \, dx\,dy = \pi`. -/
theorem integral_norm_stationaryPotential_sq :
    ∫ z : ℂ, ‖stationaryPotential z‖ ^ 2 = Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have htarget : ∀ p ∈ Complex.polarCoord.target,
      p.1 • ‖stationaryPotential (Complex.polarCoord.symm p)‖ ^ 2 =
        (p.1 / (1 + p.1 ^ 2) ^ 2) * (1 : ℝ) := by
    intro p hp
    rw [Complex.polarCoord_target, Set.mem_prod] at hp
    rw [smul_eq_mul, norm_stationaryPotential_sq, Complex.norm_polarCoord_symm, sq_abs]
    ring
  change ∫ p in Complex.polarCoord.target,
    p.1 • ‖stationaryPotential (Complex.polarCoord.symm p)‖ ^ 2 = Real.pi
  rw [setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet htarget,
    Complex.polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_Ioi_radial_integrand]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

/-- **Property 3 of `\label{ozawa}` (`L^2` norm conservation)**: for every `t \neq 0`,
`\int_{\mathbb{C}} |\widetilde{U}(z, t)|^2 \, dx\,dy = \pi`. -/
theorem integral_norm_ozawaPotential_sq {t : ℝ} (ht : t ≠ 0) :
    ∫ z : ℂ, ‖ozawaPotential t z‖ ^ 2 = Real.pi := by
  have hscale : ∀ z : ℂ,
      ‖ozawaPotential t z‖ ^ 2 = (t ^ 2)⁻¹ * ‖stationaryPotential (t⁻¹ • z)‖ ^ 2 := by
    intro z
    rw [norm_ozawaPotential_sq ht, norm_stationaryPotential_sq, norm_smul, Real.norm_eq_abs,
      abs_inv, mul_pow, inv_pow, sq_abs]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hden1 : t ^ 2 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (t ^ 2)⁻¹ * ‖z‖ ^ 2 ≠ 0 := by positivity
    field_simp [ht2, hden1, hden2]
  simp_rw [hscale]
  rw [integral_const_mul,
    MeasureTheory.Measure.integral_comp_smul volume (fun z : ℂ ↦ ‖stationaryPotential z‖ ^ 2) t⁻¹,
    Complex.finrank_real_complex, integral_norm_stationaryPotential_sq, smul_eq_mul,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg t)]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp [ht2]

/-- **Section 3, Remark 1**: the stationary radial potential `U(z) = (1 + |z|^2)^{-1}` is not
Lebesgue integrable on `\mathbb{C}` (`U \notin L^1(\mathbb{C})`). -/
theorem not_integrable_stationaryPotential :
    ¬ MeasureTheory.Integrable stationaryPotential MeasureTheory.volume := by
  intro hint
  have hfin : ∫⁻ z : ℂ, ENNReal.ofReal ‖stationaryPotential z‖ ≠ ⊤ := by
    have h := hint.2
    rw [hasFiniteIntegral_iff_norm] at h
    exact h.ne
  rw [← Complex.lintegral_comp_polarCoord_symm] at hfin
  have htarget : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal ‖stationaryPotential (Complex.polarCoord.symm p)‖ =
        ENNReal.ofReal (p.1 / (1 + p.1 ^ 2)) := by
    intro p hp
    rw [Complex.polarCoord_target, Set.mem_prod] at hp
    have hr : 0 < p.1 := hp.1
    have hpos : 0 < 1 + p.1 ^ 2 := by positivity
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hr.le, stationaryPotential, norm_div, norm_one,
      Complex.norm_real, Complex.norm_polarCoord_symm, sq_abs,
      Real.norm_of_nonneg hpos.le]
    congr 1
    ring
  change ∫⁻ p in Complex.polarCoord.target,
    ENNReal.ofReal p.1 •
      ENNReal.ofReal ‖stationaryPotential (Complex.polarCoord.symm p)‖ ≠ ⊤ at hfin
  rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet htarget,
    Complex.polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod] at hfin
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] at hfin
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at hfin
    have hangle_ne : ENNReal.ofReal (Real.pi - -Real.pi) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      linarith [Real.pi_pos]
    have hrad_top : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2)) ≠ ⊤ := by
      intro htop
      exact hfin (ENNReal.mul_eq_top.mpr (Or.inr ⟨htop, hangle_ne⟩))
    have hrad_int : IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2)) (Set.Ioi 0) volume := by
      refine ⟨((continuous_id' (X := ℝ)).div
        (continuous_const.add ((continuous_id' (X := ℝ)).pow 2))
        (fun r ↦ by dsimp; linarith [sq_nonneg r])).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hnn : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal ‖r / (1 + r ^ 2)‖ = ENNReal.ofReal (r / (1 + r ^ 2)) :=
        fun r hr ↦ by
          rw [Real.norm_of_nonneg (div_nonneg hr.out.le (by positivity))]
      rw [setLIntegral_congr_fun measurableSet_Ioi hnn]
      exact hrad_top.lt_top
    have hrad_int1 : IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2)) (Set.Ioi 1) volume :=
      hrad_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioi 1) volume := by
      have hhalf : IntegrableOn (fun r : ℝ ↦ (1 / 2 : ℝ) * r⁻¹) (Set.Ioi 1) volume := by
        refine hrad_int1.mono'
          ((continuousOn_const.mul (continuousOn_inv₀.mono fun r hr ↦
            (zero_lt_one.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hpos : 0 < 1 + r ^ 2 := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hr0.le))]
        have hsq : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        calc (1 / 2 : ℝ) * r⁻¹ = r / (2 * r ^ 2) := by field_simp [hr0.ne']
          _ ≤ r / (1 + r ^ 2) := div_le_div_of_nonneg_left hr0.le hpos hsq
      have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioi 1) volume := by
        simpa [IntegrableOn] using hhalf.const_mul 2
      have heq_rpow : (fun r : ℝ ↦ r ^ (-1 : ℝ)) = fun r : ℝ ↦ r⁻¹ := by
        ext r
        exact Real.rpow_neg_one r
      rwa [heq_rpow]
    rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow
    linarith
  · exact (ENNReal.continuous_ofReal.comp
      ((continuous_fst (X := ℝ) (Y := ℝ)).div
        (continuous_const.add ((continuous_fst (X := ℝ) (Y := ℝ)).pow 2))
        (fun p ↦ by dsimp; linarith [sq_nonneg p.1]))).aemeasurable

/-- **Section 3, Remark 1**: for every `t \neq 0`, the Ozawa blowup potential
`\widetilde{U}(\cdot, t)` is not Lebesgue integrable on `\mathbb{C}`
(`\widetilde{U}(\cdot, t) \notin L^1(\mathbb{C})`). -/
theorem not_integrable_ozawaPotential {t : ℝ} (ht : t ≠ 0) :
    ¬ MeasureTheory.Integrable (ozawaPotential t) MeasureTheory.volume := by
  intro hint
  have hnorm : Integrable (fun z : ℂ ↦ ‖ozawaPotential t z‖) volume := hint.norm
  have hscale : ∀ z : ℂ, ‖stationaryPotential (t⁻¹ • z)‖ = |t| * ‖ozawaPotential t z‖ := by
    intro z
    rw [norm_ozawaPotential_eq_div ht, stationaryPotential, norm_div, norm_one, norm_smul,
      Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
    have hpos : 0 < 1 + (t ^ 2)⁻¹ * ‖z‖ ^ 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hden1 : t ^ 2 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (t ^ 2)⁻¹ * ‖z‖ ^ 2 ≠ 0 := hpos.ne'
    field_simp [ht2, hden1, hden2]
    rw [sq_abs]
  have hsmul : Integrable (fun z : ℂ ↦ ‖stationaryPotential (t⁻¹ • z)‖) volume := by
    simp_rw [hscale]
    exact hnorm.const_mul |t|
  have hstat_norm : Integrable (fun z : ℂ ↦ ‖stationaryPotential z‖) volume :=
    (MeasureTheory.integrable_comp_smul_iff volume
      (fun z : ℂ ↦ ‖stationaryPotential z‖) (inv_ne_zero ht)).mp hsmul
  exact not_integrable_stationaryPotential
    ((integrable_norm_iff stationaryPotential_continuous.aestronglyMeasurable).mp hstat_norm)

/-- **Property 3 of `\label{ozawa}` (weak-`*` convergence to `\pi \delta_0`)**: for every
bounded continuous test function `\varphi \in C_b(\mathbb{C}; \mathbb{C})`,
`\int_{\mathbb{C}} \varphi(z) |\widetilde{U}(z, t)|^2 \, dx\,dy \to \pi \varphi(0)` as `t \to 0`.
-/
theorem tendsto_integral_mul_norm_ozawaPotential_sq (φ : BoundedContinuousFunction ℂ ℂ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ z : ℂ, φ z * ((‖ozawaPotential t z‖ ^ 2 : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((Real.pi : ℂ) * φ 0)) := by
  have hchg : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      (∫ z : ℂ, φ z * ((‖ozawaPotential t z‖ ^ 2 : ℝ) : ℂ)) =
        ∫ w : ℂ, φ ((t : ℂ) * w) * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := MeasureTheory.Measure.integral_comp_smul
      volume (fun z : ℂ ↦ φ z * ((‖ozawaPotential t z‖ ^ 2 : ℝ) : ℂ)) t
    rw [Complex.finrank_real_complex, abs_inv,
      abs_of_nonneg (sq_nonneg t), Complex.real_smul] at h1
    have h2 : (∫ w : ℂ, φ (t • w) * ((‖ozawaPotential t (t • w)‖ ^ 2 : ℝ) : ℂ)) =
        ((t ^ 2)⁻¹ : ℝ) *
          ∫ w : ℂ, φ ((t : ℂ) * w) * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ) := by
      have hin : ∀ w : ℂ,
          φ (t • w) * ((‖ozawaPotential t (t • w)‖ ^ 2 : ℝ) : ℂ) =
            (((t ^ 2)⁻¹ : ℝ) : ℂ) *
              (φ ((t : ℂ) * w) * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ)) := by
        intro w
        rw [Complex.real_smul, norm_ozawaPotential_sq ht, norm_stationaryPotential_sq,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        push_cast
        have ht2 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
        have hden1 : (t : ℂ) ^ 2 + (t : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 ≠ 0 := by
          have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
          have : 0 < t ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
            have := sq_nonneg ‖w‖
            positivity
          exact_mod_cast this.ne'
        have hden2 : (1 : ℂ) + (‖w‖ : ℂ) ^ 2 ≠ 0 := by
          have : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
          exact_mod_cast this.ne'
        field_simp [ht2, hden1, hden2]
      simp_rw [hin]
      rw [integral_const_mul]
    rw [h2] at h1
    have ht2C : (((t ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ht))
    exact mul_left_cancel₀ ht2C h1.symm
  rw [tendsto_congr' hchg]
  have hdct : Tendsto
      (fun t : ℝ ↦ ∫ w : ℂ, φ ((t : ℂ) * w) * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ))
      (nhds (0 : ℝ))
      (nhds (∫ w : ℂ, φ 0 * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w : ℂ ↦ ‖φ‖ * ‖stationaryPotential w‖ ^ 2) ?_ ?_
      (integrable_norm_stationaryPotential_sq.const_mul ‖φ‖) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      exact ((φ.continuous.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_ofReal.comp
          (stationaryPotential_continuous.norm.pow 2))).aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun w ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (sq_nonneg _)
    · refine Eventually.of_forall fun w ↦ ?_
      have harg : Tendsto (fun t : ℝ ↦ (t : ℂ) * w) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const w
      exact (φ.continuous.tendsto 0 |>.comp harg).mul_const _
  have hint_ofReal :
      (∫ w : ℂ, ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ w : ℂ, ‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  have hlim : (∫ w : ℂ, φ 0 * ((‖stationaryPotential w‖ ^ 2 : ℝ) : ℂ)) = (Real.pi : ℂ) * φ 0 := by
    rw [integral_const_mul, hint_ofReal, integral_norm_stationaryPotential_sq, mul_comm]
  rw [hlim] at hdct
  exact hdct.mono_left nhdsWithin_le_nhds

/-! ### Full Davey--Stewartson II verification for the pseudo-conformal Ozawa solution -/

private lemma ozawaPotentialDSII_eq_mul_exp (s : ℝ) (w : ℂ) :
    ozawaPotentialDSII s w =
      (1 / (s : ℂ)) * (Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (s : ℂ))) *
        stationaryPotential (w / (s : ℂ))) := by
  have hexp : I * ((1 / 4 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2) / (s : ℂ) =
      I * (w ^ 2 + conj w ^ 2) / (4 * (s : ℂ)) := by
    push_cast
    ring
  rw [ozawaPotentialDSII, pseudoConformalPotentialPhase_apply, hexp]
  ring

private lemma ozawaPotentialDSII_eq_rat_mul_exp {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    ozawaPotentialDSII s z =
      ((s : ℂ) / ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ))) := by
  have hn : ‖z / (s : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / s ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  have hexp : I * ((1 / 4 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2) / (s : ℂ) =
      I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ)) := by
    push_cast
    ring
  rw [ozawaPotentialDSII, pseudoConformalPotentialPhase_apply, stationaryPotential, hn, hexp]
  push_cast
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hden : (s : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 ≠ 0 := by
    have : 0 < s ^ 2 + ‖z‖ ^ 2 := by positivity
    exact_mod_cast this.ne'
  field_simp [hsC, hden]

private lemma deriv_ozawaPotentialDSII_time {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    deriv (fun s : ℝ ↦ ozawaPotentialDSII s z) t =
      Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((z * conj z - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + z * conj z) ^ 2 -
          I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ) * ((t : ℂ) ^ 2 + z * conj z))) := by
  have hev : (fun s : ℝ ↦ ozawaPotentialDSII s z) =ᶠ[nhds t]
      fun s : ℝ ↦ ((s : ℂ) / ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ))) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact ozawaPotentialDSII_eq_rat_mul_exp hs z
  rw [hev.deriv_eq]
  have hd_num : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd_den : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ))
      ((2 * t : ℝ) : ℂ) t := by
    have hr : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ‖z‖ ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).add_const (‖z‖ ^ 2)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hden_ne : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hd_rat : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ))
      ((1 * ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) - (t : ℂ) * ((2 * t : ℝ) : ℂ)) /
        ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) t :=
    hd_num.div hd_den hden_ne
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (s : ℂ)⁻¹) (-1 / (t : ℂ) ^ 2) t :=
    hd_num.inv (Complex.ofReal_ne_zero.mpr ht)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ)))
      ((I * (z ^ 2 + conj z ^ 2) / 4) * (-1 / (t : ℂ) ^ 2)) t := by
    have heq : (fun s : ℝ ↦ I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ))) =
        fun s : ℝ ↦ (I * (z ^ 2 + conj z ^ 2) / 4) * (s : ℂ)⁻¹ := by
      ext s
      ring
    rw [heq]
    exact hd_inv.const_mul _
  have hd_exp := hd_arg.cexp
  change deriv ((fun s : ℝ ↦ (s : ℂ) / ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)) *
    fun s : ℝ ↦ Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (s : ℂ)))) t = _
  rw [(hd_rat.mul hd_exp).deriv]
  have hnorm : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact_mod_cast h1
  push_cast
  rw [hnorm]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hD : (t : ℂ) ^ 2 + z * conj z ≠ 0 := by
    rw [← hnorm]
    exact_mod_cast hden_ne
  field_simp [htC, hD]
  ring

private lemma planarWirtingerDeriv_mul_exp_phase {t : ℝ} (ht : t ≠ 0) {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (z : ℂ) :
    planarWirtingerDeriv
        (fun w : ℂ ↦ Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) * f w) z =
      Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I * z / (2 * (t : ℂ))) * f z + planarWirtingerDeriv f z) := by
  have heq : (fun w : ℂ ↦ Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) * f w) =
      fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))) *
        (Complex.exp (I * w ^ 2 / (4 * (t : ℂ))) * f w) := by
    ext w
    have hexp : Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) =
        Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))) *
          Complex.exp (I * w ^ 2 / (4 * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hE1_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ)))) := by
    fun_prop
  have hE2_eq : (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) =
      fun w : ℂ ↦ conj (Complex.exp (-I * w ^ 2 / (4 * (t : ℂ)))) := by
    ext w; rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, conj_I, map_pow, map_ofNat, Complex.conj_ofReal]; ring
  have hE2_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) := by
    rw [hE2_eq]; exact Complex.conjCLE.differentiable.comp (by fun_prop)
  have hE2_dz : planarWirtingerDeriv
      (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) z = 0 := by
    rw [hE2_eq, planarWirtingerDeriv_conj_fun,
      planarWirtingerDerivBar_of_differentiableAt (by fun_prop), map_zero]
  have hE1_dz : planarWirtingerDeriv
      (fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ)))) z =
        (I * z / (2 * (t : ℂ))) * Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) := by
    have ha : (fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ)))) =
        fun w : ℂ ↦ Complex.exp ((I / (4 * (t : ℂ))) * w ^ 2) := by
      ext w; congr 1; ring
    rw [ha, planarWirtingerDeriv_cexp_mul_sq]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp [htC]; ring
  rw [heq, planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))))
      (g := fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ))) * f w)
      (hE2_diff z) ((hE1_diff.mul hf) z),
    hE2_dz, zero_mul, add_zero,
    planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ))))
      (g := f) (hE1_diff z) (hf z), hE1_dz]
  have hexp : Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) *
      Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) =
        Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) *
        (Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) * planarWirtingerDeriv f z +
          I * z / (2 * (t : ℂ)) * Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) * f z)
      = (Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) *
          Complex.exp (I * z ^ 2 / (4 * (t : ℂ)))) *
          ((I * z / (2 * (t : ℂ))) * f z + planarWirtingerDeriv f z) := by ring
    _ = _ := by rw [hexp]

private lemma planarWirtingerDerivBar_mul_exp_phase {t : ℝ} (ht : t ≠ 0) {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (z : ℂ) :
    planarWirtingerDerivBar
        (fun w : ℂ ↦ Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) * f w) z =
      Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I * conj z / (2 * (t : ℂ))) * f z + planarWirtingerDerivBar f z) := by
  have heq : (fun w : ℂ ↦ Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) * f w) =
      fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ))) *
        (Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))) * f w) := by
    ext w
    have hexp : Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) =
        Complex.exp (I * w ^ 2 / (4 * (t : ℂ))) *
          Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hE1_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ)))) := by
    fun_prop
  have hE2_eq : (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) =
      fun w : ℂ ↦ conj (Complex.exp (-I * w ^ 2 / (4 * (t : ℂ)))) := by
    ext w; rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, conj_I, map_pow, map_ofNat, Complex.conj_ofReal]; ring
  have hE2_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) := by
    rw [hE2_eq]; exact Complex.conjCLE.differentiable.comp (by fun_prop)
  have hE1_dbar : planarWirtingerDerivBar
      (fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ)))) z = 0 :=
    planarWirtingerDerivBar_of_differentiableAt (by fun_prop)
  have hE2_dbar : planarWirtingerDerivBar
      (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) z =
        (I * conj z / (2 * (t : ℂ))) * Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) := by
    have ha : (fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ)))) =
        fun w : ℂ ↦ Complex.exp ((I / (4 * (t : ℂ))) * conj w ^ 2) := by
      ext w; congr 1; ring
    rw [ha, planarWirtingerDerivBar_cexp_mul_conj_sq]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp [htC]; ring
  rw [heq, planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ Complex.exp (I * w ^ 2 / (4 * (t : ℂ))))
      (g := fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))) * f w)
      (hE1_diff z) ((hE2_diff.mul hf) z),
    hE1_dbar, zero_mul, add_zero,
    planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ Complex.exp (I * conj w ^ 2 / (4 * (t : ℂ))))
      (g := f) (hE2_diff z) (hf z), hE2_dbar]
  have hexp : Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) *
      Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) =
        Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) *
        (Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) * planarWirtingerDerivBar f z +
          I * conj z / (2 * (t : ℂ)) * Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ))) * f z)
      = (Complex.exp (I * z ^ 2 / (4 * (t : ℂ))) *
          Complex.exp (I * conj z ^ 2 / (4 * (t : ℂ)))) *
          ((I * conj z / (2 * (t : ℂ))) * f z + planarWirtingerDerivBar f z) := by ring
    _ = _ := by rw [hexp]

private lemma stationaryPotential_differentiable : Differentiable ℝ stationaryPotential := by
  have heq : stationaryPotential = fun w : ℂ ↦ (1 + w * conj w)⁻¹ := by
    ext w
    rw [stationaryPotential_eq_div_one_add_mul_conj, one_div]
  rw [heq]
  exact differentiable_one_add_mul_conj.inv one_add_mul_conj_ne_zero

private lemma stationaryCompanionV_differentiable : Differentiable ℝ stationaryCompanionV := by
  have heq : stationaryCompanionV =
      fun w : ℂ ↦ (-2 : ℂ) * (conj w ^ 2 * ((1 + w * conj w) ^ 2)⁻¹) := by
    ext w
    rw [stationaryCompanionV_eq_div_one_add_mul_conj, div_eq_mul_inv]
    ring
  rw [heq]
  exact ((Complex.conjCLE.differentiable.pow 2).mul
    ((differentiable_one_add_mul_conj.pow 2).inv
      (fun w ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero w)))).const_mul (-2)

private lemma planarWirtingerDeriv_ozawaPotentialDSII {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    planarWirtingerDeriv (ozawaPotentialDSII t) z =
      (1 / (t : ℂ)) * Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I * z / (2 * (t : ℂ))) * stationaryPotential (z / (t : ℂ)) +
          (1 / (t : ℂ)) * planarWirtingerDeriv stationaryPotential (z / (t : ℂ))) := by
  have hdiv : Differentiable ℝ (fun w : ℂ ↦ w / (t : ℂ)) :=
    (differentiable_id.div_const (t : ℂ)).restrictScalars ℝ
  have heq : ozawaPotentialDSII t = fun w : ℂ ↦
      (1 / (t : ℂ)) * (Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) *
        stationaryPotential (w / (t : ℂ))) :=
    funext (ozawaPotentialDSII_eq_mul_exp t)
  rw [heq, planarWirtingerDeriv_const_mul,
    planarWirtingerDeriv_mul_exp_phase ht
      (f := fun w : ℂ ↦ stationaryPotential (w / (t : ℂ)))
      (stationaryPotential_differentiable.comp hdiv),
    planarWirtingerDeriv_comp_div_real ht (stationaryPotential_differentiable _)]
  ring

private lemma planarWirtingerDerivBar_ozawaPotentialDSII {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    planarWirtingerDerivBar (ozawaPotentialDSII t) z =
      (1 / (t : ℂ)) * Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I * conj z / (2 * (t : ℂ))) * stationaryPotential (z / (t : ℂ)) +
          (1 / (t : ℂ)) * planarWirtingerDerivBar stationaryPotential (z / (t : ℂ))) := by
  have hdiv : Differentiable ℝ (fun w : ℂ ↦ w / (t : ℂ)) :=
    (differentiable_id.div_const (t : ℂ)).restrictScalars ℝ
  have heq : ozawaPotentialDSII t = fun w : ℂ ↦
      (1 / (t : ℂ)) * (Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) *
        stationaryPotential (w / (t : ℂ))) :=
    funext (ozawaPotentialDSII_eq_mul_exp t)
  rw [heq, planarWirtingerDerivBar_const_mul,
    planarWirtingerDerivBar_mul_exp_phase ht
      (f := fun w : ℂ ↦ stationaryPotential (w / (t : ℂ)))
      (stationaryPotential_differentiable.comp hdiv),
    planarWirtingerDerivBar_comp_div_real ht (stationaryPotential_differentiable _)]
  ring

private lemma planarWirtingerDeriv2_ozawaPotentialDSII {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv (ozawaPotentialDSII t) w) z =
      (1 / (t : ℂ)) * Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I / (2 * (t : ℂ)) - z ^ 2 / (4 * (t : ℂ) ^ 2)) * stationaryPotential (z / (t : ℂ)) +
          (I * z / (t : ℂ) ^ 2) * planarWirtingerDeriv stationaryPotential (z / (t : ℂ)) +
          (1 / (t : ℂ) ^ 2) *
            planarWirtingerDeriv (fun u ↦ planarWirtingerDeriv stationaryPotential u)
              (z / (t : ℂ))) := by
  have hdiv : Differentiable ℝ (fun w : ℂ ↦ w / (t : ℂ)) :=
    (differentiable_id.div_const (t : ℂ)).restrictScalars ℝ
  have hdstat_diff : Differentiable ℝ (fun u : ℂ ↦ planarWirtingerDeriv stationaryPotential u) := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDeriv stationaryPotential u) =
        fun u : ℂ ↦ -conj u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDeriv_stationaryPotential, div_eq_mul_inv]
    rw [heq2]
    exact Complex.conjCLE.differentiable.neg.mul
      ((differentiable_one_add_mul_conj.pow 2).inv
        (fun u ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero u)))
  have hlin_diff : Differentiable ℝ (fun w : ℂ ↦ I * w / (2 * (t : ℂ))) :=
    ((differentiable_id.const_mul I).div_const (2 * (t : ℂ))).restrictScalars ℝ
  have hinner_diff : Differentiable ℝ (fun w : ℂ ↦
      (I * w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
        (1 / (t : ℂ)) * planarWirtingerDeriv stationaryPotential (w / (t : ℂ))) :=
    (hlin_diff.mul (stationaryPotential_differentiable.comp hdiv)).add
      ((hdstat_diff.comp hdiv).const_mul (1 / (t : ℂ)))
  have heq : (fun w ↦ planarWirtingerDeriv (ozawaPotentialDSII t) w) = fun w : ℂ ↦
      (1 / (t : ℂ)) * (Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) *
        ((I * w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
          (1 / (t : ℂ)) * planarWirtingerDeriv stationaryPotential (w / (t : ℂ)))) := by
    ext w; rw [planarWirtingerDeriv_ozawaPotentialDSII ht w]; ring
  have hlin_dz : planarWirtingerDeriv (fun w : ℂ ↦ I * w / (2 * (t : ℂ))) z =
      I / (2 * (t : ℂ)) := by
    have ha : (fun w : ℂ ↦ I * w / (2 * (t : ℂ))) = fun w ↦ (I / (2 * (t : ℂ))) * w := by
      ext w; ring
    rw [ha, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_id, mul_one]
  rw [heq, planarWirtingerDeriv_const_mul,
    planarWirtingerDeriv_mul_exp_phase ht (f := fun w : ℂ ↦
      (I * w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
        (1 / (t : ℂ)) * planarWirtingerDeriv stationaryPotential (w / (t : ℂ))) hinner_diff,
    planarWirtingerDeriv_add
      (f₁ := fun w : ℂ ↦ (I * w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)))
      (f₂ := fun w : ℂ ↦ (1 / (t : ℂ)) * planarWirtingerDeriv stationaryPotential (w / (t : ℂ)))
      ((hlin_diff.mul (stationaryPotential_differentiable.comp hdiv)) z)
      (((hdstat_diff.comp hdiv).const_mul (1 / (t : ℂ))) z),
    planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ I * w / (2 * (t : ℂ)))
      (g := fun w : ℂ ↦ stationaryPotential (w / (t : ℂ)))
      (hlin_diff z) ((stationaryPotential_differentiable.comp hdiv) z),
    hlin_dz, planarWirtingerDeriv_comp_div_real ht (stationaryPotential_differentiable _),
    planarWirtingerDeriv_const_mul,
    planarWirtingerDeriv_comp_div_real ht (hdstat_diff _)]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [← mul_assoc]
  congr 1
  field_simp [htC]
  ring_nf
  rw [I_sq]
  ring

private lemma planarWirtingerDerivBar2_ozawaPotentialDSII {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ planarWirtingerDerivBar (ozawaPotentialDSII t) w) z =
      (1 / (t : ℂ)) * Complex.exp (I * (z ^ 2 + conj z ^ 2) / (4 * (t : ℂ))) *
        ((I / (2 * (t : ℂ)) - conj z ^ 2 / (4 * (t : ℂ) ^ 2)) *
            stationaryPotential (z / (t : ℂ)) +
          (I * conj z / (t : ℂ) ^ 2) *
            planarWirtingerDerivBar stationaryPotential (z / (t : ℂ)) +
          (1 / (t : ℂ) ^ 2) *
            planarWirtingerDerivBar (fun u ↦ planarWirtingerDerivBar stationaryPotential u)
              (z / (t : ℂ))) := by
  have hdiv : Differentiable ℝ (fun w : ℂ ↦ w / (t : ℂ)) :=
    (differentiable_id.div_const (t : ℂ)).restrictScalars ℝ
  have hdbarstat_diff : Differentiable ℝ
      (fun u : ℂ ↦ planarWirtingerDerivBar stationaryPotential u) := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDerivBar stationaryPotential u) =
        fun u : ℂ ↦ -u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDerivBar_stationaryPotential, div_eq_mul_inv]
    rw [heq2]
    exact (differentiable_id (𝕜 := ℝ)).neg.mul
      ((differentiable_one_add_mul_conj.pow 2).inv
        (fun u ↦ pow_ne_zero 2 (one_add_mul_conj_ne_zero u)))
  have hconj_lin_diff : Differentiable ℝ (fun w : ℂ ↦ I * conj w / (2 * (t : ℂ))) := by
    have ha : (fun w : ℂ ↦ I * conj w / (2 * (t : ℂ))) =
        fun w : ℂ ↦ (I / (2 * (t : ℂ))) * conj w := by
      ext w; ring
    rw [ha]
    exact Complex.conjCLE.differentiable.const_mul (𝕜 := ℝ) (I / (2 * (t : ℂ)))
  have hinner_diff : Differentiable ℝ (fun w : ℂ ↦
      (I * conj w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
        (1 / (t : ℂ)) * planarWirtingerDerivBar stationaryPotential (w / (t : ℂ))) :=
    (hconj_lin_diff.mul (stationaryPotential_differentiable.comp hdiv)).add
      ((hdbarstat_diff.comp hdiv).const_mul (1 / (t : ℂ)))
  have heq : (fun w ↦ planarWirtingerDerivBar (ozawaPotentialDSII t) w) = fun w : ℂ ↦
      (1 / (t : ℂ)) * (Complex.exp (I * (w ^ 2 + conj w ^ 2) / (4 * (t : ℂ))) *
        ((I * conj w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
          (1 / (t : ℂ)) * planarWirtingerDerivBar stationaryPotential (w / (t : ℂ)))) := by
    ext w; rw [planarWirtingerDerivBar_ozawaPotentialDSII ht w]; ring
  have hconj_lin_dbar : planarWirtingerDerivBar (fun w : ℂ ↦ I * conj w / (2 * (t : ℂ))) z =
      I / (2 * (t : ℂ)) := by
    have ha : (fun w : ℂ ↦ I * conj w / (2 * (t : ℂ))) =
        fun w ↦ (I / (2 * (t : ℂ))) * conj w := by
      ext w; ring
    rw [ha, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_conj, mul_one]
  rw [heq, planarWirtingerDerivBar_const_mul,
    planarWirtingerDerivBar_mul_exp_phase ht (f := fun w : ℂ ↦
      (I * conj w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)) +
        (1 / (t : ℂ)) * planarWirtingerDerivBar stationaryPotential (w / (t : ℂ))) hinner_diff,
    planarWirtingerDerivBar_add
      (f₁ := fun w : ℂ ↦ (I * conj w / (2 * (t : ℂ))) * stationaryPotential (w / (t : ℂ)))
      (f₂ := fun w : ℂ ↦ (1 / (t : ℂ)) * planarWirtingerDerivBar stationaryPotential (w / (t : ℂ)))
      ((hconj_lin_diff.mul (stationaryPotential_differentiable.comp hdiv)) z)
      (((hdbarstat_diff.comp hdiv).const_mul (1 / (t : ℂ))) z),
    planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ I * conj w / (2 * (t : ℂ)))
      (g := fun w : ℂ ↦ stationaryPotential (w / (t : ℂ)))
      (hconj_lin_diff z) ((stationaryPotential_differentiable.comp hdiv) z),
    hconj_lin_dbar, planarWirtingerDerivBar_comp_div_real ht (stationaryPotential_differentiable _),
    planarWirtingerDerivBar_const_mul,
    planarWirtingerDerivBar_comp_div_real ht (hdbarstat_diff _)]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [← mul_assoc]
  congr 1
  field_simp [htC]
  ring_nf
  rw [I_sq]
  ring

/-- **Full DSII verification for the pseudo-conformal Ozawa solution (`\alpha = 1/4`)**:
for every `t \neq 0` and `z \in \mathbb{C}`, `(ozawaPotentialDSII, ozawaCompanionV)` satisfies
the Davey--Stewartson II system. -/
theorem ozawaPotentialDSII_isDSIISolution {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    IsDSIISolution ozawaPotentialDSII ozawaCompanionV t z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [isDSIISolution_iff]
  constructor
  · rw [deriv_ozawaPotentialDSII_time ht z,
      planarWirtingerDeriv2_ozawaPotentialDSII ht z,
      planarWirtingerDerivBar2_ozawaPotentialDSII ht z,
      ozawaPotentialDSII_eq_rat_mul_exp ht z,
      ozawaCompanionV,
      stationaryPotential_eq_div_one_add_mul_conj,
      planarWirtingerDeriv_stationaryPotential,
      planarWirtingerDeriv2_stationaryPotential,
      planarWirtingerDerivBar_stationaryPotential,
      planarWirtingerDerivBar2_stationaryPotential,
      stationaryCompanionV_eq_div_one_add_mul_conj]
    have hD_u : 1 + (z / (t : ℂ)) * conj (z / (t : ℂ)) ≠ 0 :=
      one_add_mul_conj_ne_zero (z / (t : ℂ))
    have hD_t : (t : ℂ) ^ 2 + z * conj z ≠ 0 := by
      have : (t : ℂ) ^ 2 + z * conj z = ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [map_add, map_mul, map_div₀, map_one, map_pow, map_neg, map_ofNat,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    push_cast
    have hnorm : (‖z‖ : ℂ) ^ 2 = z * conj z := by
      have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      exact_mod_cast h1
    rw [hnorm]
    field_simp [htC, hD_u, hD_t]
    ring_nf
    rw [I_sq]
    ring
  · have hnorm_eq : (fun w : ℂ ↦ ((‖ozawaPotentialDSII t w‖ ^ 2 : ℝ) : ℂ)) =
        fun w : ℂ ↦
          (1 / ((t ^ 2 : ℝ) : ℂ)) * ((‖stationaryPotential (w / (t : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      ext w
      have hphase : ‖Complex.exp (I * ((1 / 4 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2) / (t : ℂ))‖ = 1 :=
        norm_exp_imag_phase_eq_one (1 / 4) t w
      rw [ozawaPotentialDSII, pseudoConformalPotentialPhase_apply, norm_mul, norm_mul, hphase,
        mul_one, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, one_div, mul_pow,
        inv_pow, sq_abs]
      push_cast
      ring
    have hdiff_norm : Differentiable ℝ (fun u : ℂ ↦ ((‖stationaryPotential u‖ ^ 2 : ℝ) : ℂ)) := by
      have heq : (fun u : ℂ ↦ ((‖stationaryPotential u‖ ^ 2 : ℝ) : ℂ)) =
          fun u : ℂ ↦ stationaryPotential u * conj (stationaryPotential u) := by
        ext u
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [heq]
      exact stationaryPotential_differentiable.mul
        (Complex.conjCLE.differentiable.comp stationaryPotential_differentiable)
    have hV_eq : ozawaCompanionV t =
        fun w : ℂ ↦ (1 / ((t ^ 2 : ℝ) : ℂ)) * stationaryCompanionV (w / (t : ℂ)) := rfl
    rw [hV_eq, planarWirtingerDerivBar_const_mul,
      planarWirtingerDerivBar_comp_div_real ht (stationaryCompanionV_differentiable _),
      hnorm_eq, planarWirtingerDeriv_const_mul,
      planarWirtingerDeriv_comp_div_real ht (hdiff_norm _),
      ((isDSIISolution_iff _ _ _ _).mp (stationary_isDSIISolution (z / (t : ℂ)))).2]
    ring

end Papers.arxiv_2505_12841
