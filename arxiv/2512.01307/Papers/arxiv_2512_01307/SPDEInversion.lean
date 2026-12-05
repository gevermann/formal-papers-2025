module

public import Papers.arxiv_2512_01307.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.ZetaValues

/-!
# SPDE Drift and Diffusion Inversion from Ergodic Gibbs Measures

This module formalizes Section 4 (`\label{sec4}`) and Example 4.1 (`\label{ex2}`) of Hongyu Liu
and Zhihui Liu, *Inversions of stochastic processes from ergodic measures of Nonlinear SDEs*
(`arXiv:2512.01307`):

* The Dirichlet Laplacian eigenvalues `λ_k = ((k + 1) π)^2` (`k ∈ ℕ`, corresponding to
  `(m π)^2` for `m ≥ 1`) on `(0, 1)` and the trace-class inverse covariance identity
  `∑' k, λ_k⁻¹ = 1 / 6` (`\label{sec4}`).
* Theorem 4.1 (`\label{tm-spde}`): explicit Fréchet-gradient drift inversion formula
  `b(x) = (β / 2) ∇ ln p_{b,β}(x)` (`\eqref{b-p-spde}`), drift injectivity and stability
  (`\eqref{sta-b-spde}`), directional diffusion inversion formula
  `β = 2 ⟪e, b(x)⟫ / D_e ln p_{b,β}(x)` (`\eqref{beta-p-spde}`), and diffusion injectivity
  and ratio stability across an orthonormal Hilbert basis (`\eqref{sta-beta-spde}`).
* Example 4.1 (`\label{ex2}`, `\eqref{mon}`–`\eqref{grow}`): quadratic upper-bound coercivity
  of any `C^1` potential `U` of `b` and non-vanishing of `b`.

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307`), Section 4
(`\label{sec4}`, lines 736–833), Theorem 4.1 (`\label{tm-spde}`, lines 794–831), and
Example 4.1 (`\label{ex2}`, lines 838–846).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01307

/-! ### Dirichlet Laplacian spectrum and trace-class inverse covariance -/

/-- The `k`-th eigenvalue `λ_k = ((k + 1) π)^2` (`k ∈ ℕ`) of the one-dimensional Dirichlet
Laplacian `-Δ` on `(0, 1)` (`\label{sec4}`). -/
def dirichletLaplacianEigenvalue (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2

theorem dirichletLaplacianEigenvalue_def (k : ℕ) :
    dirichletLaplacianEigenvalue k = (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
  simp [dirichletLaplacianEigenvalue]

/-- Every Dirichlet Laplacian eigenvalue `λ_k = ((k + 1) π)^2` is strictly positive. -/
theorem dirichletLaplacianEigenvalue_pos (k : ℕ) :
    0 < dirichletLaplacianEigenvalue k := by
  rw [dirichletLaplacianEigenvalue_def]
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  exact sq_pos_of_pos (mul_pos hk Real.pi_pos)

/-- The principal Dirichlet Laplacian eigenvalue is `λ_0 = π^2` (`\label{ex2}`). -/
theorem dirichletLaplacianEigenvalue_zero :
    dirichletLaplacianEigenvalue 0 = Real.pi ^ 2 := by
  simp [dirichletLaplacianEigenvalue_def]

/-- The Dirichlet Laplacian eigenvalues `λ_k = ((k + 1) π)^2` are strictly increasing. -/
theorem dirichletLaplacianEigenvalue_strictMono :
    StrictMono dirichletLaplacianEigenvalue := by
  intro a b hab
  simp only [dirichletLaplacianEigenvalue_def]
  have ha : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * Real.pi := by positivity
  have hlt : ((a + 1 : ℕ) : ℝ) * Real.pi < ((b + 1 : ℕ) : ℝ) * Real.pi := by
    gcongr
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_pos (ha.trans_lt hlt)])

/-- Trace-class inverse covariance identity `∑_{k=0}^∞ λ_k⁻¹ = 1 / 6` for `(-Δ)⁻¹` on `(0, 1)`
(`\label{sec4}`). -/
theorem hasSum_inv_dirichletLaplacianEigenvalue :
    HasSum (fun k : ℕ ↦ (dirichletLaplacianEigenvalue k)⁻¹) (1 / 6) := by
  have hzeta1 : HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have hscaled := hzeta1.mul_left (Real.pi ^ 2)⁻¹
  have hfn : (fun k : ℕ ↦ (Real.pi ^ 2)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      (fun k : ℕ ↦ (dirichletLaplacianEigenvalue k)⁻¹) := by
    ext k
    rw [dirichletLaplacianEigenvalue_def, mul_pow, mul_inv, one_div, mul_comm]
  rw [hfn] at hscaled
  have hval : (Real.pi ^ 2)⁻¹ * (Real.pi ^ 2 / 6) = 1 / 6 := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp
  rwa [hval] at hscaled

/-- Summability of the reciprocal Dirichlet Laplacian eigenvalues (`(-Δ)⁻¹` is trace-class). -/
theorem summable_inv_dirichletLaplacianEigenvalue :
    Summable (fun k : ℕ ↦ (dirichletLaplacianEigenvalue k)⁻¹) :=
  hasSum_inv_dirichletLaplacianEigenvalue.summable

/-- The trace of `(-Δ)⁻¹` on `(0, 1)` equals `∑' k, ((k + 1) π)⁻² = 1 / 6` (`\label{sec4}`). -/
theorem tsum_inv_dirichletLaplacianEigenvalue :
    (∑' k : ℕ, (dirichletLaplacianEigenvalue k)⁻¹) = 1 / 6 :=
  hasSum_inv_dirichletLaplacianEigenvalue.tsum_eq

/-! ### Logarithmic derivatives of infinite-dimensional Gibbs densities -/

section HilbertGibbs

private theorem log_gibbsDensityHilbert_eq {H : Type*} [MeasurableSpace H]
    {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {U : H → ℝ} (hInt : IsIntegrableGibbsHilbert μ₀ β U) (x : H) :
    Real.log (gibbsDensityHilbert μ₀ β U x) =
      (2 / β) * U x - Real.log (∫ y : H, Real.exp (2 * U y / β) ∂μ₀) := by
  have hZ : 0 < ∫ y : H, Real.exp (2 * U y / β) ∂μ₀ := gibbsPartitionHilbert_pos hInt
  rw [gibbsDensityHilbert_def, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  ring

private theorem toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) :
    InnerProductSpace.toDual ℝ H x = innerSL ℝ x := by
  ext y
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

private theorem continuous_gibbsDensityHilbert {μ₀ : Measure H}
    {β : ℝ} {b : H → H} {U : H → ℝ} (hU : HasHilbertGradientPotential b U) :
    Continuous (gibbsDensityHilbert μ₀ β U) := by
  rw [hasHilbertGradientPotential_iff] at hU
  have hfun : gibbsDensityHilbert μ₀ β U =
      fun x ↦ Real.exp (2 * U x / β) / (∫ y : H, Real.exp (2 * U y / β) ∂μ₀) := by
    ext x
    exact gibbsDensityHilbert_def μ₀ β U x
  rw [hfun]
  have hUc : Continuous U := hU.1.continuous
  exact (Real.continuous_exp.comp ((continuous_const.mul hUc).div_const β)).div_const _

private theorem hasFDerivAt_log_gibbsDensityHilbert {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b : H → H} {U : H → ℝ}
    (hU : HasHilbertGradientPotential b U) (hInt : IsIntegrableGibbsHilbert μ₀ β U) (x : H) :
    HasFDerivAt (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y))
      ((2 / β) • innerSL ℝ (b x)) x := by
  rw [hasHilbertGradientPotential_iff] at hU
  have hfun : (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) =
      fun y ↦ (2 / β) * U y - Real.log (∫ z : H, Real.exp (2 * U z / β) ∂μ₀) := by
    ext y
    exact log_gibbsDensityHilbert_eq hInt y
  rw [hfun]
  exact ((hU.2 x).const_mul (2 / β)).sub_const _

private theorem fderiv_log_gibbsDensityHilbert {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b : H → H} {U : H → ℝ}
    (hU : HasHilbertGradientPotential b U) (hInt : IsIntegrableGibbsHilbert μ₀ β U) (x : H) :
    fderiv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x =
      (2 / β) • innerSL ℝ (b x) :=
  (hasFDerivAt_log_gibbsDensityHilbert hU hInt x).fderiv

private theorem lineDeriv_log_gibbsDensityHilbert {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b : H → H} {U : H → ℝ}
    (hU : HasHilbertGradientPotential b U) (hInt : IsIntegrableGibbsHilbert μ₀ β U)
    (x v : H) :
    lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x v =
      2 * ⟪v, b x⟫ / β := by
  have hld : HasLineDerivAt ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y))
      (((2 / β) • innerSL ℝ (b x)) v) x v :=
    (hasFDerivAt_log_gibbsDensityHilbert hU hInt x).hasLineDerivAt v
  rw [hld.lineDeriv, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
  ring

omit [MeasurableSpace H] in
private theorem hilbertPotential_sub_const {b : H → H} {U₁ U₂ : H → ℝ}
    (h₁ : HasHilbertGradientPotential b U₁) (h₂ : HasHilbertGradientPotential b U₂) :
    ∃ c : ℝ, ∀ x : H, U₁ x = U₂ x + c := by
  rw [hasHilbertGradientPotential_iff] at h₁ h₂
  have hd : ∀ x : H, HasFDerivAt (fun y ↦ U₁ y - U₂ y) (0 : StrongDual ℝ H) x := by
    intro x
    have hsub := (h₁.2 x).sub (h₂.2 x)
    rw [sub_self] at hsub
    exact hsub
  have hconst : ∀ x : H, (fun y ↦ U₁ y - U₂ y) x = (fun y ↦ U₁ y - U₂ y) 0 :=
    fun x ↦ is_const_of_fderiv_eq_zero (fun y ↦ (hd y).differentiableAt)
      (fun y ↦ (hd y).fderiv) x 0
  refine ⟨U₁ 0 - U₂ 0, fun x ↦ ?_⟩
  have hx := hconst x
  dsimp only at hx
  linarith

/-- The infinite-dimensional Gibbs density `gibbsDensityHilbert μ₀ β U` is independent of the
choice of Fréchet potential `U` of `b`. -/
theorem gibbsDensityHilbert_congr_potential {μ₀ : Measure H}
    {β : ℝ} {b : H → H} {U₁ U₂ : H → ℝ}
    (h₁ : HasHilbertGradientPotential b U₁) (h₂ : HasHilbertGradientPotential b U₂) :
    gibbsDensityHilbert μ₀ β U₁ = gibbsDensityHilbert μ₀ β U₂ := by
  obtain ⟨c, hc⟩ := hilbertPotential_sub_const h₁ h₂
  ext x
  simp only [gibbsDensityHilbert_def]
  have hfn : (fun y : H ↦ Real.exp (2 * U₁ y / β)) =
      fun y ↦ Real.exp (2 * c / β) * Real.exp (2 * U₂ y / β) := by
    ext y
    rw [hc y, show 2 * (U₂ y + c) / β = 2 * c / β + 2 * U₂ y / β by ring, Real.exp_add]
  rw [hfn, integral_const_mul, hc x,
    show 2 * (U₂ x + c) / β = 2 * c / β + 2 * U₂ x / β by ring, Real.exp_add]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-! ### Theorem 4.1: SPDE Drift and Diffusion Inversion (`\label{tm-spde}`) -/

/-- **Theorem 4.1 (1), drift inversion formula** (`\label{tm-spde}`, `\eqref{b-p-spde}`):
for `β > 0`, a gradient drift `b = ∇ U`, and an integrable Gibbs measure `p_{b,β}` with
respect to a non-zero reference measure `μ₀`, the drift `b(x)` is recovered pointwise by
`b(x) = (β / 2) ∇ ln p_{b,β}(x)`. -/
theorem spde_drift_inversion_formula [CompleteSpace H] {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b : H → H} {U : H → ℝ}
    (hβ : 0 < β) (hU : HasHilbertGradientPotential b U)
    (hInt : IsIntegrableGibbsHilbert μ₀ β U) (x : H) :
    b x = (β / 2) • (InnerProductSpace.toDual ℝ H).symm
      (fderiv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x) := by
  rw [fderiv_log_gibbsDensityHilbert hU hInt x, ← toDual_eq_innerSL, map_smul,
    LinearIsometryEquiv.symm_apply_apply, smul_smul]
  have hmul : β / 2 * (2 / β) = 1 := by field_simp
  rw [hmul, one_smul]

/-- **Theorem 4.1 (1), drift stability identity** (`\label{tm-spde}`, `\eqref{sta-b-spde}`):
for fixed `β > 0` and two integrable gradient drifts `b₁, b₂`,
`b₁(x) - b₂(x) = (β / 2) [∇ ln p_{b₁,β}(x) - ∇ ln p_{b₂,β}(x)]`. -/
theorem spde_drift_stability [CompleteSpace H] {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b₁ b₂ : H → H} {U₁ U₂ : H → ℝ}
    (hβ : 0 < β)
    (hU₁ : HasHilbertGradientPotential b₁ U₁) (hInt₁ : IsIntegrableGibbsHilbert μ₀ β U₁)
    (hU₂ : HasHilbertGradientPotential b₂ U₂) (hInt₂ : IsIntegrableGibbsHilbert μ₀ β U₂)
    (x : H) :
    b₁ x - b₂ x = (β / 2) • (InnerProductSpace.toDual ℝ H).symm
      (fderiv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U₁ y)) x -
       fderiv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U₂ y)) x) := by
  rw [map_sub, smul_sub,
    ← spde_drift_inversion_formula hβ hU₁ hInt₁ x,
    ← spde_drift_inversion_formula hβ hU₂ hInt₂ x]

/-- **Theorem 4.1 (1), injectivity of the drift-to-Gibbs map `T_b`** (`\label{tm-spde}`):
when `μ₀` has full topological support (`[Measure.IsOpenPosMeasure μ₀]`), two integrable
gradient drifts `b₁, b₂` at the same temperature `β > 0` produce `μ₀`-a.e. equal Gibbs
densities if and only if `b₁ = b₂`. -/
theorem spde_drift_injective [CompleteSpace H] {μ₀ : Measure H}
    [Measure.IsOpenPosMeasure μ₀]
    {β : ℝ} {b₁ b₂ : H → H} {U₁ U₂ : H → ℝ}
    (hβ : 0 < β)
    (hU₁ : HasHilbertGradientPotential b₁ U₁) (hInt₁ : IsIntegrableGibbsHilbert μ₀ β U₁)
    (hU₂ : HasHilbertGradientPotential b₂ U₂) (hInt₂ : IsIntegrableGibbsHilbert μ₀ β U₂) :
    (gibbsDensityHilbert μ₀ β U₁ =ᵐ[μ₀] gibbsDensityHilbert μ₀ β U₂) ↔ b₁ = b₂ := by
  have : NeZero μ₀ := ⟨fun h0 ↦ by
    have hpos : 0 < μ₀ univ := isOpen_univ.measure_pos μ₀ univ_nonempty
    simp [h0] at hpos⟩
  constructor
  · intro hae
    have heq : gibbsDensityHilbert μ₀ β U₁ = gibbsDensityHilbert μ₀ β U₂ :=
      ((continuous_gibbsDensityHilbert hU₁).ae_eq_iff_eq (μ := μ₀)
        (continuous_gibbsDensityHilbert hU₂)).mp hae
    ext x
    rw [spde_drift_inversion_formula hβ hU₁ hInt₁ x,
      spde_drift_inversion_formula hβ hU₂ hInt₂ x, heq]
  · rintro rfl
    exact Filter.EventuallyEq.of_eq (gibbsDensityHilbert_congr_potential hU₁ hU₂)

/-- **Theorem 4.1 (2), directional diffusion inversion formula**
(`\label{tm-spde}`, `\eqref{beta-p-spde}`):
at any `x : H` and direction `e : H` with `⟪e, b(x)⟫ ≠ 0`, the directional derivative
`D_e ln p_{b,β}(x)` is nonzero and `β = 2 ⟪e, b(x)⟫ / D_e ln p_{b,β}(x)`. -/
theorem spde_diffusion_directional_formula {μ₀ : Measure H} [NeZero μ₀]
    {β : ℝ} {b : H → H} {U : H → ℝ}
    (hβ : 0 < β) (hU : HasHilbertGradientPotential b U)
    (hInt : IsIntegrableGibbsHilbert μ₀ β U) {x e : H} (hne : ⟪e, b x⟫ ≠ 0) :
    lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x e ≠ 0 ∧
      β = 2 * ⟪e, b x⟫ /
        lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x e := by
  have hld := lineDeriv_log_gibbsDensityHilbert hU hInt x e
  have hld_ne : lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β U y)) x e ≠ 0 := by
    rw [hld]
    exact div_ne_zero (mul_ne_zero two_ne_zero hne) hβ.ne'
  refine ⟨hld_ne, ?_⟩
  rw [hld]
  field_simp

/-- **Theorem 4.1 (2), diffusion ratio stability identity**
(`\label{tm-spde}`, `\eqref{sta-beta-spde}`):
for fixed gradient drift `b = ∇ U` and `⟪e, b(x)⟫ ≠ 0`, the noise intensity ratio satisfies
`β₁ / β₂ = D_e ln p_{b,β₂}(x) / D_e ln p_{b,β₁}(x)`. -/
theorem spde_diffusion_ratio {μ₀ : Measure H} [NeZero μ₀]
    {β₁ β₂ : ℝ} {b : H → H} {U : H → ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hU : HasHilbertGradientPotential b U)
    (hInt₁ : IsIntegrableGibbsHilbert μ₀ β₁ U) (hInt₂ : IsIntegrableGibbsHilbert μ₀ β₂ U)
    {x e : H} (hne : ⟪e, b x⟫ ≠ 0) :
    lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β₁ U y)) x e ≠ 0 ∧
    lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β₂ U y)) x e ≠ 0 ∧
    β₁ / β₂ =
      lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β₂ U y)) x e /
      lineDeriv ℝ (fun y ↦ Real.log (gibbsDensityHilbert μ₀ β₁ U y)) x e := by
  obtain ⟨hne₁, hform₁⟩ := spde_diffusion_directional_formula hβ₁ hU hInt₁ hne
  obtain ⟨hne₂, hform₂⟩ := spde_diffusion_directional_formula hβ₂ hU hInt₂ hne
  refine ⟨hne₁, hne₂, ?_⟩
  conv_lhs => rw [hform₁, hform₂]
  have hnum : 2 * ⟪e, b x⟫ ≠ 0 := mul_ne_zero two_ne_zero hne
  field_simp

/-- **Theorem 4.1 (2), injectivity of the diffusion-to-Gibbs map `T_β`** (`\label{tm-spde}`):
given a Hilbert basis `{e_k}_{k ∈ ℕ}` of `H`, a non-vanishing gradient drift `b ≠ 0`, and
`μ₀` with full topological support, two positive noise intensities `β₁, β₂ > 0` yield
`μ₀`-a.e. equal Gibbs densities if and only if `β₁ = β₂`. -/
theorem spde_diffusion_injective {μ₀ : Measure H}
    [Measure.IsOpenPosMeasure μ₀]
    (e : HilbertBasis ℕ ℝ H)
    {β₁ β₂ : ℝ} {b : H → H} {U : H → ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hb : ∃ x : H, b x ≠ 0)
    (hU : HasHilbertGradientPotential b U)
    (hInt₁ : IsIntegrableGibbsHilbert μ₀ β₁ U) (hInt₂ : IsIntegrableGibbsHilbert μ₀ β₂ U) :
    (gibbsDensityHilbert μ₀ β₁ U =ᵐ[μ₀] gibbsDensityHilbert μ₀ β₂ U) ↔ β₁ = β₂ := by
  have : NeZero μ₀ := ⟨fun h0 ↦ by
    have hpos : 0 < μ₀ univ := isOpen_univ.measure_pos μ₀ univ_nonempty
    simp [h0] at hpos⟩
  constructor
  · intro hae
    have heq : gibbsDensityHilbert μ₀ β₁ U = gibbsDensityHilbert μ₀ β₂ U :=
      ((continuous_gibbsDensityHilbert hU).ae_eq_iff_eq (μ := μ₀)
        (continuous_gibbsDensityHilbert hU)).mp hae
    obtain ⟨x, hbx⟩ := hb
    have hex_k : ∃ k : ℕ, ⟪e k, b x⟫ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr : e.repr (b x) = 0 := by
        apply Subtype.ext
        funext k
        change (e.repr (b x)) k = 0
        rw [e.repr_apply_apply]
        exact hall k
      exact hbx (e.repr.map_eq_zero_iff.mp hrepr)
    obtain ⟨k, hk⟩ := hex_k
    obtain ⟨_, hform₁⟩ := spde_diffusion_directional_formula hβ₁ hU hInt₁ hk
    obtain ⟨_, hform₂⟩ := spde_diffusion_directional_formula hβ₂ hU hInt₂ hk
    rw [hform₁, hform₂, heq]
  · rintro rfl
    exact Filter.EventuallyEq.rfl

end HilbertGibbs

/-! ### Example 4.1: Coercive potential bound and non-degeneracy (`\label{ex2}`) -/

private theorem antitoneOn_potential_plus_quad {b U : ℝ → ℝ} {K₂ c₀ : ℝ}
    (hU : HasPrimitive1D b U) (hcoe : ∀ ξ : ℝ, b ξ * ξ ≤ K₂ - c₀ * ξ ^ 2) :
    AntitoneOn (fun t : ℝ ↦ U t - K₂ * Real.log t + (c₀ / 2) * t ^ 2) (Ioi 0) := by
  rw [hasPrimitive1D_iff] at hU
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ U s - K₂ * Real.log s + (c₀ / 2) * s ^ 2)
        (b t - K₂ * t⁻¹ + c₀ * t) t := by
    intro t ht
    have hU' : HasDerivAt U (b t) t := by
      rw [← hU.2 t]
      exact (hU.1.differentiable one_ne_zero t).hasDerivAt
    have hlog' : HasDerivAt (fun s : ℝ ↦ K₂ * Real.log s) (K₂ * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul K₂
    have hquad' : HasDerivAt (fun s : ℝ ↦ (c₀ / 2) * s ^ 2) (c₀ * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (c₀ / 2)) using 1
      ring
    exact (hU'.sub hlog').add hquad'
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ b t - K₂ * t⁻¹ + c₀ * t) (convex_Ioi (0 : ℝ))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ?_) ?_
  · have ht' : t ∈ Ioi (0 : ℝ) := by rwa [interior_Ioi] at ht
    exact (hd t ht').hasDerivWithinAt
  · intro t ht
    have ht0 : 0 < t := by rwa [interior_Ioi] at ht
    have hmul : t * (b t - K₂ * t⁻¹ + c₀ * t) ≤ 0 := by
      have hinv : t * (K₂ * t⁻¹) = K₂ := by field_simp
      have h1 : t * (b t - K₂ * t⁻¹ + c₀ * t) = b t * t - (K₂ - c₀ * t ^ 2) := by
        calc
          t * (b t - K₂ * t⁻¹ + c₀ * t) = b t * t - t * (K₂ * t⁻¹) + c₀ * t ^ 2 := by ring
          _ = b t * t - K₂ + c₀ * t ^ 2 := by rw [hinv]
          _ = b t * t - (K₂ - c₀ * t ^ 2) := by ring
      rw [h1]
      linarith [hcoe t]
    exact nonpos_of_mul_nonpos_right hmul ht0

private theorem log_linear_le_quad {K₂ c₀ t : ℝ} (hK₂ : 0 ≤ K₂) (hc₀ : 0 < c₀) (ht : 0 < t) :
    K₂ * Real.log t ≤ (c₀ / 4) * t ^ 2 + K₂ ^ 2 / c₀ := by
  have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  have h1 : K₂ * Real.log t ≤ K₂ * t := mul_le_mul_of_nonneg_left hlog hK₂
  have hsq : 0 ≤ (c₀ * t - 2 * K₂) ^ 2 / (4 * c₀) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have h2 : K₂ * t ≤ (c₀ / 4) * t ^ 2 + K₂ ^ 2 / c₀ := by
    have hid : (c₀ / 4) * t ^ 2 + K₂ ^ 2 / c₀ - K₂ * t =
        (c₀ * t - 2 * K₂) ^ 2 / (4 * c₀) := by field_simp; ring
    linarith
  exact h1.trans h2

/-- **Example 4.1, non-vanishing of coercive drift** (`\label{ex2}`, `\eqref{coe}`):
since `K₃ > λ₁ = π^2`, any `b : ℝ → ℝ` satisfying Example 4.1 cannot be identically zero. -/
theorem example2_drift_ne_zero {b : ℝ → ℝ} (hEx : SatisfiesExample2Conditions b) :
    b ≠ 0 := by
  rw [satisfiesExample2Conditions_iff] at hEx
  obtain ⟨_, K₂, K₃, _, _, _, hK₃, _, _, _, _, hcoe, _⟩ := hEx
  intro hb0
  let c : ℝ := K₃ - Real.pi ^ 2
  have hc : 0 < c := sub_pos.mpr hK₃
  let ξ : ℝ := max 1 ((max 0 K₂ + 1) / c)
  have hξ1 : 1 ≤ ξ := le_max_left _ _
  have hξ2 : (max 0 K₂ + 1) / c ≤ ξ := le_max_right _ _
  have hξ_sq : ξ ≤ ξ ^ 2 := by nlinarith
  have hbound : max 0 K₂ + 1 ≤ c * ξ ^ 2 := by
    have hmul : max 0 K₂ + 1 ≤ ξ * c := (div_le_iff₀ hc).mp hξ2
    nlinarith
  have h0 := hcoe ξ
  rw [hb0, Pi.zero_apply, zero_mul] at h0
  have hK₂_le : K₂ ≤ max 0 K₂ := le_max_right 0 K₂
  linarith

/-- **Example 4.1, quadratic upper-bound coercivity of potentials** (`\label{ex2}`, `\eqref{coe}`):
if `b : ℝ → ℝ` satisfies the structural conditions of Example 4.1 (`K₃ > λ₁ = π^2`) and
`U : ℝ → ℝ` is a `C^1` primitive of `b`, then there exist `c₀ > 0` and `C : ℝ` such that
`U(ξ) ≤ U(0) + C - (c₀ / 2) ξ^2` for all `ξ ∈ ℝ`. -/
theorem example2_potential_coercive_bound {b U : ℝ → ℝ}
    (hEx : SatisfiesExample2Conditions b) (hU : HasPrimitive1D b U) :
    ∃ c₀ > 0, ∃ C : ℝ, ∀ ξ : ℝ, U ξ ≤ U 0 + C - (c₀ / 2) * ξ ^ 2 := by
  rw [satisfiesExample2Conditions_iff] at hEx
  obtain ⟨_, K₂, K₃, _, _, _, hK₃, _, _, _, _, hcoe, _⟩ := hEx
  have hU_raw := hU
  rw [hasPrimitive1D_iff] at hU_raw
  let c : ℝ := K₃ - Real.pi ^ 2
  have hc : 0 < c := sub_pos.mpr hK₃
  have hK₂ : 0 ≤ K₂ := by
    have h0 := hcoe 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h0
    exact h0
  have hanti_pos := antitoneOn_potential_plus_quad hU hcoe
  have hneg_prim : HasPrimitive1D (fun t ↦ -b (-t)) (fun t ↦ U (-t)) := by
    rw [hasPrimitive1D_iff]
    refine ⟨hU_raw.1.comp contDiff_neg, fun t ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ U (-s)) (b (-t) * (-1)) t := by
      have hU' : HasDerivAt U (b (-t)) (-t) := by
        rw [← hU_raw.2 (-t)]
        exact (hU_raw.1.differentiable one_ne_zero (-t)).hasDerivAt
      exact (hU'.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    rw [hd.deriv]
    ring
  have hneg_coe : ∀ t : ℝ, (-b (-t)) * t ≤ K₂ - c * t ^ 2 := by
    intro t
    have h := hcoe (-t)
    have h1 : (-b (-t)) * t = b (-t) * (-t) := by ring
    have h2 : (-t) ^ 2 = t ^ 2 := neg_sq t
    linarith
  have hanti_neg := antitoneOn_potential_plus_quad hneg_prim hneg_coe
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hU_raw.1.continuous.continuousOn
  let c₀ : ℝ := c / 2
  have hc₀ : 0 < c₀ := half_pos hc
  let C : ℝ := max (U 1 - U 0 + c / 2 + K₂ ^ 2 / c)
    (max (U (-1) - U 0 + c / 2 + K₂ ^ 2 / c) (M - U 0 + c / 4))
  refine ⟨c₀, hc₀, C, fun ξ ↦ ?_⟩
  have hC1 : U 1 - U 0 + c / 2 + K₂ ^ 2 / c ≤ C := le_max_left _ _
  have hC2 : U (-1) - U 0 + c / 2 + K₂ ^ 2 / c ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : M - U 0 + c / 4 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc₀_half : c₀ / 2 = c / 4 := by dsimp only [c₀]; ring
  rw [hc₀_half]
  by_cases h1 : 1 ≤ ξ
  · have hξpos : 0 < ξ := zero_lt_one.trans_le h1
    have hle := hanti_pos (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hξpos) h1
    dsimp only at hle
    rw [Real.log_one, mul_zero, sub_zero, one_pow, mul_one] at hle
    have hlog := log_linear_le_quad hK₂ hc hξpos
    linarith
  · by_cases h2 : ξ ≤ -1
    · have ht1 : 1 ≤ -ξ := by linarith
      have htpos : 0 < -ξ := zero_lt_one.trans_le ht1
      have hle := hanti_neg (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr htpos) ht1
      dsimp only at hle
      rw [neg_neg, Real.log_one, mul_zero, sub_zero, one_pow, mul_one, neg_sq] at hle
      have hlog := log_linear_le_quad hK₂ hc htpos
      linarith
    · push Not at h1 h2
      have hmem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨h2.le, h1.le⟩
      have hUM : U ξ ≤ M := hM (mem_image_of_mem U hmem)
      have hξsq : ξ ^ 2 ≤ 1 := by nlinarith
      nlinarith

end Papers.arxiv_2512_01307
