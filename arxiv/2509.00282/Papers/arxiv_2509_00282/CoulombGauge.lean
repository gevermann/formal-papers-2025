module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282 (v1),
   https://arxiv.org/abs/2509.00282v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00282.Defs
public import Papers.arxiv_2509_00282.BesselIntegrals
import Papers.arxiv_2509_00282.ClassicalLaplacian
import Papers.arxiv_2509_00282.DistributionalLaplacian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Lorenz-to-Coulomb Gauge Transformation for a Uniformly Moving Point Charge

This module formalizes Sections 3 and 4 of `arXiv:2509.00282v1` by V. Hnizdo and G. Vaman:
the Poisson equation relating the Lorenz and Coulomb gauges, the time derivative of the
Lorenz-gauge scalar potential of a uniformly moving point charge, the classical and
distributional Poisson equations satisfied by the Coulomb-gauge transformation function `χ_C`,
the hyperbolic identity connecting `χ_C` to Hnizdo (2004), and the vanishing of the apparent
extra distributional term for a charge set suddenly into uniform motion.

## Main declarations

* `lorentzGamma_pos`, `one_sub_lorentzGamma_sq`, `lorentzGamma_sq_sub_one`: positivity and
  algebraic identities for `γ = 1 / √(1 - (v / c)²)`.
* `spatialDiv`, `spatialDiv_add_gradient`, `coulombGauge_iff_poisson`: spatial divergence on
  `Euclid3` and equivalence of the Coulomb-gauge condition `∇ · A_C = 0` with `Δ χ = (1/c) ∂_t Φ_L`.
* `hasDerivAt_lorenzScalarPotential_time`, `one_div_c_mul_deriv_lorenzScalarPotential_time`,
  `lorenzGauge_movingCharge`: time derivative `(1/c) ∂_t Φ_L` and Lorenz-gauge verification for a
  uniformly moving point charge.
* `laplacian_coulombGaugeFunction`, `spatialDiv_coulombVectorPotential`,
  `distLaplacian_coulombGaugeFunction`: classical and distributional Poisson equations for `χ_C`
  and vanishing of `∇ · A_C` away from the `z`-axis.
* `arsinh_retarded_eq_arsinh_add_arsinh_beta_gamma`: Footnote 2 identity relating `χ_C` to the
  retarded-form potential.
* `suddenMotionExtraDist_eq_zero`: vanishing of the extra line-delta distribution in Section 4.

## Source correspondence

* `DistributionalLaplacians.tex`: Section 3, Eqs. `(20)`–`(27)` and
  Footnote 2, and Section 4, Eq. `(28)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions Real

/-! ### Relativistic Lorentz factor identities -/

private lemma one_sub_beta_sq_pos {v c : ℝ} (hc : 0 < c) (hv : |v| < c) :
    0 < 1 - (v / c) ^ 2 := by
  have hvc : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  nlinarith [sq_abs (v / c), abs_nonneg (v / c)]

private lemma lorentzGamma_sq {v c : ℝ} (hc : 0 < c) (hv : |v| < c) :
    lorentzGamma v c ^ 2 = (1 - (v / c) ^ 2)⁻¹ := by
  rw [lorentzGamma_def, inv_pow, Real.sq_sqrt (one_sub_beta_sq_pos hc hv).le]

/-- Positivity of the relativistic Lorentz factor `γ = 1 / √(1 - (v / c)²)` for `|v| < c`. -/
theorem lorentzGamma_pos {v c : ℝ} (hc : 0 < c) (hv : |v| < c) : 0 < lorentzGamma v c := by
  rw [lorentzGamma_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_beta_sq_pos hc hv))

/-- Identity `1 - γ² = -(v / c)² γ²` for the relativistic Lorentz factor `γ`. -/
theorem one_sub_lorentzGamma_sq {v c : ℝ} (hc : 0 < c) (hv : |v| < c) :
    1 - lorentzGamma v c ^ 2 = -(v / c) ^ 2 * lorentzGamma v c ^ 2 := by
  have hne : 1 - (v / c) ^ 2 ≠ 0 := (one_sub_beta_sq_pos hc hv).ne'
  have hcv : c ^ 2 - v ^ 2 ≠ 0 := by nlinarith [sq_abs v, abs_nonneg v]
  rw [lorentzGamma_sq hc hv]
  field_simp [hne, hcv]
  ring

/-- Identity `γ² - 1 = (v / c)² γ²` for the relativistic Lorentz factor `γ`. -/
theorem lorentzGamma_sq_sub_one {v c : ℝ} (hc : 0 < c) (hv : |v| < c) :
    lorentzGamma v c ^ 2 - 1 = (v / c) ^ 2 * lorentzGamma v c ^ 2 := by
  linarith [one_sub_lorentzGamma_sq hc hv]

/-! ### Spatial divergence, Lorenz gauge, and Coulomb gauge Poisson equation (Eqs. 20–21) -/

/-- Spatial divergence `∇ · A` on `Euclid3` in Cartesian coordinates. -/
def spatialDiv (A : Euclid3 → Euclid3) (r : Euclid3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ A y i) r (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Defining formula for `spatialDiv`. -/
lemma spatialDiv_def (A : Euclid3 → Euclid3) (r : Euclid3) :
    spatialDiv A r =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ A y i) r (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [spatialDiv]

private def coordProjVec (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i

private lemma gradient_euclid3_apply (χ : Euclid3 → ℝ) (y : Euclid3) (i : Fin 3) :
    (gradient χ y) i = fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  calc (gradient χ y) i
      = ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, gradient χ y⟫_ℝ :=
          (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) (gradient χ y) i).symm
    _ = ⟪gradient χ y, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ :=
          real_inner_comm _ _
    _ = fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
          InnerProductSpace.toDual_symm_apply

/-- Divergence of a gradient-shifted vector potential: `∇ · (A + ∇χ) = ∇ · A + Δχ`. -/
theorem spatialDiv_add_gradient {A : Euclid3 → Euclid3} {χ : Euclid3 → ℝ} {r : Euclid3}
    (hA : DifferentiableAt ℝ A r) (hχ : ContDiffAt ℝ 2 χ r) :
    spatialDiv (fun y ↦ A y + gradient χ y) r = spatialDiv A r + Δ χ r := by
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ χ) r :=
    (hχ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (gradient χ) r :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.differentiableAt.comp r hf'_diff
  rw [spatialDiv_def, spatialDiv_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf'_diff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAi : DifferentiableAt ℝ (fun y ↦ A y i) r :=
    (coordProjVec i).differentiableAt.comp r hA
  have hgi : DifferentiableAt ℝ (fun y ↦ gradient χ y i) r :=
    (coordProjVec i).differentiableAt.comp r hgrad_diff
  have hfun : (fun y ↦ (A y + gradient χ y) i) =
      (fun y ↦ A y i) + (fun y ↦ gradient χ y i) := by
    ext y
    simp
  rw [hfun, fderiv_add hAi hgi, add_apply]
  congr 1
  have hgrad_eq : (fun y ↦ gradient χ y i) =
      fun y ↦ fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    ext y
    exact gradient_euclid3_apply χ y i
  rw [hgrad_eq]

/-- Under the Lorenz gauge condition `(1/c) Φ_t + ∇ · A_L = 0`, the transformed potential
`A_C = A_L + ∇χ` satisfies the Coulomb gauge condition `∇ · A_C = 0` if and only if
`Δχ = (1/c) Φ_t` (Eqs. `(20)`–`(21)`). -/
theorem coulombGauge_iff_poisson {c Φ_t : ℝ} {A_L : Euclid3 → Euclid3} {χ : Euclid3 → ℝ}
    {r : Euclid3} (hc : c ≠ 0) (hA : DifferentiableAt ℝ A_L r) (hχ : ContDiffAt ℝ 2 χ r)
    (hLorenz : (1 / c) * Φ_t + spatialDiv A_L r = 0) :
    spatialDiv (fun y ↦ A_L y + gradient χ y) r = 0 ↔ Δ χ r = (1 / c) * Φ_t := by
  have _ := hc
  rw [spatialDiv_add_gradient hA hχ]
  constructor <;> intro h <;> linarith

/-! ### Lorenz-gauge potentials of a uniformly moving point charge (Eqs. 22–23) -/

private lemma movingChargeRad_pos {v c t : ℝ} (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    0 < cylRadius r ^ 2 / lorentzGamma v c ^ 2 + (r 2 - v * t) ^ 2 := by
  have hγ : 0 < lorentzGamma v c := lorentzGamma_pos hc hv
  rcases hr with hs | hz
  · have h1 : 0 < cylRadius r ^ 2 / lorentzGamma v c ^ 2 :=
      div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hγ)
    have h2 : 0 ≤ (r 2 - v * t) ^ 2 := sq_nonneg _
    linarith
  · have h1 : 0 ≤ cylRadius r ^ 2 / lorentzGamma v c ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : 0 < (r 2 - v * t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
    linarith

private lemma movingChargeDenom_eq {v c t : ℝ} (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2) =
      lorentzGamma v c ^ 3 *
        (Real.sqrt (cylRadius r ^ 2 / lorentzGamma v c ^ 2 + (r 2 - v * t) ^ 2)) ^ 3 := by
  set γ := lorentzGamma v c
  set g := cylRadius r ^ 2 / γ ^ 2 + (r 2 - v * t) ^ 2
  have hγ : 0 < γ := lorentzGamma_pos hc hv
  have hg : 0 < g := movingChargeRad_pos hc hv hr
  have hquad : cylRadius r ^ 2 + γ ^ 2 * (r 2 - v * t) ^ 2 = γ ^ 2 * g := by
    dsimp [g]
    field_simp [hγ.ne']
  have hpow : ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
  rw [hquad, hpow, Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le, mul_pow]

/-- Time derivative of the Lorenz-gauge scalar potential `Φ_L(r, t)` of a point charge moving
uniformly along the `z`-axis, away from the charge location `(0, 0, v t)` (Eq. `(23)`). -/
theorem hasDerivAt_lorenzScalarPotential_time (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    HasDerivAt (fun τ ↦ lorenzScalarPotential q v c τ r)
      (c * (q * (v / c) * lorentzGamma v c ^ 3 * (r 2 - v * t) /
        (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2))) t := by
  set γ := lorentzGamma v c
  let g : ℝ → ℝ := fun τ ↦ cylRadius r ^ 2 / γ ^ 2 + (r 2 - v * τ) ^ 2
  have hg_pos : 0 < g t := movingChargeRad_pos hc hv hr
  have hg_deriv : HasDerivAt g (-2 * v * (r 2 - v * t)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ r 2 - v * τ) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub (r 2)
    have hsq : HasDerivAt (fun τ : ℝ ↦ (r 2 - v * τ) ^ 2)
        (2 * (r 2 - v * t) ^ 1 * (-v)) t := hlin.pow 2
    convert hsq.const_add (cylRadius r ^ 2 / γ ^ 2) using 1
    ring
  have hsqrt_deriv : HasDerivAt (fun τ ↦ Real.sqrt (g τ))
      ((-2 * v * (r 2 - v * t)) / (2 * Real.sqrt (g t))) t :=
    hg_deriv.sqrt hg_pos.ne'
  have hquot_deriv := (hasDerivAt_const t q).div hsqrt_deriv (Real.sqrt_pos.mpr hg_pos).ne'
  have hfun : (fun τ ↦ lorenzScalarPotential q v c τ r) = fun τ ↦ q / Real.sqrt (g τ) :=
    funext fun τ ↦ lorenzScalarPotential_def q v c τ r
  rw [hfun]
  convert hquot_deriv using 1
  rw [movingChargeDenom_eq hc hv hr]
  have hγ : 0 < γ := lorentzGamma_pos hc hv
  have hγ0 : lorentzGamma v c ≠ 0 := hγ.ne'
  have hsq : Real.sqrt (g t) ^ 2 = g t := Real.sq_sqrt hg_pos.le
  have hsqrt_ne : Real.sqrt (g t) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hpow3 : Real.sqrt (g t) ^ 3 = g t * Real.sqrt (g t) := by
    calc Real.sqrt (g t) ^ 3 = Real.sqrt (g t) ^ 2 * Real.sqrt (g t) := by ring
      _ = g t * Real.sqrt (g t) := by rw [hsq]
  dsimp [γ]
  rw [hpow3]
  field_simp [hc.ne', hγ0, hsqrt_ne]
  rw [hsq]
  ring

/-- Divided time derivative `(1/c) ∂_t Φ_L(r, t)` away from the moving charge `(0, 0, v t)`
(Eq. `(23)`). -/
theorem one_div_c_mul_deriv_lorenzScalarPotential_time (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    (1 / c) * deriv (fun τ ↦ lorenzScalarPotential q v c τ r) t =
      q * (v / c) * lorentzGamma v c ^ 3 * (r 2 - v * t) /
        (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [(hasDerivAt_lorenzScalarPotential_time q v c t hc hv hr).deriv]
  field_simp [hc.ne']

private lemma differentiableAt_lorenzScalarPotential_space (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    DifferentiableAt ℝ (lorenzScalarPotential q v c t) r := by
  set γ := lorentzGamma v c
  let g : Euclid3 → ℝ := fun y ↦ cylRadius y ^ 2 / γ ^ 2 + (y 2 - v * t) ^ 2
  have hg_pos : 0 < g r := movingChargeRad_pos hc hv hr
  have hg_eq : g = fun y : Euclid3 ↦ (y 0 ^ 2 + y 1 ^ 2) * (γ ^ 2)⁻¹ + (y 2 - v * t) ^ 2 := by
    ext y
    dsimp [g]
    rw [cylRadius_sq, div_eq_mul_inv]
  have hg_diff : DifferentiableAt ℝ g r := by
    have hc0 : DifferentiableAt ℝ (fun y : Euclid3 ↦ y 0) r := (coordProjVec 0).differentiableAt
    have hc1 : DifferentiableAt ℝ (fun y : Euclid3 ↦ y 1) r := (coordProjVec 1).differentiableAt
    have hc2 : DifferentiableAt ℝ (fun y : Euclid3 ↦ y 2) r := (coordProjVec 2).differentiableAt
    rw [hg_eq]
    exact (((hc0.pow 2).add (hc1.pow 2)).mul_const (γ ^ 2)⁻¹).add ((hc2.sub_const (v * t)).pow 2)
  have hdenom : DifferentiableAt ℝ (fun y : Euclid3 ↦ Real.sqrt (g y)) r :=
    hg_diff.sqrt hg_pos.ne'
  have hfun : lorenzScalarPotential q v c t = fun y ↦ q * (Real.sqrt (g y))⁻¹ := by
    ext y
    rw [lorenzScalarPotential_def, div_eq_mul_inv]
  rw [hfun]
  exact (hdenom.inv (Real.sqrt_pos.mpr hg_pos).ne').const_mul q

private lemma differentiableAt_lorenzVectorPotential_space (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    DifferentiableAt ℝ (lorenzVectorPotential q v c t) r := by
  have hlin : lorenzVectorPotential q v c t =
      fun y ↦ ((v / c) * lorenzScalarPotential q v c t y) • cylPoint 0 0 1 := by
    ext y i
    fin_cases i <;> simp [lorenzVectorPotential_def]
  rw [hlin]
  exact ((differentiableAt_lorenzScalarPotential_space q v c t hc hv hr).const_mul _).smul_const _

/-- Verification of the Lorenz gauge condition `(1/c) ∂_t Φ_L + ∇ · A_L = 0` for a uniformly
moving point charge away from `(0, 0, v t)`. -/
theorem lorenzGauge_movingCharge (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    {r : Euclid3} (hr : 0 < cylRadius r ∨ r 2 ≠ v * t) :
    (1 / c) * deriv (fun τ ↦ lorenzScalarPotential q v c τ r) t +
      spatialDiv (lorenzVectorPotential q v c t) r = 0 := by
  rw [one_div_c_mul_deriv_lorenzScalarPotential_time q v c t hc hv hr,
    spatialDiv_def, Fin.sum_univ_three]
  have h0 : (fun y ↦ lorenzVectorPotential q v c t y 0) = fun _ ↦ 0 := by
    ext y; simp [lorenzVectorPotential_def]
  have h1 : (fun y ↦ lorenzVectorPotential q v c t y 1) = fun _ ↦ 0 := by
    ext y; simp [lorenzVectorPotential_def]
  have h2 : (fun y ↦ lorenzVectorPotential q v c t y 2) =
      fun y ↦ (v / c) * lorenzScalarPotential q v c t y := by
    ext y; simp [lorenzVectorPotential_def]
  rw [h0, h1, h2, fderiv_const_apply]
  simp only [zero_apply, zero_add, EuclideanSpace.basisFun_apply]
  set γ := lorentzGamma v c
  let g : Euclid3 → ℝ := fun y ↦ cylRadius y ^ 2 / γ ^ 2 + (y 2 - v * t) ^ 2
  have hg_pos : 0 < g r := movingChargeRad_pos hc hv hr
  have hg_fderiv : HasFDerivAt g
      (((2 * r 0 / γ ^ 2) • coordProjVec 0 + (2 * r 1 / γ ^ 2) • coordProjVec 1) +
        (2 * (r 2 - v * t)) • coordProjVec 2) r := by
    have h0' : HasFDerivAt (fun y : Euclid3 ↦ y 0 ^ 2) ((2 * r 0) • coordProjVec 0) r := by
      refine ((coordProjVec 0).hasFDerivAt.pow 2).congr_fderiv ?_
      ext w
      simp [coordProjVec, mul_assoc]
    have h1' : HasFDerivAt (fun y : Euclid3 ↦ y 1 ^ 2) ((2 * r 1) • coordProjVec 1) r := by
      refine ((coordProjVec 1).hasFDerivAt.pow 2).congr_fderiv ?_
      ext w
      simp [coordProjVec, mul_assoc]
    have h2' : HasFDerivAt (fun y : Euclid3 ↦ (y 2 - v * t) ^ 2)
        ((2 * (r 2 - v * t)) • coordProjVec 2) r := by
      refine (((coordProjVec 2).hasFDerivAt.sub_const (v * t)).pow 2).congr_fderiv ?_
      ext w
      simp [coordProjVec, mul_assoc]
    have hdiv : HasFDerivAt (fun y : Euclid3 ↦ cylRadius y ^ 2 / γ ^ 2)
        ((2 * r 0 / γ ^ 2) • coordProjVec 0 + (2 * r 1 / γ ^ 2) • coordProjVec 1) r := by
      have hcyl : (fun y : Euclid3 ↦ cylRadius y ^ 2 / γ ^ 2) =
          fun y : Euclid3 ↦ (y 0 ^ 2 + y 1 ^ 2) * (γ ^ 2)⁻¹ := by
        ext y
        rw [cylRadius_sq, div_eq_mul_inv]
      rw [hcyl]
      refine ((h0'.add h1').mul_const (γ ^ 2)⁻¹).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    exact hdiv.add h2'
  have hPhi_fderiv : HasFDerivAt (fun y ↦ (v / c) * lorenzScalarPotential q v c t y)
      (((v / c) * (-q / (2 * Real.sqrt (g r) ^ 3))) •
        (((2 * r 0 / γ ^ 2) • coordProjVec 0 + (2 * r 1 / γ ^ 2) • coordProjVec 1) +
          (2 * (r 2 - v * t)) • coordProjVec 2)) r := by
    have hsqrt := hg_fderiv.sqrt hg_pos.ne'
    have hinv : HasFDerivAt (fun y ↦ (Real.sqrt (g y))⁻¹)
        ((-(Real.sqrt (g r) ^ 2)⁻¹) •
          ((1 / (2 * Real.sqrt (g r))) •
            (((2 * r 0 / γ ^ 2) • coordProjVec 0 + (2 * r 1 / γ ^ 2) • coordProjVec 1) +
              (2 * (r 2 - v * t)) • coordProjVec 2))) r := by
      refine ((hasFDerivAt_inv (Real.sqrt_pos.mpr hg_pos).ne').comp r hsqrt).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      ring
    have hfun : (fun y ↦ (v / c) * lorenzScalarPotential q v c t y) =
        fun y ↦ (v / c) * (q * (Real.sqrt (g y))⁻¹) := by
      ext y
      rw [lorenzScalarPotential_def, div_eq_mul_inv]
      rfl
    rw [hfun]
    refine ((hinv.const_mul q).const_mul (v / c)).congr_fderiv ?_
    ext w
    have hsq : Real.sqrt (g r) ^ 2 = g r := Real.sq_sqrt hg_pos.le
    have hsqrt_ne : Real.sqrt (g r) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
    have hpow3 : Real.sqrt (g r) ^ 3 = g r * Real.sqrt (g r) := by
      calc Real.sqrt (g r) ^ 3 = Real.sqrt (g r) ^ 2 * Real.sqrt (g r) := by ring
        _ = g r * Real.sqrt (g r) := by rw [hsq]
    rw [hpow3]
    simp only [smul_apply, add_apply, smul_eq_mul]
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  rw [hPhi_fderiv.fderiv, movingChargeDenom_eq hc hv hr]
  simp only [smul_apply, add_apply, coordProjVec, PiLp.proj_apply, smul_eq_mul]
  have hs0 : (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 2 (1 : ℝ)) 0 = 0 :=
    Pi.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 0) (1 : ℝ)
  have hs1 : (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 2 (1 : ℝ)) 1 = 0 :=
    Pi.single_eq_of_ne' (by decide : (2 : Fin 3) ≠ 1) (1 : ℝ)
  have hs2 : (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 2 (1 : ℝ)) 2 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3) (1 : ℝ)
  have hγ : 0 < γ := lorentzGamma_pos hc hv
  have hγ0 : lorentzGamma v c ≠ 0 := hγ.ne'
  have hsq : Real.sqrt (g r) ^ 2 = g r := Real.sq_sqrt hg_pos.le
  have hsqrt_ne : Real.sqrt (g r) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hpow3 : Real.sqrt (g r) ^ 3 = g r * Real.sqrt (g r) := by
    calc Real.sqrt (g r) ^ 3 = Real.sqrt (g r) ^ 2 * Real.sqrt (g r) := by ring
      _ = g r * Real.sqrt (g r) := by rw [hsq]
  dsimp [γ]
  rw [hpow3]
  field_simp [hc.ne', hγ0, hsqrt_ne]
  rw [hs0, hs1, hs2]
  ring

/-! ### Classical and distributional Poisson equations for `χ_C` (Eqs. 26–27) -/

private lemma contDiffAt_coulombGaugeFunction {q v c t : ℝ} {r : Euclid3}
    (hs : 0 < cylRadius r) :
    ContDiffAt ℝ 2 (coulombGaugeFunction q v c t) r := by
  have hopen : IsOpen {y : Euclid3 | 0 < cylRadius y} := by
    have hcont : Continuous cylRadius := by
      rw [show cylRadius = fun y : Euclid3 ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) from
        funext cylRadius_def]
      exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
    exact isOpen_lt continuous_const hcont
  have h1 : ContDiffAt ℝ 2 (arsinhCyl 1 (v * t)) r :=
    (contDiffOn_arsinhCyl 1 (v * t)).contDiffAt (hopen.mem_nhds hs)
  have h2 : ContDiffAt ℝ 2 (arsinhCyl (lorentzGamma v c) (v * t)) r :=
    (contDiffOn_arsinhCyl (lorentzGamma v c) (v * t)).contDiffAt (hopen.mem_nhds hs)
  have hfun : coulombGaugeFunction q v c t =
      fun y ↦ (q / (v / c)) * (arsinhCyl 1 (v * t) y - arsinhCyl (lorentzGamma v c) (v * t) y) :=
    funext (coulombGaugeFunction_def q v c t)
  rw [hfun]
  exact contDiffAt_const.mul (h1.sub h2)

/-- Classical Poisson equation `Δ χ_C(r, t) = q β γ³ (z - vt) / [s² + γ²(z - vt)²]^{3/2}`
away from the `z`-axis (`s > 0`) (Eqs. `(21)`, `(23)`, `(26)`). -/
theorem laplacian_coulombGaugeFunction {q v c t : ℝ} (hc : 0 < c) (hv : |v| < c)
    (hv0 : v ≠ 0) {r : Euclid3} (hs : 0 < cylRadius r) :
    Δ (coulombGaugeFunction q v c t) r =
      q * (v / c) * lorentzGamma v c ^ 3 * (r 2 - v * t) /
        (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2) := by
  have hopen : IsOpen {y : Euclid3 | 0 < cylRadius y} := by
    have hcont : Continuous cylRadius := by
      rw [show cylRadius = fun y : Euclid3 ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) from
        funext cylRadius_def]
      exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
    exact isOpen_lt continuous_const hcont
  have h1 : ContDiffAt ℝ 2 (arsinhCyl 1 (v * t)) r :=
    (contDiffOn_arsinhCyl 1 (v * t)).contDiffAt (hopen.mem_nhds hs)
  have h2 : ContDiffAt ℝ 2 (arsinhCyl (lorentzGamma v c) (v * t)) r :=
    (contDiffOn_arsinhCyl (lorentzGamma v c) (v * t)).contDiffAt (hopen.mem_nhds hs)
  have hf1_diff : DifferentiableAt ℝ (fderiv ℝ (arsinhCyl 1 (v * t))) r :=
    (h1.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hf2_diff : DifferentiableAt ℝ (fderiv ℝ (arsinhCyl (lorentzGamma v c) (v * t))) r :=
    (h2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hf_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun y ↦ (q / (v / c)) *
        (arsinhCyl 1 (v * t) y - arsinhCyl (lorentzGamma v c) (v * t) y))) r :=
    ((contDiffAt_const.mul (h1.sub h2)).fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : coulombGaugeFunction q v c t =
      fun y ↦ (q / (v / c)) *
        (arsinhCyl 1 (v * t) y - arsinhCyl (lorentzGamma v c) (v * t) y) :=
    funext (coulombGaugeFunction_def q v c t)
  rw [hfun,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf_diff]
  have hlin : ∑ i : Fin 3,
      fderiv ℝ (fun y ↦
        fderiv ℝ (fun z ↦ (q / (v / c)) *
          (arsinhCyl 1 (v * t) z - arsinhCyl (lorentzGamma v c) (v * t) z)) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) r (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (q / (v / c)) *
        ((∑ i : Fin 3,
            fderiv ℝ (fun y ↦ fderiv ℝ (arsinhCyl 1 (v * t)) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) r (EuclideanSpace.basisFun (Fin 3) ℝ i)) -
          (∑ i : Fin 3,
            fderiv ℝ (fun y ↦ fderiv ℝ (arsinhCyl (lorentzGamma v c) (v * t)) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) r (EuclideanSpace.basisFun (Fin 3) ℝ i))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (fun y ↦
        fderiv ℝ (fun z ↦ (q / (v / c)) *
          (arsinhCyl 1 (v * t) z - arsinhCyl (lorentzGamma v c) (v * t) z)) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) =ᶠ[𝓝 r]
        fun y ↦ (q / (v / c)) *
          (fderiv ℝ (arsinhCyl 1 (v * t)) y (EuclideanSpace.basisFun (Fin 3) ℝ i) -
            fderiv ℝ (arsinhCyl (lorentzGamma v c) (v * t)) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
      filter_upwards [(h1.eventually (by norm_num)).and (h2.eventually (by norm_num))] with y hy
      have hy1 : DifferentiableAt ℝ (arsinhCyl 1 (v * t)) y := hy.1.differentiableAt (by norm_num)
      have hy2 : DifferentiableAt ℝ (arsinhCyl (lorentzGamma v c) (v * t)) y :=
        hy.2.differentiableAt (by norm_num)
      change fderiv ℝ ((q / (v / c)) •
          (arsinhCyl 1 (v * t) - arsinhCyl (lorentzGamma v c) (v * t))) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
      rw [fderiv_const_smul (hy1.sub hy2), fderiv_sub hy1 hy2]
      simp [smul_eq_mul]
    have hg1 : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (arsinhCyl 1 (v * t)) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) r :=
      hf1_diff.clm_apply (differentiableAt_const _)
    have hg2 : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (arsinhCyl (lorentzGamma v c) (v * t)) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) r :=
      hf2_diff.clm_apply (differentiableAt_const _)
    rw [hinner.fderiv_eq]
    change fderiv ℝ ((q / (v / c)) •
        ((fun y ↦ fderiv ℝ (arsinhCyl 1 (v * t)) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) -
          (fun y ↦ fderiv ℝ (arsinhCyl (lorentzGamma v c) (v * t)) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i)))) r (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
    rw [fderiv_const_smul (hg1.sub hg2), fderiv_sub hg1 hg2]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hlin,
    ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf1_diff,
    ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf2_diff,
    laplacian_arsinhCyl 1 (v * t) hs,
    laplacian_arsinhCyl (lorentzGamma v c) (v * t) hs,
    arsinhCylSource_def, arsinhCylSource_def]
  simp only [one_pow, sub_self, mul_zero, zero_mul, zero_div, zero_sub]
  rw [one_sub_lorentzGamma_sq hc hv]
  have hbeta : v / c ≠ 0 := div_ne_zero hv0 hc.ne'
  field_simp [hbeta]

/-- Vanishing of the spatial divergence `∇ · A_C = 0` of the Coulomb-gauge vector potential
away from the `z`-axis (`s > 0`). -/
theorem spatialDiv_coulombVectorPotential {q v c t : ℝ} (hc : 0 < c) (hv : |v| < c)
    (hv0 : v ≠ 0) {r : Euclid3} (hs : 0 < cylRadius r) :
    spatialDiv (coulombVectorPotential q v c t) r = 0 := by
  have hfun : coulombVectorPotential q v c t =
      fun y ↦ lorenzVectorPotential q v c t y + gradient (coulombGaugeFunction q v c t) y :=
    funext (coulombVectorPotential_def q v c t)
  rw [hfun,
    coulombGauge_iff_poisson hc.ne'
      (differentiableAt_lorenzVectorPotential_space q v c t hc hv (Or.inl hs))
      (contDiffAt_coulombGaugeFunction hs)
      (lorenzGauge_movingCharge q v c t hc hv (Or.inl hs)),
    laplacian_coulombGaugeFunction hc hv hv0 hs,
    one_div_c_mul_deriv_lorenzScalarPotential_time q v c t hc hv (Or.inl hs)]

/-- `coulombGaugeFunction q v c t` is locally Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_coulombGaugeFunction (q v c t : ℝ) :
    LocallyIntegrable (coulombGaugeFunction q v c t) volume := by
  have hfun : coulombGaugeFunction q v c t =
      fun r ↦ (q / (v / c)) * (arsinhCyl 1 (v * t) r - arsinhCyl (lorentzGamma v c) (v * t) r) :=
    funext (coulombGaugeFunction_def q v c t)
  rw [hfun]
  exact LocallyIntegrable.smul
    ((locallyIntegrable_arsinhCyl 1 (v * t)).sub
      (locallyIntegrable_arsinhCyl (lorentzGamma v c) (v * t))) (q / (v / c))

/-- The right-hand side `(1/c) ∂_t Φ_L` of the Coulomb-gauge Poisson equation is locally
Lebesgue integrable on `Euclid3`. -/
theorem locallyIntegrable_lorenzTimeDerivSource (q v c t : ℝ) (hc : 0 < c) (hv : |v| < c)
    (hv0 : v ≠ 0) :
    LocallyIntegrable
      (fun r : Euclid3 ↦ q * (v / c) * lorentzGamma v c ^ 3 * (r 2 - v * t) /
        (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2))
      volume := by
  have hbeta : v / c ≠ 0 := div_ne_zero hv0 hc.ne'
  refine (LocallyIntegrable.smul
    (locallyIntegrable_arsinhCylSource (lorentzGamma v c) (v * t))
    (-(q / (v / c)))).congr (Filter.Eventually.of_forall fun r ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, arsinhCylSource_def]
  rw [one_sub_lorentzGamma_sq hc hv]
  field_simp [hbeta]

/-- Distributional Poisson equation
`Δ̄ χ_C(r, t) = q β γ³ (z - vt) / [s² + γ²(z - vt)²]^{3/2}` on `𝓓'(⊤, ℝ)`, where the two
line-delta contributions `-sgn(z - vt) δ(s)/s` and `+sgn(γ(z - vt)) δ(s)/s` cancel identically
because `γ > 0` (Eq. `(27)`). -/
theorem distLaplacian_coulombGaugeFunction {q v c t : ℝ} (hc : 0 < c) (hv : |v| < c)
    (hv0 : v ≠ 0) :
    distLaplacian
        (Distribution.ofFun (⊤ : Opens Euclid3) (coulombGaugeFunction q v c t) volume ⊤) =
      Distribution.ofFun (⊤ : Opens Euclid3)
        (fun r : Euclid3 ↦ q * (v / c) * lorentzGamma v c ^ 3 * (r 2 - v * t) /
          (cylRadius r ^ 2 + lorentzGamma v c ^ 2 * (r 2 - v * t) ^ 2) ^ ((3 : ℝ) / 2))
        volume ⊤ := by
  have hfun : coulombGaugeFunction q v c t =
      (q / (v / c)) • (arsinhCyl 1 (v * t) + -arsinhCyl (lorentzGamma v c) (v * t)) := by
    ext r
    simp [coulombGaugeFunction_def, sub_eq_add_neg]
  rw [hfun,
    Distribution.ofFun_smul (q / (v / c))
      (f := arsinhCyl 1 (v * t) + -arsinhCyl (lorentzGamma v c) (v * t)),
    Distribution.ofFun_add ((locallyIntegrable_arsinhCyl 1 (v * t)).locallyIntegrableOn _)
      ((locallyIntegrable_arsinhCyl (lorentzGamma v c) (v * t)).neg.locallyIntegrableOn _),
    Distribution.ofFun_neg,
    map_smul, map_add, map_neg,
    distLaplacian_arsinhCyl 1 (v * t),
    distLaplacian_arsinhCyl (lorentzGamma v c) (v * t)]
  have hs0 : arsinhCylSource 1 (v * t) = 0 := by
    ext r
    simp [arsinhCylSource_def]
  have hsign1 : (fun z : ℝ ↦ Real.sign ((1 : ℝ) * (z - v * t))) =
      fun z : ℝ ↦ Real.sign (z - v * t) := by
    ext z
    simp
  have hγ : 0 < lorentzGamma v c := lorentzGamma_pos hc hv
  have hsignγ : (fun z : ℝ ↦ Real.sign (lorentzGamma v c * (z - v * t))) =
      fun z : ℝ ↦ Real.sign (z - v * t) := by
    ext z
    rcases lt_trichotomy (z - v * t) 0 with hz | hz | hz
    · rw [Real.sign_of_neg hz, Real.sign_of_neg (mul_neg_of_pos_of_neg hγ hz)]
    · rw [hz, mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos hz, Real.sign_of_pos (mul_pos hγ hz)]
  rw [hs0, hsign1, hsignγ, Distribution.ofFun_zero, zero_sub, neg_sub, sub_eq_add_neg,
    neg_add_cancel_left, ← Distribution.ofFun_neg, ← Distribution.ofFun_smul]
  congr 1
  ext r
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, arsinhCylSource_def]
  rw [one_sub_lorentzGamma_sq hc hv]
  have hbeta : v / c ≠ 0 := div_ne_zero hv0 hc.ne'
  field_simp [hbeta]

/-- Cylindrical Bessel inverse-Laplacian evaluation of the Lorenz-gauge source
`β² γ³ (z - v t) / [s² + γ² (z - v t)²]^{3/2}` (Eq. `(25)`). -/
theorem besselInvLaplacian_lorenzSource {v c t s z : ℝ}
    (hc : 0 < c) (hv : |v| < c) (hv0 : v ≠ 0) (hs : 0 < s) (hz : z ≠ v * t) :
    -besselInvLaplacianNonDelta (lorentzGamma v c) (v * t) s z =
      Real.arsinh ((z - v * t) / s) - Real.arsinh (lorentzGamma v c * (z - v * t) / s) := by
  have hγ : 0 < lorentzGamma v c := lorentzGamma_pos hc hv
  have hγ1 : lorentzGamma v c ^ 2 ≠ 1 := by
    intro h1
    have hsq := lorentzGamma_sq_sub_one hc hv
    rw [h1, sub_self, mul_one] at hsq
    have hbeta : v / c ≠ 0 := div_ne_zero hv0 hc.ne'
    exact absurd hsq.symm (sq_pos_of_ne_zero hbeta).ne'
  rw [besselInvLaplacianNonDelta_eq hγ.ne' hγ1 hs hz, Real.sign_of_pos hγ, one_mul]
  ring

/-! ### Footnote 2 identity and Section 4 sudden-motion extra term (Eq. 28) -/

/-- Footnote 2 identity relating Eq. `(26)` to Hnizdo (2004) Eq. `(13)`:
`arsinh[(γ²(x - vt) + βγ √(s² + γ²(x - vt)²)) / s] = arsinh(γ(x - vt)/s) + arsinh(βγ)`. -/
theorem arsinh_retarded_eq_arsinh_add_arsinh_beta_gamma {v c s x t : ℝ}
    (hc : 0 < c) (hv : |v| < c) (hs : 0 < s) :
    Real.arsinh
        ((lorentzGamma v c ^ 2 * (x - v * t) +
          (v / c) * lorentzGamma v c *
            Real.sqrt (s ^ 2 + lorentzGamma v c ^ 2 * (x - v * t) ^ 2)) / s) =
      Real.arsinh (lorentzGamma v c * (x - v * t) / s) +
        Real.arsinh ((v / c) * lorentzGamma v c) := by
  apply Real.sinh_injective
  set γ := lorentzGamma v c
  set β := v / c
  set u := γ * (x - v * t) / s
  set w := β * γ
  have hγ : 0 < γ := lorentzGamma_pos hc hv
  rw [Real.sinh_arsinh, Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh,
    Real.cosh_arsinh, Real.cosh_arsinh]
  have hw_rad : 1 + w ^ 2 = γ ^ 2 := by
    have h1 := lorentzGamma_sq_sub_one hc hv
    dsimp [w, β, γ]
    linarith [show (v / c * lorentzGamma v c) ^ 2 = (v / c) ^ 2 * lorentzGamma v c ^ 2 by ring]
  have hw_sqrt : Real.sqrt (1 + w ^ 2) = γ := by
    rw [hw_rad, Real.sqrt_sq hγ.le]
  have hu_rad : 1 + u ^ 2 = (s ^ 2 + γ ^ 2 * (x - v * t) ^ 2) / s ^ 2 := by
    dsimp [u]
    field_simp [hs.ne']
  have hu_sqrt : Real.sqrt (1 + u ^ 2) = Real.sqrt (s ^ 2 + γ ^ 2 * (x - v * t) ^ 2) / s := by
    rw [hu_rad, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  rw [hw_sqrt, hu_sqrt]
  dsimp [u, w]
  field_simp [hs.ne']

/-- Vanishing of the apparent extra distributional term
`(q / β)[sgn(x) - sgn(x - vt)] (δ(s)/s) Θ(r - ct)` on the axis `s = 0` (`r = |x|`) for
`0 < v < c` and `t > 0` (Section 4, Eq. `(28)`). -/
theorem suddenMotionExtraDist_eq_zero {q v c t : ℝ} (hv0 : 0 < v) (hvc : v < c) (ht : 0 < t) :
    suddenMotionExtraDist q v c t = 0 := by
  rw [suddenMotionExtraDist_def]
  have hzero : (fun x : ℝ ↦
      (q / (v / c)) * (Real.sign x - Real.sign (x - v * t)) * heaviside (|x| - c * t)) = 0 := by
    ext x
    simp only [Pi.zero_apply]
    have hvt : 0 < v * t := mul_pos hv0 ht
    by_cases hx0 : x < 0
    · have hxm : x - v * t < 0 := by linarith
      rw [Real.sign_of_neg hx0, Real.sign_of_neg hxm, sub_self, mul_zero, zero_mul]
    · push Not at hx0
      by_cases hxvt : v * t < x
      · have hxp : 0 < x := lt_trans hvt hxvt
        have hxmp : 0 < x - v * t := sub_pos.mpr hxvt
        rw [Real.sign_of_pos hxp, Real.sign_of_pos hxmp, sub_self, mul_zero, zero_mul]
      · push Not at hxvt
        have hct : v * t < c * t := mul_lt_mul_of_pos_right hvc ht
        have habs : |x| - c * t < 0 := by
          rw [abs_of_nonneg hx0]
          linarith
        rw [heaviside_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr habs) h)),
          mul_zero]
  rw [hzero, cylAxisDelta_zero]

end Papers.arxiv_2509_00282

end
