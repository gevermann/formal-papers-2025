module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2503_19185.Collocation
public import Papers.arxiv_2503_19185.Defs
public import Papers.arxiv_2503_19185.EllipticBenchmarks

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Reentrant Corner Singularity and Nonlinear Space-Time PDEs (Sections 4.5–4.7)

This module formalizes the remaining three benchmark problems in Section 4 of the paper:

1. **Section 4.5 Reentrant corner Laplace problem (`collection_2D_problems_2.tex`)**:
   - Defines `excisedCornerDomain ε` (removing `[-ε, 1) × (-1, ε]` from `(-1, 1)²` to exclude the
     origin when `ε > 0`, and coinciding with `lShapeDomain` at `ε = 0`), `slitPlanarDomain`, and
     the planar singular solution `reentrantCornerSol(x, y) = r^{2/3} sin(2θ / 3)`.
   - Proves the exact polar representation `reentrantCornerSol_polar` for all `r > 0` and
     `θ ∈ (-π/2, 3π/2]`, vanishing along both reentrant edges `{x > 0, y = 0}` and
     `{x = 0, y < 0}` (`reentrantCornerSol_eq_zero_posX`, `reentrantCornerSol_eq_zero_negY`),
     exact harmonicity `Δ reentrantCornerSol p = 0` throughout `slitPlanarDomain` (and hence on both
     `lShapeDomain` and `excisedCornerDomain ε`, `reentrantCornerSol_isSolution_lShape` and
     `reentrantCornerSol_isSolution_excised`), and non-differentiability at the reentrant corner
     `¬ DifferentiableAt ℝ reentrantCornerSol 0` (`not_differentiableAt_reentrantCornerSol_zero`).
2. **Section 4.6 1D Burgers–Fisher nonlinear space-time PDE (`parabolic.tex`, lines 2–9)**:
   - Defines the nonlinear advection-diffusion-reaction operator `burgersFisherDiffOp`
     (`∂u/∂t + u ∂u/∂x - ∂²u/∂x² - u(1 - u)`), the space-time domain `[0, 5] × [0, 5]` with initial
     condition at `t = 0` and spatial Dirichlet conditions at `x = 0, 5` (no final-time condition at
     `t = 5`, `burgersFisherBvp`), and the traveling-wave solution
     `burgersFisherExactSol(x, t) = 1/2 + (1/2) tanh(5t/8 - x/4)`, proving
     `burgersFisherExactSol_isSolution`.
3. **Section 4.7 2D Nonlinear Diffusion 3D space-time PDE (`parabolic.tex`, lines 29–33)**:
   - Defines the 2D spatial Laplacian `spatialLaplacian2` and nonlinear diffusion operator
     `nonlinearDiffusionDiffOp u = ∂u/∂t - u Δ_{x,y} u` on `EuclideanSpace ℝ (Fin 3)`, the
     space-time domain `[0, 1]² × [0, 1/4]` (`nonlinearDiffusionBvp`, excluding final time
     `t = 1/4`), and the blow-up-type exact solution
     `nonlinearDiffusionExactSol(x, y, t) = ((x² + y² + 1)/4 + x y + x + y) / (1 - t)`, proving
     smoothness for `t < 1` (`contDiffOn_nonlinearDiffusionExactSol`) and exact PDE satisfaction
     `nonlinearDiffusionExactSol_isSolution`.

## Main declarations

- `Papers.arxiv_2503_19185.excisedCornerDomain`,
  `Papers.arxiv_2503_19185.slitPlanarDomain`,
  `Papers.arxiv_2503_19185.reentrantCornerSol`,
  `Papers.arxiv_2503_19185.reentrantCornerSol_polar`,
  `Papers.arxiv_2503_19185.reentrantCornerSol_eq_zero_posX`,
  `Papers.arxiv_2503_19185.reentrantCornerSol_eq_zero_negY`,
  `Papers.arxiv_2503_19185.laplacian_reentrantCornerSol_eq_zero`,
  `Papers.arxiv_2503_19185.reentrantCornerBvp`,
  `Papers.arxiv_2503_19185.reentrantCornerSol_isSolution_lShape`,
  `Papers.arxiv_2503_19185.reentrantCornerSol_isSolution_excised`,
  `Papers.arxiv_2503_19185.not_differentiableAt_reentrantCornerSol_zero`.
- `Papers.arxiv_2503_19185.burgersFisherDiffOp`,
  `Papers.arxiv_2503_19185.burgersFisherExactSol`,
  `Papers.arxiv_2503_19185.burgersFisherBvp`,
  `Papers.arxiv_2503_19185.contDiff_burgersFisherExactSol`,
  `Papers.arxiv_2503_19185.burgersFisherDiffOp_exactSol`,
  `Papers.arxiv_2503_19185.burgersFisherExactSol_isSolution`.
- `Papers.arxiv_2503_19185.spatialLaplacian2`,
  `Papers.arxiv_2503_19185.nonlinearDiffusionDiffOp`,
  `Papers.arxiv_2503_19185.nonlinearDiffusionExactSol`,
  `Papers.arxiv_2503_19185.nonlinearDiffusionBvp`,
  `Papers.arxiv_2503_19185.contDiffOn_nonlinearDiffusionExactSol`,
  `Papers.arxiv_2503_19185.nonlinearDiffusionDiffOp_exactSol`,
  `Papers.arxiv_2503_19185.nonlinearDiffusionExactSol_isSolution`.

## Source correspondence

- `collection_2D_problems_2.tex`: `excisedCornerDomain`,
  `reentrantCornerSol`, `reentrantCornerSol_polar`, `laplacian_reentrantCornerSol_eq_zero`,
  `reentrantCornerSol_isSolution_lShape`, `reentrantCornerSol_isSolution_excised`,
  `not_differentiableAt_reentrantCornerSol_zero`.
- `parabolic.tex` (Section 4.6, 1D Burgers–Fisher): `burgersFisherDiffOp`,
  `burgersFisherExactSol`, `burgersFisherBvp`, `burgersFisherExactSol_isSolution`.
- `parabolic.tex` (Section 4.7, 2D Nonlinear Diffusion): `spatialLaplacian2`,
  `nonlinearDiffusionDiffOp`, `nonlinearDiffusionExactSol`, `nonlinearDiffusionBvp`,
  `nonlinearDiffusionExactSol_isSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Laplacian PaperLib
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2503_19185

/-! ### 1. Section 4.5 Reentrant Corner Laplace Problem (`collection_2D_problems_2.tex`) -/

section ReentrantCorner

/-- Excised planar domain `(-1, 1)² \ ([-ε, 1) × (-1, ε])` (`collection_2D_problems_2.tex`,
Section 4.5). For `ε > 0` the origin is excluded; for `ε = 0` this coincides with `lShapeDomain`.
-/
def excisedCornerDomain (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1 ∧ (p 0 < -ε ∨ ε < p 1)}

/-- Membership characterization for `excisedCornerDomain`. -/
@[simp, grind =]
theorem mem_excisedCornerDomain_iff (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ excisedCornerDomain ε ↔
      -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1 ∧ (p 0 < -ε ∨ ε < p 1) :=
  Iff.rfl

/-- Slit planar domain `ℝ² \ ({0} × (-∞, 0])` on which `r^{2/3} sin(2θ / 3)` is real-analytic and
harmonic. -/
def slitPlanarDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ≠ 0 ∨ 0 < p 1}

/-- Membership characterization for `slitPlanarDomain`. -/
@[simp, grind =]
theorem mem_slitPlanarDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ slitPlanarDomain ↔ p 0 ≠ 0 ∨ 0 < p 1 :=
  Iff.rfl

/-- `lShapeDomain` is contained in `slitPlanarDomain`. -/
theorem lShapeDomain_subset_slitPlanarDomain : lShapeDomain ⊆ slitPlanarDomain := by
  intro p hp
  rw [mem_lShapeDomain_iff] at hp
  rcases hp.2.2.2.2 with hlt | hgt
  · exact Or.inl hlt.ne
  · exact Or.inr hgt

/-- For every `ε ≥ 0`, `excisedCornerDomain ε` is contained in `slitPlanarDomain`. -/
theorem excisedCornerDomain_subset_slitPlanarDomain {ε : ℝ} (hε : 0 ≤ ε) :
    excisedCornerDomain ε ⊆ slitPlanarDomain := by
  intro p hp
  rw [mem_excisedCornerDomain_iff] at hp
  rcases hp.2.2.2.2 with hlt | hgt
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Standard real linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
private noncomputable def euclid2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    simp
  map_add' p q := by
    simp only [PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' c p := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
    ring

private noncomputable def reentrantCornerComplex (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 3)) * (-Complex.I * z) ^ ((2 : ℂ) / 3)

/-- Exact singular reentrant-corner solution (`collection_2D_problems_2.tex`, line 58):
`u(x, y) = r^{2/3} sin(2θ / 3)`, defined continuously across `ℝ²` via the principal branch of
`Im(e^{i π / 3} (-i (x + i y))^{2/3})`. -/
noncomputable def reentrantCornerSol (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.exp (Complex.I * (Real.pi / 3)) *
    (-Complex.I * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) ^ ((2 : ℂ) / 3)).im

/-- At the origin `(0, 0)`, `reentrantCornerSol 0 = 0`. -/
@[simp]
theorem reentrantCornerSol_zero : reentrantCornerSol 0 = 0 := by
  have hc : ((2 : ℂ) / 3) ≠ 0 := by norm_num
  simp [reentrantCornerSol, Complex.zero_cpow hc]

/-- **Polar coordinate formula for the reentrant corner solution**: for all `r > 0` and
`θ ∈ (-π/2, 3π/2]`, `reentrantCornerSol (r cos θ, r sin θ) = r^{2/3} sin(2θ / 3)`. -/
theorem reentrantCornerSol_polar {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ ≤ 3 * Real.pi / 2) :
    reentrantCornerSol (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      r ^ ((2 : ℝ) / 3) * Real.sin (2 / 3 * θ) := by
  let z : ℂ := ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I
  have hz_eq : z = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    dsimp [z]
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have hnegI : -Complex.I = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_neg,
      Complex.sin_neg]
    have hcos : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
      exact_mod_cast Real.cos_pi_div_two
    have hsin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
      exact_mod_cast Real.sin_pi_div_two
    rw [hcos, hsin]
    ring
  have hr_exp : (r : ℂ) = Complex.exp (Real.log r) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have hw_eq : -Complex.I * z =
      Complex.exp ((Real.log r : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hz_eq, hnegI, hr_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw_ne : -Complex.I * z ≠ 0 := by
    rw [hw_eq]
    exact Complex.exp_ne_zero _
  have him_lt : -Real.pi < ((Real.log r : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith
  have him_le : ((Real.log r : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith
  have hlog : Complex.log (-Complex.I * z) =
      (Real.log r : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hw_eq]
    exact Complex.log_exp him_lt him_le
  have hfull : Complex.exp (Complex.I * (Real.pi / 3)) * (-Complex.I * z) ^ ((2 : ℂ) / 3) =
      ((r ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
        (Complex.cos ((2 / 3 * θ : ℝ) : ℂ) + Complex.sin ((2 / 3 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, hlog, ← Complex.exp_add]
    have hexp_arg : Complex.I * (Real.pi / 3) +
        ((Real.log r : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ((2 : ℂ) / 3) =
        ((Real.log r * (2 / 3) : ℝ) : ℂ) + ((2 / 3 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr,
      Complex.exp_mul_I]
  have hsol_eq : reentrantCornerSol (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      (Complex.exp (Complex.I * (Real.pi / 3)) * (-Complex.I * z) ^ ((2 : ℂ) / 3)).im := by
    simp [reentrantCornerSol, z]
  rw [hsol_eq, hfull]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Along the positive `x`-axis (`θ = 0`), `reentrantCornerSol (x, 0) = 0`. -/
theorem reentrantCornerSol_eq_zero_posX {x : ℝ} (hx : 0 < x) :
    reentrantCornerSol (WithLp.toLp 2 ![x, 0]) = 0 := by
  have h := reentrantCornerSol_polar hx (θ := 0) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  simpa using h

/-- Along the negative `y`-axis (`θ = 3π / 2`), `reentrantCornerSol (0, y) = 0`. -/
theorem reentrantCornerSol_eq_zero_negY {y : ℝ} (hy : y < 0) :
    reentrantCornerSol (WithLp.toLp 2 ![0, y]) = 0 := by
  have hr : 0 < -y := neg_pos.mpr hy
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_pi, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_pi]
  have hpt : WithLp.toLp 2 ![-y * Real.cos (3 * Real.pi / 2), -y * Real.sin (3 * Real.pi / 2)] =
      WithLp.toLp 2 ![(0 : ℝ), y] := by
    rw [hcos, hsin]
    simp
  have h := reentrantCornerSol_polar hr (θ := 3 * Real.pi / 2) (by linarith [Real.pi_pos]) le_rfl
  rw [hpt] at h
  have hsin2 : Real.sin (2 / 3 * (3 * Real.pi / 2)) = 0 := by
    rw [show 2 / 3 * (3 * Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  rw [hsin2, mul_zero] at h
  exact h

/-- **Harmonicity on the slit plane**: for every `p ∈ slitPlanarDomain` (in particular every
interior point of `lShapeDomain` or `excisedCornerDomain ε` with `ε ≥ 0`),
`Δ reentrantCornerSol p = 0`. -/
theorem laplacian_reentrantCornerSol_eq_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ slitPlanarDomain) :
    Δ reentrantCornerSol p = 0 := by
  let U : Set ℂ := (fun z : ℂ ↦ -Complex.I * z) ⁻¹' Complex.slitPlane
  have hU_open : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)
  have hdiff_U : DifferentiableOn ℂ reentrantCornerComplex U := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.I * z) U :=
      (differentiable_id.const_mul (-Complex.I)).differentiableOn
    exact (hlin.cpow_const fun z hz ↦ hz).const_mul _
  have han_U : AnalyticOnNhd ℂ reentrantCornerComplex U := hdiff_U.analyticOnNhd hU_open
  have hpU : euclid2ToComplex p ∈ U := by
    change -Complex.I * euclid2ToComplex p ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hre : (-Complex.I * euclid2ToComplex p).re = p 1 := by
      simp [euclid2ToComplex]
    have him : (-Complex.I * euclid2ToComplex p).im = -p 0 := by
      simp [euclid2ToComplex]
    rw [hre, him]
    rw [mem_slitPlanarDomain_iff] at hp
    rcases hp with h0 | h1
    · exact Or.inr (neg_ne_zero.mpr h0)
    · exact Or.inl h1
  have han : AnalyticAt ℂ reentrantCornerComplex (euclid2ToComplex p) :=
    han_U (euclid2ToComplex p) hpU
  have hharm : InnerProductSpace.HarmonicAt
      (fun z : ℂ ↦ (reentrantCornerComplex z).im) (euclid2ToComplex p) :=
    han.harmonicAt_im
  have hlapC : Δ (fun z : ℂ ↦ (reentrantCornerComplex z).im) (euclid2ToComplex p) = 0 :=
    hharm.2.eq_of_nhds
  have hcomp : reentrantCornerSol =
      (fun z : ℂ ↦ (reentrantCornerComplex z).im) ∘ euclid2ToComplex := by
    ext q
    simp [reentrantCornerSol, reentrantCornerComplex, euclid2ToComplex]
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right euclid2ToComplex
    (fun z : ℂ ↦ (reentrantCornerComplex z).im)]
  exact hlapC

/-- Section 4.5 Reentrant corner Laplace BVP (`Δ u = 0` in `Ω`, `u = reentrantCornerSol` on `Γ`).
-/
noncomputable def reentrantCornerBvp (Ω Γ : Set (EuclideanSpace ℝ (Fin 2))) : PdeBvp 2 where
  domain := Ω
  boundary := Γ
  diffOp := fun u x ↦ Δ u x
  rhs := 0
  bcOp := fun u x ↦ u x
  bcData := reentrantCornerSol

/-- `reentrantCornerSol` solves the Laplace equation `Δ u = 0` on the L-shaped domain
`lShapeDomain`. -/
theorem reentrantCornerSol_isSolution_lShape (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    (reentrantCornerBvp lShapeDomain Γ).IsSolution reentrantCornerSol :=
  ⟨fun _ hp ↦ laplacian_reentrantCornerSol_eq_zero (lShapeDomain_subset_slitPlanarDomain hp),
   fun _ _ ↦ rfl⟩

/-- `reentrantCornerSol` solves the Laplace equation `Δ u = 0` on `excisedCornerDomain ε` for every
`ε ≥ 0`. -/
theorem reentrantCornerSol_isSolution_excised {ε : ℝ} (hε : 0 ≤ ε)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    (reentrantCornerBvp (excisedCornerDomain ε) Γ).IsSolution reentrantCornerSol :=
  ⟨fun _ hp ↦
    laplacian_reentrantCornerSol_eq_zero (excisedCornerDomain_subset_slitPlanarDomain hε hp),
   fun _ _ ↦ rfl⟩

/-- **Reentrant corner singularity at the origin (`collection_2D_problems_2.tex`, line 66)**:
`reentrantCornerSol` fails to be differentiable at `(0, 0)` because along the positive `y`-axis
`u(0, t) = (√3 / 2) t^{2/3}` has infinite slope as `t → 0⁺`. -/
theorem not_differentiableAt_reentrantCornerSol_zero :
    ¬ DifferentiableAt ℝ reentrantCornerSol 0 := by
  intro hdiff
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hf0 : HasFDerivAt reentrantCornerSol (fderiv ℝ reentrantCornerSol 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact hdiff.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt 0 hline
  have hderiv : HasDerivAt (fun t : ℝ ↦ reentrantCornerSol (t • v))
      (fderiv ℝ reentrantCornerSol 0 v) 0 := hcomp
  set L : ℝ := fderiv ℝ reentrantCornerSol 0 v
  have hslope := Metric.tendsto_nhds.mp hderiv.tendsto_slope_zero 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ, hball⟩ := hslope
  let c : ℝ := Real.sin (Real.pi / 3)
  have hc : 0 < c := by
    dsimp [c]
    rw [Real.sin_pi_div_three]
    positivity
  let A : ℝ := |L| + 2
  have hA : 0 < A := by positivity
  let t : ℝ := min (δ / 2) ((c / A) ^ 3)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (pow_pos (div_pos hc hA) 3)
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_le : t ≤ (c / A) ^ 3 := min_le_right _ _
  have hdist :
      dist (t⁻¹ • (reentrantCornerSol (((0 : ℝ) + t) • v) - reentrantCornerSol ((0 : ℝ) • v))) L <
        1 :=
    hball (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt) ht_pos.ne'
  have hdist' : dist (reentrantCornerSol (t • v) / t) L < 1 := by
    simpa [smul_eq_mul, inv_mul_eq_div, reentrantCornerSol_zero] using hdist
  have hval : reentrantCornerSol (t • v) = t ^ ((2 : ℝ) / 3) * c := by
    have hpt : t • v = WithLp.toLp 2 ![t * Real.cos (Real.pi / 2), t * Real.sin (Real.pi / 2)] := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
      ext i
      fin_cases i <;> simp [v]
    rw [hpt, reentrantCornerSol_polar ht_pos (θ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have h23 : 2 / 3 * (Real.pi / 2) = Real.pi / 3 := by ring
    rw [h23]
  have hpow13 : t ^ ((1 : ℝ) / 3) ≤ c / A := by
    calc t ^ ((1 : ℝ) / 3)
        ≤ ((c / A) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow ht_pos.le ht_le (by norm_num)
      _ = c / A := by
          simpa [one_div] using Real.pow_rpow_inv_natCast (div_pos hc hA).le (by norm_num : 3 ≠ 0)
  have hpow13_pos : 0 < t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht_pos _
  have hdecomp : t = t ^ ((1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add ht_pos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hlower : A * t ≤ reentrantCornerSol (t • v) := by
    rw [hval]
    have hmul : A * t ^ ((1 : ℝ) / 3) ≤ c := by
      calc A * t ^ ((1 : ℝ) / 3)
          ≤ A * (c / A) := mul_le_mul_of_nonneg_left hpow13 hA.le
        _ = c := mul_div_cancel₀ c hA.ne'
    calc A * t
        = (A * t ^ ((1 : ℝ) / 3)) * t ^ ((2 : ℝ) / 3) := by
            conv_lhs => rw [hdecomp]
            ring
      _ ≤ c * t ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ht_pos.le _)
      _ = t ^ ((2 : ℝ) / 3) * c := mul_comm _ _
  have hupper : reentrantCornerSol (t • v) / t < L + 1 := by
    have h1 := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hdist')).1
    linarith
  rw [div_lt_iff₀ ht_pos] at hupper
  have hL : L ≤ |L| := le_abs_self L
  nlinarith

end ReentrantCorner

/-! ### 2. Section 4.6 1D Burgers–Fisher Nonlinear Space-Time PDE (`parabolic.tex`) -/

section BurgersFisher

private lemma shift_fin2_0_0' (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = x 0 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_0_1' (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_1_0' (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_1_1' (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = x 1 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private noncomputable def bfCoord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private noncomputable def bfCoord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

private lemma hasDerivAt_tanh_real' (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hid : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
      1 - (Real.sinh t / Real.cosh t) ^ 2 := by
    field_simp [hcosh_ne]
  exact hid ▸ hd

/-- Nonlinear 1D Burgers–Fisher differential operator (`parabolic.tex`, Eq. (30)):
`D_BF[u](x, t) = ∂u/∂t + u ∂u/∂x - ∂²u/∂x² - u (1 - u)` where `p 0 = x` and `p 1 = t`. -/
noncomputable def burgersFisherDiffOp (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Curvilinear.partialDeriv 1 u p + u p * Curvilinear.partialDeriv 0 u p -
    Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) p - u p * (1 - u p)

/-- Definitional unfolding of `burgersFisherDiffOp`. -/
theorem burgersFisherDiffOp_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    burgersFisherDiffOp u p =
      Curvilinear.partialDeriv 1 u p + u p * Curvilinear.partialDeriv 0 u p -
        Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) p - u p * (1 - u p) :=
  rfl

/-- Exact traveling-wave solution of the 1D Burgers–Fisher equation (`parabolic.tex`, line 7):
`u(x, t) = 1/2 + (1/2) tanh((5/8) t - (1/4) x)`. -/
noncomputable def burgersFisherExactSol (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 + (1 / 2) * Real.tanh ((5 / 8) * p 1 - (1 / 4) * p 0)

/-- Space-time BVP for the 1D Burgers–Fisher equation on `(x, t) ∈ (0, 5) × (0, 5)` with
initial condition at `t = 0` and Dirichlet conditions at `x = 0, 5` (excluding `t = 5`). -/
noncomputable def burgersFisherBvp : PdeBvp 2 where
  domain := {p | 0 < p 0 ∧ p 0 < 5 ∧ 0 < p 1 ∧ p 1 < 5}
  boundary :=
    {p | (p 0 = 0 ∨ p 0 = 5) ∧ 0 ≤ p 1 ∧ p 1 ≤ 5} ∪
      {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 5}
  diffOp := burgersFisherDiffOp
  rhs := 0
  bcOp := fun u x ↦ u x
  bcData := burgersFisherExactSol

/-- `burgersFisherExactSol` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_burgersFisherExactSol : ContDiff ℝ ⊤ burgersFisherExactSol := by
  have harg : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (5 / 8) * p 1 - (1 / 4) * p 0) :=
    (contDiff_const.mul bfCoord1.contDiff).sub (contDiff_const.mul bfCoord0.contDiff)
  exact contDiff_const.add (contDiff_const.mul (NeuralNetwork.contDiff_tanh.comp harg))

/-- Pointwise PDE identity `burgersFisherDiffOp burgersFisherExactSol p = 0` on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem burgersFisherDiffOp_exactSol (p : EuclideanSpace ℝ (Fin 2)) :
    burgersFisherDiffOp burgersFisherExactSol p = 0 := by
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (5 / 8) * q 1 - (1 / 4) * q 0
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.tanh (θ q)
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ -(1 / 8) * (1 - s q ^ 2)
  have hθ_cd : ContDiff ℝ ⊤ θ :=
    (contDiff_const.mul bfCoord1.contDiff).sub (contDiff_const.mul bfCoord0.contDiff)
  have hs_cd : ContDiff ℝ ⊤ s := NeuralNetwork.contDiff_tanh.comp hθ_cd
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    contDiff_const.mul (contDiff_const.sub (hs_cd.pow 2))
  have hdx : ∀ q, Curvilinear.partialDeriv 0 burgersFisherExactSol q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt
      ((contDiff_burgersFisherExactSol.differentiable (by decide)) q) ?_
    simp only [burgersFisherExactSol, shift_fin2_0_0', shift_fin2_0_1']
    have ha : HasDerivAt (fun t : ℝ ↦ (5 / 8) * q 1 - (1 / 4) * (q 0 + t)) (-1 / 4) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (1 / 4)).const_sub
        ((5 / 8) * q 1)
      exact h.congr_deriv (by ring)
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh ((5 / 8) * q 1 - (1 / 4) * (q 0 + t)))
        ((1 - s q ^ 2) * (-1 / 4)) 0 :=
      (hasDerivAt_tanh_real' _).comp 0 ha |>.congr_deriv (by simp [s, θ])
    exact ((ht.const_mul (1 / 2)).const_add (1 / 2)).congr_deriv
      (by simp only [gx]; ring)
  have hdy : Curvilinear.partialDeriv 1 burgersFisherExactSol p = (5 / 16) * (1 - s p ^ 2) := by
    refine partialDeriv_eq_of_hasDerivAt
      ((contDiff_burgersFisherExactSol.differentiable (by decide)) p) ?_
    simp only [burgersFisherExactSol, shift_fin2_1_0', shift_fin2_1_1']
    have ha : HasDerivAt (fun t : ℝ ↦ (5 / 8) * (p 1 + t) - (1 / 4) * p 0) (5 / 8) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul (5 / 8)).sub_const
        ((1 / 4) * p 0)
      exact h.congr_deriv (by ring)
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh ((5 / 8) * (p 1 + t) - (1 / 4) * p 0))
        ((1 - s p ^ 2) * (5 / 8)) 0 :=
      (hasDerivAt_tanh_real' _).comp 0 ha |>.congr_deriv (by simp [s, θ])
    exact ((ht.const_mul (1 / 2)).const_add (1 / 2)).congr_deriv (by ring)
  have hdxx :
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 burgersFisherExactSol) p =
        -(1 / 16) * s p * (1 - s p ^ 2) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx
      ((hgx_cd.differentiable (by decide)) p) ?_
    simp only [gx, s, θ, shift_fin2_0_0', shift_fin2_0_1']
    have ha : HasDerivAt (fun t : ℝ ↦ (5 / 8) * p 1 - (1 / 4) * (p 0 + t)) (-1 / 4) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul (1 / 4)).const_sub
        ((5 / 8) * p 1)
      exact h.congr_deriv (by ring)
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh ((5 / 8) * p 1 - (1 / 4) * (p 0 + t)))
        ((1 - Real.tanh ((5 / 8) * p 1 - (1 / 4) * p 0) ^ 2) * (-1 / 4)) 0 :=
      (hasDerivAt_tanh_real' _).comp 0 ha |>.congr_deriv (by simp)
    exact (((ht.fun_pow 2).const_sub 1).const_mul (-(1 / 8))).congr_deriv
      (by simp only [add_zero]; ring)
  rw [burgersFisherDiffOp_def, hdx p, hdy, hdxx]
  simp only [burgersFisherExactSol, gx, s, θ]
  ring

/-- `burgersFisherExactSol` solves the nonlinear 1D Burgers–Fisher space-time BVP
`burgersFisherBvp`. -/
theorem burgersFisherExactSol_isSolution :
    burgersFisherBvp.IsSolution burgersFisherExactSol :=
  ⟨fun p _ ↦ burgersFisherDiffOp_exactSol p, fun _ _ ↦ rfl⟩

end BurgersFisher

/-! ### 3. Section 4.7 2D Nonlinear Diffusion Space-Time PDE (`parabolic.tex`) -/

section NonlinearDiffusion

private lemma shift_fin3_0_0 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_0_1 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_0_2 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_1_0 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_1_1 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_1_2 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_2_0 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_2_1 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin3_2_2 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = x 2 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private noncomputable def ndCoord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private noncomputable def ndCoord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

private noncomputable def ndCoord2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj 2

/-- Spatial 2D Laplacian `Δ_{x,y} u = ∂²u/∂x² + ∂²u/∂y²` on 3D space-time functions
`u : EuclideanSpace ℝ (Fin 3) → ℝ` (`p 0 = x`, `p 1 = y`, `p 2 = t`). -/
noncomputable def spatialLaplacian2 (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) p +
    Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) p

/-- Nonlinear 2D diffusion differential operator (`parabolic.tex`, line 31):
`D_ND[u](x, y, t) = ∂u/∂t - u Δ_{x,y} u`. -/
noncomputable def nonlinearDiffusionDiffOp (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Curvilinear.partialDeriv 2 u p - u p * spatialLaplacian2 u p

/-- Definitional unfolding of `nonlinearDiffusionDiffOp`. -/
theorem nonlinearDiffusionDiffOp_def (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    nonlinearDiffusionDiffOp u p =
      Curvilinear.partialDeriv 2 u p - u p * spatialLaplacian2 u p :=
  rfl

/-- Exact solution of the 2D nonlinear diffusion problem (`parabolic.tex`, line 32):
`u(x, y, t) = ((x² + y² + 1)/4 + x y + x + y) / (1 - t)`. -/
noncomputable def nonlinearDiffusionExactSol (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (1 - p 2)) * ((p 0 ^ 2 + p 1 ^ 2 + 1) / 4 + p 0 * p 1 + p 0 + p 1)

/-- Space-time BVP for the 2D nonlinear diffusion problem on `(x, y, t) ∈ (0, 1)² × (0, 1/4)` with
initial condition at `t = 0` and spatial Dirichlet conditions on `∂([0, 1]²) × [0, 1/4]`. -/
noncomputable def nonlinearDiffusionBvp : PdeBvp 3 where
  domain := {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧ 0 < p 2 ∧ p 2 < 1 / 4}
  boundary :=
    {p | ((p 0 = 0 ∨ p 0 = 1) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 / 4) ∨
         ((p 1 = 0 ∨ p 1 = 1) ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 / 4) ∨
         (p 2 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1)}
  diffOp := nonlinearDiffusionDiffOp
  rhs := 0
  bcOp := fun u x ↦ u x
  bcData := nonlinearDiffusionExactSol

/-- `nonlinearDiffusionExactSol` is `C^∞` on `{p : EuclideanSpace ℝ (Fin 3) | p 2 < 1}`. -/
theorem contDiffOn_nonlinearDiffusionExactSol :
    ContDiffOn ℝ ⊤ nonlinearDiffusionExactSol {p : EuclideanSpace ℝ (Fin 3) | p 2 < 1} := by
  have hinv : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ (1 - p 2)⁻¹)
      {p : EuclideanSpace ℝ (Fin 3) | p 2 < 1} :=
    (contDiff_const.sub ndCoord2.contDiff).contDiffOn.inv fun p hp ↦
      sub_ne_zero.mpr (ne_of_gt hp)
  have hpoly : ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (p 0 ^ 2 + p 1 ^ 2 + 1) / 4 + p 0 * p 1 + p 0 + p 1)
      {p : EuclideanSpace ℝ (Fin 3) | p 2 < 1} := by
    have hq01 : ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (p 0 ^ 2 + p 1 ^ 2 + 1) / 4 + p 0 * p 1 + p 0 + p 1) :=
      (((((ndCoord0.contDiff.pow 2).add (ndCoord1.contDiff.pow 2)).add
        contDiff_const).div_const 4).add
        (ndCoord0.contDiff.mul ndCoord1.contDiff)).add ndCoord0.contDiff |>.add
        ndCoord1.contDiff
    exact hq01.contDiffOn
  have heq : nonlinearDiffusionExactSol =
      fun p ↦ (1 - p 2)⁻¹ * ((p 0 ^ 2 + p 1 ^ 2 + 1) / 4 + p 0 * p 1 + p 0 + p 1) := by
    ext p
    simp [nonlinearDiffusionExactSol]
  rw [heq]
  exact hinv.mul hpoly

/-- Pointwise PDE identity `nonlinearDiffusionDiffOp nonlinearDiffusionExactSol p = 0` for every
`p : EuclideanSpace ℝ (Fin 3)` with `p 2 < 1`. -/
theorem nonlinearDiffusionDiffOp_exactSol {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 < 1) :
    nonlinearDiffusionDiffOp nonlinearDiffusionExactSol p = 0 := by
  let Q : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦ (q 0 ^ 2 + q 1 ^ 2 + 1) / 4 + q 0 * q 1 + q 0 + q 1
  let gx : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦ (1 / (1 - q 2)) * (q 0 / 2 + q 1 + 1)
  let gy : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦ (1 / (1 - q 2)) * (q 1 / 2 + q 0 + 1)
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 2 < 1} :=
    isOpen_lt ndCoord2.continuous continuous_const
  have hdiff_on : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 < 1 →
      DifferentiableAt ℝ nonlinearDiffusionExactSol q := fun q hq ↦
    (contDiffOn_nonlinearDiffusionExactSol.differentiableOn (by decide)).differentiableAt
      (hopen.mem_nhds hq)
  have hdx : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 < 1 →
      Curvilinear.partialDeriv 0 nonlinearDiffusionExactSol q = gx q := fun q hq ↦ by
    refine partialDeriv_eq_of_hasDerivAt (hdiff_on q hq) ?_
    simp only [nonlinearDiffusionExactSol, shift_fin3_0_0, shift_fin3_0_1, shift_fin3_0_2]
    have hq0 : HasDerivAt (fun s : ℝ ↦ q 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ ((q 0 + s) ^ 2 + q 1 ^ 2 + 1) / 4 + (q 0 + s) * q 1 + (q 0 + s) + q 1)
        (q 0 / 2 + q 1 + 1) 0 :=
      ((((((hq0.fun_pow 2).add_const (q 1 ^ 2)).add_const 1).div_const 4).add
        (hq0.mul_const (q 1))).add hq0).add_const (q 1) |>.congr_deriv
        (by simp only [add_zero]; ring)
    exact (hpoly.const_mul (1 / (1 - q 2))).congr_deriv (by simp only [gx])
  have hdy : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 < 1 →
      Curvilinear.partialDeriv 1 nonlinearDiffusionExactSol q = gy q := fun q hq ↦ by
    refine partialDeriv_eq_of_hasDerivAt (hdiff_on q hq) ?_
    simp only [nonlinearDiffusionExactSol, shift_fin3_1_0, shift_fin3_1_1, shift_fin3_1_2]
    have hq1 : HasDerivAt (fun s : ℝ ↦ q 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ (q 0 ^ 2 + (q 1 + s) ^ 2 + 1) / 4 + q 0 * (q 1 + s) + q 0 + (q 1 + s))
        (q 1 / 2 + q 0 + 1) 0 :=
      ((((((hq1.fun_pow 2).const_add (q 0 ^ 2)).add_const 1).div_const 4).add
        (hq1.const_mul (q 0))).add_const (q 0)).add hq1 |>.congr_deriv
        (by simp only [add_zero]; ring)
    exact (hpoly.const_mul (1 / (1 - q 2))).congr_deriv (by simp only [gy])
  have hd0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p :=
    ndCoord0.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p :=
    ndCoord1.differentiableAt
  have hd2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) p :=
    ndCoord2.differentiableAt
  have hinv_diff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ (1 - q 2)⁻¹) p :=
    ((differentiableAt_const (1 : ℝ)).sub hd2).inv (sub_ne_zero.mpr (ne_of_gt hp))
  have hd0_half : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 / 2) p := by
    simpa only [div_eq_mul_inv] using hd0.mul_const ((2 : ℝ)⁻¹)
  have hd1_half : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 / 2) p := by
    simpa only [div_eq_mul_inv] using hd1.mul_const ((2 : ℝ)⁻¹)
  have hgx_diff : DifferentiableAt ℝ gx p := by
    have hlin : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 / 2 + q 1 + 1) p :=
      (hd0_half.add hd1).add (differentiableAt_const (1 : ℝ))
    have heq : gx = fun q ↦ (1 - q 2)⁻¹ * (q 0 / 2 + q 1 + 1) := by
      ext q; simp [gx]
    rw [heq]
    exact hinv_diff.mul hlin
  have hgy_diff : DifferentiableAt ℝ gy p := by
    have hlin : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 / 2 + q 0 + 1) p :=
      (hd1_half.add hd0).add (differentiableAt_const (1 : ℝ))
    have heq : gy = fun q ↦ (1 - q 2)⁻¹ * (q 1 / 2 + q 0 + 1) := by
      ext q; simp [gy]
    rw [heq]
    exact hinv_diff.mul hlin
  have hdxx :
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 nonlinearDiffusionExactSol) p =
        1 / (2 * (1 - p 2)) := by
    have hev : Curvilinear.partialDeriv 0 nonlinearDiffusionExactSol =ᶠ[nhds p] gx :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) hdx
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev 0]
    refine partialDeriv_eq_of_hasDerivAt hgx_diff ?_
    simp only [gx, shift_fin3_0_0, shift_fin3_0_1, shift_fin3_0_2]
    have hp0 : HasDerivAt (fun s : ℝ ↦ (p 0 + s) / 2 + p 1 + 1) (1 / 2) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).div_const 2).add_const (p 1)
      exact (h.add_const 1).congr_deriv (by ring)
    exact (hp0.const_mul (1 / (1 - p 2))).congr_deriv (by field_simp)
  have hdyy :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 nonlinearDiffusionExactSol) p =
        1 / (2 * (1 - p 2)) := by
    have hev : Curvilinear.partialDeriv 1 nonlinearDiffusionExactSol =ᶠ[nhds p] gy :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) hdy
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev 1]
    refine partialDeriv_eq_of_hasDerivAt hgy_diff ?_
    simp only [gy, shift_fin3_1_0, shift_fin3_1_1, shift_fin3_1_2]
    have hp1 : HasDerivAt (fun s : ℝ ↦ (p 1 + s) / 2 + p 0 + 1) (1 / 2) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (p 1)).div_const 2).add_const (p 0)
      exact (h.add_const 1).congr_deriv (by ring)
    exact (hp1.const_mul (1 / (1 - p 2))).congr_deriv (by field_simp)
  have hdt :
      Curvilinear.partialDeriv 2 nonlinearDiffusionExactSol p =
        Q p / (1 - p 2) ^ 2 := by
    refine partialDeriv_eq_of_hasDerivAt (hdiff_on p hp) ?_
    simp only [nonlinearDiffusionExactSol, shift_fin3_2_0, shift_fin3_2_1, shift_fin3_2_2]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - (p 2 + s)) (-1) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_add (p 2) |>.const_sub 1
      exact h.congr_deriv (by ring)
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 - (p 2 + s))⁻¹) (1 / (1 - p 2) ^ 2) 0 := by
      have h := hden.inv (by simpa using sub_ne_zero.mpr (ne_of_gt hp))
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have hF : (fun s : ℝ ↦ 1 / (1 - (p 2 + s)) *
          ((p 0 ^ 2 + p 1 ^ 2 + 1) / 4 + p 0 * p 1 + p 0 + p 1)) =
        fun s : ℝ ↦ (1 - (p 2 + s))⁻¹ * Q p := by
      ext s
      simp [Q]
    rw [hF]
    exact (hinv.mul_const (Q p)).congr_deriv (by simp only [Q]; ring)
  have hp2_ne : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  rw [nonlinearDiffusionDiffOp_def, spatialLaplacian2, hdxx, hdyy, hdt]
  simp only [nonlinearDiffusionExactSol, Q]
  field_simp [hp2_ne]
  ring

/-- `nonlinearDiffusionExactSol` solves the 2D nonlinear diffusion space-time BVP
`nonlinearDiffusionBvp`. -/
theorem nonlinearDiffusionExactSol_isSolution :
    nonlinearDiffusionBvp.IsSolution nonlinearDiffusionExactSol :=
  ⟨fun p hp ↦ nonlinearDiffusionDiffOp_exactSol (by linarith [hp.2.2.2.2.2]), fun _ _ ↦ rfl⟩

end NonlinearDiffusion

end Papers.arxiv_2503_19185
