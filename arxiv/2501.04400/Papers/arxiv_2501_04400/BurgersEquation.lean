module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2501_04400.ComputationalCost
public import Papers.arxiv_2501_04400.GershgorinRegularization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# 1D Viscous Burgers' Equation Benchmark and Interface Position Analysis

Subsection 5.1 and Appendix A of Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter,
Peter Benner, and Karen E. Willcox, *Non-intrusive reduced-order modeling for dynamical systems
with spatially localized features* (`arXiv:2501.04400`), formalized inside
`namespace Papers.«arxiv-2501.04400»`:

1. **1D viscous Burgers' PDE with periodic boundary conditions (`\label{1Dburg}`)**:
   `burgersResidual`, `IsSpatialPeriodicOn`, `IsBurgersPeriodicSolutionOn`, the benchmark initial
   condition `burgersInitialCond` (smoothness, boundary periodicity `w₀(0) = w₀(L)`, midpoint
   value), explicit smooth viscous traveling-wave solutions (`burgersTravelingWave`), and periodic
   mass conservation and `L²` energy dissipation identities.
2. **Semi-discrete periodic finite-difference quadratic FOM**:
   3-point periodic stencil `burgersPeriodicStencil` (`card = 3` for `3 ≤ N`), symmetric
   negative-semidefinite diffusion operator `burgersDiffusionMatrix` (with Gershgorin localization
   in `[-4ν/Δz², 0]`), quadratic advection tensor `burgersAdvectionQuad`, full-order
   `quadVectorField` / `IsQuadTrajectoryOn` equivalence, and homogeneous (`B = 0, c = 0`) coupled
   OpInf-sFOM Galerkin reduction (`burgers_coupled_quad_galerkin_of_equiv`).
3. **Benchmark discretization parameters, speedup verification, and Appendix A interface study**:
   `burgersBenchmarkParameters_valid` (connecting to `burgers_onlineSpeedup_bounds` and
   `concatDesign`) and `burgers_interface_cost_strictAnti` (monotone decrease of online cost as
   interface position `a ∈ [3.5, 5.5]` increases).

## Main declarations

- `burgersResidual`, `IsSpatialPeriodicOn`, `eq_at_zero_of_isSpatialPeriodicOn`,
  `IsBurgersPeriodicSolutionOn`, `burgersInitialCond`, `burgersInitialCond_smooth`,
  `burgersInitialCond_zero`, `burgersInitialCond_zero_eq_length`, `burgersInitialCond_midpoint`,
  `burgersTravelingWave`, `burgersResidual_travelingWave_eq_zero`,
  `periodic_integral_mul_deriv_eq_zero`, `periodic_integral_mul_second_deriv_eq_neg_sq`.
- `burgersPeriodicStencil`, `burgersPeriodicStencil_card`, `card_sfomIdx_burgers`,
  `burgersDiffusionMatrix`, `burgersDiffusionMatrix_supported`, `burgersDiffusionMatrix_isSymm`,
  `burgersDiffusionMatrix_quadForm_nonpos`, `burgersDiffusionMatrix_gershgorin_nonpos`,
  `burgersAdvectionQuad`, `burgersAdvectionQuad_supported`, `burgersAdvectionQuad_mulVec_vecKron`,
  `burgers_semiDiscrete_eq_quadVectorField`, `burgers_isQuadTrajectoryOn_iff`,
  `burgers_coupled_quad_galerkin_of_equiv`.
- `burgersBenchmarkParameters_valid`, `burgers_interface_cost_strictAnti`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`, Subsection
  `\label{subs:1d_burg}` and Appendix `\label{appendix:app}`):
  - `\label{1Dburg}`: `burgersResidual`, `IsSpatialPeriodicOn`,
    `eq_at_zero_of_isSpatialPeriodicOn`, `IsBurgersPeriodicSolutionOn`, `burgersInitialCond`,
    `burgersInitialCond_smooth`, `burgersInitialCond_zero`, `burgersInitialCond_zero_eq_length`,
    `burgersInitialCond_midpoint`, `burgersTravelingWave`,
    `burgersResidual_travelingWave_eq_zero`, `periodic_integral_mul_deriv_eq_zero`,
    `periodic_integral_mul_second_deriv_eq_neg_sq`.
  - `\label{fig:eigs_burg}`, `\label{fig:1d_burg}`: `burgersPeriodicStencil`,
    `burgersPeriodicStencil_card`, `card_sfomIdx_burgers`, `burgersDiffusionMatrix`,
    `burgersDiffusionMatrix_supported`, `burgersDiffusionMatrix_isSymm`,
    `burgersDiffusionMatrix_quadForm_nonpos`, `burgersDiffusionMatrix_gershgorin_nonpos`,
    `burgersAdvectionQuad`, `burgersAdvectionQuad_supported`, `burgersAdvectionQuad_mulVec_vecKron`,
    `burgers_semiDiscrete_eq_quadVectorField`, `burgers_isQuadTrajectoryOn_iff`,
    `burgers_coupled_quad_galerkin_of_equiv`, `burgersBenchmarkParameters_valid`.
  - `\label{appendix:app}`, `\label{fig:burg_param}`: `burgers_interface_cost_strictAnti`.
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped Matrix Kronecker ContDiff

namespace Papers.arxiv_2501_04400

/-! ### 1. 1D viscous Burgers' PDE, initial condition, traveling waves, and conservation laws -/

section BurgersPDE

/-- Pointwise 1D viscous Burgers' PDE residual
`∂_t w(t, z) - c * w(t, z) * ∂_z w(t, z) - ν * ∂_z² w(t, z)` from `\label{1Dburg}`. -/
noncomputable def burgersResidual (c ν : ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  deriv (fun s ↦ w s z) t - c * w t z * deriv (fun y ↦ w t y) z -
    ν * deriv (deriv (fun y ↦ w t y)) z

/-- Definitional expansion of `burgersResidual`. -/
theorem burgersResidual_def (c ν : ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    burgersResidual c ν w t z =
      deriv (fun s ↦ w s z) t - c * w t z * deriv (fun y ↦ w t y) z -
        ν * deriv (deriv (fun y ↦ w t y)) z := rfl

/-- Spatial periodicity `w t (z + L) = w t z` for all `t ∈ T_set` and `z : ℝ`. -/
def IsSpatialPeriodicOn (L : ℝ) (w : ℝ → ℝ → ℝ) (T_set : Set ℝ) : Prop :=
  ∀ t ∈ T_set, ∀ z : ℝ, w t (z + L) = w t z

/-- Spatial periodicity implies boundary equality `w t 0 = w t L` (`\label{1Dburg}`). -/
theorem eq_at_zero_of_isSpatialPeriodicOn {L : ℝ} {w : ℝ → ℝ → ℝ} {T_set : Set ℝ}
    (hper : IsSpatialPeriodicOn L w T_set) {t : ℝ} (ht : t ∈ T_set) :
    w t 0 = w t L := by
  simpa using (hper t ht 0).symm

/-- Predicate asserting that `w : ℝ → ℝ → ℝ` solves the periodic 1D viscous Burgers'
initial-boundary value problem `\label{1Dburg}` on `T_set` with initial data `w₀`. -/
def IsBurgersPeriodicSolutionOn (c ν L : ℝ) (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (T_set : Set ℝ) : Prop :=
  (∀ t ∈ T_set, ∀ z : ℝ, burgersResidual c ν w t z = 0) ∧
    IsSpatialPeriodicOn L w T_set ∧
    ∀ z : ℝ, w 0 z = w₀ z

/-- Benchmark initial condition (`line 791`):
`w₀(z) = exp(-(z - L/2)² / 1.2) + 0.1 * cos(2π z / L) + 0.1 * cos(4π z / L)`. -/
noncomputable def burgersInitialCond (L z : ℝ) : ℝ :=
  Real.exp (-((z - L / 2) ^ 2) / 1.2) +
    0.1 * Real.cos (2 * Real.pi * z / L) +
    0.1 * Real.cos (4 * Real.pi * z / L)

/-- Definitional expansion of `burgersInitialCond`. -/
theorem burgersInitialCond_def (L z : ℝ) :
    burgersInitialCond L z =
      Real.exp (-((z - L / 2) ^ 2) / 1.2) +
        0.1 * Real.cos (2 * Real.pi * z / L) +
        0.1 * Real.cos (4 * Real.pi * z / L) := rfl

/-- `burgersInitialCond L` is `C^∞` smooth on `ℝ`. -/
theorem burgersInitialCond_smooth (L : ℝ) : ContDiff ℝ ⊤ (burgersInitialCond L) := by
  unfold burgersInitialCond
  have h1 : ContDiff ℝ ⊤ (fun z : ℝ ↦ Real.exp (-((z - L / 2) ^ 2) / 1.2)) :=
    Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const 1.2)
  have h2 : ContDiff ℝ ⊤ (fun z : ℝ ↦ 0.1 * Real.cos (2 * Real.pi * z / L)) :=
    contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))
  have h3 : ContDiff ℝ ⊤ (fun z : ℝ ↦ 0.1 * Real.cos (4 * Real.pi * z / L)) :=
    contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))
  exact (h1.add h2).add h3

/-- Initial condition evaluation at `z = 0`: `Real.exp (-((L / 2) ^ 2) / 1.2) + 0.2`. -/
theorem burgersInitialCond_zero (L : ℝ) :
    burgersInitialCond L 0 = Real.exp (-((L / 2) ^ 2) / 1.2) + 0.2 := by
  simp only [burgersInitialCond_def, zero_sub, neg_sq, mul_zero, zero_div, Real.cos_zero]
  ring

/-- Periodic boundary agreement `burgersInitialCond L 0 = burgersInitialCond L L` for `L ≠ 0`. -/
theorem burgersInitialCond_zero_eq_length {L : ℝ} (hL : L ≠ 0) :
    burgersInitialCond L 0 = burgersInitialCond L L := by
  simp only [burgersInitialCond_def, zero_sub, neg_sq, mul_zero, zero_div, Real.cos_zero]
  have hL2 : L - L / 2 = L / 2 := by ring
  have h2pi : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp
  have h4pi : 4 * Real.pi * L / L = (2 : ℕ) * (2 * Real.pi) := by push_cast; field_simp; ring
  rw [hL2, h2pi, h4pi, Real.cos_two_pi, Real.cos_nat_mul_two_pi 2]

/-- Midpoint evaluation `burgersInitialCond L (L / 2) = 1` for `L ≠ 0`. -/
theorem burgersInitialCond_midpoint {L : ℝ} (hL : L ≠ 0) :
    burgersInitialCond L (L / 2) = 1 := by
  rw [burgersInitialCond_def]
  have h0 : -((L / 2 - L / 2) ^ 2) / 1.2 = 0 := by ring
  have h2pi : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp
  have h4pi : 4 * Real.pi * (L / 2) / L = 2 * Real.pi := by field_simp; ring
  rw [h0, Real.exp_zero, h2pi, h4pi, Real.cos_pi, Real.cos_two_pi]
  norm_num

/-- Explicit viscous traveling-wave profile `a + (2 ν k / c) * tanh(k * (z + c a t))` for
`\label{1Dburg}`. -/
noncomputable def burgersTravelingWave (c ν a k t z : ℝ) : ℝ :=
  a + (2 * ν * k / c) * Real.tanh (k * (z + c * a * t))

/-- **Exact traveling-wave solution**: for `c ≠ 0`, `burgersTravelingWave c ν a k` satisfies
`burgersResidual c ν w t z = 0` everywhere on `ℝ × ℝ`. -/
theorem burgersResidual_travelingWave_eq_zero {c : ℝ} (hc : c ≠ 0) (ν a k t z : ℝ) :
    burgersResidual c ν (burgersTravelingWave c ν a k) t z = 0 := by
  let b : ℝ := 2 * ν * k / c
  let ξ : ℝ → ℝ → ℝ := fun s y ↦ k * (y + c * a * s)
  have htanh_deriv : ∀ u : ℝ, HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := fun u ↦ by
    rw [Real.one_sub_tanh_sq]
    exact Real.hasDerivAt_tanh u
  have ht_deriv : deriv (fun s ↦ burgersTravelingWave c ν a k s z) t =
      b * (k * c * a) * (1 - Real.tanh (ξ t z) ^ 2) := by
    have h1 : HasDerivAt (fun s ↦ ξ s z) (k * c * a) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ z + c * a * s) (c * a) t := by
        simpa using ((hasDerivAt_id t).const_mul (c * a)).const_add z
      simpa [ξ, mul_assoc] using hlin.const_mul k
    have h2 : HasDerivAt (fun s ↦ Real.tanh (ξ s z))
        ((1 - Real.tanh (ξ t z) ^ 2) * (k * c * a)) t :=
      HasDerivAt.comp_of_eq t (htanh_deriv (ξ t z)) h1 rfl
    have h3 : HasDerivAt (fun s ↦ burgersTravelingWave c ν a k s z)
        (b * ((1 - Real.tanh (ξ t z) ^ 2) * (k * c * a))) t := by
      simpa [burgersTravelingWave, b, ξ] using (h2.const_mul b).const_add a
    rw [h3.deriv]; ring
  have hz_deriv_fn : ∀ y : ℝ, deriv (fun u ↦ burgersTravelingWave c ν a k t u) y =
      b * k * (1 - Real.tanh (ξ t y) ^ 2) := by
    intro y
    have h1 : HasDerivAt (fun u ↦ ξ t u) k y := by
      have hlin : HasDerivAt (fun u : ℝ ↦ u + c * a * t) 1 y := by
        simpa using (hasDerivAt_id y).add_const (c * a * t)
      simpa [ξ] using hlin.const_mul k
    have h2 : HasDerivAt (fun u ↦ Real.tanh (ξ t u))
        ((1 - Real.tanh (ξ t y) ^ 2) * k) y :=
      HasDerivAt.comp_of_eq y (htanh_deriv (ξ t y)) h1 rfl
    have h3 : HasDerivAt (fun u ↦ burgersTravelingWave c ν a k t u)
        (b * ((1 - Real.tanh (ξ t y) ^ 2) * k)) y := by
      simpa [burgersTravelingWave, b, ξ] using (h2.const_mul b).const_add a
    rw [h3.deriv]; ring
  have hzz_deriv : deriv (deriv (fun u ↦ burgersTravelingWave c ν a k t u)) z =
      -2 * b * k ^ 2 * Real.tanh (ξ t z) * (1 - Real.tanh (ξ t z) ^ 2) := by
    have hfun : deriv (fun u ↦ burgersTravelingWave c ν a k t u) =
        fun y ↦ b * k * (1 - Real.tanh (ξ t y) ^ 2) := funext hz_deriv_fn
    rw [hfun]
    have h1 : HasDerivAt (fun y ↦ ξ t y) k z := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + c * a * t) 1 z := by
        simpa using (hasDerivAt_id z).add_const (c * a * t)
      simpa [ξ] using hlin.const_mul k
    have h2 : HasDerivAt (fun y ↦ Real.tanh (ξ t y))
        ((1 - Real.tanh (ξ t z) ^ 2) * k) z :=
      HasDerivAt.comp_of_eq z (htanh_deriv (ξ t z)) h1 rfl
    have h3 : HasDerivAt (fun y ↦ Real.tanh (ξ t y) ^ 2)
        ((2 : ℕ) * Real.tanh (ξ t z) ^ (2 - 1) * ((1 - Real.tanh (ξ t z) ^ 2) * k)) z :=
      h2.pow 2
    have h4 : HasDerivAt (fun y ↦ b * k * (1 - Real.tanh (ξ t y) ^ 2))
        ((b * k) * -((2 : ℕ) * Real.tanh (ξ t z) ^ (2 - 1) *
          ((1 - Real.tanh (ξ t z) ^ 2) * k))) z :=
      (h3.const_sub 1).const_mul (b * k)
    rw [h4.deriv]; push_cast; ring
  rw [burgersResidual_def, ht_deriv, hz_deriv_fn z, hzz_deriv]
  have hb : c * b = 2 * ν * k := by dsimp [b]; field_simp
  dsimp [burgersTravelingWave, ξ]
  calc
    b * (k * c * a) * (1 - Real.tanh (k * (z + c * a * t)) ^ 2) -
        c * (a + b * Real.tanh (k * (z + c * a * t))) *
          (b * k * (1 - Real.tanh (k * (z + c * a * t)) ^ 2)) -
        ν * (-2 * b * k ^ 2 * Real.tanh (k * (z + c * a * t)) *
          (1 - Real.tanh (k * (z + c * a * t)) ^ 2))
        = -(c * b - 2 * ν * k) * (b * k * Real.tanh (k * (z + c * a * t)) *
            (1 - Real.tanh (k * (z + c * a * t)) ^ 2)) := by ring
    _ = 0 := by rw [hb]; ring

/-- **Periodic advection integral vanishes**: for any `C¹` `L`-periodic function `u : ℝ → ℝ`,
`∫ z in (0 : ℝ)..L, u z * deriv u z = 0`. -/
theorem periodic_integral_mul_deriv_eq_zero {L : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : u L = u 0) :
    ∫ z in (0 : ℝ)..L, u z * deriv u z = 0 := by
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * u y ^ 2) (u z * deriv u z) z := by
    intro z _
    have hdu : HasDerivAt u (deriv u z) z := (hu.differentiable_one z).hasDerivAt
    have hp := (hdu.pow 2).const_mul (1 / 2 : ℝ)
    convert hp using 1
    push_cast; ring
  have hint : IntervalIntegrable (fun z ↦ u z * deriv u z) volume 0 L := by
    have hcont_du : Continuous (deriv u) := hu.continuous_deriv_one
    exact ((hu.continuous).mul hcont_du).intervalIntegrable 0 L
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, hper, sub_self]

/-- **Periodic diffusion dissipation**: for any `C²` `L`-periodic function `u : ℝ → ℝ` with
`u L = u 0` and `deriv u L = deriv u 0`,
`∫ z in (0 : ℝ)..L, u z * deriv (deriv u) z = - ∫ z in (0 : ℝ)..L, (deriv u z) ^ 2`. -/
theorem periodic_integral_mul_second_deriv_eq_neg_sq {L : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hper0 : u L = u 0) (hper1 : deriv u L = deriv u 0) :
    ∫ z in (0 : ℝ)..L, u z * deriv (deriv u) z = - ∫ z in (0 : ℝ)..L, (deriv u z) ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (deriv u) := (hu.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv'
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun y ↦ u y * deriv u y) ((deriv u z) ^ 2 + u z * deriv (deriv u) z) z := by
    intro z _
    have h1 : HasDerivAt u (deriv u z) z := (hu1.differentiable_one z).hasDerivAt
    have h2 : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
      (hdu1.differentiable_one z).hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hint1 : IntervalIntegrable (fun z ↦ (deriv u z) ^ 2) volume 0 L :=
    ((hdu1.continuous).pow 2).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun z ↦ u z * deriv (deriv u) z) volume 0 L :=
    ((hu1.continuous).mul hdu1.continuous_deriv_one).intervalIntegrable 0 L
  have htot := integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [hper0, hper1, sub_self, integral_add hint1 hint2] at htot
  linarith

end BurgersPDE

/-! ### 2. Semi-discrete periodic finite-difference quadratic FOM -/

section SemiDiscreteBurgers

/-- 3-point periodic finite-difference stencil `{i - 1, i, i + 1}` on `ZMod N` (`line 814`). -/
def burgersPeriodicStencil {N : ℕ} (i : ZMod N) : Finset (ZMod N) :=
  {i - 1, i, i + 1}

/-- Membership characterization for `burgersPeriodicStencil`. -/
@[simp, grind =] theorem mem_burgersPeriodicStencil_iff {N : ℕ} (i j : ZMod N) :
    j ∈ burgersPeriodicStencil i ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := by
  simp [burgersPeriodicStencil]

private lemma zmod_stencil_distinct {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) :
    i - 1 ≠ i ∧ i + 1 ≠ i ∧ i - 1 ≠ i + 1 := by
  have h1_ne_0 : (1 : ZMod N) ≠ 0 := by
    intro h10
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10)
    have hle : N ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have h2_ne_0 : (2 : ZMod N) ≠ 0 := by
    intro h20
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h20)
    have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq; apply h1_ne_0
    calc (1 : ZMod N) = i - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm
  · intro heq; apply h1_ne_0
    calc (1 : ZMod N) = (i + 1) - i := by ring
      _ = 0 := sub_eq_zero.mpr heq
  · intro heq; apply h2_ne_0
    calc (2 : ZMod N) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm

/-- For `3 ≤ N`, the 3-point periodic stencil `burgersPeriodicStencil i` has cardinality `3`. -/
theorem burgersPeriodicStencil_card {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) :
    (burgersPeriodicStencil i).card = 3 := by
  obtain ⟨hm1, hp1, hmp⟩ := zmod_stencil_distinct hN i
  rw [burgersPeriodicStencil, Finset.card_insert_of_notMem (by simp [hm1, hmp]),
    Finset.card_pair hp1.symm]

/-- Rowwise sFOM unknown count for the unforced 3-point quadratic Burgers stencil (`s = 3, L = ∅`)
equals `3 + 9 + 0 + 1 = 13`. -/
theorem card_sfomIdx_burgers {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) :
    Fintype.card (SfomIdx (burgersPeriodicStencil i) (∅ : Finset (Fin 0))) = 13 := by
  rw [card_sfomIdx, burgersPeriodicStencil_card hN i]
  norm_num

/-- Second-order periodic diffusion matrix `(ν / dz²) * (w_{i-1} - 2 w_i + w_{i+1})` on `ZMod N`. -/
noncomputable def burgersDiffusionMatrix (N : ℕ)
    (ν dz : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (ν / dz ^ 2) • Matrix.of fun i j : ZMod N ↦
    (if j = i - 1 then (1 : ℝ) else 0) +
      (if j = i + 1 then (1 : ℝ) else 0) -
      2 * (if j = i then (1 : ℝ) else 0)

/-- `burgersDiffusionMatrix N ν dz` is supported on `burgersPeriodicStencil i`. -/
theorem burgersDiffusionMatrix_supported {N : ℕ}
    (ν dz : ℝ) (i j : ZMod N) (hj : j ∉ burgersPeriodicStencil i) :
    burgersDiffusionMatrix N ν dz i j = 0 := by
  rw [mem_burgersPeriodicStencil_iff] at hj
  push Not at hj
  simp [burgersDiffusionMatrix, hj.1, hj.2.1, hj.2.2]

/-- **Symmetry (`\label{fig:eigs_burg}`)**: `burgersDiffusionMatrix N ν dz` is symmetric. -/
theorem burgersDiffusionMatrix_isSymm (N : ℕ)
    (ν dz : ℝ) : (burgersDiffusionMatrix N ν dz).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, burgersDiffusionMatrix, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  have h1 : (if i = j - 1 then (1 : ℝ) else 0) = if j = i + 1 then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ eq_add_of_sub_eq h.symm, fun hj ↦ eq_sub_of_add_eq hj.symm⟩ rfl rfl
  have h2 : (if i = j + 1 then (1 : ℝ) else 0) = if j = i - 1 then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun hj ↦ eq_add_of_sub_eq hj.symm⟩ rfl rfl
  have h3 : (if i = j then (1 : ℝ) else 0) = if j = i then (1 : ℝ) else 0 :=
    if_congr eq_comm rfl rfl
  rw [h1, h2, h3]; ring

/-- **Negative semidefiniteness (`\label{fig:eigs_burg}`)**: for `0 ≤ ν`,
`x ⬝ᵥ (burgersDiffusionMatrix N ν dz *ᵥ x) = -(ν / dz²) * ∑ i, (x (i + 1) - x i)² ≤ 0`. -/
theorem burgersDiffusionMatrix_quadForm_nonpos {N : ℕ} [NeZero N]
    {ν : ℝ} (hν : 0 ≤ ν) (dz : ℝ) (x : ZMod N → ℝ) :
    dotProduct x (burgersDiffusionMatrix N ν dz *ᵥ x) ≤ 0 := by
  have hid : dotProduct x (burgersDiffusionMatrix N ν dz *ᵥ x) =
      -(ν / dz ^ 2) * ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, burgersDiffusionMatrix, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hrow : ∀ i : ZMod N,
        (∑ j : ZMod N, (ν / dz ^ 2) *
          ((if j = i - 1 then (1 : ℝ) else 0) + (if j = i + 1 then (1 : ℝ) else 0) -
            2 * (if j = i then (1 : ℝ) else 0)) * x j) =
          (ν / dz ^ 2) * (x (i - 1) + x (i + 1) - 2 * x i) := by
      intro i
      have hterm : ∀ j : ZMod N,
          (ν / dz ^ 2) *
            ((if j = i - 1 then (1 : ℝ) else 0) + (if j = i + 1 then (1 : ℝ) else 0) -
              2 * (if j = i then (1 : ℝ) else 0)) * x j =
            (ν / dz ^ 2) *
              ((if j = i - 1 then x j else 0) + (if j = i + 1 then x j else 0) -
                2 * if j = i then x j else 0) := by
        intro j
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp
    have hmul : ∀ i : ZMod N, x i * ((ν / dz ^ 2) * (x (i - 1) + x (i + 1) - 2 * x i)) =
        (ν / dz ^ 2) * (x i * (x (i - 1) + x (i + 1) - 2 * x i)) := fun i ↦ by ring
    simp_rw [hrow, hmul, ← Finset.mul_sum]
    have hshift : ∑ i : ZMod N, x i * x (i - 1) = ∑ i : ZMod N, x (i + 1) * x i := by
      refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun i ↦ ?_
      simp [sub_add_cancel]
    have hsq : ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 =
        (∑ i : ZMod N, x (i + 1) ^ 2) + (∑ i : ZMod N, x i ^ 2) -
          2 * ∑ i : ZMod N, x (i + 1) * x i := by
      have hterm : ∀ i : ZMod N,
          (x (i + 1) - x i) ^ 2 = x (i + 1) ^ 2 + x i ^ 2 - 2 * (x (i + 1) * x i) :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq_shift : ∑ i : ZMod N, x (i + 1) ^ 2 = ∑ i : ZMod N, x i ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl
    have hsplit : ∑ i : ZMod N, x i * (x (i - 1) + x (i + 1) - 2 * x i) =
        (∑ i : ZMod N, x i * x (i - 1)) + (∑ i : ZMod N, x i * x (i + 1)) -
          2 * ∑ i : ZMod N, x i ^ 2 := by
      have hterm : ∀ i : ZMod N,
          x i * (x (i - 1) + x (i + 1) - 2 * x i) =
            x i * x (i - 1) + x i * x (i + 1) - 2 * x i ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm : ∑ i : ZMod N, x i * x (i + 1) = ∑ i : ZMod N, x (i + 1) * x i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsum_eq : ∑ i : ZMod N, x i * (x (i - 1) + x (i + 1) - 2 * x i) =
        - ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 := by
      rw [hsplit, hshift, hcomm, hsq, hsq_shift]
      ring
    rw [hsum_eq]
    ring
  rw [hid]
  have hcoef : 0 ≤ ν / dz ^ 2 := div_nonneg hν (sq_nonneg dz)
  have hsum_nonneg : 0 ≤ ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Gershgorin localization (`\label{fig:eigs_burg}`)**: for `0 ≤ ν` and `3 ≤ N`, every row
Gershgorin disk of `burgersDiffusionMatrix N ν dz` lies in the closed left half-plane
`A_{i,i} + ∑_{j ≠ i} |A_{i,j}| ≤ 0`. -/
theorem burgersDiffusionMatrix_gershgorin_nonpos {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) {ν : ℝ} (hν : 0 ≤ ν) (dz : ℝ) (i : ZMod N) :
    burgersDiffusionMatrix N ν dz i i +
      ∑ j ∈ Finset.univ.erase i, |burgersDiffusionMatrix N ν dz i j| ≤ 0 := by
  obtain ⟨hm1_ne, hp1_ne, hm1_ne_p1⟩ := zmod_stencil_distinct hN i
  have hcoef : 0 ≤ ν / dz ^ 2 := div_nonneg hν (sq_nonneg dz)
  have hdiag : burgersDiffusionMatrix N ν dz i i = -2 * (ν / dz ^ 2) := by
    simp [burgersDiffusionMatrix, hm1_ne.symm, hp1_ne.symm]
    ring
  have hoff : ∑ j ∈ Finset.univ.erase i, |burgersDiffusionMatrix N ν dz i j| =
      2 * (ν / dz ^ 2) := by
    have hsub : ({i - 1, i + 1} : Finset (ZMod N)) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hm1_ne, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hp1_ne, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hm1_ne_p1]
      have h_m1 : burgersDiffusionMatrix N ν dz i (i - 1) = ν / dz ^ 2 := by
        simp [burgersDiffusionMatrix, hm1_ne_p1, hm1_ne]
      have h_p1 : burgersDiffusionMatrix N ν dz i (i + 1) = ν / dz ^ 2 := by
        simp [burgersDiffusionMatrix, hm1_ne_p1.symm, hp1_ne]
      rw [h_m1, h_p1, abs_of_nonneg hcoef]
      ring
    · intro j hj hnot
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [burgersDiffusionMatrix, hji, hnot.1, hnot.2]
  linarith

/-- Central finite-difference quadratic advection operator
`(c / (2 * dz)) * w_i * (w_{i+1} - w_{i-1})` on `ZMod N`. -/
noncomputable def burgersAdvectionQuad (N : ℕ)
    (c dz : ℝ) : Matrix (ZMod N) (ZMod N × ZMod N) ℝ :=
  (c / (2 * dz)) • Matrix.of fun (i : ZMod N) (p : ZMod N × ZMod N) ↦
    (if p = (i, i + 1) then (1 : ℝ) else 0) - (if p = (i, i - 1) then (1 : ℝ) else 0)

/-- `burgersAdvectionQuad N c dz` is supported on `quadSupport (burgersPeriodicStencil i)`. -/
theorem burgersAdvectionQuad_supported {N : ℕ}
    (c dz : ℝ) (i : ZMod N) (p : ZMod N × ZMod N)
    (hp : p ∉ quadSupport (burgersPeriodicStencil i)) :
    burgersAdvectionQuad N c dz i p = 0 := by
  rw [mem_quadSupport_iff, mem_burgersPeriodicStencil_iff, mem_burgersPeriodicStencil_iff] at hp
  have hp1 : p ≠ (i, i + 1) := fun h ↦ hp ⟨Or.inr (Or.inl (congrArg Prod.fst h)),
    Or.inr (Or.inr (congrArg Prod.snd h))⟩
  have hp2 : p ≠ (i, i - 1) := fun h ↦ hp ⟨Or.inr (Or.inl (congrArg Prod.fst h)),
    Or.inl (congrArg Prod.snd h)⟩
  simp [burgersAdvectionQuad, hp1, hp2]

/-- Entrywise evaluation of `(burgersAdvectionQuad N c dz *ᵥ vecKron x x) i`. -/
theorem burgersAdvectionQuad_mulVec_vecKron {N : ℕ} [NeZero N]
    (c dz : ℝ) (x : ZMod N → ℝ) (i : ZMod N) :
    (burgersAdvectionQuad N c dz *ᵥ vecKron x x) i =
      c * x i * ((x (i + 1) - x (i - 1)) / (2 * dz)) := by
  simp only [Matrix.mulVec, dotProduct, burgersAdvectionQuad, Matrix.smul_apply, Matrix.of_apply,
    vecKron_apply, smul_eq_mul]
  have hterm : ∀ p : ZMod N × ZMod N,
      (c / (2 * dz)) *
        ((if p = (i, i + 1) then (1 : ℝ) else 0) - (if p = (i, i - 1) then (1 : ℝ) else 0)) *
        (x p.1 * x p.2) =
        (c / (2 * dz)) *
          ((if p = (i, i + 1) then x p.1 * x p.2 else 0) -
            (if p = (i, i - 1) then x p.1 * x p.2 else 0)) := by
    intro p; split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp
  ring

/-- **Semi-discrete periodic Burgers quadratic FOM bridge (`line 793`)**: evaluating
`quadVectorField` on `(burgersDiffusionMatrix N ν dz, burgersAdvectionQuad N c dz, 0, 0)` equals
the centered semi-discrete viscous Burgers finite-difference right-hand side at every node `i`. -/
theorem burgers_semiDiscrete_eq_quadVectorField {N : ℕ} [NeZero N] (c ν dz : ℝ)
    (w : ZMod N → ℝ) (u : Fin 0 → ℝ) (i : ZMod N) :
    quadVectorField (burgersDiffusionMatrix N ν dz) (burgersAdvectionQuad N c dz)
        (0 : Matrix (ZMod N) (Fin 0) ℝ) 0 w u i =
      (ν / dz ^ 2) * (w (i - 1) - 2 * w i + w (i + 1)) +
        c * w i * ((w (i + 1) - w (i - 1)) / (2 * dz)) := by
  have hdiff : (burgersDiffusionMatrix N ν dz *ᵥ w) i =
      (ν / dz ^ 2) * (w (i - 1) - 2 * w i + w (i + 1)) := by
    simp only [Matrix.mulVec, dotProduct, burgersDiffusionMatrix, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ j : ZMod N,
        (ν / dz ^ 2) * ((if j = i - 1 then (1 : ℝ) else 0) +
          (if j = i + 1 then (1 : ℝ) else 0) - 2 * (if j = i then (1 : ℝ) else 0)) * w j =
          (ν / dz ^ 2) * ((if j = i - 1 then w j else 0) +
            (if j = i + 1 then w j else 0) - 2 * if j = i then w j else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [quadVectorField_apply, hdiff, burgersAdvectionQuad_mulVec_vecKron, Matrix.zero_mulVec]
  simp

/-- Continuous-time equivalence between the unforced (`B = 0, c = 0`) quadratic FOM ODE
`IsQuadTrajectoryOn (burgersDiffusionMatrix N ν dz) (burgersAdvectionQuad N c dz) 0 0` and the
nodal semi-discrete periodic viscous Burgers system on `ZMod N`. -/
theorem burgers_isQuadTrajectoryOn_iff {N : ℕ} [NeZero N] (c ν dz : ℝ)
    (u : ℝ → Fin 0 → ℝ) (w : ℝ → ZMod N → ℝ) (S : Set ℝ) :
    IsQuadTrajectoryOn (burgersDiffusionMatrix N ν dz) (burgersAdvectionQuad N c dz)
        (0 : Matrix (ZMod N) (Fin 0) ℝ) 0 u w S ↔
      ∀ t ∈ S, ∀ i : ZMod N, HasDerivAt (fun s ↦ w s i)
        ((ν / dz ^ 2) * (w t (i - 1) - 2 * w t i + w t (i + 1)) +
          c * w t i * ((w t (i + 1) - w t (i - 1)) / (2 * dz))) t := by
  simp_rw [isQuadTrajectoryOn_iff, burgers_semiDiscrete_eq_quadVectorField]

/-- **Coupled OpInf-sFOM quadratic Burgers reduction (`line 793`)**: under any domain splitting
`e : nR ⊕ nF ≃ ZMod N` and orthonormal reduced basis `VR : Matrix nR r ℝ`, lifting `xHatR, xF`
through a solution of the reindexed semi-discrete Burgers FOM yields a solution of
`IsCoupledQuadTrajectoryOn` with zero input and constant forcing (`BR = 0, BF = 0, c = 0`). -/
theorem burgers_coupled_quad_galerkin_of_equiv {N : ℕ} [NeZero N] {nR r nF : Type*}
    [Fintype nR] [Fintype r] [Fintype nF] [DecidableEq r]
    (e : nR ⊕ nF ≃ ZMod N) (c ν dz : ℝ) {VR : Matrix nR r ℝ} (hVR : VR.IsUnitaryCols)
    {xHatR : ℝ → r → ℝ} {xF : ℝ → nF → ℝ} {S : Set ℝ}
    (htraj : ∀ t ∈ S, ∀ idx : nR ⊕ nF,
      HasDerivAt (fun s ↦ coupledLift VR (xHatR s) (xF s) idx)
        ((ν / dz ^ 2) * (coupledLift VR (xHatR t) (xF t) (e.symm (e idx - 1)) -
            2 * coupledLift VR (xHatR t) (xF t) idx +
            coupledLift VR (xHatR t) (xF t) (e.symm (e idx + 1))) +
          c * coupledLift VR (xHatR t) (xF t) idx *
            ((coupledLift VR (xHatR t) (xF t) (e.symm (e idx + 1)) -
              coupledLift VR (xHatR t) (xF t) (e.symm (e idx - 1))) / (2 * dz))) t) :
    let _ : DecidableEq nF := Classical.decEq nF
    let A := (burgersDiffusionMatrix N ν dz).submatrix e e
    let H := (burgersAdvectionQuad N c dz).submatrix e (Prod.map e e)
    let Ahat := (coupledBasis VR)ᵀ * A * coupledBasis VR
    let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
    IsCoupledQuadTrajectoryOn
      (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inl j))
      (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inr j))
      (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inl p.1, Sum.inl p.2))
      (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inr p.1, Sum.inr p.2))
      (galerkinCoupledQuadRRF VR H)
      (0 : Matrix r (Fin 0) ℝ) (fun _ ↦ 0)
      (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inr j))
      (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inl j))
      (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2))
      (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2))
      (galerkinCoupledQuadFFR VR H)
      (0 : Matrix nF (Fin 0) ℝ) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) xHatR xF S := by
  intro _ A H Ahat Hhat
  have hsub : IsQuadTrajectoryOn A H (0 : Matrix (nR ⊕ nF) (Fin 0 ⊕ Fin 0) ℝ) 0
      (fun _ ↦ splitState (0 : Fin 0 → ℝ) (0 : Fin 0 → ℝ))
      (fun s ↦ coupledLift VR (xHatR s) (xF s)) S := by
    intro t ht idx
    have heq := burgers_semiDiscrete_eq_quadVectorField c ν dz
      (fun j ↦ coupledLift VR (xHatR t) (xF t) (e.symm j)) (fun _ ↦ 0) (e idx)
    have hA : (A *ᵥ coupledLift VR (xHatR t) (xF t)) idx =
        (burgersDiffusionMatrix N ν dz *ᵥ
          fun j ↦ coupledLift VR (xHatR t) (xF t) (e.symm j)) (e idx) := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      symm
      exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
    have hH : (H *ᵥ vecKron (coupledLift VR (xHatR t) (xF t)) (coupledLift VR (xHatR t) (xF t)))
          idx =
        (burgersAdvectionQuad N c dz *ᵥ
          vecKron (fun j ↦ coupledLift VR (xHatR t) (xF t) (e.symm j))
            (fun j ↦ coupledLift VR (xHatR t) (xF t) (e.symm j))) (e idx) := by
      simp only [H, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, vecKron_apply]
      symm
      exact Fintype.sum_equiv (Equiv.prodCongr e.symm e.symm) _ _ fun p ↦ by
        rcases p with ⟨a, b⟩
        simp [Equiv.prodCongr_apply, Prod.map]
    have hrhs : quadVectorField A H (0 : Matrix (nR ⊕ nF) (Fin 0 ⊕ Fin 0) ℝ) 0
        (coupledLift VR (xHatR t) (xF t)) (splitState (0 : Fin 0 → ℝ) (0 : Fin 0 → ℝ)) idx =
        (ν / dz ^ 2) * (coupledLift VR (xHatR t) (xF t) (e.symm (e idx - 1)) -
            2 * coupledLift VR (xHatR t) (xF t) idx +
            coupledLift VR (xHatR t) (xF t) (e.symm (e idx + 1))) +
          c * coupledLift VR (xHatR t) (xF t) idx *
            ((coupledLift VR (xHatR t) (xF t) (e.symm (e idx + 1)) -
              coupledLift VR (xHatR t) (xF t) (e.symm (e idx - 1))) / (2 * dz)) := by
      rw [quadVectorField_apply, hA, hH]
      simpa [quadVectorField_apply] using heq
    rw [hrhs]
    exact htraj t ht idx
  have hgal := isCoupledQuadTrajectoryOn_galerkin_of_coupledLift VR hVR A H
    (0 : Matrix nR (Fin 0) ℝ) (0 : Matrix nF (Fin 0) ℝ) 0
    (uR := fun _ ↦ 0) (uF := fun _ ↦ 0)
    (by simpa [Matrix.fromBlocks_zero] using hsub)
  simp only [Matrix.mul_zero, Matrix.mulVec_zero, Pi.zero_apply] at hgal
  dsimp only [Ahat, Hhat]
  exact hgal

end SemiDiscreteBurgers

/-! ### 3. Benchmark discretization parameters, speedup, and Appendix A interface position -/

section BenchmarkAndAppendix

/-- **1D Burgers' benchmark consistency (`lines 791–816`)**: verifies the spatial/temporal grid
dimensions (`n = 500`, `n_T = 720`, `n_train = 360`), domain split (`n_R = 250`, `n_F = 250`,
`r = 10` giving `25×` ROM reduction), and online speedup `≈ 1.22` (`1.219 < speedup < 1.22`). -/
theorem burgersBenchmarkParameters_valid :
    (500 : ℝ) * 0.02 = 10 ∧
      (720 : ℝ) * 0.025 = 18 ∧
      (360 : ℝ) * 0.025 = 9 ∧
      (250 : ℕ) / 10 = 25 ∧
      (1.219 : ℝ) < onlineCostFom 500 3 1 2 / onlineCostCoupled 250 10 2 3 1 2 ∧
      onlineCostFom 500 3 1 2 / onlineCostCoupled 250 10 2 3 1 2 < 1.22 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    burgers_onlineSpeedup_bounds one_pos⟩

/-- **Appendix A (`\label{appendix:app}`, `\label{fig:burg_param}`)**: increasing the interface
position `a` (which reduces the sFOM DOF count from `nF₂` to `nF₁ < nF₂` while keeping `n, r,
nI, s, nt, k` fixed) strictly decreases the online cost ratio
`onlineCostCoupled / onlineCostFom`. -/
theorem burgers_interface_cost_strictAnti {nF₁ nF₂ n s nt : ℝ} (hnF : nF₁ < nF₂)
    (r nI : ℝ) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    onlineCostCoupled nF₁ r nI s nt k / onlineCostFom n s nt k <
      onlineCostCoupled nF₂ r nI s nt k / onlineCostFom n s nt k :=
  onlineCostCoupled_div_onlineCostFom_strictMono_nF hnF r nI hn hs hnt k

end BenchmarkAndAppendix

end Papers.arxiv_2501_04400
