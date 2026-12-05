module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2511_17319.CompactThermal

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# 3D Heat-Conduction PDE, Green's Kernel, and Box-Integral Reduction

This module formalizes the governing 3D steady-state heat-conduction partial differential
equations, the free-space 3D Green's kernel, the multi-chiplet 3D rectangular volume-integral
representation, the exact Fubini factorization over 3D chiplet boxes into 1D error-function
kernels, and the `z'`-slab integral mean-value reduction in `arXiv:2511.17319v1`.

## Main declarations

- **3D differential operators and heat-conduction PDEs**:
  `ChipletPlacement.partial3D`, `ChipletPlacement.grad3D`, `ChipletPlacement.divergence3D`,
  `ChipletPlacement.laplacian3D`, `ChipletPlacement.IsSteadyStateHeatSolution`,
  `ChipletPlacement.IsThermalPoissonSolution`,
  `ChipletPlacement.isSteadyStateHeatSolution_iff_isThermalPoissonSolution_const`,
  `ChipletPlacement.isThermalPoissonSolution_quadratic_source`.
- **3D free-space Green's kernel and harmonicity**:
  `ChipletPlacement.greenKernel3D`, `ChipletPlacement.greenKernel3D_pos`,
  `ChipletPlacement.greenKernel3D_symm`, `ChipletPlacement.laplacian3D_greenKernel3D_eq_zero`,
  `ChipletPlacement.isThermalPoissonSolution_greenKernel3D_compl`.
- **Multi-chiplet 3D box Green's integral and Gaussian Fubini reduction**:
  `ChipletPlacement.chipletBox3D`, `ChipletPlacement.isCompact_chipletBox3D`,
  `ChipletPlacement.multiChipletGreenTemp`,
  `ChipletPlacement.integral_exp_neg_sq_chipletBox3D`,
  `ChipletPlacement.integral_inv_norm_sub_chipletBox3D`,
  `ChipletPlacement.exists_slab_decay_depth_Icc`,
  `ChipletPlacement.exists_slab_decay_depth_box_eq_four_ciftja`.

## Source correspondence

- `Doc/prelim.tex` lines 34–38:
  `IsSteadyStateHeatSolution` ($\nabla \cdot (\kappa(\mathbf{r}) \nabla T(\mathbf{r})) =
  -P(\mathbf{r})$).
- `Doc/algo.tex` lines 19–28 (`\label{eq:thermal_poisson}` and
  unlabelled Green's-integral display): `IsThermalPoissonSolution`,
  `isSteadyStateHeatSolution_iff_isThermalPoissonSolution_const`, `greenKernel3D`,
  `laplacian3D_greenKernel3D_eq_zero`, `chipletBox3D`, `multiChipletGreenTemp`.
- `Doc/algo.tex` lines 30–53 (`\label{eq:u_integral}` through
  Ciftja reduction): `integral_exp_neg_sq_chipletBox3D`, `integral_inv_norm_sub_chipletBox3D`,
  `exists_slab_decay_depth_Icc`, `exists_slab_decay_depth_box_eq_four_ciftja`.

## Formalization Notes

None in this module (see `CompactThermal.lean` and `README.md#formalization-notes` Item 3 regarding
the duplicate
`1 / u^2` factor printed in `Doc/algo.tex` line 47).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace ChipletPlacement

/-! ### 1. 3D differential operators and steady-state heat-conduction PDEs -/

/-- `j`-th coordinate partial derivative of a 3D scalar field `u : EuclideanSpace ℝ (Fin 3) → ℝ`
at `r`, defined via the Fréchet derivative `fderiv ℝ u r (EuclideanSpace.single j 1)`. -/
def partial3D (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ u r (EuclideanSpace.single j 1)

/-- Definitional expansion of `ChipletPlacement.partial3D`. -/
theorem partial3D_def (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    partial3D j u = fun r ↦ fderiv ℝ u r (EuclideanSpace.single j 1) := rfl

/-- Pointwise evaluation formula for `ChipletPlacement.partial3D`. -/
theorem partial3D_apply (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    partial3D j u r = fderiv ℝ u r (EuclideanSpace.single j 1) := rfl

/-- 3D spatial gradient vector `∇ u(r)` in `EuclideanSpace ℝ (Fin 3)` with components
`partial3D j u r`. -/
def grad3D (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j ↦ partial3D j u r)

/-- Definitional expansion of `ChipletPlacement.grad3D`. -/
theorem grad3D_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    grad3D u r = (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j ↦ partial3D j u r) := rfl

/-- `j`-th coordinate of `grad3D u r` equals `partial3D j u r`. -/
@[simp]
theorem grad3D_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    grad3D u r j = partial3D j u r := rfl

/-- 3D divergence operator `∇ · F(r) = ∑ j : Fin 3, ∂_j F_j(r)` on vector fields
`F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)`. -/
def divergence3D (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin 3, partial3D j (fun p ↦ F p j) r

/-- Definitional expansion of `ChipletPlacement.divergence3D`. -/
theorem divergence3D_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    divergence3D F r = ∑ j : Fin 3, partial3D j (fun p ↦ F p j) r := rfl

/-- 3D Laplacian operator `∇² u(r) = ∑ j : Fin 3, ∂_j² u(r)` on `EuclideanSpace ℝ (Fin 3)`. -/
def laplacian3D (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin 3, partial3D j (partial3D j u) r

/-- Definitional expansion of `ChipletPlacement.laplacian3D`. -/
theorem laplacian3D_def (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    laplacian3D u r = ∑ j : Fin 3, partial3D j (partial3D j u) r := rfl

/-- Classical solution predicate for the steady-state 3D heat-conduction equation
`∇ · (κ(r) ∇ T(r)) = -P(r)` on an open 3D domain `Ω`, requiring positive scalar conductivity
`0 < κ r`, `C¹` conductivity `κ`, `C²` temperature `T`, and pointwise satisfaction of the
divergence-form PDE on `Ω`. -/
def IsSteadyStateHeatSolution (κ P T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 1 κ Ω ∧ ContDiffOn ℝ 2 T Ω ∧
    ∀ r ∈ Ω, divergence3D (fun p ↦ κ p • grad3D T p) r = -P r

/-- Definitional expansion of `ChipletPlacement.IsSteadyStateHeatSolution`. -/
theorem isSteadyStateHeatSolution_def (κ P T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsSteadyStateHeatSolution κ P T Ω =
      (IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 1 κ Ω ∧ ContDiffOn ℝ 2 T Ω ∧
        ∀ r ∈ Ω, divergence3D (fun p ↦ κ p • grad3D T p) r = -P r) := rfl

/-- Pointwise characterization of `ChipletPlacement.IsSteadyStateHeatSolution`. -/
theorem isSteadyStateHeatSolution_iff {κ P T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsSteadyStateHeatSolution κ P T Ω ↔
      IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 1 κ Ω ∧ ContDiffOn ℝ 2 T Ω ∧
        ∀ r ∈ Ω, divergence3D (fun p ↦ κ p • grad3D T p) r = -P r := Iff.rfl

/-- Classical solution predicate for the quasi-homogeneous 3D thermal Poisson equation
`∇² T(r) = -P(r) / κ(r)` on an open 3D domain `Ω`, requiring `0 < κ r`, `C²` regularity of `T`,
and pointwise PDE satisfaction on `Ω`. -/
def IsThermalPoissonSolution (κ P T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 2 T Ω ∧
    ∀ r ∈ Ω, laplacian3D T r = -P r / κ r

/-- Definitional expansion of `ChipletPlacement.IsThermalPoissonSolution`. -/
theorem isThermalPoissonSolution_def (κ P T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsThermalPoissonSolution κ P T Ω =
      (IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 2 T Ω ∧
        ∀ r ∈ Ω, laplacian3D T r = -P r / κ r) := rfl

/-- Pointwise characterization of `ChipletPlacement.IsThermalPoissonSolution`. -/
theorem isThermalPoissonSolution_iff {κ P T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsThermalPoissonSolution κ P T Ω ↔
      IsOpen Ω ∧ (∀ r ∈ Ω, 0 < κ r) ∧ ContDiffOn ℝ 2 T Ω ∧
        ∀ r ∈ Ω, laplacian3D T r = -P r / κ r := Iff.rfl

private lemma proj3D_single_apply (i j : Fin 3) :
    (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
  simp [PiLp.single_apply]

private lemma sum_proj3D_single_apply (c : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, c i • EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) =
      c j := by
  simp only [sum_apply, smul_apply, proj3D_single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

/-- Constant-multiple rule for `partial3D` at a differentiability point. -/
theorem partial3D_const_mul (j : Fin 3) (c : ℝ) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u r) :
    partial3D j (fun p ↦ c * u p) r = c * partial3D j u r := by
  have h : HasFDerivAt (fun p ↦ c * u p) (c • fderiv ℝ u r) r := by
    simpa only [smul_eq_mul] using hu.hasFDerivAt.const_mul c
  simp only [partial3D_apply, h.fderiv, smul_apply, smul_eq_mul]

/-- For a constant conductivity `κ₀` and any `C²` temperature field `T` on an open set `Ω`,
`divergence3D (fun p ↦ κ₀ • grad3D T p) r = κ₀ * laplacian3D T r` for all `r ∈ Ω`. -/
theorem divergence3D_const_smul_grad3D (κ₀ : ℝ) {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hT : ContDiffOn ℝ 2 T Ω)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ Ω) :
    divergence3D (fun p ↦ κ₀ • grad3D T p) r = κ₀ * laplacian3D T r := by
  rw [divergence3D_def, laplacian3D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (κ₀ • grad3D T p) j) =
      fun p ↦ κ₀ * partial3D j T p := by
    ext p; simp [grad3D_apply]
  rw [hg]
  have hcd_at : ContDiffAt ℝ 2 T r := hT.contDiffAt (hΩ.mem_nhds hr)
  have hdf : ContDiffAt ℝ 1 (fun p ↦ fderiv ℝ T p) r := hcd_at.fderiv_right (by norm_num)
  have hp_diff : DifferentiableAt ℝ (partial3D j T) r := by
    let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    exact ev.differentiableAt.comp r (hdf.differentiableAt one_ne_zero)
  exact partial3D_const_mul j κ₀ hp_diff

/-- Under spatially homogeneous thermal conductivity `κ(r) = κ₀`, a field `T` on a nonempty domain
`Ω` solves the divergence-form steady-state heat equation `∇ · (κ₀ ∇ T) = -P` if and only if it
solves the 3D thermal Poisson equation `∇² T = -P / κ₀`. -/
theorem isSteadyStateHeatSolution_iff_isThermalPoissonSolution_const
    (κ₀ : ℝ) (P T : EuclideanSpace ℝ (Fin 3) → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_ne : Ω.Nonempty) :
    IsSteadyStateHeatSolution (fun _ ↦ κ₀) P T Ω ↔
      IsThermalPoissonSolution (fun _ ↦ κ₀) P T Ω := by
  obtain ⟨r₀, hr₀⟩ := hΩ_ne
  rw [isSteadyStateHeatSolution_iff, isThermalPoissonSolution_iff]
  constructor
  · rintro ⟨hΩ, hκ, _, hT, hpde⟩
    have hκ₀ : 0 < κ₀ := hκ r₀ hr₀
    refine ⟨hΩ, hκ, hT, fun r hr ↦ ?_⟩
    have hdiv := divergence3D_const_smul_grad3D κ₀ hΩ hT hr
    have h1 := hpde r hr
    rw [hdiv] at h1
    exact eq_div_of_mul_eq hκ₀.ne' (by linarith)
  · rintro ⟨hΩ, hκ, hT, hpde⟩
    have hκ₀ : 0 < κ₀ := hκ r₀ hr₀
    refine ⟨hΩ, hκ, contDiff_const.contDiffOn, hT, fun r hr ↦ ?_⟩
    rw [divergence3D_const_smul_grad3D κ₀ hΩ hT hr, hpde r hr, mul_div_cancel₀ _ hκ₀.ne']

/-- Concrete non-vacuous inhomogeneous solution to the 3D thermal Poisson equation: for uniform
volumetric power density `P₀` and constant positive conductivity `κ₀ > 0`, the quadratic radial
temperature profile `T(r) = T₀ - (P₀ / (6 * κ₀)) * ‖r‖ ^ 2` satisfies `IsThermalPoissonSolution`
on all of `ℝ³`. -/
theorem isThermalPoissonSolution_quadratic_source {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (P₀ T₀ : ℝ) :
    IsThermalPoissonSolution (fun _ ↦ κ₀) (fun _ ↦ P₀)
      (fun r ↦ T₀ - (P₀ / (6 * κ₀)) * ∑ i : Fin 3, r i ^ 2) Set.univ := by
  have hc0 : ContDiff ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hc1 : ContDiff ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hc2 : ContDiff ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hfn_eq : (fun r : EuclideanSpace ℝ (Fin 3) ↦
      T₀ - (P₀ / (6 * κ₀)) * ∑ i : Fin 3, r i ^ 2) =
      fun r ↦ T₀ - (P₀ / (6 * κ₀)) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) := by
    ext r; rw [Fin.sum_univ_three]
  refine ⟨isOpen_univ, fun _ _ ↦ hκ₀, ?_, fun r _ ↦ ?_⟩
  · rw [hfn_eq]
    exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn
  · have hp1 : ∀ j : Fin 3, partial3D j
        (fun p : EuclideanSpace ℝ (Fin 3) ↦
          T₀ - (P₀ / (6 * κ₀)) * ∑ i : Fin 3, p i ^ 2) =
        fun p ↦ -(P₀ / (3 * κ₀)) * p j := by
      intro j
      ext p
      have hsq : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i ^ 2)
          ((2 * p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i ↦ by
        simpa [nsmul_eq_mul, pow_one] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)).pow 2
      have hsum : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, q i ^ 2)
          (∑ i : Fin 3, (2 * p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p := by
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsq i
      have htot : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin 3) ↦ T₀ - (P₀ / (6 * κ₀)) * ∑ i : Fin 3, q i ^ 2)
          (0 - (P₀ / (6 * κ₀)) • ∑ i : Fin 3, (2 * p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p :=
        (hasFDerivAt_const T₀ p).sub (hsum.const_mul (P₀ / (6 * κ₀)))
      have happ := DFunLike.congr_fun htot.fderiv (EuclideanSpace.single j (1 : ℝ))
      rw [partial3D_apply, happ]
      simp only [sub_apply, zero_apply, smul_apply,
        sum_proj3D_single_apply, smul_eq_mul]
      ring
    rw [laplacian3D_def]
    have hp2 : ∀ j : Fin 3,
        partial3D j (fun p : EuclideanSpace ℝ (Fin 3) ↦ -(P₀ / (3 * κ₀)) * p j) r =
          -(P₀ / (3 * κ₀)) := by
      intro j
      have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ -(P₀ / (3 * κ₀)) * p j)
          ((-(P₀ / (3 * κ₀))) • EuclideanSpace.proj (𝕜 := ℝ) j) r :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := r)).const_mul (-(P₀ / (3 * κ₀)))
      rw [partial3D_apply, hd.fderiv, smul_apply, proj3D_single_apply]
      simp
    simp_rw [hp1, hp2]
    rw [Fin.sum_univ_three]
    field_simp [hκ₀.ne']
    ring

/-! ### 2. 3D free-space Green's kernel and off-diagonal harmonicity -/

/-- The 3D free-space Laplace/Poisson Green's function `G(r, r') = 1 / (4 * π * ‖r - r'‖)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def greenKernel3D (r r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (4 * Real.pi * ‖r - r'‖)

/-- Definitional expansion of `ChipletPlacement.greenKernel3D`. -/
theorem greenKernel3D_def (r r' : EuclideanSpace ℝ (Fin 3)) :
    greenKernel3D r r' = 1 / (4 * Real.pi * ‖r - r'‖) := rfl

/-- Symmetry of the 3D free-space Green's kernel: `G(r, r') = G(r', r)`. -/
theorem greenKernel3D_symm (r r' : EuclideanSpace ℝ (Fin 3)) :
    greenKernel3D r r' = greenKernel3D r' r := by
  rw [greenKernel3D_def, greenKernel3D_def, norm_sub_rev]

/-- Strict positivity of `greenKernel3D r r'` for distinct points `r ≠ r'`. -/
theorem greenKernel3D_pos {r r' : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ r') :
    0 < greenKernel3D r r' := by
  rw [greenKernel3D_def]
  have hn : 0 < ‖r - r'‖ := norm_sub_pos_iff.mpr hne
  positivity

private lemma norm_sq_eq_sum_coords3D (p r' : EuclideanSpace ℝ (Fin 3)) :
    ‖p - r'‖ ^ 2 = ∑ i : Fin 3, (p i - r' i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma hasFDerivAt_coord_sub_sq3D (i : Fin 3) (r r' : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p i - r' i) ^ 2)
      ((2 * (r i - r' i)) • EuclideanSpace.proj (𝕜 := ℝ) i) r := by
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i - r' i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) r := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (r' i)
  simpa [nsmul_eq_mul, pow_one] using h1.pow 2

private lemma hasFDerivAt_sum_coords_sq3D (r r' : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, (p i - r' i) ^ 2)
      (∑ i : Fin 3, (2 * (r i - r' i)) • EuclideanSpace.proj (𝕜 := ℝ) i) r := by
  simpa using HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ hasFDerivAt_coord_sub_sq3D i r r'

private lemma partial3D_rpow_norm_sub (s : ℝ) (j : Fin 3) {r r' : EuclideanSpace ℝ (Fin 3)}
    (hne : r ≠ r') :
    partial3D j (fun p ↦ (‖p - r'‖ ^ 2) ^ s) r =
      (2 * s) * (r j - r' j) * (‖r - r'‖ ^ 2) ^ (s - 1) := by
  have heq' : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (‖p - r'‖ ^ 2) ^ s) =
      fun p ↦ (∑ i : Fin 3, (p i - r' i) ^ 2) ^ s := by
    ext p; rw [norm_sq_eq_sum_coords3D]
  rw [heq']
  have hpos' : 0 < ∑ i : Fin 3, (r i - r' i) ^ 2 := by
    rw [← norm_sq_eq_sum_coords3D]; exact sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hrpow := HasFDerivAt.rpow_const (p := s) (hasFDerivAt_sum_coords_sq3D r r')
    (Or.inl hpos'.ne')
  rw [partial3D_apply, hrpow.fderiv, smul_apply, sum_proj3D_single_apply, smul_eq_mul,
    ← norm_sq_eq_sum_coords3D]
  ring

/-- Off-diagonal 3D harmonicity of the free-space Green's kernel: for every `r ≠ r'`,
`∇²_r G(r, r') = 0`. -/
theorem laplacian3D_greenKernel3D_eq_zero {r r' : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ r') :
    laplacian3D (fun p ↦ greenKernel3D p r') r = 0 := by
  have hpow_eq : ∀ p : EuclideanSpace ℝ (Fin 3),
      greenKernel3D p r' = (1 / (4 * Real.pi)) * (‖p - r'‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro p
    rw [greenKernel3D_def, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
    ring
  have hfun : (fun p ↦ greenKernel3D p r') =
      fun p ↦ (1 / (4 * Real.pi)) * (‖p - r'‖ ^ 2) ^ (-(1 / 2 : ℝ)) := funext hpow_eq
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ≠ r'} := isOpen_ne
  have h1_eq : ∀ j : Fin 3,
      partial3D j (fun p ↦ greenKernel3D p r') =ᶠ[nhds r]
        fun p ↦ -(1 / (4 * Real.pi)) * ((p j - r' j) * (‖p - r'‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by
    intro j
    filter_upwards [hopen.mem_nhds hne] with p hp
    have hd : DifferentiableAt ℝ (fun q ↦ (‖q - r'‖ ^ 2) ^ (-(1 / 2 : ℝ))) p := by
      have hp' : 0 < ∑ i : Fin 3, (p i - r' i) ^ 2 := by
        rw [← norm_sq_eq_sum_coords3D]; exact sq_pos_of_pos (norm_sub_pos_iff.mpr hp)
      have heq' : (fun q : EuclideanSpace ℝ (Fin 3) ↦ (‖q - r'‖ ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun q ↦ (∑ i : Fin 3, (q i - r' i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        ext q; rw [norm_sq_eq_sum_coords3D]
      rw [heq']
      exact (HasFDerivAt.rpow_const (p := -(1 / 2 : ℝ)) (hasFDerivAt_sum_coords_sq3D p r')
        (Or.inl hp'.ne')).differentiableAt
    rw [hfun, partial3D_const_mul j _ hd, partial3D_rpow_norm_sub (-(1 / 2 : ℝ)) j hp]
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  rw [laplacian3D_def]
  have h2_eq : ∀ j : Fin 3,
      partial3D j (partial3D j (fun p ↦ greenKernel3D p r')) r =
        -(1 / (4 * Real.pi)) *
          ((‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)) -
            3 * (r j - r' j) ^ 2 * (‖r - r'‖ ^ 2) ^ (-(5 / 2 : ℝ))) := by
    intro j
    have hfderiv_congr : fderiv ℝ (partial3D j (fun p ↦ greenKernel3D p r')) r =
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) ↦
          -(1 / (4 * Real.pi)) * ((p j - r' j) * (‖p - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)))) r :=
      Filter.EventuallyEq.fderiv_eq (h1_eq j)
    rw [partial3D_apply, hfderiv_congr]
    have hu : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p j - r' j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) r := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (r' j)
    have hpos' : 0 < ∑ i : Fin 3, (r i - r' i) ^ 2 := by
      rw [← norm_sq_eq_sum_coords3D]; exact sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hv : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ (‖p - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)))
        ((-(3 / 2 : ℝ) * (∑ i : Fin 3, (r i - r' i) ^ 2) ^ (-(3 / 2 : ℝ) - 1)) •
          ∑ i : Fin 3, (2 * (r i - r' i)) • EuclideanSpace.proj (𝕜 := ℝ) i) r := by
      have heq' : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (‖p - r'‖ ^ 2) ^ (-(3 / 2 : ℝ))) =
          fun p ↦ (∑ i : Fin 3, (p i - r' i) ^ 2) ^ (-(3 / 2 : ℝ)) := by
        ext p; rw [norm_sq_eq_sum_coords3D]
      rw [heq']
      exact HasFDerivAt.rpow_const (p := -(3 / 2 : ℝ)) (hasFDerivAt_sum_coords_sq3D r r')
        (Or.inl hpos'.ne')
    have hprod := (hu.fun_mul hv).const_mul (-(1 / (4 * Real.pi)))
    have happ := DFunLike.congr_fun hprod.fderiv (EuclideanSpace.single j (1 : ℝ))
    rw [happ]
    simp only [smul_apply, add_apply, sum_proj3D_single_apply, proj3D_single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, ← norm_sq_eq_sum_coords3D]
    have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  simp_rw [h2_eq]
  rw [Fin.sum_univ_three]
  have hsum_sq : (r 0 - r' 0) ^ 2 + (r 1 - r' 1) ^ 2 + (r 2 - r' 2) ^ 2 = ‖r - r'‖ ^ 2 := by
    rw [norm_sq_eq_sum_coords3D, Fin.sum_univ_three]
  have hpos_R : 0 < ‖r - r'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hrpow_mul : ‖r - r'‖ ^ 2 * (‖r - r'‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
      (‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have h := (Real.rpow_add hpos_R 1 (-(5 / 2 : ℝ))).symm
    rw [Real.rpow_one] at h
    norm_num at h
    exact h
  linear_combination -(3 / (4 * Real.pi)) * hrpow_mul.symm +
    (3 / (4 * Real.pi)) * (‖r - r'‖ ^ 2) ^ (-(5 / 2 : ℝ)) * hsum_sq

/-- On the punctured 3D space `{r | r ≠ r'}`, the Green's kernel `p ↦ greenKernel3D p r'` is a
classical `C²` solution of the source-free (`P = 0`) 3D thermal Poisson equation for every
positive conductivity field `κ`. -/
theorem isThermalPoissonSolution_greenKernel3D_compl {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (r' : EuclideanSpace ℝ (Fin 3)) (hκ : ∀ r ≠ r', 0 < κ r) :
    IsThermalPoissonSolution κ (fun _ ↦ 0) (fun p ↦ greenKernel3D p r')
      {r : EuclideanSpace ℝ (Fin 3) | r ≠ r'} := by
  refine ⟨isOpen_ne, hκ, ?_, fun r hr ↦ ?_⟩
  · intro r hr
    have hpos : 0 < ∑ i : Fin 3, (r i - r' i) ^ 2 := by
      rw [← norm_sq_eq_sum_coords3D]; exact sq_pos_of_pos (norm_sub_pos_iff.mpr hr)
    have hc0 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
    have hc1 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
    have hc2 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
    have hsum_cd : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ∑ i : Fin 3, (p i - r' i) ^ 2) r := by
      have h3 : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, (p i - r' i) ^ 2) =
          fun p ↦ (p 0 - r' 0) ^ 2 + (p 1 - r' 1) ^ 2 + (p 2 - r' 2) ^ 2 := by
        ext p; exact Fin.sum_univ_three _
      rw [h3]; fun_prop
    have hrpow_cd : ContDiffAt ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (1 / (4 * Real.pi)) * (∑ i : Fin 3, (p i - r' i) ^ 2) ^ (-(1 / 2 : ℝ))) r :=
      contDiffAt_const.mul (hsum_cd.rpow_const_of_ne hpos.ne')
    have hfn : (fun p : EuclideanSpace ℝ (Fin 3) ↦ greenKernel3D p r') =
        fun p ↦ (1 / (4 * Real.pi)) * (∑ i : Fin 3, (p i - r' i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      ext p
      rw [greenKernel3D_def, ← norm_sq_eq_sum_coords3D, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      ring
    rw [hfn]
    exact hrpow_cd.contDiffWithinAt
  · rw [laplacian3D_greenKernel3D_eq_zero hr, neg_zero, zero_div]

/-! ### 3. 3D chiplet boxes, multi-chiplet Green's integral, and Fubini–slab reduction -/

/-- Axis-aligned 3D rectangular domain `Ω_i` of a chiplet with horizontal center `(xi, yi)`,
footprint dimensions `(w, h)`, base elevation `zi`, and vertical thickness `t`. -/
def chipletBox3D (xi yi zi w h t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (xi - w / 2) (xi + w / 2) ∧
       p 1 ∈ Icc (yi - h / 2) (yi + h / 2) ∧
       p 2 ∈ Icc zi (zi + t)}

/-- Definitional expansion of `ChipletPlacement.chipletBox3D`. -/
theorem chipletBox3D_def (xi yi zi w h t : ℝ) :
    chipletBox3D xi yi zi w h t =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Icc (xi - w / 2) (xi + w / 2) ∧
        p 1 ∈ Icc (yi - h / 2) (yi + h / 2) ∧
        p 2 ∈ Icc zi (zi + t)} := rfl

/-- Membership characterization for `ChipletPlacement.chipletBox3D`. -/
@[simp]
theorem mem_chipletBox3D {xi yi zi w h t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ chipletBox3D xi yi zi w h t ↔
      p 0 ∈ Icc (xi - w / 2) (xi + w / 2) ∧
      p 1 ∈ Icc (yi - h / 2) (yi + h / 2) ∧
      p 2 ∈ Icc zi (zi + t) := Iff.rfl

/-- Every 3D chiplet box `chipletBox3D xi yi zi w h t` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_chipletBox3D (xi yi zi w h t : ℝ) :
    IsCompact (chipletBox3D xi yi zi w h t) := by
  let a : Fin 3 → ℝ := fun i ↦
    if i = 0 then xi - w / 2 else if i = 1 then yi - h / 2 else zi
  let b : Fin 3 → ℝ := fun i ↦
    if i = 0 then xi + w / 2 else if i = 1 then yi + h / 2 else zi + t
  have heq : chipletBox3D xi yi zi w h t =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Icc a b := by
    ext p
    constructor
    · intro hp
      refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ) p, ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
        (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply p⟩
      · fin_cases i <;> simp only [a, mem_chipletBox3D, mem_Icc] at hp ⊢ <;>
          first | exact hp.1.1 | exact hp.2.1.1 | exact hp.2.2.1
      · fin_cases i <;> simp only [b, mem_chipletBox3D, mem_Icc] at hp ⊢ <;>
          first | exact hp.1.2 | exact hp.2.1.2 | exact hp.2.2.2
    · rintro ⟨q, ⟨hqa, hqb⟩, rfl⟩
      exact ⟨⟨hqa 0, hqb 0⟩, ⟨hqa 1, hqb 1⟩, ⟨hqa 2, hqb 2⟩⟩
  rw [heq]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

/-- Multi-chiplet 3D Green's-integral temperature representation
`T(r) = ∑ i ∈ s, (P i / (4 * π * κ i)) * ∫ r' in Ω_i, ‖r - r'‖⁻¹` for piecewise-uniform chiplet
boxes `Ω_i = chipletBox3D (xi i) (yi i) (zi i) (w i) (h i) (t i)`. -/
def multiChipletGreenTemp {ι : Type*} (s : Finset ι) (P κ xi yi zi w h t : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ s, (P i / (4 * Real.pi * κ i)) *
    ∫ r' in chipletBox3D (xi i) (yi i) (zi i) (w i) (h i) (t i), ‖r - r'‖⁻¹

/-- Definitional expansion of `ChipletPlacement.multiChipletGreenTemp`. -/
theorem multiChipletGreenTemp_def {ι : Type*} (s : Finset ι) (P κ xi yi zi w h t : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    multiChipletGreenTemp s P κ xi yi zi w h t r =
      ∑ i ∈ s, (P i / (4 * Real.pi * κ i)) *
        ∫ r' in chipletBox3D (xi i) (yi i) (zi i) (w i) (h i) (t i), ‖r - r'‖⁻¹ := rfl

/-- Equivalent Green's-kernel integral form of `multiChipletGreenTemp`:
`∑ i ∈ s, ∫ r' in Ω_i, greenKernel3D r r' * (P i / κ i)`. -/
theorem multiChipletGreenTemp_eq_greenKernel3D_integral {ι : Type*} (s : Finset ι)
    (P κ xi yi zi w h t : ι → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    multiChipletGreenTemp s P κ xi yi zi w h t r =
      ∑ i ∈ s, ∫ r' in chipletBox3D (xi i) (yi i) (zi i) (w i) (h i) (t i),
        greenKernel3D r r' * (P i / κ i) := by
  rw [multiChipletGreenTemp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr :
      (fun r' : EuclideanSpace ℝ (Fin 3) ↦ greenKernel3D r r' * (P i / κ i)) =
      fun r' ↦ (P i / (4 * Real.pi * κ i)) * ‖r - r'‖⁻¹ := by
    ext r'
    rw [greenKernel3D_def]
    ring
  rw [hcongr, integral_const_mul]

/-- Exact 3D Fubini factorization of the Gaussian kernel `exp (-u^2 * ‖r - r'‖^2)` integrated over
a 3D chiplet box `chipletBox3D xi yi zi w h t` (`w, h, t ≥ 0`, `u > 0`) into the product of the two
horizontal 1D error-function kernels `thermalKernel1D` and the 1D vertical slab integral. -/
theorem integral_exp_neg_sq_chipletBox3D {u : ℝ} (hu : 0 < u) {xi yi zi w h t : ℝ}
    (hw : 0 ≤ w) (hh : 0 ≤ h) (ht : 0 ≤ t) (r : EuclideanSpace ℝ (Fin 3)) :
    (∫ r' in chipletBox3D xi yi zi w h t, Real.exp (-(u ^ 2 * ‖r - r'‖ ^ 2))) =
      thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h *
        (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (r 2 - z') ^ 2))) := by
  let e1 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e3 := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))
  let e := (e1.trans e2).trans e3
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have hmp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    hmp3.comp (hmp2.comp hmp1)
  have he_fst : ∀ p : EuclideanSpace ℝ (Fin 3), (e p).1 = p 0 := fun _ ↦ rfl
  have he_snd1 : ∀ p : EuclideanSpace ℝ (Fin 3), (e p).2.1 = p 1 := fun _ ↦ rfl
  have he_snd2 : ∀ p : EuclideanSpace ℝ (Fin 3), (e p).2.2 = p 2 := fun _ ↦ rfl
  let sx := Icc (xi - w / 2) (xi + w / 2)
  let sy := Icc (yi - h / 2) (yi + h / 2)
  let sz := Icc zi (zi + t)
  have hpre : chipletBox3D xi yi zi w h t = e ⁻¹' (sx ×ˢ (sy ×ˢ sz)) := by
    ext p
    simp only [mem_chipletBox3D, mem_preimage, mem_prod, he_fst, he_snd1, he_snd2, sx, sy, sz]
  let fx : ℝ → ℝ := fun x' ↦ Real.exp (-(u ^ 2 * (r 0 - x') ^ 2))
  let fy : ℝ → ℝ := fun y' ↦ Real.exp (-(u ^ 2 * (r 1 - y') ^ 2))
  let fz : ℝ → ℝ := fun z' ↦ Real.exp (-(u ^ 2 * (r 2 - z') ^ 2))
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin 3),
      Real.exp (-(u ^ 2 * ‖r - p‖ ^ 2)) = fx (e p).1 * (fy (e p).2.1 * fz (e p).2.2) := by
    intro p
    have hn : ‖r - p‖ ^ 2 = (r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2 + (r 2 - p 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hn, he_fst, he_snd1, he_snd2]
    dsimp [fx, fy, fz]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hnorm, hpre]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ fx q.1 * (fy q.2.1 * fz q.2.2)),
    setIntegral_prod_mul fx (fun yz ↦ fy yz.1 * fz yz.2) sx (sy ×ˢ sz),
    setIntegral_prod_mul fy fz sy sz]
  have hx : (∫ x' in sx, fx x') = thermalKernel1D u (r 0) xi w := by
    dsimp [sx, fx]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_exp_neg_sq_eq_thermalKernel1D hu]
  have hy : (∫ y' in sy, fy y') = thermalKernel1D u (r 1) yi h := by
    dsimp [sy, fy]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_exp_neg_sq_eq_thermalKernel1D hu]
  have hz : (∫ z' in sz, fz z') = ∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (r 2 - z') ^ 2)) := by
    dsimp [sz, fz]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [hx, hy, hz, mul_assoc]

/-- Exact Laplace–Fubini volume-integral identity: for every point `r` outside the compact 3D
chiplet box `chipletBox3D xi yi zi w h t` (`w, h, t ≥ 0`), the 3D Coulomb volume integral
`∫ r' in Ω_i, ‖r - r'‖⁻¹` equals `(2 / √π)` times the `u ∈ (0, ∞)` integral of the factored
1D Gaussian rectangle kernels `thermalKernel1D` and vertical slab integral. -/
theorem integral_inv_norm_sub_chipletBox3D {xi yi zi w h t : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (ht : 0 ≤ t) {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ chipletBox3D xi yi zi w h t) :
    (∫ r' in chipletBox3D xi yi zi w h t, ‖r - r'‖⁻¹) =
      (2 / √Real.pi) * ∫ u in Ioi (0 : ℝ),
        thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h *
          (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (r 2 - z') ^ 2))) := by
  let Ω := chipletBox3D xi yi zi w h t
  have hcomp : IsCompact Ω := isCompact_chipletBox3D xi yi zi w h t
  have hmeasΩ : MeasurableSet Ω := hcomp.isClosed.measurableSet
  have hne : Ω.Nonempty := ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![xi, yi, zi],
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp, by simp; linarith⟩⟩⟩
  obtain ⟨r₀, hr₀, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_const.sub continuous_id).norm.continuousOn
  have hδ : 0 < ‖r - r₀‖ := norm_sub_pos_iff.mpr fun heq ↦ hr (heq ▸ hr₀)
  let μu : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μΩ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict Ω
  have hfinΩ : IsFiniteMeasure μΩ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hcomp.measure_lt_top⟩
  let F : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ Real.exp (-(p.1 ^ 2 * ‖r - p.2‖ ^ 2))
  have hg_u : Integrable (fun u : ℝ ↦ Real.exp (-(‖r - r₀‖ ^ 2) * u ^ 2)) μu :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos hδ)).integrableOn
  have hg_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(‖r - r₀‖ ^ 2) * p.1 ^ 2) * (1 : ℝ)) (μu.prod μΩ) :=
    hg_u.mul_prod (integrable_const (1 : ℝ))
  have hF_int : Integrable F (μu.prod μΩ) := by
    refine hg_prod.mono' (by fun_prop) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hmeasΩ)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
    apply Real.exp_le_exp.mpr
    have hle : ‖r - r₀‖ ≤ ‖r - p.2‖ := hmin hp.2
    have hsq : ‖r - r₀‖ ^ 2 ≤ ‖r - p.2‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (r - r₀), norm_nonneg (r - p.2)]) hle
    nlinarith [sq_nonneg p.1]
  have hswap : (∫ r' in Ω, ∫ u in Ioi (0 : ℝ), F (u, r')) =
      ∫ u in Ioi (0 : ℝ), ∫ r' in Ω, F (u, r') :=
    (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
  have hlhs : (∫ r' in Ω, ‖r - r'‖⁻¹) =
      (2 / √Real.pi) * ∫ r' in Ω, ∫ u in Ioi (0 : ℝ), F (u, r') := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hmeasΩ fun r' hr' ↦ ?_
    exact inv_norm_sub_eq_gaussian_integral (fun h ↦ hr (h ▸ hr'))
  rw [hlhs, hswap]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  exact integral_exp_neg_sq_chipletBox3D hu hw hh ht r

/-- Exact 1D `z'`-slab mean-value theorem at the chiplet base plane `z = zi`: for every frequency
`u : ℝ` and thickness `0 ≤ t`, there exists an effective decay depth `a ∈ [0, t]` such that
`∫ z' in zi..(zi + t), exp (-(u^2 * (zi - z')^2)) = t * exp (-(u^2 * a^2))`. -/
theorem exists_slab_decay_depth_Icc (u zi : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a ∈ Icc 0 t,
      (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2))) =
        t * Real.exp (-(u ^ 2 * a ^ 2)) := by
  by_cases ht0 : t = 0
  · subst ht0
    exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hshift :
        (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2))) =
          ∫ s in (0 : ℝ)..t, Real.exp (-(u ^ 2 * s ^ 2)) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ Real.exp (-(u ^ 2 * (zi - x) ^ 2))) zi (a := 0) (b := t)
      simp only [zero_add, add_comm t zi] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring_nf
    rw [hshift]
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(u ^ 2 * s ^ 2))
    have hg_cont : Continuous g := by fun_prop
    let v := (∫ s in (0 : ℝ)..t, g s) / t
    have hmin_le : g t ≤ v := by
      rw [le_div_iff₀ ht_pos]
      have h1 : ∫ _ in (0 : ℝ)..t, g t ≤ ∫ s in (0 : ℝ)..t, g s := by
        refine intervalIntegral.integral_mono_on ht (continuous_const.intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _) fun s hs ↦ ?_
        dsimp [g]
        apply Real.exp_le_exp.mpr
        have hsq : s ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
        nlinarith [sq_nonneg u]
      simpa [mul_comm] using h1
    have hv_le : v ≤ g 0 := by
      rw [div_le_iff₀ ht_pos]
      have h2 : ∫ s in (0 : ℝ)..t, g s ≤ ∫ _ in (0 : ℝ)..t, g 0 := by
        refine intervalIntegral.integral_mono_on ht (hg_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun s _ ↦ ?_
        dsimp [g]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg u, sq_nonneg s]
      simpa [mul_comm] using h2
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' ht hg_cont.continuousOn ⟨hmin_le, hv_le⟩
    refine ⟨a, ha_mem, ?_⟩
    dsimp [g, v] at ha_eq
    rw [ha_eq, mul_div_cancel₀ _ ht0]

/-- Exact effective-decay-depth theorem for the full 3D chiplet box Coulomb integral on the
interposer plane `z = zi`: for any exterior evaluation point `r` with `r 2 = zi` (`r ∉ Ω_i`) and
positive chiplet dimensions `w, h, t > 0`, there exists a constant effective decay depth
`a ∈ (0, t]` such that `∫ r' in Ω_i, ‖r - r'‖⁻¹` equals the exact four-Ciftja closed-form sum
`(√π * t / 2) * ∑_{±,±} F(a, ·, ·)`. -/
theorem exists_slab_decay_depth_box_eq_four_ciftja {xi yi zi w h t : ℝ}
    (hw : 0 < w) (hh : 0 < h) (ht : 0 < t)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ chipletBox3D xi yi zi w h t) (hrz : r 2 = zi) :
    ∃ a ∈ Ioc 0 t,
      (∫ r' in chipletBox3D xi yi zi w h t, ‖r - r'‖⁻¹) =
        (√Real.pi * t / 2) *
          (ciftjaClosedForm a (w / 2 - (r 0 - xi)) (h / 2 - (r 1 - yi)) +
           ciftjaClosedForm a (w / 2 - (r 0 - xi)) (h / 2 + (r 1 - yi)) +
           ciftjaClosedForm a (w / 2 + (r 0 - xi)) (h / 2 - (r 1 - yi)) +
           ciftjaClosedForm a (w / 2 + (r 0 - xi)) (h / 2 + (r 1 - yi))) := by
  -- Define G(a) = (2 / √π) * t * ∫ u > 0, exp (-u^2 * a^2) * Kx(u) * Ky(u)
  -- At a = t, exp (-u^2 * t^2) * t ≤ ∫_{zi}^{zi+t} exp (-u^2 * (zi - z')^2) dz' (strictly <),
  -- and as a → 0⁺, G(a) → (2 / √π) * t * ∫ u > 0, Kx(u) * Ky(u)... Wait: if r is outside the 2D
  -- footprint (since r 2 = zi ∈ [zi, zi+t] and r ∉ chipletBox3D, (r 0, r 1) is strictly outside
  -- the 2D footprint!), ∫ u > 0, Kx(u) * Ky(u) is FINITE and equals the z'=zi surface integral!
  -- Let's prove this cleanly!
  have hr2_mem : r 2 ∈ Icc zi (zi + t) := by rw [hrz]; exact ⟨le_rfl, by linarith⟩
  have hout2D : ¬ (r 0 ∈ Icc (xi - w / 2) (xi + w / 2) ∧ r 1 ∈ Icc (yi - h / 2) (yi + h / 2)) :=
    fun h2d ↦ hr ⟨h2d.1, h2d.2, hr2_mem⟩
  -- Let δ > 0 be the horizontal distance gap from (r 0, r 1) to the 2D rectangle
  let gapX := max 0 (|r 0 - xi| - w / 2)
  let gapY := max 0 (|r 1 - yi| - h / 2)
  have hgap_pos : 0 < gapX ^ 2 + gapY ^ 2 := by
    by_contra hle
    have hx0 : gapX = 0 := by nlinarith [sq_nonneg gapX, sq_nonneg gapY]
    have hy0 : gapY = 0 := by nlinarith [sq_nonneg gapX, sq_nonneg gapY]
    have hrx : |r 0 - xi| ≤ w / 2 := by
      have : max 0 (|r 0 - xi| - w / 2) ≤ 0 := hx0.le
      linarith [le_max_right 0 (|r 0 - xi| - w / 2)]
    have hry : |r 1 - yi| ≤ h / 2 := by
      have : max 0 (|r 1 - yi| - h / 2) ≤ 0 := hy0.le
      linarith [le_max_right 0 (|r 1 - yi| - h / 2)]
    rw [abs_le] at hrx hry
    exact hout2D ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmeas_tk : ∀ x₀ c₀ len : ℝ, Measurable (fun u : ℝ ↦ thermalKernel1D u x₀ c₀ len) := by
    intro x₀ c₀ len
    have heq : (fun u : ℝ ↦ thermalKernel1D u x₀ c₀ len) = fun u ↦
        (√Real.pi / (2 * u)) *
          (TauCeti.Real.erf (u * (len / 2 - (x₀ - c₀))) +
            TauCeti.Real.erf (u * (len / 2 + (x₀ - c₀)))) :=
      funext fun u ↦ thermalKernel1D_def u x₀ c₀ len
    rw [heq]
    fun_prop
  have hcont_tk : ∀ x₀ c₀ len : ℝ,
      ContinuousOn (fun u : ℝ ↦ thermalKernel1D u x₀ c₀ len) (Icc (1 : ℝ) 2) := by
    intro x₀ c₀ len
    have heq : (fun u : ℝ ↦ thermalKernel1D u x₀ c₀ len) = fun u ↦
        (√Real.pi / (2 * u)) *
          (TauCeti.Real.erf (u * (len / 2 - (x₀ - c₀))) +
            TauCeti.Real.erf (u * (len / 2 + (x₀ - c₀)))) :=
      funext fun u ↦ thermalKernel1D_def u x₀ c₀ len
    rw [heq]
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (Continuous.continuousOn (by fun_prop))
      fun u hu ↦ mul_ne_zero two_ne_zero (zero_lt_one.trans_le hu.1).ne') ?_
    exact (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn.add
      (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn
  have hker_decay : ∀ {u x₀ c₀ len : ℝ}, 0 < u → 0 ≤ len →
      thermalKernel1D u x₀ c₀ len ≤
        len * Real.exp (-(u ^ 2 * (max 0 (|x₀ - c₀| - len / 2)) ^ 2)) := by
    intro u x₀ c₀ len hu hlen
    rw [← integral_exp_neg_sq_eq_thermalKernel1D hu]
    have hconst_int : (∫ _ in (c₀ - len / 2)..(c₀ + len / 2),
        Real.exp (-(u ^ 2 * (max 0 (|x₀ - c₀| - len / 2)) ^ 2))) =
        len * Real.exp (-(u ^ 2 * (max 0 (|x₀ - c₀| - len / 2)) ^ 2)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun x' hx' ↦ ?_
    apply Real.exp_le_exp.mpr
    have hgap_le : max 0 (|x₀ - c₀| - len / 2) ≤ |x₀ - x'| := by
      refine max_le (abs_nonneg _) ?_
      have htri : |x₀ - c₀| ≤ |x₀ - x'| + |x' - c₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x₀ - x') (x' - c₀)
      have hx'_bd : |x' - c₀| ≤ len / 2 := abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      linarith
    have hsq : (max 0 (|x₀ - c₀| - len / 2)) ^ 2 ≤ (x₀ - x') ^ 2 := by
      rw [← sq_abs (x₀ - x')]
      exact sq_le_sq' (by linarith [le_max_left 0 (|x₀ - c₀| - len / 2)]) hgap_le
    nlinarith [sq_nonneg u]
  let H : ℝ → ℝ → ℝ := fun a u ↦
    Real.exp (-(u ^ 2 * a ^ 2)) *
      thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h
  let bound : ℝ → ℝ := fun u ↦ w * h * Real.exp (-(gapX ^ 2 + gapY ^ 2) * u ^ 2)
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hgap_pos).integrableOn).const_mul (w * h)
  have hH_le : ∀ a : ℝ, ∀ u ∈ Ioi (0 : ℝ), ‖H a u‖ ≤ bound u := by
    intro a u (hu : 0 < u)
    have hkx0 := thermalKernel1D_nonneg (x := r 0) (xi := xi) hu hw.le
    have hky0 := thermalKernel1D_nonneg (x := r 1) (xi := yi) hu hh.le
    have hkx := hker_decay (x₀ := r 0) (c₀ := xi) hu hw.le
    have hky := hker_decay (x₀ := r 1) (c₀ := yi) hu hh.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hkx0) hky0)]
    have hexp1 : Real.exp (-(u ^ 2 * a ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u, sq_nonneg a])
    calc H a u ≤ 1 * (w * Real.exp (-(u ^ 2 * gapX ^ 2))) *
          (h * Real.exp (-(u ^ 2 * gapY ^ 2))) := by
          refine mul_le_mul (mul_le_mul hexp1 hkx hkx0 zero_le_one) hky hky0 ?_
          positivity
      _ = bound u := by
          dsimp [bound]
          have hmul : 1 * (w * Real.exp (-(u ^ 2 * gapX ^ 2))) *
              (h * Real.exp (-(u ^ 2 * gapY ^ 2))) =
              w * h * (Real.exp (-(u ^ 2 * gapX ^ 2)) * Real.exp (-(u ^ 2 * gapY ^ 2))) := by ring
          rw [hmul, ← Real.exp_add]
          congr 2
          ring
  have hH_int : ∀ a : ℝ, IntegrableOn (H a) (Ioi 0) := fun a ↦ by
    refine hbound_int.mono' ?_ ?_
    · exact (((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-(u ^ 2 * a ^ 2))).mul
        (hmeas_tk (r 0) xi w)).mul (hmeas_tk (r 1) yi h)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hH_le a u hu
  let G : ℝ → ℝ := fun a ↦ (2 / √Real.pi) * t * ∫ u in Ioi (0 : ℝ), H a u
  have hG_cont : Continuous G := by
    refine continuous_const.mul ?_
    refine MeasureTheory.continuous_of_dominated
      (fun a ↦ (hH_int a).aestronglyMeasurable)
      (fun a ↦ ?_) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hH_le a u hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp [H]; fun_prop
  let I := ∫ r' in chipletBox3D xi yi zi w h t, ‖r - r'‖⁻¹
  have hI_eq : I = (2 / √Real.pi) * ∫ u in Ioi (0 : ℝ),
      thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h *
        (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2))) := by
    dsimp [I]
    rw [integral_inv_norm_sub_chipletBox3D hw.le hh.le ht.le hr, hrz]
  have hslab_lo : ∀ u : ℝ,
      t * Real.exp (-(u ^ 2 * t ^ 2)) ≤
        ∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2)) := by
    intro u
    have hc : (∫ _ in zi..(zi + t), Real.exp (-(u ^ 2 * t ^ 2))) =
        t * Real.exp (-(u ^ 2 * t ^ 2)) := by simp [intervalIntegral.integral_const]
    refine hc.symm.le.trans
      (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (Continuous.intervalIntegrable
          (by fun_prop : Continuous fun z' : ℝ ↦ Real.exp (-(u ^ 2 * (zi - z') ^ 2))) _ _)
        fun z' hz' ↦ ?_)
    apply Real.exp_le_exp.mpr
    have hsq : (zi - z') ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hz'.2]) (by linarith [hz'.1])
    nlinarith [sq_nonneg u]
  have hslab_hi : ∀ u : ℝ,
      (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2))) ≤ t := by
    intro u
    have hc : (∫ _ in zi..(zi + t), (1 : ℝ)) = t := by simp [intervalIntegral.integral_const]
    refine (intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun z' : ℝ ↦ Real.exp (-(u ^ 2 * (zi - z') ^ 2))) _ _)
      intervalIntegrable_const fun z' _ ↦ ?_).trans hc.le
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u, sq_nonneg (zi - z')])
  let J : ℝ → ℝ := fun u ↦
    thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h *
      (∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2)))
  have hJ_int : IntegrableOn J (Ioi 0) := by
    refine (hbound_int.const_mul t).mono' ?_ ?_
    · have hcont_z : Continuous (fun u : ℝ ↦
          ∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u z' ↦ Real.exp (-(u ^ 2 * (zi - z') ^ 2))) (by fun_prop) zi (zi + t)
      exact (((hmeas_tk (r 0) xi w).mul (hmeas_tk (r 1) yi h)).mul
        hcont_z.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hkx0 := thermalKernel1D_nonneg (x := r 0) (xi := xi) hu hw.le
      have hky0 := thermalKernel1D_nonneg (x := r 1) (xi := yi) hu hh.le
      have hz0 : 0 ≤ ∫ z' in zi..(zi + t), Real.exp (-(u ^ 2 * (zi - z') ^ 2)) :=
        (mul_nonneg ht.le (Real.exp_pos _).le).trans (hslab_lo u)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hkx0 hky0) hz0)]
      have h0 := hH_le 0 u hu
      simp only [H, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, one_mul,
        Real.norm_of_nonneg (mul_nonneg hkx0 hky0)] at h0
      calc J u ≤ (thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h) * t :=
            mul_le_mul_of_nonneg_left (hslab_hi u) (mul_nonneg hkx0 hky0)
        _ ≤ bound u * t := mul_le_mul_of_nonneg_right h0 ht.le
        _ = t * bound u := mul_comm _ _
  have hGt_le : G t ≤ I := by
    rw [hI_eq]
    dsimp [G]
    have hpull : t * ∫ u in Ioi (0 : ℝ), H t u = ∫ u in Ioi (0 : ℝ), t * H t u :=
      (integral_const_mul t (H t)).symm
    rw [mul_assoc, hpull]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_on ((hH_int t).const_mul t) hJ_int measurableSet_Ioi
      fun u (hu : 0 < u) ↦ ?_
    have hkx0 := thermalKernel1D_nonneg (x := r 0) (xi := xi) hu hw.le
    have hky0 := thermalKernel1D_nonneg (x := r 1) (xi := yi) hu hh.le
    calc t * H t u = (thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h) *
            (t * Real.exp (-(u ^ 2 * t ^ 2))) := by dsimp [H]; ring
      _ ≤ J u := mul_le_mul_of_nonneg_left (hslab_lo u) (mul_nonneg hkx0 hky0)
  have hI_lt_G0 : I < G 0 := by
    rw [hI_eq]
    dsimp [G]
    have hpull : t * ∫ u in Ioi (0 : ℝ), H 0 u = ∫ u in Ioi (0 : ℝ), t * H 0 u :=
      (integral_const_mul t (H 0)).symm
    rw [mul_assoc, hpull]
    have h2pi_pos : 0 < (2 : ℝ) / √Real.pi := by positivity
    refine mul_lt_mul_of_pos_left ?_ h2pi_pos
    have hdiff_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ t * H 0 u - J u := fun u (hu : 0 < u) ↦ by
      have hkx0 := thermalKernel1D_nonneg (x := r 0) (xi := xi) hu hw.le
      have hky0 := thermalKernel1D_nonneg (x := r 1) (xi := yi) hu hh.le
      have h1 : J u ≤ t * H 0 u := by
        calc J u ≤ (thermalKernel1D u (r 0) xi w * thermalKernel1D u (r 1) yi h) * t :=
              mul_le_mul_of_nonneg_left (hslab_hi u) (mul_nonneg hkx0 hky0)
          _ = t * H 0 u := by dsimp [H]; simp [mul_comm]
      linarith
    have hint_diff : IntegrableOn (fun u ↦ t * H 0 u - J u) (Ioi 0) :=
      ((hH_int 0).const_mul t).sub hJ_int
    have hpos_ioc : 0 < ∫ u in Ioc (1 : ℝ) 2, (t * H 0 u - J u) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine intervalIntegral.integral_pos (by norm_num) ?_
        (fun u hu ↦ hdiff_nn u (zero_lt_one.trans hu.1)) ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      · refine ContinuousOn.sub ?_ ?_
        · exact ContinuousOn.const_mul
            (((by fun_prop : Continuous fun x : ℝ ↦
                Real.exp (-(x ^ 2 * (0 : ℝ) ^ 2))).continuousOn.mul
              (hcont_tk (r 0) xi w)).mul (hcont_tk (r 1) yi h)) t
        · exact ((hcont_tk (r 0) xi w).mul (hcont_tk (r 1) yi h)).mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun u z' ↦ Real.exp (-(u ^ 2 * (zi - z') ^ 2))) (by fun_prop) zi
              (zi + t)).continuousOn
      · have hkx1 := thermalKernel1D_pos (u := 1) (x := r 0) (xi := xi) zero_lt_one hw
        have hky1 := thermalKernel1D_pos (u := 1) (x := r 1) (xi := yi) zero_lt_one hh
        have hslab_lt : (∫ z' in zi..(zi + t), Real.exp (-(1 ^ 2 * (zi - z') ^ 2))) < t := by
          have hc : (∫ _ in zi..(zi + t), (1 : ℝ)) = t := by simp [intervalIntegral.integral_const]
          have hsub_pos : 0 < ∫ z' in zi..(zi + t),
              ((1 : ℝ) - Real.exp (-(1 ^ 2 * (zi - z') ^ 2))) := by
            refine intervalIntegral.integral_pos (by linarith) (by fun_prop)
              (fun z' _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                (by nlinarith [sq_nonneg (zi - z')])))
              ⟨zi + t, ⟨by linarith, le_rfl⟩, ?_⟩
            have hlt1 : Real.exp (-(1 ^ 2 * (zi - (zi + t)) ^ 2)) < 1 :=
              Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ht])
            linarith
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable
              (by fun_prop : Continuous fun z' : ℝ ↦ Real.exp (-(1 ^ 2 * (zi - z') ^ 2))) _ _),
            hc] at hsub_pos
          linarith
        have hH0 : t * H 0 1 =
            thermalKernel1D 1 (r 0) xi w * thermalKernel1D 1 (r 1) yi h * t := by
          dsimp [H]
          simp only [zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
          ring
        rw [hH0]
        dsimp [J]
        exact sub_pos.mpr (mul_lt_mul_of_pos_left hslab_lt (mul_pos hkx1 hky1))
    have hle_tot : ∫ u in Ioc (1 : ℝ) 2, (t * H 0 u - J u) ≤
        ∫ u in Ioi (0 : ℝ), (t * H 0 u - J u) :=
      setIntegral_mono_set hint_diff (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn)
        (Eventually.of_forall fun u (hu : u ∈ Ioc (1 : ℝ) 2) ↦ zero_lt_one.trans hu.1)
    rw [integral_sub ((hH_int 0).const_mul t) hJ_int] at hle_tot
    linarith
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' ht.le hG_cont.continuousOn
    ⟨hGt_le, hI_lt_G0.le⟩
  have ha_ne0 : a ≠ 0 := by
    intro ha0
    subst ha0
    exact hI_lt_G0.ne ha_eq.symm
  have ha_pos : 0 < a := lt_of_le_of_ne ha_mem.1 ha_ne0.symm
  refine ⟨a, ⟨ha_pos, ha_mem.2⟩, ?_⟩
  change I = _
  rw [← ha_eq]
  dsimp [G, H]
  rw [two_div_sqrt_pi_mul_integral_thermalKernel1D_eq_four_ciftja ha_pos,
    ciftjaIntegral_eq_ciftjaClosedForm ha_pos,
    ciftjaIntegral_eq_ciftjaClosedForm ha_pos,
    ciftjaIntegral_eq_ciftjaClosedForm ha_pos,
    ciftjaIntegral_eq_ciftjaClosedForm ha_pos]

end ChipletPlacement

end

end
