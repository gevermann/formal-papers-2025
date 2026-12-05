module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_05218.SyntheticGeometry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conservation-to-Advection Transport Identity, Relative $L^1$ Metrics, and 3D Benchmark Fields

Formalization of the incompressible conservation-to-advection PDE identity, continuous and
discrete relative $L^1$ error functionals, and the three 3D benchmark geometries and
divergence-free velocity fields from Sections 1 and 4.1–4.3 of Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`, `main.tex`). All declarations in this module
are proved under standard Lean axioms using Fréchet-derivative coordinate calculus
(`partialDeriv`, `grad`, `divergence`).

## Main declarations

- **Coordinate calculus & incompressible conservation-to-advection identity**:
  `partialDeriv`, `grad`, `divergence`, `divergence_smul_eq_dotProduct_of_divergence_zero`,
  `conservation_pde_iff_advection_pde`, `divergence_smul_ne_advection_mul_vel_witness`.
- **Continuous and discrete relative $L^1$ error metrics**: `relativeL1Error`,
  `relativeL1Error_nonneg`, `relativeL1Error_self`, `discreteRelativeL1Error`,
  `discreteRelativeL1Error_nonneg`, `discreteRelativeL1Error_self`,
  `discreteRelativeL1Error_eq_zero_iff`.
- **Constant-velocity slotted-sphere benchmark**: `test1Domain`, `zalesakSphereBall`,
  `zalesakSlotPrism`, `zalesakSlottedSphere`, `rotatedZalesakSlottedSphere`,
  `measurableSet_zalesakSlottedSphere`, `measurableSet_rotatedZalesakSlottedSphere`,
  `rotatedZalesakSlottedSphere_subset_test1Domain`, `zalesakSlottedSphere_witnesses`,
  `test1Velocity`, `differentiable_test1Velocity`, `divergence_test1Velocity`,
  `courant_test1Velocity`, `test1_period_two_shift`, `periodic_advection_test1`.
- **Zero-diagonal-derivative shearing benchmark**: `unitOpenCube`, `test2CrossSphereRegion`,
  `rotatedTest2CrossSphereRegion`, `measurableSet_test2CrossSphereRegion`,
  `measurableSet_rotatedTest2CrossSphereRegion`,
  `rotatedTest2CrossSphereRegion_subset_unitOpenCube`, `test2CrossSphereRegion_props`,
  `test2Velocity`, `differentiable_test2Velocity`, `partialDeriv_test2Velocity_diag`,
  `divergence_test2Velocity`, `test2Velocity_time_symm`.
- **General divergence-free vortex benchmark**: `test3SphereRegion`,
  `measurableSet_test3SphereRegion`, `test3SphereRegion_subset_unitOpenCube`,
  `convex_test3SphereRegion`, `center_mem_test3SphereRegion`, `test3Velocity`,
  `differentiable_test3Velocity`, `partialDeriv_test3Velocity_diag`, `divergence_test3Velocity`,
  `exists_partialDeriv_test3Velocity_ne_zero`, `test3Velocity_time_symm`,
  `abs_test3Velocity_le_two`, `courant_test3Velocity_lt_one`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`):

- Section 1 (`\label{eq:prob}`, lines 96–102): `divergence_smul_eq_dotProduct_of_divergence_zero`,
  `conservation_pde_iff_advection_pde`, `divergence_smul_ne_advection_mul_vel_witness`.
- Section 4.1 (Test 1, `\label{eq:prob_const_u}`, lines 981–1005): `relativeL1Error`,
  `discreteRelativeL1Error`, `test1Domain`, `zalesakSphereBall`, `zalesakSlotPrism`,
  `zalesakSlottedSphere`, `rotatedZalesakSlottedSphere`, `measurableSet_zalesakSlottedSphere`,
  `zalesakSlottedSphere_witnesses`, `test1Velocity`, `divergence_test1Velocity`,
  `courant_test1Velocity`, `test1_period_two_shift`, `periodic_advection_test1`.
- Section 4.2 (Test 2, `\label{eq:vel_directions}`, lines 1061–1099): `unitOpenCube`,
  `test2CrossSphereRegion`, `rotatedTest2CrossSphereRegion`,
  `measurableSet_test2CrossSphereRegion`, `test2CrossSphereRegion_props`, `test2Velocity`,
  `partialDeriv_test2Velocity_diag`, `divergence_test2Velocity`, `test2Velocity_time_symm`.
- Section 4.3 (Test 3, `\label{eq:vel_variable}`, lines 1142–1173): `test3SphereRegion`,
  `measurableSet_test3SphereRegion`, `convex_test3SphereRegion`, `center_mem_test3SphereRegion`,
  `test3Velocity`, `partialDeriv_test3Velocity_diag`, `divergence_test3Velocity`,
  `exists_partialDeriv_test3Velocity_ne_zero`, `test3Velocity_time_symm`,
  `abs_test3Velocity_le_two`, `courant_test3Velocity_lt_one`.

## Formalization notes

- **Extraneous trailing factor in the non-conservative advection display (`main.tex` Section 1,
  `\label{eq:prob}`, line 98, `arXiv:2507.05218v1`)**: Equation `(1.1)` prints
  `\partial_t \alpha + \nabla \cdot (\alpha u) = \partial_t \alpha + u \cdot \nabla \alpha u = 0`
  with an extra trailing `u`. For a divergence-free velocity field `\nabla \cdot u = 0`, the exact
  scalar identity is `\nabla \cdot (\alpha u) = u \cdot \nabla \alpha`
  (`divergence_smul_eq_dotProduct_of_divergence_zero`, `conservation_pde_iff_advection_pde`),
  whereas multiplying `u \cdot \nabla \alpha` again by a component of `u` disagrees with
  `\nabla \cdot (\alpha u)` on constant divergence-free flows
  (`divergence_smul_ne_advection_mul_vel_witness`).
-/

public section

namespace Papers.arxiv_2507_05218

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Coordinate Calculus and Incompressible Conservation-to-Advection Transport Identity -/

section ConservationToAdvection

/-- Partial derivative `∂f/∂x_d` of a scalar field `f : (Fin n → ℝ) → ℝ` at `x` along coordinate
`d : Fin n`, defined via the Fréchet derivative along the `d`-th standard basis vector. -/
noncomputable def partialDeriv {n : ℕ} (d : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single d (1 : ℝ))

/-- Gradient vector `∇f(x) = (∂f/∂x_0, ..., ∂f/∂x_{n-1})` of a scalar field
`f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun d ↦ partialDeriv d f x

/-- Divergence `∇ · u(x) = ∑ d, ∂u_d/∂x_d` of a vector field `u : (Fin n → ℝ) → Fin n → ℝ`
at `x`. -/
noncomputable def divergence {n : ℕ} (u : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ d : Fin n, partialDeriv d (fun y ↦ u y d) x

private lemma divergence_def {n : ℕ} (u : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    divergence u x = ∑ d : Fin n, partialDeriv d (fun y ↦ u y d) x := rfl

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (d : Fin n) :
    HasDerivAt (fun s : ℝ ↦ Function.update x d s) (Pi.single d (1 : ℝ)) (x d) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hjd : j = d
  · subst hjd
    have hfun : (fun s : ℝ ↦ Function.update x j s j) = id :=
      funext fun s ↦ Function.update_self j s x
    rw [hfun, Pi.single_eq_same]
    exact hasDerivAt_id (x j)
  · have hfun : (fun s : ℝ ↦ Function.update x d s j) = fun _ ↦ x j :=
      funext fun s ↦ Function.update_of_ne hjd s x
    rw [hfun, Pi.single_eq_of_ne hjd]
    exact hasDerivAt_const (x d) (x j)

private lemma hasDerivAt_comp_update {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (d : Fin n) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x d s)) (partialDeriv d f x) (x d) := by
  have hself : Function.update x d (x d) = x := by
    ext j; by_cases hjd : j = d <;> simp [hjd]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x d (x d)) := by
    rw [hself]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x d) (hasDerivAt_update x d)

private lemma partialDeriv_eq_deriv_update {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (d : Fin n) (hf : DifferentiableAt ℝ f x) :
    partialDeriv d f x = deriv (fun s ↦ f (Function.update x d s)) (x d) :=
  (hasDerivAt_comp_update d hf).deriv.symm

private lemma partialDeriv_const {n : ℕ} (d : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv d (fun _ ↦ c) x = 0 := by
  rw [partialDeriv_eq_deriv_update d (differentiableAt_const c)]
  exact (hasDerivAt_const (x d) c).deriv

private lemma divergence_const {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℝ) :
    divergence (fun _ ↦ c) x = 0 := by
  rw [divergence_def]
  exact Finset.sum_eq_zero fun d _ ↦ partialDeriv_const d (c d) x

private lemma grad_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ y i) x = Pi.single i (1 : ℝ) := by
  ext d
  dsimp only [grad]
  rw [partialDeriv_eq_deriv_update d (differentiableAt_apply i x)]
  by_cases hdi : d = i
  · subst hdi
    have hfun : (fun s : ℝ ↦ Function.update x d s d) = id :=
      funext fun s ↦ Function.update_self d s x
    rw [hfun, Pi.single_eq_same]
    exact (hasDerivAt_id (x d)).deriv
  · have hfun : (fun s : ℝ ↦ Function.update x d s i) = fun _ ↦ x i :=
      funext fun s ↦ Function.update_of_ne (Ne.symm hdi) s x
    rw [hfun, Pi.single_eq_of_ne hdi]
    exact (hasDerivAt_const (x d) (x i)).deriv

private lemma divergence_smul {n : ℕ} {α : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hα : DifferentiableAt ℝ α x) (hu : DifferentiableAt ℝ u x) :
    divergence (fun y ↦ α y • u y) x =
      dotProduct (grad α x) (u x) + α x * divergence u x := by
  have hud : ∀ d : Fin n, DifferentiableAt ℝ (fun y ↦ u y d) x :=
    differentiableAt_pi.mp hu
  have hterm : ∀ d : Fin n,
      partialDeriv d (fun y ↦ α y * u y d) x =
        partialDeriv d α x * u x d + α x * partialDeriv d (fun y ↦ u y d) x := by
    intro d
    have hmul := (hasDerivAt_comp_update d hα).fun_mul (hasDerivAt_comp_update d (hud d))
    have hself : Function.update x d (x d) = x := by
      ext j; by_cases hjd : j = d <;> simp [hjd]
    have hmul_diff : DifferentiableAt ℝ (fun y ↦ α y * u y d) x := by
      have hd := hud d
      fun_prop
    rw [partialDeriv_eq_deriv_update d hmul_diff, hmul.deriv, hself]
  calc divergence (fun y ↦ α y • u y) x
      = ∑ d : Fin n, partialDeriv d (fun y ↦ α y * u y d) x := by
        simp only [divergence_def, Pi.smul_apply, smul_eq_mul]
    _ = ∑ d : Fin n, (partialDeriv d α x * u x d + α x * partialDeriv d (fun y ↦ u y d) x) :=
        Finset.sum_congr rfl fun d _ ↦ hterm d
    _ = (∑ d : Fin n, partialDeriv d α x * u x d) +
          ∑ d : Fin n, α x * partialDeriv d (fun y ↦ u y d) x :=
        Finset.sum_add_distrib
    _ = dotProduct (grad α x) (u x) + α x * divergence u x := by
        rw [← Finset.mul_sum]; rfl

/-- For any differentiable scalar field `α` and differentiable velocity field `u` on `ℝ^3` with
vanishing divergence at `x`, `∇ · (α u) = u · ∇α` at `x`. -/
theorem divergence_smul_eq_dotProduct_of_divergence_zero {α : (Fin 3 → ℝ) → ℝ}
    {u : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α x) (hu : DifferentiableAt ℝ u x)
    (hdiv : divergence u x = 0) :
    divergence (fun y ↦ α y • u y) x = dotProduct (u x) (grad α x) := by
  rw [divergence_smul hα hu, hdiv, mul_zero, add_zero, dotProduct_comm]

/-- Pointwise equivalence of the conservative mass-balance equation `∂_t α + ∇ · (α u) = 0` and
the non-conservative advection equation `∂_t α + u · ∇α = 0` at `(x, t)` whenever `α(·, t)` and
`u(t, ·)` are differentiable at `x` and `∇ · u(t, ·) = 0` at `x`. -/
theorem conservation_pde_iff_advection_pde {α : (Fin 3 → ℝ) → ℝ → ℝ}
    {u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ (fun y ↦ α y t) x) (hu : DifferentiableAt ℝ (u t) x)
    (hdiv : divergence (u t) x = 0) :
    deriv (fun s ↦ α x s) t + divergence (fun y ↦ α y t • u t y) x = 0 ↔
      deriv (fun s ↦ α x s) t + dotProduct (u t x) (grad (fun y ↦ α y t) x) = 0 := by
  rw [divergence_smul_eq_dotProduct_of_divergence_zero hα hu hdiv]

/-- Concrete divergence-free witness (`α(x) = x_0`, constant `u = [2, 0, 0]^T`) showing that an
extra multiplicative factor of `u_0` on `u · ∇α` disagrees with `∇ · (α u)`. -/
theorem divergence_smul_ne_advection_mul_vel_witness :
    let α : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ ![(2 : ℝ), 0, 0]
    divergence u 0 = 0 ∧
      divergence (fun y ↦ α y • u y) 0 = 2 ∧
      dotProduct (u 0) (grad α 0) * u 0 0 ≠
        divergence (fun y ↦ α y • u y) 0 := by
  dsimp only
  have hdiv : divergence (fun _ : Fin 3 → ℝ ↦ ![(2 : ℝ), 0, 0]) 0 = 0 :=
    divergence_const ![(2 : ℝ), 0, 0] 0
  have hgrad : grad (fun y : Fin 3 → ℝ ↦ y 0) 0 = Pi.single 0 1 :=
    grad_coord 0 0
  have hdot : dotProduct (![(2 : ℝ), 0, 0]) (grad (fun y : Fin 3 → ℝ ↦ y 0) 0) = 2 := by
    rw [hgrad]; simp [dotProduct, Fin.sum_univ_three]
  have hsmul : divergence (fun y : Fin 3 → ℝ ↦ y 0 • ![(2 : ℝ), 0, 0]) 0 = 2 := by
    rw [divergence_smul_eq_dotProduct_of_divergence_zero (differentiableAt_apply 0 0)
      (differentiableAt_const _) hdiv, hdot]
  refine ⟨hdiv, hsmul, ?_⟩
  rw [hdot, hsmul]; simp

end ConservationToAdvection

/-! ### 2. Continuous and Discrete Relative $L^1$ Error Metrics -/

section RelativeL1Error

/-- Continuous relative $L^1$ error `(∫_{x ∈ Ω} |α(x) - α₀(x)|) / (∫_{x ∈ Ω} |α₀(x)|)` over a
spatial domain `Ω ⊆ ℝ^3`. -/
noncomputable def relativeL1Error (Ω : Set (Fin 3 → ℝ)) (α α₀ : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (∫ x in Ω, |α x - α₀ x|) / (∫ x in Ω, |α₀ x|)

theorem relativeL1Error_def (Ω : Set (Fin 3 → ℝ)) (α α₀ : (Fin 3 → ℝ) → ℝ) :
    relativeL1Error Ω α α₀ = (∫ x in Ω, |α x - α₀ x|) / (∫ x in Ω, |α₀ x|) := by rfl

/-- Continuous relative $L^1$ error is always non-negative. -/
theorem relativeL1Error_nonneg (Ω : Set (Fin 3 → ℝ)) (α α₀ : (Fin 3 → ℝ) → ℝ) :
    0 ≤ relativeL1Error Ω α α₀ := by
  rw [relativeL1Error_def]
  exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Comparing any field `α₀` against itself yields zero continuous relative $L^1$ error. -/
@[simp] theorem relativeL1Error_self (Ω : Set (Fin 3 → ℝ)) (α₀ : (Fin 3 → ℝ) → ℝ) :
    relativeL1Error Ω α₀ α₀ = 0 := by
  simp [relativeL1Error_def]

/-- Discrete grid relative $L^1$ error
`(∑_{i,j,k} |α_{i,j,k} - α_{0,i,j,k}|) / (∑_{i,j,k} |α_{0,i,j,k}|)` on a finite 3D grid `I^3`. -/
noncomputable def discreteRelativeL1Error {I : Type*} [Fintype I]
    (α α₀ : I → I → I → ℝ) : ℝ :=
  (∑ i : I, ∑ j : I, ∑ k : I, |α i j k - α₀ i j k|) /
    (∑ i : I, ∑ j : I, ∑ k : I, |α₀ i j k|)

theorem discreteRelativeL1Error_def {I : Type*} [Fintype I] (α α₀ : I → I → I → ℝ) :
    discreteRelativeL1Error α α₀ =
      (∑ i : I, ∑ j : I, ∑ k : I, |α i j k - α₀ i j k|) /
        (∑ i : I, ∑ j : I, ∑ k : I, |α₀ i j k|) := by rfl

/-- Discrete grid relative $L^1$ error is always non-negative. -/
theorem discreteRelativeL1Error_nonneg {I : Type*} [Fintype I] (α α₀ : I → I → I → ℝ) :
    0 ≤ discreteRelativeL1Error α α₀ := by
  rw [discreteRelativeL1Error_def]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Comparing any discrete grid field `α₀` against itself yields zero discrete relative $L^1$
error. -/
@[simp] theorem discreteRelativeL1Error_self {I : Type*} [Fintype I] (α₀ : I → I → I → ℝ) :
    discreteRelativeL1Error α₀ α₀ = 0 := by
  simp [discreteRelativeL1Error_def]

/-- For a reference grid field `α₀` with strictly positive discrete $L^1$ mass,
`discreteRelativeL1Error α α₀ = 0` holds if and only if `α = α₀` pointwise on `I^3`. -/
theorem discreteRelativeL1Error_eq_zero_iff {I : Type*} [Fintype I] {α α₀ : I → I → I → ℝ}
    (hpos : 0 < ∑ i : I, ∑ j : I, ∑ k : I, |α₀ i j k|) :
    discreteRelativeL1Error α α₀ = 0 ↔ α = α₀ := by
  rw [discreteRelativeL1Error_def, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun k _ ↦ abs_nonneg (α i j k - α₀ i j k)).mp hnum
      ext i j k
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ abs_nonneg (α i j' k' - α₀ i j' k')).mp
        (h1 i (Finset.mem_univ i))
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        abs_nonneg (α i j k' - α₀ i j k')).mp (h2 j (Finset.mem_univ j))
      exact sub_eq_zero.mp (abs_eq_zero.mp (h3 k (Finset.mem_univ k)))
    · exact absurd hden hpos.ne'
  · rintro rfl; left; simp

end RelativeL1Error

/-! ### 3. Coordinate Calculus and Rotation Measurability Helpers -/

section Helpers

private lemma isOpen_lt_const {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (c : ℝ) :
    IsOpen {x | f x < c} :=
  isOpen_lt hf continuous_const

private lemma abs_coord_lt_of_sum_sq_lt {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < r ^ 2) (d : Fin 3) : -r < v d ∧ v d < r := by
  have hd : v d ^ 2 < r ^ 2 := by
    fin_cases d
    · simpa only [Fin.zero_eta] using
        lt_of_le_of_lt (by linarith [sq_nonneg (v 1), sq_nonneg (v 2)]) h
    · simpa only [Fin.mk_one] using
        lt_of_le_of_lt (by linarith [sq_nonneg (v 0), sq_nonneg (v 2)]) h
    · simpa only [Fin.reduceFinMk] using
        lt_of_le_of_lt (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]) h
  exact ⟨by nlinarith, by nlinarith⟩

private lemma eulerRot_mul_transpose_self (θ₂ θ₃ θ₄ : ℝ) :
    eulerRot θ₂ θ₃ θ₄ * (eulerRot θ₂ θ₃ θ₄)ᵀ = 1 :=
  mul_eq_one_comm.mp (eulerRot_transpose_mul_self θ₂ θ₃ θ₄)

private lemma image_affine_eulerRot_eq_preimage (c : Fin 3 → ℝ) (θ₂ θ₃ θ₄ : ℝ)
    (S : Set (Fin 3 → ℝ)) :
    (fun x ↦ c + (eulerRot θ₂ θ₃ θ₄).mulVec (x - c)) '' S =
      (fun y ↦ c + (eulerRot θ₂ θ₃ θ₄)ᵀ.mulVec (y - c)) ⁻¹' S := by
  ext y; simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsub : c + (eulerRot θ₂ θ₃ θ₄).mulVec (x - c) - c =
        (eulerRot θ₂ θ₃ θ₄).mulVec (x - c) := add_sub_cancel_left _ _
    rw [hsub, Matrix.mulVec_mulVec, eulerRot_transpose_mul_self, Matrix.one_mulVec,
      add_sub_cancel c x]
    exact hx
  · intro hy
    refine ⟨c + (eulerRot θ₂ θ₃ θ₄)ᵀ.mulVec (y - c), hy, ?_⟩
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec, eulerRot_mul_transpose_self,
      Matrix.one_mulVec, add_sub_cancel]

private lemma measurableSet_image_affine_eulerRot (c : Fin 3 → ℝ) (θ₂ θ₃ θ₄ : ℝ)
    {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet ((fun x ↦ c + (eulerRot θ₂ θ₃ θ₄).mulVec (x - c)) '' S) := by
  rw [image_affine_eulerRot_eq_preimage]
  have hcont : Continuous (fun y : Fin 3 → ℝ ↦ c + (eulerRot θ₂ θ₃ θ₄)ᵀ.mulVec (y - c)) := by
    rw [continuous_pi_iff]; intro i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    fun_prop
  exact hcont.measurable hS

private lemma sq_convex_comb_sub_le_local {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₁ + t₂ = 1) (u v c₀ : ℝ) :
    (t₁ * u + t₂ * v - c₀) ^ 2 ≤ t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2 := by
  have hlin : t₁ * u + t₂ * v - c₀ = t₁ * (u - c₀) + t₂ * (v - c₀) := by
    calc t₁ * u + t₂ * v - c₀ = t₁ * u + t₂ * v - (t₁ + t₂) * c₀ := by rw [hsum, one_mul]
      _ = t₁ * (u - c₀) + t₂ * (v - c₀) := by ring
  have hdiff : t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2 - (t₁ * (u - c₀) + t₂ * (v - c₀)) ^ 2 =
      t₁ * t₂ * (u - v) ^ 2 := by
    calc t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2 - (t₁ * (u - c₀) + t₂ * (v - c₀)) ^ 2
        = (t₁ + t₂) * (t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2) -
            (t₁ * (u - c₀) + t₂ * (v - c₀)) ^ 2 := by rw [hsum, one_mul]
      _ = t₁ * t₂ * (u - v) ^ 2 := by ring
  rw [hlin]; linarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (u - v))]

end Helpers

/-! ### 4. Constant-Velocity Slotted-Sphere Benchmark -/

section ConstantVelocitySlottedSphere

/-- Open cubic spatial domain `(-1, 1)^3` centered at the origin in `ℝ^3`. -/
def test1Domain : Set (Fin 3 → ℝ) := {x | ∀ d : Fin 3, x d ∈ Set.Ioo (-1 : ℝ) 1}

theorem test1Domain_def :
    test1Domain = {x : Fin 3 → ℝ | ∀ d : Fin 3, x d ∈ Set.Ioo (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_test1Domain_iff (x : Fin 3 → ℝ) :
    x ∈ test1Domain ↔ ∀ d : Fin 3, x d ∈ Set.Ioo (-1 : ℝ) 1 := by rfl

private lemma isOpen_test1Domain : IsOpen test1Domain := by
  have heq : test1Domain = ⋂ d : Fin 3, (fun x : Fin 3 → ℝ ↦ x d) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun d ↦ isOpen_Ioo.preimage (continuous_apply d)

/-- Open ball `x^2 + y^2 + z^2 < 0.4^2` inside `(-1, 1)^3`. -/
def zalesakSphereBall : Set (Fin 3 → ℝ) :=
  {x ∈ test1Domain | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (0.4 : ℝ) ^ 2}

theorem zalesakSphereBall_def :
    zalesakSphereBall = {x ∈ test1Domain | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (0.4 : ℝ) ^ 2} := by rfl

@[simp, grind =] theorem mem_zalesakSphereBall_iff (x : Fin 3 → ℝ) :
    x ∈ zalesakSphereBall ↔
      x ∈ test1Domain ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (0.4 : ℝ) ^ 2 := by rfl

/-- Open rectangular slot prism `|x| < 0.2, |y| < 0.2, z < 0` inside `(-1, 1)^3`. -/
def zalesakSlotPrism : Set (Fin 3 → ℝ) :=
  {x ∈ test1Domain | |x 0| < 0.2 ∧ |x 1| < 0.2 ∧ x 2 < 0}

theorem zalesakSlotPrism_def :
    zalesakSlotPrism = {x ∈ test1Domain | |x 0| < 0.2 ∧ |x 1| < 0.2 ∧ x 2 < 0} := by rfl

@[simp, grind =] theorem mem_zalesakSlotPrism_iff (x : Fin 3 → ℝ) :
    x ∈ zalesakSlotPrism ↔
      x ∈ test1Domain ∧ |x 0| < 0.2 ∧ |x 1| < 0.2 ∧ x 2 < 0 := by rfl

/-- Three-dimensional slotted sphere `zalesakSphereBall \ zalesakSlotPrism` in `(-1, 1)^3`. -/
def zalesakSlottedSphere : Set (Fin 3 → ℝ) := zalesakSphereBall \ zalesakSlotPrism

theorem zalesakSlottedSphere_def :
    zalesakSlottedSphere = zalesakSphereBall \ zalesakSlotPrism := by rfl

@[simp, grind =] theorem mem_zalesakSlottedSphere_iff (x : Fin 3 → ℝ) :
    x ∈ zalesakSlottedSphere ↔ x ∈ zalesakSphereBall ∧ x ∉ zalesakSlotPrism := by rfl

/-- Rotated three-dimensional slotted sphere obtained from `zalesakSlottedSphere` via the Euler
rotation `eulerRot (π/5) (π/7) (π/9)` around the center `(0, 0, 0)` of `(-1, 1)^3`. -/
noncomputable def rotatedZalesakSlottedSphere : Set (Fin 3 → ℝ) :=
  ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec) '' zalesakSlottedSphere

theorem rotatedZalesakSlottedSphere_def :
    rotatedZalesakSlottedSphere =
      ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec) ''
        zalesakSlottedSphere := by rfl

/-- `zalesakSlottedSphere` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_zalesakSlottedSphere : MeasurableSet zalesakSlottedSphere := by
  have hb : IsOpen zalesakSphereBall := by
    rw [zalesakSphereBall_def]
    exact isOpen_test1Domain.inter
      (isOpen_lt_const (f := fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (by fun_prop) ((0.4 : ℝ) ^ 2))
  have hp : IsOpen zalesakSlotPrism := by
    rw [zalesakSlotPrism_def]
    exact isOpen_test1Domain.inter
      ((isOpen_lt_const (f := fun x ↦ |x 0|) (by fun_prop) 0.2).inter
        ((isOpen_lt_const (f := fun x ↦ |x 1|) (by fun_prop) 0.2).inter
          (isOpen_lt_const (f := fun x ↦ x 2) (continuous_apply 2) 0)))
  exact hb.measurableSet.diff hp.measurableSet

/-- `rotatedZalesakSlottedSphere` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_rotatedZalesakSlottedSphere :
    MeasurableSet rotatedZalesakSlottedSphere := by
  have heq : rotatedZalesakSlottedSphere =
      (fun x ↦ 0 + (eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec (x - 0)) ''
        zalesakSlottedSphere := by
    simp [rotatedZalesakSlottedSphere_def]
  rw [heq]
  exact measurableSet_image_affine_eulerRot 0 _ _ _ measurableSet_zalesakSlottedSphere

/-- Rotating `zalesakSlottedSphere` around the origin keeps every point strictly inside
`test1Domain = (-1, 1)^3`. -/
theorem rotatedZalesakSlottedSphere_subset_test1Domain :
    rotatedZalesakSlottedSphere ⊆ test1Domain := by
  rintro _ ⟨x, hx, rfl⟩
  have hsq : ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec x) 0 ^ 2 +
      ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec x) 1 ^ 2 +
      ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec x) 2 ^ 2 < (1 : ℝ) ^ 2 := by
    rw [eulerRot_mulVec_sum_sq]; linarith [hx.1.2]
  exact fun d ↦ abs_coord_lt_of_sum_sq_lt zero_lt_one hsq d

/-- Witness that `zalesakSlottedSphere` is nonempty (`[0, 0, 0.2]` belongs to the upper cap) and
strictly omits points inside the carved rectangular slot (`[0, 0, -0.2]`). -/
theorem zalesakSlottedSphere_witnesses :
    ![0, 0, (0.2 : ℝ)] ∈ zalesakSlottedSphere ∧ ![0, 0, (-0.2 : ℝ)] ∉ zalesakSlottedSphere := by
  refine ⟨⟨⟨fun d ↦ by fin_cases d <;> norm_num, by norm_num⟩, fun hslot ↦ ?_⟩, fun hzal ↦ ?_⟩
  · have hmem : (0.2 : ℝ) < 0 := hslot.2.2.2; linarith
  · exact hzal.2 ⟨fun d ↦ by fin_cases d <;> norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Constant three-dimensional transport velocity vector `u = [1, 2, 3]^T`. -/
def test1Velocity : Fin 3 → ℝ := ![1, 2, 3]

theorem test1Velocity_def : test1Velocity = ![1, 2, 3] := by rfl

@[simp, grind =] theorem test1Velocity_zero : test1Velocity 0 = 1 := by rfl
@[simp, grind =] theorem test1Velocity_one : test1Velocity 1 = 2 := by rfl
@[simp, grind =] theorem test1Velocity_two : test1Velocity 2 = 3 := by rfl

/-- The constant velocity field `x ↦ test1Velocity` is differentiable on `Fin 3 → ℝ`. -/
theorem differentiable_test1Velocity : Differentiable ℝ (fun _ : Fin 3 → ℝ ↦ test1Velocity) :=
  differentiable_const test1Velocity

/-- The constant velocity field `x ↦ test1Velocity` has zero divergence everywhere. -/
theorem divergence_test1Velocity (x : Fin 3 → ℝ) :
    divergence (fun _ ↦ test1Velocity) x = 0 :=
  divergence_const test1Velocity x

/-- Directional Courant numbers `(0.1, 0.2, 0.3)` of `test1Velocity` under the time-step relation
`Δt = 0.1 Δx` for any positive mesh spacing `dx > 0`. -/
theorem courant_test1Velocity {dx : ℝ} (hdx : 0 < dx) :
    (fun d : Fin 3 ↦ test1Velocity d * (0.1 * dx) / dx) = ![(0.1 : ℝ), 0.2, 0.3] := by
  ext d; fin_cases d <;> simp [test1Velocity_def] <;> field_simp [hdx.ne'] <;> ring

/-- Exact backward characteristic displacement `(x - 2 • test1Velocity) - x = [-2, -4, -6]^T` at
final time `T = 2`, corresponding to `1`, `2`, and `3` domain periods of length `2`. -/
theorem test1_period_two_shift (x : Fin 3 → ℝ) :
    (x - (2 : ℝ) • test1Velocity) - x = ![-2, -4, -6] := by
  ext d; fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, test1Velocity_zero, test1Velocity_one, test1Velocity_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

private lemma periodic_sub_nat {α₀ : (Fin 3 → ℝ) → ℝ}
    (hper : ∀ (d : Fin 3) (y : Fin 3 → ℝ), α₀ (Function.update y d (y d + 2)) = α₀ y)
    (d : Fin 3) : ∀ (n : ℕ) (y : Fin 3 → ℝ), α₀ (Function.update y d (y d - 2 * n)) = α₀ y
  | 0, y => by simp
  | n + 1, y => by
    have hstep := hper d (Function.update y d (y d - 2 * ((n + 1 : ℕ) : ℝ)))
    simp only [Function.update_idem, Function.update_self] at hstep
    rw [← hstep]
    have hrew : y d - 2 * ((n + 1 : ℕ) : ℝ) + 2 = y d - 2 * (n : ℝ) := by push_cast; ring
    rw [hrew, periodic_sub_nat hper d n y]

/-- Exact periodic return at `T = 2`: any profile `α₀` that is `2`-periodic along each coordinate
axis satisfies `α₀(x - 2 • test1Velocity) = α₀(x)`. -/
theorem periodic_advection_test1 {α₀ : (Fin 3 → ℝ) → ℝ}
    (hper : ∀ (d : Fin 3) (y : Fin 3 → ℝ), α₀ (Function.update y d (y d + 2)) = α₀ y)
    (x : Fin 3 → ℝ) : α₀ (x - (2 : ℝ) • test1Velocity) = α₀ x := by
  have hx : x - (2 : ℝ) • test1Velocity =
      Function.update (Function.update (Function.update x 0 (x 0 - 2 * (1 : ℕ))) 1
        ((Function.update x 0 (x 0 - 2 * (1 : ℕ))) 1 - 2 * (2 : ℕ))) 2
        ((Function.update (Function.update x 0 (x 0 - 2 * (1 : ℕ))) 1
          ((Function.update x 0 (x 0 - 2 * (1 : ℕ))) 1 - 2 * (2 : ℕ))) 2 - 2 * (3 : ℕ)) := by
    ext d; fin_cases d <;> simp [test1Velocity_def, Function.update]
  rw [hx, periodic_sub_nat hper 2 3, periodic_sub_nat hper 1 2, periodic_sub_nat hper 0 1]

end ConstantVelocitySlottedSphere

/-! ### 5. Zero-Diagonal-Derivative Shearing Benchmark -/

section ZeroDiagShearingBenchmark

/-- Open unit cube `(0, 1)^3` in `ℝ^3`. -/
def unitOpenCube : Set (Fin 3 → ℝ) := {x | ∀ d : Fin 3, x d ∈ Set.Ioo (0 : ℝ) 1}

theorem unitOpenCube_def :
    unitOpenCube = {x : Fin 3 → ℝ | ∀ d : Fin 3, x d ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitOpenCube_iff (x : Fin 3 → ℝ) :
    x ∈ unitOpenCube ↔ ∀ d : Fin 3, x d ∈ Set.Ioo (0 : ℝ) 1 := by rfl

private lemma isOpen_unitOpenCube : IsOpen unitOpenCube := by
  have heq : unitOpenCube = ⋂ d : Fin 3, (fun x : Fin 3 → ℝ ↦ x d) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun d ↦ isOpen_Ioo.preimage (continuous_apply d)

/-- Union of the central open ball of radius `0.2` and three orthogonal open rectangular bars of
half-lengths `(0.3, 0.075, 0.075)` centered at `(0.5, 0.5, 0.5)` inside `(0, 1)^3`. -/
def test2CrossSphereRegion : Set (Fin 3 → ℝ) :=
  {x ∈ unitOpenCube | (x 0 - 0.5) ^ 2 + (x 1 - 0.5) ^ 2 + (x 2 - 0.5) ^ 2 < (0.2 : ℝ) ^ 2} ∪
  {x ∈ unitOpenCube | |x 0 - 0.5| < 0.3 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.075} ∪
  {x ∈ unitOpenCube | |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.3 ∧ |x 2 - 0.5| < 0.075} ∪
  {x ∈ unitOpenCube | |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.3}

theorem test2CrossSphereRegion_def :
    test2CrossSphereRegion =
      {x ∈ unitOpenCube | (x 0 - 0.5) ^ 2 + (x 1 - 0.5) ^ 2 + (x 2 - 0.5) ^ 2 < (0.2 : ℝ) ^ 2} ∪
      {x ∈ unitOpenCube | |x 0 - 0.5| < 0.3 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.075} ∪
      {x ∈ unitOpenCube | |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.3 ∧ |x 2 - 0.5| < 0.075} ∪
      {x ∈ unitOpenCube | |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.3} := by
  rfl

/-- Rotated cross-and-sphere region obtained from `test2CrossSphereRegion` by applying the Euler
rotation `eulerRot (π/5) (π/7) (π/9)` around the domain center `(0.5, 0.5, 0.5)` of `(0, 1)^3`. -/
noncomputable def rotatedTest2CrossSphereRegion : Set (Fin 3 → ℝ) :=
  (fun x ↦ ![(0.5 : ℝ), 0.5, 0.5] +
    (eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec (x - ![(0.5 : ℝ), 0.5, 0.5])) ''
    test2CrossSphereRegion

theorem rotatedTest2CrossSphereRegion_def :
    rotatedTest2CrossSphereRegion =
      (fun x ↦ ![(0.5 : ℝ), 0.5, 0.5] +
        (eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec
          (x - ![(0.5 : ℝ), 0.5, 0.5])) '' test2CrossSphereRegion := by rfl

/-- `test2CrossSphereRegion` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_test2CrossSphereRegion : MeasurableSet test2CrossSphereRegion := by
  rw [test2CrossSphereRegion_def]
  have hc0 : Continuous (fun x : Fin 3 → ℝ ↦ |x 0 - 0.5|) := by fun_prop
  have hc1 : Continuous (fun x : Fin 3 → ℝ ↦ |x 1 - 0.5|) := by fun_prop
  have hc2 : Continuous (fun x : Fin 3 → ℝ ↦ |x 2 - 0.5|) := by fun_prop
  have hs : IsOpen {x ∈ unitOpenCube |
      (x 0 - 0.5) ^ 2 + (x 1 - 0.5) ^ 2 + (x 2 - 0.5) ^ 2 < (0.2 : ℝ) ^ 2} :=
    isOpen_unitOpenCube.inter (isOpen_lt_const
      (f := fun x ↦ (x 0 - 0.5) ^ 2 + (x 1 - 0.5) ^ 2 + (x 2 - 0.5) ^ 2) (by fun_prop)
      ((0.2 : ℝ) ^ 2))
  have hbx : IsOpen {x ∈ unitOpenCube |
      |x 0 - 0.5| < 0.3 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.075} :=
    isOpen_unitOpenCube.inter ((isOpen_lt_const hc0 0.3).inter
      ((isOpen_lt_const hc1 0.075).inter (isOpen_lt_const hc2 0.075)))
  have hby : IsOpen {x ∈ unitOpenCube |
      |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.3 ∧ |x 2 - 0.5| < 0.075} :=
    isOpen_unitOpenCube.inter ((isOpen_lt_const hc0 0.075).inter
      ((isOpen_lt_const hc1 0.3).inter (isOpen_lt_const hc2 0.075)))
  have hbz : IsOpen {x ∈ unitOpenCube |
      |x 0 - 0.5| < 0.075 ∧ |x 1 - 0.5| < 0.075 ∧ |x 2 - 0.5| < 0.3} :=
    isOpen_unitOpenCube.inter ((isOpen_lt_const hc0 0.075).inter
      ((isOpen_lt_const hc1 0.075).inter (isOpen_lt_const hc2 0.3)))
  exact (((hs.union hbx).union hby).union hbz).measurableSet

/-- `rotatedTest2CrossSphereRegion` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_rotatedTest2CrossSphereRegion :
    MeasurableSet rotatedTest2CrossSphereRegion :=
  measurableSet_image_affine_eulerRot ![(0.5 : ℝ), 0.5, 0.5] _ _ _
    measurableSet_test2CrossSphereRegion

/-- Rotating `test2CrossSphereRegion` around `(0.5, 0.5, 0.5)` keeps the entire rotated shape
strictly inside `unitOpenCube = (0, 1)^3`. -/
theorem rotatedTest2CrossSphereRegion_subset_unitOpenCube :
    rotatedTest2CrossSphereRegion ⊆ unitOpenCube := by
  rintro _ ⟨x, hx, rfl⟩
  let c : Fin 3 → ℝ := ![(0.5 : ℝ), 0.5, 0.5]
  have hv_sq : (x - c) 0 ^ 2 + (x - c) 1 ^ 2 + (x - c) 2 ^ 2 < (0.5 : ℝ) ^ 2 := by
    have hc : (x - c) 0 = x 0 - 0.5 ∧ (x - c) 1 = x 1 - 0.5 ∧ (x - c) 2 = x 2 - 0.5 := by
      simp [c]
    rw [hc.1, hc.2.1, hc.2.2]
    rcases hx with ((hs | hbx) | hby) | hbz
    · linarith [hs.2]
    · have h0 : (x 0 - 0.5) ^ 2 < 0.3 ^ 2 := by nlinarith [abs_lt.mp hbx.2.1]
      have h1 : (x 1 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hbx.2.2.1]
      have h2 : (x 2 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hbx.2.2.2]
      linarith
    · have h0 : (x 0 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hby.2.1]
      have h1 : (x 1 - 0.5) ^ 2 < 0.3 ^ 2 := by nlinarith [abs_lt.mp hby.2.2.1]
      have h2 : (x 2 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hby.2.2.2]
      linarith
    · have h0 : (x 0 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hbz.2.1]
      have h1 : (x 1 - 0.5) ^ 2 < 0.075 ^ 2 := by nlinarith [abs_lt.mp hbz.2.2.1]
      have h2 : (x 2 - 0.5) ^ 2 < 0.3 ^ 2 := by nlinarith [abs_lt.mp hbz.2.2.2]
      linarith
  have hrot_sq : ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec (x - c)) 0 ^ 2 +
      ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec (x - c)) 1 ^ 2 +
      ((eulerRot (Real.pi / 5) (Real.pi / 7) (Real.pi / 9)).mulVec (x - c)) 2 ^ 2 <
        (0.5 : ℝ) ^ 2 := by
    rwa [eulerRot_mulVec_sum_sq]
  intro d; rw [Set.mem_Ioo]
  have hbnd := abs_coord_lt_of_sum_sq_lt (by norm_num) hrot_sq d
  dsimp only [c] at hbnd
  have hcd : ![(0.5 : ℝ), 0.5, 0.5] d = 0.5 := by fin_cases d <;> rfl
  simp only [Pi.add_apply, hcd]
  exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩

/-- `test2CrossSphereRegion` lies inside `unitOpenCube` and contains both the sphere center
`[0.5, 0.5, 0.5]` and arm points such as `[0.75, 0.5, 0.5]` outside the central ball. -/
theorem test2CrossSphereRegion_props :
    test2CrossSphereRegion ⊆ unitOpenCube ∧
      ![(0.5 : ℝ), 0.5, 0.5] ∈ test2CrossSphereRegion ∧
      ![(0.75 : ℝ), 0.5, 0.5] ∈ test2CrossSphereRegion := by
  refine ⟨fun _ hx ↦ ?_, ?_, ?_⟩
  · rcases hx with ((h | h) | h) | h <;> exact h.1
  · left; left; left; exact ⟨fun d ↦ by fin_cases d <;> norm_num, by norm_num⟩
  · left; left; right
    refine ⟨fun d ↦ by fin_cases d <;> norm_num, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Smooth divergence-free shearing velocity field on `(0, 1)^3` whose coordinate components
depend only on the two transverse spatial coordinates and therefore satisfy
`∂u_0/∂x_0 = ∂u_1/∂x_1 = ∂u_2/∂x_2 = 0`. -/
noncomputable def test2Velocity (T t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![25 * Real.sin (2 * Real.pi * x 1) ^ 2 * Real.sin (2 * Real.pi * x 2) *
      x 1 * (x 1 - 1) * x 2 * (x 2 - 1) * Real.cos (Real.pi * t / T),
    25 * Real.sin (2 * Real.pi * x 2) ^ 2 * Real.sin (2 * Real.pi * x 0) *
      x 2 * (x 2 - 1) * x 0 * (x 0 - 1) * Real.cos (Real.pi * t / T),
    25 * Real.sin (2 * Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
      x 0 * (x 0 - 1) * x 1 * (x 1 - 1) * Real.cos (Real.pi * t / T)]

theorem test2Velocity_def (T t : ℝ) (x : Fin 3 → ℝ) :
    test2Velocity T t x =
      ![25 * Real.sin (2 * Real.pi * x 1) ^ 2 * Real.sin (2 * Real.pi * x 2) *
          x 1 * (x 1 - 1) * x 2 * (x 2 - 1) * Real.cos (Real.pi * t / T),
        25 * Real.sin (2 * Real.pi * x 2) ^ 2 * Real.sin (2 * Real.pi * x 0) *
          x 2 * (x 2 - 1) * x 0 * (x 0 - 1) * Real.cos (Real.pi * t / T),
        25 * Real.sin (2 * Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
          x 0 * (x 0 - 1) * x 1 * (x 1 - 1) * Real.cos (Real.pi * t / T)] := by rfl

@[simp, grind =] theorem test2Velocity_zero (T t : ℝ) (x : Fin 3 → ℝ) :
    test2Velocity T t x 0 =
      25 * Real.sin (2 * Real.pi * x 1) ^ 2 * Real.sin (2 * Real.pi * x 2) *
        x 1 * (x 1 - 1) * x 2 * (x 2 - 1) * Real.cos (Real.pi * t / T) := by rfl

@[simp, grind =] theorem test2Velocity_one (T t : ℝ) (x : Fin 3 → ℝ) :
    test2Velocity T t x 1 =
      25 * Real.sin (2 * Real.pi * x 2) ^ 2 * Real.sin (2 * Real.pi * x 0) *
        x 2 * (x 2 - 1) * x 0 * (x 0 - 1) * Real.cos (Real.pi * t / T) := by rfl

@[simp, grind =] theorem test2Velocity_two (T t : ℝ) (x : Fin 3 → ℝ) :
    test2Velocity T t x 2 =
      25 * Real.sin (2 * Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
        x 0 * (x 0 - 1) * x 1 * (x 1 - 1) * Real.cos (Real.pi * t / T) := by rfl

/-- `test2Velocity T t` is everywhere differentiable on `Fin 3 → ℝ`. -/
theorem differentiable_test2Velocity (T t : ℝ) : Differentiable ℝ (test2Velocity T t) := by
  rw [differentiable_pi]; intro d
  fin_cases d
  · simp only [Fin.zero_eta, test2Velocity_zero]; fun_prop
  · simp only [Fin.mk_one, test2Velocity_one]; fun_prop
  · simp only [Fin.reduceFinMk, test2Velocity_two]; fun_prop

/-- Every diagonal coordinate partial derivative `∂u_d/∂x_d` of `test2Velocity T t` vanishes
identically. -/
theorem partialDeriv_test2Velocity_diag (T t : ℝ) (x : Fin 3 → ℝ) (d : Fin 3) :
    partialDeriv d (fun y ↦ test2Velocity T t y d) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y ↦ test2Velocity T t y d) x :=
    (differentiable_pi.mp (differentiable_test2Velocity T t) d) x
  rw [partialDeriv_eq_deriv_update d hd]
  fin_cases d
  · simp [Fin.zero_eta, Function.update]
  · simp [Fin.mk_one, Function.update]
  · simp [Fin.reduceFinMk, Function.update]

/-- `test2Velocity T t` has zero divergence everywhere on `Fin 3 → ℝ`. -/
@[simp] theorem divergence_test2Velocity (T t : ℝ) (x : Fin 3 → ℝ) :
    divergence (test2Velocity T t) x = 0 := by
  rw [divergence_def]
  exact Finset.sum_eq_zero fun d _ ↦ partialDeriv_test2Velocity_diag T t x d

/-- Time-reversal antisymmetry around `t = T / 2` for `T ≠ 0`:
`test2Velocity T (T - t) x = -test2Velocity T t x`. -/
theorem test2Velocity_time_symm {T : ℝ} (hT : T ≠ 0) (t : ℝ) (x : Fin 3 → ℝ) :
    test2Velocity T (T - t) x = -test2Velocity T t x := by
  have harg : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by field_simp [hT]
  ext d; fin_cases d <;> simp [test2Velocity_def, harg, Real.cos_pi_sub]

end ZeroDiagShearingBenchmark

/-! ### 6. General Divergence-Free Vortex Benchmark and CFL Bound -/

section GeneralDivergenceFreeVortex

/-- Open spherical initial fluid region centered at `[0.35, 0.35, 0.35]` with radius `0.15`
inside `(0, 1)^3`. -/
def test3SphereRegion : Set (Fin 3 → ℝ) :=
  {x ∈ unitOpenCube | (x 0 - 0.35) ^ 2 + (x 1 - 0.35) ^ 2 + (x 2 - 0.35) ^ 2 < (0.15 : ℝ) ^ 2}

theorem test3SphereRegion_def :
    test3SphereRegion =
      {x ∈ unitOpenCube |
        (x 0 - 0.35) ^ 2 + (x 1 - 0.35) ^ 2 + (x 2 - 0.35) ^ 2 < (0.15 : ℝ) ^ 2} := by rfl

@[simp, grind =] theorem mem_test3SphereRegion_iff (x : Fin 3 → ℝ) :
    x ∈ test3SphereRegion ↔
      x ∈ unitOpenCube ∧
        (x 0 - 0.35) ^ 2 + (x 1 - 0.35) ^ 2 + (x 2 - 0.35) ^ 2 < (0.15 : ℝ) ^ 2 := by rfl

/-- `test3SphereRegion` is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_test3SphereRegion : MeasurableSet test3SphereRegion := by
  rw [test3SphereRegion_def]
  exact (isOpen_unitOpenCube.inter (isOpen_lt_const
    (f := fun x ↦ (x 0 - 0.35) ^ 2 + (x 1 - 0.35) ^ 2 + (x 2 - 0.35) ^ 2) (by fun_prop)
    ((0.15 : ℝ) ^ 2))).measurableSet

/-- `test3SphereRegion` lies inside `unitOpenCube`. -/
theorem test3SphereRegion_subset_unitOpenCube : test3SphereRegion ⊆ unitOpenCube :=
  fun _ hx ↦ hx.1

/-- `test3SphereRegion` is convex in `Fin 3 → ℝ`. -/
theorem convex_test3SphereRegion : Convex ℝ test3SphereRegion := by
  rw [convex_iff_forall_pos]; intro x hx y hy a b ha hb hab
  refine ⟨fun d ↦ ?_, ?_⟩
  · have hxd := hx.1 d; have hyd := hy.1 d
    simp only [Set.mem_Ioo, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxd hyd ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · have hx' := hx.2; have hy' := hy.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_convex_comb_sub_le_local ha.le hb.le hab (x 0) (y 0) 0.35,
      sq_convex_comb_sub_le_local ha.le hb.le hab (x 1) (y 1) 0.35,
      sq_convex_comb_sub_le_local ha.le hb.le hab (x 2) (y 2) 0.35]

/-- The sphere center `[0.35, 0.35, 0.35]` belongs to `test3SphereRegion`. -/
theorem center_mem_test3SphereRegion : ![(0.35 : ℝ), 0.35, 0.35] ∈ test3SphereRegion := by
  refine ⟨fun d ↦ by fin_cases d <;> norm_num, ?_⟩
  norm_num

/-- Smooth three-dimensional divergence-free vortex velocity field whose individual diagonal
partial derivatives `∂u_d/∂x_d` do not vanish identically. -/
noncomputable def test3Velocity (T t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
      Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T),
    -(Real.sin (Real.pi * x 1) ^ 2) * Real.sin (2 * Real.pi * x 0) *
      Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T),
    -(Real.sin (Real.pi * x 2) ^ 2) * Real.sin (2 * Real.pi * x 0) *
      Real.sin (2 * Real.pi * x 1) * Real.cos (Real.pi * t / T)]

theorem test3Velocity_def (T t : ℝ) (x : Fin 3 → ℝ) :
    test3Velocity T t x =
      ![2 * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
          Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T),
        -(Real.sin (Real.pi * x 1) ^ 2) * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T),
        -(Real.sin (Real.pi * x 2) ^ 2) * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 1) * Real.cos (Real.pi * t / T)] := by rfl

@[simp, grind =] theorem test3Velocity_zero (T t : ℝ) (x : Fin 3 → ℝ) :
    test3Velocity T t x 0 =
      2 * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) := by rfl

@[simp, grind =] theorem test3Velocity_one (T t : ℝ) (x : Fin 3 → ℝ) :
    test3Velocity T t x 1 =
      -(Real.sin (Real.pi * x 1) ^ 2) * Real.sin (2 * Real.pi * x 0) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) := by rfl

@[simp, grind =] theorem test3Velocity_two (T t : ℝ) (x : Fin 3 → ℝ) :
    test3Velocity T t x 2 =
      -(Real.sin (Real.pi * x 2) ^ 2) * Real.sin (2 * Real.pi * x 0) *
        Real.sin (2 * Real.pi * x 1) * Real.cos (Real.pi * t / T) := by rfl

/-- `test3Velocity T t` is everywhere differentiable on `Fin 3 → ℝ`. -/
theorem differentiable_test3Velocity (T t : ℝ) : Differentiable ℝ (test3Velocity T t) := by
  rw [differentiable_pi]; intro d
  fin_cases d
  · simp only [Fin.zero_eta, test3Velocity_zero]; fun_prop
  · simp only [Fin.mk_one, test3Velocity_one]; fun_prop
  · simp only [Fin.reduceFinMk, test3Velocity_two]; fun_prop

private lemma hasDerivAt_sin_pi_sq (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r) ^ 2)
      (Real.pi * Real.sin (2 * Real.pi * s)) s := by
  have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
      (Real.cos (Real.pi * s) * Real.pi) s := (Real.hasDerivAt_sin (Real.pi * s)).comp s harg
  have hmul := hsin.fun_mul hsin
  have hpow : (fun r : ℝ ↦ Real.sin (Real.pi * r) ^ 2) =
      fun r : ℝ ↦ Real.sin (Real.pi * r) * Real.sin (Real.pi * r) := by ext r; ring
  rw [hpow]
  refine hmul.congr_deriv ?_
  have hdouble : Real.sin (2 * Real.pi * s) =
      2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) := by
    rw [show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.sin_two_mul]
  rw [hdouble]; ring

/-- Explicit diagonal coordinate partial derivatives `∂u_0/∂x_0`, `∂u_1/∂x_1`, and `∂u_2/∂x_2`
of `test3Velocity T t` at `x`. -/
theorem partialDeriv_test3Velocity_diag (T t : ℝ) (x : Fin 3 → ℝ) :
    partialDeriv 0 (fun y ↦ test3Velocity T t y 0) x =
      2 * Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) ∧
    partialDeriv 1 (fun y ↦ test3Velocity T t y 1) x =
      -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) ∧
    partialDeriv 2 (fun y ↦ test3Velocity T t y 2) x =
      -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) := by
  have hd : ∀ d : Fin 3, DifferentiableAt ℝ (fun y ↦ test3Velocity T t y d) x :=
    fun d ↦ (differentiable_pi.mp (differentiable_test3Velocity T t) d) x
  rw [partialDeriv_eq_deriv_update 0 (hd 0), partialDeriv_eq_deriv_update 1 (hd 1),
    partialDeriv_eq_deriv_update 2 (hd 2)]
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun s ↦ test3Velocity T t (Function.update x 0 s) 0) =
        fun s ↦ (2 * Real.sin (2 * Real.pi * x 1) * Real.sin (2 * Real.pi * x 2) *
          Real.cos (Real.pi * t / T)) * Real.sin (Real.pi * s) ^ 2 := by
      ext s; simp [Function.update]; ring
    rw [hfun, ((hasDerivAt_sin_pi_sq (x 0)).const_mul _).deriv]; ring
  · have hfun : (fun s ↦ test3Velocity T t (Function.update x 1 s) 1) =
        fun s ↦ (-(Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 2) *
          Real.cos (Real.pi * t / T))) * Real.sin (Real.pi * s) ^ 2 := by
      ext s; simp [Function.update]; ring
    rw [hfun, ((hasDerivAt_sin_pi_sq (x 1)).const_mul _).deriv]; ring
  · have hfun : (fun s ↦ test3Velocity T t (Function.update x 2 s) 2) =
        fun s ↦ (-(Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
          Real.cos (Real.pi * t / T))) * Real.sin (Real.pi * s) ^ 2 := by
      ext s; simp [Function.update]; ring
    rw [hfun, ((hasDerivAt_sin_pi_sq (x 2)).const_mul _).deriv]; ring

/-- `test3Velocity T t` has zero divergence everywhere (`2π - π - π = 0`). -/
@[simp] theorem divergence_test3Velocity (T t : ℝ) (x : Fin 3 → ℝ) :
    divergence (test3Velocity T t) x = 0 := by
  obtain ⟨h0, h1, h2⟩ := partialDeriv_test3Velocity_diag T t x
  rw [divergence_def, Fin.sum_univ_three, h0, h1, h2]; ring

/-- Every diagonal partial derivative `∂u_d/∂x_d` of `test3Velocity 2 0` is strictly nonzero at an
interior point of `unitOpenCube` (`x = [1/4, 1/4, 1/4]`). -/
theorem exists_partialDeriv_test3Velocity_ne_zero (d : Fin 3) :
    ∃ x ∈ unitOpenCube, partialDeriv d (fun y ↦ test3Velocity 2 0 y d) x ≠ 0 := by
  let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / 4
  have hx₀ : x₀ ∈ unitOpenCube := fun i ↦ by dsimp [x₀]; norm_num
  refine ⟨x₀, hx₀, ?_⟩
  obtain ⟨h0, h1, h2⟩ := partialDeriv_test3Velocity_diag 2 0 x₀
  have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * 0 / 2) = 1 := by simp
  fin_cases d
  · change partialDeriv 0 (fun y ↦ test3Velocity 2 0 y 0) x₀ ≠ 0
    rw [h0]; dsimp [x₀]; rw [hsin, hcos]; norm_num [Real.pi_ne_zero]
  · change partialDeriv 1 (fun y ↦ test3Velocity 2 0 y 1) x₀ ≠ 0
    rw [h1]; dsimp [x₀]; rw [hsin, hcos]; norm_num [Real.pi_ne_zero]
  · change partialDeriv 2 (fun y ↦ test3Velocity 2 0 y 2) x₀ ≠ 0
    rw [h2]; dsimp [x₀]; rw [hsin, hcos]; norm_num [Real.pi_ne_zero]

/-- Time-reversal antisymmetry around `t = T / 2` for `T ≠ 0`:
`test3Velocity T (T - t) x = -test3Velocity T t x`. -/
theorem test3Velocity_time_symm {T : ℝ} (hT : T ≠ 0) (t : ℝ) (x : Fin 3 → ℝ) :
    test3Velocity T (T - t) x = -test3Velocity T t x := by
  have harg : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by field_simp [hT]
  ext d; fin_cases d <;> simp [test3Velocity_def, harg, Real.cos_pi_sub]

private lemma abs_sin_sq_mul_three_le_one (a b c θ : ℝ) :
    |Real.sin a ^ 2 * Real.sin b * Real.sin c * Real.cos θ| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have ha0 : 0 ≤ |Real.sin a| := abs_nonneg _
  have hb0 : 0 ≤ |Real.sin b| := abs_nonneg _
  have hc0 : 0 ≤ |Real.sin c| := abs_nonneg _
  have hθ0 : 0 ≤ |Real.cos θ| := abs_nonneg _
  have h1 : |Real.sin a| ^ 2 ≤ 1 := by nlinarith [Real.abs_sin_le_one a]
  have h2 : |Real.sin a| ^ 2 * |Real.sin b| ≤ 1 := by nlinarith [Real.abs_sin_le_one b]
  have h3 : |Real.sin a| ^ 2 * |Real.sin b| * |Real.sin c| ≤ 1 := by
    nlinarith [Real.abs_sin_le_one c]
  nlinarith [Real.abs_cos_le_one θ]

/-- Uniform pointwise speed bound `|test3Velocity T t x d| ≤ 2` across all times `t`, periods `T`,
points `x ∈ ℝ^3`, and coordinate axes `d`. -/
theorem abs_test3Velocity_le_two (T t : ℝ) (x : Fin 3 → ℝ) (d : Fin 3) :
    |test3Velocity T t x d| ≤ 2 := by
  fin_cases d
  · simp only [Fin.zero_eta, test3Velocity_zero]
    have hrew : 2 * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) =
        2 * (Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) *
          Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sin_sq_mul_three_le_one (Real.pi * x 0) (2 * Real.pi * x 1)
      (2 * Real.pi * x 2) (Real.pi * t / T)]
  · simp only [Fin.mk_one, test3Velocity_one]
    have hrew : -(Real.sin (Real.pi * x 1) ^ 2) * Real.sin (2 * Real.pi * x 0) *
        Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T) =
        -(Real.sin (Real.pi * x 1) ^ 2 * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 2) * Real.cos (Real.pi * t / T)) := by ring
    rw [hrew, abs_neg]
    linarith [abs_sin_sq_mul_three_le_one (Real.pi * x 1) (2 * Real.pi * x 0)
      (2 * Real.pi * x 2) (Real.pi * t / T)]
  · simp only [Fin.reduceFinMk, test3Velocity_two]
    have hrew : -(Real.sin (Real.pi * x 2) ^ 2) * Real.sin (2 * Real.pi * x 0) *
        Real.sin (2 * Real.pi * x 1) * Real.cos (Real.pi * t / T) =
        -(Real.sin (Real.pi * x 2) ^ 2 * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 1) * Real.cos (Real.pi * t / T)) := by ring
    rw [hrew, abs_neg]
    linarith [abs_sin_sq_mul_three_le_one (Real.pi * x 2) (2 * Real.pi * x 0)
      (2 * Real.pi * x 1) (Real.pi * t / T)]

/-- Under the time-step scaling `Δt = 0.1 Δx` for any positive mesh spacing `dx > 0`, every
directional Courant number `|u_d| Δt / Δx` of `test3Velocity` satisfies `≤ 0.2` and `< 1`. -/
theorem courant_test3Velocity_lt_one {dx : ℝ} (hdx : 0 < dx) (T t : ℝ) (x : Fin 3 → ℝ)
    (d : Fin 3) :
    |test3Velocity T t x d| * (0.1 * dx) / dx ≤ 0.2 ∧
      |test3Velocity T t x d| * (0.1 * dx) / dx < 1 := by
  have hcancel : |test3Velocity T t x d| * (0.1 * dx) / dx = 0.1 * |test3Velocity T t x d| := by
    field_simp [hdx.ne']
  have hle := abs_test3Velocity_le_two T t x d
  rw [hcancel]
  exact ⟨by linarith, by linarith⟩

end GeneralDivergenceFreeVortex

end Papers.arxiv_2507_05218
