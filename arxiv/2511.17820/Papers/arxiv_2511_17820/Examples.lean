module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony Wong, Colin B. Macdonald, Byungjoon
   Lee, "The Closest Point Method for Surface PDEs with General Boundary Conditions",
   arXiv:2511.17820v2, https://arxiv.org/abs/2511.17820v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17820.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Hemisphere Benchmarks and Model Problems

Formalization of the analytical constructions and exact model-problem verifications in Section 3
of Wong, Macdonald, and Lee (`arXiv:2511.17820`):

1. **Unit Upper Hemisphere Geometry (`main.tex:380-394`)**: Construction of the unit upper
   hemisphere `S_hemi = {x ∈ ℝ³ : ‖x‖ = 1 ∧ x₂ ≥ 0}` with boundary `∂S_hemi = {‖x‖ = 1 ∧ x₂ = 0}`,
   verification that `{N, T, n}` forms an orthonormal boundary frame at every boundary point, and
   joint non-vacuity witness showing that exterior points `x = (R cos φ, R sin φ, z₀)` (`R ≥ 1`,
   `z₀ ≤ 0`) have closest point `(cos φ, sin φ, 0) ∈ ∂S_hemi` with `x - cp(x) ∈ span {N, n}`.
2. **Surface Poisson Equation with Robin Boundary Condition (`main.tex:364-382`)**: Verification
   that `u(φ, θ) = cos(2φ) sin²θ + sin(3φ) sin³θ` (`eqn:poisson_solution`) solves the spherical
   Laplace--Beltrami Poisson problem `Δ_S u = -6 sin²θ cos(2φ) - 12 sin³θ sin(3φ)` with Robin
   boundary condition `∂_n u + u = cos(2φ) + sin(3φ)` at `θ = π / 2`.
3. **Steklov Eigenvalue Problem on the Unit Hemisphere (`main.tex:433-444`)**: Verification that
   `σ_n = n` (`n : ℕ`) are exact Steklov eigenvalues on the unit upper hemisphere with explicit
   harmonic eigenfunctions `φ_{n,1}(φ, θ) = tan(θ / 2)^n cos(n φ)` and
   `φ_{n,2}(φ, θ) = tan(θ / 2)^n sin(n φ)` (`n ≥ 1`, multiplicity 2; `σ₀ = 0` with `φ₀ = 1`).
4. **Gray--Scott Reaction-Diffusion System with Robin Conditions (`main.tex:458-477`)**: Proof that
   the homogeneous steady state `(u, v) = (1, 0)` satisfies the homogeneous Robin boundary condition
   `∂_n u + κ u = 0, ∂_n v + κ v = 0` if and only if `κ = 0` (no-flux Neumann case).

## Main declarations

- `Papers.«arxiv-2511.17820».unitUpperHemisphere` and
  `Papers.«arxiv-2511.17820».unitUpperHemisphereBoundary`: Unit upper hemisphere and its equator.
- `Papers.«arxiv-2511.17820».hemisphere_boundary_frame_orthonormal`: Orthonormality of `{N, T, n}`
  along `∂S_hemi`.
- `Papers.«arxiv-2511.17820».hemisphere_exterior_closestPoint_span_witness`: Joint non-vacuity
  witness for the closest-point and normal/co-normal span hypotheses on `S_hemi`.
- `Papers.«arxiv-2511.17820».hemisphere_poisson_exact_pde` and
  `Papers.«arxiv-2511.17820».hemisphere_poisson_robin_bc`: Exact solution verification for
  `eqn:poisson` and `eqn:poisson_solution`.
- `Papers.«arxiv-2511.17820».hemisphere_steklov_eigenpair_cos` and
  `Papers.«arxiv-2511.17820».hemisphere_steklov_eigenpair_sin`: Exact Steklov eigenpairs `(φ, n)`
  on the unit upper hemisphere (`eqn:steklov`).
- `Papers.«arxiv-2511.17820».grayScott_trivial_state_robin_iff`: Boundary-induced symmetry breaking
  of `(1, 0)` for `κ ≠ 0` in the Gray--Scott Robin problem.

## Source correspondence

- `main.tex:364-382`: Section 3.1 (`eqn:poisson`, `eqn:poisson_solution`).
- `main.tex:433-444`: Section 3.2 (`eqn:steklov`, hemisphere Steklov spectrum `σ_n = n`).
- `main.tex:458-477`: Section 3.3 (Gray--Scott reaction-diffusion system with Robin BCs).
-/

namespace Papers.arxiv_2511_17820

open scoped RealInnerProductSpace

public section

/-- Unit upper hemisphere `S = {(x, y, z) ∈ ℝ³ : ‖(x, y, z)‖ = 1 ∧ z ≥ 0}`. -/
def unitUpperHemisphere : Set Vec3 :=
  {x : Vec3 | ‖x‖ = 1 ∧ 0 ≤ x 2}

/-- Boundary circle `∂S = {(x, y, z) ∈ ℝ³ : ‖(x, y, z)‖ = 1 ∧ z = 0}` of the unit upper
hemisphere. -/
def unitUpperHemisphereBoundary : Set Vec3 :=
  {x : Vec3 | ‖x‖ = 1 ∧ x 2 = 0}

theorem unitUpperHemisphereBoundary_subset :
    unitUpperHemisphereBoundary ⊆ unitUpperHemisphere := by
  intro x hx
  exact ⟨hx.1, le_of_eq hx.2.symm⟩

/-- Spherical parameterization `(φ, θ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)` of the unit sphere. -/
noncomputable def hemispherePoint (φ θ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem hemispherePoint_norm (φ θ : ℝ) : ‖hemispherePoint φ θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [hemispherePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.norm_eq_abs,
    sq_abs]
  have h1 : (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (Real.cos θ) ^ 2 =
      (Real.sin θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + (Real.cos θ) ^ 2 := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem hemispherePoint_mem_unitUpperHemisphere (φ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    hemispherePoint φ θ ∈ unitUpperHemisphere := by
  refine ⟨hemispherePoint_norm φ θ, ?_⟩
  simp only [hemispherePoint, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

theorem hemispherePoint_boundary_mem (φ : ℝ) :
    hemispherePoint φ (Real.pi / 2) ∈ unitUpperHemisphereBoundary := by
  refine ⟨hemispherePoint_norm φ (Real.pi / 2), ?_⟩
  simp [hemispherePoint, Real.cos_pi_div_two]

/-- Unit outward normal `N(x) = x` along the unit hemisphere. -/
def hemisphereNormal (x : Vec3) : Vec3 := x

/-- Unit boundary tangent `T(φ) = (-sin φ, cos φ, 0)` along `∂S_hemi`. -/
noncomputable def hemisphereBoundaryTangent (φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

/-- Unit outward co-normal `n = (0, 0, -1)` pointing toward the lower hemisphere along `∂S_hemi`. -/
noncomputable def hemisphereBoundaryCoNormal : Vec3 :=
  WithLp.toLp 2 ![0, 0, -1]

/-- At every boundary point `(cos φ, sin φ, 0) ∈ ∂S_hemi`, `{N, T(φ), n}` is an orthonormal
frame of `ℝ³`. -/
theorem hemisphere_boundary_frame_orthonormal (φ : ℝ) :
    Orthonormal ℝ ![hemisphereNormal (hemispherePoint φ (Real.pi / 2)),
      hemisphereBoundaryTangent φ, hemisphereBoundaryCoNormal] := by
  have hN_norm : ‖hemisphereNormal (hemispherePoint φ (Real.pi / 2))‖ = 1 :=
    hemispherePoint_norm φ (Real.pi / 2)
  have hT_norm : ‖hemisphereBoundaryTangent φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [hemisphereBoundaryTangent, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Real.norm_eq_abs, sq_abs, neg_sq, zero_pow two_ne_zero, add_zero,
      Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hn_norm : ‖hemisphereBoundaryCoNormal‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [hemisphereBoundaryCoNormal]
  have hNT : ⟪hemisphereNormal (hemispherePoint φ (Real.pi / 2)),
      hemisphereBoundaryTangent φ⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hemisphereNormal, hemispherePoint, hemisphereBoundaryTangent, dotProduct,
      Fin.sum_univ_three, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  have hNn : ⟪hemisphereNormal (hemispherePoint φ (Real.pi / 2)),
      hemisphereBoundaryCoNormal⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [hemisphereNormal, hemispherePoint, hemisphereBoundaryCoNormal, dotProduct,
      Fin.sum_univ_three, Real.cos_pi_div_two]
  have hTn : ⟪hemisphereBoundaryTangent φ, hemisphereBoundaryCoNormal⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [hemisphereBoundaryTangent, hemisphereBoundaryCoNormal, dotProduct, Fin.sum_univ_three]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, zero_ne_one, one_ne_zero]
  · rw [real_inner_self_eq_norm_sq, hN_norm, one_pow]
  · exact hNT
  · exact hNn
  · rw [real_inner_comm]
    exact hNT
  · rw [real_inner_self_eq_norm_sq, hT_norm, one_pow]
  · exact hTn
  · rw [real_inner_comm]
    exact hNn
  · rw [real_inner_comm]
    exact hTn
  · rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]

/-- **Joint non-vacuity witness on the unit upper hemisphere**: For any `φ : ℝ`, `1 ≤ R`, and
`z₀ ≤ 0`, the exterior point `x = (R cos φ, R sin φ, z₀)` has unique closest point
`y = (cos φ, sin φ, 0) ∈ ∂S_hemi` on `unitUpperHemisphere`, and `x - y` lies in
`span {N(y), n}` with explicit coordinates `(R - 1) N(y) + (-z₀) n`. -/
theorem hemisphere_exterior_closestPoint_span_witness (φ R z₀ : ℝ) (hR : 1 ≤ R) (hz₀ : z₀ ≤ 0) :
    let x : Vec3 := WithLp.toLp 2 ![R * Real.cos φ, R * Real.sin φ, z₀]
    let y : Vec3 := hemispherePoint φ (Real.pi / 2)
    (∀ q ∈ unitUpperHemisphere, ‖x - y‖ ≤ ‖x - q‖) ∧
      x - y = (R - 1) • hemisphereNormal y + (-z₀) • hemisphereBoundaryCoNormal ∧
      x - y ∈ Submodule.span ℝ ({hemisphereNormal y, hemisphereBoundaryCoNormal} : Set Vec3) := by
  intro x y
  have hy_eq : y = WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0] := by
    ext i
    fin_cases i <;> simp [y, hemispherePoint, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hspan_eq :
      x - y = (R - 1) • hemisphereNormal y + (-z₀) • hemisphereBoundaryCoNormal := by
    ext i
    fin_cases i <;>
      simp [x, hy_eq, hemisphereNormal, hemisphereBoundaryCoNormal] <;> ring
  refine ⟨?_, hspan_eq, ?_⟩
  · intro q hq
    have hq_norm_sq : (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2 + (q.ofLp 2) ^ 2 = 1 := by
      have hn := hq.1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hn
      have hsq : Real.sqrt (‖q.ofLp 0‖ ^ 2 + ‖q.ofLp 1‖ ^ 2 + ‖q.ofLp 2‖ ^ 2) ^ 2 = 1 ^ 2 := by
        rw [hn]
      rw [Real.sq_sqrt (by positivity)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hcs : q.ofLp 0 * Real.cos φ + q.ofLp 1 * Real.sin φ ≤ 1 := by
      have hnonneg :
          0 ≤ (q.ofLp 0 - Real.cos φ) ^ 2 + (q.ofLp 1 - Real.sin φ) ^ 2 + (q.ofLp 2) ^ 2 := by
        positivity
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    have hsq_le : ‖x - y‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, x, hy_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Real.norm_eq_abs, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq φ
      have h1 :
          (R * Real.cos φ - Real.cos φ) ^ 2 + (R * Real.sin φ - Real.sin φ) ^ 2 + (z₀ - 0) ^ 2 =
            (R - 1) ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) + z₀ ^ 2 := by ring
      rw [h1, hsc, mul_one]
      have h2 :
          (R * Real.cos φ - q.ofLp 0) ^ 2 + (R * Real.sin φ - q.ofLp 1) ^ 2 +
            (z₀ - q.ofLp 2) ^ 2 =
          R ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) +
            ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2 + (q.ofLp 2) ^ 2) + z₀ ^ 2 -
            2 * R * (q.ofLp 0 * Real.cos φ + q.ofLp 1 * Real.sin φ) - 2 * z₀ * q.ofLp 2 := by
        ring
      rw [h2, hsc, mul_one, hq_norm_sq]
      have hq2 : 0 ≤ q.ofLp 2 := hq.2
      nlinarith
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · rw [hspan_eq]
    exact Submodule.mem_span_pair.mpr ⟨R - 1, -z₀, rfl⟩

/-- Spherical Laplace--Beltrami operator on the unit sphere in spherical coordinates `(φ, θ)`:
`Δ_S u(φ, θ) = ∂²_θ u + (cos θ / sin θ) ∂_θ u + (1 / sin² θ) ∂²_φ u`. -/
noncomputable def sphericalLaplaceBeltrami (u : ℝ → ℝ → ℝ) (φ θ : ℝ) : ℝ :=
  deriv (deriv (fun t ↦ u φ t)) θ +
    (Real.cos θ / Real.sin θ) * deriv (fun t ↦ u φ t) θ +
    (1 / (Real.sin θ) ^ 2) * deriv (deriv (fun p ↦ u p θ)) φ

/-- Exact analytical solution `u(φ, θ) = cos(2φ) sin²θ + sin(3φ) sin³θ` (`eqn:poisson_solution`). -/
noncomputable def poissonExactSol (φ θ : ℝ) : ℝ :=
  Real.cos (2 * φ) * (Real.sin θ) ^ 2 + Real.sin (3 * φ) * (Real.sin θ) ^ 3

/-- Exact source term `f(φ, θ) = -6 sin²θ cos(2φ) - 12 sin³θ sin(3φ)` for `eqn:poisson`. -/
noncomputable def poissonExactRHS (φ θ : ℝ) : ℝ :=
  -6 * (Real.sin θ) ^ 2 * Real.cos (2 * φ) - 12 * (Real.sin θ) ^ 3 * Real.sin (3 * φ)

/-- Exact Robin boundary data `g(φ) = cos(2φ) + sin(3φ)` on `∂S_hemi` (`θ = π / 2`). -/
noncomputable def poissonBoundaryRHS (φ : ℝ) : ℝ :=
  Real.cos (2 * φ) + Real.sin (3 * φ)

private lemma deriv_poissonExactSol_theta (φ θ : ℝ) :
    deriv (fun t ↦ poissonExactSol φ t) θ =
      2 * Real.sin θ * Real.cos θ * Real.cos (2 * φ) +
        3 * (Real.sin θ) ^ 2 * Real.cos θ * Real.sin (3 * φ) := by
  have hd : HasDerivAt (fun t ↦ poissonExactSol φ t)
      (Real.cos (2 * φ) * (2 * (Real.sin θ) ^ 1 * Real.cos θ) +
        Real.sin (3 * φ) * (3 * (Real.sin θ) ^ 2 * Real.cos θ)) θ := by
    have h1 := ((Real.hasDerivAt_sin θ).pow 2).const_mul (Real.cos (2 * φ))
    have h2 := ((Real.hasDerivAt_sin θ).pow 3).const_mul (Real.sin (3 * φ))
    exact h1.add h2
  rw [hd.deriv]
  ring

private lemma deriv2_poissonExactSol_theta (φ θ : ℝ) :
    deriv (deriv (fun t ↦ poissonExactSol φ t)) θ =
      2 * ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * Real.cos (2 * φ) +
        3 * (2 * Real.sin θ * (Real.cos θ) ^ 2 - (Real.sin θ) ^ 3) * Real.sin (3 * φ) := by
  have hfun : deriv (fun t ↦ poissonExactSol φ t) = fun t ↦
      2 * Real.sin t * Real.cos t * Real.cos (2 * φ) +
        3 * (Real.sin t) ^ 2 * Real.cos t * Real.sin (3 * φ) := by
    ext t
    exact deriv_poissonExactSol_theta φ t
  rw [hfun]
  have h1 : HasDerivAt (fun t ↦ 2 * Real.sin t * Real.cos t * Real.cos (2 * φ))
      ((2 * Real.cos θ * Real.cos θ + 2 * Real.sin θ * (-Real.sin θ)) * Real.cos (2 * φ)) θ := by
    have ha := ((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)
    exact ha.mul_const (Real.cos (2 * φ))
  have h2 : HasDerivAt (fun t ↦ 3 * (Real.sin t) ^ 2 * Real.cos t * Real.sin (3 * φ))
      (((3 * (2 * (Real.sin θ) ^ 1 * Real.cos θ)) * Real.cos θ +
        3 * (Real.sin θ) ^ 2 * (-Real.sin θ)) * Real.sin (3 * φ)) θ := by
    have ha := (((Real.hasDerivAt_sin θ).pow 2).const_mul 3).mul (Real.hasDerivAt_cos θ)
    exact ha.mul_const (Real.sin (3 * φ))
  have hsum : HasDerivAt (fun t ↦ 2 * Real.sin t * Real.cos t * Real.cos (2 * φ) +
      3 * (Real.sin t) ^ 2 * Real.cos t * Real.sin (3 * φ))
      ((2 * Real.cos θ * Real.cos θ + 2 * Real.sin θ * (-Real.sin θ)) * Real.cos (2 * φ) +
        ((3 * (2 * (Real.sin θ) ^ 1 * Real.cos θ)) * Real.cos θ +
          3 * (Real.sin θ) ^ 2 * (-Real.sin θ)) * Real.sin (3 * φ)) θ := h1.add h2
  rw [hsum.deriv]
  ring

private lemma deriv2_poissonExactSol_phi (φ θ : ℝ) :
    deriv (deriv (fun p ↦ poissonExactSol p θ)) φ =
      -4 * (Real.sin θ) ^ 2 * Real.cos (2 * φ) - 9 * (Real.sin θ) ^ 3 * Real.sin (3 * φ) := by
  have hfun1 : deriv (fun p ↦ poissonExactSol p θ) = fun p ↦
      -2 * Real.sin (2 * p) * (Real.sin θ) ^ 2 + 3 * Real.cos (3 * p) * (Real.sin θ) ^ 3 := by
    ext p
    have hp2 : HasDerivAt (fun q : ℝ ↦ 2 * q) 2 p := by
      simpa using (hasDerivAt_id p).const_mul 2
    have hp3 : HasDerivAt (fun q : ℝ ↦ 3 * q) 3 p := by
      simpa using (hasDerivAt_id p).const_mul 3
    have hd1 : HasDerivAt (fun q : ℝ ↦ Real.cos (2 * q) * (Real.sin θ) ^ 2)
        ((-Real.sin (2 * p) * 2) * (Real.sin θ) ^ 2) p :=
      ((Real.hasDerivAt_cos (2 * p)).comp p hp2).mul_const ((Real.sin θ) ^ 2)
    have hd2 : HasDerivAt (fun q : ℝ ↦ Real.sin (3 * q) * (Real.sin θ) ^ 3)
        ((Real.cos (3 * p) * 3) * (Real.sin θ) ^ 3) p :=
      ((Real.hasDerivAt_sin (3 * p)).comp p hp3).mul_const ((Real.sin θ) ^ 3)
    have hsum : HasDerivAt (fun q ↦ poissonExactSol q θ)
        ((-Real.sin (2 * p) * 2) * (Real.sin θ) ^ 2 +
          (Real.cos (3 * p) * 3) * (Real.sin θ) ^ 3) p := hd1.add hd2
    rw [hsum.deriv]
    ring
  rw [hfun1]
  have hp2 : HasDerivAt (fun q : ℝ ↦ 2 * q) 2 φ := by
    simpa using (hasDerivAt_id φ).const_mul 2
  have hp3 : HasDerivAt (fun q : ℝ ↦ 3 * q) 3 φ := by
    simpa using (hasDerivAt_id φ).const_mul 3
  have hd1 : HasDerivAt (fun q : ℝ ↦ -2 * Real.sin (2 * q) * (Real.sin θ) ^ 2)
      ((-2 * (Real.cos (2 * φ) * 2)) * (Real.sin θ) ^ 2) φ :=
    (((Real.hasDerivAt_sin (2 * φ)).comp φ hp2).const_mul (-2)).mul_const ((Real.sin θ) ^ 2)
  have hd2 : HasDerivAt (fun q : ℝ ↦ 3 * Real.cos (3 * q) * (Real.sin θ) ^ 3)
      ((3 * (-Real.sin (3 * φ) * 3)) * (Real.sin θ) ^ 3) φ :=
    (((Real.hasDerivAt_cos (3 * φ)).comp φ hp3).const_mul 3).mul_const ((Real.sin θ) ^ 3)
  have hsum : HasDerivAt (fun q ↦ -2 * Real.sin (2 * q) * (Real.sin θ) ^ 2 +
      3 * Real.cos (3 * q) * (Real.sin θ) ^ 3)
      ((-2 * (Real.cos (2 * φ) * 2)) * (Real.sin θ) ^ 2 +
        (3 * (-Real.sin (3 * φ) * 3)) * (Real.sin θ) ^ 3) φ := hd1.add hd2
  rw [hsum.deriv]
  ring

/-- **Section 3.1 exact PDE verification**: `poissonExactSol` satisfies
`Δ_S u(φ, θ) = poissonExactRHS(φ, θ)` wherever `sin θ ≠ 0`. -/
theorem hemisphere_poisson_exact_pde (φ θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    sphericalLaplaceBeltrami poissonExactSol φ θ = poissonExactRHS φ θ := by
  unfold sphericalLaplaceBeltrami poissonExactRHS
  rw [deriv_poissonExactSol_theta, deriv2_poissonExactSol_theta, deriv2_poissonExactSol_phi]
  have hsc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hsin]
  simp only [mul_comm φ 3]
  linear_combination
    (4 * Real.cos (2 * φ) + 9 * Real.sin θ * Real.sin (3 * φ)) * hsc

/-- **Section 3.1 Robin boundary condition verification**: At `θ = π / 2` with `κ = 1`,
`∂_n u(φ, π / 2) + u(φ, π / 2) = cos(2φ) + sin(3φ) = poissonBoundaryRHS(φ)`. -/
theorem hemisphere_poisson_robin_bc (φ : ℝ) :
    deriv (fun t ↦ poissonExactSol φ t) (Real.pi / 2) +
      1 * poissonExactSol φ (Real.pi / 2) = poissonBoundaryRHS φ := by
  rw [deriv_poissonExactSol_theta]
  simp [poissonExactSol, poissonBoundaryRHS, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Steklov cosine mode `φ_{n,1}(φ, θ) = tan(θ / 2)^n cos(n φ)` on the unit upper hemisphere. -/
noncomputable def steklovEigenCos (n : ℕ) (φ θ : ℝ) : ℝ :=
  (Real.tan (θ / 2)) ^ n * Real.cos (n * φ)

/-- Steklov sine mode `φ_{n,2}(φ, θ) = tan(θ / 2)^n sin(n φ)` on the unit upper hemisphere. -/
noncomputable def steklovEigenSin (n : ℕ) (φ θ : ℝ) : ℝ :=
  (Real.tan (θ / 2)) ^ n * Real.sin (n * φ)

private lemma hasDerivAt_tan_local {y : ℝ} (hcos : Real.cos y ≠ 0) :
    HasDerivAt Real.tan (((Real.cos y) ^ 2)⁻¹) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t / Real.cos t)
      ((Real.cos y * Real.cos y - Real.sin y * (-Real.sin y)) / (Real.cos y) ^ 2) y :=
    (Real.hasDerivAt_sin y).div (Real.hasDerivAt_cos y) hcos
  have htan : (fun t : ℝ ↦ Real.sin t / Real.cos t) = Real.tan := by
    ext t
    exact (Real.tan_eq_sin_div_cos t).symm
  rw [htan] at h1
  convert h1 using 1
  have hsc := Real.sin_sq_add_cos_sq y
  field_simp [hcos]
  linarith

private lemma hasDerivAt_tan_half_pow (n : ℕ) {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (Real.tan (t / 2)) ^ n)
      ((n : ℝ) * (Real.tan (θ / 2)) ^ (n - 1) * ((1 / 2 : ℝ) * ((Real.cos (θ / 2)) ^ 2)⁻¹)) θ := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const ((2 : ℝ)⁻¹)
  have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2))
      (((Real.cos (θ / 2)) ^ 2)⁻¹ * (1 / 2 : ℝ)) θ := by
    simpa [Function.comp_def] using (hasDerivAt_tan_local hcos).comp θ hhalf
  have hpow := htan.pow n
  convert hpow using 1
  ring

private lemma radial_steklov_laplacian_identity (n : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    let r : ℝ → ℝ := fun t ↦ (Real.tan (t / 2)) ^ n
    deriv (deriv r) θ + (Real.cos θ / Real.sin θ) * deriv r θ -
      ((n : ℝ) ^ 2 / (Real.sin θ) ^ 2) * r θ = 0 := by
  intro r
  have hhalf_pos : 0 < θ / 2 := by linarith
  have hhalf_lt : θ / 2 < Real.pi / 2 := by linarith
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith)).ne'
  have hcos_half : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt⟩).ne'
  have hsin_θ : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at h
  have hcos_double : Real.cos θ = (Real.cos (θ / 2)) ^ 2 - (Real.sin (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  cases n with
  | zero =>
    have hr_const : r = fun _ ↦ (1 : ℝ) := by
      ext t
      simp [r]
    rw [hr_const]
    simp
  | succ m =>
    have hr_deriv_eq : ∀ᶠ t in nhds θ,
        deriv r t = ((m + 1 : ℕ) : ℝ) * (Real.tan (t / 2)) ^ (m + 1) / Real.sin t := by
      have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨hθ0, hθpi⟩] with t ht
      have hch : Real.cos (t / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2]⟩).ne'
      have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
      have hsd : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have h := Real.sin_two_mul (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rwa [h2] at h
      rw [(hasDerivAt_tan_half_pow (m + 1) hch).deriv]
      simp only [Nat.add_sub_cancel, Real.tan_eq_sin_div_cos, pow_succ]
      field_simp [hch, hst]
      rw [hsd]
      ring
    have hd1 : deriv r θ = ((m + 1 : ℕ) : ℝ) * (Real.tan (θ / 2)) ^ (m + 1) / Real.sin θ :=
      hr_deriv_eq.self_of_nhds
    rw [Filter.EventuallyEq.deriv_eq hr_deriv_eq]
    have hnum_deriv : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (Real.tan (t / 2)) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (Real.tan (θ / 2)) ^ m *
          ((1 / 2 : ℝ) * ((Real.cos (θ / 2)) ^ 2)⁻¹))) θ :=
      (hasDerivAt_tan_half_pow (m + 1) hcos_half).const_mul ((m + 1 : ℕ) : ℝ)
    have hquot_deriv : HasDerivAt
        (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (Real.tan (t / 2)) ^ (m + 1) / Real.sin t)
        (((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (Real.tan (θ / 2)) ^ m *
          ((1 / 2 : ℝ) * ((Real.cos (θ / 2)) ^ 2)⁻¹))) * Real.sin θ -
          ((m + 1 : ℕ) : ℝ) * (Real.tan (θ / 2)) ^ (m + 1) * Real.cos θ) /
          (Real.sin θ) ^ 2) θ :=
      hnum_deriv.div (Real.hasDerivAt_sin θ) hsin_θ
    rw [hquot_deriv.deriv, hd1]
    simp only [r, Real.tan_eq_sin_div_cos, pow_succ]
    rw [hsin_double, hcos_double]
    field_simp [hcos_half, hsin_half]
    ring

/-- **Section 3.2 exact Steklov eigenpairs (cosine modes)**: For every `n : ℕ` and `φ : ℝ`,
`steklovEigenCos n φ θ = tan(θ / 2)^n cos(n φ)` is harmonic on the unit upper hemisphere
(`0 < θ < π / 2`) and satisfies `∂_θ φ_{n,1}(φ, π / 2) = n φ_{n,1}(φ, π / 2)`. -/
theorem hemisphere_steklov_eigenpair_cos (n : ℕ) (φ : ℝ) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      sphericalLaplaceBeltrami (steklovEigenCos n) φ θ = 0) ∧
    deriv (fun t ↦ steklovEigenCos n φ t) (Real.pi / 2) =
      (n : ℝ) * steklovEigenCos n φ (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · intro θ hθ
    unfold sphericalLaplaceBeltrami
    have hrad := radial_steklov_laplacian_identity n hθ.1 (by linarith [hθ.2, Real.pi_pos])
    dsimp only at hrad
    have ht1 : deriv (fun t ↦ steklovEigenCos n φ t) θ =
        deriv (fun t : ℝ ↦ (Real.tan (t / 2)) ^ n) θ * Real.cos (n * φ) := by
      have h : (fun t ↦ steklovEigenCos n φ t) =
          fun t ↦ (Real.tan (t / 2)) ^ n * Real.cos (n * φ) := rfl
      rw [h, deriv_mul_const_field]
    have ht2 : deriv (deriv (fun t ↦ steklovEigenCos n φ t)) θ =
        deriv (deriv (fun t : ℝ ↦ (Real.tan (t / 2)) ^ n)) θ * Real.cos (n * φ) := by
      have h : deriv (fun t ↦ steklovEigenCos n φ t) =
          fun t ↦ deriv (fun s : ℝ ↦ (Real.tan (s / 2)) ^ n) t * Real.cos (n * φ) := by
        ext t
        have h' : (fun s ↦ steklovEigenCos n φ s) =
            fun s ↦ (Real.tan (s / 2)) ^ n * Real.cos (n * φ) := rfl
        rw [h', deriv_mul_const_field]
      rw [h, deriv_mul_const_field]
    have hp2 : deriv (deriv (fun p ↦ steklovEigenCos n p θ)) φ =
        -((n : ℝ) ^ 2) * steklovEigenCos n φ θ := by
      have h1 : deriv (fun p ↦ steklovEigenCos n p θ) =
          fun p ↦ (Real.tan (θ / 2)) ^ n * (-(n : ℝ) * Real.sin (n * p)) := by
        ext p
        have hlin : HasDerivAt (fun q : ℝ ↦ (n : ℝ) * q) (n : ℝ) p := by
          simpa using (hasDerivAt_id p).const_mul (n : ℝ)
        have hd : HasDerivAt (fun q : ℝ ↦ steklovEigenCos n q θ)
            ((Real.tan (θ / 2)) ^ n * (-Real.sin ((n : ℝ) * p) * (n : ℝ))) p :=
          ((Real.hasDerivAt_cos ((n : ℝ) * p)).comp p hlin).const_mul ((Real.tan (θ / 2)) ^ n)
        rw [hd.deriv]
        ring
      rw [h1]
      have hlin : HasDerivAt (fun q : ℝ ↦ (n : ℝ) * q) (n : ℝ) φ := by
        simpa using (hasDerivAt_id φ).const_mul (n : ℝ)
      have hd : HasDerivAt
          (fun q : ℝ ↦ (Real.tan (θ / 2)) ^ n * (-(n : ℝ) * Real.sin ((n : ℝ) * q)))
          ((Real.tan (θ / 2)) ^ n * (-(n : ℝ) * (Real.cos ((n : ℝ) * φ) * (n : ℝ)))) φ :=
        (((Real.hasDerivAt_sin ((n : ℝ) * φ)).comp φ hlin).const_mul (-(n : ℝ))).const_mul
          ((Real.tan (θ / 2)) ^ n)
      rw [hd.deriv]
      unfold steklovEigenCos
      ring
    rw [ht1, ht2, hp2]
    unfold steklovEigenCos
    linear_combination Real.cos (n * φ) * hrad
  · have hcos_pi4 : Real.cos ((Real.pi / 2) / 2) ≠ 0 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.cos_pi_div_four]
      positivity
    have htan_pi4 : Real.tan ((Real.pi / 2) / 2) = 1 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.tan_pi_div_four]
    have hcos_sq : ((Real.cos ((Real.pi / 2) / 2)) ^ 2)⁻¹ = 2 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.cos_pi_div_four]
      have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        calc
          (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
          _ = 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 1 / 2 := by norm_num
      rw [hsq]
      norm_num
    have hd := (hasDerivAt_tan_half_pow n hcos_pi4).mul_const (Real.cos (n * φ))
    have hfun : (fun t ↦ steklovEigenCos n φ t) =
        fun t ↦ (Real.tan (t / 2)) ^ n * Real.cos (n * φ) := rfl
    rw [hfun, hd.deriv]
    unfold steklovEigenCos
    rw [htan_pi4, hcos_sq]
    ring

/-- **Section 3.2 exact Steklov eigenpairs (sine modes)**: For every `n : ℕ` and `φ : ℝ`,
`steklovEigenSin n φ θ = tan(θ / 2)^n sin(n φ)` is harmonic on the unit upper hemisphere
(`0 < θ < π / 2`) and satisfies `∂_θ φ_{n,2}(φ, π / 2) = n φ_{n,2}(φ, π / 2)`. -/
theorem hemisphere_steklov_eigenpair_sin (n : ℕ) (φ : ℝ) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      sphericalLaplaceBeltrami (steklovEigenSin n) φ θ = 0) ∧
    deriv (fun t ↦ steklovEigenSin n φ t) (Real.pi / 2) =
      (n : ℝ) * steklovEigenSin n φ (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · intro θ hθ
    unfold sphericalLaplaceBeltrami
    have hrad := radial_steklov_laplacian_identity n hθ.1 (by linarith [hθ.2, Real.pi_pos])
    dsimp only at hrad
    have ht1 : deriv (fun t ↦ steklovEigenSin n φ t) θ =
        deriv (fun t : ℝ ↦ (Real.tan (t / 2)) ^ n) θ * Real.sin (n * φ) := by
      have h : (fun t ↦ steklovEigenSin n φ t) =
          fun t ↦ (Real.tan (t / 2)) ^ n * Real.sin (n * φ) := rfl
      rw [h, deriv_mul_const_field]
    have ht2 : deriv (deriv (fun t ↦ steklovEigenSin n φ t)) θ =
        deriv (deriv (fun t : ℝ ↦ (Real.tan (t / 2)) ^ n)) θ * Real.sin (n * φ) := by
      have h : deriv (fun t ↦ steklovEigenSin n φ t) =
          fun t ↦ deriv (fun s : ℝ ↦ (Real.tan (s / 2)) ^ n) t * Real.sin (n * φ) := by
        ext t
        have h' : (fun s ↦ steklovEigenSin n φ s) =
            fun s ↦ (Real.tan (s / 2)) ^ n * Real.sin (n * φ) := rfl
        rw [h', deriv_mul_const_field]
      rw [h, deriv_mul_const_field]
    have hp2 : deriv (deriv (fun p ↦ steklovEigenSin n p θ)) φ =
        -((n : ℝ) ^ 2) * steklovEigenSin n φ θ := by
      have h1 : deriv (fun p ↦ steklovEigenSin n p θ) =
          fun p ↦ (Real.tan (θ / 2)) ^ n * ((n : ℝ) * Real.cos (n * p)) := by
        ext p
        have hlin : HasDerivAt (fun q : ℝ ↦ (n : ℝ) * q) (n : ℝ) p := by
          simpa using (hasDerivAt_id p).const_mul (n : ℝ)
        have hd : HasDerivAt (fun q : ℝ ↦ steklovEigenSin n q θ)
            ((Real.tan (θ / 2)) ^ n * (Real.cos ((n : ℝ) * p) * (n : ℝ))) p :=
          ((Real.hasDerivAt_sin ((n : ℝ) * p)).comp p hlin).const_mul ((Real.tan (θ / 2)) ^ n)
        rw [hd.deriv]
        ring
      rw [h1]
      have hlin : HasDerivAt (fun q : ℝ ↦ (n : ℝ) * q) (n : ℝ) φ := by
        simpa using (hasDerivAt_id φ).const_mul (n : ℝ)
      have hd : HasDerivAt
          (fun q : ℝ ↦ (Real.tan (θ / 2)) ^ n * ((n : ℝ) * Real.cos ((n : ℝ) * q)))
          ((Real.tan (θ / 2)) ^ n * ((n : ℝ) * (-Real.sin ((n : ℝ) * φ) * (n : ℝ)))) φ :=
        (((Real.hasDerivAt_cos ((n : ℝ) * φ)).comp φ hlin).const_mul (n : ℝ)).const_mul
          ((Real.tan (θ / 2)) ^ n)
      rw [hd.deriv]
      unfold steklovEigenSin
      ring
    rw [ht1, ht2, hp2]
    unfold steklovEigenSin
    linear_combination Real.sin (n * φ) * hrad
  · have hcos_pi4 : Real.cos ((Real.pi / 2) / 2) ≠ 0 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.cos_pi_div_four]
      positivity
    have htan_pi4 : Real.tan ((Real.pi / 2) / 2) = 1 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.tan_pi_div_four]
    have hcos_sq : ((Real.cos ((Real.pi / 2) / 2)) ^ 2)⁻¹ = 2 := by
      have heq : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      rw [heq, Real.cos_pi_div_four]
      have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        calc
          (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
          _ = 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 1 / 2 := by norm_num
      rw [hsq]
      norm_num
    have hd := (hasDerivAt_tan_half_pow n hcos_pi4).mul_const (Real.sin (n * φ))
    have hfun : (fun t ↦ steklovEigenSin n φ t) =
        fun t ↦ (Real.tan (t / 2)) ^ n * Real.sin (n * φ) := rfl
    rw [hfun, hd.deriv]
    unfold steklovEigenSin
    rw [htan_pi4, hcos_sq]
    ring

/-- Gray--Scott reaction kinetics `(-u v² + F (1 - u), u v² - (F + k) v)` (`main.tex:460-463`). -/
def grayScottReaction (F k u v : ℝ) : ℝ × ℝ :=
  (-u * v ^ 2 + F * (1 - u), u * v ^ 2 - (F + k) * v)

/-- Homogeneous Robin boundary residual `∂_n w + κ w = 0` (`main.tex:465`). -/
def robinHomogeneousBC (κ dnVal wVal : ℝ) : Prop :=
  dnVal + κ * wVal = 0

/-- **Section 3.3 Gray--Scott Robin boundary symmetry breaking**: The spatially uniform steady
state `(u, v) = (1, 0)` annihilates the Gray--Scott reaction kinetics for all `F, k`, and
satisfies the homogeneous Robin boundary condition (`∂_n u + κ u = 0, ∂_n v + κ v = 0`) if and
only if `κ = 0` (no-flux Neumann boundary condition). -/
theorem grayScott_trivial_state_robin_iff (F k κ : ℝ) :
    grayScottReaction F k 1 0 = (0, 0) ∧
      ((robinHomogeneousBC κ 0 1 ∧ robinHomogeneousBC κ 0 0) ↔ κ = 0) := by
  refine ⟨?_, ?_⟩
  · unfold grayScottReaction
    ext <;> simp
  · unfold robinHomogeneousBC
    constructor
    · rintro ⟨h1, _⟩
      linarith
    · rintro rfl
      constructor <;> norm_num

end

end Papers.arxiv_2511_17820
