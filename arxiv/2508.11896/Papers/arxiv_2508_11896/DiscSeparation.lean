module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arina Oberoi, "Solving the Laplace Equation
   and Applications in Imaging", arXiv:2508.11896, https://arxiv.org/abs/2508.11896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_11896/README.md.
-/

public import PaperLib.Analysis.PDE.PolarHarmonic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polar Coordinates, Separation of Variables, and Disc Eigenproblem

Formalizes the polar-coordinate separation-of-variables theory for the Laplace equation on a
planar disc of radius `R > 0` under standard Lean axioms, including the Euclidean–complex
linear isometry, the polar Laplacian identity, separation of variables into angular
Sturm–Liouville and radial Cauchy–Euler ordinary differential equations, and elimination of
singular radial modes by boundedness near `r = 0`.

## Main declarations

- `Papers.arxiv_2508_11896.euclidFin2ToComplex`, `Papers.arxiv_2508_11896.polarPoint`,
  `Papers.arxiv_2508_11896.polarComplex`, `Papers.arxiv_2508_11896.discBoundaryLift`:
  Euclidean–complex linear isometry, planar polar coordinates, and periodic angular boundary lift
  with continuity on `{0}ᶜ` and spheres and Borel measurability.
- `Papers.arxiv_2508_11896.laplacian_polarPoint_div_deriv`,
  `Papers.arxiv_2508_11896.laplacian_polarPoint_expanded`,
  `Papers.arxiv_2508_11896.laplacian_polarPoint_eq_zero_iff`:
  divergence-form and expanded polar-coordinate Laplacian identities and harmonicity equivalence.
- `Papers.arxiv_2508_11896.laplacian_separated_eq_zero_iff`,
  `Papers.arxiv_2508_11896.exists_separation_constant`,
  `Papers.arxiv_2508_11896.angular_rayleigh_quotient`,
  `Papers.arxiv_2508_11896.separation_constant_nonneg`,
  `Papers.arxiv_2508_11896.angular_ode_general_solution`,
  `Papers.arxiv_2508_11896.angular_periodic_iff_exists_int`,
  `Papers.arxiv_2508_11896.angular_periodic_eigenfunction_iff`:
  separation of variables, periodic integration by parts, Rayleigh-quotient eigenvalue
  nonnegativity, and complete `2π`-periodic angular spectrum `λ = n²`.
- `Papers.arxiv_2508_11896.radial_cauchy_euler_rpow`,
  `Papers.arxiv_2508_11896.radial_ode_general_solution_pos`,
  `Papers.arxiv_2508_11896.radial_ode_general_solution_zero`,
  `Papers.arxiv_2508_11896.radial_ode_bounded_Ioc_iff`:
  radial Cauchy–Euler equation on `(0, ∞)` (`C r^n + D r^{-n}` for `n ≥ 1`, `C + D log r` for
  `n = 0`) and elimination of singular modes by boundedness near `r = 0`.

## Source correspondence

- `main.tex`, Section 1 (lines 88–200): Cartesian and polar
  Laplace equation, separation of variables, angular Sturm–Liouville problem, radial Cauchy–Euler
  equation, and boundedness at `r = 0`.

## Formalization Notes

1. **Separation-constant sign in `main.tex` line 110** (`arXiv:2508.11896v1`): line 110 writes
   `(r / R(r)) (r R'(r))' = -λ` and `(1 / Θ(θ)) Θ''(θ) = λ`, whereas line 113 immediately writes
   `Θ'' + λ Θ = 0` with `λ ≥ 0` and line 166 writes `r² R'' + r R' - n² R = 0`. Witnessed by
   `separation_sign_slip_witness` on `R(r) = r`, `Θ(θ) = cos θ`.
2. **Zero-mode radial solution in `main.tex` lines 187 & 195** (`arXiv:2508.11896v1`): for `n = 0`,
   `C_0 r^0 + D_0 r^{-0}` collapses to constants and omits the logarithmic solution `log r` of
   `r² R'' + r R' = 0` on `(0, ∞)`. Witnessed by `radial_zero_mode_log_witness`; boundedness near
   `r = 0` (`radial_ode_bounded_Ioc_iff`) still eliminates `D_0 log r`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_11896

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace Interval

/-! ### 1. Polar Coordinates, Euclidean–Complex Isometry, and Boundary Lift -/

/-- The `ℝ`-linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ` via
`x ↦ x 0 + x 1 * I` and inverse `z ↦ !₂[z.re, z.im]`. -/
def euclidFin2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

@[simp]
theorem euclidFin2ToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidFin2ToComplex x).re = x 0 := by
  simp [euclidFin2ToComplex]

@[simp]
theorem euclidFin2ToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidFin2ToComplex x).im = x 1 := by
  simp [euclidFin2ToComplex]

theorem euclidFin2ToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclidFin2ToComplex x = ⟨x 0, x 1⟩ :=
  Complex.ext (euclidFin2ToComplex_re x) (euclidFin2ToComplex_im x)

@[simp]
theorem euclidFin2ToComplex_symm_apply (z : ℂ) :
    euclidFin2ToComplex.symm z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [euclidFin2ToComplex]

/-- The point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)` with polar coordinates `(r, θ)`. -/
def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • InnerProductSpace.polarUnitVec θ

theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = r • InnerProductSpace.polarUnitVec θ := by
  rfl

@[simp]
theorem polarPoint_zero_left (θ : ℝ) : polarPoint 0 θ = 0 := by
  simp [polarPoint]

@[simp]
theorem polarPoint_apply (r θ : ℝ) (i : Fin 2) :
    polarPoint r θ i = ![r * Real.cos θ, r * Real.sin θ] i := by
  fin_cases i <;> simp [polarPoint]

@[simp]
theorem norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [polarPoint, norm_smul, InnerProductSpace.norm_polarUnitVec, Real.norm_eq_abs, mul_one]

theorem polarPoint_add_two_pi (r θ : ℝ) :
    polarPoint r (θ + 2 * Real.pi) = polarPoint r θ := by
  ext i
  fin_cases i <;> simp [polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The complex polar point `r * exp (θ * I)`. -/
def polarComplex (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

theorem polarComplex_def (r θ : ℝ) :
    polarComplex r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rfl

@[simp]
theorem euclidFin2ToComplex_polarPoint (r θ : ℝ) :
    euclidFin2ToComplex (polarPoint r θ) = polarComplex r θ := by
  apply Complex.ext
  · simp [polarComplex, Complex.exp_mul_I, ← Complex.ofReal_cos]
  · simp [polarComplex, Complex.exp_mul_I, ← Complex.ofReal_sin]

theorem polarComplex_eq_circleMap (r θ : ℝ) :
    polarComplex r θ = circleMap 0 r θ := by
  simp [polarComplex, circleMap]

@[simp]
theorem norm_polarComplex (r θ : ℝ) : ‖polarComplex r θ‖ = |r| := by
  rw [polarComplex_eq_circleMap, norm_circleMap_zero]

theorem polarComplex_add_two_pi (r θ : ℝ) :
    polarComplex r (θ + 2 * Real.pi) = polarComplex r θ := by
  rw [← euclidFin2ToComplex_polarPoint, polarPoint_add_two_pi, euclidFin2ToComplex_polarPoint]

/-- Angular lift of a real function `f : ℝ → ℝ` to `EuclideanSpace ℝ (Fin 2)` via the principal
complex argument of `euclidFin2ToComplex x`. -/
def discBoundaryLift (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f (Complex.arg (euclidFin2ToComplex x))

theorem discBoundaryLift_def (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    discBoundaryLift f x = f (Complex.arg (euclidFin2ToComplex x)) := by
  rfl

private lemma periodic_eq_of_exp_mul_I_eq {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    {α β : ℝ} (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) :
    f α = f β := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him : α = β + k * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im] using h
  rw [him]
  exact hf.int_mul k β

theorem discBoundaryLift_polarPoint {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    discBoundaryLift f (polarPoint r θ) = f θ := by
  rw [discBoundaryLift_def, euclidFin2ToComplex_polarPoint, polarComplex_def,
    Complex.arg_real_mul _ hr]
  apply periodic_eq_of_exp_mul_I_eq hf
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
  simpa [hnorm] using h

private lemma continuousOn_periodic_comp_arg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ContinuousOn (fun z : ℂ ↦ f (Complex.arg z)) ({0}ᶜ) := by
  intro z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := by simpa using hz₀
  apply ContinuousAt.continuousWithinAt
  by_cases hslit : z₀ ∈ Complex.slitPlane
  · exact hf_cont.continuousAt.comp (Complex.continuousAt_arg hslit)
  · have hneg_slit : -z₀ ∈ Complex.slitPlane :=
      (Complex.mem_slitPlane_or_neg_mem_slitPlane hz₀_ne).resolve_left hslit
    have hev : (fun w : ℂ ↦ f (Complex.arg w)) =ᶠ[𝓝 z₀]
        fun w : ℂ ↦ f (Complex.arg (-w) + Real.pi) := by
      filter_upwards [eventually_ne_nhds hz₀_ne] with w hw
      apply periodic_eq_of_exp_mul_I_eq hf_per
      have h1 : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
        Complex.norm_mul_exp_arg_mul_I w
      have h2 : (‖-w‖ : ℂ) * Complex.exp ((Complex.arg (-w) : ℂ) * Complex.I) = -w :=
        Complex.norm_mul_exp_arg_mul_I (-w)
      rw [norm_neg] at h2
      have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      apply mul_left_cancel₀ hwn
      calc
        (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := h1
        _ = -(-w) := (neg_neg w).symm
        _ = -((‖w‖ : ℂ) * Complex.exp ((Complex.arg (-w) : ℂ) * Complex.I)) := by rw [h2]
        _ = (‖w‖ : ℂ) * Complex.exp (((Complex.arg (-w) + Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
    have hcont_rhs : ContinuousAt (fun w : ℂ ↦ f (Complex.arg (-w) + Real.pi)) z₀ := by
      have harg_neg : ContinuousAt (fun w : ℂ ↦ Complex.arg (-w)) z₀ :=
        (Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt
      exact hf_cont.continuousAt.comp (harg_neg.add continuousAt_const)
    exact hcont_rhs.congr hev.symm

theorem continuousOn_discBoundaryLift_compl_zero {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ContinuousOn (discBoundaryLift f) ({0}ᶜ) := by
  refine (continuousOn_periodic_comp_arg hf_cont hf_per).comp
    euclidFin2ToComplex.continuous.continuousOn ?_
  intro x hx
  simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
  exact fun h ↦ hx (euclidFin2ToComplex.injective (by simpa using h))

theorem continuousOn_discBoundaryLift_sphere {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (discBoundaryLift f) (Metric.sphere 0 R) := by
  refine (continuousOn_discBoundaryLift_compl_zero hf_cont hf_per).mono ?_
  intro x hx
  simp only [mem_compl_iff, mem_singleton_iff]
  rintro rfl
  rw [mem_sphere_zero_iff_norm, norm_zero] at hx
  exact hR.ne hx

theorem measurable_discBoundaryLift {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (discBoundaryLift f) :=
  hf.comp (Complex.measurable_arg.comp euclidFin2ToComplex.continuous.measurable)

/-! ### 2. Polar-Coordinate Laplacian Identities -/

private lemma hasDerivAt_polarPoint_left (r θ : ℝ) :
    HasDerivAt (fun t ↦ polarPoint t θ) (InnerProductSpace.polarUnitVec θ) r := by
  simpa [polarPoint_def] using (hasDerivAt_id r).smul_const (InnerProductSpace.polarUnitVec θ)

private lemma hasDerivAt_polarPoint_right (r θ : ℝ) :
    HasDerivAt (fun ψ ↦ polarPoint r ψ) (r • InnerProductSpace.polarTanVec θ) θ := by
  have h : (fun ψ ↦ polarPoint r ψ) = r • InnerProductSpace.polarUnitVec := by
    ext ψ i
    rfl
  rw [h]
  exact (InnerProductSpace.hasDerivAt_polarUnitVec θ).const_smul r

private lemma hasDerivAt_deriv_comp_curve {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : E → V} {γ γ' : ℝ → E} {v'' : E} {t₀ : ℝ}
    (hw : ContDiffAt ℝ 2 w (γ t₀)) (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' v'' t₀) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ w (γ s)) t)
      (iteratedFDeriv ℝ 2 w (γ t₀) ![γ' t₀, γ' t₀] + fderiv ℝ w (γ t₀) v'') t₀ := by
  have hγ₀ : HasDerivAt γ (γ' t₀) t₀ := hγ.self_of_nhds
  have hwd : ∀ᶠ x in 𝓝 (γ t₀), DifferentiableAt ℝ w x :=
    (hw.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hev : (fun t ↦ deriv (fun s ↦ w (γ s)) t) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ w (γ t) (γ' t) := by
    filter_upwards [hγ₀.continuousAt.eventually hwd, hγ] with t hwt hγt
    exact (hwt.hasFDerivAt.comp_hasDerivAt t hγt).deriv
  have hw_fderiv : DifferentiableAt ℝ (fderiv ℝ w) (γ t₀) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ : HasDerivAt (fun t ↦ fderiv ℝ w (γ t))
      (fderiv ℝ (fderiv ℝ w) (γ t₀) (γ' t₀)) t₀ :=
    hw_fderiv.hasFDerivAt.comp_hasDerivAt t₀ hγ₀
  have h₂ : HasDerivAt (fun t ↦ fderiv ℝ w (γ t) (γ' t))
      (iteratedFDeriv ℝ 2 w (γ t₀) ![γ' t₀, γ' t₀] + fderiv ℝ w (γ t₀) v'') t₀ := by
    simpa [iteratedFDeriv_two_apply] using h₁.clm_apply hγ'
  exact h₂.congr_of_eventuallyEq hev

/-- Expanded polar-coordinate expression for the planar Laplacian:
`Δ u = ∂²u/∂r² + r⁻¹ ∂u/∂r + r⁻² ∂²u/∂θ²` at any nonzero radius `r ≠ 0`. -/
theorem laplacian_polarPoint_expanded {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u (polarPoint r θ)) :
    Δ u (polarPoint r θ) =
      deriv (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s) r +
        r⁻¹ * deriv (fun t ↦ u (polarPoint t θ)) r +
        (r ^ 2)⁻¹ * deriv (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ) θ := by
  have hrad1 : HasDerivAt (fun t ↦ u (polarPoint t θ))
      (fderiv ℝ u (polarPoint r θ) (InnerProductSpace.polarUnitVec θ)) r :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_polarPoint_left r θ)
  have hrad2 : HasDerivAt (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s)
      (iteratedFDeriv ℝ 2 u (polarPoint r θ)
        ![InnerProductSpace.polarUnitVec θ, InnerProductSpace.polarUnitVec θ]) r := by
    have h := hasDerivAt_deriv_comp_curve (γ := fun t ↦ polarPoint t θ)
      (γ' := fun _ ↦ InnerProductSpace.polarUnitVec θ) (v'' := 0) hu
      (Eventually.of_forall fun s ↦ hasDerivAt_polarPoint_left s θ)
      (hasDerivAt_const r (InnerProductSpace.polarUnitVec θ))
    simpa using h
  have hang_tan : HasDerivAt (fun φ ↦ r • InnerProductSpace.polarTanVec φ)
      (-(r • InnerProductSpace.polarUnitVec θ)) θ := by
    have hfun : (fun φ ↦ r • InnerProductSpace.polarTanVec φ) =
        r • InnerProductSpace.polarTanVec := by
      ext φ i
      rfl
    rw [hfun, ← smul_neg]
    exact (InnerProductSpace.hasDerivAt_polarTanVec θ).const_smul r
  have hang2 : HasDerivAt (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ)
      (iteratedFDeriv ℝ 2 u (polarPoint r θ)
        ![r • InnerProductSpace.polarTanVec θ, r • InnerProductSpace.polarTanVec θ] +
        fderiv ℝ u (polarPoint r θ) (-(r • InnerProductSpace.polarUnitVec θ))) θ :=
    hasDerivAt_deriv_comp_curve (γ := fun ψ ↦ polarPoint r ψ)
      (γ' := fun φ ↦ r • InnerProductSpace.polarTanVec φ) hu
      (Eventually.of_forall fun φ ↦ hasDerivAt_polarPoint_right r φ) hang_tan
  have hsmul_tan :
      iteratedFDeriv ℝ 2 u (polarPoint r θ)
        ![r • InnerProductSpace.polarTanVec θ, r • InnerProductSpace.polarTanVec θ] =
      r ^ 2 * iteratedFDeriv ℝ 2 u (polarPoint r θ)
        ![InnerProductSpace.polarTanVec θ, InnerProductSpace.polarTanVec θ] := by
    let M := iteratedFDeriv ℝ 2 u (polarPoint r θ)
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![InnerProductSpace.polarTanVec θ, InnerProductSpace.polarTanVec θ]
    have hv : ![r • InnerProductSpace.polarTanVec θ, r • InnerProductSpace.polarTanVec θ] =
        fun j ↦ r • v j := by
      ext j i
      fin_cases j <;> rfl
    rw [hv]
    simpa [M, v, pow_two] using M.map_smul_univ (fun _ : Fin 2 ↦ r) v
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_polarFrame u θ (polarPoint r θ),
    hrad1.deriv, hrad2.deriv, hang2.deriv, hsmul_tan, map_neg, map_smul, smul_eq_mul]
  field_simp [hr]
  ring

/-- Divergence-form polar-coordinate expression for the planar Laplacian:
`Δ u = r⁻¹ ∂/∂r (r ∂u/∂r) + r⁻² ∂²u/∂θ²` at any nonzero radius `r ≠ 0`. -/
theorem laplacian_polarPoint_div_deriv {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u (polarPoint r θ)) :
    Δ u (polarPoint r θ) =
      r⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ u (polarPoint t θ)) s) r +
        (r ^ 2)⁻¹ * deriv (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ) θ := by
  have hrad2 : HasDerivAt (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s)
      (deriv (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s) r) r := by
    have h := hasDerivAt_deriv_comp_curve (γ := fun t ↦ polarPoint t θ)
      (γ' := fun _ ↦ InnerProductSpace.polarUnitVec θ) (v'' := 0) hu
      (Eventually.of_forall fun s ↦ hasDerivAt_polarPoint_left s θ)
      (hasDerivAt_const r (InnerProductSpace.polarUnitVec θ))
    exact h.deriv ▸ h
  have hprod : HasDerivAt (fun s ↦ s * deriv (fun t ↦ u (polarPoint t θ)) s)
      (1 * deriv (fun t ↦ u (polarPoint t θ)) r +
        r * deriv (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s) r) r :=
    (hasDerivAt_id r).mul hrad2
  rw [laplacian_polarPoint_expanded hr hu, hprod.deriv]
  field_simp [hr]
  ring

/-- Harmonicity equivalence in polar coordinates at a nonzero radius `r ≠ 0`. -/
theorem laplacian_polarPoint_eq_zero_iff {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hr : r ≠ 0) (hu : ContDiffAt ℝ 2 u (polarPoint r θ)) :
    Δ u (polarPoint r θ) = 0 ↔
      r⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ u (polarPoint t θ)) s) r +
        (r ^ 2)⁻¹ * deriv (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ) θ = 0 := by
  rw [laplacian_polarPoint_div_deriv hr hu]

/-! ### 3. Separation of Variables, Angular Eigenproblem, and Radial Cauchy–Euler ODE -/

/-- For a separated polar function `u (polarPoint r θ) = G r * Θ θ`, the polar Laplace equation at
`(r, θ)` with `r ≠ 0`, `G r ≠ 0`, `Θ θ ≠ 0` is equivalent to the separated sum vanishing. -/
theorem laplacian_separated_eq_zero_iff {u : EuclideanSpace ℝ (Fin 2) → ℝ} {G Θ : ℝ → ℝ}
    {r θ : ℝ} (hr : r ≠ 0) (hGr : G r ≠ 0) (hΘθ : Θ θ ≠ 0)
    (hu : ContDiffAt ℝ 2 u (polarPoint r θ))
    (hG : ContDiffAt ℝ 2 G r) (hΘ : ContDiffAt ℝ 2 Θ θ)
    (hsep : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, θ), u (polarPoint p.1 p.2) = G p.1 * Θ p.2) :
    Δ u (polarPoint r θ) = 0 ↔
      (r / G r) * deriv (fun s ↦ s * deriv G s) r + (Θ θ)⁻¹ * deriv (deriv Θ) θ = 0 := by
  rw [laplacian_polarPoint_eq_zero_iff hr hu]
  have hsep_r : (fun t ↦ u (polarPoint t θ)) =ᶠ[𝓝 r] fun t ↦ G t * Θ θ := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, θ)) r := continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually hsep
  have hsep_θ : (fun ψ ↦ u (polarPoint r ψ)) =ᶠ[𝓝 θ] fun ψ ↦ G r * Θ ψ := by
    have hcont : ContinuousAt (fun ψ : ℝ ↦ (r, ψ)) θ := continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually hsep
  have hderiv_r : (fun s ↦ deriv (fun t ↦ u (polarPoint t θ)) s) =ᶠ[𝓝 r]
      fun s ↦ deriv G s * Θ θ := by
    refine hsep_r.deriv.trans ?_
    filter_upwards [hG.eventually (by norm_num)] with s hGs
    exact ((hGs.differentiableAt (by norm_num)).hasDerivAt.mul_const (Θ θ)).deriv
  have hsderiv_r : (fun s ↦ s * deriv (fun t ↦ u (polarPoint t θ)) s) =ᶠ[𝓝 r]
      fun s ↦ (s * deriv G s) * Θ θ := by
    filter_upwards [hderiv_r] with s hs
    rw [hs, mul_assoc]
  have hd_rad : deriv (fun s ↦ s * deriv (fun t ↦ u (polarPoint t θ)) s) r =
      deriv (fun s ↦ s * deriv G s) r * Θ θ := by
    rw [hsderiv_r.deriv_eq]
    have hdG' : DifferentiableAt ℝ (deriv G) r :=
      (hG.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hd_prod : DifferentiableAt ℝ (fun s ↦ s * deriv G s) r :=
      differentiableAt_id.mul hdG'
    exact (hd_prod.hasDerivAt.mul_const (Θ θ)).deriv
  have hderiv_θ : (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ) =ᶠ[𝓝 θ]
      fun φ ↦ G r * deriv Θ φ := by
    refine hsep_θ.deriv.trans ?_
    filter_upwards [hΘ.eventually (by norm_num)] with φ hΘφ
    exact ((hΘφ.differentiableAt (by norm_num)).hasDerivAt.const_mul (G r)).deriv
  have hd_ang : deriv (fun φ ↦ deriv (fun ψ ↦ u (polarPoint r ψ)) φ) θ =
      G r * deriv (deriv Θ) θ := by
    rw [hderiv_θ.deriv_eq]
    have hdΘ' : DifferentiableAt ℝ (deriv Θ) θ :=
      (hΘ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hdΘ'.hasDerivAt.const_mul (G r)).deriv
  rw [hd_rad, hd_ang]
  constructor <;> intro h
  · have hmul := congrArg (fun z ↦ (r ^ 2 / (G r * Θ θ)) * z) h
    simp only [mul_zero] at hmul
    rw [← hmul]
    field_simp [hr, hGr, hΘθ]
  · have hmul := congrArg (fun z ↦ (G r * Θ θ / r ^ 2) * z) h
    simp only [mul_zero] at hmul
    rw [← hmul]
    field_simp [hr, hGr, hΘθ]

/-- Separation constant principle: if a radial ratio and an angular ratio sum to zero across
nonempty sets `I` and `J`, then there exists a separation constant `lam` splitting the PDE into
coupled radial and angular ODEs `r (r G')' = lam G` and `Θ'' + lam Θ = 0`. -/
theorem exists_separation_constant {G Θ : ℝ → ℝ} {I J : Set ℝ} (hI : I.Nonempty)
    (hJ : J.Nonempty) (hG_nz : ∀ r ∈ I, G r ≠ 0) (hΘ_nz : ∀ θ ∈ J, Θ θ ≠ 0)
    (hsep : ∀ r ∈ I, ∀ θ ∈ J,
      (r / G r) * deriv (fun s ↦ s * deriv G s) r + (Θ θ)⁻¹ * deriv (deriv Θ) θ = 0) :
    ∃ lam : ℝ,
      (∀ r ∈ I, r * deriv (fun s ↦ s * deriv G s) r = lam * G r) ∧
        (∀ θ ∈ J, deriv (deriv Θ) θ + lam * Θ θ = 0) := by
  obtain ⟨r₀, hr₀⟩ := hI
  obtain ⟨θ₀, hθ₀⟩ := hJ
  refine ⟨-(Θ θ₀)⁻¹ * deriv (deriv Θ) θ₀, ?_, ?_⟩
  · intro r hr
    have h := hsep r hr θ₀ hθ₀
    have hGr := hG_nz r hr
    have heq : (r / G r) * deriv (fun s ↦ s * deriv G s) r =
        -(Θ θ₀)⁻¹ * deriv (deriv Θ) θ₀ := by linarith
    calc
      r * deriv (fun s ↦ s * deriv G s) r =
          ((r / G r) * deriv (fun s ↦ s * deriv G s) r) * G r := by field_simp [hGr]
      _ = (-(Θ θ₀)⁻¹ * deriv (deriv Θ) θ₀) * G r := by rw [heq]
  · intro θ hθ
    have h1 := hsep r₀ hr₀ θ hθ
    have h2 := hsep r₀ hr₀ θ₀ hθ₀
    have hΘθ := hΘ_nz θ hθ
    have hratio : (Θ θ)⁻¹ * deriv (deriv Θ) θ = (Θ θ₀)⁻¹ * deriv (deriv Θ) θ₀ := by linarith
    have hmul := congrArg (fun z ↦ z * Θ θ) hratio
    have hlhs : (Θ θ)⁻¹ * deriv (deriv Θ) θ * Θ θ = deriv (deriv Θ) θ := by field_simp [hΘθ]
    rw [hlhs] at hmul
    linarith

/-- Witness for the separation-constant sign discrepancy: on the harmonic coordinate `x = r cos θ`
(`G r = r`, `Θ θ = cos θ`), `Θ'' + 1 * Θ = 0` (`lam = 1 > 0`), whereas
`(Θ 0)⁻¹ * Θ'' 0 = -1 ≠ 1`. -/
theorem separation_sign_slip_witness :
    let G : ℝ → ℝ := fun r ↦ r
    let Θ : ℝ → ℝ := Real.cos
    (∀ r : ℝ, r * deriv (fun s ↦ s * deriv G s) r = 1 * G r) ∧
      (∀ θ : ℝ, deriv (deriv Θ) θ + 1 * Θ θ = 0) ∧
      (Θ 0)⁻¹ * deriv (deriv Θ) 0 = -1 ∧
      (Θ 0)⁻¹ * deriv (deriv Θ) 0 ≠ (1 : ℝ) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro r
    have hd1 : deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) := by
      ext s
      exact (hasDerivAt_id s).deriv
    simp only [hd1, mul_one]
    ring
  · intro θ
    have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := by
      ext t
      exact (Real.hasDerivAt_cos t).deriv
    have hd2 : deriv (fun t ↦ -Real.sin t) θ = -Real.cos θ :=
      ((Real.hasDerivAt_sin θ).neg).deriv
    rw [hd1, hd2]
    ring
  · have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := by
      ext t
      exact (Real.hasDerivAt_cos t).deriv
    have hd2 : deriv (fun t ↦ -Real.sin t) 0 = -Real.cos 0 :=
      ((Real.hasDerivAt_sin 0).neg).deriv
    rw [hd1, hd2]
    norm_num

private lemma angular_periodic_boundary_term_zero {Θ : ℝ → ℝ}
    (hΘ0 : Θ 0 = Θ (2 * Real.pi)) (hΘ'0 : deriv Θ 0 = deriv Θ (2 * Real.pi)) :
    Θ (2 * Real.pi) * deriv Θ (2 * Real.pi) - Θ 0 * deriv Θ 0 = 0 := by
  rw [hΘ0, hΘ'0, sub_self]

/-- Periodic integration by parts on `[0, 2π]`:
`∫_0^{2π} Θ(θ) Θ''(θ) dθ = - ∫_0^{2π} (Θ'(θ))² dθ`. -/
theorem integral_mul_deriv_deriv_periodic {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ)
    (hΘ0 : Θ 0 = Θ (2 * Real.pi)) (hΘ'0 : deriv Θ 0 = deriv Θ (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ * deriv (deriv Θ) θ =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv Θ θ ^ 2 := by
  have hΘ1 : ContDiff ℝ 1 (deriv Θ) := hΘ.deriv'
  have hΘ2 : Continuous (deriv (deriv Θ)) := hΘ1.continuous_deriv le_rfl
  have hu : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt Θ (deriv Θ x) x :=
    fun x _ ↦ (hΘ.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt (deriv Θ) (deriv (deriv Θ) x) x :=
    fun x _ ↦ (hΘ1.differentiable one_ne_zero x).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hΘ1.continuous.intervalIntegrable _ _) (hΘ2.intervalIntegrable _ _)
  rw [hibp, angular_periodic_boundary_term_zero hΘ0 hΘ'0, zero_sub]
  simp_rw [sq]

/-- Rayleigh quotient identity for a `C^2` periodic solution of `Θ'' + lam Θ = 0`. -/
theorem angular_rayleigh_quotient {Θ : ℝ → ℝ} {lam : ℝ} (hΘ : ContDiff ℝ 2 Θ)
    (hΘ0 : Θ 0 = Θ (2 * Real.pi)) (hΘ'0 : deriv Θ 0 = deriv Θ (2 * Real.pi))
    (hode : ∀ θ, deriv (deriv Θ) θ + lam * Θ θ = 0) :
    lam * ∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv Θ θ ^ 2 := by
  have hdd : ∀ θ, deriv (deriv Θ) θ = -lam * Θ θ := fun θ ↦ by linarith [hode θ]
  have hint := integral_mul_deriv_deriv_periodic hΘ hΘ0 hΘ'0
  have hlhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ * deriv (deriv Θ) θ) =
      -lam * ∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ ^ 2 := by
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ * deriv (deriv Θ) θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (-lam) * Θ θ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [hdd θ]
        ring
      _ = -lam * ∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ ^ 2 :=
        intervalIntegral.integral_const_mul (-lam) _
  linarith

/-- Nonnegativity of the separation constant `lam ≥ 0` for any nontrivial `C^2` periodic angular
eigenfunction on `[0, 2π]`. -/
theorem separation_constant_nonneg {Θ : ℝ → ℝ} {lam : ℝ} (hΘ : ContDiff ℝ 2 Θ)
    (hΘ0 : Θ 0 = Θ (2 * Real.pi)) (hΘ'0 : deriv Θ 0 = deriv Θ (2 * Real.pi))
    (hode : ∀ θ, deriv (deriv Θ) θ + lam * Θ θ = 0)
    (hne : ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Θ θ ≠ 0) :
    0 ≤ lam := by
  have hray := angular_rayleigh_quotient hΘ hΘ0 hΘ'0 hode
  have hrhs : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv Θ θ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
  obtain ⟨θ₀, hθ₀, hΘθ₀⟩ := hne
  have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), Θ θ ^ 2 :=
    intervalIntegral.integral_pos Real.two_pi_pos (hΘ.continuous.pow 2).continuousOn
      (fun θ _ ↦ sq_nonneg _) ⟨θ₀, hθ₀, sq_pos_of_ne_zero hΘθ₀⟩
  nlinarith

private lemma deriv_cos_const_mul (α : ℝ) :
    deriv (fun θ : ℝ ↦ Real.cos (α * θ)) = fun θ ↦ -α * Real.sin (α * θ) := by
  ext θ
  exact (((Real.hasDerivAt_cos (α * θ)).comp θ
    ((hasDerivAt_id θ).const_mul α)).congr_deriv (by ring)).deriv

private lemma deriv_sin_const_mul (α : ℝ) :
    deriv (fun θ : ℝ ↦ Real.sin (α * θ)) = fun θ ↦ α * Real.cos (α * θ) := by
  ext θ
  exact (((Real.hasDerivAt_sin (α * θ)).comp θ
    ((hasDerivAt_id θ).const_mul α)).congr_deriv (by ring)).deriv

private lemma angular_trig_ode (A B α θ : ℝ) :
    deriv (deriv (fun t ↦ A * Real.cos (α * t) + B * Real.sin (α * t))) θ +
      α ^ 2 * (A * Real.cos (α * θ) + B * Real.sin (α * θ)) = 0 := by
  have hd1 : deriv (fun t ↦ A * Real.cos (α * t) + B * Real.sin (α * t)) =
      fun t ↦ (-A * α) * Real.sin (α * t) + (B * α) * Real.cos (α * t) := by
    ext t
    have hc := (((Real.hasDerivAt_cos (α * t)).comp t
      ((hasDerivAt_id t).const_mul α)).const_mul A)
    have hs := (((Real.hasDerivAt_sin (α * t)).comp t
      ((hasDerivAt_id t).const_mul α)).const_mul B)
    exact ((hc.add hs).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun t ↦ (-A * α) * Real.sin (α * t) + (B * α) * Real.cos (α * t)) θ =
      -α ^ 2 * (A * Real.cos (α * θ) + B * Real.sin (α * θ)) := by
    have hs := (((Real.hasDerivAt_sin (α * θ)).comp θ
      ((hasDerivAt_id θ).const_mul α)).const_mul (-A * α))
    have hc := (((Real.hasDerivAt_cos (α * θ)).comp θ
      ((hasDerivAt_id θ).const_mul α)).const_mul (B * α))
    exact ((hs.add hc).congr_deriv (by ring)).deriv
  rw [hd1, hd2]
  ring

/-- General `C^2` solution of the angular harmonic-oscillator equation `Θ'' + n² Θ = 0` for
`n ≥ 1`. -/
theorem angular_ode_general_solution {Θ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (ContDiff ℝ 2 Θ ∧ ∀ θ, deriv (deriv Θ) θ + (n : ℝ) ^ 2 * Θ θ = 0) ↔
      ∃ A B : ℝ, ∀ θ, Θ θ = A * Real.cos ((n : ℝ) * θ) + B * Real.sin ((n : ℝ) * θ) := by
  constructor
  · rintro ⟨hΘ, hode⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hΘ1 : ContDiff ℝ 1 (deriv Θ) := hΘ.deriv'
    have hg1 : ∀ θ ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Θ θ :=
      fun θ _ ↦ hΘ.differentiable (by norm_num) θ
    have hg2 : ∀ θ ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun φ ↦ deriv Θ φ) (-((n : ℝ) ^ 2) • Θ θ) θ := by
      intro θ _
      have hd := (hΘ1.differentiable one_ne_zero θ).hasDerivAt
      exact hd.congr_deriv (by simp [smul_eq_mul]; linarith [hode θ])
    obtain ⟨A, B, hAB⟩ :=
      InnerProductSpace.exists_eq_cos_add_sin_of_hasDerivAt_deriv_eq convex_univ hn0 hg1 hg2
    refine ⟨A, B, fun θ ↦ ?_⟩
    simpa [smul_eq_mul, mul_comm] using hAB θ trivial
  · rintro ⟨A, B, hAB⟩
    have hfun : Θ = fun t ↦ A * Real.cos ((n : ℝ) * t) + B * Real.sin ((n : ℝ) * t) :=
      funext hAB
    rw [hfun]
    refine ⟨?_, fun θ ↦ angular_trig_ode A B (n : ℝ) θ⟩
    fun_prop

/-- Exact `2π`-periodicity quantization for nontrivial trigonometric combinations
`A cos(ν θ) + B sin(ν θ)`. -/
theorem angular_periodic_iff_exists_int {ν A B : ℝ}
    (hne : ∃ θ, A * Real.cos (ν * θ) + B * Real.sin (ν * θ) ≠ 0) :
    (∀ θ, A * Real.cos (ν * (θ + 2 * Real.pi)) + B * Real.sin (ν * (θ + 2 * Real.pi)) =
        A * Real.cos (ν * θ) + B * Real.sin (ν * θ)) ↔
      ∃ k : ℤ, ν = (k : ℝ) := by
  constructor
  · intro hper
    by_cases hν : ν = 0
    · exact ⟨0, by simp [hν]⟩
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      obtain ⟨θ₀, hθ₀⟩ := hne
      by_contra! h0
      exact hθ₀ (by simp [h0.1, h0.2])
    have h0 := hper 0
    simp only [zero_add, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0
    have hq := hper (Real.pi / (2 * ν))
    have harg1 : ν * (Real.pi / (2 * ν) + 2 * Real.pi) = Real.pi / 2 + ν * (2 * Real.pi) := by
      field_simp [hν]
    have harg2 : ν * (Real.pi / (2 * ν)) = Real.pi / 2 := by field_simp [hν]
    rw [harg1, harg2, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at hq
    simp only [zero_mul, one_mul, zero_sub, zero_add, mul_zero] at hq
    have hsys1 : A * (Real.cos (ν * (2 * Real.pi)) - 1) + B * Real.sin (ν * (2 * Real.pi)) = 0 :=
      by linarith
    have hsys2 : -A * Real.sin (ν * (2 * Real.pi)) +
        B * (Real.cos (ν * (2 * Real.pi)) - 1) = 0 := by linarith
    have hdet : (A ^ 2 + B ^ 2) *
        ((Real.cos (ν * (2 * Real.pi)) - 1) ^ 2 + Real.sin (ν * (2 * Real.pi)) ^ 2) = 0 := by
      calc
        (A ^ 2 + B ^ 2) *
            ((Real.cos (ν * (2 * Real.pi)) - 1) ^ 2 + Real.sin (ν * (2 * Real.pi)) ^ 2) =
          (A * (Real.cos (ν * (2 * Real.pi)) - 1) + B * Real.sin (ν * (2 * Real.pi))) ^ 2 +
            (-A * Real.sin (ν * (2 * Real.pi)) + B * (Real.cos (ν * (2 * Real.pi)) - 1)) ^ 2 := by
          ring
        _ = 0 := by rw [hsys1, hsys2]; norm_num
    have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
      rcases hAB with hA | hB
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg B)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg A) (sq_pos_of_ne_zero hB)
    have htrig : (Real.cos (ν * (2 * Real.pi)) - 1) ^ 2 +
        Real.sin (ν * (2 * Real.pi)) ^ 2 = 0 :=
      (mul_eq_zero.mp hdet).resolve_left hAB_pos.ne'
    have hcos1 : Real.cos (ν * (2 * Real.pi)) = 1 := by
      have hsq : (Real.cos (ν * (2 * Real.pi)) - 1) ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (Real.sin (ν * (2 * Real.pi)))]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hsq]
    have hsin0 : Real.sin (ν * (2 * Real.pi)) = 0 := by
      have hsq : Real.sin (ν * (2 * Real.pi)) ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (Real.cos (ν * (2 * Real.pi)) - 1)]) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hexp : Complex.exp (((ν * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = Complex.exp 0 := by
      rw [Complex.exp_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos1, hsin0]
      simp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    refine ⟨k, ?_⟩
    have him' : ν * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hk
      simpa [Complex.mul_im] using h
    exact mul_right_cancel₀ Real.two_pi_pos.ne' him'
  · rintro ⟨k, rfl⟩ θ
    have harg : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + k * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Squared-eigenvalue form of `2π`-periodicity quantization: `ν² = n²` for some `n : ℕ`. -/
theorem angular_periodic_iff_exists_nat_sq {ν A B : ℝ}
    (hne : ∃ θ, A * Real.cos (ν * θ) + B * Real.sin (ν * θ) ≠ 0)
    (hper : ∀ θ, A * Real.cos (ν * (θ + 2 * Real.pi)) + B * Real.sin (ν * (θ + 2 * Real.pi)) =
      A * Real.cos (ν * θ) + B * Real.sin (ν * θ)) :
    ∃ n : ℕ, ν ^ 2 = (n : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := (angular_periodic_iff_exists_int hne).mp hper
  refine ⟨k.natAbs, ?_⟩
  have hsq : ((k.natAbs : ℤ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
    exact_mod_cast Int.natAbs_sq k
  exact hsq.symm

/-- Complete `2π`-periodic spectrum of the angular Sturm–Liouville equation `Θ'' + lam Θ = 0`:
for `C^2`, `2π`-periodic, nonzero `Θ`, `Θ'' + lam Θ = 0` holds iff `lam = n²` for some `n : ℕ`
with `Θ(θ) = A cos(n θ) + B sin(n θ)` and `(A ≠ 0 ∨ B ≠ 0)`. -/
theorem angular_periodic_eigenfunction_iff {Θ : ℝ → ℝ} {lam : ℝ} (hΘ : ContDiff ℝ 2 Θ)
    (hper : Function.Periodic Θ (2 * Real.pi)) (hne : ∃ θ, Θ θ ≠ 0) :
    (∀ θ, deriv (deriv Θ) θ + lam * Θ θ = 0) ↔
      ∃ n : ℕ, lam = (n : ℝ) ^ 2 ∧
        ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ∀ θ, Θ θ = A * Real.cos ((n : ℝ) * θ) + B * Real.sin ((n : ℝ) * θ) := by
  constructor
  · intro hode
    have hΘ0 : Θ 0 = Θ (2 * Real.pi) := by simpa using (hper 0).symm
    have hper' : Function.Periodic (deriv Θ) (2 * Real.pi) := by
      intro θ
      have hd := (hΘ.differentiable (by norm_num) (θ + 2 * Real.pi)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const (2 * Real.pi))
      rw [mul_one] at hd
      have heq : Θ ∘ (fun x ↦ id x + 2 * Real.pi) = Θ := funext fun x ↦ hper x
      rw [heq] at hd
      exact hd.deriv.symm
    have hΘ'0 : deriv Θ 0 = deriv Θ (2 * Real.pi) := by simpa using (hper' 0).symm
    have hne_Icc : ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Θ θ ≠ 0 := by
      obtain ⟨θ₀, hθ₀⟩ := hne
      let θ₁ := toIocMod Real.two_pi_pos 0 θ₀
      have hmem : θ₁ ∈ Set.Icc 0 (2 * Real.pi) := by
        have hIoc := toIocMod_mem_Ioc Real.two_pi_pos 0 θ₀
        exact ⟨hIoc.1.le, by simpa using hIoc.2⟩
      have hval : Θ θ₁ = Θ θ₀ := by
        have hmod := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 θ₀
        have hp := hper.zsmul (toIocDiv Real.two_pi_pos 0 θ₀) θ₁
        simpa only [θ₁, hmod] using hp.symm
      exact ⟨θ₁, hmem, hval ▸ hθ₀⟩
    have hlam_nn : 0 ≤ lam := separation_constant_nonneg hΘ hΘ0 hΘ'0 hode hne_Icc
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hΘ1 : ContDiff ℝ 1 (deriv Θ) := hΘ.deriv'
      have hg1 : ∀ θ ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Θ θ :=
        fun θ _ ↦ hΘ.differentiable (by norm_num) θ
      have hg2 : ∀ θ ∈ (Set.univ : Set ℝ), HasDerivAt (fun φ ↦ deriv Θ φ) 0 θ := by
        intro θ _
        exact ((hΘ1.differentiable one_ne_zero θ).hasDerivAt).congr_deriv (by linarith [hode θ])
      obtain ⟨A, B, hAB⟩ :=
        InnerProductSpace.exists_eq_add_smul_of_hasDerivAt_deriv_eq_zero convex_univ hg1 hg2
      have hB0 : B = 0 := by
        have hp0 := hper 0
        rw [hAB (0 + 2 * Real.pi) trivial, hAB 0 trivial] at hp0
        simp only [zero_add, smul_eq_mul, zero_mul, add_zero] at hp0
        have hmul : (2 * Real.pi) * B = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left Real.two_pi_pos.ne'
      have hA_ne : A ≠ 0 := by
        obtain ⟨θ₀, hθ₀⟩ := hne
        intro hA0
        apply hθ₀
        simpa [hA0, hB0] using hAB θ₀ trivial
      refine ⟨0, by simp, A, 0, Or.inl hA_ne, fun θ ↦ ?_⟩
      simpa [hB0] using hAB θ trivial
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      set ν := Real.sqrt lam
      have hν_pos : 0 < ν := Real.sqrt_pos.mpr hlam_pos
      have hν_sq : ν ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      have hΘ1 : ContDiff ℝ 1 (deriv Θ) := hΘ.deriv'
      have hg1 : ∀ θ ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Θ θ :=
        fun θ _ ↦ hΘ.differentiable (by norm_num) θ
      have hg2 : ∀ θ ∈ (Set.univ : Set ℝ),
          HasDerivAt (fun φ ↦ deriv Θ φ) (-(ν ^ 2) • Θ θ) θ := by
        intro θ _
        exact ((hΘ1.differentiable one_ne_zero θ).hasDerivAt).congr_deriv
          (by simp [hν_sq, smul_eq_mul]; linarith [hode θ])
      obtain ⟨A, B, hAB⟩ :=
        InnerProductSpace.exists_eq_cos_add_sin_of_hasDerivAt_deriv_eq
          convex_univ hν_pos.ne' hg1 hg2
      have hAB' : ∀ θ, Θ θ = A * Real.cos (ν * θ) + B * Real.sin (ν * θ) :=
        fun θ ↦ by simpa [smul_eq_mul, mul_comm] using hAB θ trivial
      have hne_AB : ∃ θ, A * Real.cos (ν * θ) + B * Real.sin (ν * θ) ≠ 0 := by
        obtain ⟨θ₀, hθ₀⟩ := hne
        exact ⟨θ₀, hAB' θ₀ ▸ hθ₀⟩
      have hper_AB : ∀ θ,
          A * Real.cos (ν * (θ + 2 * Real.pi)) + B * Real.sin (ν * (θ + 2 * Real.pi)) =
            A * Real.cos (ν * θ) + B * Real.sin (ν * θ) := by
        intro θ
        rw [← hAB', ← hAB', hper θ]
      obtain ⟨k, hk⟩ := (angular_periodic_iff_exists_int hne_AB).mp hper_AB
      have hk_pos : 0 ≤ k := by
        have : (0 : ℝ) < (k : ℝ) := hk ▸ hν_pos
        exact_mod_cast this.le
      lift k to ℕ using hk_pos
      have hAB_nz : A ≠ 0 ∨ B ≠ 0 := by
        obtain ⟨θ₀, hθ₀⟩ := hne_AB
        by_contra! h0
        exact hθ₀ (by simp [h0.1, h0.2])
      refine ⟨k, ?_, A, B, hAB_nz, fun θ ↦ ?_⟩
      · rw [← hν_sq, hk]
        norm_cast
      · simpa [hk] using hAB' θ
  · rintro ⟨n, rfl, A, B, -, hAB⟩
    have hfun : Θ = fun t ↦ A * Real.cos ((n : ℝ) * t) + B * Real.sin ((n : ℝ) * t) :=
      funext hAB
    rw [hfun]
    exact fun θ ↦ angular_trig_ode A B (n : ℝ) θ

/-- Radial Cauchy–Euler trial-power identity: on `r > 0`, substituting `s ↦ s ^ m` into
`r² G'' + r G' - n² G` yields `(m² - n²) r^m`. -/
theorem radial_cauchy_euler_rpow {m : ℝ} {n : ℕ} {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fun s : ℝ ↦ s ^ m)) r + r * deriv (fun s : ℝ ↦ s ^ m) r -
      (n : ℝ) ^ 2 * r ^ m = (m ^ 2 - (n : ℝ) ^ 2) * r ^ m := by
  have hd1_ev : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ t ^ m) s) =ᶠ[𝓝 r]
      fun s ↦ m * s ^ (m - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).deriv
  have hd1 : deriv (fun t : ℝ ↦ t ^ m) r = m * r ^ (m - 1) := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ m)) r = m * ((m - 1) * r ^ (m - 1 - 1)) := by
    rw [hd1_ev.deriv_eq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul m).deriv
  have hr1 : r * r ^ (m - 1) = r ^ m := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    ring_nf
  have hr2 : r ^ 2 * r ^ (m - 1 - 1) = r ^ m := by
    rw [← Real.rpow_natCast r 2]
    push_cast
    rw [← Real.rpow_add hr]
    ring_nf
  rw [hd1, hd2]
  calc
    r ^ 2 * (m * ((m - 1) * r ^ (m - 1 - 1))) + r * (m * r ^ (m - 1)) - (n : ℝ) ^ 2 * r ^ m =
        m * (m - 1) * (r ^ 2 * r ^ (m - 1 - 1)) + m * (r * r ^ (m - 1)) -
          (n : ℝ) ^ 2 * r ^ m := by ring
    _ = m * (m - 1) * r ^ m + m * r ^ m - (n : ℝ) ^ 2 * r ^ m := by rw [hr1, hr2]
    _ = (m ^ 2 - (n : ℝ) ^ 2) * r ^ m := by ring

/-- Characteristic-exponent characterization for the trial power `r ^ m` on `(0, ∞)`. -/
theorem radial_cauchy_euler_rpow_eq_zero_iff {m : ℝ} {n : ℕ} :
    (∀ r > 0, r ^ 2 * deriv (deriv (fun s : ℝ ↦ s ^ m)) r +
        r * deriv (fun s : ℝ ↦ s ^ m) r - (n : ℝ) ^ 2 * r ^ m = 0) ↔
      m = (n : ℝ) ∨ m = -(n : ℝ) := by
  constructor
  · intro h
    have h1 := h 1 zero_lt_one
    rw [radial_cauchy_euler_rpow zero_lt_one, Real.one_rpow, mul_one, sub_eq_zero,
      sq_eq_sq_iff_eq_or_eq_neg] at h1
    exact h1
  · intro hm r hr
    rw [radial_cauchy_euler_rpow hr]
    rcases hm with rfl | rfl <;> simp

private lemma radial_ode_solution_on_convex_preimage {G : ℝ → ℝ} {n : ℕ} {J : Set ℝ}
    (hJ_pos : J ⊆ Set.Ioi 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Real.exp ⁻¹' J)
    (hJ_conv : Convex ℝ (Real.exp ⁻¹' J))
    (hG : ∀ r ∈ J, ContDiffAt ℝ 2 G r ∧
      r ^ 2 * deriv (deriv G) r + r * deriv G r - (n : ℝ) ^ 2 * G r = 0) :
    (n = 0 ∧ ∃ C D : ℝ, ∀ r ∈ J, G r = C + D * Real.log r) ∨
      (1 ≤ n ∧ ∃ C D : ℝ, ∀ r ∈ J, G r = C * r ^ n + D * (r ^ n)⁻¹) := by
  let I_log : Set ℝ := Real.exp ⁻¹' J
  let hfun : ℝ → ℝ := fun t ↦ G (Real.exp t)
  let hfun' : ℝ → ℝ := fun t ↦ Real.exp t * deriv G (Real.exp t)
  have hh1 : ∀ t ∈ I_log, HasDerivAt hfun (hfun' t) t := by
    intro t ht
    have hGt := ((hG (Real.exp t) ht).1).differentiableAt (by norm_num)
    exact (hGt.hasDerivAt.comp t (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hh2 : ∀ t ∈ I_log, HasDerivAt hfun' ((n : ℝ) ^ 2 * hfun t) t := by
    intro t ht
    have hGt := (hG (Real.exp t) ht).1
    have hGt' : DifferentiableAt ℝ (deriv G) (Real.exp t) :=
      (hGt.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hd_comp : HasDerivAt (fun s ↦ deriv G (Real.exp s))
        (deriv (deriv G) (Real.exp t) * Real.exp t) t :=
      hGt'.hasDerivAt.comp t (Real.hasDerivAt_exp t)
    have hc : HasDerivAt hfun'
        (Real.exp t ^ 2 * deriv (deriv G) (Real.exp t) + Real.exp t * deriv G (Real.exp t)) t :=
      ((Real.hasDerivAt_exp t).mul hd_comp).congr_deriv (by ring)
    have hode := (hG (Real.exp t) ht).2
    exact hc.congr_deriv (by dsimp [hfun]; linarith)
  have hconst_of_zero : ∀ {F : ℝ → ℝ}, (∀ t ∈ I_log, HasDerivAt F 0 t) →
      ∀ t ∈ I_log, F t = F t₀ := by
    intro F hF t ht
    have hle := hJ_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs ↦ (hF s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  by_cases hn : n = 0
  · subst hn
    refine Or.inl ⟨rfl, ?_⟩
    have hh2_0 : ∀ t ∈ I_log, HasDerivAt hfun' 0 t := fun t ht ↦ by simpa using hh2 t ht
    have hconst' : ∀ t ∈ I_log, hfun' t = hfun' t₀ := hconst_of_zero hh2_0
    let H : ℝ → ℝ := fun t ↦ hfun t - hfun' t₀ * t
    have hH : ∀ t ∈ I_log, HasDerivAt H 0 t := fun t ht ↦
      ((hh1 t ht).sub ((hasDerivAt_id t).const_mul _)).congr_deriv
        (by rw [hconst' t ht, mul_one, sub_self])
    have hH_const : ∀ t ∈ I_log, H t = H t₀ := hconst_of_zero hH
    refine ⟨H t₀, hfun' t₀, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := hJ_pos hr
    have hlr : Real.log r ∈ I_log := by
      change Real.exp (Real.log r) ∈ J
      rwa [Real.exp_log hr_pos]
    have hHt := hH_const (Real.log r) hlr
    dsimp [H, hfun] at hHt
    rw [Real.exp_log hr_pos] at hHt
    linarith
  · refine Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hn, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let Fp : ℝ → ℝ := fun t ↦ (hfun' t + (n : ℝ) * hfun t) * (Real.exp ((n : ℝ) * t))⁻¹
    let Fm : ℝ → ℝ := fun t ↦ (hfun' t - (n : ℝ) * hfun t) * Real.exp ((n : ℝ) * t)
    have hexp_pos_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp ((n : ℝ) * s))
        ((n : ℝ) * Real.exp ((n : ℝ) * t)) t := fun t ↦
      ((Real.hasDerivAt_exp ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))).congr_deriv (by ring)
    have hFp : ∀ t ∈ I_log, HasDerivAt Fp 0 t := by
      intro t ht
      have hexp_inv : HasDerivAt (fun s ↦ (Real.exp ((n : ℝ) * s))⁻¹)
          (-(n : ℝ) * (Real.exp ((n : ℝ) * t))⁻¹) t := by
        have h := (hexp_pos_deriv t).inv (Real.exp_ne_zero _)
        refine h.congr_deriv ?_
        field_simp [Real.exp_ne_zero ((n : ℝ) * t)]
      exact (((hh2 t ht).add ((hh1 t ht).const_mul (n : ℝ))).mul hexp_inv).congr_deriv (by
        simp only [Pi.add_apply]
        ring)
    have hFm : ∀ t ∈ I_log, HasDerivAt Fm 0 t := by
      intro t ht
      exact (((hh2 t ht).sub ((hh1 t ht).const_mul (n : ℝ))).mul
        (hexp_pos_deriv t)).congr_deriv (by
          simp only [Pi.sub_apply]
          ring)
    have hFp_const : ∀ t ∈ I_log, Fp t = Fp t₀ := hconst_of_zero hFp
    have hFm_const : ∀ t ∈ I_log, Fm t = Fm t₀ := hconst_of_zero hFm
    refine ⟨Fp t₀ / (2 * (n : ℝ)), -Fm t₀ / (2 * (n : ℝ)), fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := hJ_pos hr
    set t := Real.log r
    have hexpt : Real.exp t = r := Real.exp_log hr_pos
    have ht_mem : t ∈ I_log := by
      change Real.exp t ∈ J
      rwa [hexpt]
    have hexp_pos1 : Real.exp ((n : ℝ) * t) = r ^ n := by
      rw [Real.exp_nat_mul, hexpt]
    have eq1 : hfun' t + (n : ℝ) * hfun t = Fp t₀ * r ^ n := by
      have hmul := congrArg (fun z ↦ z * Real.exp ((n : ℝ) * t)) (hFp_const t ht_mem)
      dsimp [Fp] at hmul
      rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one, hexp_pos1] at hmul
      exact hmul
    have eq2 : hfun' t - (n : ℝ) * hfun t = Fm t₀ * (r ^ n)⁻¹ := by
      have hmul := congrArg (fun z ↦ z * (Real.exp ((n : ℝ) * t))⁻¹) (hFm_const t ht_mem)
      dsimp [Fm] at hmul
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one, hexp_pos1] at hmul
      exact hmul
    have hsub : 2 * (n : ℝ) * hfun t = Fp t₀ * r ^ n - Fm t₀ * (r ^ n)⁻¹ := by linarith
    have hGrt : hfun t = G r := by simp [hfun, hexpt]
    rw [hGrt] at hsub
    have h2n : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn0
    apply mul_left_cancel₀ h2n
    rw [hsub]
    field_simp [h2n]
    ring

/-- General `C^2` solution of the radial Cauchy–Euler ODE `r² G'' + r G' - n² G = 0` on `(0, ∞)`
for positive mode `n ≥ 1`: `G(r) = C r^n + D r^{-n}`. -/
theorem radial_ode_general_solution_pos {G : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (∀ r > 0, ContDiffAt ℝ 2 G r ∧
        r ^ 2 * deriv (deriv G) r + r * deriv G r - (n : ℝ) ^ 2 * G r = 0) ↔
      ∃ C D : ℝ, ∀ r > 0, G r = C * r ^ n + D * (r ^ n)⁻¹ := by
  constructor
  · intro h
    have hpre : Real.exp ⁻¹' Set.Ioi (0 : ℝ) = Set.univ :=
      Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ Real.exp_pos s⟩
    have hsol := radial_ode_solution_on_convex_preimage (J := Set.Ioi 0) Subset.rfl
      (t₀ := 0) (Real.exp_pos 0) (by rw [hpre]; exact convex_univ) h
    rcases hsol with ⟨rfl, -⟩ | ⟨-, hCD⟩
    · lia
    · exact hCD
  · rintro ⟨C, D, hCD⟩ r hr
    have hev : G =ᶠ[𝓝 r] fun s ↦ C * s ^ (n : ℝ) + D * s ^ (-(n : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hCD s hs, Real.rpow_natCast, Real.rpow_neg hs.le, Real.rpow_natCast]
    have hp_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (n : ℝ)) r :=
      ContDiffAt.rpow_const_of_ne contDiffAt_id hr.ne'
    have hm_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (-(n : ℝ))) r :=
      ContDiffAt.rpow_const_of_ne contDiffAt_id hr.ne'
    have hcont : ContDiffAt ℝ 2 (fun s : ℝ ↦ C * s ^ (n : ℝ) + D * s ^ (-(n : ℝ))) r :=
      (contDiffAt_const.mul hp_cd).add (contDiffAt_const.mul hm_cd)
    refine ⟨hcont.congr_of_eventuallyEq hev, ?_⟩
    have hd1_eq : deriv G r =
        deriv (fun s : ℝ ↦ C * s ^ (n : ℝ) + D * s ^ (-(n : ℝ))) r := hev.deriv_eq
    have hd2_eq : deriv (deriv G) r =
        deriv (deriv (fun s : ℝ ↦ C * s ^ (n : ℝ) + D * s ^ (-(n : ℝ)))) r :=
      hev.deriv.deriv_eq
    have hGr : G r = C * r ^ (n : ℝ) + D * r ^ (-(n : ℝ)) := by
      rw [hCD r hr, Real.rpow_natCast, Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hd1_eq, hd2_eq, hGr]
    have hp1 : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (n : ℝ)) s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact Real.differentiableAt_rpow_const_of_ne (n : ℝ) hs.ne'
    have hm1 : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (-(n : ℝ))) s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact Real.differentiableAt_rpow_const_of_ne (-(n : ℝ)) hs.ne'
    have hd1_lin : (fun s ↦ deriv (fun u : ℝ ↦ C * u ^ (n : ℝ) + D * u ^ (-(n : ℝ))) s) =ᶠ[𝓝 r]
        fun s ↦ C * deriv (fun u : ℝ ↦ u ^ (n : ℝ)) s +
          D * deriv (fun u : ℝ ↦ u ^ (-(n : ℝ))) s := by
      filter_upwards [hp1, hm1] with s hps hms
      exact (((hps.hasDerivAt.const_mul C).add (hms.hasDerivAt.const_mul D))).deriv
    have hp2 : DifferentiableAt ℝ (deriv fun u : ℝ ↦ u ^ (n : ℝ)) r :=
      (hp_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hm2 : DifferentiableAt ℝ (deriv fun u : ℝ ↦ u ^ (-(n : ℝ))) r :=
      (hm_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hd1_at : deriv (fun u : ℝ ↦ C * u ^ (n : ℝ) + D * u ^ (-(n : ℝ))) r =
        C * deriv (fun u : ℝ ↦ u ^ (n : ℝ)) r +
          D * deriv (fun u : ℝ ↦ u ^ (-(n : ℝ))) r := hd1_lin.self_of_nhds
    have hd2_lin : deriv (deriv (fun u : ℝ ↦ C * u ^ (n : ℝ) + D * u ^ (-(n : ℝ)))) r =
        C * deriv (deriv (fun u : ℝ ↦ u ^ (n : ℝ))) r +
          D * deriv (deriv (fun u : ℝ ↦ u ^ (-(n : ℝ)))) r := by
      rw [hd1_lin.deriv_eq]
      exact ((hp2.hasDerivAt.const_mul C).add (hm2.hasDerivAt.const_mul D)).deriv
    rw [hd1_at, hd2_lin]
    have heq_pos := (radial_cauchy_euler_rpow_eq_zero_iff (m := (n : ℝ)) (n := n)).mpr
      (Or.inl rfl) r hr
    have heq_neg := (radial_cauchy_euler_rpow_eq_zero_iff (m := -(n : ℝ)) (n := n)).mpr
      (Or.inr rfl) r hr
    calc
      r ^ 2 * (C * deriv (deriv fun u : ℝ ↦ u ^ (n : ℝ)) r +
            D * deriv (deriv fun u : ℝ ↦ u ^ (-(n : ℝ))) r) +
          r * (C * deriv (fun u : ℝ ↦ u ^ (n : ℝ)) r +
            D * deriv (fun u : ℝ ↦ u ^ (-(n : ℝ))) r) -
          (n : ℝ) ^ 2 * (C * r ^ (n : ℝ) + D * r ^ (-(n : ℝ))) =
        C * (r ^ 2 * deriv (deriv fun s : ℝ ↦ s ^ (n : ℝ)) r +
            r * deriv (fun s : ℝ ↦ s ^ (n : ℝ)) r - (n : ℝ) ^ 2 * r ^ (n : ℝ)) +
          D * (r ^ 2 * deriv (deriv fun s : ℝ ↦ s ^ (-(n : ℝ))) r +
            r * deriv (fun s : ℝ ↦ s ^ (-(n : ℝ))) r - (n : ℝ) ^ 2 * r ^ (-(n : ℝ))) := by ring
      _ = 0 := by rw [heq_pos, heq_neg]; ring

/-- General `C^2` solution of the zero-mode radial Cauchy–Euler ODE `r² G'' + r G' = 0` on
`(0, ∞)`: `G(r) = C + D log r`. -/
theorem radial_ode_general_solution_zero {G : ℝ → ℝ} :
    (∀ r > 0, ContDiffAt ℝ 2 G r ∧ r ^ 2 * deriv (deriv G) r + r * deriv G r = 0) ↔
      ∃ C D : ℝ, ∀ r > 0, G r = C + D * Real.log r := by
  constructor
  · intro h
    have hpre : Real.exp ⁻¹' Set.Ioi (0 : ℝ) = Set.univ :=
      Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ Real.exp_pos s⟩
    have h' : ∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 G r ∧
        r ^ 2 * deriv (deriv G) r + r * deriv G r - ((0 : ℕ) : ℝ) ^ 2 * G r = 0 := by
      intro r hr
      refine ⟨(h r hr).1, ?_⟩
      simpa using (h r hr).2
    have hsol := radial_ode_solution_on_convex_preimage (J := Set.Ioi 0) (n := 0) Subset.rfl
      (t₀ := 0) (Real.exp_pos 0) (by rw [hpre]; exact convex_univ) h'
    rcases hsol with ⟨-, hCD⟩ | ⟨h1, -⟩
    · exact hCD
    · lia
  · rintro ⟨C, D, hCD⟩ r hr
    have hev : G =ᶠ[𝓝 r] fun s ↦ C + D * Real.log s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hCD s hs
    have hcont : ContDiffAt ℝ 2 (fun s : ℝ ↦ C + D * Real.log s) r :=
      contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_log.mpr hr.ne'))
    refine ⟨hcont.congr_of_eventuallyEq hev, ?_⟩
    have hd1_ev : (fun s ↦ deriv (fun u : ℝ ↦ C + D * Real.log u) s) =ᶠ[𝓝 r]
        fun s ↦ D * s⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hl : HasDerivAt (fun u : ℝ ↦ C + D * Real.log u) (0 + D * s⁻¹) s :=
        (hasDerivAt_const s C).add ((Real.hasDerivAt_log hs.ne').const_mul D)
      exact (hl.congr_deriv (by ring)).deriv
    have hd1_at : deriv (fun u : ℝ ↦ C + D * Real.log u) r = D * r⁻¹ := hd1_ev.self_of_nhds
    have hd2 : deriv (deriv (fun u : ℝ ↦ C + D * Real.log u)) r = D * -(r ^ 2)⁻¹ := by
      rw [hd1_ev.deriv_eq]
      exact ((hasDerivAt_inv hr.ne').const_mul D).deriv
    rw [hev.deriv_eq, hev.deriv.deriv_eq, hd1_at, hd2]
    field_simp [hr.ne']
    ring

/-- Witness for the zero-mode radial discrepancy: `Real.log` satisfies `r² G'' + r G' = 0` for all
`r > 0`, yet is not of the constant form `C r^0 + D r^{-0}`. -/
theorem radial_zero_mode_log_witness :
    (∀ r > 0, ContDiffAt ℝ 2 Real.log r ∧
        r ^ 2 * deriv (deriv Real.log) r + r * deriv Real.log r = 0) ∧
      ¬∃ C D : ℝ, ∀ r > 0, Real.log r = C * r ^ (0 : ℤ) + D * r ^ (-(0 : ℤ)) := by
  refine ⟨radial_ode_general_solution_zero.mpr ⟨0, 1, fun r _ ↦ by ring⟩, ?_⟩
  rintro ⟨C, D, hCD⟩
  have h1 := hCD 1 zero_lt_one
  have he := hCD (Real.exp 1) (Real.exp_pos 1)
  simp only [zpow_zero, neg_zero, mul_one, Real.log_one, Real.log_exp] at h1 he
  linarith

/-- Boundedness near `r = 0` eliminates the singular `r^{-n}` (`n ≥ 1`) and `log r` (`n = 0`)
branches on `(0, R]`: for every `n : ℕ` and `R > 0`, a `C^2` solution of the radial Cauchy–Euler
ODE on `(0, R]` is bounded on `(0, R]` iff `G(r) = C r^n` on `(0, R]`. -/
theorem radial_ode_bounded_Ioc_iff {G : ℝ → ℝ} {n : ℕ} {R : ℝ} (hR : 0 < R)
    (hG : ∀ r ∈ Set.Ioc 0 R,
      ContDiffAt ℝ 2 G r ∧ r ^ 2 * deriv (deriv G) r + r * deriv G r - (n : ℝ) ^ 2 * G r = 0) :
    (∃ M : ℝ, ∀ r ∈ Set.Ioc 0 R, |G r| ≤ M) ↔
      ∃ C : ℝ, ∀ r ∈ Set.Ioc 0 R, G r = C * r ^ n := by
  constructor
  · rintro ⟨M, hM⟩
    have hpre : Real.exp ⁻¹' Set.Ioc 0 R = Set.Iic (Real.log R) := by
      ext t
      simp only [mem_preimage, mem_Ioc, Real.exp_pos, true_and, mem_Iic]
      exact ⟨fun ht ↦ (Real.log_exp t).symm.le.trans (Real.log_le_log (Real.exp_pos t) ht),
        fun ht ↦ (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log hR)⟩
    have ht₀ : Real.log R ∈ Real.exp ⁻¹' Set.Ioc 0 R := by
      rw [hpre]
      exact le_rfl
    have hsol := radial_ode_solution_on_convex_preimage (J := Set.Ioc 0 R) (n := n)
      Ioc_subset_Ioi_self ht₀ (by rw [hpre]; exact convex_Iic (Real.log R)) hG
    rcases hsol with ⟨rfl, C, D, hCD⟩ | ⟨hn1, C, D, hCD⟩
    · have hD0 : D = 0 := by
        by_contra hD
        have hposD : 0 < |D| := abs_pos.mpr hD
        set K : ℝ := (|M| + |C| + 1) / |D|
        have hK_nonneg : 0 ≤ K := div_nonneg (by positivity) hposD.le
        set t₀ : ℝ := min (Real.log R) (-K)
        have hexp_mem : Real.exp t₀ ∈ Set.Ioc 0 R := by
          rw [← mem_preimage, hpre]
          exact min_le_left _ _
        have ht₀_le : t₀ ≤ -K := min_le_right _ _
        have ht₀_abs : K ≤ |t₀| := by
          rw [abs_of_nonpos (ht₀_le.trans (neg_nonpos.mpr hK_nonneg))]
          linarith
        have hDt₀ : |M| + |C| + 1 ≤ |D * t₀| := by
          rw [abs_mul]
          have hmul := mul_le_mul_of_nonneg_left ht₀_abs hposD.le
          have hcancel : |D| * K = |M| + |C| + 1 := by
            dsimp [K]
            field_simp [hposD.ne']
          linarith
        have hbound := hM (Real.exp t₀) hexp_mem
        rw [hCD (Real.exp t₀) hexp_mem, Real.log_exp] at hbound
        have htri : |D * t₀| ≤ |C + D * t₀| + |C| := by
          calc
            |D * t₀| = |(C + D * t₀) - C| := by ring_nf
            _ ≤ |C + D * t₀| + |C| := abs_sub _ _
        linarith [le_abs_self M]
      refine ⟨C, fun r hr ↦ ?_⟩
      simpa [hD0] using hCD r hr
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hD0 : D = 0 := by
        by_contra hD
        have hposD : 0 < |D| := abs_pos.mpr hD
        set Bnd : ℝ := |M| + |C| * R ^ n + 1
        have hBnd_pos : 0 < Bnd := by positivity
        set t₀ : ℝ := min (Real.log R) (-(Real.log (Bnd / |D|) / (n : ℝ)))
        have hexp_mem : Real.exp t₀ ∈ Set.Ioc 0 R := by
          rw [← mem_preimage, hpre]
          exact min_le_left _ _
        have ht₀_le : t₀ ≤ -(Real.log (Bnd / |D|) / (n : ℝ)) := min_le_right _ _
        have hexp_ge : Bnd / |D| ≤ (Real.exp t₀ ^ n)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
          have hmul : Real.log (Bnd / |D|) ≤ -((n : ℝ) * t₀) := by
            have := mul_le_mul_of_nonneg_left ht₀_le hn_pos.le
            have hcancel : (n : ℝ) * -(Real.log (Bnd / |D|) / (n : ℝ)) =
                -Real.log (Bnd / |D|) := by field_simp [hn0]
            linarith
          exact (Real.exp_log (div_pos hBnd_pos hposD)).symm.le.trans
            (Real.exp_le_exp.mpr hmul)
        have hDterm : Bnd ≤ |D * (Real.exp t₀ ^ n)⁻¹| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos t₀) n))]
          have := mul_le_mul_of_nonneg_left hexp_ge hposD.le
          have hcancel : |D| * (Bnd / |D|) = Bnd := by field_simp [hposD.ne']
          linarith
        have hCterm : |C * Real.exp t₀ ^ n| ≤ |C| * R ^ n := by
          rw [abs_mul, abs_of_pos (pow_pos (Real.exp_pos t₀) n)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.exp_pos t₀).le hexp_mem.2 n) (abs_nonneg C)
        have hbound := hM (Real.exp t₀) hexp_mem
        rw [hCD (Real.exp t₀) hexp_mem] at hbound
        have htri : |D * (Real.exp t₀ ^ n)⁻¹| ≤
            |C * Real.exp t₀ ^ n + D * (Real.exp t₀ ^ n)⁻¹| + |C * Real.exp t₀ ^ n| := by
          calc
            |D * (Real.exp t₀ ^ n)⁻¹| =
                |(C * Real.exp t₀ ^ n + D * (Real.exp t₀ ^ n)⁻¹) - C * Real.exp t₀ ^ n| := by
              ring_nf
            _ ≤ |C * Real.exp t₀ ^ n + D * (Real.exp t₀ ^ n)⁻¹| + |C * Real.exp t₀ ^ n| :=
              abs_sub _ _
        dsimp [Bnd] at hDterm
        linarith [le_abs_self M]
      refine ⟨C, fun r hr ↦ ?_⟩
      simpa [hD0] using hCD r hr
  · rintro ⟨C, hC⟩
    refine ⟨|C| * R ^ n, fun r hr ↦ ?_⟩
    rw [hC r hr, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 n) (abs_nonneg C)

end Papers.arxiv_2508_11896
