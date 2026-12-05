module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TangentialCalculus.Operators
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surface Calculus, Moving Frames, Darboux Frames, and Parallel Transport

This module formalizes Section 2 of Pedrini and Virga, *Surface Nematic
Uniformity* (`arXiv:2505.06037v1`), developing coordinate-free surface differential calculus in
$\mathbb{R}^3$ on top of `PaperLib.Geometry.TangentialCalculus`:

1. **Skew-symmetric tensors, axial vectors, and surface curls/divergences**: second-rank
   skew-symmetrization `skw2`, axial vector `axialVec` with `(A - Aᵀ) u = axialVec A × u`,
   surface curl `curls`, covariant curl `curlc`, surface divergence `divs`, covariant divergence
   `divc`, and third-rank tensor skew-symmetrization `skw3`.
2. **Curve differentiation and integrability identities**: directional derivatives along surface
   curves (`deriv_comp_surfaceScalar`, `deriv_comp_surfaceVec`), scalar/vector integrability
   conditions (`ScalarIntegrabilityCond`, `VecIntegrabilityCond`), and their verification for `C²`
   surface gradients (`scalarIntegrabilityCond_scalarTangentialGrad`,
   `vecIntegrabilityCond_dirVecSurfaceGrad`).
3. **Oriented surface moving frames and gliding laws**: `IsOrientedSurfaceFrame`,
   `HasGlidingLaws` with spin connector `c` and curvature connectors `(d₁, d₂)`, connector
   symmetry `d₁ · e₂ = d₂ · e₁`, mean curvature `H = -(1 / 2) * (d₁ · e₁ + d₂ · e₂)`, and
   Gaussian curvature `K = (d₁ × d₂) · ν`.
4. **Darboux frame, spin vector, and Levi-Civita parallel transport**: `IsDarbouxFrame`,
   `darbouxSpin`, `IsDarbouxFrame.spin_equations`, `IsParallelTransported`, the angular velocity
   law `γ' + κ_g = 0`, geodesic constancy of `γ`, and isothermal coordinate frames.

## Main declarations

* `Papers.arxiv_2505_06037.skw2`, `Papers.arxiv_2505_06037.axialVec`,
  `Papers.arxiv_2505_06037.two_smul_skw2_mulVec`,
  `Papers.arxiv_2505_06037.curls`, `Papers.arxiv_2505_06037.curlc`,
  `Papers.arxiv_2505_06037.divs`, `Papers.arxiv_2505_06037.divc`,
  `Papers.arxiv_2505_06037.skw3`.
* `Papers.arxiv_2505_06037.deriv_comp_surfaceScalar`,
  `Papers.arxiv_2505_06037.deriv_comp_surfaceVec`,
  `Papers.arxiv_2505_06037.ScalarIntegrabilityCond`,
  `Papers.arxiv_2505_06037.VecIntegrabilityCond`,
  `Papers.arxiv_2505_06037.scalarIntegrabilityCond_scalarTangentialGrad`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_dirVecSurfaceGrad`.
* `Papers.arxiv_2505_06037.IsOrientedSurfaceFrame`,
  `Papers.arxiv_2505_06037.HasGlidingLaws`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.connector_symmetry`,
  `Papers.arxiv_2505_06037.meanCurvatureFromConnectors`,
  `Papers.arxiv_2505_06037.gaussianCurvatureFromConnectors`.
* `Papers.arxiv_2505_06037.IsDarbouxFrame`,
  `Papers.arxiv_2505_06037.darbouxSpin`,
  `Papers.arxiv_2505_06037.IsDarbouxFrame.spin_equations`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.dirVecSurfaceGrad_mulVec_self`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.connectors_eq_darboux_of_orth_frames`,
  `Papers.arxiv_2505_06037.IsParallelTransported`,
  `Papers.arxiv_2505_06037.isParallelTransported_iff_exists_tangential_spin`,
  `Papers.arxiv_2505_06037.parallelTransport_iff_deriv_angle_add_geodesicCurvature`,
  `Papers.arxiv_2505_06037.IsIsothermalChart`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:prelim}` (lines 247–407):
  - `\label{eq:differentiability_scalar}`, `\label{eq:differentiation_vector}`:
    `deriv_comp_surfaceScalar`, `deriv_comp_surfaceVec`.
  - `\label{eq:covariant_gradient_definition}`: `TangentialCalculus.covVecSurfaceGrad`.
  - `\label{eq:surface_curl}`, `\label{eq:surface_covariant_divergence}`:
    `skw2`, `axialVec`, `two_smul_skw2_mulVec`, `curls`, `curlc`, `divs`, `divc`.
  - `\label{eq:integrability_scalar}`,
    `\label{eq:skw_third_rank_tensor}`:
    `ScalarIntegrabilityCond`, `VecIntegrabilityCond`, `skw3`,
    `scalarIntegrabilityCond_scalarTangentialGrad`, `vecIntegrabilityCond_dirVecSurfaceGrad`.
  - `\label{eq:gliding_laws}`, `\label{eq:mean_and_gaussian}`:
    `IsOrientedSurfaceFrame`, `HasGlidingLaws`, `HasGlidingLaws.connector_symmetry`,
    `meanCurvatureFromConnectors`, `gaussianCurvatureFromConnectors`.
  - `\label{eq:Darboux_frame}`,
    `\label{eq:geodesic_torsion_identity}`:
    `IsDarbouxFrame`, `darbouxSpin`, `IsDarbouxFrame.spin_equations`,
    `HasGlidingLaws.dirVecSurfaceGrad_mulVec_self`,
    `HasGlidingLaws.connectors_eq_darboux_of_orth_frames`,
    `geodesicTorsion_add_perp_eq_zero`.
  - `\label{eq:parallel_transport_definition}`, `\label{eq:parallel_transport_equation}`:
    `IsParallelTransported`, `isParallelTransported_iff_exists_tangential_spin`,
    `deriv_angleFrameVec`, `parallelTransport_iff_deriv_angle_add_geodesicCurvature`.
  - `\label{eq:isothermal_coordinates}`, `\label{eq:e_u_e_v_definition}`:
    `IsIsothermalChart`.

## Formalization notes

None in Section 2.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### 1. Second-rank and third-rank tensor skew-symmetrization and surface curls -/

section TensorAndSurfaceOperators

/-- The skew-symmetric part `skw A = (1 / 2) • (A - Aᵀ)` of a `3 × 3` real tensor `A`. -/
@[expose] def skw2 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

theorem skw2_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skw2 A = (1 / 2 : ℝ) • (A - Aᵀ) := rfl

@[simp]
theorem skw2_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    skw2 A i j = (1 / 2 : ℝ) * (A i j - A j i) := rfl

@[simp]
theorem transpose_skw2 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (skw2 A)ᵀ = -skw2 A := by
  ext i j
  simp [skw2_apply]
  ring

@[simp]
theorem skw2_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    skw2 (A - B) = skw2 A - skw2 B := by
  ext i j
  simp [skw2_apply]
  ring

/-- The axial vector `axialVec A : Fin 3 → ℝ` associated with `2 * skw2 A = A - Aᵀ`, defined by
`(A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1)` so that `(A - Aᵀ) *ᵥ u = axialVec A × u`. -/
@[expose] def axialVec (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

theorem axialVec_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec A = ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1] := rfl

@[simp]
theorem axialVec_zero_coord (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec A 0 = A 2 1 - A 1 2 := rfl

@[simp]
theorem axialVec_one_coord (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec A 1 = A 0 2 - A 2 0 := rfl

@[simp]
theorem axialVec_two_coord (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec A 2 = A 1 0 - A 0 1 := rfl

/-- Fundamental axial vector identity (Eq. 5): `2 • skw2 A *ᵥ u = (A - Aᵀ) *ᵥ u = axialVec A × u`
for every `u : Fin 3 → ℝ`. -/
theorem two_smul_skw2_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    ((2 : ℝ) • skw2 A) *ᵥ u = crossProduct (axialVec A) u := by
  ext i
  fin_cases i <;>
    simp [skw2_def, axialVec_def, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The axial vector of a dyadic product `a ⊗ b` is `b × a`. -/
theorem axialVec_vecMulVec (a b : Fin 3 → ℝ) :
    axialVec (Matrix.vecMulVec a b) = crossProduct b a := by
  ext i
  fin_cases i <;>
    simp [crossProduct, Matrix.vecMulVec_apply] <;>
    ring

/-- `skw2 A = 0` if and only if `axialVec A = 0`. -/
theorem skw2_eq_zero_iff_axialVec_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skw2 A = 0 ↔ axialVec A = 0 := by
  constructor
  · intro h
    ext i
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp only [skw2_apply, Matrix.zero_apply, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at h01 h02 h12
    fin_cases i <;> simp <;> linarith
  · intro h
    ext i j
    have h0 : A 2 1 - A 1 2 = 0 := congrFun h 0
    have h1 : A 0 2 - A 2 0 = 0 := congrFun h 1
    have h2 : A 1 0 - A 0 1 = 0 := congrFun h 2
    fin_cases i <;> fin_cases j <;> simp [skw2_apply] <;> linarith

/-- The surface curl `curl_s v(x)` of a vector field `v` with respect to normal `n`, defined as the
axial vector of `2 skw(∇_s v(x))` (Eq. 5). -/
@[expose] def curls (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  axialVec (dirVecSurfaceGrad n v x)

theorem curls_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curls n v x = axialVec (dirVecSurfaceGrad n v x) := rfl

/-- The covariant curl `curl_c v(x)` of a vector field `v` with respect to normal `n`, defined as
the axial vector of `2 skw(∇_c v(x))` (Eq. 5). -/
@[expose] def curlc (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  axialVec (covVecSurfaceGrad n v x)

theorem curlc_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curlc n v x = axialVec (covVecSurfaceGrad n v x) := rfl

/-- The surface divergence `div_s v(x) = tr(∇_s v(x))` (Eq. 6). -/
@[expose] def divs (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  vecSurfaceDiv n v x

theorem divs_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    divs n v x = vecSurfaceDiv n v x := rfl

/-- The covariant divergence `div_c v(x) = tr(∇_c v(x))` (Eq. 6). -/
@[expose] def divc (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  (covVecSurfaceGrad n v x).trace

theorem divc_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    divc n v x = (covVecSurfaceGrad n v x).trace := rfl

/-- For any unit normal `n`, covariant and surface divergences coincide: `div_c v = div_s v`. -/
theorem divc_eq_divs {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    divc n v x = divs n v x :=
  (vecSurfaceDiv_eq_trace_covVecSurfaceGrad hn v x).symm

/-- Skew-symmetrization `skw3 T` of a third-rank tensor `T : Fin 3 → Fin 3 → Fin 3 → ℝ` in its
last two indices: `2 (skw3 T)_{i,j,k} = T_{i,j,k} - T_{i,k,j}` (Eq. 9). -/
@[expose] def skw3 (T : Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦ (1 / 2 : ℝ) * (T i j k - T i k j)

theorem skw3_def (T : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    skw3 T = fun i j k ↦ (1 / 2 : ℝ) * (T i j k - T i k j) := rfl

@[simp]
theorem skw3_apply (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    skw3 T i j k = (1 / 2 : ℝ) * (T i j k - T i k j) := rfl

/-- Triadic outer product `(a ⊗ b ⊗ c)_{i,j,k} = a_i b_j c_k` (Eq. 9). -/
@[expose] def triad (a b c : Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦ a i * b j * c k

@[simp]
theorem triad_apply (a b c : Fin 3 → ℝ) (i j k : Fin 3) :
    triad a b c i j k = a i * b j * c k := rfl

/-- Skew-symmetrization of a triadic tensor satisfies Eq. (9):
`2 skw(a₁ ⊗ a₂ ⊗ a₃) = a₁ ⊗ a₂ ⊗ a₃ - a₁ ⊗ a₃ ⊗ a₂`. -/
theorem two_mul_skw3_triad (a₁ a₂ a₃ : Fin 3 → ℝ) (i j k : Fin 3) :
    2 * skw3 (triad a₁ a₂ a₃) i j k = triad a₁ a₂ a₃ i j k - triad a₁ a₃ a₂ i j k := by
  simp only [skw3_apply, triad_apply]
  ring

/-- Directional surface gradient `(∇_s H)_{i,j,k}` of a `3 × 3` tensor field `H`, defined row-wise
as `(dirVecSurfaceGrad n (fun y ↦ H y i) x) j k`. -/
@[expose] def dirTensorSurfaceGrad (n : Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦ dirVecSurfaceGrad n (fun y ↦ H y i) x j k

theorem dirTensorSurfaceGrad_def (n : Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    dirTensorSurfaceGrad n H x =
      fun i j k ↦ dirVecSurfaceGrad n (fun y ↦ H y i) x j k := rfl

@[simp]
theorem dirTensorSurfaceGrad_apply (n : Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) :
    dirTensorSurfaceGrad n H x i j k = dirVecSurfaceGrad n (fun y ↦ H y i) x j k := rfl

/-- Tensor–matrix contraction `(H * B) ⊗ ν` as a third-rank tensor `i j k ↦ (H * B) i j * ν k`
(Eq. 8). -/
@[expose] def matTriadRight (M : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k ↦ M i j * ν k

@[simp]
theorem matTriadRight_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ) (i j k : Fin 3) :
    matTriadRight M ν i j k = M i j * ν k := rfl

/-- Scalar integrability condition (Eq. 7): for a tangential vector field `h`,
`skw(∇_s h) = skw((∇_s ν) h ⊗ ν)`. -/
@[expose] def ScalarIntegrabilityCond (νField h : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Prop :=
  skw2 (dirVecSurfaceGrad (νField x) h x) =
    skw2 (Matrix.vecMulVec (weingartenMap νField x *ᵥ h x) (νField x))

theorem scalarIntegrabilityCond_def (νField h : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ScalarIntegrabilityCond νField h x ↔
      skw2 (dirVecSurfaceGrad (νField x) h x) =
        skw2 (Matrix.vecMulVec (weingartenMap νField x *ᵥ h x) (νField x)) := Iff.rfl

/-- Vector integrability condition (Eq. 8): for a tensor field `H` annihilating `ν`,
`skw(∇_s H) = skw(H (∇_s ν) ⊗ ν)`. -/
@[expose] def VecIntegrabilityCond (νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Prop :=
  skw3 (dirTensorSurfaceGrad (νField x) H x) =
    skw3 (matTriadRight (H x * weingartenMap νField x) (νField x))

theorem vecIntegrabilityCond_def (νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    VecIntegrabilityCond νField H x ↔
      skw3 (dirTensorSurfaceGrad (νField x) H x) =
        skw3 (matTriadRight (H x * weingartenMap νField x) (νField x)) := Iff.rfl

/-- Chain rule along a surface curve for a scalar field (Eq. 1): if `γ'(t)` is tangential to the
surface at `γ(t)`, then `(φ ∘ γ)'(t) = ∇_s φ(γ(t)) · γ'(t)`. -/
theorem deriv_comp_surfaceScalar {φ : (Fin 3 → ℝ) → ℝ} {γ : ℝ → (Fin 3 → ℝ)}
    {ν : Fin 3 → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (htang : IsTangentialVec ν (deriv γ t)) :
    deriv (φ ∘ γ) t = dotProduct (scalarTangentialGrad ν φ (γ t)) (deriv γ t) := by
  have hcomp : HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) (deriv γ t)) t :=
    hφ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [hcomp.deriv, fderiv_apply_eq_dotProduct_ambientGrad, scalarTangentialGrad_def]
  conv_lhs => rw [← tangentProj_mulVec_eq_self htang]
  rw [dotProduct_tangentProj_mulVec]

/-- Chain rule along a surface curve for a vector field (Eq. 2): if `γ'(t)` is tangential to the
surface at `γ(t)`, then `(v ∘ γ)'(t) = (∇_s v(γ(t))) γ'(t)`. -/
theorem deriv_comp_surfaceVec {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → (Fin 3 → ℝ)}
    {ν : Fin 3 → ℝ} {t : ℝ}
    (hv : DifferentiableAt ℝ v (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (htang : IsTangentialVec ν (deriv γ t)) :
    deriv (v ∘ γ) t = dirVecSurfaceGrad ν v (γ t) *ᵥ deriv γ t := by
  have hcomp : HasDerivAt (v ∘ γ) (fderiv ℝ v (γ t) (deriv γ t)) t :=
    hv.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [hcomp.deriv, fderiv_apply_eq_ambientJacobian_mulVec hv, dirVecSurfaceGrad_def,
    ← mulVec_mulVec, tangentProj_mulVec_eq_self htang]

/-- Forward scalar integrability condition (Eq. 7): for a `C²` scalar field `φ` and a
differentiable local unit normal field `νField` with symmetric Weingarten map `∇_s ν`, the
tangential gradient `h := ∇_s φ` satisfies `skw(∇_s h) = skw((∇_s ν) h ⊗ ν)`. -/
theorem scalarIntegrabilityCond_scalarTangentialGrad {φ : (Fin 3 → ℝ) → ℝ}
    {νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hν_diff : DifferentiableAt ℝ νField x)
    (hν_unit : ∀ᶠ y in 𝓝 x, IsUnitNormal (νField y))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    ScalarIntegrabilityCond νField (fun y ↦ scalarTangentialGrad (νField y) φ y) x := by
  let g : (Fin 3 → ℝ) → Fin 3 → ℝ := ambientGrad φ
  let α : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (νField y) (g y)
  let h : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦ scalarTangentialGrad (νField y) φ y
  have hg_diff : DifferentiableAt ℝ g x := differentiableAt_ambientGrad_of_contDiffAt_two hφ
  have hνm (m : Fin 3) : DifferentiableAt ℝ (fun y ↦ νField y m) x :=
    differentiableAt_pi.mp hν_diff m
  have hgm (m : Fin 3) : DifferentiableAt ℝ (fun y ↦ g y m) x :=
    differentiableAt_pi.mp hg_diff m
  have hα_eq : α = fun y ↦
      νField y 0 * g y 0 + νField y 1 * g y 1 + νField y 2 * g y 2 := by
    funext y; simp only [α, dotProduct, Fin.sum_univ_three]
  have hα_diff : DifferentiableAt ℝ α x := by
    rw [hα_eq]
    exact (((hνm 0).fun_mul (hgm 0)).fun_add ((hνm 1).fun_mul (hgm 1))).fun_add
      ((hνm 2).fun_mul (hgm 2))
  have hh_eq : h = fun y ↦ g y - α y • νField y := by
    funext y
    change scalarTangentialGrad (νField y) φ y =
      ambientGrad φ y - dotProduct (νField y) (ambientGrad φ y) • νField y
    rw [scalarTangentialGrad_def, tangentProj_def, sub_mulVec, one_mulVec, vecMulVec_mulVec_real]
  have hgrad_h : dirVecSurfaceGrad (νField x) h x =
      dirVecSurfaceGrad (νField x) g x -
        (α x • weingartenMap νField x +
          Matrix.vecMulVec (νField x) (scalarTangentialGrad (νField x) α x)) := by
    rw [hh_eq, dirVecSurfaceGrad_sub (νField x) hg_diff (hα_diff.fun_smul hν_diff),
      dirVecSurfaceGrad_scalar_mul (νField x) hα_diff hν_diff, weingartenMap_def]
  have hgrad_α : scalarTangentialGrad (νField x) α x =
      (νField x 0 • scalarTangentialGrad (νField x) (fun y ↦ g y 0) x +
          g x 0 • scalarTangentialGrad (νField x) (fun y ↦ νField y 0) x) +
        (νField x 1 • scalarTangentialGrad (νField x) (fun y ↦ g y 1) x +
          g x 1 • scalarTangentialGrad (νField x) (fun y ↦ νField y 1) x) +
        (νField x 2 • scalarTangentialGrad (νField x) (fun y ↦ g y 2) x +
          g x 2 • scalarTangentialGrad (νField x) (fun y ↦ νField y 2) x) := by
    rw [hα_eq,
      scalarTangentialGrad_add (νField x)
        (((hνm 0).fun_mul (hgm 0)).fun_add ((hνm 1).fun_mul (hgm 1))) ((hνm 2).fun_mul (hgm 2)),
      scalarTangentialGrad_add (νField x) ((hνm 0).fun_mul (hgm 0)) ((hνm 1).fun_mul (hgm 1)),
      scalarTangentialGrad_mul (νField x) (hνm 0) (hgm 0),
      scalarTangentialGrad_mul (νField x) (hνm 1) (hgm 1),
      scalarTangentialGrad_mul (νField x) (hνm 2) (hgm 2)]
  have hW_symm (a b : Fin 3) : weingartenMap νField x a b = weingartenMap νField x b a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm b) a
  have hH_symm (a b : Fin 3) : ambientHessian φ x a b = ambientHessian φ x b a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (transpose_ambientHessian hφ) b) a
  have hWg_eq_Wh : weingartenMap νField x *ᵥ g x = weingartenMap νField x *ᵥ h x := by
    have hg_decomp : g x = h x + α x • νField x := by
      have hhx := congrFun hh_eq x
      change h x = g x - α x • νField x at hhx
      rw [hhx]; abel
    rw [hg_decomp, mulVec_add, mulVec_smul, weingartenMap_mulVec_normal hν_unit.self_of_nhds,
      smul_zero, add_zero]
  have hgrad_g_entry (a b : Fin 3) : dirVecSurfaceGrad (νField x) g x a b =
      ambientHessian φ x a b -
        (ambientHessian φ x a 0 * νField x 0 + ambientHessian φ x a 1 * νField x 1 +
          ambientHessian φ x a 2 * νField x 2) * νField x b := by
    rw [dirVecSurfaceGrad_def, ← ambientHessian_def, tangentProj_def, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.vecMulVec_apply]
    ring
  have hgrad_α_entry (j : Fin 3) : scalarTangentialGrad (νField x) α x j =
      (νField x 0 * dirVecSurfaceGrad (νField x) g x 0 j +
          νField x 1 * dirVecSurfaceGrad (νField x) g x 1 j +
          νField x 2 * dirVecSurfaceGrad (νField x) g x 2 j) +
        (weingartenMap νField x *ᵥ h x) j := by
    have hW_dot : (weingartenMap νField x *ᵥ h x) j =
        g x 0 * weingartenMap νField x 0 j + g x 1 * weingartenMap νField x 1 j +
          g x 2 * weingartenMap νField x 2 j := by
      rw [← hWg_eq_Wh, mulVec, dotProduct, Fin.sum_univ_three,
        hW_symm j 0, hW_symm j 1, hW_symm j 2]
      ring
    rw [hgrad_α, hW_dot]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← dirVecSurfaceGrad_apply (νField x) g x _ j,
      ← dirVecSurfaceGrad_apply (νField x) νField x _ j, ← weingartenMap_def]
    ring
  change ScalarIntegrabilityCond νField h x
  rw [scalarIntegrabilityCond_def]
  ext j k
  rw [skw2_apply, skw2_apply, hgrad_h]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, hgrad_α_entry, hgrad_g_entry]
  rw [hW_symm j k, hH_symm j k, hH_symm 0 k, hH_symm 1 k, hH_symm 2 k,
    hH_symm 0 j, hH_symm 1 j, hH_symm 2 j]
  ring

/-- Forward vector integrability condition (Eq. 8): for a `C²` vector field `v` and a
differentiable local unit normal field `νField` with symmetric Weingarten map `∇_s ν`, the
surface gradient `H := ∇_s v` satisfies `skw(∇_s H) = skw(H (∇_s ν) ⊗ ν)`. -/
theorem vecIntegrabilityCond_dirVecSurfaceGrad {v νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : ContDiffAt ℝ 2 v x) (hν_diff : DifferentiableAt ℝ νField x)
    (hν_unit : ∀ᶠ y in 𝓝 x, IsUnitNormal (νField y))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    VecIntegrabilityCond νField (fun y ↦ dirVecSurfaceGrad (νField y) v y) x := by
  rw [vecIntegrabilityCond_def]
  ext i j k
  have hvi : ContDiffAt ℝ 2 (fun y ↦ v y i) x := (contDiffAt_pi.mp hv) i
  have hsc := scalarIntegrabilityCond_scalarTangentialGrad hvi hν_diff hν_unit hsymm
  have hsc_jk := congrFun (congrFun hsc j) k
  rw [skw2_apply, skw2_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at hsc_jk
  have hrow_eq : (fun y ↦ dirVecSurfaceGrad (νField y) v y i) =
      fun y ↦ scalarTangentialGrad (νField y) (fun z ↦ v z i) y := by
    funext y j'
    exact dirVecSurfaceGrad_apply (νField y) v y i j'
  have hW_mul (a : Fin 3) :
      (weingartenMap νField x *ᵥ scalarTangentialGrad (νField x) (fun z ↦ v z i) x) a =
        (dirVecSurfaceGrad (νField x) v x * weingartenMap νField x) i a := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, ← dirVecSurfaceGrad_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hW_symm : weingartenMap νField x a m = weingartenMap νField x m a := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm m) a
    rw [hW_symm, mul_comm]
  dsimp only at hsc_jk
  rw [hW_mul j, hW_mul k] at hsc_jk
  rw [skw3_apply, skw3_apply, dirTensorSurfaceGrad_apply, dirTensorSurfaceGrad_apply,
    matTriadRight_apply, matTriadRight_apply, hrow_eq]
  exact hsc_jk

end TensorAndSurfaceOperators

/-! ### 2. Oriented surface moving frames, gliding laws, connectors, and curvatures -/

section MovingFrames

/-- A positively oriented orthonormal surface frame `(e₁, e₂, ν)` in `ℝ³`: `e₁, e₂, ν` are unit
vectors with `e₁ · e₂ = 0` and `ν = e₁ × e₂`. -/
structure IsOrientedSurfaceFrame (e₁ e₂ ν : Fin 3 → ℝ) : Prop where
  unit_e₁ : IsUnitNormal e₁
  unit_e₂ : IsUnitNormal e₂
  unit_ν : IsUnitNormal ν
  orth_e₁_e₂ : dotProduct e₁ e₂ = 0
  cross_e₁_e₂ : crossProduct e₁ e₂ = ν

theorem IsOrientedSurfaceFrame.orth_e₂_e₁ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : dotProduct e₂ e₁ = 0 := by
  rw [dotProduct_comm, h.orth_e₁_e₂]

theorem IsOrientedSurfaceFrame.orth_ν_e₁ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : dotProduct ν e₁ = 0 := by
  rw [← h.cross_e₁_e₂, dotProduct_comm]; exact dot_self_cross e₁ e₂

theorem IsOrientedSurfaceFrame.orth_ν_e₂ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : dotProduct ν e₂ = 0 := by
  rw [← h.cross_e₁_e₂, dotProduct_comm]; exact dot_cross_self e₁ e₂

theorem IsOrientedSurfaceFrame.cross_ν_e₁ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : crossProduct ν e₁ = e₂ := by
  rw [← h.cross_e₁_e₂, cross_cross_eq_smul_sub_smul, h.unit_e₁.dotProduct_self,
    dotProduct_comm e₂ e₁, h.orth_e₁_e₂, one_smul, zero_smul, sub_zero]

theorem IsOrientedSurfaceFrame.cross_e₂_ν {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : crossProduct e₂ ν = e₁ := by
  rw [← h.cross_e₁_e₂, cross_cross_eq_smul_sub_smul', h.orth_e₁_e₂,
    h.unit_e₂.dotProduct_self, zero_smul, one_smul, sub_zero]

theorem IsOrientedSurfaceFrame.tang_e₁ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : IsTangentialVec ν e₁ := h.orth_ν_e₁

theorem IsOrientedSurfaceFrame.tang_e₂ {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) : IsTangentialVec ν e₂ := h.orth_ν_e₂

/-- Constructing an `IsOrientedSurfaceFrame e₁ (ν × e₁) ν` from any orthogonal pair of unit
vectors `e₁` and `ν`. -/
theorem isOrientedSurfaceFrame_of_unit_orth {e₁ ν : Fin 3 → ℝ}
    (he₁ : IsUnitNormal e₁) (hν : IsUnitNormal ν) (horth : dotProduct ν e₁ = 0) :
    IsOrientedSurfaceFrame e₁ (conormal ν e₁) ν where
  unit_e₁ := he₁
  unit_e₂ := isUnitNormal_conormal hν he₁ horth
  unit_ν := hν
  orth_e₁_e₂ := dotProduct_tangent_conormal ν e₁
  cross_e₁_e₂ := by
    rw [conormal_def, cross_cross_eq_smul_sub_smul', horth,
      he₁.dotProduct_self, zero_smul, one_smul, sub_zero]

/-- Expansion of any tangential vector `w` (`ν · w = 0`) in an oriented surface frame
`(e₁, e₂, ν)`. -/
theorem IsOrientedSurfaceFrame.tangential_expansion {e₁ e₂ ν : Fin 3 → ℝ}
    (h : IsOrientedSurfaceFrame e₁ e₂ ν) {w : Fin 3 → ℝ} (hw : IsTangentialVec ν w) :
    w = (dotProduct w e₁) • e₁ + (dotProduct w e₂) • e₂ := by
  have hw' : dotProduct w ν = 0 := by rw [dotProduct_comm]; exact hw
  have hexp := orthonormal_triad_expansion h.unit_ν h.unit_e₁ h.orth_ν_e₁ w
  rw [conormal_def, h.cross_ν_e₁, hw', zero_smul, add_zero] at hexp
  exact hexp

/-- Cartanian gliding laws (Eq. 10) for a differentiable moving frame `(e₁, e₂, ν)` with spin
connector `c` and curvature connectors `(d₁, d₂)` at `x`:
- `∇_s e₁ = e₂ ⊗ c + ν ⊗ d₁`,
- `∇_s e₂ = -e₁ ⊗ c + ν ⊗ d₂`,
- `∇_s ν = -e₁ ⊗ d₁ - e₂ ⊗ d₂`. -/
structure HasGlidingLaws (e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (c d₁ d₂ : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Prop where
  tang_c : IsTangentialVec (νField x) c
  tang_d₁ : IsTangentialVec (νField x) d₁
  tang_d₂ : IsTangentialVec (νField x) d₂
  grad_e₁ : dirVecSurfaceGrad (νField x) e₁ x =
    Matrix.vecMulVec (e₂ x) c + Matrix.vecMulVec (νField x) d₁
  grad_e₂ : dirVecSurfaceGrad (νField x) e₂ x =
    -Matrix.vecMulVec (e₁ x) c + Matrix.vecMulVec (νField x) d₂
  grad_ν : weingartenMap νField x =
    -Matrix.vecMulVec (e₁ x) d₁ - Matrix.vecMulVec (e₂ x) d₂
  diff_e₁ : DifferentiableAt ℝ e₁ x
  diff_e₂ : DifferentiableAt ℝ e₂ x
  diff_ν : DifferentiableAt ℝ νField x

/-- Symmetry of the curvature tensor `∇_s ν` implies the connector identity (Eq. 11):
`d₁ · e₂ = d₂ · e₁`. -/
theorem HasGlidingLaws.connector_symmetry {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    dotProduct d₁ (e₂ x) = dotProduct d₂ (e₁ x) := by
  have h1 : weingartenMap νField x *ᵥ e₁ x =
      -((dotProduct d₁ (e₁ x)) • e₁ x) - (dotProduct d₂ (e₁ x)) • e₂ x := by
    rw [hg.grad_ν, sub_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real]
  have h2 : weingartenMap νField x *ᵥ e₂ x =
      -((dotProduct d₁ (e₂ x)) • e₁ x) - (dotProduct d₂ (e₂ x)) • e₂ x := by
    rw [hg.grad_ν, sub_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real]
  have hdot : dotProduct (e₂ x) (weingartenMap νField x *ᵥ e₁ x) =
      dotProduct (e₁ x) (weingartenMap νField x *ᵥ e₂ x) := by
    calc
      dotProduct (e₂ x) (weingartenMap νField x *ᵥ e₁ x)
          = dotProduct ((weingartenMap νField x)ᵀ *ᵥ e₂ x) (e₁ x) := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct (e₁ x) (weingartenMap νField x *ᵥ e₂ x) := by
            rw [hsymm, dotProduct_comm]
  rw [h1, h2] at hdot
  simp only [dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    hf.orth_e₁_e₂, hf.orth_e₂_e₁, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self] at hdot
  linarith

/-- Mean curvature `H = -(1 / 2) * (d₁ · e₁ + d₂ · e₂)` expressed in terms of the curvature
connectors `(d₁, d₂)` (Eq. 12a: `2H := tr(∇_s ν) = -(d₁ · e₁ + d₂ · e₂)`). -/
@[expose] def meanCurvatureFromConnectors (e₁ e₂ d₁ d₂ : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (dotProduct d₁ e₁ + dotProduct d₂ e₂)

theorem meanCurvatureFromConnectors_def (e₁ e₂ d₁ d₂ : Fin 3 → ℝ) :
    meanCurvatureFromConnectors e₁ e₂ d₁ d₂ =
      -(1 / 2 : ℝ) * (dotProduct d₁ e₁ + dotProduct d₂ e₂) := rfl

/-- `tr(∇_s ν) = 2H = -(d₁ · e₁ + d₂ · e₂)` (Eq. 12a). -/
theorem HasGlidingLaws.trace_weingartenMap {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    (weingartenMap νField x).trace =
      2 * meanCurvatureFromConnectors (e₁ x) (e₂ x) d₁ d₂ := by
  rw [hg.grad_ν, Matrix.trace_sub, trace_neg,
    Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm (e₁ x) d₁,
    dotProduct_comm (e₂ x) d₂, meanCurvatureFromConnectors_def]
  ring

/-- Gaussian curvature `K = (d₁ × d₂) · ν` expressed in terms of the curvature connectors
`(d₁, d₂)` (Eq. 12b). -/
@[expose] def gaussianCurvatureFromConnectors (ν d₁ d₂ : Fin 3 → ℝ) : ℝ :=
  dotProduct (crossProduct d₁ d₂) ν

theorem gaussianCurvatureFromConnectors_def (ν d₁ d₂ : Fin 3 → ℝ) :
    gaussianCurvatureFromConnectors ν d₁ d₂ = dotProduct (crossProduct d₁ d₂) ν := rfl

/-- In an oriented surface frame `(e₁, e₂, ν)` with tangential `d₁, d₂`,
`K = (d₁ × d₂) · ν = (d₁ · e₁)(d₂ · e₂) - (d₁ · e₂)(d₂ · e₁)`. -/
theorem IsOrientedSurfaceFrame.gaussianCurvatureFromConnectors_eq {e₁ e₂ ν d₁ d₂ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν)
    (hd₁ : IsTangentialVec ν d₁) (hd₂ : IsTangentialVec ν d₂) :
    gaussianCurvatureFromConnectors ν d₁ d₂ =
      dotProduct d₁ e₁ * dotProduct d₂ e₂ - dotProduct d₁ e₂ * dotProduct d₂ e₁ := by
  have hd₁_exp := hf.tangential_expansion hd₁
  have hd₂_exp := hf.tangential_expansion hd₂
  have hcross21 : crossProduct e₂ e₁ = -ν := by
    rw [← cross_anticomm e₁ e₂, hf.cross_e₁_e₂]
  rw [gaussianCurvatureFromConnectors_def]
  conv_lhs => rw [hd₁_exp, hd₂_exp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    smul_zero, zero_add, add_zero, hf.cross_e₁_e₂, hcross21, smul_neg]
  simp only [add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    hf.unit_ν.dotProduct_self]
  ring

end MovingFrames

/-! ### 3. Darboux frame, spin vector, and Levi-Civita parallel transport -/

section DarbouxAndParallelTransport

/-- The differentiable Darboux frame `(t, t_perp, ν)` along an arc-length parametrized curve on a
surface satisfies Eqs. (14):
- `t' = κ_g t_⊥ + κ_n ν`,
- `t_⊥' = -κ_g t - τ_g ν`,
- `ν' = -κ_n t + τ_g t_⊥`. -/
structure IsDarbouxFrame (t t_perp ν : ℝ → Fin 3 → ℝ) (κ_g κ_n τ_g : ℝ → ℝ)
    (s : ℝ) : Prop where
  frame : IsOrientedSurfaceFrame (t s) (t_perp s) (ν s)
  deriv_t : deriv t s = κ_g s • t_perp s + κ_n s • ν s
  deriv_t_perp : deriv t_perp s = -κ_g s • t s - τ_g s • ν s
  deriv_ν : deriv ν s = -κ_n s • t s + τ_g s • t_perp s
  diff_t : DifferentiableAt ℝ t s
  diff_t_perp : DifferentiableAt ℝ t_perp s
  diff_ν : DifferentiableAt ℝ ν s

/-- The Darboux spin vector `Ω = -τ_g t - κ_n t_⊥ + κ_g ν` (Eq. 16). -/
@[expose] def darbouxSpin (t t_perp ν : Fin 3 → ℝ) (κ_g κ_n τ_g : ℝ) : Fin 3 → ℝ :=
  -τ_g • t - κ_n • t_perp + κ_g • ν

theorem darbouxSpin_def (t t_perp ν : Fin 3 → ℝ) (κ_g κ_n τ_g : ℝ) :
    darbouxSpin t t_perp ν κ_g κ_n τ_g = -τ_g • t - κ_n • t_perp + κ_g • ν := rfl

/-- Spin representation of the Darboux frame equations (Eq. 15):
`t' = Ω × t`, `t_⊥' = Ω × t_⊥`, `ν' = Ω × ν`. -/
theorem IsDarbouxFrame.spin_equations {t t_perp ν : ℝ → Fin 3 → ℝ} {κ_g κ_n τ_g : ℝ → ℝ} {s : ℝ}
    (hd : IsDarbouxFrame t t_perp ν κ_g κ_n τ_g s) :
    let Ω := darbouxSpin (t s) (t_perp s) (ν s) (κ_g s) (κ_n s) (τ_g s)
    deriv t s = crossProduct Ω (t s) ∧
      deriv t_perp s = crossProduct Ω (t_perp s) ∧
      deriv ν s = crossProduct Ω (ν s) := by
  intro Ω
  have hf := hd.frame
  have hc_tp_t : crossProduct (t_perp s) (t s) = -ν s := by
    rw [← cross_anticomm (t s) (t_perp s), hf.cross_e₁_e₂]
  have hc_t_nu : crossProduct (t s) (ν s) = -t_perp s := by
    rw [← cross_anticomm (ν s) (t s), hf.cross_ν_e₁]
  have hc_nu_tp : crossProduct (ν s) (t_perp s) = -t s := by
    rw [← cross_anticomm (t_perp s) (ν s), hf.cross_e₂_ν]
  have h1 : crossProduct Ω (t s) = κ_g s • t_perp s + κ_n s • ν s := by
    simp only [Ω, darbouxSpin_def, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_sub,
      hc_tp_t, hf.cross_ν_e₁]
    module
  have h2 : crossProduct Ω (t_perp s) = -κ_g s • t s - τ_g s • ν s := by
    simp only [Ω, darbouxSpin_def, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero, sub_zero,
      hf.cross_e₁_e₂, hc_nu_tp]
    module
  have h3 : crossProduct Ω (ν s) = -κ_n s • t s + τ_g s • t_perp s := by
    simp only [Ω, darbouxSpin_def, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero, add_zero,
      hc_t_nu, hf.cross_e₂_ν]
    module
  exact ⟨hd.deriv_t.trans h1.symm, hd.deriv_t_perp.trans h2.symm, hd.deriv_ν.trans h3.symm⟩

/-- Under the gliding laws `(c, d₁, d₂)` of an oriented frame `(t, t_perp, νField)` at `x`,
`(∇_s t) t = (c · t) t_perp + (d₁ · t) ν` and
`(∇_s t_perp) t_perp = -(c · t_perp) t + (d₂ · t_perp) ν` (Eqs. 17a–17b). -/
theorem HasGlidingLaws.dirVecSurfaceGrad_mulVec_self
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hg : HasGlidingLaws t t_perp νField c d₁ d₂ x) :
    dirVecSurfaceGrad (νField x) t x *ᵥ t x =
        dotProduct c (t x) • t_perp x + dotProduct d₁ (t x) • νField x ∧
      dirVecSurfaceGrad (νField x) t_perp x *ᵥ t_perp x =
        -(dotProduct c (t_perp x)) • t x + dotProduct d₂ (t_perp x) • νField x := by
  refine ⟨?_, ?_⟩
  · rw [hg.grad_e₁, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real]
  · rw [hg.grad_e₂, add_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
      neg_smul]

/-- Representation of moving-frame connectors `(c, d₁, d₂)` of `(t, t_perp, νField)` at
`x = γ s = γ_perp s_perp` in terms of Darboux invariants along intersecting field curves `γ`
(tangent `t`) and `γ_perp` (tangent `t_perp`) (Eqs. 18a–c and Eq. 19). -/
theorem HasGlidingLaws.connectors_eq_darboux_of_orth_frames
    {t t_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    {γ γ_perp : ℝ → (Fin 3 → ℝ)} {s s_perp : ℝ}
    {κ_g κ_n τ_g κ_g_perp κ_n_perp τ_g_perp : ℝ → ℝ}
    (hf : IsOrientedSurfaceFrame (t x) (t_perp x) (νField x))
    (hg : HasGlidingLaws t t_perp νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (ht : DifferentiableAt ℝ t x) (htp : DifferentiableAt ℝ t_perp x)
    (hν : DifferentiableAt ℝ νField x)
    (hγ : DifferentiableAt ℝ γ s) (hγp : DifferentiableAt ℝ γ_perp s_perp)
    (hγ_x : γ s = x) (hγp_x : γ_perp s_perp = x)
    (hγ_tan : deriv γ s = t x) (hγp_tan : deriv γ_perp s_perp = t_perp x)
    (hd : IsDarbouxFrame (t ∘ γ) (t_perp ∘ γ) (νField ∘ γ) κ_g κ_n τ_g s)
    (hd_perp : IsDarbouxFrame (t_perp ∘ γ_perp) (fun r ↦ -(t (γ_perp r)))
      (νField ∘ γ_perp) κ_g_perp κ_n_perp τ_g_perp s_perp) :
    c = κ_g s • t x + κ_g_perp s_perp • t_perp x ∧
      d₁ = κ_n s • t x + τ_g_perp s_perp • t_perp x ∧
      d₂ = -τ_g s • t x + κ_n_perp s_perp • t_perp x ∧
      τ_g s + τ_g_perp s_perp = 0 := by
  subst hγ_x
  have hγ_tang : IsTangentialVec (νField (γ s)) (deriv γ s) := by
    rw [hγ_tan]; exact hf.tang_e₁
  have hγp_tang : IsTangentialVec (νField (γ_perp s_perp)) (deriv γ_perp s_perp) := by
    rw [hγp_x, hγp_tan]; exact hf.tang_e₂
  have hdt := deriv_comp_surfaceVec ht hγ hγ_tang
  rw [hγ_tan, hg.dirVecSurfaceGrad_mulVec_self.1, hd.deriv_t] at hdt
  have htp' : DifferentiableAt ℝ t_perp (γ_perp s_perp) := by rwa [hγp_x]
  have hν' : DifferentiableAt ℝ νField (γ_perp s_perp) := by rwa [hγp_x]
  have hdtp := deriv_comp_surfaceVec htp' hγp hγp_tang
  rw [hγp_x, hγp_tan, hg.dirVecSurfaceGrad_mulVec_self.2, hd_perp.deriv_t] at hdtp
  have hdν := deriv_comp_surfaceVec hν hγ hγ_tang
  rw [hγ_tan, ← weingartenMap_def, hg.grad_ν, sub_mulVec, neg_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hd.deriv_ν] at hdν
  have hdνp := deriv_comp_surfaceVec hν' hγp hγp_tang
  rw [hγp_x, hγp_tan, ← weingartenMap_def, hg.grad_ν, sub_mulVec, neg_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, hd_perp.deriv_ν] at hdνp
  have hct : dotProduct c (t (γ s)) = κ_g s := by
    have h := congrArg (dotProduct · (t_perp (γ s))) hdt
    simp only [Function.comp_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hf.unit_e₂.dotProduct_self, hf.orth_ν_e₂, mul_one, mul_zero, add_zero] at h
    exact h.symm
  have hd1t : dotProduct d₁ (t (γ s)) = κ_n s := by
    have h := congrArg (dotProduct · (νField (γ s))) hdt
    simp only [Function.comp_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (t_perp (γ s)) (νField (γ s)), hf.orth_ν_e₂,
      hf.unit_ν.dotProduct_self, mul_zero, mul_one, zero_add] at h
    exact h.symm
  have hctp : dotProduct c (t_perp (γ s)) = κ_g_perp s_perp := by
    have h := congrArg (dotProduct · (t (γ s))) hdtp
    simp only [Function.comp_apply, hγp_x, add_dotProduct, smul_dotProduct, neg_dotProduct,
      smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.orth_ν_e₁, mul_one, mul_zero, add_zero] at h
    linarith
  have hd2tp : dotProduct d₂ (t_perp (γ s)) = κ_n_perp s_perp := by
    have h := congrArg (dotProduct · (νField (γ s))) hdtp
    simp only [Function.comp_apply, hγp_x, add_dotProduct, smul_dotProduct, neg_dotProduct,
      smul_eq_mul, dotProduct_comm (t (γ s)) (νField (γ s)), hf.orth_ν_e₁,
      hf.unit_ν.dotProduct_self, mul_zero, neg_zero, mul_one, zero_add] at h
    exact h.symm
  have hd2t : dotProduct d₂ (t (γ s)) = -τ_g s := by
    have h := congrArg (dotProduct · (t_perp (γ s))) hdν
    simp only [Function.comp_apply, sub_dotProduct, add_dotProduct, neg_dotProduct,
      smul_dotProduct, smul_eq_mul, hf.orth_e₁_e₂, hf.unit_e₂.dotProduct_self,
      mul_zero, neg_zero, zero_sub, mul_one] at h
    linarith
  have hd1tp : dotProduct d₁ (t_perp (γ s)) = τ_g_perp s_perp := by
    have h := congrArg (dotProduct · (t (γ s))) hdνp
    simp only [Function.comp_apply, hγp_x, add_dotProduct, sub_dotProduct, neg_dotProduct,
      smul_dotProduct, smul_eq_mul, hf.orth_e₂_e₁, hf.unit_e₁.dotProduct_self,
      mul_zero, mul_one] at h
    linarith
  have hc_eq : c = κ_g s • t (γ s) + κ_g_perp s_perp • t_perp (γ s) := by
    calc c = dotProduct c (t (γ s)) • t (γ s) + dotProduct c (t_perp (γ s)) • t_perp (γ s) :=
          hf.tangential_expansion hg.tang_c
      _ = κ_g s • t (γ s) + κ_g_perp s_perp • t_perp (γ s) := by rw [hct, hctp]
  have hd1_eq : d₁ = κ_n s • t (γ s) + τ_g_perp s_perp • t_perp (γ s) := by
    calc d₁ = dotProduct d₁ (t (γ s)) • t (γ s) + dotProduct d₁ (t_perp (γ s)) • t_perp (γ s) :=
          hf.tangential_expansion hg.tang_d₁
      _ = κ_n s • t (γ s) + τ_g_perp s_perp • t_perp (γ s) := by rw [hd1t, hd1tp]
  have hd2_eq : d₂ = -τ_g s • t (γ s) + κ_n_perp s_perp • t_perp (γ s) := by
    calc d₂ = dotProduct d₂ (t (γ s)) • t (γ s) + dotProduct d₂ (t_perp (γ s)) • t_perp (γ s) :=
          hf.tangential_expansion hg.tang_d₂
      _ = -τ_g s • t (γ s) + κ_n_perp s_perp • t_perp (γ s) := by rw [hd2t, hd2tp]
  have hsym := hg.connector_symmetry hf hsymm
  rw [hd1tp, hd2t] at hsym
  exact ⟨hc_eq, hd1_eq, hd2_eq, by linarith⟩

/-- Geodesic torsion symmetry for orthogonal surface congruences (Eq. 19): `τ_g + τ_g^⊥ = 0`. -/
theorem geodesicTorsion_add_perp_eq_zero {t t_perp ν : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame t t_perp ν) {κ_n τ_g κ_n_perp τ_g_perp : ℝ}
    (hconn : dotProduct (κ_n • t + τ_g_perp • t_perp) t_perp =
      dotProduct (-τ_g • t + κ_n_perp • t_perp) t) :
    τ_g + τ_g_perp = 0 := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
    hf.orth_e₁_e₂, hf.orth_e₂_e₁, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self] at hconn
  linarith

/-- Levi-Civita parallel transport of a differentiable tangential unit vector field `n(s)` along a
surface curve (Eq. 20): `n` is differentiable at `s` and `n'(s)` has zero tangential component
(equivalently `n'(s)` is parallel to `ν(s)`). -/
@[expose] def IsParallelTransported (n ν : ℝ → Fin 3 → ℝ) (s : ℝ) : Prop :=
  DifferentiableAt ℝ n s ∧ tangentProj (ν s) *ᵥ deriv n s = 0

theorem isParallelTransported_def (n ν : ℝ → Fin 3 → ℝ) (s : ℝ) :
    IsParallelTransported n ν s ↔
      DifferentiableAt ℝ n s ∧ tangentProj (ν s) *ᵥ deriv n s = 0 := Iff.rfl

/-- Equivalence between `IsParallelTransported n ν s` and existence of a tangential spin vector
`Ω_∥ · ν(s) = 0` such that `n'(s) = Ω_∥ × n(s)` (Eq. 20), whenever `n` is differentiable at `s`
and `n'(s) · n(s) = 0`. -/
theorem isParallelTransported_iff_exists_tangential_spin {n ν : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hn : IsUnitNormal (n s)) (hν : IsUnitNormal (ν s)) (horth : dotProduct (ν s) (n s) = 0)
    (hn_diff : DifferentiableAt ℝ n s) (hdn : dotProduct (n s) (deriv n s) = 0) :
    IsParallelTransported n ν s ↔
      ∃ Ω_par : Fin 3 → ℝ, IsTangentialVec (ν s) Ω_par ∧ deriv n s = crossProduct Ω_par (n s) := by
  have hf := isOrientedSurfaceFrame_of_unit_orth hn hν horth
  constructor
  · rintro ⟨_, hpar⟩
    refine ⟨crossProduct (n s) (deriv n s), ?_, ?_⟩
    · have hsum := tangentProj_mulVec_add_normalProj_mulVec (ν s) (deriv n s)
      rw [hpar, zero_add, normalProj_mulVec] at hsum
      rw [isTangentialVec_def]
      calc dotProduct (ν s) (crossProduct (n s) (deriv n s))
          = dotProduct (ν s) (crossProduct (n s) (dotProduct (ν s) (deriv n s) • ν s)) := by
              conv_lhs => rw [← hsum]
        _ = dotProduct (ν s) (dotProduct (ν s) (deriv n s) • crossProduct (n s) (ν s)) := by
              rw [map_smul]
        _ = dotProduct (ν s) (deriv n s) * dotProduct (ν s) (crossProduct (n s) (ν s)) := by
              rw [dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [dotProduct_comm (ν s), dot_cross_self, mul_zero]
    · rw [cross_cross_eq_smul_sub_smul, hn.dotProduct_self, dotProduct_comm (deriv n s) (n s),
        hdn, one_smul, zero_smul, sub_zero]
  · rintro ⟨Ω_par, hΩ_tang, hderiv⟩
    have hΩ_exp := hf.tangential_expansion hΩ_tang
    have hcross_eq : crossProduct Ω_par (n s) =
        -(dotProduct Ω_par (conormal (ν s) (n s))) • ν s := by
      have h21 : crossProduct (conormal (ν s) (n s)) (n s) = -(ν s) := by
        rw [← cross_anticomm (n s) (conormal (ν s) (n s)), hf.cross_e₁_e₂]
      conv_lhs => rw [hΩ_exp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
        smul_zero, zero_add, h21, smul_neg, neg_smul]
    rw [isParallelTransported_def, hderiv, hcross_eq, mulVec_smul,
      tangentProj_mulVec_self hν, smul_zero]
    exact ⟨hn_diff, rfl⟩

/-- A tangential unit vector field `n(s) = cos γ(s) t(s) + sin γ(s) t_⊥(s)` along a curve with
Darboux frame `(t, t_⊥, ν)` (Eq. 21). -/
@[expose] def angleFrameVec (t t_perp : ℝ → Fin 3 → ℝ) (γ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  Real.cos (γ s) • t s + Real.sin (γ s) • t_perp s

/-- Derivative of `n(s) = cos γ(s) t(s) + sin γ(s) t_⊥(s)` along a Darboux frame (Eq. 22):
`n' = (γ' + κ_g) n_⊥ + (κ_n cos γ - τ_g sin γ) ν`, where `n_⊥ = -sin γ t + cos γ t_⊥`. -/
theorem deriv_angleFrameVec {t t_perp ν : ℝ → Fin 3 → ℝ} {κ_g κ_n τ_g γ : ℝ → ℝ} {s : ℝ}
    (ht : DifferentiableAt ℝ t s) (htp : DifferentiableAt ℝ t_perp s)
    (hγ : DifferentiableAt ℝ γ s) (hd : IsDarbouxFrame t t_perp ν κ_g κ_n τ_g s) :
    deriv (angleFrameVec t t_perp γ) s =
      (deriv γ s + κ_g s) • (-Real.sin (γ s) • t s + Real.cos (γ s) • t_perp s) +
        (κ_n s * Real.cos (γ s) - τ_g s * Real.sin (γ s)) • ν s := by
  have hcos : HasDerivAt (fun r ↦ Real.cos (γ r)) (-Real.sin (γ s) * deriv γ s) s :=
    hγ.hasDerivAt.cos
  have hsin : HasDerivAt (fun r ↦ Real.sin (γ r)) (Real.cos (γ s) * deriv γ s) s :=
    hγ.hasDerivAt.sin
  have h1 : HasDerivAt (fun r ↦ Real.cos (γ r) • t r)
      (Real.cos (γ s) • deriv t s + (-Real.sin (γ s) * deriv γ s) • t s) s :=
    hcos.smul ht.hasDerivAt
  have h2 : HasDerivAt (fun r ↦ Real.sin (γ r) • t_perp r)
      (Real.sin (γ s) • deriv t_perp s + (Real.cos (γ s) * deriv γ s) • t_perp s) s :=
    hsin.smul htp.hasDerivAt
  have hsum : deriv (fun r ↦ Real.cos (γ r) • t r + Real.sin (γ r) • t_perp r) s =
      (Real.cos (γ s) • deriv t s + (-Real.sin (γ s) * deriv γ s) • t s) +
        (Real.sin (γ s) • deriv t_perp s + (Real.cos (γ s) * deriv γ s) • t_perp s) :=
    (h1.add h2).deriv
  change deriv (fun r ↦ Real.cos (γ r) • t r + Real.sin (γ r) • t_perp r) s = _
  rw [hsum, hd.deriv_t, hd.deriv_t_perp]
  module

/-- Parallel transport criterion (Eq. 23): `n(s) = cos γ(s) t(s) + sin γ(s) t_⊥(s)` is parallel
transported along the curve if and only if `γ'(s) + κ_g(s) = 0`. -/
theorem parallelTransport_iff_deriv_angle_add_geodesicCurvature
    {t t_perp ν : ℝ → Fin 3 → ℝ} {κ_g κ_n τ_g γ : ℝ → ℝ} {s : ℝ}
    (ht : DifferentiableAt ℝ t s) (htp : DifferentiableAt ℝ t_perp s)
    (hγ : DifferentiableAt ℝ γ s) (hd : IsDarbouxFrame t t_perp ν κ_g κ_n τ_g s) :
    IsParallelTransported (angleFrameVec t t_perp γ) ν s ↔ deriv γ s + κ_g s = 0 := by
  have hf := hd.frame
  have hdiff_angle : DifferentiableAt ℝ (angleFrameVec t t_perp γ) s :=
    ((hγ.hasDerivAt.cos.smul ht.hasDerivAt).add
      (hγ.hasDerivAt.sin.smul htp.hasDerivAt)).differentiableAt
  let n_perp := -Real.sin (γ s) • t s + Real.cos (γ s) • t_perp s
  have hn_perp_tang : IsTangentialVec (ν s) n_perp := by
    simp only [n_perp, isTangentialVec_def, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hf.orth_ν_e₁, hf.orth_ν_e₂, mul_zero, add_zero]
  have hn_perp_unit : IsUnitNormal n_perp := by
    simp only [n_perp, isUnitNormal_def, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    nlinarith [Real.sin_sq_add_cos_sq (γ s)]
  rw [isParallelTransported_def, deriv_angleFrameVec ht htp hγ hd, mulVec_add, mulVec_smul,
    mulVec_smul, tangentProj_mulVec_eq_self hn_perp_tang,
    tangentProj_mulVec_self hf.unit_ν, smul_zero, add_zero, smul_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.resolve_right hn_perp_unit.ne_zero,
    fun h ↦ ⟨hdiff_angle, Or.inl h⟩⟩

/-- Along a geodesic (`κ_g(s) = 0`), parallel transport holds if and only if `γ'(s) = 0`. -/
theorem parallelTransport_geodesic_iff_deriv_angle_eq_zero
    {t t_perp ν : ℝ → Fin 3 → ℝ} {κ_g κ_n τ_g γ : ℝ → ℝ} {s : ℝ}
    (ht : DifferentiableAt ℝ t s) (htp : DifferentiableAt ℝ t_perp s)
    (hγ : DifferentiableAt ℝ γ s) (hd : IsDarbouxFrame t t_perp ν κ_g κ_n τ_g s)
    (hgeo : κ_g s = 0) :
    IsParallelTransported (angleFrameVec t t_perp γ) ν s ↔ deriv γ s = 0 := by
  rw [parallelTransport_iff_deriv_angle_add_geodesicCurvature ht htp hγ hd, hgeo, add_zero]

/-- Isothermal coordinate parametrization `r : ℝ × ℝ → Fin 3 → ℝ` at `(u, v)` (Eq. 24):
`r_u · r_v = 0` and `‖r_u‖ = ‖r_v‖ > 0`. -/
structure IsIsothermalChart (r : ℝ → ℝ → Fin 3 → ℝ) (u v : ℝ) : Prop where
  orth : dotProduct (deriv (fun s ↦ r s v) u) (deriv (fun t ↦ r u t) v) = 0
  equal_norm :
    dotProduct (deriv (fun s ↦ r s v) u) (deriv (fun s ↦ r s v) u) =
      dotProduct (deriv (fun t ↦ r u t) v) (deriv (fun t ↦ r u t) v)
  nondeg : deriv (fun s ↦ r s v) u ≠ 0

end DarbouxAndParallelTransport

end Papers.arxiv_2505_06037
