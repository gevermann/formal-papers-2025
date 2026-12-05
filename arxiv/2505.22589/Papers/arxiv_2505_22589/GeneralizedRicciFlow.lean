module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Generalized Ricci Flow and Buscher T-Duality in Coordinate Charts

This module formalizes the target-space differential geometry and one-loop renormalization group
(generalized Ricci flow) equations for two-dimensional nonlinear sigma models from Section 2 and
Section 3 of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma
models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Coordinate-chart calculus over real and complex scalars**: partial derivatives `coordDeriv`,
   Levi-Civita Christoffel symbols `christoffel`, Riemann curvature `riemannTensor`, Ricci tensor
   `ricciTensorCoord`, covector covariant derivative `covDerivCovector`, dilaton Hessian
   `hessianCoord`, and Kalb-Ramond flux tensors `hForm`, `hUpper1`, `hUpper2`, `divH`, and
   `hSquared` over a normed `ℝ`-algebra field `𝕜` (covering `ℝ` and complexified `ℂ` backgrounds).
2. **Generalized Ricci flow and closed-$B$ gradient-dilaton reduction**:
   `SolvesGeneralizedRicciFlow`, `SolvesGeneralizedRicciFlowOn`, `SolvesGeneralizedRicciFlowAt`,
   and `closed_B_gradient_dilaton_iff`.
3. **Diagonal and block-diagonal curvature formulas**: closed-form simplifications for
   `christoffel`, `covDerivCovector`, and `ricciTensorCoord` (`block_diagonal_christoffel_ricci`).
4. **Buscher T-duality**: `buscherTDuality` along an isometric direction and its algebraic
   involution `buscherTDuality_involution`.
5. **Manifold Levi-Civita compatibility**: identification of `christoffel` and `ricciTensorCoord`
   on smooth real manifold charts with `TauCeti.Manifold.christoffelSymbol` and
   `CovariantDerivative.ricciTensor` (using `LinearMap.BilinForm.sum_apply_dualBasis_eq_trace`
   and Bianchi symmetry).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Bundle Filter Matrix Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Coordinate Partial Derivatives -/

section CoordDeriv

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Partial derivative $\partial_i f(x)$ along the $i$-th real target-space coordinate. -/
def coordDeriv (i : Fin n) (f : (Fin n → ℝ) → 𝕜) (x : Fin n → ℝ) : 𝕜 :=
  deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i)

theorem coordDeriv_def (i : Fin n) (f : (Fin n → ℝ) → 𝕜) :
    coordDeriv i f = fun x ↦ deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := by rfl

theorem coordDeriv_apply (i : Fin n) (f : (Fin n → ℝ) → 𝕜) (x : Fin n → ℝ) :
    coordDeriv i f x = deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := by rfl

@[simp]
theorem coordDeriv_const (i : Fin n) (c : 𝕜) (x : Fin n → ℝ) :
    coordDeriv i (fun _ ↦ c) x = 0 := by simp [coordDeriv_apply]

theorem coordDeriv_of_indep (i : Fin n) (f : (Fin n → ℝ) → 𝕜) (x : Fin n → ℝ)
    (h : ∀ s, f (Function.update x i s) = f x) : coordDeriv i f x = 0 := by
  simp [coordDeriv_apply, h]

@[simp]
theorem coordDeriv_eval_same (i : Fin n) (g : ℝ → 𝕜) (x : Fin n → ℝ) :
    coordDeriv i (fun y ↦ g (y i)) x = deriv g (x i) := by simp [coordDeriv_apply]

theorem coordDeriv_eval_ne {i j : Fin n} (hij : j ≠ i) (g : ℝ → 𝕜) (x : Fin n → ℝ) :
    coordDeriv i (fun y ↦ g (y j)) x = 0 := by simp [coordDeriv_apply, Function.update_of_ne hij]

theorem coordDeriv_add (i : Fin n) {f g : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (Function.update x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s ↦ g (Function.update x i s)) (x i)) :
    coordDeriv i (fun y ↦ f y + g y) x = coordDeriv i f x + coordDeriv i g x :=
  deriv_add hf hg

theorem coordDeriv_sub (i : Fin n) {f g : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (Function.update x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s ↦ g (Function.update x i s)) (x i)) :
    coordDeriv i (fun y ↦ f y - g y) x = coordDeriv i f x - coordDeriv i g x :=
  deriv_sub hf hg

theorem coordDeriv_const_mul (i : Fin n) (c : 𝕜) (f : (Fin n → ℝ) → 𝕜) (x : Fin n → ℝ) :
    coordDeriv i (fun y ↦ c * f y) x = c * coordDeriv i f x :=
  deriv_const_mul_field c

theorem coordDeriv_mul (i : Fin n) {f g : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (Function.update x i s)) (x i))
    (hg : DifferentiableAt ℝ (fun s ↦ g (Function.update x i s)) (x i)) :
    coordDeriv i (fun y ↦ f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  simpa [coordDeriv_apply, Function.update_self] using deriv_fun_mul hf hg

theorem hasDerivAt_update (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
  have hfun : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ x + (s - x i) • Pi.single i (1 : ℝ) := by
    ext s j; by_cases hj : j = i <;> simp [hj]
  have hd := (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ))).const_add x
  rw [one_smul] at hd
  rw [hfun]; exact hd

theorem coordDeriv_congr_nhds (i : Fin n) {f₁ f₂ : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) : coordDeriv i f₁ x = coordDeriv i f₂ x := by
  have ht : Tendsto (fun s : ℝ ↦ Function.update x i s) (𝓝 (x i)) (𝓝 x) := by
    simpa [Function.update_eq_self] using (hasDerivAt_update x i).continuousAt.tendsto
  rw [coordDeriv_apply, coordDeriv_apply]
  exact (h.comp_tendsto ht).deriv_eq

theorem coordDeriv_eq_fderiv {f : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    coordDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := hx.symm ▸ hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i)).deriv

theorem coordDeriv_comm_of_contDiffAt {f : (Fin n → ℝ) → 𝕜} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (mu nu : Fin n) :
    coordDeriv mu (coordDeriv nu f) x = coordDeriv nu (coordDeriv mu f) x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [coordDeriv_congr_nhds mu (hev.mono fun _ hy ↦ coordDeriv_eq_fderiv hy nu),
    coordDeriv_congr_nhds nu (hev.mono fun _ hy ↦ coordDeriv_eq_fderiv hy mu),
    coordDeriv_eq_fderiv (hdf.clm_apply (differentiableAt_const _)) mu,
    coordDeriv_eq_fderiv (hdf.clm_apply (differentiableAt_const _)) nu]
  have hclm_nu := ((ContinuousLinearMap.apply ℝ 𝕜 (Pi.single nu (1 : ℝ))).hasFDerivAt.comp x
    hdf.hasFDerivAt).fderiv
  have hclm_mu := ((ContinuousLinearMap.apply ℝ 𝕜 (Pi.single mu (1 : ℝ))).hasFDerivAt.comp x
    hdf.hasFDerivAt).fderiv
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hclm_nu hclm_mu
  rw [hclm_nu, hclm_mu]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (Pi.single mu 1) (Pi.single nu 1)

end CoordDeriv

/-! ### 2. Coordinate Connection, Curvature, Covariant Derivatives, and Kalb-Ramond Flux -/

section GeometryAndFlux

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Levi-Civita Christoffel symbols $\Gamma^\lambda_{\mu\nu}$ of a coordinate metric `G`. -/
def christoffel (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) : 𝕜 :=
  (1 / 2 : 𝕜) * ∑ rho, (G t x)⁻¹ lam rho *
    (coordDeriv mu (fun y ↦ G t y rho nu) x + coordDeriv nu (fun y ↦ G t y rho mu) x -
      coordDeriv rho (fun y ↦ G t y mu nu) x)

theorem christoffel_def (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    christoffel G = fun t x lam mu nu ↦ (1 / 2 : 𝕜) * ∑ rho, (G t x)⁻¹ lam rho *
      (coordDeriv mu (fun y ↦ G t y rho nu) x + coordDeriv nu (fun y ↦ G t y rho mu) x -
        coordDeriv rho (fun y ↦ G t y mu nu) x) := by rfl

theorem christoffel_apply (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    christoffel G t x lam mu nu = (1 / 2 : 𝕜) * ∑ rho, (G t x)⁻¹ lam rho *
      (coordDeriv mu (fun y ↦ G t y rho nu) x + coordDeriv nu (fun y ↦ G t y rho mu) x -
        coordDeriv rho (fun y ↦ G t y mu nu) x) := by rfl

theorem christoffel_symm {G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {t : ℝ} {x : Fin n → ℝ} (hG : ∀ᶠ y in 𝓝 x, (G t y).IsSymm) (lam mu nu : Fin n) :
    christoffel G t x lam mu nu = christoffel G t x lam nu mu := by
  simp only [christoffel_apply]; congr 1
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  rw [coordDeriv_congr_nhds rho (hG.mono fun y hy ↦ hy.apply nu mu)]; ring

/-- Riemann curvature tensor $R^\rho_{\ \sigma\mu\nu}$ of a coordinate metric `G`. -/
def riemannTensor (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (rho sigma mu nu : Fin n) : 𝕜 :=
  coordDeriv mu (fun y ↦ christoffel G t y rho nu sigma) x -
    coordDeriv nu (fun y ↦ christoffel G t y rho mu sigma) x +
    ∑ lam, (christoffel G t x rho mu lam * christoffel G t x lam nu sigma -
      christoffel G t x rho nu lam * christoffel G t x lam mu sigma)

theorem riemannTensor_def (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    riemannTensor G = fun t x rho sigma mu nu ↦
      coordDeriv mu (fun y ↦ christoffel G t y rho nu sigma) x -
        coordDeriv nu (fun y ↦ christoffel G t y rho mu sigma) x +
        ∑ lam, (christoffel G t x rho mu lam * christoffel G t x lam nu sigma -
          christoffel G t x rho nu lam * christoffel G t x lam mu sigma) := by rfl

theorem riemannTensor_apply (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (rho sigma mu nu : Fin n) :
    riemannTensor G t x rho sigma mu nu =
      coordDeriv mu (fun y ↦ christoffel G t y rho nu sigma) x -
        coordDeriv nu (fun y ↦ christoffel G t y rho mu sigma) x +
        ∑ lam, (christoffel G t x rho mu lam * christoffel G t x lam nu sigma -
          christoffel G t x rho nu lam * christoffel G t x lam mu sigma) := by rfl

theorem riemannTensor_antisymm (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (rho sigma mu nu : Fin n) :
    riemannTensor G t x rho sigma mu nu = -riemannTensor G t x rho sigma nu mu := by
  simp only [riemannTensor_apply]
  have hsum : (∑ lam, (christoffel G t x rho mu lam * christoffel G t x lam nu sigma -
        christoffel G t x rho nu lam * christoffel G t x lam mu sigma)) =
      -(∑ lam, (christoffel G t x rho nu lam * christoffel G t x lam mu sigma -
        christoffel G t x rho mu lam * christoffel G t x lam nu sigma)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

@[simp]
theorem riemannTensor_self (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (rho sigma mu : Fin n) :
    riemannTensor G t x rho sigma mu mu = 0 := by simp [riemannTensor_apply]

/-- Coordinate Ricci tensor $R_{\mu\nu} = \sum_\rho R^\rho_{\ \mu\rho\nu}$. -/
def ricciTensorCoord (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) : 𝕜 :=
  ∑ rho, riemannTensor G t x rho mu rho nu

theorem ricciTensorCoord_def (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    ricciTensorCoord G = fun t x mu nu ↦ ∑ rho, riemannTensor G t x rho mu rho nu := by rfl

theorem ricciTensorCoord_apply (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    ricciTensorCoord G t x mu nu = ∑ rho, riemannTensor G t x rho mu rho nu := by rfl

/-- Covariant derivative $\nabla_\mu V_\nu = \partial_\mu V_\nu - \Gamma^\lambda_{\mu\nu} V_\lambda$
of a covector field `V`. -/
def covDerivCovector (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) : 𝕜 :=
  coordDeriv mu (fun y ↦ V t y nu) x - ∑ lam, christoffel G t x lam mu nu * V t x lam

theorem covDerivCovector_def (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) :
    covDerivCovector G V = fun t x mu nu ↦
      coordDeriv mu (fun y ↦ V t y nu) x - ∑ lam, christoffel G t x lam mu nu * V t x lam := by rfl

theorem covDerivCovector_apply (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    covDerivCovector G V t x mu nu =
      coordDeriv mu (fun y ↦ V t y nu) x - ∑ lam, christoffel G t x lam mu nu * V t x lam := by rfl

@[simp]
theorem covDerivCovector_zero (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    covDerivCovector G 0 t x mu nu = 0 := by simp [covDerivCovector_apply]

theorem covDerivCovector_sub_symm {G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    (omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) {t : ℝ} {x : Fin n → ℝ}
    (hG : ∀ᶠ y in 𝓝 x, (G t y).IsSymm) (mu nu : Fin n) :
    covDerivCovector G omega t x mu nu - covDerivCovector G omega t x nu mu =
      coordDeriv mu (fun y ↦ omega t y nu) x - coordDeriv nu (fun y ↦ omega t y mu) x := by
  simp only [covDerivCovector_apply]
  have hsum : (∑ lam, christoffel G t x lam mu nu * omega t x lam) =
      ∑ lam, christoffel G t x lam nu mu * omega t x lam :=
    Finset.sum_congr rfl fun lam _ ↦ by rw [christoffel_symm hG lam mu nu]
  rw [hsum]; ring

/-- Coordinate Hessian $\nabla_\mu \nabla_\nu \Phi$ of a scalar dilaton field `Φ`. -/
def hessianCoord (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (Φ : ℝ → (Fin n → ℝ) → 𝕜) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) : 𝕜 :=
  covDerivCovector G (fun t' y k ↦ coordDeriv k (Φ t') y) t x mu nu

theorem hessianCoord_def (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (Φ : ℝ → (Fin n → ℝ) → 𝕜) :
    hessianCoord G Φ = fun t x mu nu ↦
      covDerivCovector G (fun t' y k ↦ coordDeriv k (Φ t') y) t x mu nu := by rfl

theorem hessianCoord_apply (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (Φ : ℝ → (Fin n → ℝ) → 𝕜) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    hessianCoord G Φ t x mu nu = coordDeriv mu (coordDeriv nu (Φ t)) x -
      ∑ lam, christoffel G t x lam mu nu * coordDeriv lam (Φ t) x := by rfl

theorem hessianCoord_symm {G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {Φ : ℝ → (Fin n → ℝ) → 𝕜} {t : ℝ} {x : Fin n → ℝ}
    (hG : ∀ᶠ y in 𝓝 x, (G t y).IsSymm) (hΦ : ContDiffAt ℝ 2 (Φ t) x) (mu nu : Fin n) :
    hessianCoord G Φ t x mu nu = hessianCoord G Φ t x nu mu := by
  simp only [hessianCoord_apply, coordDeriv_comm_of_contDiffAt hΦ mu nu]; congr 1
  exact Finset.sum_congr rfl fun lam _ ↦ by rw [christoffel_symm hG lam mu nu]

/-- Kalb-Ramond magnetic flux 3-form
$H_{\lambda\mu\nu} = \partial_\lambda B_{\mu\nu} + \partial_\mu B_{\nu\lambda}
  + \partial_\nu B_{\lambda\mu}$. -/
def hForm (B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) : 𝕜 :=
  coordDeriv lam (fun y ↦ B t y mu nu) x + coordDeriv mu (fun y ↦ B t y nu lam) x +
    coordDeriv nu (fun y ↦ B t y lam mu) x

theorem hForm_def (B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    hForm B = fun t x lam mu nu ↦
      coordDeriv lam (fun y ↦ B t y mu nu) x + coordDeriv mu (fun y ↦ B t y nu lam) x +
        coordDeriv nu (fun y ↦ B t y lam mu) x := by rfl

theorem hForm_apply (B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    hForm B t x lam mu nu = coordDeriv lam (fun y ↦ B t y mu nu) x +
      coordDeriv mu (fun y ↦ B t y nu lam) x + coordDeriv nu (fun y ↦ B t y lam mu) x := by rfl

@[simp]
theorem hForm_zero (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    hForm (0 : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) t x lam mu nu = 0 := by
  simp [hForm_apply]

theorem hForm_cyclic (B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    hForm B t x lam mu nu = hForm B t x mu nu lam := by simp only [hForm_apply]; ring

/-- Single raised-index flux tensor $H^\lambda_{\ \mu\nu} = G^{\lambda\rho} H_{\rho\mu\nu}$. -/
def hUpper1 (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) : 𝕜 :=
  ∑ rho, (G t x)⁻¹ lam rho * hForm B t x rho mu nu

theorem hUpper1_def (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    hUpper1 G B = fun t x lam mu nu ↦ ∑ rho, (G t x)⁻¹ lam rho * hForm B t x rho mu nu := by rfl

theorem hUpper1_apply (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    hUpper1 G B t x lam mu nu = ∑ rho, (G t x)⁻¹ lam rho * hForm B t x rho mu nu := by rfl

@[simp]
theorem hUpper1_zero (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (lam mu nu : Fin n) :
    hUpper1 G 0 t x lam mu nu = 0 := by simp [hUpper1_apply]

/-- Double raised-index flux tensor
$H_\mu^{\ \kappa\lambda} = G^{\kappa\alpha} G^{\lambda\beta} H_{\mu\alpha\beta}$. -/
def hUpper2 (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu kappa lam : Fin n) : 𝕜 :=
  ∑ alpha, ∑ beta, (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta * hForm B t x mu alpha beta

theorem hUpper2_def (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    hUpper2 G B = fun t x mu kappa lam ↦
      ∑ alpha, ∑ beta, (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta *
        hForm B t x mu alpha beta := by rfl

theorem hUpper2_apply (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu kappa lam : Fin n) :
    hUpper2 G B t x mu kappa lam =
      ∑ alpha, ∑ beta, (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta *
        hForm B t x mu alpha beta := by rfl

@[simp]
theorem hUpper2_zero (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu kappa lam : Fin n) :
    hUpper2 G 0 t x mu kappa lam = 0 := by simp [hUpper2_apply]

/-- Covariant divergence $\nabla_\lambda H^\lambda_{\ \mu\nu}$ of the raised Kalb-Ramond flux. -/
def divH (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) : 𝕜 :=
  ∑ lam, (coordDeriv lam (fun y ↦ hUpper1 G B t y lam mu nu) x +
    ∑ rho, christoffel G t x lam lam rho * hUpper1 G B t x rho mu nu -
    ∑ rho, christoffel G t x rho lam mu * hUpper1 G B t x lam rho nu -
    ∑ rho, christoffel G t x rho lam nu * hUpper1 G B t x lam mu rho)

theorem divH_def (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    divH G B = fun t x mu nu ↦ ∑ lam, (coordDeriv lam (fun y ↦ hUpper1 G B t y lam mu nu) x +
      ∑ rho, christoffel G t x lam lam rho * hUpper1 G B t x rho mu nu -
      ∑ rho, christoffel G t x rho lam mu * hUpper1 G B t x lam rho nu -
      ∑ rho, christoffel G t x rho lam nu * hUpper1 G B t x lam mu rho) := by rfl

theorem divH_apply (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    divH G B t x mu nu = ∑ lam, (coordDeriv lam (fun y ↦ hUpper1 G B t y lam mu nu) x +
      ∑ rho, christoffel G t x lam lam rho * hUpper1 G B t x rho mu nu -
      ∑ rho, christoffel G t x rho lam mu * hUpper1 G B t x lam rho nu -
      ∑ rho, christoffel G t x rho lam nu * hUpper1 G B t x lam mu rho) := by rfl

@[simp]
theorem divH_zero (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    divH G 0 t x mu nu = 0 := by simp [divH_apply]

/-- Quadratic flux contraction
$H_\mu^{\ \kappa\lambda} H_{\nu\kappa\lambda}
  = \sum_{\kappa,\lambda,\alpha,\beta} G^{\kappa\alpha} G^{\lambda\beta}
    H_{\mu\kappa\lambda} H_{\nu\alpha\beta}$. -/
def hSquared (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) : 𝕜 :=
  ∑ kappa, ∑ lam, ∑ alpha, ∑ beta,
    (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta *
      hForm B t x mu kappa lam * hForm B t x nu alpha beta

theorem hSquared_def (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) :
    hSquared G B = fun t x mu nu ↦ ∑ kappa, ∑ lam, ∑ alpha, ∑ beta,
      (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta *
        hForm B t x mu kappa lam * hForm B t x nu alpha beta := by rfl

theorem hSquared_apply (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    hSquared G B t x mu nu = ∑ kappa, ∑ lam, ∑ alpha, ∑ beta,
      (G t x)⁻¹ kappa alpha * (G t x)⁻¹ lam beta *
        hForm B t x mu kappa lam * hForm B t x nu alpha beta := by rfl

@[simp]
theorem hSquared_zero (G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    hSquared G 0 t x mu nu = 0 := by simp [hSquared_apply]

theorem hSquared_eq_sum_mul_hUpper2 (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    hSquared G B t x mu nu =
      ∑ kappa, ∑ lam, hForm B t x mu kappa lam * hUpper2 G B t x nu kappa lam := by
  simp only [hSquared_apply, hUpper2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end GeometryAndFlux

/-! ### 3. Generalized Ricci Flow System and Closed-$B$ Gradient-Dilaton Reduction -/

section GeneralizedRicciFlow

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Pointwise one-loop generalized Ricci flow system for `(G, B, V, omega)` at `(t, x)`. -/
def SolvesGeneralizedRicciFlowAt
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
    ricciTensorCoord G t x mu nu - (1 / 4 : 𝕜) * hSquared G B t x mu nu +
      covDerivCovector G V t x mu nu + covDerivCovector G V t x nu mu) ∧
  (∀ mu nu, -deriv (fun s ↦ B s x mu nu) t =
    ∑ lam, ∑ rho, (G t x)⁻¹ lam rho * V t x rho * hForm B t x lam mu nu -
      (1 / 2 : 𝕜) * divH G B t x mu nu +
      covDerivCovector G omega t x mu nu - covDerivCovector G omega t x nu mu)

theorem solvesGeneralizedRicciFlowAt_def
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) :
    SolvesGeneralizedRicciFlowAt G B V omega t x =
      ((∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
        ricciTensorCoord G t x mu nu - (1 / 4 : 𝕜) * hSquared G B t x mu nu +
          covDerivCovector G V t x mu nu + covDerivCovector G V t x nu mu) ∧
      (∀ mu nu, -deriv (fun s ↦ B s x mu nu) t =
        ∑ lam, ∑ rho, (G t x)⁻¹ lam rho * V t x rho * hForm B t x lam mu nu -
          (1 / 2 : 𝕜) * divH G B t x mu nu +
          covDerivCovector G omega t x mu nu - covDerivCovector G omega t x nu mu)) := by rfl

@[simp]
theorem solvesGeneralizedRicciFlowAt_iff
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) (t : ℝ) (x : Fin n → ℝ) :
    SolvesGeneralizedRicciFlowAt G B V omega t x ↔
      (∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
        ricciTensorCoord G t x mu nu - (1 / 4 : 𝕜) * hSquared G B t x mu nu +
          covDerivCovector G V t x mu nu + covDerivCovector G V t x nu mu) ∧
      (∀ mu nu, -deriv (fun s ↦ B s x mu nu) t =
        ∑ lam, ∑ rho, (G t x)⁻¹ lam rho * V t x rho * hForm B t x lam mu nu -
          (1 / 2 : 𝕜) * divH G B t x mu nu +
          covDerivCovector G omega t x mu nu - covDerivCovector G omega t x nu mu) := by rfl

/-- Generalized Ricci flow restricted to an RG time set `T` and coordinate chart `U`. -/
def SolvesGeneralizedRicciFlowOn (T : Set ℝ) (U : Set (Fin n → ℝ))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) : Prop :=
  ∀ t ∈ T, ∀ x ∈ U, SolvesGeneralizedRicciFlowAt G B V omega t x

theorem solvesGeneralizedRicciFlowOn_def (T : Set ℝ) (U : Set (Fin n → ℝ))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) :
    SolvesGeneralizedRicciFlowOn T U G B V omega =
      ∀ t ∈ T, ∀ x ∈ U, SolvesGeneralizedRicciFlowAt G B V omega t x := by rfl

@[simp]
theorem solvesGeneralizedRicciFlowOn_iff (T : Set ℝ) (U : Set (Fin n → ℝ))
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) :
    SolvesGeneralizedRicciFlowOn T U G B V omega ↔
      ∀ t ∈ T, ∀ x ∈ U, SolvesGeneralizedRicciFlowAt G B V omega t x := by rfl

/-- Global generalized Ricci flow system on `(t, x) ∈ ℝ × (Fin n → ℝ)`. -/
def SolvesGeneralizedRicciFlow
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) : Prop :=
  ∀ t x, SolvesGeneralizedRicciFlowAt G B V omega t x

theorem solvesGeneralizedRicciFlow_def
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) :
    SolvesGeneralizedRicciFlow G B V omega =
      ∀ t x, SolvesGeneralizedRicciFlowAt G B V omega t x := by rfl

@[simp]
theorem solvesGeneralizedRicciFlow_iff
    (G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜)
    (V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) :
    SolvesGeneralizedRicciFlow G B V omega ↔
      ∀ t x, SolvesGeneralizedRicciFlowAt G B V omega t x := by rfl

/-- Pointwise reduction of generalized Ricci flow when $H = dB = 0$ near `x`, $\dot B = 0$ at
`(t, x)`, $V_\mu = \partial_\mu \Phi$, and $\omega = 0$. -/
theorem solvesGeneralizedRicciFlowAt_closed_B_gradient_dilaton_iff
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {Φ : ℝ → (Fin n → ℝ) → 𝕜} {t : ℝ} {x : Fin n → ℝ}
    (hH : ∀ᶠ y in 𝓝 x, ∀ lam mu nu, hForm B t y lam mu nu = 0)
    (hBdot : ∀ mu nu, deriv (fun s ↦ B s x mu nu) t = 0)
    (hG : ∀ᶠ y in 𝓝 x, (G t y).IsSymm) (hΦ : ContDiffAt ℝ 2 (Φ t) x) :
    SolvesGeneralizedRicciFlowAt G B (fun s y mu ↦ coordDeriv mu (Φ s) y) 0 t x ↔
      ∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
        ricciTensorCoord G t x mu nu + 2 * hessianCoord G Φ t x mu nu := by
  have hHx : ∀ lam mu nu, hForm B t x lam mu nu = 0 := hH.self_of_nhds
  have hh1 : ∀ᶠ y in 𝓝 x, ∀ lam mu nu, hUpper1 G B t y lam mu nu = 0 :=
    hH.mono fun y hy lam mu nu ↦ by simp only [hUpper1_apply, hy, mul_zero, Finset.sum_const_zero]
  have hdiv : ∀ mu nu, divH G B t x mu nu = 0 := fun mu nu ↦ by
    simp only [divH_apply, hh1.self_of_nhds, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    rw [coordDeriv_congr_nhds lam (hh1.mono fun y hy ↦ hy lam mu nu), coordDeriv_const]
  have hsq : ∀ mu nu, hSquared G B t x mu nu = 0 := fun mu nu ↦ by
    simp only [hSquared_apply, hHx, mul_zero, Finset.sum_const_zero]
  rw [solvesGeneralizedRicciFlowAt_iff]; constructor
  · rintro ⟨hmetric, _⟩ mu nu
    have hm := hmetric mu nu
    rw [hsq mu nu, mul_zero, sub_zero] at hm
    change -deriv (fun s ↦ G s x mu nu) t =
      ricciTensorCoord G t x mu nu + hessianCoord G Φ t x mu nu +
        hessianCoord G Φ t x nu mu at hm
    rw [hessianCoord_symm hG hΦ nu mu] at hm
    linear_combination hm
  · intro hmetric
    refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ ?_⟩
    · rw [hmetric mu nu, hsq mu nu, mul_zero, sub_zero]
      change ricciTensorCoord G t x mu nu + 2 * hessianCoord G Φ t x mu nu =
        ricciTensorCoord G t x mu nu + hessianCoord G Φ t x mu nu + hessianCoord G Φ t x nu mu
      rw [hessianCoord_symm hG hΦ nu mu]; ring
    · simp only [hBdot, hHx, hdiv, covDerivCovector_zero, mul_zero, Finset.sum_const_zero,
        sub_zero, add_zero, neg_zero]

/-- On an open target-space chart `U`, closed-$B$ time-independent flux and gradient dilaton
$V = d\Phi$, $\omega = 0$ reduce `SolvesGeneralizedRicciFlowOn` to
$-\dot G_{\mu\nu} = R_{\mu\nu} + 2 \nabla_\mu \nabla_\nu \Phi$. -/
theorem closed_B_gradient_dilaton_on_iff {T : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜} {Φ : ℝ → (Fin n → ℝ) → 𝕜}
    (hH : ∀ t ∈ T, ∀ x ∈ U, ∀ lam mu nu, hForm B t x lam mu nu = 0)
    (hBdot : ∀ t ∈ T, ∀ x ∈ U, ∀ mu nu, deriv (fun s ↦ B s x mu nu) t = 0)
    (hG : ∀ t ∈ T, ∀ x ∈ U, (G t x).IsSymm) (hΦ : ∀ t ∈ T, ContDiffOn ℝ 2 (Φ t) U) :
    SolvesGeneralizedRicciFlowOn T U G B (fun s y mu ↦ coordDeriv mu (Φ s) y) 0 ↔
      ∀ t ∈ T, ∀ x ∈ U, ∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
        ricciTensorCoord G t x mu nu + 2 * hessianCoord G Φ t x mu nu := by
  simp only [solvesGeneralizedRicciFlowOn_def]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  exact solvesGeneralizedRicciFlowAt_closed_B_gradient_dilaton_iff
    (Filter.eventually_of_mem hmem fun y hy ↦ hH t ht y hy) (hBdot t ht x hx)
    (Filter.eventually_of_mem hmem fun y hy ↦ hG t ht y hy) ((hΦ t ht).contDiffAt hmem)

/-- Global reduction of generalized Ricci flow for a closed time-independent $B$-field, gradient
dilaton $V_\mu = \partial_\mu \Phi$, and $\omega = 0$. -/
theorem closed_B_gradient_dilaton_iff
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜} {Φ : ℝ → (Fin n → ℝ) → 𝕜}
    (hH : ∀ t x lam mu nu, hForm B t x lam mu nu = 0)
    (hBdot : ∀ t x mu nu, deriv (fun s ↦ B s x mu nu) t = 0)
    (hG : ∀ t x, (G t x).IsSymm) (hΦ : ∀ t, ContDiff ℝ 2 (Φ t)) :
    SolvesGeneralizedRicciFlow G B (fun s y mu ↦ coordDeriv mu (Φ s) y) 0 ↔
      ∀ t x mu nu, -deriv (fun s ↦ G s x mu nu) t =
        ricciTensorCoord G t x mu nu + 2 * hessianCoord G Φ t x mu nu := by
  simp only [solvesGeneralizedRicciFlow_def]
  exact forall_congr' fun t ↦ forall_congr' fun x ↦
    solvesGeneralizedRicciFlowAt_closed_B_gradient_dilaton_iff
      (Filter.Eventually.of_forall (hH t)) (hBdot t x)
      (Filter.Eventually.of_forall (hG t)) (hΦ t).contDiffAt

end GeneralizedRicciFlow

/-! ### 4. Diagonal and Block-Diagonal Christoffel & Ricci Formulas -/

section BlockDiagonalAlgebra

variable {n : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- Inverse of a diagonal matrix with nowhere-vanishing diagonal entries. -/
theorem inv_diagonal_of_ne_zero {d : Fin n → 𝕜} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (hd i)

/-- Predicate stating that `M` has vanishing off-diagonal blocks between `S` and `Sᶜ`. -/
def IsBlockDiag (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ i ∈ S, ∀ j ∉ S, M i j = 0) ∧ (∀ i ∉ S, ∀ j ∈ S, M i j = 0)

theorem isBlockDiag_def (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) 𝕜) :
    IsBlockDiag S M = ((∀ i ∈ S, ∀ j ∉ S, M i j = 0) ∧ (∀ i ∉ S, ∀ j ∈ S, M i j = 0)) := by rfl

@[simp]
theorem isBlockDiag_iff (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) 𝕜) :
    IsBlockDiag S M ↔ (∀ i ∈ S, ∀ j ∉ S, M i j = 0) ∧ (∀ i ∉ S, ∀ j ∈ S, M i j = 0) := by rfl

/-- Nonsingular matrix inversion preserves block-diagonal structure. -/
theorem IsBlockDiag.inv {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : IsBlockDiag S M) : IsBlockDiag S M⁻¹ := by
  by_cases hu : IsUnit M.det
  · let P : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0
    have hPM : P * M = M * P := by
      ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp [hi, hj, hM.1 i hi j hj]
      · simp [hi, hj, hM.2 i hi j hj]
      · simp [hi, hj]
    have hPMinv : P * M⁻¹ = M⁻¹ * P := by
      calc
        P * M⁻¹ = M⁻¹ * (M * P) * M⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
        _ = M⁻¹ * P * (M * M⁻¹) := by
          rw [← hPM]; simp only [Matrix.mul_assoc]
        _ = M⁻¹ * P := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · simpa [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using
        congr_fun (congr_fun hPMinv i) j
    · simpa [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using
        (congr_fun (congr_fun hPMinv i) j).symm
  · simp [IsBlockDiag, Matrix.nonsing_inv_apply_not_isUnit _ hu]

/-- If two invertible block-diagonal matrices agree on `S × S`, their inverses agree on `S × S`. -/
theorem IsBlockDiag.inv_eq_on_of_eq_on {S : Finset (Fin n)} {M₁ M₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hB₁ : IsBlockDiag S M₁) (hB₂ : IsBlockDiag S M₂)
    (hu₁ : IsUnit M₁.det) (hu₂ : IsUnit M₂.det) (heq : ∀ i ∈ S, ∀ j ∈ S, M₁ i j = M₂ i j) :
    ∀ i ∈ S, ∀ j ∈ S, M₁⁻¹ i j = M₂⁻¹ i j := by
  let P : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun k ↦ if k ∈ S then 1 else 0
  have hPM₁ : P * M₁ = M₁ * P := by
    ext a b; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb]
    · simp [ha, hb, hB₁.1 a ha b hb]
    · simp [ha, hb, hB₁.2 a ha b hb]
    · simp [ha, hb]
  have hPM₁₂ : P * M₁ = P * M₂ := by
    ext a b; rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · simp [ha, heq a ha b hb]
      · simp [ha, hB₁.1 a ha b hb, hB₂.1 a ha b hb]
    · simp [ha]
  have hPinv : P * M₂⁻¹ = M₁⁻¹ * P := by
    calc
      P * M₂⁻¹ = M₁⁻¹ * (M₁ * P) * M₂⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul]
      _ = M₁⁻¹ * P * (M₂ * M₂⁻¹) := by
        rw [← hPM₁, hPM₁₂]; simp only [Matrix.mul_assoc]
      _ = M₁⁻¹ * P := by rw [Matrix.mul_nonsing_inv _ hu₂, Matrix.mul_one]
  intro i hi j hj
  simpa [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using
    (congr_fun (congr_fun hPinv i) j).symm

end BlockDiagonalAlgebra

section BlockDiagonalCalculus

variable {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- General closed-form Christoffel symbols for a diagonal metric `G t y = diagonal (d t y)`. -/
theorem christoffel_diagonal (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) (lam mu nu : Fin n) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu nu =
      (1 / 2 : 𝕜) * (d t x lam)⁻¹ *
        ((if lam = nu then coordDeriv mu (fun y ↦ d t y lam) x else 0) +
          (if lam = mu then coordDeriv nu (fun y ↦ d t y lam) x else 0) -
          (if mu = nu then coordDeriv lam (fun y ↦ d t y mu) x else 0)) := by
  simp only [christoffel_apply, inv_diagonal_of_ne_zero hd]
  rw [Finset.sum_eq_single lam]
  · simp only [Matrix.diagonal_apply_eq]
    have h1 : coordDeriv mu (fun y ↦ Matrix.diagonal (d t y) lam nu) x =
        if lam = nu then coordDeriv mu (fun y ↦ d t y lam) x else 0 := by
      split_ifs with h; · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    have h2 : coordDeriv nu (fun y ↦ Matrix.diagonal (d t y) lam mu) x =
        if lam = mu then coordDeriv nu (fun y ↦ d t y lam) x else 0 := by
      split_ifs with h; · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    have h3 : coordDeriv lam (fun y ↦ Matrix.diagonal (d t y) mu nu) x =
        if mu = nu then coordDeriv lam (fun y ↦ d t y mu) x else 0 := by
      split_ifs with h; · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [h1, h2, h3]; ring
  · intro rho _ hrho; simp [Matrix.diagonal_apply_ne _ hrho.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ lam))

theorem christoffel_diagonal_self (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) (mu : Fin n) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x mu mu mu =
      coordDeriv mu (fun y ↦ d t y mu) x / (2 * d t x mu) := by
  rw [christoffel_diagonal d hd]; simp; ring

theorem christoffel_diagonal_fst (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) {mu nu : Fin n} (h : mu ≠ nu) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x mu mu nu =
      coordDeriv nu (fun y ↦ d t y mu) x / (2 * d t x mu) := by
  rw [christoffel_diagonal d hd]; simp [h]; ring

theorem christoffel_diagonal_snd (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) {mu nu : Fin n} (h : mu ≠ nu) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x nu mu nu =
      coordDeriv mu (fun y ↦ d t y nu) x / (2 * d t x nu) := by
  rw [christoffel_diagonal d hd]; simp [h, h.symm]; ring

theorem christoffel_diagonal_pair (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) {lam mu : Fin n} (h : lam ≠ mu) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu mu =
      -coordDeriv lam (fun y ↦ d t y mu) x / (2 * d t x lam) := by
  rw [christoffel_diagonal d hd]; simp [h]; ring

theorem christoffel_diagonal_of_ne (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ i, d t x i ≠ 0) {lam mu nu : Fin n}
    (h1 : lam ≠ mu) (h2 : lam ≠ nu) (h3 : mu ≠ nu) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu nu = 0 := by
  rw [christoffel_diagonal d hd]; simp [h1, h2, h3]

/-- Diagonal covector covariant derivative on a diagonal metric. -/
theorem covDerivCovector_diagonal_self (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) {t : ℝ} {x : Fin n → ℝ}
    (hd : ∀ i, d t x i ≠ 0) (mu : Fin n) :
    covDerivCovector (fun s y ↦ Matrix.diagonal (d s y)) V t x mu mu =
      coordDeriv mu (fun y ↦ V t y mu) x -
        coordDeriv mu (fun y ↦ d t y mu) x / (2 * d t x mu) * V t x mu +
        ∑ lam ∈ Finset.univ.erase mu,
          coordDeriv lam (fun y ↦ d t y mu) x / (2 * d t x lam) * V t x lam := by
  rw [covDerivCovector_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
    christoffel_diagonal_self d hd mu]
  have hsum : ∑ lam ∈ Finset.univ.erase mu,
      christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu mu * V t x lam =
    -(∑ lam ∈ Finset.univ.erase mu,
      coordDeriv lam (fun y ↦ d t y mu) x / (2 * d t x lam) * V t x lam) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [christoffel_diagonal_pair d hd (Finset.mem_erase.mp hlam).1]; ring
  rw [hsum]; ring

/-- Off-diagonal covector covariant derivative on a diagonal metric. -/
theorem covDerivCovector_diagonal_of_ne (d : ℝ → (Fin n → ℝ) → (Fin n → 𝕜))
    (V : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)) {t : ℝ} {x : Fin n → ℝ}
    (hd : ∀ i, d t x i ≠ 0) {mu nu : Fin n} (h : mu ≠ nu) :
    covDerivCovector (fun s y ↦ Matrix.diagonal (d s y)) V t x mu nu =
      coordDeriv mu (fun y ↦ V t y nu) x -
        coordDeriv nu (fun y ↦ d t y mu) x / (2 * d t x mu) * V t x mu -
        coordDeriv mu (fun y ↦ d t y nu) x / (2 * d t x nu) * V t x nu := by
  rw [covDerivCovector_apply]
  have hsum : (∑ lam, christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu nu *
        V t x lam) =
      christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x mu mu nu * V t x mu +
        christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x nu mu nu * V t x nu := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mu)]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ nu⟩)]
    have hrest : ∑ lam ∈ (Finset.univ.erase mu).erase nu,
        christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam mu nu * V t x lam = 0 := by
      refine Finset.sum_eq_zero fun lam hlam ↦ ?_
      have hne_nu : lam ≠ nu := (Finset.mem_erase.mp hlam).1
      have hne_mu : lam ≠ mu := (Finset.mem_erase.mp (Finset.mem_erase.mp hlam).2).1
      rw [christoffel_diagonal_of_ne d hd hne_mu hne_nu h, zero_mul]
    rw [hrest, add_zero]
  rw [hsum, christoffel_diagonal_fst d hd h, christoffel_diagonal_snd d hd h]; ring

/-- In-block Christoffel formula on any block-diagonal metric (even when warped across blocks). -/
theorem christoffel_of_isBlockDiag_in {S : Finset (Fin n)}
    {G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜} {t : ℝ} {x : Fin n → ℝ}
    (hB : IsBlockDiag S (G t x)) {lam mu nu : Fin n} (hlam : lam ∈ S) :
    christoffel G t x lam mu nu =
      (1 / 2 : 𝕜) * ∑ rho ∈ S, (G t x)⁻¹ lam rho *
        (coordDeriv mu (fun y ↦ G t y rho nu) x + coordDeriv nu (fun y ↦ G t y rho mu) x -
          coordDeriv rho (fun y ↦ G t y mu nu) x) := by
  rw [christoffel_apply]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  intro rho _ hrho; rw [hB.inv.1 lam hlam rho hrho, zero_mul]

/-- Block-diagonal simplification for Christoffel symbols and Ricci curvature
(`block_diagonal_christoffel_ricci`): on a locally invertible metric block-diagonal with respect
to `S` whose `S × S` and `Sᶜ × Sᶜ` blocks are independent of complementary coordinates, mixed
Christoffel symbols and off-block Ricci components vanish, and in-block Christoffel and Ricci
components reduce purely to intrinsic sums over `S`. -/
theorem block_diagonal_christoffel_ricci {S : Finset (Fin n)}
    {G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜} {t : ℝ} {x : Fin n → ℝ}
    (hB : ∀ᶠ y in 𝓝 x, IsBlockDiag S (G t y))
    (hDet : ∀ᶠ y in 𝓝 x, IsUnit (G t y).det)
    (hIndepS : ∀ y, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, ∀ s,
      G t (Function.update y k s) i j = G t y i j)
    (hIndepC : ∀ y, ∀ i ∉ S, ∀ j ∉ S, ∀ k ∈ S, ∀ s,
      G t (Function.update y k s) i j = G t y i j) :
    (∀ lam ∈ S, ∀ mu ∈ S, ∀ nu ∈ S,
      christoffel G t x lam mu nu =
        (1 / 2 : 𝕜) * ∑ rho ∈ S, (G t x)⁻¹ lam rho *
          (coordDeriv mu (fun y ↦ G t y rho nu) x + coordDeriv nu (fun y ↦ G t y rho mu) x -
            coordDeriv rho (fun y ↦ G t y mu nu) x)) ∧
    (∀ lam mu nu, ¬((lam ∈ S ∧ mu ∈ S ∧ nu ∈ S) ∨ (lam ∉ S ∧ mu ∉ S ∧ nu ∉ S)) →
      christoffel G t x lam mu nu = 0) ∧
    (∀ mu ∈ S, ∀ nu ∉ S, ricciTensorCoord G t x mu nu = 0) ∧
    (∀ mu ∈ S, ∀ nu ∈ S,
      ricciTensorCoord G t x mu nu =
        ∑ rho ∈ S, (coordDeriv rho (fun y ↦ christoffel G t y rho nu mu) x -
          coordDeriv nu (fun y ↦ christoffel G t y rho rho mu) x +
          ∑ lam ∈ S, (christoffel G t x rho rho lam * christoffel G t x lam nu mu -
            christoffel G t x rho nu lam * christoffel G t x lam rho mu))) := by
  have hIS0 : ∀ y, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, coordDeriv k (fun z ↦ G t z i j) y = 0 :=
    fun y i hi j hj k hk ↦ coordDeriv_of_indep k _ y (hIndepS y i hi j hj k hk)
  have hIC0 : ∀ y, ∀ i ∉ S, ∀ j ∉ S, ∀ k ∈ S, coordDeriv k (fun z ↦ G t z i j) y = 0 :=
    fun y i hi j hj k hk ↦ coordDeriv_of_indep k _ y (hIndepC y i hi j hj k hk)
  have hev_mix : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      ¬((lam ∈ S ∧ mu ∈ S ∧ nu ∈ S) ∨ (lam ∉ S ∧ mu ∉ S ∧ nu ∉ S)) →
        christoffel G t y lam mu nu = 0 := by
    filter_upwards [hB.eventually_nhds] with y hy lam mu nu hnot
    have hinv : IsBlockDiag S (G t y)⁻¹ := hy.self_of_nhds.inv
    have hoff1 : ∀ a ∈ S, ∀ b ∉ S, ∀ k, coordDeriv k (fun z ↦ G t z a b) y = 0 := fun a ha b hb k ↦
      by rw [coordDeriv_congr_nhds k (hy.mono fun z hz ↦ hz.1 a ha b hb), coordDeriv_const]
    have hoff2 : ∀ a ∉ S, ∀ b ∈ S, ∀ k, coordDeriv k (fun z ↦ G t z a b) y = 0 := fun a ha b hb k ↦
      by rw [coordDeriv_congr_nhds k (hy.mono fun z hz ↦ hz.2 a ha b hb), coordDeriv_const]
    rw [christoffel_apply]
    suffices hsum : ∑ rho, (G t y)⁻¹ lam rho *
        (coordDeriv mu (fun z ↦ G t z rho nu) y + coordDeriv nu (fun z ↦ G t z rho mu) y -
          coordDeriv rho (fun z ↦ G t z mu nu) y) = 0 by rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun rho _ ↦ ?_
    by_cases hlam : lam ∈ S
    · by_cases hrho : rho ∈ S
      · by_cases hmu : mu ∈ S <;> by_cases hnu : nu ∈ S
        · exact False.elim (hnot (Or.inl ⟨hlam, hmu, hnu⟩))
        · rw [hoff1 rho hrho nu hnu mu, hIS0 y rho hrho mu hmu nu hnu,
            hoff1 mu hmu nu hnu rho]; simp
        · rw [hIS0 y rho hrho nu hnu mu hmu, hoff1 rho hrho mu hmu nu,
            hoff2 mu hmu nu hnu rho]; simp
        · rw [hoff1 rho hrho nu hnu mu, hoff1 rho hrho mu hmu nu,
            hIC0 y mu hmu nu hnu rho hrho]; simp
      · rw [hinv.1 lam hlam rho hrho, zero_mul]
    · by_cases hrho : rho ∈ S
      · rw [hinv.2 lam hlam rho hrho, zero_mul]
      · by_cases hmu : mu ∈ S <;> by_cases hnu : nu ∈ S
        · rw [hoff2 rho hrho nu hnu mu, hoff2 rho hrho mu hmu nu,
            hIS0 y mu hmu nu hnu rho hrho]; simp
        · rw [hIC0 y rho hrho nu hnu mu hmu, hoff2 rho hrho mu hmu nu,
            hoff1 mu hmu nu hnu rho]; simp
        · rw [hoff2 rho hrho nu hnu mu, hIC0 y rho hrho mu hmu nu hnu,
            hoff2 mu hmu nu hnu rho]; simp
        · exact False.elim (hnot (Or.inr ⟨hlam, hmu, hnu⟩))
  have hchr_indepS : ∀ lam ∈ S, ∀ mu ∈ S, ∀ nu ∈ S, ∀ k ∉ S,
      coordDeriv k (fun y ↦ christoffel G t y lam mu nu) x = 0 := by
    intro lam hlam mu hmu nu hnu k hk
    have hcont : Continuous (fun s : ℝ ↦ Function.update x k s) :=
      continuous_pi fun j ↦ by
        by_cases hj : j = k
        · subst hj; simpa [Function.update_self] using continuous_id'
        · simpa [Function.update_of_ne hj] using continuous_const
    have hx_upd : Function.update x k (x k) = x := Function.update_eq_self k x
    have hBD_s : ∀ᶠ s in 𝓝 (x k),
        IsBlockDiag S (G t (Function.update x k s)) ∧
          IsUnit (G t (Function.update x k s)).det :=
      hcont.continuousAt.eventually (hx_upd.symm ▸ (hB.and hDet))
    have hcd_eq : ∀ c ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ s : ℝ,
        coordDeriv c (fun z ↦ G t z a b) (Function.update x k s) =
          coordDeriv c (fun z ↦ G t z a b) x := by
      intro c hc a ha b hb s
      have hck : c ≠ k := fun h ↦ hk (h ▸ hc)
      simp only [coordDeriv_apply, Function.update_of_ne hck]
      congr 1; funext r
      rw [Function.update_comm hck.symm s r x, hIndepS _ a ha b hb k hk s]
    have hev_s : (fun s : ℝ ↦ christoffel G t (Function.update x k s) lam mu nu) =ᶠ[𝓝 (x k)]
        fun _ ↦ christoffel G t x lam mu nu := by
      filter_upwards [hBD_s] with s ⟨hBs, hDs⟩
      rw [christoffel_of_isBlockDiag_in hBs hlam,
        christoffel_of_isBlockDiag_in hB.self_of_nhds hlam]
      congr 1
      refine Finset.sum_congr rfl fun rho hrho ↦ ?_
      have hinv_eq := IsBlockDiag.inv_eq_on_of_eq_on hBs hB.self_of_nhds hDs hDet.self_of_nhds
        (fun i hi j hj ↦ hIndepS x i hi j hj k hk s) lam hlam rho hrho
      rw [hinv_eq, hcd_eq mu hmu rho hrho nu hnu s, hcd_eq nu hnu rho hrho mu hmu s,
        hcd_eq rho hrho mu hmu nu hnu s]
    rw [coordDeriv_apply, Filter.EventuallyEq.deriv_eq hev_s, deriv_const]
  have hmix_x := hev_mix.self_of_nhds
  refine ⟨fun lam hlam _ _ _ _ ↦ christoffel_of_isBlockDiag_in hB.self_of_nhds hlam, hmix_x,
    fun mu hmu nu hnu ↦ ?_, fun mu hmu nu hnu ↦ ?_⟩
  · rw [ricciTensorCoord_apply]
    refine Finset.sum_eq_zero fun rho _ ↦ ?_
    rw [riemannTensor_apply]
    have hd1 : coordDeriv rho (fun y ↦ christoffel G t y rho nu mu) x = 0 := by
      rw [coordDeriv_congr_nhds rho (hev_mix.mono fun y hy ↦ hy rho nu mu (by tauto)),
        coordDeriv_const]
    have hd2 : coordDeriv nu (fun y ↦ christoffel G t y rho rho mu) x = 0 := by
      by_cases hrho : rho ∈ S
      · exact hchr_indepS rho hrho rho hrho mu hmu nu hnu
      · rw [coordDeriv_congr_nhds nu (hev_mix.mono fun y hy ↦ hy rho rho mu (by tauto)),
          coordDeriv_const]
    have hq : ∑ lam, (christoffel G t x rho rho lam * christoffel G t x lam nu mu -
        christoffel G t x rho nu lam * christoffel G t x lam rho mu) = 0 := by
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      rw [hmix_x lam nu mu (by tauto), mul_zero]
      by_cases hrho : rho ∈ S
      · rw [hmix_x rho nu lam (by tauto)]; ring
      · rw [hmix_x lam rho mu (by tauto)]; ring
    rw [hd1, hd2, hq]; ring
  · rw [ricciTensorCoord_apply, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun rho hrho ↦ ?_
      rw [riemannTensor_apply]; congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro lam _ hlam
      rw [hmix_x rho rho lam (by tauto), hmix_x rho nu lam (by tauto)]; ring
    · intro rho _ hrho
      rw [riemannTensor_apply]
      have hd1 : coordDeriv rho (fun y ↦ christoffel G t y rho nu mu) x = 0 := by
        rw [coordDeriv_congr_nhds rho (hev_mix.mono fun y hy ↦ hy rho nu mu (by tauto)),
          coordDeriv_const]
      have hd2 : coordDeriv nu (fun y ↦ christoffel G t y rho rho mu) x = 0 := by
        rw [coordDeriv_congr_nhds nu (hev_mix.mono fun y hy ↦ hy rho rho mu (by tauto)),
          coordDeriv_const]
      have hq : ∑ lam, (christoffel G t x rho rho lam * christoffel G t x lam nu mu -
          christoffel G t x rho nu lam * christoffel G t x lam rho mu) = 0 := by
        refine Finset.sum_eq_zero fun lam _ ↦ ?_
        by_cases hlam : lam ∈ S
        · rw [hmix_x rho rho lam (by tauto), hmix_x rho nu lam (by tauto)]; ring
        · rw [hmix_x lam nu mu (by tauto), hmix_x lam rho mu (by tauto)]; ring
      rw [hd1, hd2, hq]; ring

end BlockDiagonalCalculus

/-! ### 5. Buscher T-Duality and Involution -/

section BuscherTDuality

variable {n : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- Buscher T-dual metric $\tilde G$ along coordinate direction `i₀`. -/
def buscherMetric (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := fun mu nu ↦
  if mu = i₀ ∧ nu = i₀ then (G i₀ i₀)⁻¹
  else if mu = i₀ then -B nu i₀ / G i₀ i₀
  else if nu = i₀ then -B mu i₀ / G i₀ i₀
  else G mu nu - (G mu i₀ * G nu i₀ - B mu i₀ * B nu i₀) / G i₀ i₀

theorem buscherMetric_def (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    buscherMetric i₀ G B = fun mu nu ↦
      if mu = i₀ ∧ nu = i₀ then (G i₀ i₀)⁻¹
      else if mu = i₀ then -B nu i₀ / G i₀ i₀
      else if nu = i₀ then -B mu i₀ / G i₀ i₀
      else G mu nu - (G mu i₀ * G nu i₀ - B mu i₀ * B nu i₀) / G i₀ i₀ := by rfl

@[simp]
theorem buscherMetric_apply (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) (mu nu : Fin n) :
    buscherMetric i₀ G B mu nu =
      if mu = i₀ ∧ nu = i₀ then (G i₀ i₀)⁻¹
      else if mu = i₀ then -B nu i₀ / G i₀ i₀
      else if nu = i₀ then -B mu i₀ / G i₀ i₀
      else G mu nu - (G mu i₀ * G nu i₀ - B mu i₀ * B nu i₀) / G i₀ i₀ := by rfl

/-- Buscher T-dual Kalb-Ramond 2-form $\tilde B$ along coordinate direction `i₀`. -/
def buscherBField (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := fun mu nu ↦
  if mu = i₀ ∧ nu = i₀ then 0
  else if mu = i₀ then G nu i₀ / G i₀ i₀
  else if nu = i₀ then -G mu i₀ / G i₀ i₀
  else B mu nu - (B mu i₀ * G nu i₀ - G mu i₀ * B nu i₀) / G i₀ i₀

theorem buscherBField_def (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    buscherBField i₀ G B = fun mu nu ↦
      if mu = i₀ ∧ nu = i₀ then 0
      else if mu = i₀ then G nu i₀ / G i₀ i₀
      else if nu = i₀ then -G mu i₀ / G i₀ i₀
      else B mu nu - (B mu i₀ * G nu i₀ - G mu i₀ * B nu i₀) / G i₀ i₀ := by rfl

@[simp]
theorem buscherBField_apply (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) (mu nu : Fin n) :
    buscherBField i₀ G B mu nu =
      if mu = i₀ ∧ nu = i₀ then 0
      else if mu = i₀ then G nu i₀ / G i₀ i₀
      else if nu = i₀ then -G mu i₀ / G i₀ i₀
      else B mu nu - (B mu i₀ * G nu i₀ - G mu i₀ * B nu i₀) / G i₀ i₀ := by rfl

/-- Buscher T-duality transformation $(G, B) \mapsto (\tilde G, \tilde B)$ along direction `i₀`. -/
def buscherTDuality (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 :=
  (buscherMetric i₀ G B, buscherBField i₀ G B)

theorem buscherTDuality_def (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    buscherTDuality i₀ G B = (buscherMetric i₀ G B, buscherBField i₀ G B) := by rfl

@[simp]
theorem buscherTDuality_fst (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    (buscherTDuality i₀ G B).1 = buscherMetric i₀ G B := by rfl

@[simp]
theorem buscherTDuality_snd (i₀ : Fin n) (G B : Matrix (Fin n) (Fin n) 𝕜) :
    (buscherTDuality i₀ G B).2 = buscherBField i₀ G B := by rfl

theorem buscherMetric_isSymm (i₀ : Fin n) {G : Matrix (Fin n) (Fin n) 𝕜}
    (hG : G.IsSymm) (B : Matrix (Fin n) (Fin n) 𝕜) :
    (buscherMetric i₀ G B).IsSymm := by
  ext mu nu; simp only [Matrix.transpose_apply, buscherMetric_apply]
  by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
  · simp [hmu, hnu]
  · simp [hmu, hnu]
  · simp [hmu, hnu]
  · simp only [hmu, hnu, and_self, ↓reduceIte]; rw [hG.apply nu mu]; ring

theorem buscherBField_skewSymm (i₀ : Fin n) (G : Matrix (Fin n) (Fin n) 𝕜)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : Bᵀ = -B) :
    (buscherBField i₀ G B)ᵀ = -buscherBField i₀ G B := by
  ext mu nu
  have hBmn : B nu mu = -B mu nu := congr_fun (congr_fun hB mu) nu
  simp only [Matrix.transpose_apply, Matrix.neg_apply, buscherBField_apply]
  by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
  · simp [hmu, hnu]
  · simp [hmu, hnu]; ring
  · simp [hmu, hnu]; ring
  · simp only [hmu, hnu, and_self, ↓reduceIte, hBmn]; ring

/-- Algebraic invertibility (involution) of Buscher T-duality: applying `buscherTDuality i₀`
twice to a symmetric metric `G` with `G i₀ i₀ ≠ 0` and skew-symmetric 2-form `B` recovers
`(G, B)`. -/
theorem buscherTDuality_involution [CharZero 𝕜] (i₀ : Fin n)
    {G B : Matrix (Fin n) (Fin n) 𝕜} (hG : G.IsSymm) (hB : Bᵀ = -B) (h0 : G i₀ i₀ ≠ 0) :
    buscherTDuality i₀ (buscherMetric i₀ G B) (buscherBField i₀ G B) = (G, B) := by
  have hBi0 : B i₀ i₀ = 0 := by
    have h := congr_fun (congr_fun hB i₀) i₀
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : 𝕜) * B i₀ i₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  ext mu nu <;> simp only [buscherTDuality_fst, buscherTDuality_snd]
  · simp only [buscherMetric_apply, buscherBField_apply]
    by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
    · rw [hmu, hnu]; simp [inv_inv]
    · rw [hmu]; simp only [hnu, and_false, false_and, and_self, ↓reduceIte]
      rw [hG.apply nu i₀]; field_simp [h0]
    · rw [hnu]; simp only [hmu, and_true, and_self, ↓reduceIte]
      field_simp [h0]
    · simp only [hmu, hnu, false_and, and_self, ↓reduceIte]
      field_simp [h0]; ring
  · simp only [buscherMetric_apply, buscherBField_apply]
    by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
    · rw [hmu, hnu]; simp [hBi0]
    · rw [hmu]
      have hBni : B i₀ nu = -B nu i₀ := congr_fun (congr_fun hB nu) i₀
      simp only [hnu, and_false, false_and, and_self, ↓reduceIte, hBni]
      field_simp [h0]
    · rw [hnu]; simp only [hmu, and_true, and_self, ↓reduceIte]
      field_simp [h0]
    · simp only [hmu, hnu, false_and, and_self, ↓reduceIte]
      field_simp [h0]; ring

end BuscherTDuality

/-! ### 6. Manifold `ContMDiffNondegenerateMetric` and `CovariantDerivative.ricciTensor` -/

section ManifoldCompatibility

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate Gram matrix of a `ContMDiffNondegenerateMetric` in the chart at `x₀`. -/
def chartMetricMatrix (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (g.chartMetric x₀ x).toBilinForm

theorem chartMetricMatrix_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) :
    chartMetricMatrix g x₀ = fun x ↦
      LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (g.chartMetric x₀ x).toBilinForm := by rfl

@[simp]
theorem chartMetricMatrix_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (x : Fin n → ℝ) (mu nu : Fin n) :
    chartMetricMatrix g x₀ x mu nu =
      g.chartMetric x₀ x (Pi.single mu 1) (Pi.single nu 1) := by
  simp [chartMetricMatrix]

private theorem christoffel_chartMetricMatrix_eventuallyEq
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)) (t : ℝ)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (lam a c : Fin n) :
    (fun w ↦ christoffel (fun s q ↦ chartMetricMatrix (g s) x₀ q) t w lam a c) =ᶠ[
        𝓝 (extChartAt I x₀ y)]
      fun w ↦ (Pi.basisFun ℝ (Fin n)).repr
        (christoffelSecondKind ((g t).chartMetric x₀) w
          (Pi.basisFun ℝ (Fin n) a) (Pi.basisFun ℝ (Fin n) c)) lam := by
  let b := Pi.basisFun ℝ (Fin n)
  have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  have hcont : ∀ᶠ w in 𝓝 (extChartAt I x₀ y),
      DifferentiableAt ℝ ((g t).chartMetric x₀) w :=
    ((((g t).contDiffAt_chartMetric hy hint).of_le (m := 1) (by simp)).eventually
      (by simp)).mono fun w hw ↦ hw.differentiableAt one_ne_zero
  have hsymm_mat : ∀ᶠ w in 𝓝 (extChartAt I x₀ y), (chartMetricMatrix (g t) x₀ w).IsSymm := by
    filter_upwards [htarget] with w hw
    ext i j
    have hs := (g t).isSymm_chartMetric hw
    simpa [Matrix.transpose_apply, chartMetricMatrix_apply] using
      LinearMap.BilinForm.isSymm_iff.mpr hs |>.eq (Pi.single j 1) (Pi.single i 1)
  filter_upwards [htarget, hcont, hsymm_mat.eventually_nhds] with w hw hdiff hsymm_w
  rw [repr_christoffelSecondKind_eq_christoffelOfJet b hdiff ((g t).isSymm_chartMetric hw)
    a c lam, christoffelOfJet_def, christoffel_apply]
  have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h2]; congr 1
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  congr 1
  have hcoeff : ∀ k i j : Fin n,
      coordDeriv k (fun q ↦ chartMetricMatrix (g t) x₀ q i j) w =
        fderiv ℝ (fun q ↦ (g t).chartMetric x₀ q (b i) (b j)) w (b k) := by
    intro k i j
    have hdij : DifferentiableAt ℝ
        (fun q ↦ (g t).chartMetric x₀ q (Pi.single i 1) (Pi.single j 1)) w :=
      (hdiff.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    simpa [b, Pi.basisFun_apply, chartMetricMatrix_apply] using coordDeriv_eq_fderiv hdij k
  have hswap1 : coordDeriv a (fun q ↦ chartMetricMatrix (g t) x₀ q rho c) w =
      coordDeriv a (fun q ↦ chartMetricMatrix (g t) x₀ q c rho) w :=
    coordDeriv_congr_nhds a (hsymm_w.mono fun q hq ↦ hq.apply c rho)
  have hswap2 : coordDeriv c (fun q ↦ chartMetricMatrix (g t) x₀ q rho a) w =
      coordDeriv c (fun q ↦ chartMetricMatrix (g t) x₀ q a rho) w :=
    coordDeriv_congr_nhds c (hsymm_w.mono fun q hq ↦ hq.apply a rho)
  rw [hswap1, hswap2, hcoeff a c rho, hcoeff c a rho, hcoeff rho a c]

/-- Coordinate Christoffel symbols `christoffel` of `chartMetricMatrix` agree with
`TauCeti.Manifold.christoffelSymbol` for any Levi-Civita connection of `(g t)`. -/
theorem christoffel_chartMetricMatrix_eq
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y))
    {t : ℝ} (hcov : (g t).IsLeviCivitaConnection cov)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (lam mu nu : Fin n) :
    christoffel (fun s z ↦ chartMetricMatrix (g s) x₀ z) t (extChartAt I x₀ y) lam mu nu =
      christoffelSymbol I (Pi.basisFun ℝ (Fin n))
        (trivializationAt (Fin n → ℝ) (TangentSpace I) x₀) cov mu nu lam y := by
  have h1 := (christoffel_chartMetricMatrix_eventuallyEq g t hy hint lam mu nu).self_of_nhds
  have h2 :=
    (hcov.christoffelSymbol_eventuallyEq (Pi.basisFun ℝ (Fin n)) hy hint mu nu lam).self_of_nhds
  exact h1.trans h2.symm

private theorem isMetricCompatible_mvfderiv_mvfderiv_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {X Y σ τ : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) x (X x) =
      g x (cov (fun y ↦ cov σ y (Y y)) x (X x)) (τ x) +
      g x (cov σ x (Y x)) (cov τ x (X x)) +
      (g x (cov σ x (X x)) (cov τ x (Y x)) +
      g x (σ x) (cov (fun y ↦ cov τ y (Y y)) x (X x))) := by
  have hYσ := (cov.contMDiff_apply hY hσ).mdifferentiable (by simp) x
  have hYτ := (cov.contMDiff_apply hY hτ).mdifferentiable (by simp) x
  have hmetric : (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) =
      fun y ↦ g y (cov σ y (Y y)) (τ y) + g y (σ y) (cov τ y (Y y)) :=
    funext fun y ↦ hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) y)
      (hτ.mdifferentiable (by simp) y) (Y y)
  rw [hmetric, mvfderiv_fun_add
    (g.mdifferentiableAt_apply hYσ (hτ.mdifferentiable (by simp) x))
    (g.mdifferentiableAt_apply (hσ.mdifferentiable (by simp) x) hYτ),
    add_apply,
    hcov.mvfderiv_eq hYσ (hτ.mdifferentiable (by simp) x) (X x),
    hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) x) hYτ (X x)]

private theorem isMetricCompatible_apply_curvatureOperator_eq_neg
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {X Y σ τ : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    g x (cov.curvatureOperator X Y σ x) (τ x) = -g x (σ x) (cov.curvatureOperator X Y τ x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hgdiff : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (σ y) (τ y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hσ x) (hτ x))).2
  have hcomm := mvfderiv_mlieBracket hgdiff (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x)
      (VectorField.mlieBracket I X Y x),
    isMetricCompatible_mvfderiv_mvfderiv_eq hcov hY hσ hτ x,
    isMetricCompatible_mvfderiv_mvfderiv_eq hcov hX hσ hτ x] at hcomm
  simp only [CovariantDerivative.curvatureOperator_apply, map_sub, sub_apply]
  linarith

variable [T2Space M]

private theorem isLeviCivita_apply_curvatureTensor_eq_neg
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = -g x w (cov.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I (Fin n → ℝ) ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I (Fin n → ℝ) ∞ v
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I (Fin n → ℝ) ∞ w
  obtain ⟨τ, hτ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I (Fin n → ℝ) ∞ z
  rw [cov.curvatureTensor_apply x hX hY hσ, cov.curvatureTensor_apply x hX hY hτ]
  exact isMetricCompatible_apply_curvatureOperator_eq_neg hcov.isMetricCompatible hX hY hσ hτ x

private theorem isLeviCivita_apply_curvatureTensor_swap_pairs
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = g x (cov.curvatureTensor x w z u) v := by
  let R (a b c d : TangentSpace I x) : ℝ := g x (cov.curvatureTensor x a b c) d
  have hfirst (a b c d : TangentSpace I x) : R a b c d = -R b a c d := by
    simp only [R, cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, map_neg, neg_apply]
  have hlast (a b c d : TangentSpace I x) : R a b c d = -R a b d c := by
    simpa only [R, g.apply_comm x] using
      isLeviCivita_apply_curvatureTensor_eq_neg hcov x a b c d
  have hbianchi (a b c d : TangentSpace I x) : R a b c d + R b c a d + R c a b d = 0 := by
    simpa only [R, map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun q ↦ g x q d) (cov.curvatureTensor_cyclic_eq_zero hcov.torsion x a b c)
  have h₁ := hbianchi u v w z
  have h₂ := hbianchi v u z w
  have h₃ := hbianchi w z u v
  have h₄ := hbianchi v w z u
  rw [hfirst v u z w, hlast u v z w] at h₂
  rw [hlast z u w v, hfirst z u v w, hlast u w z v, hfirst u w v z] at h₃
  rw [hlast v w z u, hlast w z v u, hlast z v w u] at h₄
  dsimp only [R] at h₁ h₂ h₃ h₄ ⊢
  linarith

/-- Symmetry of `CovariantDerivative.ricciTensor` for a Levi-Civita connection of a
`ContMDiffNondegenerateMetric` (via `LinearMap.BilinForm.sum_apply_dualBasis_eq_trace`
and Bianchi symmetry). -/
theorem ricciTensor_comm_of_isLeviCivitaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (y : M) (u v : TangentSpace I y) :
    cov.ricciTensor y u v = cov.ricciTensor y v u := by
  let B := (g y).toBilinForm
  let b := Module.finBasis ℝ (TangentSpace I y)
  let b' := B.dualBasis (g.nondegenerate y) b
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
    ← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate y) b,
    ← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate y) b']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdual : B.dualBasis (g.nondegenerate y) b' i = b i := by
    rw [LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate y) (g.symm y) b]
  rw [hdual]
  simp only [LinearMap.flip_apply, ContinuousLinearMap.toBilinForm_apply]
  change g y (b' i) (cov.curvatureTensor y (b i) u v) =
    g y (b i) (cov.curvatureTensor y (b' i) v u)
  rw [g.apply_comm y (b' i) (cov.curvatureTensor y (b i) u v),
    isLeviCivita_apply_curvatureTensor_swap_pairs hcov y (b i) u v (b' i),
    cov.curvatureTensor_antisymm y v (b' i), LinearMap.neg_apply, map_neg, neg_apply,
    isLeviCivita_apply_curvatureTensor_eq_neg hcov y (b' i) v (b i) u, neg_neg]

/-- Compatibility of `ricciTensorCoord` on smooth real manifold charts with
`CovariantDerivative.ricciTensor` for any Levi-Civita connection of a
`ContMDiffNondegenerateMetric`. -/
theorem ricciTensor_localFrame_eq_ricciTensorCoord
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I (Fin n → ℝ) (fun y : M ↦ TangentSpace I y))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {t : ℝ} (hcov : (g t).IsLeviCivitaConnection cov)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (mu nu : Fin n) :
    cov.ricciTensor y
        ((trivializationAt (Fin n → ℝ) (TangentSpace I) x₀).localFrame
          (Pi.basisFun ℝ (Fin n)) mu y)
        ((trivializationAt (Fin n → ℝ) (TangentSpace I) x₀).localFrame
          (Pi.basisFun ℝ (Fin n)) nu y) =
      ricciTensorCoord (fun s z ↦ chartMetricMatrix (g s) x₀ z)
        t (extChartAt I x₀ y) mu nu := by
  let b := Pi.basisFun ℝ (Fin n)
  let e := trivializationAt (Fin n → ℝ) (TangentSpace I) x₀
  set z := extChartAt I x₀ y
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov (1 : ℕ∞) :=
    hcov.contMDiffCovariantDerivative (by simp)
  let _ : ContMDiffCovariantDerivativeOn (Fin n → ℝ) (1 : ℕ∞) cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := 1) cov e.open_baseSet
  set B := e.basisAt b hbase
  have hB (i : Fin n) : B i = e.localFrame b i y :=
    (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [ricciTensor_comm_of_isLeviCivitaConnection (g t) cov hcov y,
    ← hB nu, ← hB mu, CovariantDerivative.ricciTensor_eq_sum cov y B, ricciTensorCoord_apply]
  refine Finset.sum_congr rfl fun rho _ ↦ ?_
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 (Fin n → ℝ) (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hframe (a : Fin n) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [hB, hB, hB, CovariantDerivative.curvatureTensor_apply_of_contMDiffOn cov y e.open_baseSet
    hbase (hframe rho) (hframe nu) (hframe mu),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hbase,
    hcov.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint,
    riemannOfJet_def, riemannTensor_apply]
  have hz_mem : z ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hG2 : ContDiffAt ℝ 2 ((g t).chartMetric x₀) z :=
    ((g t).contDiffAt_chartMetric hy hint).of_le (by simp)
  have hsymm_z := (g t).isSymm_chartMetric hz_mem
  have hnd_z := (g t).nondegenerate_chartMetric hz_mem
  have hdΓ : ∀ m i j k : Fin n,
      christoffelDerivOfJet
        (LinearMap.toMatrix₂ b b ((g t).chartMetric x₀ z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun w ↦ (g t).chartMetric x₀ w (b i) (b j)) z (b k))
        (fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ
          (fun w' ↦ (g t).chartMetric x₀ w' (b i) (b j)) w (b k)) z (b m))
        m i j k =
      coordDeriv m (fun w ↦ christoffel (fun s q ↦ chartMetricMatrix (g s) x₀ q) t w k i j) z := by
    intro m i j k
    rw [coordDeriv_congr_nhds m (christoffel_chartMetricMatrix_eventuallyEq g t hy hint k i j)]
    have hdiff_repr :=
      (hasFDerivAt_repr_christoffelSecondKind b hG2 hnd_z i j k).differentiableAt
    have hcd : coordDeriv m
        (fun w ↦ b.repr (christoffelSecondKind ((g t).chartMetric x₀) w (b i) (b j)) k) z =
        fderiv ℝ (fun w ↦ b.repr (christoffelSecondKind ((g t).chartMetric x₀) w (b i) (b j)) k)
          z (b m) := by
      simpa [b, Pi.basisFun_apply] using coordDeriv_eq_fderiv hdiff_repr m
    rw [hcd, fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hG2 hsymm_z hnd_z
      m i j k]
  have hΓ : ∀ i j k : Fin n,
      christoffelOfJet
        (LinearMap.toMatrix₂ b b ((g t).chartMetric x₀ z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun w ↦ (g t).chartMetric x₀ w (b i) (b j)) z (b k)) i j k =
      christoffel (fun s q ↦ chartMetricMatrix (g s) x₀ q) t z k i j := by
    intro i j k
    have h1 := repr_christoffelSecondKind_eq_christoffelOfJet b
      (hG2.differentiableAt (by norm_num)) hsymm_z i j k
    have h2 := (christoffel_chartMetricMatrix_eventuallyEq g t hy hint k i j).self_of_nhds
    exact h1.symm.trans h2.symm
  rw [hdΓ rho nu mu rho, hdΓ nu rho mu rho]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hΓ nu mu m, hΓ rho m rho, hΓ rho mu m, hΓ nu m rho]
  ring

end ManifoldCompatibility

end Papers.arxiv_2505_22589
