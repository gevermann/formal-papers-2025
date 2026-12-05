module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.DuallyFlat
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_27268.LegendreDuality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Perturbed Gradient Flow Systems on Hypergraphs: Core Definitions

This module defines the information-geometric divergences, Fisher-Riemannian metrics, finite
oriented hypergraphs, dual foliation slices, and unperturbed/perturbed gradient flow systems for
`arXiv:2510.27268v2` under standard Lean axioms:

- **Information-geometric divergences and Hessian metrics (`fluxBregman`, `forceBregman`,
  `mixedBregman`, `symmFluxBregman`, `fluxMetricBilin`, `forceMetricBilin`)**: defined via
  `TauCeti.Manifold.duallyFlatDivergence` and `TauCeti.Manifold.hessianMetricBilin`.
- **Finite oriented hypergraphs (`OrientedHypergraph`)**: integer head and tail incidence maps,
  discrete divergence `divH` and discrete gradient `gradH` on `EuclideanSpace`, negative adjoint
  duality `LinearMap.adjoint gradH = -divH`, orthogonal complement identities between
  `LinearMap.ker divH` and `LinearMap.range gradH`, and dual foliation slices.
- **Gradient flow systems (`GradientFlowSystem`, `HypergraphGradientFlowSystem`,
  `PerturbedHypergraphSystem`)**: state spaces, driving functionals, thermodynamic forces, and
  instantaneous and time-integrated dissipation functionals.

## Main declarations

- `Papers.«arxiv-2510.27268».fluxBregman`,
  `Papers.«arxiv-2510.27268».forceBregman`,
  `Papers.«arxiv-2510.27268».mixedBregman`,
  `Papers.«arxiv-2510.27268».symmFluxBregman`,
  `Papers.«arxiv-2510.27268».fluxMetricBilin`,
  `Papers.«arxiv-2510.27268».forceMetricBilin`
- `Papers.«arxiv-2510.27268».OrientedHypergraph`,
  `Papers.«arxiv-2510.27268».OrientedHypergraph.divH`,
  `Papers.«arxiv-2510.27268».OrientedHypergraph.gradH`,
  `Papers.«arxiv-2510.27268».OrientedHypergraph.adjoint_gradH`,
  `Papers.«arxiv-2510.27268».OrientedHypergraph.orthogonal_range_gradH`
- `Papers.«arxiv-2510.27268».GradientFlowSystem`,
  `Papers.«arxiv-2510.27268».HypergraphGradientFlowSystem`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`):
  - Sections 2.1--2.3 (gradient flow systems, hypergraph systems, and perturbed systems).
  - Sections 3.1--3.3 (Bregman divergences, Fisher-Riemannian metrics, and dual foliations).
  - Section 4.2.1 (relative precision, Eq. (4.8); Lean omits the `1/2` factor, see
    `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open InnerProductSpace MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Bregman Divergences and Fisher-Riemannian Metrics -/

section BregmanComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Flux-space Bregman divergence `D^J[j ‖ j'] = Ψ(j) - Ψ(j') - ⟪j - j', D_j Ψ(j')⟫`,
defined via `TauCeti.Manifold.duallyFlatDivergence` on `legendreDual φ`. -/
def fluxBregman (φ : E → ℝ) (j j' : E) : ℝ :=
  TauCeti.Manifold.duallyFlatDivergence (legendreDual φ) j' j

theorem fluxBregman_def (φ : E → ℝ) (j j' : E) :
    fluxBregman φ j j' = TauCeti.Manifold.duallyFlatDivergence (legendreDual φ) j' j := by
  rw [fluxBregman]

/-- Force-space Bregman divergence `D^F[f ‖ f'] = Ψ*(f) - Ψ*(f') - ⟪D_f Ψ*(f'), f - f'⟫`,
defined via `TauCeti.Manifold.duallyFlatDivergence` on `φ`. -/
def forceBregman (φ : E → ℝ) (f f' : E) : ℝ :=
  TauCeti.Manifold.duallyFlatDivergence φ f' f

theorem forceBregman_def (φ : E → ℝ) (f f' : E) :
    forceBregman φ f f' = TauCeti.Manifold.duallyFlatDivergence φ f' f := by
  rw [forceBregman]

/-- Symmetrized flux-space Bregman divergence `D^{J, sym}[j ‖ j'] = (1/2)(D^J[j ‖ j'] +
D^J[j' ‖ j])`. -/
def symmFluxBregman (φ : E → ℝ) (j j' : E) : ℝ :=
  (1 / 2 : ℝ) * (fluxBregman φ j j' + fluxBregman φ j' j)

theorem symmFluxBregman_def (φ : E → ℝ) (j j' : E) :
    symmFluxBregman φ j j' = (1 / 2 : ℝ) * (fluxBregman φ j j' + fluxBregman φ j' j) := by
  rw [symmFluxBregman]

end BregmanComplete

section BregmanAndMetricsGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mixed Bregman divergence `D[j ‖ f'] = Ψ(j) + Ψ*(f') - ⟪j, f'⟫` quantifying the Young-Fenchel
gap. -/
def mixedBregman (φ : E → ℝ) (j f' : E) : ℝ :=
  legendreDual φ j + φ f' - ⟪j, f'⟫_ℝ

theorem mixedBregman_def (φ : E → ℝ) (j f' : E) :
    mixedBregman φ j f' = legendreDual φ j + φ f' - ⟪j, f'⟫_ℝ := by
  rw [mixedBregman]

@[simp, grind =]
theorem mixedBregman_apply (φ : E → ℝ) (j f' : E) :
    mixedBregman φ j f' = legendreDual φ j + φ f' - ⟪j, f'⟫_ℝ := by
  rw [mixedBregman]

/-- Flux-space Fisher-Riemannian metric bilinear map `g^J_j = D²Ψ(j)` defined via
`TauCeti.Manifold.hessianMetricBilin`. -/
def fluxMetricBilin (φ : E → ℝ) (j : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  TauCeti.Manifold.hessianMetricBilin (legendreDual φ) j

theorem fluxMetricBilin_def (φ : E → ℝ) (j : E) :
    fluxMetricBilin φ j = TauCeti.Manifold.hessianMetricBilin (legendreDual φ) j := by
  rw [fluxMetricBilin]

/-- Flux-space Fisher-Riemannian metric scalar form `g^J_j(u, v)`. -/
def fluxMetricForm (φ : E → ℝ) (j u v : E) : ℝ :=
  TauCeti.Manifold.hessianMetricForm (legendreDual φ) j u v

theorem fluxMetricForm_def (φ : E → ℝ) (j u v : E) :
    fluxMetricForm φ j u v = TauCeti.Manifold.hessianMetricForm (legendreDual φ) j u v := by
  rw [fluxMetricForm]

@[simp, grind =]
theorem fluxMetricBilin_apply (φ : E → ℝ) (j u v : E) :
    fluxMetricBilin φ j u v = fluxMetricForm φ j u v := by
  rw [fluxMetricBilin_def, fluxMetricForm_def, TauCeti.Manifold.hessianMetricBilin_apply]

/-- Squared Fisher-Riemannian norm `‖u‖²_{g^J_j} = g^J_j(u, u)` (relative precision at `u = j`). -/
def fluxMetricNormSq (φ : E → ℝ) (j u : E) : ℝ :=
  fluxMetricForm φ j u u

theorem fluxMetricNormSq_def (φ : E → ℝ) (j u : E) :
    fluxMetricNormSq φ j u = fluxMetricForm φ j u u := by
  rw [fluxMetricNormSq]

/-- Fisher-Riemannian seminorm/norm `‖u‖_{g^J_j} = √(g^J_j(u, u))`. -/
def fluxMetricNorm (φ : E → ℝ) (j u : E) : ℝ :=
  Real.sqrt (fluxMetricNormSq φ j u)

theorem fluxMetricNorm_def (φ : E → ℝ) (j u : E) :
    fluxMetricNorm φ j u = Real.sqrt (fluxMetricNormSq φ j u) := by
  rw [fluxMetricNorm]

/-- Force-space Fisher-Riemannian metric bilinear map `g^F_f = D²Ψ*(f)` defined via
`TauCeti.Manifold.hessianMetricBilin`. -/
def forceMetricBilin (φ : E → ℝ) (f : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  TauCeti.Manifold.hessianMetricBilin φ f

theorem forceMetricBilin_def (φ : E → ℝ) (f : E) :
    forceMetricBilin φ f = TauCeti.Manifold.hessianMetricBilin φ f := by
  rw [forceMetricBilin]

/-- Force-space Fisher-Riemannian metric scalar form `g^F_f(u, v)`. -/
def forceMetricForm (φ : E → ℝ) (f u v : E) : ℝ :=
  TauCeti.Manifold.hessianMetricForm φ f u v

theorem forceMetricForm_def (φ : E → ℝ) (f u v : E) :
    forceMetricForm φ f u v = TauCeti.Manifold.hessianMetricForm φ f u v := by
  rw [forceMetricForm]

@[simp, grind =]
theorem forceMetricBilin_apply (φ : E → ℝ) (f u v : E) :
    forceMetricBilin φ f u v = forceMetricForm φ f u v := by
  rw [forceMetricBilin_def, forceMetricForm_def, TauCeti.Manifold.hessianMetricBilin_apply]

end BregmanAndMetricsGeneral

/-! ### 2. Finite Oriented Hypergraphs, Discrete Divergence/Gradient, and Dual Slices -/

section Hypergraph

/-- A finite oriented hypergraph `H = (V, E)` with integer-valued head and tail incidence maps
`head, tail : E → V → ℤ`. -/
@[ext]
structure OrientedHypergraph (V E : Type*) where
  /-- Integer head multiplicity `h(e, v)` of vertex `v` in edge `e`. -/
  head : E → V → ℤ
  /-- Integer tail multiplicity `t(e, v)` of vertex `v` in edge `e`. -/
  tail : E → V → ℤ

namespace OrientedHypergraph

variable {V E : Type*}

/-- Matrix `[div_H]_{v, e} = t(e, v) - h(e, v)` of the discrete divergence operator. -/
def divMatrix (H : OrientedHypergraph V E) : Matrix V E ℝ :=
  Matrix.of fun v e ↦ (H.tail e v : ℝ) - (H.head e v : ℝ)

theorem divMatrix_def (H : OrientedHypergraph V E) :
    H.divMatrix = Matrix.of fun v e ↦ (H.tail e v : ℝ) - (H.head e v : ℝ) := by
  rw [divMatrix]

@[simp, grind =]
theorem divMatrix_apply (H : OrientedHypergraph V E) (v : V) (e : E) :
    H.divMatrix v e = (H.tail e v : ℝ) - (H.head e v : ℝ) := by
  rw [divMatrix, Matrix.of_apply]

/-- Matrix `[grad_H]_{e, v} = h(e, v) - t(e, v)` of the discrete gradient operator. -/
def gradMatrix (H : OrientedHypergraph V E) : Matrix E V ℝ :=
  Matrix.of fun e v ↦ (H.head e v : ℝ) - (H.tail e v : ℝ)

theorem gradMatrix_def (H : OrientedHypergraph V E) :
    H.gradMatrix = Matrix.of fun e v ↦ (H.head e v : ℝ) - (H.tail e v : ℝ) := by
  rw [gradMatrix]

@[simp, grind =]
theorem gradMatrix_apply (H : OrientedHypergraph V E) (e : E) (v : V) :
    H.gradMatrix e v = (H.head e v : ℝ) - (H.tail e v : ℝ) := by
  rw [gradMatrix, Matrix.of_apply]

@[simp]
theorem transpose_gradMatrix (H : OrientedHypergraph V E) :
    Matrix.transpose H.gradMatrix = -H.divMatrix := by
  ext v e
  simp [gradMatrix_apply, divMatrix_apply]

/-- Discrete divergence operator `div_H : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ V` defined by
`(div_H j)_v = ∑_e (t(e, v) - h(e, v)) j_e`. -/
def divH [Fintype E] (H : OrientedHypergraph V E) :
    EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun j := WithLp.toLp 2 fun v ↦ ∑ e : E, ((H.tail e v : ℝ) - (H.head e v : ℝ)) * j e
  map_add' j₁ j₂ := by
    ext v
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c j := by
    ext v
    simp [mul_left_comm, Finset.mul_sum]

@[simp, grind =]
theorem divH_apply [Fintype E] (H : OrientedHypergraph V E) (j : EuclideanSpace ℝ E) (v : V) :
    H.divH j v = ∑ e : E, ((H.tail e v : ℝ) - (H.head e v : ℝ)) * j e := by
  rw [divH]; rfl

/-- Discrete gradient operator `grad_H : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ E` defined by
`(grad_H μ)_e = ∑_v (h(e, v) - t(e, v)) μ_v`. -/
def gradH [Fintype V] (H : OrientedHypergraph V E) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun μ := WithLp.toLp 2 fun e ↦ ∑ v : V, ((H.head e v : ℝ) - (H.tail e v : ℝ)) * μ v
  map_add' μ₁ μ₂ := by
    ext e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c μ := by
    ext e
    simp [mul_left_comm, Finset.mul_sum]

@[simp, grind =]
theorem gradH_apply [Fintype V] (H : OrientedHypergraph V E) (μ : EuclideanSpace ℝ V) (e : E) :
    H.gradH μ e = ∑ v : V, ((H.head e v : ℝ) - (H.tail e v : ℝ)) * μ v := by
  rw [gradH]; rfl

/-- Inner-product integration by parts `⟪j, grad_H μ⟫ = ⟪-div_H j, μ⟫` on the hypergraph. -/
theorem inner_gradH_right [Fintype V] [Fintype E] (H : OrientedHypergraph V E)
    (j : EuclideanSpace ℝ E) (μ : EuclideanSpace ℝ V) :
    ⟪j, H.gradH μ⟫_ℝ = ⟪-H.divH j, μ⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, gradH_apply,
    PiLp.neg_apply, divH_apply, Finset.sum_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Inner-product integration by parts `⟪div_H j, μ⟫ = -⟪j, grad_H μ⟫`. -/
theorem inner_divH_left [Fintype V] [Fintype E] (H : OrientedHypergraph V E)
    (j : EuclideanSpace ℝ E) (μ : EuclideanSpace ℝ V) :
    ⟪H.divH j, μ⟫_ℝ = -⟪j, H.gradH μ⟫_ℝ := by
  rw [H.inner_gradH_right, inner_neg_left, neg_neg]

/-- Negative adjoint duality `div_H = -grad_H*` (`LinearMap.adjoint H.gradH = -H.divH`). -/
@[simp]
theorem adjoint_gradH [Fintype V] [Fintype E] (H : OrientedHypergraph V E) :
    LinearMap.adjoint H.gradH = -H.divH := by
  refine LinearMap.ext fun j ↦ ext_inner_right ℝ fun μ ↦ ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, ← H.inner_gradH_right]

/-- Negative adjoint duality `grad_H = -div_H*` (`LinearMap.adjoint H.divH = -H.gradH`). -/
@[simp]
theorem adjoint_divH [Fintype V] [Fintype E] (H : OrientedHypergraph V E) :
    LinearMap.adjoint H.divH = -H.gradH := by
  have h := congrArg LinearMap.adjoint H.adjoint_gradH
  rw [LinearMap.adjoint_adjoint, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Orthogonal complement `(img grad_H)ᗮ = ker div_H`. -/
@[simp]
theorem orthogonal_range_gradH [Fintype V] [Fintype E] (H : OrientedHypergraph V E) :
    (LinearMap.range H.gradH)ᗮ = LinearMap.ker H.divH := by
  ext j
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hj
    rw [LinearMap.mem_ker]
    apply ext_inner_right ℝ
    intro μ
    rw [inner_zero_left, H.inner_divH_left, real_inner_comm, hj _ ⟨μ, rfl⟩, neg_zero]
  · intro hj f ⟨μ, hμ⟩
    subst hμ
    rw [LinearMap.mem_ker] at hj
    rw [real_inner_comm, H.inner_gradH_right, hj, neg_zero, inner_zero_left]

/-- Orthogonal complement `(ker div_H)ᗮ = img grad_H`. -/
@[simp]
theorem orthogonal_ker_divH [Fintype V] [Fintype E] (H : OrientedHypergraph V E) :
    (LinearMap.ker H.divH)ᗮ = LinearMap.range H.gradH := by
  rw [← H.orthogonal_range_gradH, Submodule.orthogonal_orthogonal]

/-- Orthogonality `⟪j, f⟫ = 0` for every cycle flux `j ∈ ker div_H` and boundary force
`f ∈ img grad_H`. -/
theorem inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH [Fintype V] [Fintype E]
    (H : OrientedHypergraph V E) {j f : EuclideanSpace ℝ E} (hj : j ∈ LinearMap.ker H.divH)
    (hf : f ∈ LinearMap.range H.gradH) :
    ⟪j, f⟫_ℝ = 0 := by
  rw [← H.orthogonal_range_gradH] at hj
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hj f hf

/-- Isoperturbation slice `F^b_x(f) = {f' | f - f' ∈ img grad_H}` on the force space. -/
def isoPerturbationForce [Fintype V] (H : OrientedHypergraph V E) (f : EuclideanSpace ℝ E) :
    Set (EuclideanSpace ℝ E) :=
  {f' | f - f' ∈ LinearMap.range H.gradH}

@[simp, grind =]
theorem mem_isoPerturbationForce_iff [Fintype V] (H : OrientedHypergraph V E)
    (f f' : EuclideanSpace ℝ E) :
    f' ∈ H.isoPerturbationForce f ↔ f - f' ∈ LinearMap.range H.gradH := by
  rw [isoPerturbationForce, Set.mem_ofPred_eq]

/-- Isovelocity slice `F^c_x(f) = {f' | D_f Ψ*(x, f) - D_f Ψ*(x, f') ∈ ker div_H}` on the force
space. -/
def isoVelocityForce [Fintype E] (H : OrientedHypergraph V E) (φ : EuclideanSpace ℝ E → ℝ)
    (f : EuclideanSpace ℝ E) : Set (EuclideanSpace ℝ E) :=
  {f' | fluxMap φ f - fluxMap φ f' ∈ LinearMap.ker H.divH}

@[simp, grind =]
theorem mem_isoVelocityForce_iff [Fintype E] (H : OrientedHypergraph V E)
    (φ : EuclideanSpace ℝ E → ℝ) (f f' : EuclideanSpace ℝ E) :
    f' ∈ H.isoVelocityForce φ f ↔ fluxMap φ f - fluxMap φ f' ∈ LinearMap.ker H.divH := by
  rw [isoVelocityForce, Set.mem_ofPred_eq]

/-- Isovelocity slice `J^c_x(j) = {j' | j - j' ∈ ker div_H}` on the flux space. -/
def isoVelocityFlux [Fintype E] (H : OrientedHypergraph V E) (j : EuclideanSpace ℝ E) :
    Set (EuclideanSpace ℝ E) :=
  {j' | j - j' ∈ LinearMap.ker H.divH}

@[simp, grind =]
theorem mem_isoVelocityFlux_iff [Fintype E] (H : OrientedHypergraph V E)
    (j j' : EuclideanSpace ℝ E) :
    j' ∈ H.isoVelocityFlux j ↔ j - j' ∈ LinearMap.ker H.divH := by
  rw [isoVelocityFlux, Set.mem_ofPred_eq]

/-- Isoperturbation slice `J^b_x(j) = {j' | D_j Ψ(x, j) - D_j Ψ(x, j') ∈ img grad_H}` on the flux
space. -/
def isoPerturbationFlux [Fintype V] [Fintype E] (H : OrientedHypergraph V E)
    (φ : EuclideanSpace ℝ E → ℝ) (j : EuclideanSpace ℝ E) : Set (EuclideanSpace ℝ E) :=
  {j' | forceMap φ j - forceMap φ j' ∈ LinearMap.range H.gradH}

@[simp, grind =]
theorem mem_isoPerturbationFlux_iff [Fintype V] [Fintype E] (H : OrientedHypergraph V E)
    (φ : EuclideanSpace ℝ E → ℝ) (j j' : EuclideanSpace ℝ E) :
    j' ∈ H.isoPerturbationFlux φ j ↔ forceMap φ j - forceMap φ j' ∈ LinearMap.range H.gradH := by
  rw [isoPerturbationFlux, Set.mem_ofPred_eq]

end OrientedHypergraph

end Hypergraph

/-! ### 3. Gradient Flow Systems and Perturbed Hypergraph Systems -/

section Systems

/-- A basic gradient flow system `(X, R*, E)` on an open domain `stateSet ⊆ E` of a real inner
product space `E`. -/
structure GradientFlowSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Open state-space domain `X ⊆ E`. -/
  stateSet : Set E
  /-- Openness of `stateSet`. -/
  isOpen_stateSet : IsOpen stateSet
  /-- Dual dissipation potential `R*(x, μ)` on cotangent/force fibers. -/
  dualPot : E → E → ℝ
  /-- Fiberwise dissipation-potential properties on `stateSet`. -/
  isDissipation : ∀ x ∈ stateSet, IsDissipationPotential (dualPot x)
  /-- Driving functional `E : X → ℝ` (energy or negative entropy). -/
  energy : E → ℝ

namespace GradientFlowSystem

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primal dissipation potential `R(x, v)` (`legendreDual (G.dualPot x) v`). -/
def primalPot (G : GradientFlowSystem E) (x v : E) : ℝ :=
  legendreDual (G.dualPot x) v

theorem primalPot_def (G : GradientFlowSystem E) (x v : E) :
    G.primalPot x v = legendreDual (G.dualPot x) v := by
  rw [primalPot]

@[simp, grind =]
theorem primalPot_apply (G : GradientFlowSystem E) (x v : E) :
    G.primalPot x v = legendreDual (G.dualPot x) v := by
  rw [primalPot]

end General

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Thermodynamic force `-∇E(x)` (`-D_x E(x)`). -/
def thermoForce (G : GradientFlowSystem E) (x : E) : E :=
  -gradient G.energy x

theorem thermoForce_def (G : GradientFlowSystem E) (x : E) :
    G.thermoForce x = -gradient G.energy x := by
  rw [thermoForce]

@[simp, grind =]
theorem thermoForce_apply (G : GradientFlowSystem E) (x : E) :
    G.thermoForce x = -gradient G.energy x := by
  rw [thermoForce]

/-- Instantaneous dissipation rate `σ(x, v) = R(x, v) + R*(x, -∇E(x))`. -/
def dissipationRate (G : GradientFlowSystem E) (x v : E) : ℝ :=
  G.primalPot x v + G.dualPot x (G.thermoForce x)

theorem dissipationRate_def (G : GradientFlowSystem E) (x v : E) :
    G.dissipationRate x v = G.primalPot x v + G.dualPot x (G.thermoForce x) := by
  rw [dissipationRate]

@[simp, grind =]
theorem dissipationRate_apply (G : GradientFlowSystem E) (x v : E) :
    G.dissipationRate x v = G.primalPot x v + G.dualPot x (G.thermoForce x) := by
  rw [dissipationRate]

/-- Total dissipation functional `Σ[x(·)] = ∫_0^T (R(x, x') + R*(x, -∇E(x))) dt`. -/
def totalDissipation (G : GradientFlowSystem E) (x : ℝ → E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, G.dissipationRate (x t) (deriv x t)

theorem totalDissipation_def (G : GradientFlowSystem E) (x : ℝ → E) (T : ℝ) :
    G.totalDissipation x T = ∫ t in (0 : ℝ)..T, G.dissipationRate (x t) (deriv x t) := by
  rw [totalDissipation]

end Complete

end GradientFlowSystem

/-- An unperturbed gradient flow system `(X, Ψ*, E, H)` on a finite oriented hypergraph `H`. -/
structure HypergraphGradientFlowSystem (V E : Type*) [Fintype V] [Fintype E] where
  /-- Open state-space domain `X ⊆ ℝ^V` (e.g. the positive orthant `ℝ^V_{>0}`). -/
  stateSet : Set (EuclideanSpace ℝ V)
  /-- Openness of `stateSet`. -/
  isOpen_stateSet : IsOpen stateSet
  /-- Underlying finite oriented hypergraph `H = (V, E)`. -/
  hypergraph : OrientedHypergraph V E
  /-- Dual dissipation potential `Ψ*(x, f)` on the force bundle `X × ℝ^E`. -/
  dualPot : EuclideanSpace ℝ V → EuclideanSpace ℝ E → ℝ
  /-- Fiberwise dissipation-potential axioms for every `x ∈ stateSet`. -/
  isDissipation : ∀ x ∈ stateSet, IsDissipationPotential (dualPot x)
  /-- Joint continuity of `Ψ*` on `stateSet × ℝ^E`. -/
  continuous_dualPot :
    Continuous (fun p : stateSet × EuclideanSpace ℝ E ↦ dualPot p.1.1 p.2)
  /-- Joint continuity of `(x, f) ↦ D_f Ψ*(x, f)` on `stateSet × ℝ^E`. -/
  continuous_fluxMap :
    Continuous (fun p : stateSet × EuclideanSpace ℝ E ↦ fluxMap (dualPot p.1.1) p.2)
  /-- Driving functional `E : ℝ^V → ℝ`. -/
  energy : EuclideanSpace ℝ V → ℝ

namespace HypergraphGradientFlowSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Primal dissipation potential `Ψ(x, j)` on the flux bundle. -/
def primalPot (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  legendreDual (S.dualPot x) j

@[simp, grind =]
theorem primalPot_apply (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    S.primalPot x j = legendreDual (S.dualPot x) j := by
  rw [primalPot]

/-- Unperturbed edge driving force `grad_H[-∇E(x)]`. -/
def drivingForce (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ E :=
  S.hypergraph.gradH (-gradient S.energy x)

@[simp, grind =]
theorem drivingForce_apply (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V) :
    S.drivingForce x = S.hypergraph.gradH (-gradient S.energy x) := by
  rw [drivingForce]

/-- Unperturbed dissipation rate `σ(x, j) = Ψ(x, j) + Ψ*(x, grad_H[-∇E(x)])`. -/
def dissipationRate (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  S.primalPot x j + S.dualPot x (S.drivingForce x)

theorem dissipationRate_def (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    S.dissipationRate x j = S.primalPot x j + S.dualPot x (S.drivingForce x) := by
  rw [dissipationRate]

@[simp, grind =]
theorem dissipationRate_apply (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    S.dissipationRate x j = S.primalPot x j + S.dualPot x (S.drivingForce x) := by
  rw [dissipationRate]

/-- Unperturbed macroscopic constitutive flux `j_x = D_f Ψ*(x, grad_H[-∇E(x)])`. -/
def unperturbedFlux (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ E :=
  fluxMap (S.dualPot x) (S.drivingForce x)

theorem unperturbedFlux_def (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V) :
    S.unperturbedFlux x = fluxMap (S.dualPot x) (S.drivingForce x) := by
  rw [unperturbedFlux]

@[simp, grind =]
theorem unperturbedFlux_apply (S : HypergraphGradientFlowSystem V E) (x : EuclideanSpace ℝ V) :
    S.unperturbedFlux x = fluxMap (S.dualPot x) (S.drivingForce x) := by
  rw [unperturbedFlux]

/-- Unperturbed time-integrated dissipation `Σ[(x, j)(·)] = ∫_0^T σ(x(t), j(t)) dt`. -/
def totalDissipation (S : HypergraphGradientFlowSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, S.dissipationRate (x t) (j t)

theorem totalDissipation_def (S : HypergraphGradientFlowSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) :
    S.totalDissipation x j T = ∫ t in (0 : ℝ)..T, S.dissipationRate (x t) (j t) := by
  rw [totalDissipation]

end HypergraphGradientFlowSystem

/-- A perturbed gradient flow system `(X, Ψ*, E, H, f^{ext})` on a finite oriented hypergraph `H`
driven out of equilibrium by an external force field `extForce : ℝ^V → ℝ^E`. -/
structure PerturbedHypergraphSystem (V E : Type*) [Fintype V] [Fintype E]
    extends HypergraphGradientFlowSystem V E where
  /-- State-dependent external force section `f^{ext}_x ∈ ℝ^E`. -/
  extForce : EuclideanSpace ℝ V → EuclideanSpace ℝ E

namespace PerturbedHypergraphSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Total perturbed thermodynamic force `f_x = grad_H[-∇E(x)] + f^{ext}_x`. -/
def totalForce (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ E :=
  P.drivingForce x + P.extForce x

theorem totalForce_def (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V) :
    P.totalForce x = P.drivingForce x + P.extForce x := by
  rw [totalForce]

@[simp, grind =]
theorem totalForce_apply (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V) :
    P.totalForce x = P.drivingForce x + P.extForce x := by
  rw [totalForce]

/-- Macroscopic constitutive flux `j_x = D_f Ψ*(x, grad_H[-∇E(x)] + f^{ext}_x)`. -/
def constitutiveFlux (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ E :=
  fluxMap (P.dualPot x) (P.totalForce x)

@[simp, grind =]
theorem constitutiveFlux_apply (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V) :
    P.constitutiveFlux x = fluxMap (P.dualPot x) (P.totalForce x) := by
  rw [constitutiveFlux]

/-- External dissipation rate contribution `σ^{ext}(x, j) = ⟪j, f^{ext}_x⟫`. -/
def extDissipationRate (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  ⟪j, P.extForce x⟫_ℝ

@[simp, grind =]
theorem extDissipationRate_apply (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    P.extDissipationRate x j = ⟪j, P.extForce x⟫_ℝ := by
  rw [extDissipationRate]

/-- Perturbed dissipation rate `σ(x, j) = Ψ(x, j) + Ψ*(x, grad_H[-∇E(x)] + f^{ext}_x)`. -/
def dissipationRate (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  P.primalPot x j + P.dualPot x (P.totalForce x)

theorem dissipationRate_def (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    P.dissipationRate x j = P.primalPot x j + P.dualPot x (P.totalForce x) := by
  rw [dissipationRate]

@[simp, grind =]
theorem dissipationRate_apply (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    P.dissipationRate x j = P.primalPot x j + P.dualPot x (P.totalForce x) := by
  rw [dissipationRate]

/-- Time-integrated system dissipation `Σ[(x, j)(·)] = ∫_0^T σ(x(t), j(t)) dt`. -/
def totalDissipation (P : PerturbedHypergraphSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, P.dissipationRate (x t) (j t)

theorem totalDissipation_def (P : PerturbedHypergraphSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) :
    P.totalDissipation x j T = ∫ t in (0 : ℝ)..T, P.dissipationRate (x t) (j t) := by
  rw [totalDissipation]

/-- Time-integrated external dissipation `Σ^{ext}[(x, j)(·)] = ∫_0^T σ^{ext}(x(t), j(t)) dt`. -/
def extTotalDissipation (P : PerturbedHypergraphSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, P.extDissipationRate (x t) (j t)

theorem extTotalDissipation_def (P : PerturbedHypergraphSystem V E) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) (T : ℝ) :
    P.extTotalDissipation x j T = ∫ t in (0 : ℝ)..T, P.extDissipationRate (x t) (j t) := by
  rw [extTotalDissipation]

end PerturbedHypergraphSystem

end Systems

/-! ### 4. Quadratic Onsager Dissipation Potentials -/

section Onsager

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic Onsager dissipation potential `(1/2) * ⟪μ, M μ⟫` associated with a continuous linear
mobility operator `M : E →L[ℝ] E`. -/
def onsagerPotential (M : E →L[ℝ] E) (μ : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪μ, M μ⟫_ℝ

theorem onsagerPotential_def (M : E →L[ℝ] E) (μ : E) :
    onsagerPotential M μ = (1 / 2 : ℝ) * ⟪μ, M μ⟫_ℝ := by
  rw [onsagerPotential]

@[simp, grind =]
theorem onsagerPotential_apply (M : E →L[ℝ] E) (μ : E) :
    onsagerPotential M μ = (1 / 2 : ℝ) * ⟪μ, M μ⟫_ℝ := by
  rw [onsagerPotential]

/-- For a symmetric continuous linear operator `M`, `onsagerPotential M` has gradient `M μ`. -/
theorem hasGradientAt_onsagerPotential [CompleteSpace E] {M : E →L[ℝ] E}
    (hsymm : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) (μ : E) :
    HasGradientAt (onsagerPotential M) (M μ) μ := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  set C := max ‖M‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Metric.ball_mem_nhds μ (div_pos (mul_pos two_pos hε) hC_pos)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hid : onsagerPotential M x - onsagerPotential M μ - ⟪M μ, x - μ⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x - μ, M (x - μ)⟫_ℝ := by
    have h1 : ⟪μ, M x⟫_ℝ = ⟪M μ, x⟫_ℝ := (hsymm μ x).symm
    have h2 : ⟪x, M μ⟫_ℝ = ⟪M μ, x⟫_ℝ := real_inner_comm (M μ) x
    have h3 : ⟪M μ, μ⟫_ℝ = ⟪μ, M μ⟫_ℝ := hsymm μ μ
    simp only [onsagerPotential_apply, map_sub, inner_sub_left, inner_sub_right, h1, h2, h3]
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪x - μ, M (x - μ)⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (‖x - μ‖ * ‖M (x - μ)‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖x - μ‖ * (C * ‖x - μ‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans (M.le_opNorm _)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _))
          (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖x - μ‖ * (C * (2 * ε / C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx.le hC_pos.le) (norm_nonneg _)) (by positivity)
    _ = ε * ‖x - μ‖ := by field_simp [hC_pos.ne']

/-- Onsager linear force-flux reciprocity: `fluxMap (onsagerPotential M) μ = M μ`. -/
theorem fluxMap_onsagerPotential [CompleteSpace E] {M : E →L[ℝ] E}
    (hsymm : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) (μ : E) :
    fluxMap (onsagerPotential M) μ = M μ := by
  rw [fluxMap_apply]
  exact (hasGradientAt_onsagerPotential hsymm μ).gradient

/-- A symmetric positive-definite linear mobility operator `M` on a finite-dimensional real inner
product space defines a valid `IsDissipationPotential`. -/
theorem isDissipationPotential_onsagerPotential [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hsymm : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ)
    (hpos : ∀ μ : E, μ ≠ 0 → 0 < ⟪μ, M μ⟫_ℝ) :
    IsDissipationPotential (onsagerPotential M) := by
  refine ⟨?_, ?_, fun f ↦ by simp [onsagerPotential_apply], by simp [onsagerPotential_apply], ?_⟩
  · refine ⟨convex_univ, fun μ₁ _ μ₂ _ hne a b ha hb hab ↦ ?_⟩
    have hdiff_pos : 0 < ⟪μ₁ - μ₂, M (μ₁ - μ₂)⟫_ℝ := hpos _ (sub_ne_zero.mpr hne)
    have h12 : ⟪μ₂, M μ₁⟫_ℝ = ⟪μ₁, M μ₂⟫_ℝ := (real_inner_comm (M μ₁) μ₂).trans (hsymm μ₁ μ₂)
    have hb' : b = 1 - a := by linarith
    have hexpand : a * onsagerPotential M μ₁ + b * onsagerPotential M μ₂ -
        onsagerPotential M (a • μ₁ + b • μ₂) =
        (1 / 2 : ℝ) * a * b * ⟪μ₁ - μ₂, M (μ₁ - μ₂)⟫_ℝ := by
      simp only [onsagerPotential_apply, map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left, inner_sub_right,
        map_sub, h12, hb']
      ring
    simp only [smul_eq_mul]
    have : 0 < (1 / 2 : ℝ) * a * b * ⟪μ₁ - μ₂, M (μ₁ - μ₂)⟫_ℝ := by positivity
    linarith
  · rw [isOneCoercive_iff]
    intro c
    by_cases hNontriv : ∃ v : E, v ≠ 0
    · obtain ⟨v₀, hv₀⟩ := hNontriv
      have hsp_ne : (Metric.sphere (0 : E) 1).Nonempty :=
        ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
      have hq_cont : Continuous (fun μ : E ↦ ⟪μ, M μ⟫_ℝ) := continuous_id.inner M.continuous
      obtain ⟨u₀, hu₀_sp, hu₀_min⟩ :=
        (isCompact_sphere (0 : E) 1).exists_isMinOn hsp_ne hq_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        simp [h0] at hu₀_sp
      set m := ⟪u₀, M u₀⟫_ℝ
      have hm_pos : 0 < m := hpos u₀ hu₀_ne
      refine ⟨max (2 * |c| / m) 1, fun y hy ↦ ?_⟩
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hy)
      have hmin_y : m ≤ ⟪‖y‖⁻¹ • y, M (‖y‖⁻¹ • y)⟫_ℝ :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hy_pos.ne'])
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hmin_y
      have hquad : m * ‖y‖ ^ 2 ≤ ⟪y, M y⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_right hmin_y (sq_nonneg ‖y‖)
        have hsimp : ‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, M y⟫_ℝ) * ‖y‖ ^ 2 = ⟪y, M y⟫_ℝ := by
          field_simp [hy_pos.ne']
        rwa [hsimp] at hmul
      have h1 : 2 * |c| ≤ m * ‖y‖ := by
        have := mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hy) hm_pos.le
        linarith [mul_div_cancel₀ (2 * |c|) hm_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
      rw [onsagerPotential_apply]
      nlinarith [le_abs_self c]
    · push Not at hNontriv
      refine ⟨1, fun y hy ↦ ?_⟩
      rw [hNontriv y, norm_zero] at hy
      linarith
  · exact contDiff_const.mul ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
      (contDiff_id.prodMk M.contDiff))

end Onsager

end Papers.arxiv_2510_27268
