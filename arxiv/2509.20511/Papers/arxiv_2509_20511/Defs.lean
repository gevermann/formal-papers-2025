module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for arXiv:2509.20511

Core operators, nonlinear operator norms, the convex uniform denoiser, low-rank Gaussian mixture
model (LR-GMM) posterior weights, approximate projections, subspace frontiers, gap functionals,
and experimental noise schedules for Oscar Leong and Yann Traonmilin,
*A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm*
(`arXiv:2509.20511v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ## GPGD-VP Iterations -/

section GPGDVP

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The preconditioned normal operator `μ A^* A` appearing in the GPGD-VP iteration. -/
noncomputable def gpgdOperator (A : E →L[ℝ] F) (μ : ℝ) : E →L[ℝ] E :=
  μ • ((ContinuousLinearMap.adjoint A).comp A)

/-- Definitional equation for `gpgdOperator`. -/
theorem gpgdOperator_def (A : E →L[ℝ] F) (μ : ℝ) :
    gpgdOperator A μ = μ • ((ContinuousLinearMap.adjoint A).comp A) := by rfl

/-- Application formula for `gpgdOperator`. -/
@[simp] theorem gpgdOperator_apply (A : E →L[ℝ] F) (μ : ℝ) (x : E) :
    gpgdOperator A μ x = μ • (ContinuousLinearMap.adjoint A) (A x) := by rfl

/-- GPGD-VP iterates `x_{n+1} = P_n(x_n) - μ A^* (A P_n(x_n) - y)`. -/
noncomputable def gpgdVPIterates (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) (y : F) (x₀ : E) :
    ℕ → E
  | 0 => x₀
  | n + 1 =>
      let z := P n (gpgdVPIterates P A μ y x₀ n)
      z - μ • (ContinuousLinearMap.adjoint A) (A z - y)

/-- Initial iterate of GPGD-VP. -/
@[simp] theorem gpgdVPIterates_zero (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) (y : F) (x₀ : E) :
    gpgdVPIterates P A μ y x₀ 0 = x₀ := by rfl

/-- One-step recurrence for GPGD-VP iterates. -/
@[simp] theorem gpgdVPIterates_succ (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) (y : F) (x₀ : E)
    (n : ℕ) :
    gpgdVPIterates P A μ y x₀ (n + 1) =
      P n (gpgdVPIterates P A μ y x₀ n) -
        μ • (ContinuousLinearMap.adjoint A) (A (P n (gpgdVPIterates P A μ y x₀ n)) - y) := by rfl

/-- Error recurrence for noiseless GPGD-VP iterates with `y = A xHat`. -/
theorem gpgdVPIterates_succ_sub (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) {y : F} {xHat : E}
    (hy : y = A xHat) (x₀ : E) (n : ℕ) :
    gpgdVPIterates P A μ y x₀ (n + 1) - xHat =
      (ContinuousLinearMap.id ℝ E - μ • ((ContinuousLinearMap.adjoint A).comp A))
        (P n (gpgdVPIterates P A μ y x₀ n) - xHat) := by
  subst hy
  rw [gpgdVPIterates_succ]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, map_sub, smul_sub]
  abel

/-- Error recurrence for noiseless GPGD-VP iterates written via `gpgdOperator`. -/
theorem gpgdVPIterates_succ_sub_op (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) {y : F} {xHat : E}
    (hy : y = A xHat) (x₀ : E) (n : ℕ) :
    gpgdVPIterates P A μ y x₀ (n + 1) - xHat =
      (ContinuousLinearMap.id ℝ E - gpgdOperator A μ)
        (P n (gpgdVPIterates P A μ y x₀ n) - xHat) := by
  rw [gpgdOperator_def]; exact gpgdVPIterates_succ_sub P A μ hy x₀ n

end GPGDVP

/-! ## Operator Norms for Nonlinear Maps -/

section NonlinearOpNorms

variable {E : Type*} [NormedAddCommGroup E]

/-- Unit-sphere supremum norm `sup_{‖x‖ = 1} ‖f x‖` for a (possibly nonlinear) map `f : E → E`. -/
noncomputable def unitSphereOpNorm (f : E → E) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' Metric.sphere (0 : E) 1)

/-- Definitional equation for `unitSphereOpNorm`. -/
theorem unitSphereOpNorm_def (f : E → E) :
    unitSphereOpNorm f = sSup ((fun x ↦ ‖f x‖) '' Metric.sphere (0 : E) 1) := by rfl

/-- `unitSphereOpNorm f` is always nonnegative. -/
theorem unitSphereOpNorm_nonneg (f : E → E) : 0 ≤ unitSphereOpNorm f := by
  rw [unitSphereOpNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg (f x))

/-- Pointwise bound on the unit sphere from `unitSphereOpNorm`. -/
theorem norm_le_unitSphereOpNorm {f : E → E} {x : E} (hx : ‖x‖ = 1)
    (hb : BddAbove ((fun z ↦ ‖f z‖) '' Metric.sphere (0 : E) 1)) : ‖f x‖ ≤ unitSphereOpNorm f := by
  rw [unitSphereOpNorm_def]
  exact le_csSup hb ⟨x, by simpa [Metric.mem_sphere] using hx, rfl⟩

/-- Upper bound on `unitSphereOpNorm f` from a uniform bound on the unit sphere. -/
theorem unitSphereOpNorm_le_of_bound {f : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : E, ‖x‖ = 1 → ‖f x‖ ≤ C) : unitSphereOpNorm f ≤ C := by
  rw [unitSphereOpNorm_def]
  exact Real.sSup_le
    (by rintro _ ⟨x, hx, rfl⟩; exact hf x (by simpa [Metric.mem_sphere] using hx)) hC

/-- Restricted radial operator norm `sup_{x ∈ S \ {0}} ‖f x‖ / ‖x‖`. -/
noncomputable def radialOpNormOn (S : Set E) (f : E → E) : ℝ :=
  sSup ((fun x ↦ ‖f x‖ / ‖x‖) '' (S \ {0}))

/-- Definitional equation for `radialOpNormOn`. -/
theorem radialOpNormOn_def (S : Set E) (f : E → E) :
    radialOpNormOn S f = sSup ((fun x ↦ ‖f x‖ / ‖x‖) '' (S \ {0})) := by rfl

/-- `radialOpNormOn S f` is always nonnegative. -/
theorem radialOpNormOn_nonneg (S : Set E) (f : E → E) : 0 ≤ radialOpNormOn S f := by
  rw [radialOpNormOn_def]
  exact Real.sSup_nonneg
    (by rintro _ ⟨x, -, rfl⟩; exact div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Upper bound on `radialOpNormOn S f` from a uniform bound on `S \ {0}`. -/
theorem radialOpNormOn_le_of_bound {S : Set E} {f : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ S, x ≠ 0 → ‖f x‖ / ‖x‖ ≤ C) : radialOpNormOn S f ≤ C := by
  rw [radialOpNormOn_def]
  exact Real.sSup_le
    (by rintro _ ⟨x, ⟨hxS, hx0⟩, rfl⟩; exact hf x hxS (by simpa using hx0)) hC

/-- Ratio bound `‖f x‖ / ‖x‖ ≤ radialOpNormOn S f` for nonzero `x ∈ S`. -/
theorem norm_div_le_radialOpNormOn {S : Set E} {f : E → E} {x : E} (hx : x ∈ S) (hx0 : x ≠ 0)
    (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (S \ {0}))) :
    ‖f x‖ / ‖x‖ ≤ radialOpNormOn S f := by
  rw [radialOpNormOn_def]
  exact le_csSup hb ⟨x, ⟨hx, by simpa using hx0⟩, rfl⟩

/-- Multiplicative bound `‖f x‖ ≤ radialOpNormOn S f * ‖x‖` for nonzero `x ∈ S`. -/
theorem le_radialOpNormOn_mul {S : Set E} {f : E → E} {x : E} (hx : x ∈ S) (hx0 : x ≠ 0)
    (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (S \ {0}))) : ‖f x‖ ≤ radialOpNormOn S f * ‖x‖ :=
  (div_le_iff₀ (norm_pos_iff.mpr hx0)).mp (norm_div_le_radialOpNormOn hx hx0 hb)

/-- Multiplicative bound `‖f x‖ ≤ radialOpNormOn S f * ‖x‖` for all `x ∈ S` when `f 0 = 0`. -/
theorem le_radialOpNormOn_mul_of_map_zero {S : Set E} {f : E → E} (hf0 : f 0 = 0) {x : E}
    (hx : x ∈ S) (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (S \ {0}))) :
    ‖f x‖ ≤ radialOpNormOn S f * ‖x‖ := by
  by_cases hx0 : x = 0
  · subst hx0; simp [hf0]
  · exact le_radialOpNormOn_mul hx hx0 hb

/-- Monotonicity of `radialOpNormOn` with respect to the domain set. -/
theorem radialOpNormOn_mono {S T : Set E} {f : E → E} (hST : S ⊆ T) (hS : (S \ {0}).Nonempty)
    (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (T \ {0}))) :
    radialOpNormOn S f ≤ radialOpNormOn T f := by
  rw [radialOpNormOn_def, radialOpNormOn_def]
  exact csSup_le_csSup hb (hS.image _) (Set.image_mono (Set.sdiff_subset_sdiff_left hST))

/-- Global radial operator norm `sup_{x ≠ 0} ‖f x‖ / ‖x‖`. -/
noncomputable def radialOpNorm (f : E → E) : ℝ :=
  radialOpNormOn Set.univ f

/-- Definitional equation for `radialOpNorm`. -/
theorem radialOpNorm_def (f : E → E) : radialOpNorm f = radialOpNormOn Set.univ f := by rfl

/-- `radialOpNorm f` is always nonnegative. -/
theorem radialOpNorm_nonneg (f : E → E) : 0 ≤ radialOpNorm f :=
  radialOpNormOn_nonneg Set.univ f

/-- Upper bound on `radialOpNorm f` from a uniform bound on nonzero vectors. -/
theorem radialOpNorm_le_of_bound {f : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : E, x ≠ 0 → ‖f x‖ / ‖x‖ ≤ C) : radialOpNorm f ≤ C :=
  radialOpNormOn_le_of_bound hC (fun x _ hx0 ↦ hf x hx0)

/-- Multiplicative bound `‖f x‖ ≤ radialOpNorm f * ‖x‖` for nonzero `x`. -/
theorem le_radialOpNorm_mul {f : E → E} {x : E} (hx0 : x ≠ 0)
    (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (Set.univ \ {0}))) : ‖f x‖ ≤ radialOpNorm f * ‖x‖ :=
  le_radialOpNormOn_mul (Set.mem_univ x) hx0 hb

/-- Multiplicative bound `‖f x‖ ≤ radialOpNorm f * ‖x‖` for all `x` when `f 0 = 0`. -/
theorem le_radialOpNorm_mul_of_map_zero {f : E → E} (hf0 : f 0 = 0) (x : E)
    (hb : BddAbove ((fun z ↦ ‖f z‖ / ‖z‖) '' (Set.univ \ {0}))) : ‖f x‖ ≤ radialOpNorm f * ‖x‖ :=
  le_radialOpNormOn_mul_of_map_zero hf0 (Set.mem_univ x) hb

end NonlinearOpNorms

/-! ## Convex Uniform Denoiser -/

section ConvexUniformDenoiser

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- MMSE denoiser for the uniform measure on `S` of intrinsic dimension `s` under isotropic
Gaussian noise of standard deviation `σ`. -/
noncomputable def convexUniformDenoiser (S : Set E) (s : ℕ) (σ : ℝ) (y : E) : E :=
  (∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
      ∂(Measure.euclideanHausdorffMeasure s))⁻¹ •
    ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • x
      ∂(Measure.euclideanHausdorffMeasure s)

/-- Definitional equation for `convexUniformDenoiser`. -/
theorem convexUniformDenoiser_def (S : Set E) (s : ℕ) (σ : ℝ) (y : E) :
    convexUniformDenoiser S s σ y =
      (∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
          ∂(Measure.euclideanHausdorffMeasure s))⁻¹ •
        ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • x
          ∂(Measure.euclideanHausdorffMeasure s) := by rfl

/-- Centering identity for `convexUniformDenoiser` around an arbitrary point `xStar`. -/
theorem convexUniformDenoiser_sub_eq [CompleteSpace E] {S : Set E} {s : ℕ} {σ : ℝ} {y : E}
    (xStar : E)
    (hden : ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
        ∂(Measure.euclideanHausdorffMeasure s) ≠ 0)
    (hint_num : IntegrableOn (fun x ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • x) S
        (Measure.euclideanHausdorffMeasure s))
    (hint_den : IntegrableOn (fun x ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) S
        (Measure.euclideanHausdorffMeasure s)) :
    convexUniformDenoiser S s σ y - xStar =
      (∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
          ∂(Measure.euclideanHausdorffMeasure s))⁻¹ •
        ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar)
          ∂(Measure.euclideanHausdorffMeasure s) := by
  rw [convexUniformDenoiser_def]
  have hfun : (fun x ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar)) =
      fun x ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • x -
        Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • xStar := by
    funext x; exact smul_sub _ _ _
  rw [hfun, integral_sub hint_num (hint_den.smul_const xStar), integral_smul_const, smul_sub,
    smul_smul, inv_mul_cancel₀ hden, one_smul]

end ConvexUniformDenoiser

/-! ## Low-Rank Gaussian Mixture Model (LR-GMM) Operators and Sets -/

section LRGMMMatrices

/-- Union of linear subspaces `⋃ k, S k` forming the support of a low-rank GMM. -/
def lrgmmSubspaceUnion {κ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : κ → Submodule ℝ E) : Set E :=
  ⋃ k, (S k : Set E)

/-- Definitional equation for `lrgmmSubspaceUnion`. -/
theorem lrgmmSubspaceUnion_def {κ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : κ → Submodule ℝ E) : lrgmmSubspaceUnion S = ⋃ k, (S k : Set E) := by rfl

/-- Membership characterization for `lrgmmSubspaceUnion`. -/
@[simp] theorem mem_lrgmmSubspaceUnion_iff {κ E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : κ → Submodule ℝ E} {x : E} : x ∈ lrgmmSubspaceUnion S ↔ ∃ k, x ∈ S k := by
  simp [lrgmmSubspaceUnion_def]

/-- The origin belongs to any nonempty union of subspaces. -/
theorem zero_mem_lrgmmSubspaceUnion {κ E : Type*} [Nonempty κ] [AddCommMonoid E] [Module ℝ E]
    (S : κ → Submodule ℝ E) : (0 : E) ∈ lrgmmSubspaceUnion S :=
  mem_lrgmmSubspaceUnion_iff.mpr ⟨Classical.arbitrary κ, (S _).zero_mem⟩

/-- A finite union of closed subspaces is closed. -/
theorem isClosed_lrgmmSubspaceUnion {κ E : Type*} [Finite κ] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {S : κ → Submodule ℝ E} (hS : ∀ k, IsClosed (S k : Set E)) :
    IsClosed (lrgmmSubspaceUnion S) := by
  rw [lrgmmSubspaceUnion_def]; exact isClosed_iUnion_of_finite hS

/-- Low-rank Gaussian component covariance matrix `U Uᵀ`. -/
def lrgmmCovMatrix {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U * Uᵀ

/-- Definitional equation for `lrgmmCovMatrix`. -/
theorem lrgmmCovMatrix_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    lrgmmCovMatrix U = U * Uᵀ := by rfl

/-- Noise-convolved component covariance matrix `U Uᵀ + t I`. -/
def lrgmmNoisyCovMatrix {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  U * Uᵀ + t • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equation for `lrgmmNoisyCovMatrix`. -/
theorem lrgmmNoisyCovMatrix_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (t : ℝ) :
    lrgmmNoisyCovMatrix U t = U * Uᵀ + t • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- `lrgmmCovMatrix U = U Uᵀ` is positive semidefinite. -/
theorem posSemidef_lrgmmCovMatrix {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    (lrgmmCovMatrix U).PosSemidef := by
  rw [lrgmmCovMatrix_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self U
  · have hmul : star x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hmul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- `lrgmmNoisyCovMatrix U t = U Uᵀ + t I` is positive definite for `t > 0`. -/
theorem posDef_lrgmmNoisyCovMatrix {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) {t : ℝ} (ht : 0 < t) :
    (lrgmmNoisyCovMatrix U t).PosDef := by
  rw [lrgmmNoisyCovMatrix_def, ← lrgmmCovMatrix_def, add_comm]
  exact (Matrix.PosDef.one.smul ht).add_posSemidef (posSemidef_lrgmmCovMatrix U)

end LRGMMMatrices

section LRGMMOperators

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unnormalized posterior component density `ν_k(x, t)` for an LR-GMM with orthonormal component
subspaces `S k` and mixture weights `π k` at noise variance `t > 0`. -/
noncomputable def lrgmmNu (π : κ → ℝ) (S : κ → Submodule ℝ E) (k : κ) (x : E) (t : ℝ) : ℝ :=
  let rk := Module.finrank ℝ (S k)
  let d := Module.finrank ℝ E
  π k * ((2 * Real.pi) ^ (-(d : ℝ) / 2)) * (1 + t) ^ (-(rk : ℝ) / 2) *
    t ^ (-((d - rk : ℕ) : ℝ) / 2) *
    Real.exp (-(1 / (2 * (1 + t)) * ‖(S k).starProjection x‖ ^ 2 +
      1 / (2 * t) * ‖x - (S k).starProjection x‖ ^ 2))

/-- Definitional equation for `lrgmmNu`. -/
theorem lrgmmNu_def (π : κ → ℝ) (S : κ → Submodule ℝ E) (k : κ) (x : E) (t : ℝ) :
    lrgmmNu π S k x t =
      π k * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (1 + t) ^ (-(Module.finrank ℝ (S k) : ℝ) / 2) *
        t ^ (-((Module.finrank ℝ E - Module.finrank ℝ (S k) : ℕ) : ℝ) / 2) *
        Real.exp (-(1 / (2 * (1 + t)) * ‖(S k).starProjection x‖ ^ 2 +
          1 / (2 * t) * ‖x - (S k).starProjection x‖ ^ 2)) := by rfl

/-- Positivity of `lrgmmNu` when `π k > 0` and `t > 0`. -/
theorem lrgmmNu_pos {π : κ → ℝ} (S : κ → Submodule ℝ E) {k : κ} (x : E) {t : ℝ} (hπ : 0 < π k)
    (ht : 0 < t) : 0 < lrgmmNu π S k x t := by
  rw [lrgmmNu_def]
  have h1t : 0 < 1 + t := by linarith
  positivity

/-- Nonnegativity of `lrgmmNu` when `π k ≥ 0` and `t > 0`. -/
theorem lrgmmNu_nonneg {π : κ → ℝ} (S : κ → Submodule ℝ E) {k : κ} (x : E) {t : ℝ} (hπ : 0 ≤ π k)
    (ht : 0 < t) : 0 ≤ lrgmmNu π S k x t := by
  rw [lrgmmNu_def]
  have h1t : 0 < 1 + t := by linarith
  positivity

private theorem norm_starProjection_sq_add_sub (U : Submodule ℝ E) (x : E) :
    ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hinner : ⟪U.starProjection x, x - U.starProjection x⟫ = 0 := by
    have hmem : x - U.starProjection x ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
    exact real_inner_comm (x - U.starProjection x) (U.starProjection x) ▸
      hmem (U.starProjection x) (Submodule.starProjection_apply_mem U x)
  calc ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2
      = ‖U.starProjection x + (x - U.starProjection x)‖ ^ 2 := by
        rw [norm_add_sq_real, hinner]; ring
    _ = ‖x‖ ^ 2 := by rw [add_sub_cancel]

/-- Ratio formula for `lrgmmNu` across two subspaces of equal dimension. -/
theorem lrgmmNu_div_lrgmmNu_of_finrank_eq {π : κ → ℝ} {S : κ → Submodule ℝ E} {l k : κ}
    (hr : Module.finrank ℝ (S l) = Module.finrank ℝ (S k)) (x : E) {t : ℝ} (ht : 0 < t) :
    lrgmmNu π S l x t / lrgmmNu π S k x t =
      (π l / π k) * Real.exp (-(‖x - (S l).starProjection x‖ ^ 2 -
        ‖x - (S k).starProjection x‖ ^ 2) / (2 * t * (1 + t))) := by
  rw [lrgmmNu_def, lrgmmNu_def, hr]
  have h1t_pos : 0 < 1 + t := by linarith
  set c1 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set c2 : ℝ := (1 + t) ^ (-(Module.finrank ℝ (S k) : ℝ) / 2)
  set c3 : ℝ := t ^ (-((Module.finrank ℝ E - Module.finrank ℝ (S k) : ℕ) : ℝ) / 2)
  have hc : c1 * c2 * c3 ≠ 0 := by positivity
  rw [show π l * c1 * c2 * c3 = π l * (c1 * c2 * c3) by ring,
    show π k * c1 * c2 * c3 = π k * (c1 * c2 * c3) by ring,
    mul_div_mul_comm, mul_div_mul_right _ _ hc, ← Real.exp_sub]
  congr 2
  have h1 : ‖(S l).starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖x - (S l).starProjection x‖ ^ 2 := by
    linarith [norm_starProjection_sq_add_sub (S l) x]
  have h2 : ‖(S k).starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2 := by
    linarith [norm_starProjection_sq_add_sub (S k) x]
  rw [h1, h2]
  have ht0 : t ≠ 0 := ht.ne'
  have h1t0 : 1 + t ≠ 0 := h1t_pos.ne'
  field_simp; ring

variable [Fintype κ]

/-- Normalized posterior component weight `ω_k(x, t) = ν_k(x, t) / ∑_l ν_l(x, t)`. -/
noncomputable def lrgmmWeight (π : κ → ℝ) (S : κ → Submodule ℝ E) (k : κ) (x : E) (t : ℝ) : ℝ :=
  lrgmmNu π S k x t / ∑ l, lrgmmNu π S l x t

/-- Definitional equation for `lrgmmWeight`. -/
theorem lrgmmWeight_def (π : κ → ℝ) (S : κ → Submodule ℝ E) (k : κ) (x : E) (t : ℝ) :
    lrgmmWeight π S k x t = lrgmmNu π S k x t / ∑ l, lrgmmNu π S l x t := by rfl

/-- Nonnegativity of `lrgmmWeight` when mixture weights are nonnegative and `t > 0`. -/
theorem lrgmmWeight_nonneg {π : κ → ℝ} (S : κ → Submodule ℝ E) (k : κ) (x : E) {t : ℝ}
    (hπ : ∀ l, 0 ≤ π l) (ht : 0 < t) : 0 ≤ lrgmmWeight π S k x t := by
  rw [lrgmmWeight_def]
  exact div_nonneg (lrgmmNu_nonneg S x (hπ k) ht)
    (Finset.sum_nonneg fun l _ ↦ lrgmmNu_nonneg S x (hπ l) ht)

/-- LR-GMM posterior weights sum to `1` when `π ≥ 0` has a positive entry and `t > 0`. -/
theorem sum_lrgmmWeight_eq_one {π : κ → ℝ} (S : κ → Submodule ℝ E) (x : E) {t : ℝ}
    (hπ : ∀ l, 0 ≤ π l) (hpos : ∃ l, 0 < π l) (ht : 0 < t) :
    ∑ k, lrgmmWeight π S k x t = 1 := by
  simp_rw [lrgmmWeight_def]; rw [← Finset.sum_div]
  rcases hpos with ⟨l₀, hl₀⟩
  have hsum_pos : 0 < ∑ l, lrgmmNu π S l x t := Finset.sum_pos'
    (fun l _ ↦ lrgmmNu_nonneg S x (hπ l) ht) ⟨l₀, Finset.mem_univ l₀, lrgmmNu_pos S x hl₀ ht⟩
  exact div_self hsum_pos.ne'

/-- Each LR-GMM posterior weight is at most `1` when `π ≥ 0` and `t > 0`. -/
theorem lrgmmWeight_le_one {π : κ → ℝ} (S : κ → Submodule ℝ E) (k : κ) (x : E) {t : ℝ}
    (hπ : ∀ l, 0 ≤ π l) (ht : 0 < t) : lrgmmWeight π S k x t ≤ 1 := by
  rw [lrgmmWeight_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun l _ ↦ lrgmmNu_nonneg S x (hπ l) ht) (Finset.mem_univ k))
    (Finset.sum_nonneg fun l _ ↦ lrgmmNu_nonneg S x (hπ l) ht)

/-- Upper bound `ω_l(x, t) ≤ ν_l(x, t) / ν_k(x, t)` for any reference component `k` with
`π k > 0`. -/
theorem lrgmmWeight_le_div_lrgmmNu {π : κ → ℝ} (S : κ → Submodule ℝ E) (l k : κ) (x : E) {t : ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hπk : 0 < π k) (ht : 0 < t) :
    lrgmmWeight π S l x t ≤ lrgmmNu π S l x t / lrgmmNu π S k x t := by
  rw [lrgmmWeight_def]
  exact div_le_div_of_nonneg_left (lrgmmNu_nonneg S x (hπ l) ht) (lrgmmNu_pos S x hπk ht)
    (Finset.single_le_sum (fun j _ ↦ lrgmmNu_nonneg S x (hπ j) ht) (Finset.mem_univ k))

/-- Approximate projection operator `P^n(x) = (1 + t)⁻¹ ∑_k ω_k(x, t) P_{S_k}^⊥(x)` induced by the
noise-convolved score of an LR-GMM at noise variance `t`. -/
noncomputable def lrgmmProjOp (π : κ → ℝ) (S : κ → Submodule ℝ E) (t : ℝ) (x : E) : E :=
  (1 + t)⁻¹ • ∑ k, lrgmmWeight π S k x t • (S k).starProjection x

/-- Definitional equation for `lrgmmProjOp`. -/
theorem lrgmmProjOp_def (π : κ → ℝ) (S : κ → Submodule ℝ E) (t : ℝ) :
    lrgmmProjOp π S t = fun x ↦
      (1 + t)⁻¹ • ∑ k, lrgmmWeight π S k x t • (S k).starProjection x := by rfl

/-- Evaluation formula for `lrgmmProjOp`. -/
@[simp] theorem lrgmmProjOp_apply (π : κ → ℝ) (S : κ → Submodule ℝ E) (t : ℝ) (x : E) :
    lrgmmProjOp π S t x =
      (1 + t)⁻¹ • ∑ k, lrgmmWeight π S k x t • (S k).starProjection x := by rfl

end LRGMMOperators

section LRGMMGeometry

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]

/-- Frontier set `F_L` of points whose projection onto every `S l` (`l ∈ L`) attains the minimum
squared distance among all subspaces `S j`. -/
def lrgmmFrontier (L : Set κ) : Set E :=
  {x : E | ∀ l ∈ L, ∀ j : κ, ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2}

/-- Definitional equation for `lrgmmFrontier`. -/
theorem lrgmmFrontier_def (L : Set κ) :
    lrgmmFrontier S L =
      {x : E | ∀ l ∈ L, ∀ j : κ,
        ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2} := by rfl

/-- Membership characterization for `lrgmmFrontier`. -/
@[simp] theorem mem_lrgmmFrontier_iff {S : κ → Submodule ℝ E} [∀ k, (S k).HasOrthogonalProjection]
    {L : Set κ} {x : E} :
    x ∈ lrgmmFrontier S L ↔
      ∀ l ∈ L, ∀ j : κ, ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2 :=
  Iff.rfl

/-- The origin lies in every frontier set `lrgmmFrontier S L`. -/
theorem zero_mem_lrgmmFrontier (L : Set κ) : (0 : E) ∈ lrgmmFrontier S L := by simp

/-- Equivalence between `lrgmmFrontier S L` and having each `(S l).starProjection x` (`l ∈ L`) be a
nearest point in the subspace union `lrgmmSubspaceUnion S`. -/
theorem lrgmmFrontier_eq_setOf_nearestPts (L : Set κ) :
    lrgmmFrontier S L =
      {x : E | ∀ l ∈ L,
        (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x} := by
  ext x
  simp only [mem_lrgmmFrontier_iff, Set.mem_ofPred_eq, VariationalAnalysis.mem_nearestPts_iff,
    mem_lrgmmSubspaceUnion_iff, dist_eq_norm]
  constructor
  · intro hx l hl
    refine ⟨⟨l, Submodule.starProjection_apply_mem (S l) x⟩, ?_⟩
    rintro z ⟨j, hj⟩
    have hnorm : ‖x - (S l).starProjection x‖ ≤ ‖x - (S j).starProjection x‖ := by
      nlinarith [hx l hl j, norm_nonneg (x - (S l).starProjection x),
        norm_nonneg (x - (S j).starProjection x)]
    have hmin : ‖x - (S j).starProjection x‖ ≤ ‖x - z‖ := by
      rw [Submodule.starProjection_minimal]
      have hbdd : BddBelow (Set.range fun u : S j ↦ ‖x - (u : E)‖) :=
        ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hbdd ⟨z, hj⟩
    exact hnorm.trans hmin
  · intro hx l hl j
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hx l hl).2 ((S j).starProjection x) ⟨j, Submodule.starProjection_apply_mem (S j) x⟩) 2

/-- Every frontier set `lrgmmFrontier S L` is closed. -/
theorem isClosed_lrgmmFrontier (L : Set κ) : IsClosed (lrgmmFrontier S L) := by
  have hEq : lrgmmFrontier S L =
      ⋂ l ∈ L, ⋂ j : κ,
        {x : E | ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2} := by
    ext x; simp [mem_lrgmmFrontier_iff]
  rw [hEq]
  exact isClosed_biInter fun l _ ↦ isClosed_iInter fun j ↦
    isClosed_le ((continuous_id.sub (S l).starProjection.continuous).norm.pow 2)
      ((continuous_id.sub (S j).starProjection.continuous).norm.pow 2)

/-- Region `Ω_η` of points separated from the subspace frontier by squared-distance margin `η`. -/
def lrgmmAwayFromFrontier (η : ℝ) : Set E :=
  {x : E | ∃ k : κ, ∀ l : κ, l ≠ k →
    η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2}

/-- Definitional equation for `lrgmmAwayFromFrontier`. -/
theorem lrgmmAwayFromFrontier_def (η : ℝ) :
    lrgmmAwayFromFrontier S η =
      {x : E | ∃ k : κ, ∀ l : κ, l ≠ k →
        η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2} := by rfl

/-- Membership characterization for `lrgmmAwayFromFrontier`. -/
@[simp] theorem mem_lrgmmAwayFromFrontier_iff {S : κ → Submodule ℝ E}
    [∀ k, (S k).HasOrthogonalProjection] {η : ℝ} {x : E} :
    x ∈ lrgmmAwayFromFrontier S η ↔
      ∃ k : κ, ∀ l : κ, l ≠ k →
        η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2 :=
  Iff.rfl

/-- Antitonicity of `lrgmmAwayFromFrontier` in the margin `η`. -/
theorem lrgmmAwayFromFrontier_anti {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) :
    lrgmmAwayFromFrontier S η₂ ⊆ lrgmmAwayFromFrontier S η₁ := by
  rintro x ⟨k, hk⟩; exact ⟨k, fun l hl ↦ h.trans (hk l hl)⟩

/-- Uniqueness of the closest subspace index for points in `lrgmmAwayFromFrontier S η` (`η > 0`). -/
theorem eq_of_lrgmmAwayFromFrontier_witness {S : κ → Submodule ℝ E}
    [∀ k, (S k).HasOrthogonalProjection] {η : ℝ} (hη : 0 < η) {x : E} {k₁ k₂ : κ}
    (hk₁ : ∀ l : κ, l ≠ k₁ →
      η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k₁).starProjection x‖ ^ 2)
    (hk₂ : ∀ l : κ, l ≠ k₂ →
      η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k₂).starProjection x‖ ^ 2) :
    k₁ = k₂ := by
  by_contra hne; linarith [hk₁ k₂ (Ne.symm hne), hk₂ k₁ hne]

/-- Corrected maximum frontier gap functional
`sup_{l ∈ L} (‖x - P_{S_l}^⊥ x‖² - inf_j ‖x - P_{S_j}^⊥ x‖²)`, whose zero set equals
`lrgmmFrontier S L` for finite index sets. -/
noncomputable def lrgmmGap (L : Set κ) (x : E) : ℝ :=
  sSup ((fun l ↦
    ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) '' L)

/-- Definitional equation for `lrgmmGap`. -/
theorem lrgmmGap_def (L : Set κ) (x : E) :
    lrgmmGap S L x =
      sSup ((fun l ↦
        ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) '' L) := by
  rfl

/-- Minimum frontier gap functional
`inf_{l ∈ L} (‖x - P_{S_l}^⊥ x‖² - inf_j ‖x - P_{S_j}^⊥ x‖²)` as written in the source paper. -/
noncomputable def lrgmmMinGap (L : Set κ) (x : E) : ℝ :=
  sInf ((fun l ↦
    ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) '' L)

/-- Definitional equation for `lrgmmMinGap`. -/
theorem lrgmmMinGap_def (L : Set κ) (x : E) :
    lrgmmMinGap S L x =
      sInf ((fun l ↦
        ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) '' L) := by
  rfl

private theorem bddBelow_sq_sub_starProjection (x : E) :
    BddBelow (Set.range fun j : κ ↦ ‖x - (S j).starProjection x‖ ^ 2) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩

/-- `lrgmmGap S L x` is nonnegative. -/
theorem lrgmmGap_nonneg (L : Set κ) (x : E) : 0 ≤ lrgmmGap S L x := by
  rw [lrgmmGap_def]
  apply Real.sSup_nonneg
  rintro _ ⟨l, -, rfl⟩
  exact sub_nonneg.mpr (ciInf_le (bddBelow_sq_sub_starProjection S x) l)

/-- `lrgmmMinGap S L x` is nonnegative. -/
theorem lrgmmMinGap_nonneg (L : Set κ) (x : E) : 0 ≤ lrgmmMinGap S L x := by
  rw [lrgmmMinGap_def]
  apply Real.sInf_nonneg
  rintro _ ⟨l, -, rfl⟩
  exact sub_nonneg.mpr (ciInf_le (bddBelow_sq_sub_starProjection S x) l)

/-- For a finite subspace family, `lrgmmGap S L x = 0` characterizes `x ∈ lrgmmFrontier S L`. -/
theorem lrgmmGap_eq_zero_iff [Finite κ] (L : Set κ) (x : E) :
    lrgmmGap S L x = 0 ↔ x ∈ lrgmmFrontier S L := by
  rw [lrgmmGap_def, mem_lrgmmFrontier_iff]
  set f : κ → ℝ := fun l ↦
    ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2
  have hf_nonneg : ∀ l, 0 ≤ f l := fun l ↦
    sub_nonneg.mpr (ciInf_le (bddBelow_sq_sub_starProjection S x) l)
  constructor
  · intro h0 l hl j
    have hfl : f l = 0 :=
      le_antisymm (h0 ▸ le_csSup ((Set.toFinite L).image f).bddAbove ⟨l, hl, rfl⟩) (hf_nonneg l)
    rw [sub_eq_zero.mp hfl]
    exact ciInf_le (bddBelow_sq_sub_starProjection S x) j
  · intro hx
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (lrgmmGap_nonneg S L x)
    rintro _ ⟨l, hl, rfl⟩
    have : Nonempty κ := ⟨l⟩
    exact sub_nonpos.mpr (le_ciInf (hx l hl))

/-- The minimum frontier gap is bounded above by the maximum frontier gap on nonempty finite
sets. -/
theorem lrgmmMinGap_le_lrgmmGap [Finite κ] {L : Set κ} (hL : L.Nonempty) (x : E) :
    lrgmmMinGap S L x ≤ lrgmmGap S L x := by
  rw [lrgmmMinGap_def, lrgmmGap_def]
  set f : κ → ℝ := fun l ↦
    ‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2
  have hfin : (f '' L).Finite := (Set.toFinite L).image f
  exact csInf_le_csSup (hL.image f) hfin.bddBelow hfin.bddAbove

end LRGMMGeometry

/-! ## Experimental Noise Schedules -/

section NoiseSchedules

/-- Geometric noise schedule `σ_n = σ_max (σ_min / σ_max)^(n / N)`. -/
noncomputable def geomSchedule (σMin σMax : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  σMax * (σMin / σMax) ^ ((n : ℝ) / (N : ℝ))

/-- Definitional equation for `geomSchedule`. -/
theorem geomSchedule_def (σMin σMax : ℝ) (N : ℕ) :
    geomSchedule σMin σMax N = fun n : ℕ ↦ σMax * (σMin / σMax) ^ ((n : ℝ) / (N : ℝ)) := by rfl

/-- Evaluation formula for `geomSchedule`. -/
@[simp] theorem geomSchedule_apply (σMin σMax : ℝ) (N : ℕ) (n : ℕ) :
    geomSchedule σMin σMax N n = σMax * (σMin / σMax) ^ ((n : ℝ) / (N : ℝ)) := by rfl

/-- Linear squared-noise schedule `σ_n² = σ_max² + (n / N) (σ_min² - σ_max²)`. -/
noncomputable def linearSqSchedule (σMin σMax : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  σMax ^ 2 + ((n : ℝ) / (N : ℝ)) * (σMin ^ 2 - σMax ^ 2)

/-- Definitional equation for `linearSqSchedule`. -/
theorem linearSqSchedule_def (σMin σMax : ℝ) (N : ℕ) :
    linearSqSchedule σMin σMax N =
      fun n : ℕ ↦ σMax ^ 2 + ((n : ℝ) / (N : ℝ)) * (σMin ^ 2 - σMax ^ 2) := by rfl

/-- Evaluation formula for `linearSqSchedule`. -/
@[simp] theorem linearSqSchedule_apply (σMin σMax : ℝ) (N : ℕ) (n : ℕ) :
    linearSqSchedule σMin σMax N n = σMax ^ 2 + ((n : ℝ) / (N : ℝ)) * (σMin ^ 2 - σMax ^ 2) := by
  rfl

/-- Cosine noise schedule `σ_n = σ_min + (1 / 2) (σ_max - σ_min) (1 + cos(π n / N))`. -/
noncomputable def cosineSchedule (σMin σMax : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  σMin + (1 / 2 : ℝ) * (σMax - σMin) * (1 + Real.cos (Real.pi * (n : ℝ) / (N : ℝ)))

/-- Definitional equation for `cosineSchedule`. -/
theorem cosineSchedule_def (σMin σMax : ℝ) (N : ℕ) :
    cosineSchedule σMin σMax N =
      fun n : ℕ ↦
        σMin + (1 / 2 : ℝ) * (σMax - σMin) * (1 + Real.cos (Real.pi * (n : ℝ) / (N : ℝ))) := by
  rfl

/-- Evaluation formula for `cosineSchedule`. -/
@[simp] theorem cosineSchedule_apply (σMin σMax : ℝ) (N : ℕ) (n : ℕ) :
    cosineSchedule σMin σMax N n =
      σMin + (1 / 2 : ℝ) * (σMax - σMin) * (1 + Real.cos (Real.pi * (n : ℝ) / (N : ℝ))) := by
  rfl

/-- Infinite geometric noise schedule `σ_n = σ_max a^n`. -/
def infGeomSchedule (σMax a : ℝ) (n : ℕ) : ℝ :=
  σMax * a ^ n

/-- Definitional equation for `infGeomSchedule`. -/
theorem infGeomSchedule_def (σMax a : ℝ) :
    infGeomSchedule σMax a = fun n : ℕ ↦ σMax * a ^ n := by rfl

/-- Evaluation formula for `infGeomSchedule`. -/
@[simp] theorem infGeomSchedule_apply (σMax a : ℝ) (n : ℕ) :
    infGeomSchedule σMax a n = σMax * a ^ n := by rfl

end NoiseSchedules

end Papers.arxiv_2509_20511
