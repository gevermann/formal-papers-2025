module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2509_11946.ChebyshevBasis
public import Papers.arxiv_2509_11946.Homogenization
public import Papers.arxiv_2509_11946.VariationalBeam

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Chebyshev--Ritz Galerkin Discretization, Separable Nonlinearity, and Energy Conservation

Modal displacement expansions, mass and bending stiffness matrices, separable cubic geometric
nonlinearity, Galerkin--Ritz projection of the dimensionless beam PDE, reduced-order mechanical
energy conservation, and single-mode Duffing hardening for `arXiv:2509.11946v1`
(Sections 3.2, 3.4, 3.5, 3.10, and 4.5) under standard Lean axioms.
-/

@[expose] public section
noncomputable section

open scoped ContDiff Matrix

namespace Papers.arxiv_2509_11946

private lemma intervalIntegrable_finset_sum_apply {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from
    funext fun x ↦ (Finset.sum_apply x s f).symm]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_apply s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_finset_sum_apply {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma deriv_finset_sum_apply {N : ℕ} (f : Fin N → ℝ → ℝ) (x : ℝ)
    (hf : ∀ j : Fin N, DifferentiableAt ℝ (f j) x) :
    deriv (fun y ↦ ∑ j : Fin N, f j y) x = ∑ j : Fin N, deriv (f j) x := by
  rw [show (fun y ↦ ∑ j : Fin N, f j y) = ∑ j : Fin N, f j from
    funext fun y ↦ (Finset.sum_apply y Finset.univ f).symm, deriv_sum fun j _ ↦ hf j]

private lemma hasDerivAt_finset_sum_apply {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from
    funext fun t ↦ (Finset.sum_apply t s f).symm]
  exact HasDerivAt.sum hf

/-! ### 1. Modal Displacement Expansions and Boundary-Condition Inheritance -/

/-- Dimensional Chebyshev--Ritz modal displacement expansion
$w_N(x, t) = \sum_{j=1}^N \phi_j(\xi(x))\,q_j(t)$ with $\xi(x) = 2x / L - 1$. -/
def spectralDisp (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : ℝ → Fin N → ℝ) (L x t : ℝ) : ℝ :=
  ∑ j : Fin N, φ j.1 (toRefCoord L x) * q t j

theorem spectralDisp_def (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : ℝ → Fin N → ℝ) (L x t : ℝ) :
    spectralDisp N φ q L x t = ∑ j : Fin N, φ j.1 (toRefCoord L x) * q t j := rfl

@[simp, grind =]
theorem spectralDisp_zero_modal (N : ℕ) (φ : ℕ → ℝ → ℝ) (L x t : ℝ) :
    spectralDisp N φ 0 L x t = 0 := by simp [spectralDisp_def]

/-- Dimensionless Chebyshev--Ritz modal displacement expansion
$\bar{w}_N(\bar{x}, \tau) = \sum_{j=1}^N \phi_j(2\bar{x} - 1)\,q_j(\tau)$ on $[0, 1]$. -/
def dimlessSpectralDisp (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : ℝ → Fin N → ℝ) (xBar τ : ℝ) : ℝ :=
  ∑ j : Fin N, φ j.1 (2 * xBar - 1) * q τ j

theorem dimlessSpectralDisp_def (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : ℝ → Fin N → ℝ) (xBar τ : ℝ) :
    dimlessSpectralDisp N φ q xBar τ = ∑ j : Fin N, φ j.1 (2 * xBar - 1) * q τ j := rfl

@[simp, grind =]
theorem dimlessSpectralDisp_zero_modal (N : ℕ) (φ : ℕ → ℝ → ℝ) (xBar τ : ℝ) :
    dimlessSpectralDisp N φ 0 xBar τ = 0 := by simp [dimlessSpectralDisp_def]

/-- At unit span $L = 1$, `spectralDisp` coincides with `dimlessSpectralDisp`. -/
theorem spectralDisp_one_eq_dimlessSpectralDisp (N : ℕ) (φ : ℕ → ℝ → ℝ)
    (q : ℝ → Fin N → ℝ) (x t : ℝ) :
    spectralDisp N φ q 1 x t = dimlessSpectralDisp N φ q x t := by
  simp [spectralDisp_def, dimlessSpectralDisp_def, toRefCoord_def]

/-- Scaling bridge between `dimlessSpectralDisp` and `spectralDisp` under `fromDimlessDisp`. -/
theorem fromDimlessDisp_dimlessSpectralDisp {L : ℝ} (hL : L ≠ 0) (h EI ρA : ℝ)
    (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : ℝ → Fin N → ℝ) (x t : ℝ) :
    fromDimlessDisp L h EI ρA (dimlessSpectralDisp N φ q) x t =
      spectralDisp N φ (fun s j ↦ h * q (s * Real.sqrt (EI / (ρA * L ^ 4))) j) L x t := by
  rw [fromDimlessDisp_def, dimlessSpectralDisp_def, spectralDisp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have href : 2 * (x / L) - 1 = toRefCoord L x := by rw [toRefCoord_def]; field_simp [hL]
  rw [href]; ring

/-- Essential boundary-value inheritance at $x = 0$ and $x = L$ for $L > 0$. -/
theorem spectralDisp_eq_zero_endpoints {L : ℝ} (hL : 0 < L) {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ_m1 : ∀ k : Fin N, φ k.1 (-1) = 0) (hφ_1 : ∀ k : Fin N, φ k.1 1 = 0)
    (q : ℝ → Fin N → ℝ) (t : ℝ) :
    spectralDisp N φ q L 0 t = 0 ∧ spectralDisp N φ q L L t = 0 :=
  ⟨by simp [spectralDisp_def, toRefCoord_zero, hφ_m1],
   by simp [spectralDisp_def, toRefCoord_self hL.ne', hφ_1]⟩

/-- Any finite expansion in `clampedBasisFun` satisfies `IsClampedClamped L` for $L > 0$. -/
theorem isClampedClamped_spectralDisp_clampedBasisFun {L : ℝ} (hL : 0 < L)
    (N : ℕ) (q : ℝ → Fin N → ℝ) (t : ℝ) :
    IsClampedClamped L (fun x ↦ spectralDisp N clampedBasisFun q L x t) := by
  have href : Differentiable ℝ (toRefCoord L) := by
    rw [show toRefCoord L = fun x ↦ 2 * x / L - 1 from funext (toRefCoord_def L)]; fun_prop
  have hderiv (x : ℝ) :
      deriv (fun y ↦ spectralDisp N clampedBasisFun q L y t) x =
        ∑ j : Fin N, q t j * ((2 / L) * deriv (clampedBasisFun j.1) (toRefCoord L x)) := by
    rw [show (fun y ↦ spectralDisp N clampedBasisFun q L y t) =
        fun y ↦ ∑ j : Fin N, q t j * clampedBasisFun j.1 (toRefCoord L y) from
          funext fun y ↦ by simp [spectralDisp_def, mul_comm],
      deriv_finset_sum_apply (fun j y ↦ q t j * clampedBasisFun j.1 (toRefCoord L y)) x fun j ↦
        ((((contDiff_clampedBasisFun j.1).differentiable (by simp)).comp href).const_mul (q t j)) x]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul_field, deriv_comp_toRefCoord]
  obtain ⟨h0, hL0⟩ := spectralDisp_eq_zero_endpoints hL
    (fun k ↦ clampedBasisFun_neg_one k.1) (fun k ↦ clampedBasisFun_one k.1) q t
  rw [isClampedClamped_iff]
  exact ⟨h0, hL0, by simp [hderiv 0, toRefCoord_zero], by simp [hderiv L, toRefCoord_self hL.ne']⟩

/-! ### 2. Mass and Bending Stiffness Matrices, Scaling, and Positive Definiteness -/

/-- Dimensional mass matrix $M_{ij} = \frac{L}{2}\int_{-1}^1
\rho_{\mathrm{eff}}(\xi)A(\xi)\phi_i(\xi)\phi_j(\xi)\,d\xi$. -/
def massMatrix (N : ℕ) (L : ℝ) (ρA_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ (L / 2) * ∫ ξ in (-1 : ℝ)..1, ρA_ref ξ * φ i.1 ξ * φ j.1 ξ

theorem massMatrix_apply (N : ℕ) (L : ℝ) (ρA_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (i j : Fin N) :
    massMatrix N L ρA_ref φ i j =
      (L / 2) * ∫ ξ in (-1 : ℝ)..1, ρA_ref ξ * φ i.1 ξ * φ j.1 ξ := rfl

/-- Dimensional bending stiffness matrix $K_{ij} = \frac{8}{L^3}\int_{-1}^1
E_{\mathrm{eff}}(\xi)I(\xi)\phi_i''(\xi)\phi_j''(\xi)\,d\xi$. -/
def stiffnessMatrix (N : ℕ) (L : ℝ) (EI_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ (8 / L ^ 3) *
    ∫ ξ in (-1 : ℝ)..1, EI_ref ξ * iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ

theorem stiffnessMatrix_apply (N : ℕ) (L : ℝ) (EI_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (i j : Fin N) :
    stiffnessMatrix N L EI_ref φ i j = (8 / L ^ 3) *
      ∫ ξ in (-1 : ℝ)..1, EI_ref ξ * iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ := rfl

/-- Dimensionless mass matrix
$\bar{M}_{ij} = \frac{1}{2}\int_{-1}^1 \phi_i(\xi)\phi_j(\xi)\,d\xi$. -/
def dimlessMassMatrix (N : ℕ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ (1 / 2) * ∫ ξ in (-1 : ℝ)..1, φ i.1 ξ * φ j.1 ξ

theorem dimlessMassMatrix_apply (N : ℕ) (φ : ℕ → ℝ → ℝ) (i j : Fin N) :
    dimlessMassMatrix N φ i j = (1 / 2) * ∫ ξ in (-1 : ℝ)..1, φ i.1 ξ * φ j.1 ξ := rfl

/-- Dimensionless bending stiffness matrix
$\bar{K}_{ij} = 8\int_{-1}^1 \phi_i''(\xi)\phi_j''(\xi)\,d\xi$. -/
def dimlessStiffnessMatrix (N : ℕ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    8 * ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ

theorem dimlessStiffnessMatrix_apply (N : ℕ) (φ : ℕ → ℝ → ℝ) (i j : Fin N) :
    dimlessStiffnessMatrix N φ i j =
      8 * ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ := rfl

/-- Uniform-property scaling identity $M = (\rho A\,L)\,\bar{M}$. -/
theorem massMatrix_uniform (N : ℕ) (L ρA : ℝ) (φ : ℕ → ℝ → ℝ) :
    massMatrix N L (fun _ ↦ ρA) φ = (ρA * L) • dimlessMassMatrix N φ := by
  ext i j; simp only [massMatrix_apply, dimlessMassMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (fun ξ : ℝ ↦ ρA * φ i.1 ξ * φ j.1 ξ) = fun ξ ↦ ρA * (φ i.1 ξ * φ j.1 ξ) from
    funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring

/-- Uniform-property scaling identity $K = (EI / L^3)\,\bar{K}$. -/
theorem stiffnessMatrix_uniform (N : ℕ) (L EI : ℝ) (φ : ℕ → ℝ → ℝ) :
    stiffnessMatrix N L (fun _ ↦ EI) φ = (EI / L ^ 3) • dimlessStiffnessMatrix N φ := by
  ext i j
  simp only [stiffnessMatrix_apply, dimlessStiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (fun ξ : ℝ ↦ EI * iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ) =
      fun ξ ↦ EI * (iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ) from
    funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring

private lemma isSymm_weighted_integral {N : ℕ} (c : ℝ) (w : ℝ → ℝ) (f : Fin N → ℝ → ℝ) :
    (Matrix.of fun i j : Fin N ↦ c * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1
  exact intervalIntegral.integral_congr fun ξ _ ↦ by ring

/-- Symmetry of the dimensional mass matrix. -/
theorem massMatrix_isSymm (N : ℕ) (L : ℝ) (ρA_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) :
    (massMatrix N L ρA_ref φ).IsSymm := isSymm_weighted_integral (L / 2) ρA_ref (fun i ↦ φ i.1)

/-- Symmetry of the dimensional stiffness matrix. -/
theorem stiffnessMatrix_isSymm (N : ℕ) (L : ℝ) (EI_ref : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) :
    (stiffnessMatrix N L EI_ref φ).IsSymm :=
  isSymm_weighted_integral (8 / L ^ 3) EI_ref (fun i ↦ iteratedDeriv 2 (φ i.1))

/-- Symmetry of the dimensionless mass matrix. -/
theorem dimlessMassMatrix_isSymm (N : ℕ) (φ : ℕ → ℝ → ℝ) : (dimlessMassMatrix N φ).IsSymm := by
  simpa only [dimlessMassMatrix, one_mul] using
    isSymm_weighted_integral (1 / 2) (fun _ ↦ 1) (fun i ↦ φ i.1)

/-- Symmetry of the dimensionless stiffness matrix. -/
theorem dimlessStiffnessMatrix_isSymm (N : ℕ) (φ : ℕ → ℝ → ℝ) :
    (dimlessStiffnessMatrix N φ).IsSymm := by
  simpa only [dimlessStiffnessMatrix, one_mul] using
    isSymm_weighted_integral 8 (fun _ ↦ 1) (fun i ↦ iteratedDeriv 2 (φ i.1))

private lemma isHermitian_of_isSymm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hM.apply]

private lemma dotProduct_mulVec_weighted_integral {N : ℕ} {c : ℝ} {w : ℝ → ℝ}
    {f : Fin N → ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-1) 1))
    (hf : ∀ i : Fin N, ContinuousOn (f i) (Set.Icc (-1) 1)) (q : Fin N → ℝ) :
    q ⬝ᵥ (Matrix.of (fun i j : Fin N ↦ c * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ) *ᵥ q) =
      c * ∫ ξ in (-1 : ℝ)..1, w ξ * (∑ j : Fin N, q j * f j ξ) ^ 2 := by
  have hi (i j : Fin N) :
      IntervalIntegrable (fun ξ ↦ q i * (w ξ * f i ξ * f j ξ) * q j)
        MeasureTheory.volume (-1) 1 :=
    (((continuousOn_const.mul ((hw.mul (hf i)).mul (hf j))).mul continuousOn_const
      ).intervalIntegrable_of_Icc (by norm_num))
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hterm (i : Fin N) :
      q i * ∑ j : Fin N, (c * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ) * q j =
        c * ∫ ξ in (-1 : ℝ)..1, ∑ j : Fin N, q i * (w ξ * f i ξ * f j ξ) * q j := by
    rw [Finset.mul_sum, intervalIntegral_finset_sum Finset.univ fun j _ ↦ hi i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show q i * ((c * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ) * q j) =
        c * ((q i * q j) * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ) by ring,
      ← intervalIntegral.integral_const_mul]
    exact congrArg (c * ·) (intervalIntegral.integral_congr fun ξ _ ↦ by ring)
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← intervalIntegral_finset_sum Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum_apply Finset.univ fun j _ ↦ hi i j]
  refine congrArg (c * ·) (intervalIntegral.integral_congr fun ξ _ ↦ ?_)
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_weighted_integral_pos {N : ℕ} {c : ℝ} {w : ℝ → ℝ}
    {f : Fin N → ℝ → ℝ} (hc : 0 < c) (hw : ContinuousOn w (Set.Icc (-1) 1))
    (hw_pos : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < w ξ)
    (hf : ∀ i : Fin N, ContinuousOn (f i) (Set.Icc (-1) 1)) {q : Fin N → ℝ}
    (hq_ne : ∃ ξ ∈ Set.Icc (-1 : ℝ) 1, ∑ j : Fin N, q j * f j ξ ≠ 0) :
    0 < c * ∫ ξ in (-1 : ℝ)..1, w ξ * (∑ j : Fin N, q j * f j ξ) ^ 2 := by
  obtain ⟨ξ₀, hξ₀, hne⟩ := hq_ne
  exact mul_pos hc (intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    (hw.mul ((continuousOn_finset_sum_apply Finset.univ fun j _ ↦
      continuousOn_const.mul (hf j)).pow 2))
    (fun ξ hξ ↦ mul_nonneg (hw_pos ξ (Set.Ioc_subset_Icc_self hξ)).le (sq_nonneg _))
    ⟨ξ₀, hξ₀, mul_pos (hw_pos ξ₀ hξ₀) (sq_pos_of_ne_zero hne)⟩)

private lemma posSemidef_weighted_integral {N : ℕ} {c : ℝ} {w : ℝ → ℝ}
    {f : Fin N → ℝ → ℝ} (hc : 0 ≤ c) (hw : ContinuousOn w (Set.Icc (-1) 1))
    (hw_nn : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w ξ)
    (hf : ∀ i : Fin N, ContinuousOn (f i) (Set.Icc (-1) 1)) :
    (Matrix.of fun i j : Fin N ↦ c * ∫ ξ in (-1 : ℝ)..1, w ξ * f i ξ * f j ξ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm (isSymm_weighted_integral c w f)) fun q ↦ ?_
  rw [star_trivial, dotProduct_mulVec_weighted_integral hw hf q]
  exact mul_nonneg hc (intervalIntegral.integral_nonneg (by norm_num) fun ξ hξ ↦
    mul_nonneg (hw_nn ξ hξ) (sq_nonneg _))

/-- Quadratic form representation $\mathbf{q}^{\mathsf{T}}\mathbf{M}\mathbf{q}
= \frac{L}{2}\int_{-1}^1 \rho_{\mathrm{eff}}(\xi)A(\xi)(\sum_j q_j \phi_j(\xi))^2\,d\xi$. -/
theorem dotProduct_mulVec_massMatrix {N : ℕ} (L : ℝ) {ρA_ref : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hφ : ∀ i : Fin N, ContinuousOn (φ i.1) (Set.Icc (-1) 1)) (q : Fin N → ℝ) :
    q ⬝ᵥ (massMatrix N L ρA_ref φ *ᵥ q) =
      (L / 2) * ∫ ξ in (-1 : ℝ)..1, ρA_ref ξ * (∑ j : Fin N, q j * φ j.1 ξ) ^ 2 :=
  dotProduct_mulVec_weighted_integral hρ hφ q

/-- Quadratic form representation $\mathbf{q}^{\mathsf{T}}\mathbf{K}\mathbf{q}
= \frac{8}{L^3}\int_{-1}^1 E_{\mathrm{eff}}(\xi)I(\xi)(\sum_j q_j \phi_j''(\xi))^2\,d\xi$. -/
theorem dotProduct_mulVec_stiffnessMatrix {N : ℕ} (L : ℝ) {EI_ref : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hE : ContinuousOn EI_ref (Set.Icc (-1) 1))
    (hφ : ∀ i : Fin N, ContinuousOn (iteratedDeriv 2 (φ i.1)) (Set.Icc (-1) 1))
    (q : Fin N → ℝ) :
    q ⬝ᵥ (stiffnessMatrix N L EI_ref φ *ᵥ q) =
      (8 / L ^ 3) * ∫ ξ in (-1 : ℝ)..1,
        EI_ref ξ * (∑ j : Fin N, q j * iteratedDeriv 2 (φ j.1) ξ) ^ 2 :=
  dotProduct_mulVec_weighted_integral hE hφ q

/-- Positive semidefiniteness of the dimensional mass matrix. -/
theorem massMatrix_posSemidef {N : ℕ} {L : ℝ} (hL : 0 ≤ L) {ρA_ref : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hρ_nonneg : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρA_ref ξ)
    (hφ : ∀ i : Fin N, ContinuousOn (φ i.1) (Set.Icc (-1) 1)) :
    (massMatrix N L ρA_ref φ).PosSemidef :=
  posSemidef_weighted_integral (by positivity) hρ hρ_nonneg hφ

/-- Positive semidefiniteness of the dimensional bending stiffness matrix. -/
theorem stiffnessMatrix_posSemidef {N : ℕ} {L : ℝ} (hL : 0 ≤ L) {EI_ref : ℝ → ℝ}
    {φ : ℕ → ℝ → ℝ} (hE : ContinuousOn EI_ref (Set.Icc (-1) 1))
    (hE_nonneg : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ EI_ref ξ)
    (hφ : ∀ i : Fin N, ContinuousOn (iteratedDeriv 2 (φ i.1)) (Set.Icc (-1) 1)) :
    (stiffnessMatrix N L EI_ref φ).PosSemidef :=
  posSemidef_weighted_integral (by positivity) hE hE_nonneg hφ

/-- Strict positivity $\mathbf{q}^{\mathsf{T}}\mathbf{M}\mathbf{q} > 0$ for every nonzero
$\mathbf{q} \neq \mathbf{0}$ when $L > 0$, $\rho_{\mathrm{eff}} A > 0$, and $\{\phi_j\}_{j < N}$
is linearly independent on $[-1, 1]$. -/
theorem dotProduct_mulVec_massMatrix_pos {N : ℕ} {L : ℝ} (hL : 0 < L)
    {ρA_ref : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hρ_pos : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < ρA_ref ξ)
    (hφ : ∀ i : Fin N, ContinuousOn (φ i.1) (Set.Icc (-1) 1))
    (hli : ∀ c : Fin N → ℝ, (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∑ j : Fin N, c j * φ j.1 ξ = 0) → c = 0)
    {q : Fin N → ℝ} (hq : q ≠ 0) :
    0 < q ⬝ᵥ (massMatrix N L ρA_ref φ *ᵥ q) := by
  rw [dotProduct_mulVec_massMatrix L hρ hφ q]
  refine dotProduct_mulVec_weighted_integral_pos (half_pos hL) hρ hρ_pos hφ ?_
  by_contra hzero; push Not at hzero; exact hq (hli q hzero)

/-- Strict positive definiteness `Matrix.PosDef` of the dimensional mass matrix. -/
theorem massMatrix_posDef {N : ℕ} {L : ℝ} (hL : 0 < L)
    {ρA_ref : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hρ_pos : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < ρA_ref ξ)
    (hφ : ∀ i : Fin N, ContinuousOn (φ i.1) (Set.Icc (-1) 1))
    (hli : ∀ c : Fin N → ℝ, (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∑ j : Fin N, c j * φ j.1 ξ = 0) → c = 0) :
    (massMatrix N L ρA_ref φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_isSymm (massMatrix_isSymm N L ρA_ref φ)) fun q hq ↦ ?_
  rw [star_trivial]; exact dotProduct_mulVec_massMatrix_pos hL hρ hρ_pos hφ hli hq

/-- Strict positive definiteness of the clamped--clamped Chebyshev mass matrix. -/
theorem dotProduct_mulVec_massMatrix_clampedBasisFun_pos {N : ℕ} {L : ℝ} (hL : 0 < L)
    {ρA_ref : ℝ → ℝ} (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hρ_pos : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < ρA_ref ξ) {q : Fin N → ℝ} (hq : q ≠ 0) :
    0 < q ⬝ᵥ (massMatrix N L ρA_ref clampedBasisFun *ᵥ q) :=
  dotProduct_mulVec_massMatrix_pos hL hρ hρ_pos
    (fun i ↦ (contDiff_clampedBasisFun i.1).continuous.continuousOn)
    (fun _ h ↦ eq_zero_of_sum_clampedBasisFun_eq_zero_on_Icc h) hq

/-- Strict positive definiteness of the simply supported Chebyshev mass matrix. -/
theorem dotProduct_mulVec_massMatrix_simplySupportedBasisFun_pos {N : ℕ} {L : ℝ} (hL : 0 < L)
    {ρA_ref : ℝ → ℝ} (hρ : ContinuousOn ρA_ref (Set.Icc (-1) 1))
    (hρ_pos : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < ρA_ref ξ) {q : Fin N → ℝ} (hq : q ≠ 0) :
    0 < q ⬝ᵥ (massMatrix N L ρA_ref simplySupportedBasisFun *ᵥ q) :=
  dotProduct_mulVec_massMatrix_pos hL hρ hρ_pos
    (fun i ↦ (contDiff_simplySupportedBasisFun i.1).continuous.continuousOn)
    (fun _ h ↦ eq_zero_of_sum_simplySupportedBasisFun_eq_zero_on_Icc h) hq

/-! ### 3. Separable Cubic Nonlinear Force Operator and Integration-by-Parts Symmetry -/

/-- Reference-domain Dirichlet slope energy
$G(\mathbf{q}) = \int_{-1}^1 (\sum_{m=1}^N q_m \phi_m'(\xi))^2\,d\xi$. -/
def nonlinearDirichletEnergy (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) : ℝ :=
  ∫ ξ in (-1 : ℝ)..1, (∑ m : Fin N, q m * deriv (φ m.1) ξ) ^ 2

theorem nonlinearDirichletEnergy_def (N : ℕ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) :
    nonlinearDirichletEnergy N φ q =
      ∫ ξ in (-1 : ℝ)..1, (∑ m : Fin N, q m * deriv (φ m.1) ξ) ^ 2 := rfl

/-- Nonlinear curvature--displacement coupling matrix
$B_{ij} = \int_{-1}^1 \phi_i''(\xi)\phi_j(\xi)\,d\xi$. -/
def nonlinearBMatrix (N : ℕ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * φ j.1 ξ

theorem nonlinearBMatrix_apply (N : ℕ) (φ : ℕ → ℝ → ℝ) (i j : Fin N) :
    nonlinearBMatrix N φ i j = ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * φ j.1 ξ := rfl

/-- Nonlinear slope Gram matrix $C_{mn} = \int_{-1}^1 \phi_m'(\xi)\phi_n'(\xi)\,d\xi$. -/
def nonlinearCMatrix (N : ℕ) (φ : ℕ → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n : Fin N ↦ ∫ ξ in (-1 : ℝ)..1, deriv (φ m.1) ξ * deriv (φ n.1) ξ

theorem nonlinearCMatrix_apply (N : ℕ) (φ : ℕ → ℝ → ℝ) (m n : Fin N) :
    nonlinearCMatrix N φ m n = ∫ ξ in (-1 : ℝ)..1, deriv (φ m.1) ξ * deriv (φ n.1) ξ := rfl

/-- Componentwise nonlinear restoring term
$\mathcal{N}_i(\mathbf{q}) = -4\alpha G(\mathbf{q})
\sum_n q_n \int_{-1}^1 \phi_i''(\xi)\phi_n(\xi)\,d\xi$. -/
def nonlinearComponent (N : ℕ) (α : ℝ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) (i : Fin N) : ℝ :=
  -4 * α * nonlinearDirichletEnergy N φ q *
    ∑ n : Fin N, q n * ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * φ n.1 ξ

theorem nonlinearComponent_def (N : ℕ) (α : ℝ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) (i : Fin N) :
    nonlinearComponent N α φ q i = -4 * α * nonlinearDirichletEnergy N φ q *
      ∑ n : Fin N, q n * ∫ ξ in (-1 : ℝ)..1, iteratedDeriv 2 (φ i.1) ξ * φ n.1 ξ := rfl

/-- Separable rank-one-factored nonlinear force vector
$\mathbf{f}_{\mathrm{nl}}(\mathbf{q}) =
-4\alpha \mathbf{B}(\mathbf{q}^{\mathsf{T}}\mathbf{C}\mathbf{q})$. -/
def nonlinearForceVec (N : ℕ) (α : ℝ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) : Fin N → ℝ :=
  (-4 * α * (q ⬝ᵥ (nonlinearCMatrix N φ *ᵥ q))) • (nonlinearBMatrix N φ *ᵥ q)

theorem nonlinearForceVec_def (N : ℕ) (α : ℝ) (φ : ℕ → ℝ → ℝ) (q : Fin N → ℝ) :
    nonlinearForceVec N α φ q =
      (-4 * α * (q ⬝ᵥ (nonlinearCMatrix N φ *ᵥ q))) • (nonlinearBMatrix N φ *ᵥ q) := rfl

/-- Quadratic-form factorization $G(\mathbf{q}) = \mathbf{q}^{\mathsf{T}}\mathbf{C}\mathbf{q}$. -/
theorem nonlinearDirichletEnergy_eq_quadForm {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ i : Fin N, ContinuousOn (deriv (φ i.1)) (Set.Icc (-1) 1)) (q : Fin N → ℝ) :
    nonlinearDirichletEnergy N φ q = q ⬝ᵥ (nonlinearCMatrix N φ *ᵥ q) := by
  have h := dotProduct_mulVec_weighted_integral (c := 1) (w := fun _ ↦ 1) continuousOn_const hφ q
  simpa only [one_mul, nonlinearDirichletEnergy_def, nonlinearCMatrix] using h.symm

/-- Exact componentwise equivalence
$\mathcal{N}_i(\mathbf{q}) = (\mathbf{f}_{\mathrm{nl}}(\mathbf{q}))_i$. -/
theorem nonlinearComponent_eq_nonlinearForceVec {N : ℕ} (α : ℝ) {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ i : Fin N, ContinuousOn (deriv (φ i.1)) (Set.Icc (-1) 1))
    (q : Fin N → ℝ) (i : Fin N) :
    nonlinearComponent N α φ q i = nonlinearForceVec N α φ q i := by
  rw [nonlinearComponent_def, nonlinearForceVec_def, Pi.smul_apply, smul_eq_mul,
    nonlinearDirichletEnergy_eq_quadForm hφ q]
  congr 1; simp only [Matrix.mulVec, dotProduct, nonlinearBMatrix_apply]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Symmetry of the slope Gram matrix $\mathbf{C}^{\mathsf{T}} = \mathbf{C}$. -/
theorem nonlinearCMatrix_isSymm (N : ℕ) (φ : ℕ → ℝ → ℝ) : (nonlinearCMatrix N φ).IsSymm := by
  simpa only [nonlinearCMatrix, one_mul] using
    isSymm_weighted_integral 1 (fun _ ↦ 1) (fun i ↦ deriv (φ i.1))

/-- Integration-by-parts identity $\mathbf{B} = -\mathbf{C}$ on $[-1, 1]$ for any $C^2$ basis
vanishing at $\xi = \pm 1$. -/
theorem nonlinearBMatrix_eq_neg_nonlinearCMatrix {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 2 (φ k.1))
    (hφ_m1 : ∀ k : Fin N, φ k.1 (-1) = 0) (hφ_1 : ∀ k : Fin N, φ k.1 1 = 0) :
    nonlinearBMatrix N φ = -nonlinearCMatrix N φ := by
  ext i j; simp only [nonlinearBMatrix_apply, Matrix.neg_apply, nonlinearCMatrix_apply]
  have hi_d (ξ : ℝ) : HasDerivAt (deriv (φ i.1)) (iteratedDeriv 2 (φ i.1) ξ) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hφ_cd i).differentiable_deriv_two ξ).hasDerivAt
  have hj_d (ξ : ℝ) : HasDerivAt (φ j.1) (deriv (φ j.1) ξ) ξ :=
    (((hφ_cd j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).differentiable (by simp) ξ).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun ξ _ ↦ hi_d ξ) (fun ξ _ ↦ hj_d ξ)
    (((hφ_cd i).continuous_iteratedDeriv 2 le_rfl).intervalIntegrable (-1) 1)
    ((((hφ_cd j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).continuous_deriv le_rfl).intervalIntegrable
      (-1) 1)
  rw [hφ_1 j, hφ_m1 j] at hibp; linarith

/-- Symmetry of the coupling matrix $\mathbf{B}^{\mathsf{T}} = \mathbf{B}$. -/
theorem nonlinearBMatrix_isSymm {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 2 (φ k.1))
    (hφ_m1 : ∀ k : Fin N, φ k.1 (-1) = 0) (hφ_1 : ∀ k : Fin N, φ k.1 1 = 0) :
    (nonlinearBMatrix N φ).IsSymm := by
  rw [nonlinearBMatrix_eq_neg_nonlinearCMatrix hφ_cd hφ_m1 hφ_1]
  exact (nonlinearCMatrix_isSymm N φ).neg

/-- Instantiation $\mathbf{B} = -\mathbf{C}$ for the clamped--clamped Chebyshev basis. -/
theorem nonlinearBMatrix_clampedBasisFun_eq_neg_nonlinearCMatrix (N : ℕ) :
    nonlinearBMatrix N clampedBasisFun = -nonlinearCMatrix N clampedBasisFun :=
  nonlinearBMatrix_eq_neg_nonlinearCMatrix
    (fun k ↦ (contDiff_clampedBasisFun k.1).of_le (show (2 : ℕ∞ω) ≤ ⊤ by simp))
    (fun k ↦ clampedBasisFun_neg_one k.1) (fun k ↦ clampedBasisFun_one k.1)

/-- Instantiation $\mathbf{B} = -\mathbf{C}$ for the simply supported Chebyshev basis. -/
theorem nonlinearBMatrix_simplySupportedBasisFun_eq_neg_nonlinearCMatrix (N : ℕ) :
    nonlinearBMatrix N simplySupportedBasisFun = -nonlinearCMatrix N simplySupportedBasisFun :=
  nonlinearBMatrix_eq_neg_nonlinearCMatrix
    (fun k ↦ (contDiff_simplySupportedBasisFun k.1).of_le (show (2 : ℕ∞ω) ≤ ⊤ by simp))
    (fun k ↦ simplySupportedBasisFun_neg_one k.1) (fun k ↦ simplySupportedBasisFun_one k.1)

/-- Cubic homogeneity
$\mathbf{f}_{\mathrm{nl}}(c\,\mathbf{q}) = c^3\,\mathbf{f}_{\mathrm{nl}}(\mathbf{q})$
of the nonlinear restoring force vector. -/
theorem nonlinearForceVec_smul (N : ℕ) (α : ℝ) (φ : ℕ → ℝ → ℝ) (c : ℝ) (q : Fin N → ℝ) :
    nonlinearForceVec N α φ (c • q) = (c ^ 3) • nonlinearForceVec N α φ q := by
  ext i; simp only [nonlinearForceVec_def, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ by ring

/-! ### 4. Galerkin--Ritz Projection, Discrete Energy Conservation, and Duffing Hardening -/

private lemma toRefCoord_one_eq (xBar : ℝ) : toRefCoord 1 xBar = 2 * xBar - 1 := by
  rw [toRefCoord_def, div_one]
private lemma deriv_comp_two_sub_one (f : ℝ → ℝ) (xBar : ℝ) :
    deriv (fun y ↦ f (2 * y - 1)) xBar = 2 * deriv f (2 * xBar - 1) := by
  simpa only [toRefCoord_one_eq, div_one] using deriv_comp_toRefCoord 1 f xBar
private lemma iteratedDeriv_two_comp_two_sub_one (f : ℝ → ℝ) (xBar : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (2 * y - 1)) xBar = 4 * iteratedDeriv 2 f (2 * xBar - 1) := by
  have h := iteratedDeriv_two_comp_toRefCoord 1 f xBar
  simp only [toRefCoord_one_eq, div_one] at h; linarith
private lemma integral_comp_two_sub_one (g : ℝ → ℝ) :
    ∫ xBar in (0 : ℝ)..1, g (2 * xBar - 1) = (1 / 2) * ∫ ξ in (-1 : ℝ)..1, g ξ := by
  simpa only [toRefCoord_one_eq] using integral_comp_toRefCoord zero_lt_one g
private lemma contDiff_comp_two_sub_one {n : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun xBar : ℝ ↦ f (2 * xBar - 1)) :=
  hf.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma iteratedDeriv_two_dimlessSpectralDisp_time {N : ℕ} {φ : ℕ → ℝ → ℝ}
    {q : ℝ → Fin N → ℝ} (hq : ∀ j : Fin N, ContDiff ℝ 2 (fun s ↦ q s j)) (xBar τ : ℝ) :
    iteratedDeriv 2 (fun s ↦ dimlessSpectralDisp N φ q xBar s) τ =
      ∑ j : Fin N, φ j.1 (2 * xBar - 1) * iteratedDeriv 2 (fun s ↦ q s j) τ := by
  have h1 (s : ℝ) : deriv (fun r ↦ dimlessSpectralDisp N φ q xBar r) s =
      ∑ j : Fin N, φ j.1 (2 * xBar - 1) * deriv (fun r ↦ q r j) s := by
    simp only [dimlessSpectralDisp_def]
    rw [deriv_finset_sum_apply _ s fun j ↦ (((hq j).of_le
      (show (1 : ℕ∞ω) ≤ 2 by decide)).differentiable (by simp) s).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ deriv_const_mul_field _
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1,
    deriv_finset_sum_apply _ τ fun j ↦ ((hq j).differentiable_deriv_two τ).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_const_mul_field, ← iteratedDeriv_one, ← iteratedDeriv_succ']

private lemma iteratedDeriv_dimlessSpectralDisp_space {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (q : ℝ → Fin N → ℝ) (τ : ℝ) :
    ∀ (n : ℕ), (∀ j : Fin N, ContDiff ℝ n (φ j.1)) → ∀ xBar : ℝ,
      iteratedDeriv n (fun y ↦ dimlessSpectralDisp N φ q y τ) xBar =
        ∑ j : Fin N, iteratedDeriv n (fun y ↦ φ j.1 (2 * y - 1)) xBar * q τ j
  | 0, _, xBar => by simp [dimlessSpectralDisp_def]
  | n + 1, hφ, xBar => by
    have hprev := funext fun y ↦ iteratedDeriv_dimlessSpectralDisp_space q τ n
      (fun j ↦ (hφ j).of_le (by exact_mod_cast Nat.le_succ n)) y
    have hdiff (j : Fin N) :
        DifferentiableAt ℝ (fun x ↦ iteratedDeriv n (fun y ↦ φ j.1 (2 * y - 1)) x * q τ j) xBar :=
      ((contDiff_comp_two_sub_one (hφ j)).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n) xBar).mul_const _
    rw [iteratedDeriv_succ, hprev, deriv_finset_sum_apply _ xBar hdiff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_mul_const_field]
    exact congrArg (· * q τ j) (congr_fun (@iteratedDeriv_succ ℝ _ ℝ _ _ n _) xBar).symm

private lemma ibp_fourth_unit_eq_second {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 2 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hbnd : deriv v 1 = 0 ∧ deriv v 0 = 0 ∨
      iteratedDeriv 2 u 1 = 0 ∧ iteratedDeriv 2 u 0 = 0) :
    ∫ x in (0 : ℝ)..1, iteratedDeriv 4 u x * v x =
      ∫ x in (0 : ℝ)..1, iteratedDeriv 2 v x * iteratedDeriv 2 u x := by
  have hv1_cd : ContDiff ℝ 1 v := hv.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ by
      rw [iteratedDeriv_succ (n := 3)]
      exact (hu.differentiable_iteratedDeriv 3 (by decide) x).hasDerivAt)
    (fun x _ ↦ (hv1_cd.differentiable (by simp) x).hasDerivAt)
    ((hu.continuous_iteratedDeriv 4 le_rfl).intervalIntegrable 0 1)
    ((hv1_cd.continuous_deriv le_rfl).intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hu.differentiable_iteratedDeriv 2 (by decide) x).hasDerivAt)
    (fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hv.differentiable_deriv_two x).hasDerivAt)
    ((hu.continuous_iteratedDeriv 3 (by norm_num)).intervalIntegrable 0 1)
    ((hv.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 1)
  rw [hv1, hv0, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
  have hmid : iteratedDeriv 2 u 1 * deriv v 1 - iteratedDeriv 2 u 0 * deriv v 0 = 0 := by
    rcases hbnd with ⟨hd1, hd0⟩ | ⟨hu1, hu0⟩ <;> simp [*]
  rw [hmid, zero_sub] at hibp2
  have hcomm := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume) fun x _ ↦ mul_comm (iteratedDeriv 2 u x) (iteratedDeriv 2 v x)
  linarith

/-- **Galerkin--Ritz Projection Theorem**: testing `dimlessBeamResidual` on
`dimlessSpectralDisp N φ q` against $\phi_i(2\bar{x} - 1)$ on $[0, 1]$ yields the $i$-th
component of $\bar{\mathbf{M}}\,\ddot{\mathbf{q}}(\tau) + \bar{\mathbf{K}}\,\mathbf{q}(\tau) +
\mathcal{N}(\mathbf{q}(\tau))$. -/
theorem galerkinProjection_dimlessBeamResidual {N : ℕ} (α : ℝ) {φ : ℕ → ℝ → ℝ}
    (hφ_cd : ∀ j : Fin N, ContDiff ℝ 4 (φ j.1))
    (hφ_m1 : ∀ j : Fin N, φ j.1 (-1) = 0) (hφ_1 : ∀ j : Fin N, φ j.1 1 = 0)
    (q : ℝ → Fin N → ℝ) (hq : ∀ j : Fin N, ContDiff ℝ 2 (fun s ↦ q s j)) (i : Fin N)
    (hbc : (deriv (φ i.1) (-1) = 0 ∧ deriv (φ i.1) 1 = 0) ∨
      (∀ j : Fin N, iteratedDeriv 2 (φ j.1) (-1) = 0 ∧ iteratedDeriv 2 (φ j.1) 1 = 0))
    (τ : ℝ) :
    ∫ xBar in (0 : ℝ)..1,
        dimlessBeamResidual α (dimlessSpectralDisp N φ q) xBar τ * φ i.1 (2 * xBar - 1) =
      (dimlessMassMatrix N φ *ᵥ fun j ↦ iteratedDeriv 2 (fun s ↦ q s j) τ) i +
        (dimlessStiffnessMatrix N φ *ᵥ q τ) i +
        nonlinearComponent N α φ (q τ) i := by
  let ψ : Fin N → ℝ → ℝ := fun k xBar ↦ φ k.1 (2 * xBar - 1)
  have hψ_cd (k : Fin N) : ContDiff ℝ 4 (ψ k) := contDiff_comp_two_sub_one (hφ_cd k)
  have hnonlin_int :
      ∫ s in (0 : ℝ)..1, (deriv (fun y ↦ dimlessSpectralDisp N φ q y τ) s) ^ 2 =
        2 * nonlinearDirichletEnergy N φ (q τ) := by
    rw [show (fun s : ℝ ↦ (deriv (fun y ↦ dimlessSpectralDisp N φ q y τ) s) ^ 2) =
        fun s ↦ 4 * (∑ j : Fin N, q τ j * deriv (φ j.1) (2 * s - 1)) ^ 2 from funext fun s ↦ by
      have hd1 := iteratedDeriv_dimlessSpectralDisp_space q τ 1
        (fun j ↦ (hφ_cd j).of_le (show (1 : ℕ∞ω) ≤ 4 by decide)) s
      simp only [iteratedDeriv_one, deriv_comp_two_sub_one] at hd1
      rw [hd1, show (∑ j : Fin N, 2 * deriv (φ j.1) (2 * s - 1) * q τ j) =
        2 * ∑ j : Fin N, q τ j * deriv (φ j.1) (2 * s - 1) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring,
      intervalIntegral.integral_const_mul,
      integral_comp_two_sub_one (fun ξ ↦ (∑ j : Fin N, q τ j * deriv (φ j.1) ξ) ^ 2),
      nonlinearDirichletEnergy_def]; ring
  let fM (j : Fin N) (xBar : ℝ) := iteratedDeriv 2 (fun s ↦ q s j) τ * (ψ i xBar * ψ j xBar)
  let fK (j : Fin N) (xBar : ℝ) := q τ j * (iteratedDeriv 4 (ψ j) xBar * ψ i xBar)
  let fN (j : Fin N) (xBar : ℝ) :=
    (2 * α * nonlinearDirichletEnergy N φ (q τ) * q τ j) *
      (iteratedDeriv 2 (ψ j) xBar * ψ i xBar)
  have hi_m (j : Fin N) : IntervalIntegrable (fM j) MeasureTheory.volume 0 1 :=
    (((hψ_cd i).continuous.mul (hψ_cd j).continuous).const_mul _).intervalIntegrable 0 1
  have hi_k (j : Fin N) : IntervalIntegrable (fK j) MeasureTheory.volume 0 1 :=
    ((((hψ_cd j).continuous_iteratedDeriv 4 le_rfl).mul (hψ_cd i).continuous).const_mul
      _).intervalIntegrable 0 1
  have hi_n (j : Fin N) : IntervalIntegrable (fN j) MeasureTheory.volume 0 1 :=
    ((((hψ_cd j).continuous_iteratedDeriv 2 (by norm_num)).mul
      (hψ_cd i).continuous).const_mul _).intervalIntegrable 0 1
  have hres (xBar : ℝ) :
      dimlessBeamResidual α (dimlessSpectralDisp N φ q) xBar τ * ψ i xBar =
        (∑ j : Fin N, fM j xBar) + (∑ j : Fin N, fK j xBar) - ∑ j : Fin N, fN j xBar := by
    simp only [dimlessBeamResidual_def, hnonlin_int, fM, fK, fN,
      iteratedDeriv_two_dimlessSpectralDisp_time hq xBar τ,
      iteratedDeriv_dimlessSpectralDisp_space q τ 4 hφ_cd xBar,
      iteratedDeriv_dimlessSpectralDisp_space q τ 2
        (fun j ↦ (hφ_cd j).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)) xBar,
      sub_mul, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ψ]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ψ]; ring
  have hsum_m : (∫ xBar in (0 : ℝ)..1, ∑ j : Fin N, fM j xBar) =
      (dimlessMassMatrix N φ *ᵥ fun j ↦ iteratedDeriv 2 (fun s ↦ q s j) τ) i := by
    rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hi_m j]
    simp only [Matrix.mulVec, dotProduct, dimlessMassMatrix_apply, fM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_comp_two_sub_one (fun ξ ↦ φ i.1 ξ * φ j.1 ξ)]; ring
  have hsum_k : (∫ xBar in (0 : ℝ)..1, ∑ j : Fin N, fK j xBar) =
      (dimlessStiffnessMatrix N φ *ᵥ q τ) i := by
    rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hi_k j]
    simp only [Matrix.mulVec, dotProduct, dimlessStiffnessMatrix_apply, fK]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbnd : deriv (ψ i) 1 = 0 ∧ deriv (ψ i) 0 = 0 ∨
        iteratedDeriv 2 (ψ j) 1 = 0 ∧ iteratedDeriv 2 (ψ j) 0 = 0 := by
      rcases hbc with ⟨hdm1, hd1⟩ | hdd
      · exact Or.inl ⟨by dsimp [ψ]; rw [deriv_comp_two_sub_one]; norm_num [hd1],
          by dsimp [ψ]; rw [deriv_comp_two_sub_one]; norm_num [hdm1]⟩
      · exact Or.inr ⟨by dsimp [ψ]; rw [iteratedDeriv_two_comp_two_sub_one]; norm_num [(hdd j).2],
          by dsimp [ψ]; rw [iteratedDeriv_two_comp_two_sub_one]; norm_num [(hdd j).1]⟩
    rw [intervalIntegral.integral_const_mul, ibp_fourth_unit_eq_second (hψ_cd j)
      ((hψ_cd i).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)) (by dsimp [ψ]; norm_num [hφ_m1 i])
      (by dsimp [ψ]; norm_num [hφ_1 i]) hbnd,
      show (fun xBar : ℝ ↦ iteratedDeriv 2 (ψ i) xBar * iteratedDeriv 2 (ψ j) xBar) =
        fun xBar ↦ 16 * (iteratedDeriv 2 (φ i.1) (2 * xBar - 1) *
          iteratedDeriv 2 (φ j.1) (2 * xBar - 1)) from funext fun xBar ↦ by
        dsimp [ψ]
        rw [iteratedDeriv_two_comp_two_sub_one, iteratedDeriv_two_comp_two_sub_one]; ring,
      intervalIntegral.integral_const_mul,
      integral_comp_two_sub_one (fun ξ ↦ iteratedDeriv 2 (φ i.1) ξ * iteratedDeriv 2 (φ j.1) ξ)]
    ring
  have hsum_n : (∫ xBar in (0 : ℝ)..1, ∑ j : Fin N, fN j xBar) =
      -nonlinearComponent N α φ (q τ) i := by
    rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hi_n j, nonlinearComponent_def,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbij : nonlinearBMatrix N φ i j = nonlinearBMatrix N φ j i := by
      rw [nonlinearBMatrix_eq_neg_nonlinearCMatrix
        (fun k ↦ (hφ_cd k).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)) hφ_m1 hφ_1]
      simp [(nonlinearCMatrix_isSymm N φ).apply i j]
    simp only [nonlinearBMatrix_apply] at hbij
    dsimp [fN]
    rw [intervalIntegral.integral_const_mul,
      show (fun xBar : ℝ ↦ iteratedDeriv 2 (ψ j) xBar * ψ i xBar) =
        fun xBar ↦ 4 * (iteratedDeriv 2 (φ j.1) (2 * xBar - 1) * φ i.1 (2 * xBar - 1)) from
        funext fun xBar ↦ by dsimp [ψ]; rw [iteratedDeriv_two_comp_two_sub_one]; ring,
      intervalIntegral.integral_const_mul,
      integral_comp_two_sub_one (fun ξ ↦ iteratedDeriv 2 (φ j.1) ξ * φ i.1 ξ), ← hbij]; ring
  have hsum_int {g : Fin N → ℝ → ℝ} (hg : ∀ j, IntervalIntegrable (g j) MeasureTheory.volume 0 1) :
      IntervalIntegrable (fun x ↦ ∑ j : Fin N, g j x) MeasureTheory.volume 0 1 :=
    intervalIntegrable_finset_sum_apply Finset.univ fun j _ ↦ hg j
  change ∫ xBar in (0 : ℝ)..1,
      dimlessBeamResidual α (dimlessSpectralDisp N φ q) xBar τ * ψ i xBar = _
  simp_rw [hres]
  rw [intervalIntegral.integral_sub ((hsum_int hi_m).add (hsum_int hi_k)) (hsum_int hi_n),
    intervalIntegral.integral_add (hsum_int hi_m) (hsum_int hi_k), hsum_m, hsum_k, hsum_n]; ring

/-- Discrete reduced-order mechanical energy
$E_{\mathrm{red}}(\tau) = \frac{1}{2}\dot{\mathbf{q}}^{\mathsf{T}}\mathbf{M}\dot{\mathbf{q}}
+ \frac{1}{2}\mathbf{q}^{\mathsf{T}}\mathbf{K}\mathbf{q}
+ \alpha (\mathbf{q}^{\mathsf{T}}\mathbf{C}\mathbf{q})^2$. -/
def reducedMechanicalEnergy {N : ℕ} (M K C : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (q : ℝ → Fin N → ℝ) (τ : ℝ) : ℝ :=
  (1 / 2) * ((fun j ↦ deriv (fun s ↦ q s j) τ) ⬝ᵥ (M *ᵥ fun j ↦ deriv (fun s ↦ q s j) τ)) +
    (1 / 2) * (q τ ⬝ᵥ (K *ᵥ q τ)) + α * (q τ ⬝ᵥ (C *ᵥ q τ)) ^ 2

theorem reducedMechanicalEnergy_def {N : ℕ} (M K C : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (q : ℝ → Fin N → ℝ) (τ : ℝ) :
    reducedMechanicalEnergy M K C α q τ =
      (1 / 2) * ((fun j ↦ deriv (fun s ↦ q s j) τ) ⬝ᵥ (M *ᵥ fun j ↦ deriv (fun s ↦ q s j) τ)) +
        (1 / 2) * (q τ ⬝ᵥ (K *ᵥ q τ)) + α * (q τ ⬝ᵥ (C *ᵥ q τ)) ^ 2 := rfl

private lemma symm_dotProduct_mulVec_comm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) (u v : Fin N → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply i j]; ring

private lemma hasDerivAt_symm_quadForm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {u u' : ℝ → Fin N → ℝ} (hu : ∀ j : Fin N, ∀ τ : ℝ, HasDerivAt (fun s ↦ u s j) (u' τ j) τ)
    (τ : ℝ) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (A *ᵥ u s)) (2 * (u' τ ⬝ᵥ (A *ᵥ u τ))) τ := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, u s i * (A i j * u s j))
        (∑ i : Fin N, ∑ j : Fin N, (u' τ i * (A i j * u τ j) + u τ i * (A i j * u' τ j))) τ :=
    hasDerivAt_finset_sum_apply Finset.univ fun i _ ↦
      hasDerivAt_finset_sum_apply Finset.univ fun j _ ↦
        ((hu i τ).mul ((hu j τ).const_mul (A i j))).congr_deriv (by ring)
  rw [show (fun s : ℝ ↦ u s ⬝ᵥ (A *ᵥ u s)) =
      fun s ↦ ∑ i : Fin N, ∑ j : Fin N, u s i * (A i j * u s j) from
    funext fun _ ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]]
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [show ∑ i : Fin N, ∑ j : Fin N, u τ i * (A i j * u' τ j) =
      ∑ i : Fin N, ∑ j : Fin N, u' τ i * (A i j * u τ j) from by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]; ring,
    ← two_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

/-- **Discrete Energy Conservation Theorem**: when $\mathbf{M}, \mathbf{K}, \mathbf{C}$ are
symmetric and $\mathbf{B} = -\mathbf{C}$, every $C^2$ trajectory $\mathbf{q}(\tau)$ solving
$\mathbf{M}\ddot{\mathbf{q}} + \mathbf{K}\mathbf{q} -
4\alpha(\mathbf{q}^{\mathsf{T}}\mathbf{C}\mathbf{q})\mathbf{B}\mathbf{q} = \mathbf{0}$
conserves `reducedMechanicalEnergy` identically in $\tau$. -/
theorem hasDerivAt_reducedMechanicalEnergy {N : ℕ}
    {M K B C : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (hC : C.IsSymm)
    (hBC : B = -C) (α : ℝ) {q : ℝ → Fin N → ℝ}
    (hq : ∀ j : Fin N, ContDiff ℝ 2 (fun s ↦ q s j))
    (hode : ∀ τ : ℝ,
      M *ᵥ (fun j ↦ iteratedDeriv 2 (fun s ↦ q s j) τ) + K *ᵥ q τ +
        (-4 * α * (q τ ⬝ᵥ (C *ᵥ q τ))) • (B *ᵥ q τ) = 0)
    (τ : ℝ) :
    HasDerivAt (reducedMechanicalEnergy M K C α q) 0 τ := by
  have hq_d (j : Fin N) (s : ℝ) : HasDerivAt (fun r ↦ q r j) (deriv (fun r ↦ q r j) s) s :=
    (((hq j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).differentiable (by simp) s).hasDerivAt
  have hq'_d (j : Fin N) (s : ℝ) :
      HasDerivAt (fun r ↦ deriv (fun r' ↦ q r' j) r)
        (iteratedDeriv 2 (fun r' ↦ q r' j) s) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact ((hq j).differentiable_deriv_two s).hasDerivAt
  rw [show reducedMechanicalEnergy M K C α q = fun s ↦
      (1 / 2) * ((fun j ↦ deriv (fun r ↦ q r j) s) ⬝ᵥ (M *ᵥ fun j ↦ deriv (fun r ↦ q r j) s)) +
        (1 / 2) * (q s ⬝ᵥ (K *ᵥ q s)) + α * (q s ⬝ᵥ (C *ᵥ q s)) ^ 2 from
    funext (reducedMechanicalEnergy_def M K C α q)]
  refine ((((hasDerivAt_symm_quadForm hM hq'_d τ).const_mul (1 / 2)).add
    ((hasDerivAt_symm_quadForm hK hq_d τ).const_mul (1 / 2))).add
    (((hasDerivAt_symm_quadForm hC hq_d τ).pow 2).const_mul α)).congr_deriv ?_
  have hpair :
      (fun j ↦ deriv (fun s ↦ q s j) τ) ⬝ᵥ
        (M *ᵥ (fun j ↦ iteratedDeriv 2 (fun s ↦ q s j) τ) + K *ᵥ q τ +
          (-4 * α * (q τ ⬝ᵥ (C *ᵥ q τ))) • (B *ᵥ q τ)) = 0 := by rw [hode τ, dotProduct_zero]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hBC, Matrix.neg_mulVec,
    dotProduct_neg, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hpair ⊢
  rw [symm_dotProduct_mulVec_comm hM] at hpair; linarith

/-- Single-mode ($N = 1$) Duffing cubic stiffness coefficient $4\alpha C_{00}^2$. -/
def singleModeCubicStiffness (α : ℝ) (φ : ℕ → ℝ → ℝ) : ℝ :=
  4 * α * (nonlinearCMatrix 1 φ 0 0) ^ 2

theorem singleModeCubicStiffness_def (α : ℝ) (φ : ℕ → ℝ → ℝ) :
    singleModeCubicStiffness α φ = 4 * α * (nonlinearCMatrix 1 φ 0 0) ^ 2 := rfl

/-- Single-mode ($N = 1$) cubic Duffing restoring force reduction
$f_{\mathrm{nl}}(u)_0 = (4\alpha C_{00}^2)\,u^3$. -/
theorem nonlinearForceVec_singleMode (α : ℝ) {φ : ℕ → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 (φ 0)) (hφ_m1 : φ 0 (-1) = 0) (hφ_1 : φ 0 1 = 0) (u : ℝ) :
    nonlinearForceVec 1 α φ (fun _ ↦ u) 0 = singleModeCubicStiffness α φ * u ^ 3 := by
  have hk0 (k : Fin 1) : k.1 = 0 := Fin.ext_iff.mp (Subsingleton.elim k 0)
  have hBC := nonlinearBMatrix_eq_neg_nonlinearCMatrix (N := 1) (φ := φ)
    (fun k ↦ by rw [hk0 k]; exact hφ_cd) (fun k ↦ by rw [hk0 k]; exact hφ_m1)
    (fun k ↦ by rw [hk0 k]; exact hφ_1)
  simp only [nonlinearForceVec_def, singleModeCubicStiffness_def, Pi.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    show nonlinearBMatrix 1 φ 0 0 = -nonlinearCMatrix 1 φ 0 0 by rw [hBC]; rfl]
  ring

/-- **Single-Mode Hardening Positivity**: for $\alpha > 0$ and any mode $\phi_0$ with
non-identically vanishing slope on $[-1, 1]$, $4\alpha C_{00}^2 > 0$. -/
theorem singleModeDuffing_hardening_pos {α : ℝ} (hα : 0 < α) {φ : ℕ → ℝ → ℝ}
    (hφ : ContinuousOn (deriv (φ 0)) (Set.Icc (-1) 1))
    (hne : ∃ ξ ∈ Set.Icc (-1 : ℝ) 1, deriv (φ 0) ξ ≠ 0) :
    0 < singleModeCubicStiffness α φ := by
  have hC00 : 0 < nonlinearCMatrix 1 φ 0 0 := by
    rw [nonlinearCMatrix_apply]
    simpa [sq] using dotProduct_mulVec_weighted_integral_pos (N := 1) (c := 1) (w := fun _ ↦ 1)
      zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ ↦ hφ)
      (q := fun _ ↦ 1) (by simpa using hne)
  rw [singleModeCubicStiffness_def]; positivity

end Papers.arxiv_2509_11946
