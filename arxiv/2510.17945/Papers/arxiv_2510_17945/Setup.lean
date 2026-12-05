module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear-Gaussian Control Setup, Moore-Penrose Pseudoinverse, and Gramians

This module formalizes the foundational objects and Section 2.1 setup of `arXiv:2510.17945v1`
under standard Lean axioms:
1. Standard normal CDF and quantile API (`stdNormalCdf`, `stdNormalQuantile`).
2. Matrix Moore-Penrose pseudoinverse (`moorePenrosePseudoInv`) built directly on the canonical
   upstream `LinearMap.moorePenroseInverse` from `TauCeti.Analysis.InnerProductSpace.MoorePenrose`,
   together with the four Penrose equations, uniqueness, symmetry, positive-semidefiniteness, and
   the effort matrix kernel identity $B M^+ M = B$ for $M = B^\top \Sigma^{-1} B$ with
   $\Sigma \succ 0$.
3. Continuous-time linear-Gaussian control setup (`effortMatrix`, `ltiTransition`, `controlEnergy`,
   `terminalCovariance`, `controllabilityGramian`, `pseudoControllabilityGramian`,
   `reachabilitySNR`, `terminalMeanShift`, `directionalMeanShift`, `terminalStateLaw`,
   `terminalHalfspace`, `terminalHalfspaceProb`) and exact Gaussian quantile shift formulas.

## Main declarations

* `Papers.arxiv_2510_17945.stdNormalCdf`, `Papers.arxiv_2510_17945.stdNormalQuantile`
* `Papers.arxiv_2510_17945.moorePenrosePseudoInv`, `Papers.arxiv_2510_17945.effortMatrix`
* `Papers.arxiv_2510_17945.ltiTransition`, `Papers.arxiv_2510_17945.controlEnergy`
* `Papers.arxiv_2510_17945.terminalCovariance`, `Papers.arxiv_2510_17945.controllabilityGramian`
* `Papers.arxiv_2510_17945.pseudoControllabilityGramian`
* `Papers.arxiv_2510_17945.reachabilitySNR`, `Papers.arxiv_2510_17945.terminalHalfspaceProb`
* `Papers.arxiv_2510_17945.terminalHalfspaceProb_eq_iff_directionalMeanShift_eq`

## Source correspondence

* Section 2.1 (`\eqref{eq:sde}`–`\eqref{eq:Wc}`, Assumptions (i)–(iv), Remark 1):
  `ltiTransition`, `effortMatrix`, `moorePenrosePseudoInv`,
  `mul_moorePenrosePseudoInv_mul_effortMatrix`, `controlEnergy`, `terminalCovariance`,
  `controllabilityGramian`, `pseudoControllabilityGramian`, `reachabilitySNR`,
  `terminalStateLaw`, `terminalHalfspace`, `terminalHalfspaceProb`,
  `terminalHalfspaceProb_eq_one_sub_stdNormalCdf`,
  `terminalHalfspaceProb_eq_iff_directionalMeanShift_eq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

/-! ## Section 1: Standard Normal CDF and Quantile Function -/

/-- The standard normal CDF $\Phi(x) = \mathbb{P}(Z \le x)$ for $Z \sim \mathcal{N}(0, 1)$. -/
def stdNormalCdf (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- The standard normal quantile function $\Phi^{-1}(p)$ of $\mathcal{N}(0, 1)$. -/
def stdNormalQuantile (p : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile p

/-- Unfolding lemma for `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl

/-- Unfolding lemma for `stdNormalQuantile`. -/
theorem stdNormalQuantile_def (p : ℝ) :
    stdNormalQuantile p = (ProbabilityTheory.gaussianReal 0 1).quantile p := rfl

/-- Expression of the standard normal CDF in terms of the Gauss error function. -/
theorem stdNormalCdf_eq_erf (x : ℝ) : stdNormalCdf x = (1 + erf (x / √2)) / 2 :=
  TauCeti.Probability.cdf_gaussianReal_zero_one x

/-- Expression of the standard normal quantile on $(0, 1)$ in terms of `Real.erfInv`. -/
theorem stdNormalQuantile_eq_erfInv {p : ℝ} (hp : p ∈ Ioo 0 1) :
    stdNormalQuantile p = √2 * Real.erfInv (2 * p - 1) :=
  TauCeti.Probability.quantile_gaussianReal_zero_one hp

/-- The standard normal CDF is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  have h : stdNormalCdf = fun x ↦ (1 + erf (x / √2)) / 2 := funext stdNormalCdf_eq_erf
  rw [h]; fun_prop

/-- The standard normal CDF is strictly positive everywhere. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF is strictly less than $1$ everywhere. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Every value of the standard normal CDF lies in the open unit interval $(0, 1)$. -/
theorem stdNormalCdf_mem_Ioo (x : ℝ) : stdNormalCdf x ∈ Ioo 0 1 :=
  ⟨stdNormalCdf_pos x, stdNormalCdf_lt_one x⟩

/-- Reflection symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- At the origin, the standard normal CDF equals $1 / 2$. -/
@[simp, grind =] theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- The standard normal CDF right-inverts the standard normal quantile on $(0, 1)$. -/
@[simp, grind =] theorem stdNormalCdf_stdNormalQuantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    stdNormalCdf (stdNormalQuantile p) = p := by
  have hy : 2 * p - 1 ∈ Ioo (-1) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  rw [stdNormalCdf_eq_erf, stdNormalQuantile_eq_erfInv hp, mul_div_cancel_left₀ _ hsqrt,
    Real.erf_erfInv hy]
  ring

/-- The standard normal quantile left-inverts the standard normal CDF on all of $\mathbb{R}$. -/
@[simp, grind =] theorem stdNormalQuantile_stdNormalCdf (x : ℝ) :
    stdNormalQuantile (stdNormalCdf x) = x :=
  strictMono_stdNormalCdf.injective (stdNormalCdf_stdNormalQuantile (stdNormalCdf_mem_Ioo x))

/-- The standard normal quantile function is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Ioo 0 1) := by
  intro a ha b hb hab
  rwa [← strictMono_stdNormalCdf.lt_iff_lt, stdNormalCdf_stdNormalQuantile ha,
    stdNormalCdf_stdNormalQuantile hb]

/-- The standard normal quantile vanishes at probability $2^{-1}$. -/
@[simp, grind =] theorem stdNormalQuantile_inv_two : stdNormalQuantile 2⁻¹ = 0 := by
  have h : (2⁻¹ : ℝ) = 1 / 2 := (one_div 2).symm
  rw [h, ← stdNormalCdf_zero, stdNormalQuantile_stdNormalCdf]

/-- The standard normal quantile vanishes at probability $1 / 2$. -/
theorem stdNormalQuantile_half : stdNormalQuantile (1 / 2) = 0 := by
  simp

/-- Reflection antisymmetry of the standard normal quantile on $(0, 1)$. -/
theorem stdNormalQuantile_one_sub {p : ℝ} (hp : p ∈ Ioo 0 1) :
    stdNormalQuantile (1 - p) = -stdNormalQuantile p := by
  have hcdf : stdNormalCdf (-stdNormalQuantile p) = 1 - p := by
    rw [stdNormalCdf_neg, stdNormalCdf_stdNormalQuantile hp]
  rw [← hcdf, stdNormalQuantile_stdNormalCdf]

/-- As $p \to 0^+$, the standard normal quantile diverges to $-\infty$. -/
theorem tendsto_stdNormalQuantile_nhdsGT_zero : Tendsto stdNormalQuantile (𝓝[>] 0) atBot := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
  simp only [one_ne_zero, ↓reduceIte] at h
  exact EReal.tendsto_coe_nhds_bot_iff.mp h

/-- As $p \to 1^-$, the standard normal quantile diverges to $+\infty$. -/
theorem tendsto_stdNormalQuantile_nhdsLT_one : Tendsto stdNormalQuantile (𝓝[<] 1) atTop := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
  simp only [one_ne_zero, ↓reduceIte] at h
  exact EReal.tendsto_coe_nhds_top_iff.mp h

/-! ## Section 2: Moore-Penrose Pseudoinverse on Real Matrices -/

section MoorePenrose
variable {ι κ μ : Type*}

/-- Matrix multiplication corresponds to composition under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix μ κ ℝ) (B : Matrix κ ι ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  apply LinearMap.ext; intro x; ext i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

/-- The Moore-Penrose pseudoinverse $M^+$ of a real matrix $M \in \mathbb{R}^{\kappa \times \iota}$,
  defined via the canonical upstream `LinearMap.moorePenroseInverse`. -/
def moorePenrosePseudoInv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι ℝ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm M.toEuclideanLin.moorePenroseInverse

/-- Unfolding lemma for `moorePenrosePseudoInv`. -/
theorem moorePenrosePseudoInv_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι ℝ) :
    moorePenrosePseudoInv M = Matrix.toEuclideanLin.symm M.toEuclideanLin.moorePenroseInverse :=
  rfl

/-- The Euclidean linear map associated to `moorePenrosePseudoInv M` is
  `LinearMap.moorePenroseInverse M.toEuclideanLin`. -/
@[simp, grind =] theorem toEuclideanLin_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (moorePenrosePseudoInv M).toEuclideanLin = M.toEuclideanLin.moorePenroseInverse :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- First Moore-Penrose equation: $M M^+ M = M$. -/
@[simp, grind =] theorem mul_moorePenrosePseudoInv_mul [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) : M * moorePenrosePseudoInv M * M = M := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_moorePenrosePseudoInv,
    LinearMap.comp_assoc]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Moore-Penrose equation: $M^+ M M^+ = M^+$. -/
@[simp, grind =] theorem moorePenrosePseudoInv_mul_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) :
    moorePenrosePseudoInv M * M * moorePenrosePseudoInv M = moorePenrosePseudoInv M := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_moorePenrosePseudoInv,
    LinearMap.comp_assoc]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third Moore-Penrose equation: $M M^+$ is symmetric. -/
theorem isSymm_mul_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι ℝ) : (M * moorePenrosePseudoInv M).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_mul, toEuclideanLin_moorePenrosePseudoInv]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Transpose form of the third Moore-Penrose equation: $(M M^+)^\top = M M^+$. -/
theorem transpose_mul_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (M * moorePenrosePseudoInv M)ᵀ = M * moorePenrosePseudoInv M :=
  isSymm_mul_moorePenrosePseudoInv M

/-- Fourth Moore-Penrose equation: $M^+ M$ is symmetric. -/
theorem isSymm_moorePenrosePseudoInv_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι ℝ) : (moorePenrosePseudoInv M * M).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_mul, toEuclideanLin_moorePenrosePseudoInv]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'

/-- Transpose form of the fourth Moore-Penrose equation: $(M^+ M)^\top = M^+ M$. -/
theorem transpose_moorePenrosePseudoInv_mul [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (moorePenrosePseudoInv M * M)ᵀ = moorePenrosePseudoInv M * M :=
  isSymm_moorePenrosePseudoInv_mul M

/-- Uniqueness of the Moore-Penrose pseudoinverse from the four Moore-Penrose equations. -/
theorem eq_moorePenrosePseudoInv_of_penrose [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix κ ι ℝ} {X : Matrix ι κ ℝ}
    (h1 : M * X * M = M) (h2 : X * M * X = X) (h3 : (M * X)ᵀ = M * X) (h4 : (X * M)ᵀ = X * M) :
    X = moorePenrosePseudoInv M := by
  have hmp : LinearMap.IsMoorePenroseInverse M.toEuclideanLin X.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2
      (Matrix.isHermitian_iff_isSymm.mpr h3) (Matrix.isHermitian_iff_isSymm.mpr h4)
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_moorePenrosePseudoInv]
  exact hmp.unique (LinearMap.isMoorePenroseInverse_moorePenroseInverse _)

/-- The Moore-Penrose pseudoinverse commutes with matrix transposition:
  $(M^+)^\top = (M^\top)^+$. -/
theorem transpose_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι ℝ) : (moorePenrosePseudoInv M)ᵀ = moorePenrosePseudoInv Mᵀ := by
  refine eq_moorePenrosePseudoInv_of_penrose ?_ ?_ ?_ ?_
  · calc Mᵀ * (moorePenrosePseudoInv M)ᵀ * Mᵀ = (M * moorePenrosePseudoInv M * M)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ := by rw [mul_moorePenrosePseudoInv_mul]
  · calc (moorePenrosePseudoInv M)ᵀ * Mᵀ * (moorePenrosePseudoInv M)ᵀ =
          (moorePenrosePseudoInv M * M * moorePenrosePseudoInv M)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (moorePenrosePseudoInv M)ᵀ := by rw [moorePenrosePseudoInv_mul_moorePenrosePseudoInv]
  · rw [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (transpose_moorePenrosePseudoInv_mul M).symm
  · rw [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (transpose_mul_moorePenrosePseudoInv M).symm

/-- For a nonsingular square matrix $M$, the Moore-Penrose pseudoinverse coincides with $M^{-1}$. -/
theorem moorePenrosePseudoInv_eq_inv [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) : moorePenrosePseudoInv M = M⁻¹ := by
  symm; refine eq_moorePenrosePseudoInv_of_penrose ?_ ?_ ?_ ?_
  · rw [Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
  · rw [Matrix.mul_nonsing_inv _ hM, Matrix.transpose_one]
  · rw [Matrix.nonsing_inv_mul _ hM, Matrix.transpose_one]

/-- The Moore-Penrose pseudoinverse of a symmetric matrix is symmetric. -/
theorem isSymm_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (moorePenrosePseudoInv M).IsSymm := by
  change (moorePenrosePseudoInv M)ᵀ = moorePenrosePseudoInv M
  rw [transpose_moorePenrosePseudoInv, hM.eq]

/-- A symmetric matrix commutes with its Moore-Penrose pseudoinverse: $M M^+ = M^+ M$. -/
theorem mul_moorePenrosePseudoInv_comm_of_isSymm [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M * moorePenrosePseudoInv M = moorePenrosePseudoInv M * M := by
  calc M * moorePenrosePseudoInv M = (M * moorePenrosePseudoInv M)ᵀ :=
      (transpose_mul_moorePenrosePseudoInv M).symm
    _ = (moorePenrosePseudoInv M)ᵀ * Mᵀ := Matrix.transpose_mul _ _
    _ = moorePenrosePseudoInv M * M := by rw [(isSymm_moorePenrosePseudoInv hM).eq, hM.eq]

/-- The Moore-Penrose pseudoinverse of a positive-semidefinite matrix is positive-semidefinite. -/
theorem posSemidef_moorePenrosePseudoInv [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : (moorePenrosePseudoInv M).PosSemidef := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hpsymm : (moorePenrosePseudoInv M).IsSymm := isSymm_moorePenrosePseudoInv hsymm
  have hconj : (moorePenrosePseudoInv M)ᴴ * M * moorePenrosePseudoInv M =
      moorePenrosePseudoInv M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hpsymm.eq,
      moorePenrosePseudoInv_mul_moorePenrosePseudoInv]
  rw [← hconj]; exact hM.conjTranspose_mul_mul_same (moorePenrosePseudoInv M)

end MoorePenrose

/-! ## Section 3: Continuous-Time Linear-Gaussian Control Setup -/

section ControlSetup
variable {n m : Type*}

/-- Continuity of matrix multiplication in the entrywise product topology. -/
@[scoped fun_prop] theorem continuous_matrix_mul {k p : Type*} [Fintype k]
    {A : ℝ → Matrix n k ℝ} {B : ℝ → Matrix k p ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun s ↦ A s * B s) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun l _ ↦
    (((continuous_apply l).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply l).comp hB)))

/-- Continuity of matrix transposition in the entrywise product topology. -/
@[scoped fun_prop] theorem continuous_matrix_transpose {k : Type*}
    {A : ℝ → Matrix n k ℝ} (hA : Continuous A) : Continuous (fun s ↦ (A s)ᵀ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp hA)

/-- The quadratic effort matrix $M = B^\top \Sigma^{-1} B \in \mathbb{R}^{m \times m}$. -/
def effortMatrix [Fintype n] [DecidableEq n] (B : Matrix n m ℝ) (S : Matrix n n ℝ) :
    Matrix m m ℝ := Bᵀ * S⁻¹ * B

/-- Unfolding lemma for `effortMatrix`. -/
theorem effortMatrix_def [Fintype n] [DecidableEq n] (B : Matrix n m ℝ) (S : Matrix n n ℝ) :
    effortMatrix B S = Bᵀ * S⁻¹ * B := rfl

/-- If $\Sigma$ is symmetric, then $M = B^\top \Sigma^{-1} B$ is symmetric. -/
theorem isSymm_effortMatrix [Fintype n] [DecidableEq n] (B : Matrix n m ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : (effortMatrix B S).IsSymm := by
  change (Bᵀ * S⁻¹ * B)ᵀ = Bᵀ * S⁻¹ * B
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hS.eq, Matrix.mul_assoc]

/-- If $\Sigma$ is positive-semidefinite, then $M = B^\top \Sigma^{-1} B$ is
  positive-semidefinite. -/
theorem posSemidef_effortMatrix [Fintype n] [DecidableEq n] [Finite m]
    (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (effortMatrix B S).PosSemidef := by
  simpa [effortMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.inv.conjTranspose_mul_mul_same B

/-- The inner product of $u$ with $(B^\top \Sigma^{-1} B) v$ equals
  $\langle B u, \Sigma^{-1} B v \rangle$. -/
theorem inner_effortMatrix_toEuclideanLin [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (S : Matrix n n ℝ) (u v : EuclideanSpace ℝ m) :
    ⟪u, (effortMatrix B S).toEuclideanLin v⟫ =
      ⟪B.toEuclideanLin u, S⁻¹.toEuclideanLin (B.toEuclideanLin v)⟫ := by
  have hB : Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [effortMatrix, toEuclideanLin_mul, toEuclideanLin_mul,
    LinearMap.comp_apply, LinearMap.comp_apply, hB, LinearMap.adjoint_inner_right]

/-- When $\Sigma$ is positive-definite, $\ker(B^\top \Sigma^{-1} B) = \ker B$. -/
theorem ker_effortMatrix_eq_ker [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    LinearMap.ker (effortMatrix B S).toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
  ext u; simp only [LinearMap.mem_ker]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hquad : ⟪B.toEuclideanLin u, S⁻¹.toEuclideanLin (B.toEuclideanLin u)⟫ = 0 := by
      rw [← inner_effortMatrix_toEuclideanLin, hu, inner_zero_right]
    by_contra hBu
    have hBu' : (B.toEuclideanLin u).ofLp ≠ 0 := fun h ↦ hBu (by ext i; exact congrFun h i)
    have hpos := hS.inv.dotProduct_mulVec_pos hBu'
    have hinner : ⟪B.toEuclideanLin u, S⁻¹.toEuclideanLin (B.toEuclideanLin u)⟫ =
        star (B.toEuclideanLin u).ofLp ⬝ᵥ (S⁻¹ *ᵥ (B.toEuclideanLin u).ofLp) :=
      Matrix.inner_toEuclideanCLM S⁻¹ (B.toEuclideanLin u) (B.toEuclideanLin u)
    linarith
  · rw [effortMatrix, toEuclideanLin_mul, LinearMap.comp_apply, hu, map_zero]

/-- When $\Sigma$ is positive-definite, $B M^+ M = B$ for $M = B^\top \Sigma^{-1} B$. -/
@[simp, grind =] theorem mul_moorePenrosePseudoInv_mul_effortMatrix [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    B * moorePenrosePseudoInv (effortMatrix B S) * effortMatrix B S = B := by
  let M := effortMatrix B S
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext; intro u
  have hkerM :
      (moorePenrosePseudoInv M * M).toEuclideanLin u - u ∈ LinearMap.ker M.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
      ← Matrix.mul_assoc, mul_moorePenrosePseudoInv_mul, sub_self]
  rw [ker_effortMatrix_eq_ker B hS, LinearMap.mem_ker, map_sub, sub_eq_zero] at hkerM
  simpa only [Matrix.mul_assoc, toEuclideanLin_mul, LinearMap.comp_apply] using hkerM

/-- Transpose form: $M M^+ B^\top = B^\top$ for $M = B^\top \Sigma^{-1} B$ with $\Sigma \succ 0$. -/
@[simp, grind =] theorem effortMatrix_mul_moorePenrosePseudoInv_mul_transpose
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    effortMatrix B S * moorePenrosePseudoInv (effortMatrix B S) * Bᵀ = Bᵀ := by
  have hsymm : (effortMatrix B S).IsSymm :=
    isSymm_effortMatrix B (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian)
  have hpsymm : (moorePenrosePseudoInv (effortMatrix B S)).IsSymm :=
    isSymm_moorePenrosePseudoInv hsymm
  calc effortMatrix B S * moorePenrosePseudoInv (effortMatrix B S) * Bᵀ =
        (B * moorePenrosePseudoInv (effortMatrix B S) * effortMatrix B S)ᵀ := by
        simp only [Matrix.transpose_mul, hsymm.eq, hpsymm.eq, Matrix.mul_assoc]
    _ = Bᵀ := by rw [mul_moorePenrosePseudoInv_mul_effortMatrix B hS]

/-- The LTI state transition matrix $\Psi(t, s) = \exp((t - s) A)$. -/
def ltiTransition [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t s : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp ((t - s) • A)

/-- Unfolding lemma for `ltiTransition`. -/
theorem ltiTransition_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t s : ℝ) :
    ltiTransition A t s = NormedSpace.exp ((t - s) • A) := rfl

/-- At $s = t$, the LTI state transition matrix is the identity matrix. -/
@[simp, grind =] theorem ltiTransition_self [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) : ltiTransition A t t = 1 := by simp [ltiTransition]

open scoped Matrix.Norms.Frobenius in
/-- The LTI state transition matrix is continuous in its initial time argument $s$. -/
@[fun_prop] theorem continuous_ltiTransition [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) : Continuous (fun s ↦ ltiTransition A t s) :=
  NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)

/-- Entrywise interval integral $\int_a^b F(s) \, ds \in \mathbb{R}^{n \times n}$ of a
  matrix-valued function, independent of any choice of matrix norm. -/
def matrixIntervalIntegral (F : ℝ → Matrix n n ℝ) (a b : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ s in a..b, F s i j

/-- Unfolding lemma for `matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_def (F : ℝ → Matrix n n ℝ) (a b : ℝ) :
    matrixIntervalIntegral F a b = Matrix.of fun i j ↦ ∫ s in a..b, F s i j := rfl

/-- Entrywise evaluation of `matrixIntervalIntegral`. -/
@[simp, grind =] theorem matrixIntervalIntegral_apply (F : ℝ → Matrix n n ℝ) (a b : ℝ) (i j : n) :
    matrixIntervalIntegral F a b i j = ∫ s in a..b, F s i j := rfl

/-- The quadratic control energy $E(u) = \frac{1}{2} \int_0^T \langle u_s, M u_s \rangle \, ds$. -/
def controlEnergy [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ m) : ℝ :=
  (1 / 2) * ∫ s in (0 : ℝ)..T, ⟪u s, M.toEuclideanLin (u s)⟫

/-- Unfolding lemma for `controlEnergy`. -/
theorem controlEnergy_def [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ m) :
    controlEnergy M T u = (1 / 2) * ∫ s in (0 : ℝ)..T, ⟪u s, M.toEuclideanLin (u s)⟫ := rfl

/-- The terminal noise covariance matrix
  $V_T = \int_0^T \Psi(T, s) \Sigma \Psi(T, s)^\top \, ds$. -/
def terminalCovariance [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (S : Matrix n n ℝ) (T : ℝ) : Matrix n n ℝ :=
  matrixIntervalIntegral (fun s ↦ Ψ T s * S * (Ψ T s)ᵀ) 0 T

/-- Unfolding lemma for `terminalCovariance`. -/
theorem terminalCovariance_def [Fintype n] (Ψ : ℝ → ℝ → Matrix n n ℝ) (S : Matrix n n ℝ) (T : ℝ) :
    terminalCovariance Ψ S T = matrixIntervalIntegral (fun s ↦ Ψ T s * S * (Ψ T s)ᵀ) 0 T := rfl

/-- LTI specialization of the terminal noise covariance matrix. -/
def ltiTerminalCovariance [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) (T : ℝ) :
    Matrix n n ℝ := terminalCovariance (ltiTransition A) S T

/-- Unfolding lemma for `ltiTerminalCovariance`. -/
theorem ltiTerminalCovariance_def [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) (T : ℝ) :
    ltiTerminalCovariance A S T = terminalCovariance (ltiTransition A) S T := rfl

/-- The $M$-weighted controllability Gramian
  $W_c^M = \int_0^T \Psi(T, s) B M^{-1} B^\top \Psi(T, s)^\top \, ds$. -/
def controllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) : Matrix n n ℝ :=
  matrixIntervalIntegral (fun s ↦ Ψ T s * B * M⁻¹ * Bᵀ * (Ψ T s)ᵀ) 0 T

/-- Unfolding lemma for `controllabilityGramian`. -/
theorem controllabilityGramian_def [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    controllabilityGramian Ψ B M T =
      matrixIntervalIntegral (fun s ↦ Ψ T s * B * M⁻¹ * Bᵀ * (Ψ T s)ᵀ) 0 T := rfl

/-- LTI specialization of the $M$-weighted controllability Gramian. -/
def ltiControllabilityGramian [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) : Matrix n n ℝ :=
  controllabilityGramian (ltiTransition A) B M T

/-- Unfolding lemma for `ltiControllabilityGramian`. -/
theorem ltiControllabilityGramian_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    ltiControllabilityGramian A B M T = controllabilityGramian (ltiTransition A) B M T := rfl

/-- The Moore-Penrose $M^+$-weighted controllability Gramian $W_c^{M^+}$. -/
def pseudoControllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) : Matrix n n ℝ :=
  matrixIntervalIntegral (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) 0 T

/-- Unfolding lemma for `pseudoControllabilityGramian`. -/
theorem pseudoControllabilityGramian_def [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    pseudoControllabilityGramian Ψ B M T =
      matrixIntervalIntegral
        (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) 0 T := rfl

/-- LTI specialization of the pseudoinverse controllability Gramian. -/
def ltiPseudoControllabilityGramian [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) : Matrix n n ℝ :=
  pseudoControllabilityGramian (ltiTransition A) B M T

/-- Unfolding lemma for `ltiPseudoControllabilityGramian`. -/
theorem ltiPseudoControllabilityGramian_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    ltiPseudoControllabilityGramian A B M T =
      pseudoControllabilityGramian (ltiTransition A) B M T := rfl

/-- When $M$ is nonsingular, $W_c^{M^+} = W_c^M$. -/
theorem pseudoControllabilityGramian_eq_controllabilityGramian
    [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : IsUnit M.det) (T : ℝ) :
    pseudoControllabilityGramian Ψ B M T = controllabilityGramian Ψ B M T := by
  rw [pseudoControllabilityGramian, controllabilityGramian, moorePenrosePseudoInv_eq_inv hM]

/-- The directional reachability SNR
  $R_T^2(w) = \langle w, W_c w \rangle / \langle w, V_T w \rangle$. -/
def reachabilitySNR [Fintype n] [DecidableEq n]
    (Wc VT : Matrix n n ℝ) (w : EuclideanSpace ℝ n) : ℝ :=
  ⟪w, Wc.toEuclideanLin w⟫ / ⟪w, VT.toEuclideanLin w⟫

/-- Unfolding lemma for `reachabilitySNR`. -/
theorem reachabilitySNR_def [Fintype n] [DecidableEq n]
    (Wc VT : Matrix n n ℝ) (w : EuclideanSpace ℝ n) :
    reachabilitySNR Wc VT w = ⟪w, Wc.toEuclideanLin w⟫ / ⟪w, VT.toEuclideanLin w⟫ := rfl

/-- The control-induced terminal mean shift $\int_0^T \Psi(T, s) B u_s \, ds \in \mathbb{R}^n$. -/
def terminalMeanShift [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  ∫ s in (0 : ℝ)..T, (Ψ T s * B).toEuclideanLin (u s)

/-- Unfolding lemma for `terminalMeanShift`. -/
theorem terminalMeanShift_def [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ m) :
    terminalMeanShift Ψ B T u = ∫ s in (0 : ℝ)..T, (Ψ T s * B).toEuclideanLin (u s) := rfl

/-- The scalar directional mean shift
  $\delta(u) = \langle w, \int_0^T \Psi(T, s) B u_s \, ds \rangle$. -/
def directionalMeanShift [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (w : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) : ℝ :=
  ⟪w, terminalMeanShift Ψ B T u⟫

/-- Unfolding lemma for `directionalMeanShift`. -/
theorem directionalMeanShift_def [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (w : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) :
    directionalMeanShift Ψ B T w u = ⟪w, terminalMeanShift Ψ B T u⟫ := rfl

/-- The Gaussian law $\mathcal{N}(\Psi(T, 0) x_0 + \int_0^T \Psi(T, s) B u_s \, ds, V_T)$ of
  $X_T$. -/
def terminalStateLaw [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) : Measure (EuclideanSpace ℝ n) :=
  ProbabilityTheory.multivariateGaussian
    ((Ψ T 0).toEuclideanLin x₀ + terminalMeanShift Ψ B T u) (terminalCovariance Ψ S T)

/-- Unfolding lemma for `terminalStateLaw`. -/
theorem terminalStateLaw_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) : terminalStateLaw Ψ B S T x₀ u =
      ProbabilityTheory.multivariateGaussian
        ((Ψ T 0).toEuclideanLin x₀ + terminalMeanShift Ψ B T u) (terminalCovariance Ψ S T) := rfl

/-- The terminal halfspace event $A = \{x \in \mathbb{R}^n \mid \langle w, x \rangle \ge a\}$. -/
def terminalHalfspace [Fintype n] (w : EuclideanSpace ℝ n) (a : ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | a ≤ ⟪w, x⟫}

/-- Unfolding lemma for `terminalHalfspace`. -/
theorem terminalHalfspace_def [Fintype n] (w : EuclideanSpace ℝ n) (a : ℝ) :
    terminalHalfspace w a = {x | a ≤ ⟪w, x⟫} := rfl

/-- Membership in `terminalHalfspace`. -/
@[simp, grind =] theorem mem_terminalHalfspace_iff [Fintype n] {w x : EuclideanSpace ℝ n} {a : ℝ} :
    x ∈ terminalHalfspace w a ↔ a ≤ ⟪w, x⟫ := Iff.rfl

/-- The terminal halfspace probability $\mathbb{P}_u(\langle w, X_T \rangle \ge a)$. -/
def terminalHalfspaceProb [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    (T : ℝ) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m) : ℝ :=
  (terminalStateLaw Ψ B S T x₀ u).real (terminalHalfspace w a)

/-- Unfolding lemma for `terminalHalfspaceProb`. -/
theorem terminalHalfspaceProb_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    (T : ℝ) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m) :
    terminalHalfspaceProb Ψ B S T x₀ w a u =
      (terminalStateLaw Ψ B S T x₀ u).real (terminalHalfspace w a) := rfl

/-! ### Matrix Integral Helpers and Gramian Positivity -/

/-- Every entry of a continuous matrix-valued function is interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_matrix_entries_of_continuous {F : ℝ → Matrix n n ℝ} (hF : Continuous F)
    (a b : ℝ) (i j : n) : IntervalIntegrable (fun s ↦ F s i j) volume a b :=
  ((continuous_apply j).comp ((continuous_apply i).comp hF)).intervalIntegrable a b

/-- Interval integral commutes with finite sums of real-valued interval-integrable functions. -/
private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext t; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Quadratic-form evaluation of `matrixIntervalIntegral` commutes with integration. -/
private theorem dotProduct_mulVec_matrixIntervalIntegral [Fintype n] {F : ℝ → Matrix n n ℝ}
    {a b : ℝ} (hF : ∀ i j, IntervalIntegrable (fun s ↦ F s i j) volume a b) (x y : n → ℝ) :
    star x ⬝ᵥ (matrixIntervalIntegral F a b *ᵥ y) =
      ∫ s in a..b, star x ⬝ᵥ (F s *ᵥ y) := by
  have hexp : ∀ A : Matrix n n ℝ,
      star x ⬝ᵥ (A *ᵥ y) = ∑ i : n, ∑ j : n, x i * (A i j * y j) := fun A ↦ by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp]
  simp_rw [hexp, matrixIntervalIntegral_apply]
  have h1 : ∀ i : n, (∑ j : n, x i * ((∫ s in a..b, F s i j) * y j)) =
      ∫ s in a..b, ∑ j : n, x i * (F s i j * y j) := fun i ↦ by
    rw [intervalIntegral_finset_sum Finset.univ
      fun j _ ↦ ((hF i j).mul_const (y j)).const_mul (x i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  simp_rw [h1]
  have hint : ∀ i : n, IntervalIntegrable (fun s ↦ ∑ j : n, x i * (F s i j * y j)) volume a b :=
    fun i ↦ by
      convert IntervalIntegrable.sum Finset.univ
        fun j _ ↦ ((hF i j).mul_const (y j)).const_mul (x i) using 1
      ext s; simp [Finset.sum_apply]
  exact (intervalIntegral_finset_sum Finset.univ fun i _ ↦ hint i).symm

/-- Inner-product evaluation of `matrixIntervalIntegral` commutes with integration. -/
theorem inner_matrixIntervalIntegral [Fintype n] [DecidableEq n] {F : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun s ↦ F s i j) volume a b) (x y : EuclideanSpace ℝ n) :
    ⟪x, (matrixIntervalIntegral F a b).toEuclideanLin y⟫ =
      ∫ s in a..b, ⟪x, (F s).toEuclideanLin y⟫ := by
  have hinner : ∀ A : Matrix n n ℝ, ⟪x, A.toEuclideanLin y⟫ = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) :=
    fun A ↦ Matrix.inner_toEuclideanCLM A x y
  simp_rw [hinner]
  exact dotProduct_mulVec_matrixIntervalIntegral hF x.ofLp y.ofLp

/-- Any entrywise interval integral of symmetric matrices is symmetric. -/
private theorem isSymm_matrixIntervalIntegral {F : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hFs : ∀ s, (F s).IsSymm) : (matrixIntervalIntegral F a b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixIntervalIntegral_apply]
  exact intervalIntegral.integral_congr fun s _ ↦ congrFun (congrFun (hFs s) i) j

/-- Any entrywise interval integral of PSD matrices with integrable entries over $[a, b]$ is PSD. -/
private theorem posSemidef_matrixIntervalIntegral [Finite n] {F : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ i j, IntervalIntegrable (fun s ↦ F s i j) volume a b)
    (hFs : ∀ s, (F s).PosSemidef) : (matrixIntervalIntegral F a b).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_matrixIntervalIntegral fun s ↦ Matrix.isHermitian_iff_isSymm.mp (hFs s).isHermitian
  · rw [dotProduct_mulVec_matrixIntervalIntegral hF x x]
    exact intervalIntegral.integral_nonneg hab fun s _ ↦ (hFs s).dotProduct_mulVec_nonneg x

/-- If $\Sigma$ is symmetric, then the terminal covariance $V_T$ is symmetric. -/
theorem isSymm_terminalCovariance [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.IsSymm) (T : ℝ) :
    (terminalCovariance Ψ S T).IsSymm := by
  refine isSymm_matrixIntervalIntegral fun s ↦ ?_
  change (Ψ T s * S * (Ψ T s)ᵀ)ᵀ = Ψ T s * S * (Ψ T s)ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- If $\Sigma$ is positive-semidefinite, $s \mapsto \Psi(T, s)$ is continuous, and $0 \le T$,
  then $V_T$ is positive-semidefinite. -/
theorem posSemidef_terminalCovariance [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) {T : ℝ} (hT : 0 ≤ T)
    (hΨ : Continuous (fun s ↦ Ψ T s)) : (terminalCovariance Ψ S T).PosSemidef := by
  have hcont : Continuous (fun s ↦ Ψ T s * S * (Ψ T s)ᵀ) := by fun_prop
  refine posSemidef_matrixIntervalIntegral hT
    (intervalIntegrable_matrix_entries_of_continuous hcont 0 T) fun s ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same (Ψ T s)

/-- If $M$ is symmetric, then the controllability Gramian $W_c^M$ is symmetric. -/
theorem isSymm_controllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm) (T : ℝ) :
    (controllabilityGramian Ψ B M T).IsSymm := by
  refine isSymm_matrixIntervalIntegral fun s ↦ ?_
  change (Ψ T s * B * M⁻¹ * Bᵀ * (Ψ T s)ᵀ)ᵀ = Ψ T s * B * M⁻¹ * Bᵀ * (Ψ T s)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq]
  simp only [Matrix.mul_assoc]

/-- If $M$ is positive-semidefinite, $s \mapsto \Psi(T, s)$ is continuous, and $0 \le T$,
  then $W_c^M$ is positive-semidefinite. -/
theorem posSemidef_controllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s)) :
    (controllabilityGramian Ψ B M T).PosSemidef := by
  have hcont : Continuous (fun s ↦ Ψ T s * B * M⁻¹ * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  refine posSemidef_matrixIntervalIntegral hT
    (intervalIntegrable_matrix_entries_of_continuous hcont 0 T) fun s ↦ ?_
  have h1 : (Ψ T s * B * M⁻¹ * (Ψ T s * B)ᴴ).PosSemidef :=
    hM.inv.mul_mul_conjTranspose_same (Ψ T s * B)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h1

/-- If $M$ is symmetric, then the pseudoinverse controllability Gramian $W_c^{M^+}$ is symmetric. -/
theorem isSymm_pseudoControllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm) (T : ℝ) :
    (pseudoControllabilityGramian Ψ B M T).IsSymm := by
  refine isSymm_matrixIntervalIntegral fun s ↦ ?_
  have hMp : (moorePenrosePseudoInv M).IsSymm := isSymm_moorePenrosePseudoInv hM
  change (Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ)ᵀ =
    Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMp.eq, Matrix.mul_assoc]

/-- If $M$ is positive-semidefinite, $s \mapsto \Psi(T, s)$ is continuous, and $0 \le T$,
  then $W_c^{M^+}$ is positive-semidefinite. -/
theorem posSemidef_pseudoControllabilityGramian [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s)) :
    (pseudoControllabilityGramian Ψ B M T).PosSemidef := by
  have hcont : Continuous (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) := by
    fun_prop
  refine posSemidef_matrixIntervalIntegral hT
    (intervalIntegrable_matrix_entries_of_continuous hcont 0 T) fun s ↦ ?_
  have hMp : (moorePenrosePseudoInv M).PosSemidef := posSemidef_moorePenrosePseudoInv hM
  have h1 : (Ψ T s * B * moorePenrosePseudoInv M * (Ψ T s * B)ᴴ).PosSemidef :=
    hMp.mul_mul_conjTranspose_same (Ψ T s * B)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h1

/-- For an LTI system with $\Sigma \succ 0$ and horizon $T > 0$, $V_T$ is positive-definite. -/
theorem posDef_ltiTerminalCovariance [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) {T : ℝ} (hT : 0 < T) :
    (ltiTerminalCovariance A S T).PosDef := by
  have hΨ : Continuous (fun s ↦ ltiTransition A T s) := continuous_ltiTransition A T
  have hpsd : (ltiTerminalCovariance A S T).PosSemidef :=
    posSemidef_terminalCovariance (ltiTransition A) hS.posSemidef hT.le hΨ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hcont : Continuous (fun s ↦ ltiTransition A T s * S * (ltiTransition A T s)ᵀ) := by
    fun_prop
  have hF := intervalIntegrable_matrix_entries_of_continuous hcont 0 T
  rw [ltiTerminalCovariance, terminalCovariance,
    dotProduct_mulVec_matrixIntervalIntegral hF x x]
  have hqcont : Continuous
      (fun s ↦ star x ⬝ᵥ ((ltiTransition A T s * S * (ltiTransition A T s)ᵀ) *ᵥ x)) := by
    simp_rw [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <|
      continuous_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply j).comp ((continuous_apply i).comp hcont)).mul continuous_const)
  refine intervalIntegral.integral_pos hT hqcont.continuousOn
    (fun s _ ↦ ?_) ⟨T, right_mem_Icc.mpr hT.le, ?_⟩
  · have h_s : (ltiTransition A T s * S * (ltiTransition A T s)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.posSemidef.mul_mul_conjTranspose_same (ltiTransition A T s)
    exact h_s.dotProduct_mulVec_nonneg x
  · rw [ltiTransition_self, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    exact hS.dotProduct_mulVec_pos hx

/-! ### Closed-Form Terminal Halfspace Probability and Quantile Shift -/

/-- Closed-form expression for the terminal halfspace probability in terms of $1 - \Phi(\cdot)$. -/
theorem terminalHalfspaceProb_eq_one_sub_stdNormalCdf
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) :
    terminalHalfspaceProb Ψ B S T x₀ w a u = 1 - stdNormalCdf
        ((a - (⟪w, (Ψ T 0).toEuclideanLin x₀⟫ + directionalMeanShift Ψ B T w u)) /
          √⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) := by
  let m_u := (Ψ T 0).toEuclideanLin x₀ + terminalMeanShift Ψ B T u
  let VT := terminalCovariance Ψ S T
  let v : ℝ≥0 := (⟪w, VT.toEuclideanLin w⟫).toNNReal
  have hv : v ≠ 0 := by simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
  have hv_coe : (v : ℝ) = ⟪w, VT.toEuclideanLin w⟫ := Real.coe_toNNReal _ hwV.le
  have hpre : terminalHalfspace w a = (fun x : EuclideanSpace ℝ n ↦ ⟪w, x⟫) ⁻¹' Ici a := rfl
  have hmap : ((multivariateGaussian m_u VT).map (fun x ↦ ⟪w, x⟫)).real (Ici a) =
      terminalHalfspaceProb Ψ B S T x₀ w a u := by
    rw [terminalHalfspaceProb, terminalStateLaw, hpre,
      MeasureTheory.map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rw [← hmap, TauCeti.Probability.map_inner_multivariateGaussian m_u w hV]
  have : NullSingletonClass (gaussianReal ⟪w, m_u⟫ v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := ⟪w, m_u⟫) hv
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv, hv_coe, ← stdNormalCdf_def]
  simp [m_u, VT, inner_add_right, directionalMeanShift]

/-- Closed-form expression for the terminal halfspace probability in terms of $\Phi(\cdot)$. -/
theorem terminalHalfspaceProb_eq_stdNormalCdf
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) :
    terminalHalfspaceProb Ψ B S T x₀ w a u = stdNormalCdf
        ((⟪w, (Ψ T 0).toEuclideanLin x₀⟫ + directionalMeanShift Ψ B T w u - a) /
          √⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) := by
  rw [terminalHalfspaceProb_eq_one_sub_stdNormalCdf Ψ B S T x₀ w a u hV hwV, ← stdNormalCdf_neg]
  congr 1; ring

/-- When $w^\top V_T w > 0$, the terminal halfspace probability lies strictly in $(0, 1)$. -/
theorem terminalHalfspaceProb_mem_Ioo [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) :
    terminalHalfspaceProb Ψ B S T x₀ w a u ∈ Ioo 0 1 := by
  rw [terminalHalfspaceProb_eq_stdNormalCdf Ψ B S T x₀ w a u hV hwV]
  exact stdNormalCdf_mem_Ioo _

/-- At zero control $u \equiv 0$, the terminal mean shift vanishes. -/
@[simp, grind =] theorem terminalMeanShift_zero [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) :
    terminalMeanShift Ψ B T 0 = 0 := by simp [terminalMeanShift]

/-- At zero control $u \equiv 0$, the directional mean shift vanishes. -/
@[simp, grind =] theorem directionalMeanShift_zero [Fintype n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) :
    directionalMeanShift Ψ B T w 0 = 0 := by simp [directionalMeanShift]

/-- At zero control $u \equiv 0$, the control energy vanishes. -/
@[simp, grind =] theorem controlEnergy_zero [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (T : ℝ) : controlEnergy M T 0 = 0 := by simp [controlEnergy]

/-- The standard normal quantile of the terminal halfspace probability under control $u$. -/
theorem stdNormalQuantile_terminalHalfspaceProb
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) :
    stdNormalQuantile (terminalHalfspaceProb Ψ B S T x₀ w a u) =
      (⟪w, (Ψ T 0).toEuclideanLin x₀⟫ + directionalMeanShift Ψ B T w u - a) /
        √⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ := by
  rw [terminalHalfspaceProb_eq_stdNormalCdf Ψ B S T x₀ w a u hV hwV, stdNormalQuantile_stdNormalCdf]

/-- Equivalence between achieving target probability $p_1 \in (0, 1)$ and directional mean shift
  $\delta(u) = (\Phi^{-1}(p_1) - \Phi^{-1}(p_0)) \sqrt{w^\top V_T w}$. -/
theorem terminalHalfspaceProb_eq_iff_directionalMeanShift_eq
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m) {p₁ : ℝ}
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) (hp₁ : p₁ ∈ Ioo 0 1) :
    terminalHalfspaceProb Ψ B S T x₀ w a u = p₁ ↔ directionalMeanShift Ψ B T w u =
        (stdNormalQuantile p₁ - stdNormalQuantile (terminalHalfspaceProb Ψ B S T x₀ w a 0)) *
        √⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ := by
  have hsqrt : (√⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hwV).ne'
  have h0 := stdNormalQuantile_terminalHalfspaceProb Ψ B S T x₀ w a 0 hV hwV
  rw [directionalMeanShift_zero, add_zero] at h0
  rw [terminalHalfspaceProb_eq_stdNormalCdf Ψ B S T x₀ w a u hV hwV, h0]
  constructor
  · intro h; have hq := congrArg stdNormalQuantile h
    rw [stdNormalQuantile_stdNormalCdf] at hq; rw [← hq]; field_simp [hsqrt]; ring
  · intro h; rw [← stdNormalCdf_stdNormalQuantile hp₁]; congr 1; rw [h]; field_simp [hsqrt]; ring

end ControlSetup

end Papers.arxiv_2510_17945
