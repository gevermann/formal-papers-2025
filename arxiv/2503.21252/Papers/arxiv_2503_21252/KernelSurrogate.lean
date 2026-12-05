module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.MLErrorBounds
public import Papers.arxiv_2503_21252.ReducedBasisPod
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Vector-Valued Kernel Surrogate Models and Gaussian Radial Basis Interpolation

Formalizes symmetric matrix-valued and scalar-diagonal kernel hypothesis spaces, the block Gram
system and coordinatewise scalar decoupling, strict positive definiteness on distinct centers for
kernels strictly conditionally positive definite on $\bot$ (including the Gaussian kernel), unique
exact and Tikhonov-regularized solvability, the quantitative $\eta \to 0^+$ uniform training-error
bound, automatic initial-condition inheritance from reduced-basis trajectories, the Gaussian kernel
Fréchet derivative, and canonical `MLSurrogate` packaging.

## Main declarations

- `Papers.arxiv_2503_21252.MatrixKernel`, `Papers.arxiv_2503_21252.scalarDiagKernel`,
  `Papers.arxiv_2503_21252.kernelEval`, `Papers.arxiv_2503_21252.kernelHypothesisSpace`,
  `Papers.arxiv_2503_21252.kernelEval_mem_kernelHypothesisSpace`
- `Papers.arxiv_2503_21252.blockGramMatrix`, `Papers.arxiv_2503_21252.regBlockGramMatrix`,
  `Papers.arxiv_2503_21252.scalarGramMatrix`, `Papers.arxiv_2503_21252.regScalarGramMatrix`,
  `Papers.arxiv_2503_21252.regBlockGramMatrix_scalarDiag_mulVec_eq_iff`
- `Papers.arxiv_2503_21252.posDef_scalarGramMatrix_of_isStrictlyCPD`,
  `Papers.arxiv_2503_21252.posDef_scalarGramMatrix_gaussianKernel`,
  `Papers.arxiv_2503_21252.posDef_blockGramMatrix_scalarDiag`,
  `Papers.arxiv_2503_21252.existsUnique_regKernelCoeffs`,
  `Papers.arxiv_2503_21252.regScalarKernelCoeffs`,
  `Papers.arxiv_2503_21252.norm_sub_kernelEval_regScalarKernelCoeffs_le`,
  `Papers.arxiv_2503_21252.exists_eta_isUniformlyWithinTol`
- `Papers.arxiv_2503_21252.regScalarKernelCoeffs_mlDofIndex_zero`,
  `Papers.arxiv_2503_21252.kernelEval_regScalarKernelCoeffs_mlDofIndex_zero`,
  `Papers.arxiv_2503_21252.fderiv_kernelEval_regScalarKernelCoeffs_mlDofIndex_zero`
- `Papers.arxiv_2503_21252.hasFDerivAt_gaussianKernel`,
  `Papers.arxiv_2503_21252.partialDeriv_gaussianKernel`,
  `Papers.arxiv_2503_21252.gaussianKernel_partialDeriv_at_pointZeroOne_ne_paperTypo`,
  `Papers.arxiv_2503_21252.gaussianKernelMLSurrogate`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbDofVec`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbGaussianKernelMLSurrogate`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Subsection 6.2
  (`ssec:kernel_methods`), connected to Section 4.

## Formalization notes

In Subsection 6.2 (`RB_ML_1.tex`, lines 918--925), the coordinate partial derivative of
$K(\mu, \mu_j) = e^{-0.01 \|\mu - \mu_j\|_{\mathbb{R}^P}^2} I_q$ is printed with prefactor
$-2 \times 10^{-4}$ instead of $-2 \times 0.01 = -2 \times 10^{-2}$; see
`gaussianKernel_partialDeriv_at_pointZeroOne_ne_paperTypo` and `Papers/arxiv_2503_21252/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

/-! ### 1. Matrix-Valued Kernels, Hypothesis Space, and Block/Scalar Gram Systems -/

/-- Symmetric matrix-valued kernel $K : \mathbb{R}^P \times \mathbb{R}^P \to \mathbb{R}^{q\times q}$
with $K(\mu, \tilde{\mu}) = K(\tilde{\mu}, \mu)^{\mathsf{T}}$. -/
structure MatrixKernel (P q : ℕ) where
  /-- Matrix-valued kernel evaluation map $(\mu, \tilde{\mu}) \mapsto K(\mu, \tilde{\mu})$. -/
  eval : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → Matrix (Fin q) (Fin q) ℝ
  /-- Kernel symmetry $K(\mu, \tilde{\mu}) = K(\tilde{\mu}, \mu)^{\mathsf{T}}$. -/
  symm : ∀ μ ν, eval μ ν = (eval ν μ).transpose

/-- Isotropic scalar-diagonal matrix kernel $K(\mu, \tilde{\mu}) = \phi(\mu, \tilde{\mu}) I_q$. -/
def scalarDiagKernel (P q : ℕ) (φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (hsymm : ∀ x y, φ x y = φ y x) : MatrixKernel P q where
  eval μ ν := φ μ ν • (1 : Matrix (Fin q) (Fin q) ℝ)
  symm μ ν := by simp [hsymm μ ν]

@[simp, grind =] theorem scalarDiagKernel_eval (P q : ℕ)
    (φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (hsymm : ∀ x y, φ x y = φ y x) (μ ν : EuclideanSpace ℝ (Fin P)) :
    (scalarDiagKernel P q φ hsymm).eval μ ν = φ μ ν • (1 : Matrix (Fin q) (Fin q) ℝ) := by rfl

section KernelSpace

variable {P q M : ℕ} (K : MatrixKernel P q) (centers : Fin M → EuclideanSpace ℝ (Fin P))

/-- Vector-valued kernel expansion $T(\mu) = \sum_{j=1}^M K(\mu, \mu_j) \alpha_j$. -/
def kernelEval (α : Fin M → EuclideanSpace ℝ (Fin q)) (μ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun r ↦ ∑ j : Fin M, ((K.eval μ (centers j)).mulVec (α j).ofLp) r

@[simp, grind =] theorem kernelEval_apply (α : Fin M → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin P)) (r : Fin q) :
    kernelEval K centers α μ r =
      ∑ j : Fin M, ((K.eval μ (centers j)).mulVec (α j).ofLp) r := by rfl

/-- Vector-valued kernel hypothesis space
$\mathcal{F} = \mathrm{span}\{\mu \mapsto K(\mu, \mu_j) v\}$. -/
def kernelHypothesisSpace : Submodule ℝ (EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin q)) :=
  Submodule.span ℝ {f | ∃ (j : Fin M) (v : EuclideanSpace ℝ (Fin q)),
    f = fun μ ↦ WithLp.toLp 2 ((K.eval μ (centers j)).mulVec v.ofLp)}

theorem kernelHypothesisSpace_def : kernelHypothesisSpace K centers =
    Submodule.span ℝ {f | ∃ (j : Fin M) (v : EuclideanSpace ℝ (Fin q)),
      f = fun μ ↦ WithLp.toLp 2 ((K.eval μ (centers j)).mulVec v.ofLp)} := by rfl

/-- Every expansion `kernelEval K centers α` belongs to `kernelHypothesisSpace K centers`. -/
theorem kernelEval_mem_kernelHypothesisSpace (α : Fin M → EuclideanSpace ℝ (Fin q)) :
    kernelEval K centers α ∈ kernelHypothesisSpace K centers := by
  have hexp : kernelEval K centers α = ∑ j : Fin M,
      fun μ ↦ WithLp.toLp 2 ((K.eval μ (centers j)).mulVec (α j).ofLp) := by
    ext μ r; simp [Finset.sum_apply]
  rw [hexp, kernelHypothesisSpace_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, α j, rfl⟩

/-- Block kernel Gram matrix $A = (K(\mu_i, \mu_j))_{(i,r),(j,s)}$. -/
def blockGramMatrix : Matrix (Fin M × Fin q) (Fin M × Fin q) ℝ :=
  Matrix.of fun p₁ p₂ ↦ K.eval (centers p₁.1) (centers p₂.1) p₁.2 p₂.2

@[simp, grind =] theorem blockGramMatrix_apply (p₁ p₂ : Fin M × Fin q) :
    blockGramMatrix K centers p₁ p₂ = K.eval (centers p₁.1) (centers p₂.1) p₁.2 p₂.2 := by rfl

/-- Nodal interpolation $T(\mu_i) = y_i$ at all centers is equivalent to $A \alpha = y$. -/
theorem kernelEval_centers_eq_iff_blockGramMatrix_mulVec (α y : Fin M → EuclideanSpace ℝ (Fin q)) :
    (∀ i : Fin M, kernelEval K centers α (centers i) = y i) ↔
      (blockGramMatrix K centers).mulVec (fun p ↦ (α p.1).ofLp p.2) =
        fun p ↦ (y p.1).ofLp p.2 := by
  have hmul : ∀ i r, (blockGramMatrix K centers).mulVec (fun p ↦ (α p.1).ofLp p.2) (i, r) =
      kernelEval K centers α (centers i) r := fun i r ↦ by
    simp only [Matrix.mulVec, dotProduct, blockGramMatrix_apply, Fintype.sum_prod_type,
      kernelEval_apply]
  exact ⟨fun h ↦ by ext ⟨i, r⟩; rw [hmul i r, h i],
    fun h i ↦ by ext r; rw [← hmul i r]; exact congrFun h (i, r)⟩

/-- Tikhonov-regularized block kernel matrix $A + \eta I_{M \times q}$. -/
def regBlockGramMatrix (η : ℝ) : Matrix (Fin M × Fin q) (Fin M × Fin q) ℝ :=
  blockGramMatrix K centers + η • (1 : Matrix (Fin M × Fin q) (Fin M × Fin q) ℝ)

theorem regBlockGramMatrix_def (η : ℝ) : regBlockGramMatrix K centers η =
    blockGramMatrix K centers + η • (1 : Matrix (Fin M × Fin q) (Fin M × Fin q) ℝ) := by rfl

@[simp] theorem regBlockGramMatrix_zero :
    regBlockGramMatrix K centers 0 = blockGramMatrix K centers := by simp [regBlockGramMatrix_def]

end KernelSpace

section ScalarGram

variable {P M : ℕ} (φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
  (centers : Fin M → EuclideanSpace ℝ (Fin P))

/-- Scalar kernel Gram matrix $G_{ij} = \phi(\mu_i, \mu_j) \in \mathbb{R}^{M \times M}$. -/
def scalarGramMatrix : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ φ (centers i) (centers j)

@[simp, grind =] theorem scalarGramMatrix_apply (i j : Fin M) :
    scalarGramMatrix φ centers i j = φ (centers i) (centers j) := by rfl

/-- Tikhonov-regularized scalar Gram matrix $G + \eta I_M \in \mathbb{R}^{M \times M}$. -/
def regScalarGramMatrix (η : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  scalarGramMatrix φ centers + η • (1 : Matrix (Fin M) (Fin M) ℝ)

theorem regScalarGramMatrix_def (η : ℝ) : regScalarGramMatrix φ centers η =
    scalarGramMatrix φ centers + η • (1 : Matrix (Fin M) (Fin M) ℝ) := by rfl

@[simp] theorem regScalarGramMatrix_zero :
    regScalarGramMatrix φ centers 0 = scalarGramMatrix φ centers := by
  simp [regScalarGramMatrix_def]

variable {q : ℕ} (hsymm : ∀ x y, φ x y = φ y x)

/-- For an isotropic scalar-diagonal kernel $\phi(\mu, \tilde{\mu}) I_q$, coordinate evaluation
reduces to $\sum_{j=1}^M \phi(\mu, \mu_j) \alpha_{j,r}$. -/
theorem kernelEval_scalarDiag_apply (α : Fin M → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin P)) (r : Fin q) :
    kernelEval (scalarDiagKernel P q φ hsymm) centers α μ r =
      ∑ j : Fin M, φ μ (centers j) * α j r := by simp [Matrix.smul_mulVec]

private lemma regBlockGramMatrix_scalarDiag_mulVec_apply (η : ℝ)
    (w : Fin M × Fin q → ℝ) (i : Fin M) (r : Fin q) :
    (regBlockGramMatrix (scalarDiagKernel P q φ hsymm) centers η).mulVec w (i, r) =
      (regScalarGramMatrix φ centers η).mulVec (fun j ↦ w (j, r)) i := by
  simp only [regBlockGramMatrix_def, regScalarGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, blockGramMatrix_apply, scalarDiagKernel_eval,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, scalarGramMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single r ?_ ?_).trans (by simp)
  · intro s _ hsr; simp [Matrix.one_apply_ne (Ne.symm hsr)]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Coordinatewise decoupling of the $(M \cdot q) \times (M \cdot q)$ regularized block system for
`scalarDiagKernel` into $q$ independent $M \times M$ scalar systems. -/
theorem regBlockGramMatrix_scalarDiag_mulVec_eq_iff (η : ℝ)
    (α y : Fin M → EuclideanSpace ℝ (Fin q)) :
    (regBlockGramMatrix (scalarDiagKernel P q φ hsymm) centers η).mulVec
        (fun p ↦ (α p.1).ofLp p.2) = (fun p ↦ (y p.1).ofLp p.2) ↔
      ∀ r : Fin q, (regScalarGramMatrix φ centers η).mulVec (fun j ↦ (α j).ofLp r) =
        fun i ↦ (y i).ofLp r :=
  ⟨fun h r ↦ funext fun i ↦ (regBlockGramMatrix_scalarDiag_mulVec_apply φ centers hsymm η
      (fun p ↦ (α p.1).ofLp p.2) i r).symm.trans (congrFun h (i, r)),
   fun h ↦ funext fun ⟨i, r⟩ ↦ (regBlockGramMatrix_scalarDiag_mulVec_apply φ centers hsymm η
      (fun p ↦ (α p.1).ofLp p.2) i r).trans (congrFun (h r) i)⟩

end ScalarGram

/-! ### 2. Strict Positive Definiteness, Unique Solvability, and Interpolation Error -/

private lemma posDef_add_smul_one_of_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {η : ℝ} (hη : 0 ≤ η) :
    (A + η • (1 : Matrix ι ι ℝ)).PosDef := by
  have := Fintype.ofFinite ι; rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨hA.1.add (by ext i j; simp [Matrix.one_apply, eq_comm]), fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    star_trivial, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (hA.2 hx)
    (mul_nonneg hη (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)))

private lemma posDef_add_smul_one_of_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (A + η • (1 : Matrix ι ι ℝ)).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add (by ext i j; simp [Matrix.one_apply, eq_comm]), fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    star_trivial, smul_eq_mul]
  obtain ⟨i₀, hx₀⟩ := Function.ne_iff.mp hx
  exact add_pos_of_nonneg_of_pos (hA.2 x) (mul_pos hη (Finset.sum_pos'
    (fun i _ ↦ mul_self_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hx₀⟩))

section PosDefGram

variable {P q M : ℕ} {centers : Fin M → EuclideanSpace ℝ (Fin P)}

/-- Any scalar kernel strictly conditionally positive definite on $\bot$ yields a `PosDef` Gram
matrix on pairwise distinct centers. -/
theorem posDef_scalarGramMatrix_of_isStrictlyCPD
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin P) → ℝ)) Φ)
    (hinj : Function.Injective centers) : (scalarGramMatrix Φ centers).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; obtain ⟨hsymm, hpos⟩ := Matrix.isStrictlyCPD_iff.mp hΦ
  refine ⟨by ext i j; simp [hsymm (centers j) (centers i)], fun c hc ↦ ?_⟩
  cases M with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ N =>
    convert hpos N centers hinj c hc (by rintro p rfl; simp) using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, scalarGramMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For $c > 0$ and pairwise distinct centers, the Gaussian scalar Gram matrix is `PosDef`. -/
theorem posDef_scalarGramMatrix_gaussianKernel {c : ℝ} (hc : 0 < c)
    (hinj : Function.Injective centers) :
    (scalarGramMatrix (RadialBasis.gaussianKernel c) centers).PosDef :=
  posDef_scalarGramMatrix_of_isStrictlyCPD (RadialBasis.isStrictlyCPD_bot_gaussianKernel hc) hinj

/-- Positive definiteness of the scalar Gram matrix implies positive definiteness of the isotropic
block Gram matrix. -/
theorem posDef_blockGramMatrix_scalarDiag
    {φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ} (hsymm : ∀ x y, φ x y = φ y x)
    (hG : (scalarGramMatrix φ centers).PosDef) :
    (blockGramMatrix (scalarDiagKernel P q φ hsymm) centers).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext p₁ p₂; simp [hsymm (centers p₂.1) (centers p₁.1), Matrix.one_apply, eq_comm],
    fun w hw ↦ ?_⟩
  have hmul : ∀ i r, (blockGramMatrix (scalarDiagKernel P q φ hsymm) centers).mulVec w (i, r) =
      (scalarGramMatrix φ centers).mulVec (fun j ↦ w (j, r)) i := fun i r ↦ by
    simpa using regBlockGramMatrix_scalarDiag_mulVec_apply φ centers hsymm 0 w i r
  have hdecomp : star w ⬝ᵥ (blockGramMatrix (scalarDiagKernel P q φ hsymm) centers).mulVec w =
      ∑ r : Fin q, star (fun j ↦ w (j, r)) ⬝ᵥ
        (scalarGramMatrix φ centers).mulVec (fun j ↦ w (j, r)) := by
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type, hmul]; exact Finset.sum_comm
  rw [hdecomp]; obtain ⟨⟨i₀, r₀⟩, hw₀⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun r _ ↦ hG.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ w (j, r)))
    ⟨r₀, Finset.mem_univ r₀, (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2
      fun h0 ↦ hw₀ (congrFun h0 i₀)⟩

/-- Positive definiteness of $A + \eta I_{M \times q}$ for positive definite $A$ and $\eta \ge 0$.
-/
theorem posDef_regBlockGramMatrix {K : MatrixKernel P q} {η : ℝ}
    (hA : (blockGramMatrix K centers).PosDef) (hη : 0 ≤ η) :
    (regBlockGramMatrix K centers η).PosDef := posDef_add_smul_one_of_posDef hA hη

end PosDefGram

section ScalarSolver

variable {P q M : ℕ} {φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
  {centers : Fin M → EuclideanSpace ℝ (Fin P)}

/-- Positive definiteness of $G + \eta I_M$ for positive definite $G$ and $\eta \ge 0$. -/
theorem posDef_regScalarGramMatrix {η : ℝ} (hG : (scalarGramMatrix φ centers).PosDef)
    (hη : 0 ≤ η) : (regScalarGramMatrix φ centers η).PosDef := posDef_add_smul_one_of_posDef hG hη

/-- Positive definiteness of $G + \eta I_M$ for positive semidefinite $G$ and $\eta > 0$. -/
theorem posDef_regScalarGramMatrix_of_posSemidef {η : ℝ}
    (hG : (scalarGramMatrix φ centers).PosSemidef) (hη : 0 < η) :
    (regScalarGramMatrix φ centers η).PosDef := posDef_add_smul_one_of_posSemidef hG hη

/-- Invertibility (`IsUnit`) of a positive definite regularized scalar Gram matrix. -/
theorem isUnit_regScalarGramMatrix {η : ℝ} (hPos : (regScalarGramMatrix φ centers η).PosDef) :
    IsUnit (regScalarGramMatrix φ centers η) := hPos.isUnit

private lemma existsUnique_regScalarKernelCoeffs {η : ℝ}
    (hPos : (regScalarGramMatrix φ centers η).PosDef) (y : Fin M → EuclideanSpace ℝ (Fin q)) :
    ∃! α : Fin M → EuclideanSpace ℝ (Fin q),
      ∀ r : Fin q, (regScalarGramMatrix φ centers η).mulVec (fun j ↦ (α j).ofLp r) =
        fun i ↦ (y i).ofLp r := by
  let L := Matrix.mulVecLin (regScalarGramMatrix φ centers η)
  have hinj : Function.Injective L := hPos.mulVec_injective
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  choose u hu using fun r : Fin q ↦ hbij.2 (fun i ↦ (y i).ofLp r)
  refine ⟨fun j ↦ WithLp.toLp 2 (fun r ↦ u r j), hu, fun α' hα' ↦ ?_⟩
  ext j r; exact congrFun (hinj ((hα' r).trans (hu r).symm)) j

/-- Unique coefficient family $\alpha_\eta \in (\mathbb{R}^q)^M$ solving
$(G + \eta I_M) \alpha_{\eta, \cdot, r} = y_{\cdot, r}$ coordinatewise. -/
def regScalarKernelCoeffs {η : ℝ} (hPos : (regScalarGramMatrix φ centers η).PosDef)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) : Fin M → EuclideanSpace ℝ (Fin q) :=
  (existsUnique_regScalarKernelCoeffs hPos y).choose

private lemma regScalarKernelCoeffs_mulVec {η : ℝ}
    (hPos : (regScalarGramMatrix φ centers η).PosDef)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) (r : Fin q) :
    (regScalarGramMatrix φ centers η).mulVec (fun j ↦ (regScalarKernelCoeffs hPos y j).ofLp r) =
      fun i ↦ (y i).ofLp r := (existsUnique_regScalarKernelCoeffs hPos y).choose_spec.1 r

/-- Tikhonov coefficient contraction: $\sum_j \|\alpha_{\eta,j}\|^2 \le \sum_j \|\alpha_{0,j}\|^2$.
-/
theorem sum_norm_sq_regScalarKernelCoeffs_le {η : ℝ} (hG : (scalarGramMatrix φ centers).PosDef)
    (hη : 0 ≤ η) (y : Fin M → EuclideanSpace ℝ (Fin q)) :
    ∑ j : Fin M, ‖regScalarKernelCoeffs (posDef_regScalarGramMatrix hG hη) y j‖ ^ 2 ≤
      ∑ j : Fin M, ‖regScalarKernelCoeffs (posDef_regScalarGramMatrix hG le_rfl) y j‖ ^ 2 := by
  let αη := regScalarKernelCoeffs (posDef_regScalarGramMatrix hG hη) y
  let α0 := regScalarKernelCoeffs (posDef_regScalarGramMatrix hG le_rfl) y
  have hcoord : ∀ r : Fin q, ∑ j : Fin M, (αη j r) ^ 2 ≤ ∑ j : Fin M, (α0 j r) ^ 2 := fun r ↦ by
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · rfl
    · let u : Fin M → ℝ := fun j ↦ αη j r; let v : Fin M → ℝ := fun j ↦ α0 j r
      have hu := regScalarKernelCoeffs_mulVec (posDef_regScalarGramMatrix hG hη) y r
      have hv := regScalarKernelCoeffs_mulVec (posDef_regScalarGramMatrix hG le_rfl) y r
      rw [regScalarGramMatrix_zero] at hv
      rw [regScalarGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hu
      have hdiff : (scalarGramMatrix φ centers).mulVec (v - u) = η • u := by
        rw [Matrix.mulVec_sub, hv]; ext i; have hi := congrFun hu i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hi ⊢; linarith
      have hpsd := hG.posSemidef.dotProduct_mulVec_nonneg (v - u)
      rw [hdiff, star_trivial, dotProduct_smul, smul_eq_mul] at hpsd
      have hdot : 0 ≤ (v - u) ⬝ᵥ u := nonneg_of_mul_nonneg_right hpsd hη_pos
      have hdsq : 0 ≤ ∑ j : Fin M, (v j - u j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hid : (∑ j, (u j) ^ 2) + (∑ j, (v j - u j) ^ 2) + 2 * ((v - u) ⬝ᵥ u) =
          ∑ j, (v j) ^ 2 := by
        simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
  have hnorm_eq : ∀ β : Fin M → EuclideanSpace ℝ (Fin q),
      ∑ j : Fin M, ‖β j‖ ^ 2 = ∑ r : Fin q, ∑ j : Fin M, (β j r) ^ 2 := fun β ↦ by
    have h1 : ∀ j, ‖β j‖ ^ 2 = ∑ r, (β j r) ^ 2 := fun j ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    simp_rw [h1]; exact Finset.sum_comm
  rw [hnorm_eq αη, hnorm_eq α0]; exact Finset.sum_le_sum fun r _ ↦ hcoord r

variable (hsymm : ∀ x y, φ x y = φ y x)

/-- Unique solvability of the isotropic block regularized system $(A + \eta I) \alpha = y$. -/
theorem existsUnique_regKernelCoeffs {η : ℝ} (hPos : (regScalarGramMatrix φ centers η).PosDef)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) :
    ∃! α : Fin M → EuclideanSpace ℝ (Fin q),
      (regBlockGramMatrix (scalarDiagKernel P q φ hsymm) centers η).mulVec
          (fun p ↦ (α p.1).ofLp p.2) = fun p ↦ (y p.1).ofLp p.2 := by
  simp_rw [regBlockGramMatrix_scalarDiag_mulVec_eq_iff φ centers hsymm η _ y]
  exact existsUnique_regScalarKernelCoeffs hPos y

/-- At $\eta = 0$, `regScalarKernelCoeffs` achieves exact interpolation $T_0(\mu_i) = y_i$. -/
theorem kernelEval_regScalarKernelCoeffs_zero (hG : (scalarGramMatrix φ centers).PosDef)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) (i : Fin M) :
    kernelEval (scalarDiagKernel P q φ hsymm) centers
        (regScalarKernelCoeffs (posDef_regScalarGramMatrix hG le_rfl) y) (centers i) = y i := by
  ext r; have hspec := regScalarKernelCoeffs_mulVec (posDef_regScalarGramMatrix hG le_rfl) y r
  rw [regScalarGramMatrix_zero] at hspec
  simpa only [kernelEval_scalarDiag_apply, Matrix.mulVec, dotProduct, scalarGramMatrix_apply]
    using congrFun hspec i

/-- Exact residual identity at the training centers: $y_i - T_\eta(\mu_i) = \eta \alpha_{\eta,i}$.
-/
theorem sub_kernelEval_regScalarKernelCoeffs_centers {η : ℝ}
    (hPos : (regScalarGramMatrix φ centers η).PosDef) (y : Fin M → EuclideanSpace ℝ (Fin q))
    (i : Fin M) :
    y i - kernelEval (scalarDiagKernel P q φ hsymm) centers (regScalarKernelCoeffs hPos y)
        (centers i) = η • regScalarKernelCoeffs hPos y i := by
  ext r; have hvec := regScalarKernelCoeffs_mulVec hPos y r
  rw [regScalarGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvec
  have hi := congrFun hvec i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    scalarGramMatrix_apply] at hi
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, kernelEval_scalarDiag_apply]; linarith

/-- Quantitative linear-in-$\eta$ pointwise training-set error bound:
$\|y_i - T_\eta(\mu_i)\|_{\mathbb{R}^q} \le \eta \bigl(\sum_j \|\alpha_{0,j}\|^2\bigr)^{1/2}$. -/
theorem norm_sub_kernelEval_regScalarKernelCoeffs_le {η : ℝ}
    (hG : (scalarGramMatrix φ centers).PosDef) (hη : 0 ≤ η)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) (i : Fin M) :
    ‖y i - kernelEval (scalarDiagKernel P q φ hsymm) centers
        (regScalarKernelCoeffs (posDef_regScalarGramMatrix hG hη) y) (centers i)‖ ≤
      η * Real.sqrt (∑ j : Fin M,
        ‖regScalarKernelCoeffs (posDef_regScalarGramMatrix hG le_rfl) y j‖ ^ 2) := by
  let αη := regScalarKernelCoeffs (posDef_regScalarGramMatrix hG hη) y
  rw [sub_kernelEval_regScalarKernelCoeffs_centers hsymm (posDef_regScalarGramMatrix hG hη) y i,
    norm_smul, Real.norm_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left ?_ hη
  have hle := (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖αη j‖) (Finset.mem_univ i)).trans
    (sum_norm_sq_regScalarKernelCoeffs_le hG hη y)
  simpa only [Real.sqrt_sq (norm_nonneg (αη i))] using Real.sqrt_le_sqrt hle

/-- For every target tolerance $\varepsilon_{\mathrm{tol}} > 0$, there exists $\eta_0 > 0$ such
that for all $\eta \in (0, \eta_0]$, `IsUniformlyWithinTol centers y T_η ε_tol` holds. -/
theorem exists_eta_isUniformlyWithinTol (hG : (scalarGramMatrix φ centers).PosDef)
    (y : Fin M → EuclideanSpace ℝ (Fin q)) {ε_tol : ℝ} (hε : 0 < ε_tol) :
    ∃ η₀ > 0, ∀ (η : ℝ) (hη : η ∈ Set.Ioc 0 η₀),
      IsUniformlyWithinTol centers y
        (kernelEval (scalarDiagKernel P q φ hsymm) centers
          (regScalarKernelCoeffs (posDef_regScalarGramMatrix hG hη.1.le) y)) ε_tol := by
  let C₀ := Real.sqrt (∑ j : Fin M,
    ‖regScalarKernelCoeffs (posDef_regScalarGramMatrix hG le_rfl) y j‖ ^ 2)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _; have hden : 0 < C₀ + 1 := by linarith
  refine ⟨ε_tol / (C₀ + 1), div_pos hε hden, fun η hη ↦ (isUniformlyWithinTol_iff _ _ _ _).mpr ?_⟩
  intro i
  have hle : η * C₀ ≤ ε_tol := (mul_le_mul_of_nonneg_right hη.2 hC₀).trans
    (by rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith)
  exact (norm_sub_kernelEval_regScalarKernelCoeffs_le hsymm hG hη.1.le y i).trans hle

end ScalarSolver

/-! ### 3. Differentiability and Automatic Initial-Condition Inheritance -/

private lemma hasFDerivAt_kernelEval_scalarDiag {P q M : ℕ}
    {φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ} (hsymm : ∀ x y, φ x y = φ y x)
    (centers : Fin M → EuclideanSpace ℝ (Fin P)) (α : Fin M → EuclideanSpace ℝ (Fin q))
    {μ : EuclideanSpace ℝ (Fin P)} {φDeriv : Fin M → EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ}
    (hφ : ∀ j : Fin M, HasFDerivAt (fun x ↦ φ x (centers j)) (φDeriv j) μ) :
    HasFDerivAt (kernelEval (scalarDiagKernel P q φ hsymm) centers α)
      (∑ j : Fin M, (φDeriv j).smulRight (α j)) μ := by
  convert HasFDerivAt.sum (fun j (_ : j ∈ Finset.univ) ↦ (hφ j).smul_const (α j)) using 1
  ext x r; rw [kernelEval_scalarDiag_apply]; simp [Finset.sum_apply]

section InitialConditionInheritance

variable {P K N M : ℕ} {φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
  {centers : Fin M → EuclideanSpace ℝ (Fin P)} {η : ℝ}

/-- Whenever all training targets vanish on `mlDofIndex K N 0 n`, the unique regularized
scalar-diagonal kernel coefficients also vanish on `mlDofIndex K N 0 n`. -/
theorem regScalarKernelCoeffs_mlDofIndex_zero (hPos : (regScalarGramMatrix φ centers η).PosDef)
    {y : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * N))}
    (hy0 : ∀ (j : Fin M) (n : Fin N), y j (mlDofIndex K N 0 n) = 0) (j : Fin M) (n : Fin N) :
    regScalarKernelCoeffs hPos y j (mlDofIndex K N 0 n) = 0 := by
  have hspec := regScalarKernelCoeffs_mulVec hPos y (mlDofIndex K N 0 n)
  rw [show (fun i : Fin M ↦ (y i).ofLp (mlDofIndex K N 0 n)) = 0 from funext fun i ↦ hy0 i n,
    ← Matrix.mulVec_zero (regScalarGramMatrix φ centers η)] at hspec
  exact congrFun (hPos.mulVec_injective hspec) j

variable (hsymm : ∀ x y, φ x y = φ y x)

/-- Automatic initial-state inheritance at $t_0 = 0$ on `mlDofIndex K N 0 n`. -/
theorem kernelEval_regScalarKernelCoeffs_mlDofIndex_zero
    (hPos : (regScalarGramMatrix φ centers η).PosDef)
    {y : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * N))}
    (hy0 : ∀ (j : Fin M) (n : Fin N), y j (mlDofIndex K N 0 n) = 0)
    (μ : EuclideanSpace ℝ (Fin P)) (n : Fin N) :
    kernelEval (scalarDiagKernel P ((K + 1) * N) φ hsymm) centers (regScalarKernelCoeffs hPos y) μ
        (mlDofIndex K N 0 n) = 0 := by
  rw [kernelEval_scalarDiag_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [regScalarKernelCoeffs_mlDofIndex_zero hPos hy0 j n, mul_zero]

/-- Automatic initial-sensitivity inheritance on `mlDofIndex K N 0 n` along every $d\mu$. -/
theorem fderiv_kernelEval_regScalarKernelCoeffs_mlDofIndex_zero
    (hPos : (regScalarGramMatrix φ centers η).PosDef)
    {y : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * N))}
    (hy0 : ∀ (j : Fin M) (n : Fin N), y j (mlDofIndex K N 0 n) = 0) {μ : EuclideanSpace ℝ (Fin P)}
    (hφ : ∀ j : Fin M, DifferentiableAt ℝ (fun x ↦ φ x (centers j)) μ)
    (dμ : EuclideanSpace ℝ (Fin P)) (n : Fin N) :
    fderiv ℝ (kernelEval (scalarDiagKernel P ((K + 1) * N) φ hsymm) centers
        (regScalarKernelCoeffs hPos y)) μ dμ (mlDofIndex K N 0 n) = 0 := by
  let proj := EuclideanSpace.proj (𝕜 := ℝ) (mlDofIndex K N 0 n)
  have hd := hasFDerivAt_kernelEval_scalarDiag hsymm centers (regScalarKernelCoeffs hPos y)
    fun j ↦ (hφ j).hasFDerivAt
  have hconst : HasFDerivAt
      (proj ∘ kernelEval (scalarDiagKernel P ((K + 1) * N) φ hsymm) centers
        (regScalarKernelCoeffs hPos y)) (0 : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) μ := by
    convert hasFDerivAt_const (0 : ℝ) μ with x
    exact kernelEval_regScalarKernelCoeffs_mlDofIndex_zero hsymm hPos hy0 x n
  rw [hd.fderiv]; exact DFunLike.congr_fun ((proj.hasFDerivAt.comp μ hd).unique hconst) dμ

end InitialConditionInheritance

/-! ### 4. Gaussian RBF Fréchet Derivative and Canonical `MLSurrogate` Packaging -/

/-- Isotropic Gaussian matrix-valued kernel
$K_c(\mu, \tilde{\mu}) = \exp(-c \|\mu - \tilde{\mu}\|^2) I_q$. -/
def gaussianMatrixKernel (P q : ℕ) (c : ℝ) : MatrixKernel P q :=
  scalarDiagKernel P q (RadialBasis.gaussianKernel c) (RadialBasis.gaussianKernel_symm c)

/-- Exact Fréchet derivative of $x \mapsto \exp(-c \|x - \nu\|_{\mathbb{R}^P}^2)$ at $\mu$. -/
theorem hasFDerivAt_gaussianKernel {P : ℕ} (c : ℝ) (μ ν : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun x ↦ RadialBasis.gaussianKernel c x ν)
      ((-2 * c * RadialBasis.gaussianKernel c μ ν) • innerSL ℝ (μ - ν)) μ := by
  have hsub : HasFDerivAt (fun x ↦ x - ν) (ContinuousLinearMap.id ℝ _) μ :=
    (hasFDerivAt_id μ).sub_const ν
  have hsq : HasFDerivAt (fun x ↦ ‖x - ν‖ ^ 2) ((2 : ℝ) • innerSL ℝ (μ - ν)) μ := by
    convert hsub.norm_sq using 1; ext d; simp [two_smul]
  have hlin : HasFDerivAt (fun x ↦ -c * ‖x - ν‖ ^ 2) ((-2 * c) • innerSL ℝ (μ - ν)) μ := by
    convert hsq.const_mul (-c) using 1; ext d
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  convert (Real.hasDerivAt_exp (-c * ‖μ - ν‖ ^ 2)).comp_hasFDerivAt μ hlin using 1
  · funext x; exact RadialBasis.gaussianKernel_def c x ν
  · ext d; rw [RadialBasis.gaussianKernel_def]; simp only [smul_apply, smul_eq_mul]; ring

/-- Coordinate partial derivative $d_{\mu_i} K_c(\mu,\nu) = -2c(\mu_i-\nu_i) K_c(\mu,\nu)$. -/
theorem partialDeriv_gaussianKernel {P : ℕ} (c : ℝ) (μ ν : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    fderiv ℝ (fun x ↦ RadialBasis.gaussianKernel c x ν) μ (EuclideanSpace.single i 1) =
      -2 * c * (μ i - ν i) * RadialBasis.gaussianKernel c μ ν := by
  rw [(hasFDerivAt_gaussianKernel c μ ν).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
    one_mul, RCLike.conj_to_real, PiLp.sub_apply]; ring

/-- Specialization of `partialDeriv_gaussianKernel` to $c = 1/100$, giving prefactor $-2/100$. -/
theorem partialDeriv_gaussianKernel_pointZeroOne {P : ℕ} (μ ν : EuclideanSpace ℝ (Fin P))
    (i : Fin P) :
    fderiv ℝ (fun x ↦ RadialBasis.gaussianKernel (1 / 100 : ℝ) x ν) μ
        (EuclideanSpace.single i 1) =
      -(2 / 100 : ℝ) * (μ i - ν i) * RadialBasis.gaussianKernel (1 / 100 : ℝ) μ ν := by
  rw [partialDeriv_gaussianKernel]; ring

/-- Counterexample showing that at $c = 1/100$, $P = 1$, $\mu = (1)$, and $\nu = (0)$, the true
partial derivative is $-(2/100) e^{-1/100} \ne -(2/10000) e^{-1/100}$. -/
theorem gaussianKernel_partialDeriv_at_pointZeroOne_ne_paperTypo :
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ν : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    fderiv ℝ (fun x ↦ RadialBasis.gaussianKernel (1 / 100 : ℝ) x ν) μ
        (EuclideanSpace.single 0 1) = -(2 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ)) ∧
      -(2 / 10000 : ℝ) * (μ 0 - ν 0) * RadialBasis.gaussianKernel (1 / 100 : ℝ) μ ν =
        -(2 / 10000 : ℝ) * Real.exp (-(1 / 100 : ℝ)) ∧
      fderiv ℝ (fun x ↦ RadialBasis.gaussianKernel (1 / 100 : ℝ) x ν) μ
        (EuclideanSpace.single 0 1) ≠
        -(2 / 10000 : ℝ) * (μ 0 - ν 0) * RadialBasis.gaussianKernel (1 / 100 : ℝ) μ ν := by
  intro μ ν
  have hnorm_sq : ‖μ - ν‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_one]; simp [μ, ν]
  have hker : RadialBasis.gaussianKernel (1 / 100 : ℝ) μ ν = Real.exp (-(1 / 100 : ℝ)) := by
    rw [RadialBasis.gaussianKernel_def, hnorm_sq]; ring_nf
  have hdiff : μ 0 - ν 0 = 1 := by simp [μ, ν]
  have htrue : fderiv ℝ (fun x ↦ RadialBasis.gaussianKernel (1 / 100 : ℝ) x ν) μ
      (EuclideanSpace.single 0 1) = -(2 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by
    rw [partialDeriv_gaussianKernel_pointZeroOne, hdiff, hker]; ring
  have htypo : -(2 / 10000 : ℝ) * (μ 0 - ν 0) * RadialBasis.gaussianKernel (1 / 100 : ℝ) μ ν =
      -(2 / 10000 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by rw [hdiff, hker]; ring
  refine ⟨htrue, htypo, fun heq ↦ ?_⟩; rw [htrue, htypo] at heq
  have hcoeff := mul_right_cancel₀ (Real.exp_pos (-(1 / 100 : ℝ))).ne' heq; norm_num at hcoeff

private def gaussianKernelEvalDeriv {P q M : ℕ} (c : ℝ) (centers : Fin M → EuclideanSpace ℝ (Fin P))
    (α : Fin M → EuclideanSpace ℝ (Fin q)) (μ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ∑ j : Fin M, ((-2 * c * RadialBasis.gaussianKernel c μ (centers j)) •
    innerSL ℝ (μ - centers j)).smulRight (α j)

private lemma hasFDerivAt_kernelEval_gaussian {P q M : ℕ} (c : ℝ)
    (centers : Fin M → EuclideanSpace ℝ (Fin P)) (α : Fin M → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (kernelEval (gaussianMatrixKernel P q c) centers α)
      (gaussianKernelEvalDeriv c centers α μ) μ :=
  hasFDerivAt_kernelEval_scalarDiag (RadialBasis.gaussianKernel_symm c) centers α
    fun j ↦ hasFDerivAt_gaussianKernel c μ (centers j)

section GaussianMLSurrogate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P K N M : ℕ}
  (basis : Fin N → V) {c : ℝ} (hc : 0 < c) {centers : Fin M → EuclideanSpace ℝ (Fin P)}
  (hinj : Function.Injective centers) (rbTargets : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * N)))
  (hTargets0 : ∀ (j : Fin M) (n : Fin N), rbTargets j (mlDofIndex K N 0 n) = 0)

/-- Trained exact ($\eta = 0$) or Tikhonov-regularized ($\eta \ge 0$) Gaussian-kernel surrogate
packaged as a canonical `MLSurrogate V P K N` on pairwise distinct parameter centers. -/
def gaussianKernelMLSurrogate {η : ℝ} (hη : 0 ≤ η) : MLSurrogate V P K N :=
  let hPos := posDef_regScalarGramMatrix (posDef_scalarGramMatrix_gaussianKernel hc hinj) hη
  let α := regScalarKernelCoeffs hPos rbTargets
  { basis := basis
    T := kernelEval (gaussianMatrixKernel P ((K + 1) * N) c) centers α
    TDeriv := gaussianKernelEvalDeriv c centers α
    hasFDerivAt_T := hasFDerivAt_kernelEval_gaussian c centers α
    zero_init := fun μ n ↦ kernelEval_regScalarKernelCoeffs_mlDofIndex_zero
      (RadialBasis.gaussianKernel_symm c) hPos hTargets0 μ n
    zero_init_deriv := fun μ dμ n ↦ by
      rw [← (hasFDerivAt_kernelEval_gaussian c centers α μ).fderiv]
      exact fderiv_kernelEval_regScalarKernelCoeffs_mlDofIndex_zero
        (RadialBasis.gaussianKernel_symm c) hPos hTargets0
        (fun j ↦ (hasFDerivAt_gaussianKernel c μ (centers j)).differentiableAt) dμ n }

/-- At $\eta = 0$, `gaussianKernelMLSurrogate` interpolates every target vector `rbTargets i`. -/
theorem gaussianKernelMLSurrogate_T_centers_zero (i : Fin M) :
    (gaussianKernelMLSurrogate basis hc hinj rbTargets hTargets0 (le_rfl : (0 : ℝ) ≤ 0)).T
        (centers i) = rbTargets i :=
  kernelEval_regScalarKernelCoeffs_zero (RadialBasis.gaussianKernel_symm c)
    (posDef_scalarGramMatrix_gaussianKernel hc hinj) rbTargets i

/-- Quantitative $\eta \to 0^+$ uniform interpolation accuracy for `gaussianKernelMLSurrogate`. -/
theorem exists_eta_isUniformlyWithinTol_gaussianKernelMLSurrogate {ε_tol : ℝ} (hε : 0 < ε_tol) :
    ∃ η₀ > 0, ∀ (η : ℝ) (hη : η ∈ Set.Ioc 0 η₀),
      IsUniformlyWithinTol centers rbTargets
        (gaussianKernelMLSurrogate basis hc hinj rbTargets hTargets0 hη.1.le).T ε_tol :=
  exists_eta_isUniformlyWithinTol (RadialBasis.gaussianKernel_symm c)
    (posDef_scalarGramMatrix_gaussianKernel hc hinj) rbTargets hε

end GaussianMLSurrogate

namespace ParabolicProblem

section RBGaussianMLSurrogate

variable {V L D : Type*} {P K N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V) [CompleteSpace V_RB] (psi : Fin N → V)

/-- Time-vectorized reduced-basis degree-of-freedom vector
$\underline{u_{\mathrm{RB}}(\mu)} \in \mathbb{R}^{(K+1) N_{\mathrm{RB}}}$. -/
def rbDofVec (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin ((K + 1) * N)) :=
  WithLp.toLp 2 fun r : Fin ((K + 1) * N) ↦
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 r
    prob.rbDofCoeff V_RB psi μ ⟨r.val / N, (Nat.div_lt_iff_lt_mul hN).mpr r.isLt⟩
      ⟨r.val % N, Nat.mod_lt r.val hN⟩

@[simp] theorem rbDofVec_mlDofIndex (μ : EuclideanSpace ℝ (Fin P)) (k : Fin (K + 1)) (n : Fin N) :
    prob.rbDofVec V_RB psi μ (mlDofIndex K N k n) = prob.rbDofCoeff V_RB psi μ k n := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 n
  have hdiv : (k.val * N + n.val) / N = k.val := by
    rw [mul_comm k.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt n.isLt, add_zero]
  have hmod : (k.val * N + n.val) % N = n.val := by
    rw [mul_comm k.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
  simp only [rbDofVec, PiLp.toLp_apply, mlDofIndex_val]
  exact congrArg₂ (prob.rbDofCoeff V_RB psi μ) (Fin.ext hdiv) (Fin.ext hmod)

/-- Every reduced-basis target vector vanishes at initial time $t_0 = 0$. -/
theorem rbDofVec_zero_time (μ : EuclideanSpace ℝ (Fin P)) (n : Fin N) :
    prob.rbDofVec V_RB psi μ (mlDofIndex K N 0 n) = 0 := by
  rw [rbDofVec_mlDofIndex, prob.rbDofCoeff_zero]

/-- Canonical Gaussian-kernel `MLSurrogate` trained on reduced-basis trajectories
`prob.rbDofVec V_RB psi (centers j)` at pairwise distinct parameter samples. -/
def rbGaussianKernelMLSurrogate {M : ℕ} {c : ℝ} (hc : 0 < c)
    {centers : Fin M → EuclideanSpace ℝ (Fin P)} (hinj : Function.Injective centers)
    {η : ℝ} (hη : 0 ≤ η) : MLSurrogate V P K N :=
  gaussianKernelMLSurrogate psi hc hinj (fun j ↦ prob.rbDofVec V_RB psi (centers j))
    (fun j n ↦ prob.rbDofVec_zero_time V_RB psi (centers j) n) hη

end RBGaussianMLSurrogate

end ParabolicProblem

end Papers.arxiv_2503_21252
