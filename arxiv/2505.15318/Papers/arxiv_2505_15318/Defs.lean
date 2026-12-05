module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2505_15318.QuadraticSpace

/-!
# Core Definitions for Plug-and-Play Algorithms with Kernel Denoisers

Denoiser classes, spectral quantities, linear inverse problem forward models, Restricted Nullity
Property, and Plug-and-Play (PnP-ISTA, Sc-PnP-ISTA, PnP-ADMM, Sc-PnP-ADMM) operators and iterate
sequences for `arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.IsKernelMatrix`, `degreeVec`, `degreeMatrix`, `kernelDenoiser`,
  `IsSymmetricDenoiser`: kernel matrices, degree matrices
  $\mathbf{D} = \mathrm{diag}(\mathbf{K}\mathbf{e})$, kernel denoisers
  $\mathbf{W} = \mathbf{D}^{-1}\mathbf{K}$, and symmetric denoisers.
* `Papers.arxiv_2505_15318.secondEigenvalue`, `admmSpectralFactor`: the second eigenvalue
  $\lambda_2$ of $\mathbf{W}$ and ADMM spectral factor
  $\zeta_* = \max_{\lambda \in \sigma(\mathbf{W}),\, \lambda \neq 1} |2\lambda - 1|$.
* `Papers.arxiv_2505_15318.IsInpaintingMatrix`, `IsBlurMatrix`, `IsSubsamplingMatrix`,
  `IsSuperresolutionMatrix`, `HasRNP`: linear forward models and the Restricted Nullity Property.
* `Papers.arxiv_2505_15318.pnpIstaOp`, `pnpIstaIter`, `scGradOp`, `scPnpIstaOp`,
  `scPnpIstaIter`, `dProxQuadLoss`, `reflectionDenoiser`, `admmForwardRefl`, `admmCompOp`,
  `pnpAdmmOp`, `pnpAdmmIter`, `scAdmmForwardRefl`, `scAdmmCompOp`, `scPnpAdmmOp`,
  `scPnpAdmmIter`, `ConvergesLinearlyInNorm`, `ConvergesLinearly`: standard and scaled PnP-ISTA /
  PnP-ADMM operators, iterates, and linear convergence predicates.

## Source correspondence

* `manuscript.tex` equations `eq:loss` (L172), `eq:pnp-ista` (L206), `eq:pnp-admm` (L211–213),
  `neighbor` (L258), `defkernel` (L265), Assumption `assumpK` (L271–279), `eq:PnPiter`–`defP`
  (L331–336), `eq:scaled-pnp-ista`–`defPs` (L420–432), `eq:Dproxdefn`–`def:FV` (L436–465),
  `linconv` (L476), Assumption `assumpA` (L486–489), Definition `RNP` (L507–510), `def:zeta`
  (L735).

## Formalization Notes

See `README.md#formalization-notes` (Theorem 7 threshold parameter $\theta$ vs $|\cdot|$).
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 2. Kernel and Symmetric Denoisers (Sec. II-A, Assumption `assumpK`, `def:zeta`) -/

section Denoisers

variable {ι : Type*}

/-- **Assumption 1 (`assumpK`)**: A matrix $K \in \mathbb{R}^{n \times n}$ is a valid kernel matrix
if $K \in \mathbb{S}^n_+$, $K$ is nonnegative and irreducible, and $K_{ii} = 1$ for all $i$. -/
def IsKernelMatrix (K : Matrix ι ι ℝ) : Prop :=
  K.PosSemidef ∧ K.IsIrreducible ∧ ∀ i : ι, K i i = 1

theorem isKernelMatrix_def (K : Matrix ι ι ℝ) :
    IsKernelMatrix K = (K.PosSemidef ∧ K.IsIrreducible ∧ ∀ i : ι, K i i = 1) := by rfl

@[simp]
theorem isKernelMatrix_iff {K : Matrix ι ι ℝ} :
    IsKernelMatrix K ↔ K.PosSemidef ∧ K.IsIrreducible ∧ ∀ i : ι, K i i = 1 := Iff.rfl

theorem IsKernelMatrix.posSemidef {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    K.PosSemidef :=
  hK.1

theorem IsKernelMatrix.isSymm {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) : K.IsSymm :=
  hK.1.isHermitian

theorem IsKernelMatrix.isIrreducible {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    K.IsIrreducible :=
  hK.2.1

theorem IsKernelMatrix.nonneg {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (i j : ι) :
    0 ≤ K i j :=
  hK.2.1.nonneg i j

theorem IsKernelMatrix.diag_eq_one {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (i : ι) :
    K i i = 1 :=
  hK.2.2 i

/-- Row-sum vector $K \mathbf{e}$ of a kernel matrix $K$. -/
def degreeVec [Fintype ι] (K : Matrix ι ι ℝ) : ι → ℝ :=
  K *ᵥ 1

theorem degreeVec_def [Fintype ι] (K : Matrix ι ι ℝ) : degreeVec K = K *ᵥ 1 := by rfl

@[simp]
theorem degreeVec_apply [Fintype ι] (K : Matrix ι ι ℝ) (i : ι) :
    degreeVec K i = ∑ j : ι, K i j := by
  simp [degreeVec, mulVec, dotProduct]

theorem one_le_degreeVec [Fintype ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (i : ι) :
    1 ≤ degreeVec K i := by
  rw [degreeVec_apply, ← hK.diag_eq_one i]
  exact Finset.single_le_sum (fun j _ ↦ hK.nonneg i j) (Finset.mem_univ i)

theorem degreeVec_pos [Fintype ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (i : ι) :
    0 < degreeVec K i :=
  lt_of_lt_of_le one_pos (one_le_degreeVec hK i)

/-- Diagonal degree matrix $D = \mathrm{diag}(K \mathbf{e})$ (`defkernel`). -/
def degreeMatrix [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (degreeVec K)

theorem degreeMatrix_def [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) :
    degreeMatrix K = diagonal (degreeVec K) := by rfl

@[simp]
theorem degreeMatrix_apply_same [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (i : ι) :
    degreeMatrix K i i = degreeVec K i := by
  simp [degreeMatrix]

theorem degreeMatrix_apply [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (i j : ι) :
    degreeMatrix K i j = if i = j then degreeVec K i else 0 := by
  simp [degreeMatrix, diagonal_apply]

theorem degreeMatrix_posDef [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) :
    (degreeMatrix K).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact posDef_diagonal_iff.mpr (degreeVec_pos hK)

/-- Kernel denoiser $W = D^{-1} K$ (`defkernel`). -/
noncomputable def kernelDenoiser [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (degreeMatrix K)⁻¹ * K

theorem kernelDenoiser_def [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) :
    kernelDenoiser K = (degreeMatrix K)⁻¹ * K := by rfl

/-- Symmetric denoiser $W \in \mathbb{S}^n_+$: symmetric positive semidefinite, nonnegative and
irreducible, and row-stochastic ($W \mathbf{e} = \mathbf{e}$) (`sec:kd`, L313). -/
def IsSymmetricDenoiser [Fintype ι] (W : Matrix ι ι ℝ) : Prop :=
  W.PosSemidef ∧ W.IsIrreducible ∧ W *ᵥ 1 = 1

theorem isSymmetricDenoiser_def [Fintype ι] (W : Matrix ι ι ℝ) :
    IsSymmetricDenoiser W = (W.PosSemidef ∧ W.IsIrreducible ∧ W *ᵥ 1 = 1) := by rfl

@[simp]
theorem isSymmetricDenoiser_iff [Fintype ι] {W : Matrix ι ι ℝ} :
    IsSymmetricDenoiser W ↔ W.PosSemidef ∧ W.IsIrreducible ∧ W *ᵥ 1 = 1 := Iff.rfl

/-- Second-largest distinct real eigenvalue $\lambda_2 = \max(\sigma(W) \setminus \{1\})$ of a
denoiser $W$. -/
noncomputable def secondEigenvalue [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  sSup (spectrum ℝ W \ {1})

theorem secondEigenvalue_def [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    secondEigenvalue W = sSup (spectrum ℝ W \ {1}) := by rfl

/-- ADMM spectral factor $\zeta_* = \max_{\lambda \in \sigma(W),\, \lambda \neq 1} |2\lambda - 1|$
(`def:zeta`, L735). -/
noncomputable def admmSpectralFactor [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun lam : ℝ ↦ |2 * lam - 1|) '' (spectrum ℝ W \ {1}))

theorem admmSpectralFactor_def [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    admmSpectralFactor W =
      sSup ((fun lam : ℝ ↦ |2 * lam - 1|) '' (spectrum ℝ W \ {1})) := by rfl

end Denoisers

/-! ### 3. Linear Inverse Problem Models & Restricted Nullity Property (`assumpA`, `RNP`) -/

section ForwardModels

variable {m ι : Type*}

/-- Quadratic data-fidelity loss $f(x) = \frac{1}{2}\|Ax - b\|_2^2$ (`eq:loss`, L172). -/
noncomputable def quadLoss [Fintype m] [Fintype ι] (A : Matrix m ι ℝ) (b : m → ℝ) (x : ι → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2

theorem quadLoss_def [Fintype m] [Fintype ι] (A : Matrix m ι ℝ) (b : m → ℝ) (x : ι → ℝ) :
    quadLoss A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 := by rfl

/-- Euclidean gradient $\nabla f(x) = A^\top (Ax - b)$ of `quadLoss A b`. -/
def quadLossGrad [Fintype m] [Fintype ι] (A : Matrix m ι ℝ) (b : m → ℝ) (x : ι → ℝ) : ι → ℝ :=
  Aᵀ *ᵥ (A *ᵥ x - b)

theorem quadLossGrad_def [Fintype m] [Fintype ι] (A : Matrix m ι ℝ) (b : m → ℝ) (x : ι → ℝ) :
    quadLossGrad A b x = Aᵀ *ᵥ (A *ᵥ x - b) := by rfl

/-- **Assumption 2 (Inpainting)**: $A \in \mathbb{R}^{n \times n}$ is diagonal with entries in
$\{0, 1\}$ and at least one observed pixel $A_{ii} = 1$ (`assumpA`, L484–489). -/
def IsInpaintingMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  (∃ mask : ι → ℝ, A = diagonal mask ∧ ∀ i, mask i = 0 ∨ mask i = 1) ∧ ∃ i, A i i = 1

theorem isInpaintingMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsInpaintingMatrix A =
      ((∃ mask : ι → ℝ, A = diagonal mask ∧ ∀ i, mask i = 0 ∨ mask i = 1) ∧
        ∃ i, A i i = 1) := by rfl

@[simp]
theorem isInpaintingMatrix_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsInpaintingMatrix A ↔
      (∃ mask : ι → ℝ, A = diagonal mask ∧ ∀ i, mask i = 0 ∨ mask i = 1) ∧ ∃ i, A i i = 1 :=
  Iff.rfl

/-- Set of observed pixels $\Omega = \{i \mid A_{ii} = 1\}$ for an inpainting operator $A$. -/
noncomputable def observedPixels [Fintype ι] (A : Matrix ι ι ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ A i i = 1

theorem mem_observedPixels_iff [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    i ∈ observedPixels A ↔ A i i = 1 := by
  classical
  simp [observedPixels]

/-- Fraction of observed pixels $\mu = |\Omega| / n$ for inpainting (`rmk:normAe`, L665). -/
noncomputable def inpaintingRate [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ((observedPixels A).card : ℝ) / (Fintype.card ι : ℝ)

theorem inpaintingRate_def [Fintype ι] (A : Matrix ι ι ℝ) :
    inpaintingRate A = ((observedPixels A).card : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- **Assumption 2 (Deblurring / Lowpass Blur)**: normalized nonnegative convolution / smoothing
operator $B \in \mathbb{R}^{n \times n}$ modeled as a doubly stochastic matrix ($B \ge 0$,
$B\mathbf{e} = \mathbf{e}$, $B^\top \mathbf{e} = \mathbf{e}$) (`assumpA`, L484–496, L712, L721). -/
def IsBlurMatrix [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) : Prop :=
  B ∈ doublyStochastic ℝ ι

theorem isBlurMatrix_def [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    IsBlurMatrix B = (B ∈ doublyStochastic ℝ ι) := by rfl

@[simp]
theorem isBlurMatrix_iff [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} :
    IsBlurMatrix B ↔ B ∈ doublyStochastic ℝ ι := Iff.rfl

/-- **Assumption 2 (Subsampling)**: pixel-sampling matrix $S \in \mathbb{R}^{m \times n}$ selecting
at least one distinct pixel via an injection $m \hookrightarrow \iota$ (`assumpA`, L484–489). -/
def IsSubsamplingMatrix [DecidableEq ι] (S : Matrix m ι ℝ) : Prop :=
  Nonempty m ∧ ∃ emb : m ↪ ι, ∀ r j, S r j = if j = emb r then 1 else 0

theorem isSubsamplingMatrix_def [DecidableEq ι] (S : Matrix m ι ℝ) :
    IsSubsamplingMatrix S =
      (Nonempty m ∧ ∃ emb : m ↪ ι, ∀ r j, S r j = if j = emb r then 1 else 0) := by rfl

@[simp]
theorem isSubsamplingMatrix_iff [DecidableEq ι] {S : Matrix m ι ℝ} :
    IsSubsamplingMatrix S ↔
      Nonempty m ∧ ∃ emb : m ↪ ι, ∀ r j, S r j = if j = emb r then 1 else 0 := Iff.rfl

/-- **Assumption 2 (Superresolution)**: $A = S B \in \mathbb{R}^{m \times n}$ where $S$ is a
subsampling operator (with $m \ge 1$) and $B$ is a normalized nonnegative blur (`assumpA`). -/
def IsSuperresolutionMatrix [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℝ) : Prop :=
  ∃ (S : Matrix m ι ℝ) (B : Matrix ι ι ℝ),
    IsSubsamplingMatrix S ∧ IsBlurMatrix B ∧ A = S * B

theorem isSuperresolutionMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℝ) :
    IsSuperresolutionMatrix A =
      ∃ (S : Matrix m ι ℝ) (B : Matrix ι ι ℝ),
        IsSubsamplingMatrix S ∧ IsBlurMatrix B ∧ A = S * B := by rfl

@[simp]
theorem isSuperresolutionMatrix_iff [Fintype ι] [DecidableEq ι] {A : Matrix m ι ℝ} :
    IsSuperresolutionMatrix A ↔
      ∃ (S : Matrix m ι ℝ) (B : Matrix ι ι ℝ),
        IsSubsamplingMatrix S ∧ IsBlurMatrix B ∧ A = S * B := Iff.rfl

/-- Subsampling rate $\mu = m / n$ for superresolution (`rmk:normAe`, L665). -/
noncomputable def subsamplingRate (m ι : Type*) [Fintype m] [Fintype ι] : ℝ :=
  (Fintype.card m : ℝ) / (Fintype.card ι : ℝ)

theorem subsamplingRate_def (m ι : Type*) [Fintype m] [Fintype ι] :
    subsamplingRate m ι = (Fintype.card m : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- **Definition 1 (`RNP`, L507–510)**: Operator $A$ has the Restricted Nullity Property with
respect to denoiser $W$ if $\mathcal{N}(A) \cap \mathrm{fix}(W) = \{\mathbf{0}\}$. -/
def HasRNP [Fintype ι] (A : Matrix m ι ℝ) (W : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, A *ᵥ x = 0 → W *ᵥ x = x → x = 0

theorem hasRNP_def [Fintype ι] (A : Matrix m ι ℝ) (W : Matrix ι ι ℝ) :
    HasRNP A W = ∀ x : ι → ℝ, A *ᵥ x = 0 → W *ᵥ x = x → x = 0 := by rfl

@[simp]
theorem hasRNP_iff [Fintype ι] {A : Matrix m ι ℝ} {W : Matrix ι ι ℝ} :
    HasRNP A W ↔ ∀ x : ι → ℝ, A *ᵥ x = 0 → W *ᵥ x = x → x = 0 := Iff.rfl

end ForwardModels

/-! ### 4. PnP-ISTA, Sc-PnP-ISTA, PnP-ADMM, Sc-PnP-ADMM & Linear Convergence -/

section Algorithms

variable {m ι : Type*}

/-- Unscaled gradient-step matrix $G = I - \gamma A^\top A$. -/
def gradStepOp [Fintype m] [DecidableEq ι] (A : Matrix m ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  1 - γ • (Aᵀ * A)

theorem gradStepOp_def [Fintype m] [DecidableEq ι] (A : Matrix m ι ℝ) (γ : ℝ) :
    gradStepOp A γ = 1 - γ • (Aᵀ * A) := by rfl

/-- **PnP-ISTA** linear update operator $P = W(I - \gamma A^\top A)$ (`defP`, L336). -/
def pnpIstaOp [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (γ : ℝ) : Matrix ι ι ℝ :=
  W * gradStepOp A γ

theorem pnpIstaOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (γ : ℝ) :
    pnpIstaOp W A γ = W * (1 - γ • (Aᵀ * A)) := by rfl

/-- Single step of **PnP-ISTA**: $x \mapsto W(x - \gamma \nabla f(x))$ (`eq:pnp-ista`, L206). -/
def pnpIstaStep [Fintype m] [Fintype ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  W *ᵥ (x - γ • quadLossGrad A b x)

theorem pnpIstaStep_def [Fintype m] [Fintype ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x : ι → ℝ) :
    pnpIstaStep W A b γ x = W *ᵥ (x - γ • quadLossGrad A b x) := by rfl

/-- Iterate sequence $x_{k+1} = W(x_k - \gamma \nabla f(x_k))$ of **PnP-ISTA** (`eq:pnp-ista`). -/
def pnpIstaIter [Fintype m] [Fintype ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x₀
  | k + 1 => pnpIstaStep W A b γ (pnpIstaIter W A b γ x₀ k)

@[simp]
theorem pnpIstaIter_zero [Fintype m] [Fintype ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x₀ : ι → ℝ) :
    pnpIstaIter W A b γ x₀ 0 = x₀ := by rfl

@[simp]
theorem pnpIstaIter_succ [Fintype m] [Fintype ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    pnpIstaIter W A b γ x₀ (k + 1) = pnpIstaStep W A b γ (pnpIstaIter W A b γ x₀ k) := by rfl

/-- Scaled gradient-step matrix $G_s = I - \gamma D^{-1} A^\top A$ (`defPs`, L431). -/
noncomputable def scGradOp [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  1 - γ • ((degreeMatrix K)⁻¹ * (Aᵀ * A))

theorem scGradOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (γ : ℝ) :
    scGradOp K A γ = 1 - γ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)) := by rfl

/-- **Sc-PnP-ISTA** linear update operator $P_s = W G_s$ (`defPs`, L431). -/
noncomputable def scPnpIstaOp [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  kernelDenoiser K * scGradOp K A γ

theorem scPnpIstaOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (γ : ℝ) :
    scPnpIstaOp K A γ = kernelDenoiser K * scGradOp K A γ := by rfl

/-- Single step of **Sc-PnP-ISTA**: $x \mapsto W(x - \gamma D^{-1}\nabla f(x))$
(`eq:scaled-pnp-ista`, L421). -/
noncomputable def scPnpIstaStep [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  kernelDenoiser K *ᵥ (x - γ • ((degreeMatrix K)⁻¹ *ᵥ quadLossGrad A b x))

theorem scPnpIstaStep_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x : ι → ℝ) :
    scPnpIstaStep K A b γ x =
      kernelDenoiser K *ᵥ (x - γ • ((degreeMatrix K)⁻¹ *ᵥ quadLossGrad A b x)) := by rfl

/-- Iterate sequence $x_{k+1} = W(x_k - \gamma D^{-1}\nabla f(x_k))$ of **Sc-PnP-ISTA**. -/
noncomputable def scPnpIstaIter [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x₀
  | k + 1 => scPnpIstaStep K A b γ (scPnpIstaIter K A b γ x₀ k)

@[simp]
theorem scPnpIstaIter_zero [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x₀ : ι → ℝ) :
    scPnpIstaIter K A b γ x₀ 0 = x₀ := by rfl

@[simp]
theorem scPnpIstaIter_succ [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    scPnpIstaIter K A b γ x₀ (k + 1) =
      scPnpIstaStep K A b γ (scPnpIstaIter K A b γ x₀ k) := by rfl

/-- Quadratic proximal operator
$\mathrm{prox}_{D,\rho f}(x) = (I + \rho D^{-1} A^\top A)^{-1} x + w$
with $w = \rho (I + \rho D^{-1} A^\top A)^{-1} D^{-1} A^\top b$ (`eq:Dproxdefn`, `D-prox`,
L437–450). Proven in `LinearConvergence.lean` to uniquely minimize
$z \mapsto \frac{1}{2}\|z - x\|_D^2 + \rho f(z)$. -/
noncomputable def dProxQuadLoss [Fintype m] [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ (x + ρ • (D⁻¹ *ᵥ (Aᵀ *ᵥ b)))

theorem dProxQuadLoss_def [Fintype m] [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x : ι → ℝ) :
    dProxQuadLoss D A b ρ x =
      (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ (x + ρ • (D⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by rfl

/-- Denoiser reflection operator $V = 2W - I$ (`def:FV`, L464). -/
def reflectionDenoiser [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • W - 1

theorem reflectionDenoiser_def [DecidableEq ι] (W : Matrix ι ι ℝ) :
    reflectionDenoiser W = (2 : ℝ) • W - 1 := by rfl

/-- Unscaled ADMM forward reflection operator $F = 2(I + \rho A^\top A)^{-1} - I$
(`sec:boundctr`, L787). -/
noncomputable def admmForwardRefl [Fintype m] [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℝ)
    (ρ : ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (1 + ρ • (Aᵀ * A))⁻¹ - 1

theorem admmForwardRefl_def [Fintype m] [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℝ)
    (ρ : ℝ) :
    admmForwardRefl A ρ = (2 : ℝ) • (1 + ρ • (Aᵀ * A))⁻¹ - 1 := by rfl

/-- Unscaled ADMM composition operator $J = F V$ (`sec:boundctr`, L716, L787). -/
noncomputable def admmCompOp [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  admmForwardRefl A ρ * reflectionDenoiser W

theorem admmCompOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) :
    admmCompOp W A ρ = admmForwardRefl A ρ * reflectionDenoiser W := by rfl

/-- Unscaled **PnP-ADMM** Douglas–Rachford operator $R = \frac{1}{2}(I + J)$ (`L716–718`). -/
noncomputable def pnpAdmmOp [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 + admmCompOp W A ρ)

theorem pnpAdmmOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) :
    pnpAdmmOp W A ρ = (1 / 2 : ℝ) • (1 + admmCompOp W A ρ) := by rfl

/-- Single primal-dual triple update $(x, y, z) \mapsto (x', y', z')$ of **PnP-ADMM**
(`eq:pnp-admm`, L211–213). -/
noncomputable def pnpAdmmStep [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (st : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let x' := dProxQuadLoss 1 A b ρ (st.2.1 - st.2.2)
  let y' := W *ᵥ (x' + st.2.2)
  let z' := st.2.2 + x' - y'
  (x', y', z')

theorem pnpAdmmStep_def [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (st : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    pnpAdmmStep W A b ρ st =
      let x' := dProxQuadLoss 1 A b ρ (st.2.1 - st.2.2)
      let y' := W *ᵥ (x' + st.2.2)
      let z' := st.2.2 + x' - y'
      (x', y', z') := by rfl

/-- Iterate sequence $(x_k, y_k, z_k)$ of **PnP-ADMM** (`eq:pnp-admm`, L211–213). -/
noncomputable def pnpAdmmIter [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)
  | 0 => (x₀, y₀, z₀)
  | k + 1 => pnpAdmmStep W A b ρ (pnpAdmmIter W A b ρ x₀ y₀ z₀ k)

@[simp]
theorem pnpAdmmIter_zero [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) :
    pnpAdmmIter W A b ρ x₀ y₀ z₀ 0 = (x₀, y₀, z₀) := by rfl

@[simp]
theorem pnpAdmmIter_succ [Fintype m] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) :
    pnpAdmmIter W A b ρ x₀ y₀ z₀ (k + 1) =
      pnpAdmmStep W A b ρ (pnpAdmmIter W A b ρ x₀ y₀ z₀ k) := by rfl

/-- Scaled ADMM forward reflection operator $F_s = 2(I + \rho D^{-1} A^\top A)^{-1} - I$
(`def:FV`, L464). -/
noncomputable def scAdmmForwardRefl [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (1 + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)))⁻¹ - 1

theorem scAdmmForwardRefl_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) :
    scAdmmForwardRefl K A ρ = (2 : ℝ) • (1 + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)))⁻¹ - 1 := by rfl

/-- Scaled ADMM composition operator $J_s = F_s V$ (`defRs`, L459). -/
noncomputable def scAdmmCompOp [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  scAdmmForwardRefl K A ρ * reflectionDenoiser (kernelDenoiser K)

theorem scAdmmCompOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) :
    scAdmmCompOp K A ρ = scAdmmForwardRefl K A ρ * reflectionDenoiser (kernelDenoiser K) := by rfl

/-- **Sc-PnP-ADMM** Douglas–Rachford operator $R_s = \frac{1}{2}(I + J_s)$ (`defRs`, L459). -/
noncomputable def scPnpAdmmOp [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 + scAdmmCompOp K A ρ)

theorem scPnpAdmmOp_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (ρ : ℝ) :
    scPnpAdmmOp K A ρ = (1 / 2 : ℝ) • (1 + scAdmmCompOp K A ρ) := by rfl

/-- Single primal-dual triple update $(x, y, z) \mapsto (x', y', z')$ of **Sc-PnP-ADMM**
(`eq:scaled-pnp-admm`, L442–444). -/
noncomputable def scPnpAdmmStep [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (st : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let x' := dProxQuadLoss (degreeMatrix K) A b ρ (st.2.1 - st.2.2)
  let y' := kernelDenoiser K *ᵥ (x' + st.2.2)
  let z' := st.2.2 + x' - y'
  (x', y', z')

theorem scPnpAdmmStep_def [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (st : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    scPnpAdmmStep K A b ρ st =
      let x' := dProxQuadLoss (degreeMatrix K) A b ρ (st.2.1 - st.2.2)
      let y' := kernelDenoiser K *ᵥ (x' + st.2.2)
      let z' := st.2.2 + x' - y'
      (x', y', z') := by rfl

/-- Iterate sequence $(x_k, y_k, z_k)$ of **Sc-PnP-ADMM** (`eq:scaled-pnp-admm`, L442–444). -/
noncomputable def scPnpAdmmIter [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)
  | 0 => (x₀, y₀, z₀)
  | k + 1 => scPnpAdmmStep K A b ρ (scPnpAdmmIter K A b ρ x₀ y₀ z₀ k)

@[simp]
theorem scPnpAdmmIter_zero [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) :
    scPnpAdmmIter K A b ρ x₀ y₀ z₀ 0 = (x₀, y₀, z₀) := by rfl

@[simp]
theorem scPnpAdmmIter_succ [Fintype m] [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) :
    scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1) =
      scPnpAdmmStep K A b ρ (scPnpAdmmIter K A b ρ x₀ y₀ z₀ k) := by rfl

/-- Linear convergence of a sequence $\{x_k\}$ with respect to a given norm function `normFn`:
$\exists C > 0,\, \delta \in [0, 1),\; \forall k \ge 0,\; \|x_{k+1} - x_k\| \le C \delta^k$
(`linconv`, L476). -/
def ConvergesLinearlyInNorm {α : Type*} [Sub α] (normFn : α → ℝ) (x : ℕ → α) : Prop :=
  ∃ C > 0, ∃ δ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, normFn (x (k + 1) - x k) ≤ C * δ ^ k

theorem convergesLinearlyInNorm_def {α : Type*} [Sub α] (normFn : α → ℝ) (x : ℕ → α) :
    ConvergesLinearlyInNorm normFn x =
      (∃ C > 0, ∃ δ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, normFn (x (k + 1) - x k) ≤ C * δ ^ k) := by
  rfl

@[simp]
theorem convergesLinearlyInNorm_iff {α : Type*} [Sub α] {normFn : α → ℝ} {x : ℕ → α} :
    ConvergesLinearlyInNorm normFn x ↔
      ∃ C > 0, ∃ δ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, normFn (x (k + 1) - x k) ≤ C * δ ^ k :=
  Iff.rfl

/-- Linear convergence of $\{x_k\} \subset \mathbb{R}^n$ with respect to some vector-space norm on
`ι → ℝ` (`linconv`, L473–477). -/
def ConvergesLinearly (x : ℕ → (ι → ℝ)) : Prop :=
  ∃ normFn : (ι → ℝ) → ℝ,
    (∀ v, 0 ≤ normFn v) ∧ (∀ v, normFn v = 0 → v = 0) ∧
    (∀ (c : ℝ) (v : ι → ℝ), normFn (c • v) = |c| * normFn v) ∧
    (∀ u v : ι → ℝ, normFn (u + v) ≤ normFn u + normFn v) ∧ ConvergesLinearlyInNorm normFn x

theorem convergesLinearly_def (x : ℕ → (ι → ℝ)) :
    ConvergesLinearly x =
      ∃ normFn : (ι → ℝ) → ℝ,
        (∀ v, 0 ≤ normFn v) ∧ (∀ v, normFn v = 0 → v = 0) ∧
        (∀ (c : ℝ) (v : ι → ℝ), normFn (c • v) = |c| * normFn v) ∧
        (∀ u v : ι → ℝ, normFn (u + v) ≤ normFn u + normFn v) ∧
        ConvergesLinearlyInNorm normFn x := by rfl

end Algorithms

end Papers.arxiv_2505_15318
