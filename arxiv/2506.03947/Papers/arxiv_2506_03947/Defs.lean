module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Core Definitions for Block Alpha-Circulant Preconditioners

Defines the all-at-once block Toeplitz system $\mathcal{A}$, the block $\alpha$-circulant
preconditioner $\mathcal{P}_\alpha$, the Woodbury capacitance matrix $Z_\alpha$, the scaled
$\ell$-th roots of unity $\lambda_j$, the unitary DFT matrix $U$, the shifted complex block
operators $B_j = A - \lambda_j I_N$, the complex shifted-and-scaled Chebyshev residual polynomials,
the real generalized saddle-point reformulation $\mathcal{S}$ and block-diagonal preconditioner
$\mathcal{P}_D$, and the 2D Dirichlet finite-difference diffusion matrix.

## Main declarations

- `Papers.arxiv_2506_03947.subdiagShift`: strict subdiagonal shift matrix $C_0$.
- `Papers.arxiv_2506_03947.alphaCirculant`: $\alpha$-circulant shift matrix $C_\alpha$.
- `Papers.arxiv_2506_03947.allAtOnceMatrix`: all-at-once block Toeplitz matrix $\mathcal{A}$.
- `Papers.arxiv_2506_03947.blockAlphaPrecond`: block $\alpha$-circulant preconditioner
  $\mathcal{P}_\alpha$.
- `Papers.arxiv_2506_03947.blockEmb`: block embedding $E_k = e_k \otimes I_n$.
- `Papers.arxiv_2506_03947.woodburyZ`: Woodbury capacitance matrix $Z_\alpha$.
- `Papers.arxiv_2506_03947.scaledRoot`: scaled $\ell$-th roots of unity $\lambda_j$.
- `Papers.arxiv_2506_03947.gammaScaling`: diagonal scaling matrix $\Gamma_\alpha$.
- `Papers.arxiv_2506_03947.fourierMatrix`: unitary DFT matrix $U$.
- `Papers.arxiv_2506_03947.shiftedBlock`: complex shifted block matrix $B_j = A - \lambda_j I_n$.
- `Papers.arxiv_2506_03947.complexChebResidualPoly`: complex Chebyshev residual polynomial.
- `Papers.arxiv_2506_03947.chebConvFactor`: real-shift Chebyshev convergence factor $\sigma_j$.
- `Papers.arxiv_2506_03947.saddleSystem`, `Papers.arxiv_2506_03947.saddlePrecond`: real
  saddle-point system $\mathcal{S}$ and preconditioner $\mathcal{P}_D$.
- `Papers.arxiv_2506_03947.diffusionMatrix2D`: 2D shifted negative Dirichlet Laplacian.

## Source correspondence

- Equations `eq:A`, `eq:exactPBE`, `eq:palpha`, `eq:Paform`, `eq:B definition`, `eq:saddlesystem`,
  `eq:minresprecond`, and `IminusLap` of `arXiv:2506.03947` (`Resubmission.tex`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_03947/Errata.lean`.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial
open scoped Matrix ComplexOrder Kronecker

public section

/-! ### Block Toeplitz system and block $\alpha$-circulant preconditioner -/

section ShiftMatrices

/-- Strict subdiagonal shift matrix $C_0 \in \mathbb{R}^{\ell \times \ell}$ with $1$ on the
subdiagonal $i = j + 1$ and $0$ elsewhere. -/
def subdiagShift (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

theorem subdiagShift_def (ℓ : ℕ) :
    subdiagShift ℓ = Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0 := by
  rfl

@[simp]
theorem subdiagShift_apply (ℓ : ℕ) (i j : Fin ℓ) :
    subdiagShift ℓ i j = if i.1 = j.1 + 1 then 1 else 0 := by
  rfl

/-- The $\alpha$-circulant shift matrix $C_\alpha \in \mathbb{R}^{\ell \times \ell}$ with $1$ on
the subdiagonal $i = j + 1$, $\alpha$ in the top-right entry $(0, \ell - 1)$, and $0$ elsewhere. -/
def alphaCirculant (ℓ : ℕ) (α : ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 + 1 then 1
    else if i.1 = 0 ∧ j.1 + 1 = ℓ then α
    else 0

theorem alphaCirculant_def (ℓ : ℕ) (α : ℝ) :
    alphaCirculant ℓ α = Matrix.of fun i j ↦
      if i.1 = j.1 + 1 then 1
      else if i.1 = 0 ∧ j.1 + 1 = ℓ then α
      else 0 := by
  rfl

@[simp]
theorem alphaCirculant_apply (ℓ : ℕ) (α : ℝ) (i j : Fin ℓ) :
    alphaCirculant ℓ α i j =
      if i.1 = j.1 + 1 then 1
      else if i.1 = 0 ∧ j.1 + 1 = ℓ then α
      else 0 := by
  rfl

end ShiftMatrices

section BlockSystems

variable {n : Type*} [DecidableEq n]

/-- All-at-once block lower bidiagonal Toeplitz system
$\mathcal{A} = I_\ell \otimes A + C_0 \otimes (-I_n)$. -/
def allAtOnceMatrix (ℓ : ℕ) (A : Matrix n n ℝ) : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ :=
  (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ A + subdiagShift ℓ ⊗ₖ (-1 : Matrix n n ℝ)

theorem allAtOnceMatrix_def (ℓ : ℕ) (A : Matrix n n ℝ) :
    allAtOnceMatrix ℓ A =
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ A + subdiagShift ℓ ⊗ₖ (-1 : Matrix n n ℝ) := by
  rfl

@[simp]
theorem allAtOnceMatrix_apply (ℓ : ℕ) (A : Matrix n n ℝ) (i j : Fin ℓ) (p q : n) :
    allAtOnceMatrix ℓ A (i, p) (j, q) =
      (if i = j then A p q else 0) - (if i.1 = j.1 + 1 ∧ p = q then 1 else 0) := by
  rw [allAtOnceMatrix_def, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply,
    Matrix.one_apply, subdiagShift_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hsub : i.1 = j.1 + 1 <;> by_cases hpq : p = q <;> simp [hij, hsub, hpq]

/-- Block $\alpha$-circulant preconditioner
$\mathcal{P}_\alpha = I_\ell \otimes A + C_\alpha \otimes (-I_n)$. -/
def blockAlphaPrecond (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ :=
  (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ A + alphaCirculant ℓ α ⊗ₖ (-1 : Matrix n n ℝ)

theorem blockAlphaPrecond_def (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    blockAlphaPrecond ℓ α A =
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ A + alphaCirculant ℓ α ⊗ₖ (-1 : Matrix n n ℝ) := by
  rfl

@[simp]
theorem blockAlphaPrecond_apply (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) (i j : Fin ℓ) (p q : n) :
    blockAlphaPrecond ℓ α A (i, p) (j, q) =
      (if i = j then A p q else 0) -
        (if i.1 = j.1 + 1 then (if p = q then 1 else 0)
         else if i.1 = 0 ∧ j.1 + 1 = ℓ then (if p = q then α else 0) else 0) := by
  rw [blockAlphaPrecond_def, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply,
    Matrix.one_apply, alphaCirculant_apply, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> ring

end BlockSystems

/-- Block embedding matrix $E_k = e_k \otimes I_n \in \mathbb{R}^{(\ell \times n) \times n}$
selecting the $k$-th block row. -/
def blockEmb (ℓ : ℕ) (n : Type*) [DecidableEq n] (k : Fin ℓ) : Matrix (Fin ℓ × n) n ℝ :=
  Matrix.of fun ip q ↦ if ip.1 = k ∧ ip.2 = q then 1 else 0

theorem blockEmb_def (ℓ : ℕ) (n : Type*) [DecidableEq n] (k : Fin ℓ) :
    blockEmb ℓ n k = Matrix.of fun ip q ↦ if ip.1 = k ∧ ip.2 = q then 1 else 0 := by
  rfl

@[simp]
theorem blockEmb_apply (ℓ : ℕ) (n : Type*) [DecidableEq n] (k : Fin ℓ) (i : Fin ℓ) (p q : n) :
    blockEmb ℓ n k (i, p) q = if i = k ∧ p = q then 1 else 0 := by
  rfl

section BlockSystemsWoodbury

variable {n : Type*} [DecidableEq n]

/-- Rank-$N$ outer product identity $\mathcal{P}_\alpha = \mathcal{A} - \alpha E_0 E_{\ell-1}^\top$
for $\ell \ge 1$. -/
theorem blockAlphaPrecond_eq_allAtOnce_sub [Fintype n] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ℝ)
    (A : Matrix n n ℝ) :
    blockAlphaPrecond ℓ α A =
      allAtOnceMatrix ℓ A -
        α • (blockEmb ℓ n ⟨0, hℓ⟩ * (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockAlphaPrecond_apply,
    allAtOnceMatrix_apply, Matrix.mul_apply]
  have hsum :
      (∑ r : n, blockEmb ℓ n ⟨0, hℓ⟩ (i, p) r *
        (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ r (j, q)) =
      if i.1 = 0 ∧ j.1 + 1 = ℓ ∧ p = q then 1 else 0 := by
    rw [Finset.sum_eq_single p]
    · have h0 : i = ⟨0, hℓ⟩ ↔ i.1 = 0 := Fin.ext_iff
      have hlast : j = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ↔ j.1 + 1 = ℓ := by
        rw [Fin.ext_iff]
        dsimp only
        omega
      simp only [blockEmb_apply, transpose_apply, h0, hlast]
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 + 1 = ℓ <;> by_cases hpq : p = q
      · simp [hi, hj, hpq]
      · simp [hi, hj, hpq, Ne.symm hpq]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi]
      · simp [hi]
      · simp [hi]
      · simp [hi]
    · intro r _ hr
      simp [blockEmb_apply, Ne.symm hr]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsum]
  by_cases hsub : i.1 = j.1 + 1
  · simp [hsub]
  · by_cases hi0 : i.1 = 0 <;> by_cases hjℓ : j.1 + 1 = ℓ <;> by_cases hpq : p = q <;>
      simp [hsub, hi0, hjℓ, hpq, hℓ.ne]

/-- Woodbury capacitance matrix $Z_\alpha = \alpha^{-1}(I_n - \alpha A^{-\ell})$. -/
noncomputable def woodburyZ [Fintype n] (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  α⁻¹ • ((1 : Matrix n n ℝ) - α • (A⁻¹) ^ ℓ)

theorem woodburyZ_def [Fintype n] (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    woodburyZ ℓ α A = α⁻¹ • ((1 : Matrix n n ℝ) - α • (A⁻¹) ^ ℓ) := by
  rfl

theorem woodburyZ_eq_smul_sub [Fintype n] {ℓ : ℕ} {α : ℝ} (hα : α ≠ 0) (A : Matrix n n ℝ) :
    woodburyZ ℓ α A = α⁻¹ • (1 : Matrix n n ℝ) - (A⁻¹) ^ ℓ := by
  rw [woodburyZ_def, smul_sub, smul_smul, inv_mul_cancel₀ hα, one_smul]

end BlockSystemsWoodbury

/-! ### Scaled roots of unity, DFT diagonalization, and complex shifted blocks -/

section RootsAndDFT

/-- Scaled $\ell$-th root of unity $\lambda_j = \alpha^{1/\ell} \exp(2\pi i j / \ell)$
(0-indexed: $j = 0$ corresponds to 1-indexed $\lambda_1 = \alpha^{1/\ell}$). -/
noncomputable def scaledRoot (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) : ℂ :=
  ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (ℓ : ℂ))

theorem scaledRoot_def (ℓ : ℕ) (α : ℝ) (j : Fin ℓ) :
    scaledRoot ℓ α j =
      ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (ℓ : ℂ)) := by
  rfl

/-- Diagonal scaling matrix $\Gamma_\alpha = \mathrm{diag}(1, \alpha^{1/\ell}, \dots,
\alpha^{(\ell-1)/\ell}) \in \mathbb{C}^{\ell \times \ell}$. -/
noncomputable def gammaScaling (ℓ : ℕ) (α : ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  Matrix.diagonal fun r : Fin ℓ ↦ ((α ^ ((r.1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)

theorem gammaScaling_def (ℓ : ℕ) (α : ℝ) :
    gammaScaling ℓ α = Matrix.diagonal fun r : Fin ℓ ↦ ((α ^ ((r.1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem gammaScaling_apply (ℓ : ℕ) (α : ℝ) (r c : Fin ℓ) :
    gammaScaling ℓ α r c = if r = c then ((α ^ ((r.1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) else 0 := by
  rw [gammaScaling_def, diagonal_apply]

/-- Unitary discrete Fourier transform matrix $U \in \mathbb{C}^{\ell \times \ell}$ with entries
$U_{r,j} = \ell^{-1/2} \exp(2\pi i r j / \ell)$. -/
noncomputable def fourierMatrix (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  Matrix.of fun r j ↦
    (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((r.1 * j.1 : ℕ) : ℂ) / (ℓ : ℂ))

theorem fourierMatrix_def (ℓ : ℕ) :
    fourierMatrix ℓ = Matrix.of fun r j ↦
      (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((r.1 * j.1 : ℕ) : ℂ) / (ℓ : ℂ)) := by
  rfl

@[simp]
theorem fourierMatrix_apply (ℓ : ℕ) (r j : Fin ℓ) :
    fourierMatrix ℓ r j =
      (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((r.1 * j.1 : ℕ) : ℂ) / (ℓ : ℂ)) := by
  rfl

/-- Diagonal matrix $\Lambda = \mathrm{diag}(\lambda_0, \dots, \lambda_{\ell-1})$ of scaled
$\ell$-th roots of unity. -/
noncomputable def scaledRootDiag (ℓ : ℕ) (α : ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  Matrix.diagonal (scaledRoot ℓ α)

theorem scaledRootDiag_def (ℓ : ℕ) (α : ℝ) :
    scaledRootDiag ℓ α = Matrix.diagonal (scaledRoot ℓ α) := by
  rfl

@[simp]
theorem scaledRootDiag_apply (ℓ : ℕ) (α : ℝ) (r c : Fin ℓ) :
    scaledRootDiag ℓ α r c = if r = c then scaledRoot ℓ α r else 0 := by
  rw [scaledRootDiag_def, diagonal_apply]

/-- Complex shifted inner block matrix $B_j = A - \lambda_j I_n \in \mathbb{C}^{n \times n}$. -/
noncomputable def shiftedBlock {n : Type*} [DecidableEq n] (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ)
    (j : Fin ℓ) : Matrix n n ℂ :=
  A.map Complex.ofReal - scaledRoot ℓ α j • (1 : Matrix n n ℂ)

theorem shiftedBlock_def {n : Type*} [DecidableEq n] (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ)
    (j : Fin ℓ) :
    shiftedBlock ℓ α A j = A.map Complex.ofReal - scaledRoot ℓ α j • (1 : Matrix n n ℂ) := by
  rfl

@[simp]
theorem shiftedBlock_apply {n : Type*} [DecidableEq n] (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ)
    (j : Fin ℓ) (p q : n) :
    shiftedBlock ℓ α A j p q =
      (A p q : ℂ) - if p = q then scaledRoot ℓ α j else 0 := by
  rw [shiftedBlock_def, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero]

end RootsAndDFT

/-! ### Eigenvalue line segments and complex Chebyshev residual polynomials -/

section ChebyshevObjects

/-- Closed line segment $S(\lambda) = [\mu_{\min} - \lambda, \mu_{\max} - \lambda] \subset
\mathbb{C}$ parallel to the real axis containing the eigenvalues of $A - \lambda I$. -/
noncomputable def eigenSegment (μmin μmax : ℝ) (lam : ℂ) : Set ℂ :=
  segment ℝ ((μmin : ℂ) - lam) ((μmax : ℂ) - lam)

theorem eigenSegment_def (μmin μmax : ℝ) (lam : ℂ) :
    eigenSegment μmin μmax lam = segment ℝ ((μmin : ℂ) - lam) ((μmax : ℂ) - lam) := by
  rfl

theorem mem_eigenSegment_iff {μmin μmax : ℝ} {lam z : ℂ} (hμ : μmin ≤ μmax) :
    z ∈ eigenSegment μmin μmax lam ↔ ∃ μ ∈ Set.Icc μmin μmax, z = (μ : ℂ) - lam := by
  rw [eigenSegment_def, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(1 - t) * μmin + t * μmax, ?_, ?_⟩
    · constructor <;> nlinarith
    · push_cast [Complex.real_smul]
      ring
  · rintro ⟨μ, ⟨hlo, hhi⟩, rfl⟩
    by_cases heq : μmin = μmax
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hμeq : μ = μmin := le_antisymm (heq ▸ hhi) hlo
      simp [hμeq]
    · have hlt : μmin < μmax := lt_of_le_of_ne hμ heq
      have hpos : 0 < μmax - μmin := sub_pos.mpr hlt
      refine ⟨(μ - μmin) / (μmax - μmin), ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hhi μmin)⟩, ?_⟩
      have hne : ((μmax : ℂ) - (μmin : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      simp only [Complex.real_smul]
      push_cast
      field_simp [hne]
      ring

/-- Complex Chebyshev normalization argument
$x(\lambda) = \frac{(\mu_{\max} - \lambda) + (\mu_{\min} - \lambda)}{(\mu_{\max} - \lambda) -
(\mu_{\min} - \lambda)} = \frac{\mu_{\max} + \mu_{\min} - 2\lambda}{\mu_{\max} - \mu_{\min}}$. -/
noncomputable def complexChebRatio (μmin μmax : ℝ) (lam : ℂ) : ℂ :=
  ((μmax : ℂ) + (μmin : ℂ) - 2 * lam) / ((μmax : ℂ) - (μmin : ℂ))

theorem complexChebRatio_def (μmin μmax : ℝ) (lam : ℂ) :
    complexChebRatio μmin μmax lam =
      ((μmax : ℂ) + (μmin : ℂ) - 2 * lam) / ((μmax : ℂ) - (μmin : ℂ)) := by
  rfl

theorem complexChebRatio_eq_endpoints (μmin μmax : ℝ) (lam : ℂ) :
    complexChebRatio μmin μmax lam =
      (((μmax : ℂ) - lam) + ((μmin : ℂ) - lam)) /
        (((μmax : ℂ) - lam) - ((μmin : ℂ) - lam)) := by
  rw [complexChebRatio_def]
  congr 1 <;> ring

/-- Complex shifted-and-scaled Chebyshev affine map
$\mu \mapsto \frac{\mu_{\max} + \mu_{\min} - 2\lambda - 2\mu}{\mu_{\max} - \mu_{\min}}$. -/
noncomputable def complexChebAffineMap (μmin μmax : ℝ) (lam : ℂ) : Polynomial ℂ :=
  C (complexChebRatio μmin μmax lam) - C ((2 : ℂ) / ((μmax : ℂ) - (μmin : ℂ))) * X

theorem complexChebAffineMap_def (μmin μmax : ℝ) (lam : ℂ) :
    complexChebAffineMap μmin μmax lam =
      C (complexChebRatio μmin μmax lam) - C ((2 : ℂ) / ((μmax : ℂ) - (μmin : ℂ))) * X := by
  rfl

theorem complexChebAffineMap_eval (μmin μmax : ℝ) (lam z : ℂ) :
    (complexChebAffineMap μmin μmax lam).eval z =
      ((μmax : ℂ) + (μmin : ℂ) - 2 * lam - 2 * z) / ((μmax : ℂ) - (μmin : ℂ)) := by
  simp only [complexChebAffineMap_def, complexChebRatio_def, eval_sub, eval_C, eval_mul, eval_X]
  ring

/-- Complex shifted-and-scaled Chebyshev residual polynomial
$\Omega_p(\mu) = T_p\left(\frac{\mu_{\max}+\mu_{\min}-2\lambda-2\mu}{\mu_{\max}-\mu_{\min}}\right)
/ T_p\left(\frac{\mu_{\max}+\mu_{\min}-2\lambda}{\mu_{\max}-\mu_{\min}}\right)$. -/
noncomputable def complexChebResidualPoly (p : ℕ) (μmin μmax : ℝ) (lam : ℂ) : Polynomial ℂ :=
  C (((Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam))⁻¹) *
    (Chebyshev.T ℂ (p : ℤ)).comp (complexChebAffineMap μmin μmax lam)

theorem complexChebResidualPoly_def (p : ℕ) (μmin μmax : ℝ) (lam : ℂ) :
    complexChebResidualPoly p μmin μmax lam =
      C (((Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam))⁻¹) *
        (Chebyshev.T ℂ (p : ℤ)).comp (complexChebAffineMap μmin μmax lam) := by
  rfl

theorem complexChebResidualPoly_eval (p : ℕ) (μmin μmax : ℝ) (lam z : ℂ) :
    (complexChebResidualPoly p μmin μmax lam).eval z =
      (Chebyshev.T ℂ (p : ℤ)).eval
        (((μmax : ℂ) + (μmin : ℂ) - 2 * lam - 2 * z) / ((μmax : ℂ) - (μmin : ℂ))) /
      (Chebyshev.T ℂ (p : ℤ)).eval (complexChebRatio μmin μmax lam) := by
  simp only [complexChebResidualPoly_def, eval_mul, eval_C, eval_comp, complexChebAffineMap_eval]
  ring

/-- Real-shift Chebyshev asymptotic convergence factor
$\sigma(r) = \frac{\sqrt{(\mu_{\max} - r)/(\mu_{\min} - r)} - 1}
{\sqrt{(\mu_{\max} - r)/(\mu_{\min} - r)} + 1}$. -/
noncomputable def chebConvFactor (μmin μmax r : ℝ) : ℝ :=
  (Real.sqrt ((μmax - r) / (μmin - r)) - 1) / (Real.sqrt ((μmax - r) / (μmin - r)) + 1)

theorem chebConvFactor_def (μmin μmax r : ℝ) :
    chebConvFactor μmin μmax r =
      (Real.sqrt ((μmax - r) / (μmin - r)) - 1) / (Real.sqrt ((μmax - r) / (μmin - r)) + 1) := by
  rfl

end ChebyshevObjects

/-! ### Real generalized saddle-point reformulation and block preconditioner -/

section SaddleObjects

variable {n : Type*}

/-- Real generalized saddle-point matrix
$\mathcal{S} = \begin{pmatrix} \Phi & \Psi \\ \Psi & -\Phi \end{pmatrix}$. -/
def saddleSystem (Φ Ψ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks Φ Ψ Ψ (-Φ)

theorem saddleSystem_def (Φ Ψ : Matrix n n ℝ) :
    saddleSystem Φ Ψ = Matrix.fromBlocks Φ Ψ Ψ (-Φ) := by
  rfl

/-- Block-diagonal preconditioner
$\mathcal{P}_D = \begin{pmatrix} \Phi + \Psi & 0 \\ 0 & \Phi + \Psi \end{pmatrix}$
for MINRES applied to $\mathcal{S}$. -/
def saddlePrecond (Φ Ψ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (Φ + Ψ) 0 0 (Φ + Ψ)

theorem saddlePrecond_def (Φ Ψ : Matrix n n ℝ) :
    saddlePrecond Φ Ψ = Matrix.fromBlocks (Φ + Ψ) 0 0 (Φ + Ψ) := by
  rfl

theorem isSymm_saddleSystem {Φ Ψ : Matrix n n ℝ} (hΦ : Φ.IsSymm) (hΨ : Ψ.IsSymm) :
    (saddleSystem Φ Ψ).IsSymm := by
  rw [saddleSystem_def, Matrix.IsSymm, fromBlocks_transpose, transpose_neg, hΦ.eq, hΨ.eq]

theorem isSymm_saddlePrecond {Φ Ψ : Matrix n n ℝ} (hΦ : Φ.IsSymm) (hΨ : Ψ.IsSymm) :
    (saddlePrecond Φ Ψ).IsSymm := by
  rw [saddlePrecond_def, Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_add,
    hΦ.eq, hΨ.eq]

end SaddleObjects

/-! ### 2D shifted negative Dirichlet Laplacian diffusion operator -/

section DiffusionModel

/-- 2D diffusion operator $A = I_{n_x^2} - \frac{\nu}{h^2} L =
I + \nu (\Delta_{1\mathrm{D},h} \otimes I + I \otimes \Delta_{1\mathrm{D},h})$
constructed from the canonical 1D finite-difference Dirichlet Laplacian. -/
noncomputable def diffusionMatrix2D (nx : ℕ) (ν h : ℝ) :
    Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ :=
  (1 : Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ) +
    ν • Matrix.kroneckerSum (Matrix.dirichletLaplacian1D nx h) (Matrix.dirichletLaplacian1D nx h)

theorem diffusionMatrix2D_def (nx : ℕ) (ν h : ℝ) :
    diffusionMatrix2D nx ν h =
      (1 : Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ) +
        ν • Matrix.kroneckerSum (Matrix.dirichletLaplacian1D nx h)
          (Matrix.dirichletLaplacian1D nx h) := by
  rfl

end DiffusionModel

end

end Papers.arxiv_2506_03947
