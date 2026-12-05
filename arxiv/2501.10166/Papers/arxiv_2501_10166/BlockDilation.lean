module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya Majumdar, Bojko N. Bakalov, Dror
   Baron, Yuan Liu, "Implementing Finite Impulse Response Filters on Quantum Computers",
   arXiv:2501.10166 (v1), https://arxiv.org/abs/2501.10166v1, DOI:
   https://doi.org/10.1109/ICASSP49660.2025.10887919. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Unitary Block-Encoding and Halmos Dilations

Formalizes the Halmos unitary dilation theory used in Section II.B.2
(`\label{ssec:quantum-filter}`, `FIR_on_QC.tex:297–375`) of *Implementing Finite Impulse
Response Filters on Quantum Computers* (`arXiv:2501.10166v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_10166.halmosBlockDilation`,
  `Papers.arxiv_2501_10166.halmosBlockDilation_mem_unitaryGroup`, and
  `Papers.arxiv_2501_10166.halmosBlockDilation_reindex_eq_halmosBlockUnitary`: symmetric Halmos
  block-encoding $\begin{bmatrix} A & \sqrt{I - A A^\dagger} \\ \sqrt{I - A A^\dagger} & -A
  \end{bmatrix}$, its unitarity when $A$ is Hermitian and $I - A A^\dagger \ge 0$, and its
  identification with `QuantumInformation.halmosBlockUnitary`.
- `Papers.arxiv_2501_10166.contraction_of_fromBlocks_mem_unitaryGroup`: any unitary $2 \times 2$
  block matrix $\begin{bmatrix} A & B_{12} \\ B_{21} & B_{22} \end{bmatrix}$ forces $A$ to be a
  contraction ($I - A A^\dagger \ge 0$ and $I - A^\dagger A \ge 0$).
- `Papers.arxiv_2501_10166.asymmetricHalmosDilation` and
  `Papers.arxiv_2501_10166.asymmetricHalmosDilation_mem_unitaryGroup`: asymmetric Halmos unitary
  dilation $\begin{bmatrix} A & \sqrt{I - A A^\dagger} \\ \sqrt{I - A^\dagger A} & -A^\dagger
  \end{bmatrix}$ valid for any contraction $A$ without assuming Hermiticity.
- `Papers.arxiv_2501_10166.posSemidef_one_sub_of_mulVec_norm_sq_le` and
  `Papers.arxiv_2501_10166.posSemidef_one_sub_contraction_of_mulVec_bounds`: $\ell^2$-operator
  norm contraction criteria via `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`.
- `Papers.arxiv_2501_10166.mulVec_norm_sq_le_of_row_l2_col_sparsity`: Cauchy–Schwarz $\ell^2$
  operator-norm bound from unit row $\ell^2$-norms and column sparsity.
- `Papers.arxiv_2501_10166.rescaled_contraction_of_mulVec_bounds` and
  `Papers.arxiv_2501_10166.asymmetricHalmosDilation_rescaled_mem_unitaryGroup`: uniform
  rescaling $A = \gamma^{-1} B$ ($\gamma^2 \ge K$) yields a contraction and a unitary asymmetric
  dilation.
- `Papers.arxiv_2501_10166.cascadeProduct_block` and
  `Papers.arxiv_2501_10166.asymmetricCascadeProduct_block`: block multiplication formulas
  for $(Z \otimes U_2) U_1$ (`\eqref{block-u1u2}`).
- `Papers.arxiv_2501_10166.sumEquivProdFinTwo`,
  `Papers.arxiv_2501_10166.isUnitaryBlockEncoding_asymmetricHalmosDilation`,
  `Papers.arxiv_2501_10166.isUnitaryBlockEncoding_rescaled_of_mulVec_bounds`,
  `Papers.arxiv_2501_10166.asymmetricHalmosDilation_postSelectVec`, and
  `Papers.arxiv_2501_10166.asymmetricHalmosDilation_postSelectProb`: canonical bridge
  identifying reindexed asymmetric Halmos dilations as `QuantumInformation.IsUnitaryBlockEncoding`
  instances together with their post-selected output state and success probability formulas.
- `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_of_not_contraction`: arbitrary-ancilla
  block-encoding obstruction whenever $I - B B^\dagger \not\ge 0$.
- `Papers.arxiv_2501_10166.halmosBlockDilation_nonvacuity_witness` and
  `Papers.arxiv_2501_10166.asymmetricHalmosDilation_nonvacuity_witness`: unconditional
  non-degenerate $2 \times 2$ joint-hypothesis witnesses.

## Source correspondence

- `FIR_on_QC.tex` (`arXiv:2501.10166v1`):
  - Block-encoding $U_1$ (lines 308–316): `halmosBlockDilation`,
    `halmosBlockDilation_mem_unitaryGroup`, `halmosBlockDilation_reindex_eq_halmosBlockUnitary`,
    `contraction_of_fromBlocks_mem_unitaryGroup`, `asymmetricHalmosDilation`,
    `asymmetricHalmosDilation_mem_unitaryGroup`, `sumEquivProdFinTwo`,
    `isUnitaryBlockEncoding_asymmetricHalmosDilation`,
    `asymmetricHalmosDilation_postSelectVec`, `asymmetricHalmosDilation_postSelectProb`,
    `not_isUnitaryBlockEncoding_of_not_contraction`
  - Rescaled contraction criteria (lines 298–316, 372–375):
    `posSemidef_one_sub_of_mulVec_norm_sq_le`, `posSemidef_one_sub_contraction_of_mulVec_bounds`,
    `mulVec_norm_sq_le_of_row_l2_col_sparsity`, `rescaled_contraction_of_mulVec_bounds`,
    `asymmetricHalmosDilation_rescaled_mem_unitaryGroup`,
    `isUnitaryBlockEncoding_rescaled_of_mulVec_bounds`
  - Block cascade product `\eqref{block-u1u2}` (lines 345–352): `cascadeProduct_block`,
    `asymmetricCascadeProduct_block`

## Formalization Notes

See `Papers/arxiv_2501_10166/README.md` (`## Formalization Notes`) for why the unscaled
symmetric formula `halmosBlockDilation` (`FIR_on_QC.tex:308–316`) cannot be unitary when applied
to a non-contractive or non-Hermitian matrix (`contraction_of_fromBlocks_mem_unitaryGroup`,
`not_isUnitaryBlockEncoding_of_not_contraction`).
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Symmetric Halmos unitary block-encoding (`FIR_on_QC.tex:308–316`) of a matrix
$A \in M_N(\mathbb{C})$:
$\begin{bmatrix} A & \sqrt{I - A A^\dagger} \\ \sqrt{I - A A^\dagger} & -A \end{bmatrix}$. -/
noncomputable def halmosBlockDilation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  let R := CFC.sqrt (1 - A * Aᴴ)
  Matrix.fromBlocks A R R (-A)

/-- Definitional block representation of `halmosBlockDilation`. -/
lemma halmosBlockDilation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    halmosBlockDilation A =
      Matrix.fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - A * Aᴴ)) (-A) :=
  rfl

/-- Unitarity of `halmosBlockDilation A` when $A$ is Hermitian ($A^\dagger = A$) and a contraction
($I - A A^\dagger \ge 0$). -/
theorem halmosBlockDilation_mem_unitaryGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hHerm : A.IsHermitian) (hContr : (1 - A * Aᴴ).PosSemidef) :
    halmosBlockDilation A ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
  let R := CFC.sqrt (1 - A * Aᴴ)
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg (1 - A * Aᴴ)
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
  have hR_sq : R * R = 1 - A * Aᴴ := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) hContr.nonneg
  have hcomm : Commute R A := by
    have hcomm_inner : (1 - A * Aᴴ) * A = A * (1 - A * Aᴴ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        hHerm.eq]
    have hHerm₁ : (1 - A * Aᴴ).IsHermitian := hContr.isHermitian
    have hcfc := hHerm₁.cfc_mul_eq_mul_cfc hHerm₁ hcomm_inner Real.sqrt
    have hr : cfc Real.sqrt (1 - A * Aᴴ) = R := by
      rw [show R = CFC.sqrt (1 - A * Aᴴ) from rfl, CFC.sqrt_eq_real_sqrt _ hContr.nonneg,
        cfcₙ_eq_cfc]
    simpa [Commute, SemiconjBy, hr] using hcfc
  rw [Matrix.mem_unitaryGroup_iff]
  have hD_herm : (halmosBlockDilation A)ᴴ = Matrix.fromBlocks A R R (-A) := by
    change (Matrix.fromBlocks A R R (-A))ᴴ = Matrix.fromBlocks A R R (-A)
    rw [Matrix.fromBlocks_conjTranspose, hHerm.eq, hR_herm.eq, Matrix.conjTranspose_neg, hHerm.eq]
  change halmosBlockDilation A * (halmosBlockDilation A)ᴴ = 1
  rw [hD_herm]
  change Matrix.fromBlocks A R R (-A) * Matrix.fromBlocks A R R (-A) = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hAA : A * A = A * Aᴴ := by
    nth_rewrite 2 [← hHerm.eq]
    rfl
  have h11 : A * A + R * R = 1 := by
    rw [hAA, hR_sq, add_sub_cancel]
  have h12 : A * R + R * (-A) = 0 := by
    rw [Matrix.mul_neg, hcomm.eq, add_neg_cancel]
  have h21 : R * A + (-A) * R = 0 := by
    rw [Matrix.neg_mul, ← hcomm.eq, add_neg_cancel]
  have h22 : R * R + (-A) * (-A) = 1 := by
    rw [neg_mul_neg, hAA, hR_sq, sub_add_cancel]
  rw [h11, h12, h21, h22]

/-- General contraction obstruction for unitary block-encodings: if a $2 \times 2$ block matrix
$\begin{bmatrix} A & B_{12} \\ B_{21} & B_{22} \end{bmatrix}$ is unitary, then its top-left block
$A$ must be a contraction, i.e., $I - A A^\dagger \ge 0$ and $I - A^\dagger A \ge 0$. -/
theorem contraction_of_fromBlocks_mem_unitaryGroup {N : ℕ}
    {A B₁₂ B₂₁ B₂₂ : Matrix (Fin N) (Fin N) ℂ}
    (hU : Matrix.fromBlocks A B₁₂ B₂₁ B₂₂ ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ) :
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  have hUU : Matrix.fromBlocks A B₁₂ B₂₁ B₂₂ * (Matrix.fromBlocks A B₁₂ B₂₁ B₂₂)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : (Matrix.fromBlocks A B₁₂ B₂₁ B₂₂)ᴴ * Matrix.fromBlocks A B₁₂ B₂₁ B₂₂ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    at hUU hU'U
  have h11 : A * Aᴴ + B₁₂ * B₁₂ᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun hUU (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks_apply₁₁] using h
  have h11' : Aᴴ * A + B₂₁ᴴ * B₂₁ = 1 := by
    ext i j
    have h := congrFun (congrFun hU'U (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks_apply₁₁] using h
  have hsub₁ : 1 - A * Aᴴ = B₁₂ * B₁₂ᴴ := (eq_sub_of_add_eq' h11).symm
  have hsub₂ : 1 - Aᴴ * A = B₂₁ᴴ * B₂₁ := (eq_sub_of_add_eq' h11').symm
  rw [hsub₁, hsub₂]
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose B₁₂,
    Matrix.posSemidef_conjTranspose_mul_self B₂₁⟩

/-- Asymmetric Halmos unitary dilation
$\begin{bmatrix} A & \sqrt{I - A A^\dagger} \\ \sqrt{I - A^\dagger A} & -A^\dagger \end{bmatrix}$
valid for any contraction matrix $A \in M_N(\mathbb{C})$ without requiring Hermiticity. -/
noncomputable def asymmetricHalmosDilation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  let R₁ := CFC.sqrt (1 - A * Aᴴ)
  let R₂ := CFC.sqrt (1 - Aᴴ * A)
  Matrix.fromBlocks A R₁ R₂ (-Aᴴ)

/-- Definitional block representation of `asymmetricHalmosDilation`. -/
lemma asymmetricHalmosDilation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    asymmetricHalmosDilation A =
      Matrix.fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ) :=
  rfl

/-- When $A$ is Hermitian, `halmosBlockDilation A` coincides with `asymmetricHalmosDilation A`. -/
lemma halmosBlockDilation_eq_asymmetricHalmosDilation {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hHerm : A.IsHermitian) :
    halmosBlockDilation A = asymmetricHalmosDilation A := by
  simp [halmosBlockDilation, asymmetricHalmosDilation, hHerm.eq]

/-- Unitarity of `asymmetricHalmosDilation A` for any contraction $A$ satisfying
$I - A A^\dagger \ge 0$ and $I - A^\dagger A \ge 0$ (no Hermiticity hypothesis required). -/
theorem asymmetricHalmosDilation_mem_unitaryGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hContr₁ : (1 - A * Aᴴ).PosSemidef) (hContr₂ : (1 - Aᴴ * A).PosSemidef) :
    asymmetricHalmosDilation A ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
  let R₁ := CFC.sqrt (1 - A * Aᴴ)
  let R₂ := CFC.sqrt (1 - Aᴴ * A)
  have hR₁_herm : R₁.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hR₂_herm : R₂.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hR₁_sq : R₁ * R₁ = 1 - A * Aᴴ := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) hContr₁.nonneg
  have hR₂_sq : R₂ * R₂ = 1 - Aᴴ * A := CFC.sqrt_mul_sqrt_self (1 - Aᴴ * A) hContr₂.nonneg
  have hIntertwine : R₁ * A = A * R₂ := by
    have hAB : (1 - A * Aᴴ) * A = A * (1 - Aᴴ * A) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hHerm₁ : (1 - A * Aᴴ).IsHermitian := hContr₁.isHermitian
    have hHerm₂ : (1 - Aᴴ * A).IsHermitian := hContr₂.isHermitian
    have hcfc := hHerm₁.cfc_mul_eq_mul_cfc hHerm₂ hAB Real.sqrt
    have hr1 : cfc Real.sqrt (1 - A * Aᴴ) = R₁ := by
      rw [show R₁ = CFC.sqrt (1 - A * Aᴴ) from rfl, CFC.sqrt_eq_real_sqrt _ hContr₁.nonneg,
        cfcₙ_eq_cfc]
    have hr2 : cfc Real.sqrt (1 - Aᴴ * A) = R₂ := by
      rw [show R₂ = CFC.sqrt (1 - Aᴴ * A) from rfl, CFC.sqrt_eq_real_sqrt _ hContr₂.nonneg,
        cfcₙ_eq_cfc]
    simpa [hr1, hr2] using hcfc
  have hIntertwine_adj : Aᴴ * R₁ = R₂ * Aᴴ := by
    have h := congrArg Matrix.conjTranspose hIntertwine
    simpa [Matrix.conjTranspose_mul, hR₁_herm.eq, hR₂_herm.eq] using h
  rw [Matrix.mem_unitaryGroup_iff]
  have hD_herm : (asymmetricHalmosDilation A)ᴴ = Matrix.fromBlocks Aᴴ R₂ R₁ (-A) := by
    change (Matrix.fromBlocks A R₁ R₂ (-Aᴴ))ᴴ = Matrix.fromBlocks Aᴴ R₂ R₁ (-A)
    rw [Matrix.fromBlocks_conjTranspose, hR₁_herm.eq, hR₂_herm.eq, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose]
  change asymmetricHalmosDilation A * (asymmetricHalmosDilation A)ᴴ = 1
  rw [hD_herm]
  change Matrix.fromBlocks A R₁ R₂ (-Aᴴ) * Matrix.fromBlocks Aᴴ R₂ R₁ (-A) = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have h11 : A * Aᴴ + R₁ * R₁ = 1 := by
    rw [hR₁_sq]
    abel
  have h12 : A * R₂ + R₁ * (-A) = 0 := by
    rw [Matrix.mul_neg, hIntertwine, add_neg_cancel]
  have h21 : R₂ * Aᴴ + (-Aᴴ) * R₁ = 0 := by
    rw [Matrix.neg_mul, hIntertwine_adj, add_neg_cancel]
  have h22 : R₂ * R₂ + (-Aᴴ) * (-A) = 1 := by
    rw [neg_mul_neg, hR₂_sq]
    abel
  rw [h11, h12, h21, h22]

/-- General $\ell^2$-contraction criterion: if $\|A v\|_2^2 \le \|v\|_2^2$ for all
$v \in \mathbb{C}^N$, then $I - A^\dagger A$ is positive semidefinite. -/
theorem posSemidef_one_sub_of_mulVec_norm_sq_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ j : Fin N, ‖v j‖ ^ 2) :
    (1 - Aᴴ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one).sub (Matrix.isHermitian_conjTranspose_mul_self A)) ?_
  intro v
  have hAv := hA v
  have hid : star v ⬝ᵥ ((1 - Aᴴ * A) *ᵥ v) =
      ((∑ j : Fin N, ‖v j‖ ^ 2 - ∑ i : Fin N, ‖(A.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    have hnorm : ∀ w : Fin N → ℂ,
        star w ⬝ᵥ w = ((∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, ← Complex.ofReal_pow]
    rw [hnorm v, hnorm (A.mulVec v), Complex.ofReal_sub]
  rw [hid, Complex.zero_le_real]
  exact sub_nonneg.mpr hAv

/-- General contraction criterion: if both $A$ and $A^\dagger$ satisfy the $\ell^2$-operator norm
bound $\| \cdot v\|_2^2 \le \|v\|_2^2$, then $I - A A^\dagger \ge 0$ and
$I - A^\dagger A \ge 0$. -/
theorem posSemidef_one_sub_contraction_of_mulVec_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ j : Fin N, ‖v j‖ ^ 2)
    (hA_adj : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖((Aᴴ).mulVec v) i‖ ^ 2 ≤ ∑ j : Fin N, ‖v j‖ ^ 2) :
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  refine ⟨?_, posSemidef_one_sub_of_mulVec_norm_sq_le hA⟩
  have h1 := posSemidef_one_sub_of_mulVec_norm_sq_le hA_adj
  simpa [Matrix.conjTranspose_conjTranspose] using h1

/-- Cauchy–Schwarz $\ell^2$-operator norm bound from row $\ell^2$-norm bounds and column sparsity:
if each row $i$ of $B$ is supported on $S_i$ with $\sum_{j \in S_i} \|B_{ij}\|^2 \le 1$, and
each column $j$ belongs to at most $K$ row supports $S_i$, then
$\|B v\|_2^2 \le K \|v\|_2^2$ for all $v \in \mathbb{C}^N$. -/
theorem mulVec_norm_sq_le_of_row_l2_col_sparsity {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (S : Fin N → Finset (Fin N)) (K : ℕ)
    (hsupp : ∀ i j, j ∉ S i → B i j = 0)
    (hrow : ∀ i : Fin N, ∑ j ∈ S i, ‖B i j‖ ^ 2 ≤ 1)
    (hcol : ∀ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ j ∈ S i).card ≤ K)
    (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ (K : ℝ) * ∑ j : Fin N, ‖v j‖ ^ 2 := by
  have hrow_bd : ∀ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ ∑ j ∈ S i, ‖v j‖ ^ 2 := by
    intro i
    have hsum : (B.mulVec v) i = ∑ j ∈ S i, B i j * v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (S i))]
      intro j _ hj
      simp [hsupp i j hj]
    have htri : ‖(B.mulVec v) i‖ ≤ ∑ j ∈ S i, ‖B i j‖ * ‖v j‖ := by
      rw [hsum]
      simpa [norm_mul] using norm_sum_le (S i) fun j ↦ B i j * v j
    have hsq1 : ‖(B.mulVec v) i‖ ^ 2 ≤ (∑ j ∈ S i, ‖B i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ j ∈ S i, ‖B i j‖ * ‖v j‖) ^ 2 ≤
        (∑ j ∈ S i, ‖B i j‖ ^ 2) * ∑ j ∈ S i, ‖v j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (S i) (fun j ↦ ‖B i j‖) (fun j ↦ ‖v j‖)
    have hmul : (∑ j ∈ S i, ‖B i j‖ ^ 2) * ∑ j ∈ S i, ‖v j‖ ^ 2 ≤
        ∑ j ∈ S i, ‖v j‖ ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hrow i)
    exact le_trans hsq1 (le_trans hcs hmul)
  calc
    ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2
      ≤ ∑ i : Fin N, ∑ j ∈ S i, ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_bd i
    _ = ∑ i : Fin N, ∑ j : Fin N, if j ∈ S i then ‖v j‖ ^ 2 else 0 := by
        congr 1 with i
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j : Fin N, ∑ i : Fin N, if j ∈ S i then ‖v j‖ ^ 2 else 0 := Finset.sum_comm
    _ = ∑ j : Fin N, ((Finset.univ.filter fun i : Fin N ↦ j ∈ S i).card : ℝ) * ‖v j‖ ^ 2 := by
        congr 1 with j
        simp [Finset.sum_ite]
    _ ≤ ∑ j : Fin N, (K : ℝ) * ‖v j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcol j)) (sq_nonneg _)
    _ = (K : ℝ) * ∑ j : Fin N, ‖v j‖ ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Rescaled contraction criterion: if $B$ and $B^\dagger$ satisfy
$\|B v\|_2^2 \le K \|v\|_2^2$ and $\|B^\dagger v\|_2^2 \le K \|v\|_2^2$, then for any
$\gamma > 0$ with $K \le \gamma^2$, $A = \gamma^{-1} B$ is a contraction
($I - A A^\dagger \ge 0$ and $I - A^\dagger A \ge 0$). -/
theorem rescaled_contraction_of_mulVec_bounds {N : ℕ} {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ)
    (hKγ : K ≤ γ ^ 2) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2)
    (hB_adj : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖((Bᴴ).mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2) :
    let A : Matrix (Fin N) (Fin N) ℂ := ((1 / γ : ℝ) : ℂ) • B
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  intro A
  have hscale : ∀ (M : Matrix (Fin N) (Fin N) ℂ),
      (∀ v : Fin N → ℂ,
        ∑ i : Fin N, ‖(M.mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2) →
      ∀ v : Fin N → ℂ,
        ∑ i : Fin N, ‖((((1 / γ : ℝ) : ℂ) • M).mulVec v) i‖ ^ 2 ≤
          ∑ j : Fin N, ‖v j‖ ^ 2 := by
    intro M hM v
    have hM_mul : ∀ i : Fin N,
        ((((1 / γ : ℝ) : ℂ) • M).mulVec v) i = ((1 / γ : ℝ) : ℂ) * (M.mulVec v) i := by
      intro i
      simp [Matrix.smul_mulVec]
    simp_rw [hM_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum]
    have hcoeff : (1 / γ) ^ 2 * K ≤ 1 := by
      have hsqrt_le : Real.sqrt K ≤ γ := Real.sqrt_le_iff.mpr ⟨hγ.le, hKγ⟩
      have hratio_le : Real.sqrt K / γ ≤ 1 := (div_le_one hγ).mpr hsqrt_le
      have hratio_nonneg : 0 ≤ Real.sqrt K / γ := div_nonneg (Real.sqrt_nonneg K) hγ.le
      have hsq : (Real.sqrt K / γ) ^ 2 ≤ 1 := by nlinarith
      calc
        (1 / γ) ^ 2 * K = (1 / γ) ^ 2 * Real.sqrt K ^ 2 := by rw [Real.sq_sqrt hK]
        _ = (Real.sqrt K / γ) ^ 2 := by ring
        _ ≤ 1 := hsq
    have hsum_nonneg : 0 ≤ ∑ j : Fin N, ‖v j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      (1 / γ) ^ 2 * ∑ i : Fin N, ‖(M.mulVec v) i‖ ^ 2
        ≤ (1 / γ) ^ 2 * (K * ∑ j : Fin N, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hM v) (sq_nonneg _)
      _ = ((1 / γ) ^ 2 * K) * ∑ j : Fin N, ‖v j‖ ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ 1 * ∑ j : Fin N, ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
      _ = ∑ j : Fin N, ‖v j‖ ^ 2 := one_mul _
  refine posSemidef_one_sub_contraction_of_mulVec_bounds (hscale B hB) ?_
  intro v
  have hAdj : Aᴴ = ((1 / γ : ℝ) : ℂ) • Bᴴ := by
    rw [show A = ((1 / γ : ℝ) : ℂ) • B from rfl, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  rw [hAdj]
  exact hscale Bᴴ hB_adj v

/-- Unitarity of `asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B)` whenever $B$ and
$B^\dagger$ satisfy squared $\ell^2$-operator norm bounds $\le K \le \gamma^2$ with
$\gamma > 0$. -/
theorem asymmetricHalmosDilation_rescaled_mem_unitaryGroup {N : ℕ} {K γ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ) (hKγ : K ≤ γ ^ 2) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2)
    (hB_adj : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖((Bᴴ).mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2) :
    asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B) ∈
      Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ :=
  have h := rescaled_contraction_of_mulVec_bounds hK hγ hKγ hB hB_adj
  asymmetricHalmosDilation_mem_unitaryGroup h.1 h.2

/-- Exact block multiplication (`\eqref{block-u1u2}`): for any matrices
$U_2, U_1, R \in M_n(\mathbb{C})$, multiplying
$\begin{bmatrix} U_2 & 0 \\ 0 & -U_2 \end{bmatrix}$
by $\begin{bmatrix} U_1 & R \\ R & -U_1 \end{bmatrix}$ yields
$\begin{bmatrix} U_2 U_1 & U_2 R \\ -U_2 R & U_2 U_1 \end{bmatrix}$. -/
theorem cascadeProduct_block {n : ℕ} (U₂ U₁ R : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.fromBlocks U₂ 0 0 (-U₂) * Matrix.fromBlocks U₁ R R (-U₁) =
      Matrix.fromBlocks (U₂ * U₁) (U₂ * R) (-(U₂ * R)) (U₂ * U₁) := by
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Exact asymmetric block multiplication for cascading $(Z \otimes U_2)$ with
`asymmetricHalmosDilation A`:
$\begin{bmatrix} U_2 & 0 \\ 0 & -U_2 \end{bmatrix} \cdot \mathrm{asymmetricHalmosDilation}(A) =
\begin{bmatrix} U_2 A & U_2 \sqrt{I - A A^\dagger} \\
-U_2 \sqrt{I - A^\dagger A} & U_2 A^\dagger \end{bmatrix}$. -/
theorem asymmetricCascadeProduct_block {n : ℕ} (U₂ A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.fromBlocks U₂ 0 0 (-U₂) * asymmetricHalmosDilation A =
      Matrix.fromBlocks (U₂ * A) (U₂ * CFC.sqrt (1 - A * Aᴴ))
        (-(U₂ * CFC.sqrt (1 - Aᴴ * A))) (U₂ * Aᴴ) := by
  rw [asymmetricHalmosDilation_def, Matrix.fromBlocks_multiply]
  simp

/-- Canonical equivalence between `α ⊕ α` and `Fin 2 × α`, sending `Sum.inl a ↦ (0, a)` and
`Sum.inr a ↦ (1, a)`. -/
def sumEquivProdFinTwo (α : Type*) : α ⊕ α ≃ Fin 2 × α where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  invFun
    | (⟨0, _⟩, a) => Sum.inl a
    | (⟨1, _⟩, a) => Sum.inr a
    | (⟨_ + 2, h⟩, _) => absurd h (by omega)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  right_inv
    | (⟨0, _⟩, _) => rfl
    | (⟨1, _⟩, _) => rfl
    | (⟨_ + 2, h⟩, _) => absurd h (by omega)

/-- Evaluation of `sumEquivProdFinTwo` on `Sum.inl`. -/
@[simp] lemma sumEquivProdFinTwo_inl (α : Type*) (a : α) :
    sumEquivProdFinTwo α (Sum.inl a) = (0, a) := rfl

/-- Evaluation of `sumEquivProdFinTwo` on `Sum.inr`. -/
@[simp] lemma sumEquivProdFinTwo_inr (α : Type*) (a : α) :
    sumEquivProdFinTwo α (Sum.inr a) = (1, a) := rfl

/-- Inverse evaluation of `sumEquivProdFinTwo` on ancilla index `0`. -/
@[simp] lemma sumEquivProdFinTwo_symm_zero (α : Type*) (a : α) :
    (sumEquivProdFinTwo α).symm (0, a) = Sum.inl a := rfl

/-- Inverse evaluation of `sumEquivProdFinTwo` on ancilla index `1`. -/
@[simp] lemma sumEquivProdFinTwo_symm_one (α : Type*) (a : α) :
    (sumEquivProdFinTwo α).symm (1, a) = Sum.inr a := rfl

private lemma reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    U.reindex e e ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have hij := congrFun (congrFun hU (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e.symm.injective.eq_iff] at hij ⊢
  rw [e.symm.sum_comp (fun k ↦ U (e.symm i) k * star (U (e.symm j) k))]
  exact hij

private lemma topLeftBlock_zero_reindex_fromBlocks {N : ℕ}
    (A B₁₂ B₂₁ B₂₂ : Matrix (Fin N) (Fin N) ℂ) :
    QuantumInformation.topLeftBlock (0 : Fin 2)
        ((Matrix.fromBlocks A B₁₂ B₂₁ B₂₂).reindex (sumEquivProdFinTwo (Fin N))
          (sumEquivProdFinTwo (Fin N))) = A := by
  ext i j
  simp [QuantumInformation.topLeftBlock_apply, Matrix.reindex_apply]

/-- Reindexing the symmetric Halmos dilation `halmosBlockDilation A` along
`sumEquivProdFinTwo` coincides with `QuantumInformation.halmosBlockUnitary A` whenever $A$ is
Hermitian and $I - A A^\dagger \ge 0$. -/
theorem halmosBlockDilation_reindex_eq_halmosBlockUnitary {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hHerm : A.IsHermitian) (hContr : (1 - A * Aᴴ).PosSemidef) :
    (halmosBlockDilation A).reindex (sumEquivProdFinTwo (Fin N)) (sumEquivProdFinTwo (Fin N)) =
      QuantumInformation.halmosBlockUnitary A := by
  have hnorm : ‖A‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hdot : 0 ≤ star v.ofLp ⬝ᵥ ((1 - A * Aᴴ) *ᵥ v.ofLp) :=
      hContr.dotProduct_mulVec_nonneg v.ofLp
    have hid : star v.ofLp ⬝ᵥ ((1 - A * Aᴴ) *ᵥ v.ofLp) =
        ((‖v‖ ^ 2 - ‖A.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      nth_rewrite 1 [← hHerm.eq]
      rw [Matrix.vecMul_conjTranspose, star_star, hHerm.eq]
      have hnorm_eq : ∀ w : Fin N → ℂ,
          star w ⬝ᵥ w = ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, ← Complex.ofReal_pow]
      rw [hnorm_eq v.ofLp, hnorm_eq (A *ᵥ v.ofLp), Complex.ofReal_sub]
      rfl
    rw [hid, Complex.zero_le_real] at hdot
    exact sub_nonneg.mp hdot
  let S : Matrix (Fin N) (Fin N) ℂ := cfc (fun x : ℝ ↦ Real.sqrt (max 0 (1 - x ^ 2))) A
  have hS_nonneg : 0 ≤ S := cfc_nonneg fun x _ ↦ Real.sqrt_nonneg _
  have hsq : A ^ 2 + S ^ 2 = 1 := QuantumInformation.sq_add_sq_cfc_sqrt_one_sub_sq hHerm hnorm
  have hS_sq : S * S = 1 - A * Aᴴ := by
    rw [← pow_two, eq_sub_of_add_eq' hsq, pow_two, hHerm.eq]
  have hR_eq : CFC.sqrt (1 - A * Aᴴ) = S :=
    (CFC.sqrt_eq_iff (1 - A * Aᴴ) S hContr.nonneg hS_nonneg).mpr hS_sq
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [halmosBlockDilation_def, hR_eq, Matrix.reindex_apply]
  fin_cases a <;> fin_cases b <;> rfl

/-- Reindexing the asymmetric Halmos dilation of $\gamma^{-1} B$ along `sumEquivProdFinTwo`
produces a $(\gamma, 0)$-unitary block encoding of $B$ in the sense of
`QuantumInformation.IsUnitaryBlockEncoding`. -/
theorem isUnitaryBlockEncoding_asymmetricHalmosDilation {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hContr₁ : (1 - (((1 / γ : ℝ) : ℂ) • B) * (((1 / γ : ℝ) : ℂ) • B)ᴴ).PosSemidef)
    (hContr₂ : (1 - (((1 / γ : ℝ) : ℂ) • B)ᴴ * (((1 / γ : ℝ) : ℂ) • B)).PosSemidef) :
    QuantumInformation.IsUnitaryBlockEncoding
      ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B)).reindex (sumEquivProdFinTwo (Fin N))
        (sumEquivProdFinTwo (Fin N)))
      (0 : Fin 2) B γ := by
  refine ⟨hγ,
    reindex_mem_unitaryGroup (sumEquivProdFinTwo (Fin N))
      (asymmetricHalmosDilation_mem_unitaryGroup hContr₁ hContr₂), ?_⟩
  rw [asymmetricHalmosDilation_def, topLeftBlock_zero_reindex_fromBlocks, one_div]

/-- Any matrix $B$ whose forward and adjoint $\ell^2$ operator norms are bounded by $\sqrt{K}$
admits a $(\gamma, 0)$-unitary block encoding via the reindexed asymmetric Halmos dilation for
every $\gamma > 0$ with $K \le \gamma^2$. -/
theorem isUnitaryBlockEncoding_rescaled_of_mulVec_bounds {N : ℕ} {K γ : ℝ} (hK : 0 ≤ K)
    (hγ : 0 < γ) (hKγ : K ≤ γ ^ 2) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖(B.mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2)
    (hB_adj : ∀ v : Fin N → ℂ,
      ∑ i : Fin N, ‖((Bᴴ).mulVec v) i‖ ^ 2 ≤ K * ∑ j : Fin N, ‖v j‖ ^ 2) :
    QuantumInformation.IsUnitaryBlockEncoding
      ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B)).reindex (sumEquivProdFinTwo (Fin N))
        (sumEquivProdFinTwo (Fin N)))
      (0 : Fin 2) B γ :=
  have h := rescaled_contraction_of_mulVec_bounds hK hγ hKγ hB hB_adj
  isUnitaryBlockEncoding_asymmetricHalmosDilation hγ h.1 h.2

/-- Post-selected output state vector for the reindexed asymmetric Halmos dilation of
$\gamma^{-1} B$ on ancilla outcome `0 : Fin 2`:
`postSelectVec U 0 b = ((γ⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanLin B b`. -/
theorem asymmetricHalmosDilation_postSelectVec {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hContr₁ : (1 - (((1 / γ : ℝ) : ℂ) • B) * (((1 / γ : ℝ) : ℂ) • B)ᴴ).PosSemidef)
    (hContr₂ : (1 - (((1 / γ : ℝ) : ℂ) • B)ᴴ * (((1 / γ : ℝ) : ℂ) • B)).PosSemidef)
    (b : EuclideanSpace ℂ (Fin N)) :
    QuantumInformation.postSelectVec
        ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B)).reindex (sumEquivProdFinTwo (Fin N))
          (sumEquivProdFinTwo (Fin N)))
        (0 : Fin 2) b =
      ((γ⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanLin B b :=
  (isUnitaryBlockEncoding_asymmetricHalmosDilation hγ hContr₁ hContr₂).postSelectVec_eq b

/-- Post-selection success probability for the reindexed asymmetric Halmos dilation of
$\gamma^{-1} B$ on ancilla outcome `0 : Fin 2`:
`postSelectProb U 0 b = γ⁻¹ ^ 2 * ‖Matrix.toEuclideanLin B b‖ ^ 2`. -/
theorem asymmetricHalmosDilation_postSelectProb {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hContr₁ : (1 - (((1 / γ : ℝ) : ℂ) • B) * (((1 / γ : ℝ) : ℂ) • B)ᴴ).PosSemidef)
    (hContr₂ : (1 - (((1 / γ : ℝ) : ℂ) • B)ᴴ * (((1 / γ : ℝ) : ℂ) • B)).PosSemidef)
    (b : EuclideanSpace ℂ (Fin N)) :
    QuantumInformation.postSelectProb
        ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • B)).reindex (sumEquivProdFinTwo (Fin N))
          (sumEquivProdFinTwo (Fin N)))
        (0 : Fin 2) b =
      γ⁻¹ ^ 2 * ‖Matrix.toEuclideanLin B b‖ ^ 2 := by
  rw [(isUnitaryBlockEncoding_asymmetricHalmosDilation hγ hContr₁ hContr₂).postSelectProb_eq_div_sq
    b, div_eq_inv_mul, inv_pow]

/-- Arbitrary-ancilla block-encoding obstruction: if $I - B B^\dagger$ is not positive
semidefinite, then no unitary matrix $U$ over any finite ancilla register $\iota$ can form a
$(1, a_0)$-unitary block encoding of $B$. -/
theorem not_isUnitaryBlockEncoding_of_not_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (anc0 : ι) {B : Matrix (Fin N) (Fin N) ℂ}
    (hNotContr : ¬ (1 - B * Bᴴ).PosSemidef) (U : Matrix (ι × Fin N) (ι × Fin N) ℂ) :
    ¬ QuantumInformation.IsUnitaryBlockEncoding U anc0 B 1 := by
  intro hU
  apply hNotContr
  have hU_adj : Uᴴ ∈ Matrix.unitaryGroup (ι × Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, ← Matrix.star_eq_conjTranspose, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup
  have htop : QuantumInformation.topLeftBlock anc0 Uᴴ = Bᴴ := by
    rw [QuantumInformation.topLeftBlock_conjTranspose, hU.topLeftBlock_eq, inv_one,
      Complex.ofReal_one, one_smul]
  have hnorm : ‖Bᴴ‖ ≤ 1 := htop ▸ QuantumInformation.l2_opNorm_topLeftBlock_le_one hU_adj anc0
  have hpos : (1 - (Bᴴ)ᴴ * Bᴴ).PosSemidef := by
    refine posSemidef_one_sub_of_mulVec_norm_sq_le fun v ↦ ?_
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
    have hmul : ‖(Bᴴ).toEuclideanLin x‖ ≤ ‖Bᴴ‖ * ‖x‖ := by
      simpa [Matrix.toLpLin_apply] using (Bᴴ).l2_opNorm_mulVec x
    have hsq : ‖(Bᴴ).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (hmul.trans (mul_le_of_le_one_left (norm_nonneg x) hnorm)) 2
    simpa [EuclideanSpace.norm_sq_eq, x, Matrix.toLpLin_apply] using hsq
  simpa [Matrix.conjTranspose_conjTranspose] using hpos

/-- Unconditional non-degenerate joint-hypothesis witness for
`halmosBlockDilation_mem_unitaryGroup`: the nonzero $2 \times 2$ real-symmetric off-diagonal
matrix $\begin{bmatrix} 0 & 1/2 \\ 1/2 & 0 \end{bmatrix}$ is Hermitian, satisfies
$I - A A^\dagger \ge 0$, and yields a unitary symmetric Halmos dilation. -/
theorem halmosBlockDilation_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (1 / 2 : ℂ)], ![(1 / 2 : ℂ), 0]]
    A ≠ 0 ∧ A.IsHermitian ∧ (1 - A * Aᴴ).PosSemidef ∧
      halmosBlockDilation A ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  intro A
  have hne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hHerm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hContr : (1 - A * Aᴴ).PosSemidef := by
    have hbound : ∀ v : Fin 2 → ℂ,
        ∑ i : Fin 2, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖v j‖ ^ 2 := by
      intro v
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero, norm_mul, hhalf]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    simpa [hHerm.eq] using posSemidef_one_sub_of_mulVec_norm_sq_le hbound
  exact ⟨hne, hHerm, hContr, halmosBlockDilation_mem_unitaryGroup hHerm hContr⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`asymmetricHalmosDilation_mem_unitaryGroup` and `isUnitaryBlockEncoding_asymmetricHalmosDilation`:
the nonzero $2 \times 2$ Jordan block $\begin{bmatrix} 0 & 1/2 \\ 0 & 0 \end{bmatrix}$ is not
Hermitian, satisfies both $I - A A^\dagger \ge 0$ and $I - A^\dagger A \ge 0$, yields a unitary
asymmetric Halmos dilation, and gives a $(2, 0)$-unitary block encoding of $2 A$. -/
theorem asymmetricHalmosDilation_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (1 / 2 : ℂ)], ![0, 0]]
    ¬ A.IsHermitian ∧ A ≠ 0 ∧ (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef ∧
      asymmetricHalmosDilation A ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
      QuantumInformation.IsUnitaryBlockEncoding
        ((asymmetricHalmosDilation A).reindex (sumEquivProdFinTwo (Fin 2))
          (sumEquivProdFinTwo (Fin 2)))
        (0 : Fin 2) ((2 : ℂ) • A) 2 := by
  intro A
  have hNotHerm : ¬ A.IsHermitian := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hA_bd : ∀ v : Fin 2 → ℂ,
      ∑ i : Fin 2, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖v j‖ ^ 2 := by
    intro v
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_mul, hhalf]
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have hA_adj_bd : ∀ v : Fin 2 → ℂ,
      ∑ i : Fin 2, ‖((Aᴴ).mulVec v) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖v j‖ ^ 2 := by
    intro v
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, zero_mul,
      zero_add, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_mul, norm_star, hhalf]
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  obtain ⟨hContr₁, hContr₂⟩ := posSemidef_one_sub_contraction_of_mulVec_bounds hA_bd hA_adj_bd
  have hScale : ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • A) = A := by rw [smul_smul]; norm_num
  have hBE := isUnitaryBlockEncoding_asymmetricHalmosDilation (B := (2 : ℂ) • A)
    (by norm_num : (0 : ℝ) < 2)
  rw [hScale] at hBE
  exact ⟨hNotHerm, hne, hContr₁, hContr₂,
    asymmetricHalmosDilation_mem_unitaryGroup hContr₁ hContr₂, hBE hContr₁ hContr₂⟩

end Papers.arxiv_2501_10166
