module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.Defs

/-!
# Domination Implies (SVG) and (FI) (Section 3)

This module formalizes Section 3 (`\label{s:dominationsImplies}`) of
`main.tex` (`arXiv:2501.15940`), proving that every bounded
$\mathrm{M}(2, \mathbb{C})$-sequence admitting a dominated splitting satisfies both (SVG) and
strong (FI), with uniform quantitative parameters depending only on the domination data:

1. **Conjugation singular-value equivalence** (L553–568): bounds on $\sigma_1(D_1 A D_2)$ and
   $\sigma_2(D_1 A D_2)$ under two-sided singular-value bounds on $D_1, D_2$, plus explicit
   singular-value formulas for complex diagonal matrices.
2. **Diagonalization from dominated splitting** (L421–455): choosing unit representatives
   $u(j) \in E^u(j)$ and $s(j) \in E^s(j)$ to form $D(j) = (u(j), s(j))$ and diagonal sequence
   $\Lambda(j) = \mathrm{diag}(\lambda_j^+, \lambda_j^-)$ with $B(j) D(j) = D(j+1) \Lambda(j)$,
   proving uniform bounds on $D(j)^{\pm 1}$ (`\eqref{eq:boundedD}`), uniform boundedness of
   $\Lambda$, the uniform lower bound $\inf_j \lvert\lambda_j^+\rvert > 0$
   (`\eqref{eq:lambdaPlusBoundedBelow}`), and condition `(d)'` (`\eqref{eq:equiv_c4}`).
3. **Exponential domination gap** (`\label{l:DominationImpliesWSVG}`, `\eqref{eq:exp_gap}`):
   $\|B_n(j) u\| > c \mu^n \|B_n(j) s\|$ and $\sigma_1(B_n(j)) > c \mu^n \sigma_2(B_n(j))$.
4. **Diagonal (SVG), strong (FI), and transfer to $B$** (L499–571): establishing
   `\eqref{eq:norm=lamba+}`, (SVG) and strong (FI) for $\Lambda$, and transferring them to $B$ via
   $B_n(j) = D(j + n) \Lambda_n(j) D(j)^{-1}$ with parameters $(C, \mu, \varepsilon)$ depending
   solely on the uniform domination constants $(M, \delta, N, \lambda, c_0)$.

## Main declarations

* `Papers.«arxiv-2501.15940».sigma1_mul_mul_bounds`,
  `Papers.«arxiv-2501.15940».sigma2_mul_mul_bounds`,
  `Papers.«arxiv-2501.15940».sigma1_diagonal`,
  `Papers.«arxiv-2501.15940».sigma2_diagonal`.
* `Papers.«arxiv-2501.15940».diagMat`, `Papers.«arxiv-2501.15940».lamPlus`,
  `Papers.«arxiv-2501.15940».lamMinus`, `Papers.«arxiv-2501.15940».diagSeq`,
  `Papers.«arxiv-2501.15940».lamPlus_bounded_below`,
  `Papers.«arxiv-2501.15940».norm_seqProd_pos_of_dominatedSplitting`.
* `Papers.«arxiv-2501.15940».domination_implies_wsvg` (`\label{l:DominationImpliesWSVG}`).
* `Papers.«arxiv-2501.15940».diag_hasSVG`, `Papers.«arxiv-2501.15940».diag_hasStrongFI`,
  `Papers.«arxiv-2501.15940».hasSVGAndFI_of_dominatedSplitting_uniform`,
  `Papers.«arxiv-2501.15940».hasStrongFI_of_dominatedSplitting`,
  `Papers.«arxiv-2501.15940».hasSVGAndFI_of_dominatedSplitting`.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 3):
* `\eqref{eq:equiv_c4}` (condition `(d)'`): `norm_seqProd_pos_of_dominatedSplitting`.
* `\eqref{eq:boundedD}`–`\eqref{eq:lambdaPlusBoundedBelow}`: `norm_det_diagMat`,
  `norm_diagMat_le_two`, `sigma2_diagMat_ge`, `norm_diagMat_inv_le`, `sigma2_diagMat_inv_ge`,
  `mul_diagMat_eq`, `diagSeq_eq_conj`, `seqProd_mul_diagMat`, `lamPlus_bounded_below`.
* Lemma `\label{l:DominationImpliesWSVG}` & `\eqref{eq:exp_gap}`: `domination_implies_wsvg`.
* Diagonal (SVG) & (FI) (L499–548): `exists_sigma1_diagSeq_eq_prod_lamPlus`, `diag_hasSVG`,
  `diag_hasStrongFI`.
* Conjugation transfer (L550–571): `sigma1_mul_mul_bounds`, `sigma2_mul_mul_bounds`,
  `hasSVGAndFI_of_dominatedSplitting_uniform`, `hasSVGAndFI_of_dominatedSplitting`.

-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Conjugation singular-value equivalence and diagonal singular values -/

section ConjugationAndDiagonal

/-- Two-sided singular-value equivalence for `sigma1` under multiplication by well-conditioned
matrices $D_1, D_2$ (Section 3, L553–557). -/
theorem sigma1_mul_mul_bounds {D₁ D₂ : Mat2ℂ} {c C : ℝ} (hc : 0 ≤ c)
    (hc₁ : c ≤ sigma2 D₁) (hc₂ : c ≤ sigma2 D₂)
    (hC₁ : sigma1 D₁ ≤ C) (hC₂ : sigma1 D₂ ≤ C) (A : Mat2ℂ) :
    c ^ 2 * sigma1 A ≤ sigma1 (D₁ * A * D₂) ∧ sigma1 (D₁ * A * D₂) ≤ C ^ 2 * sigma1 A := by
  have hC : 0 ≤ C := (sigma1_nonneg D₁).trans hC₁
  constructor
  · have h1 : sigma2 D₁ * sigma1 A ≤ sigma1 (D₁ * A) := sigma2_mul_sigma1_le_sigma1_mul D₁ A
    have h2 : sigma1 (D₁ * A) * sigma2 D₂ ≤ sigma1 (D₁ * A * D₂) :=
      sigma1_mul_sigma2_le_sigma1_mul (D₁ * A) D₂
    have h3 : c * sigma1 A ≤ sigma2 D₁ * sigma1 A :=
      mul_le_mul_of_nonneg_right hc₁ (sigma1_nonneg A)
    have h4 : (c * sigma1 A) * c ≤ sigma1 (D₁ * A) * sigma2 D₂ :=
      mul_le_mul (h3.trans h1) hc₂ hc (sigma1_nonneg _)
    calc c ^ 2 * sigma1 A = (c * sigma1 A) * c := by ring
      _ ≤ sigma1 (D₁ * A) * sigma2 D₂ := h4
      _ ≤ sigma1 (D₁ * A * D₂) := h2
  · have h1 : sigma1 (D₁ * A * D₂) ≤ sigma1 (D₁ * A) * sigma1 D₂ := sigma1_mul_le (D₁ * A) D₂
    have h2 : sigma1 (D₁ * A) ≤ sigma1 D₁ * sigma1 A := sigma1_mul_le D₁ A
    have h3 : sigma1 D₁ * sigma1 A ≤ C * sigma1 A :=
      mul_le_mul_of_nonneg_right hC₁ (sigma1_nonneg A)
    have h4 : sigma1 (D₁ * A) * sigma1 D₂ ≤ (C * sigma1 A) * C :=
      mul_le_mul (h2.trans h3) hC₂ (sigma1_nonneg D₂) (mul_nonneg hC (sigma1_nonneg A))
    calc sigma1 (D₁ * A * D₂) ≤ sigma1 (D₁ * A) * sigma1 D₂ := h1
      _ ≤ (C * sigma1 A) * C := h4
      _ = C ^ 2 * sigma1 A := by ring

/-- Two-sided singular-value equivalence for `sigma2` under multiplication by well-conditioned
matrices $D_1, D_2$ (Section 3, L553–557). -/
theorem sigma2_mul_mul_bounds {D₁ D₂ : Mat2ℂ} {c C : ℝ} (hc : 0 ≤ c)
    (hc₁ : c ≤ sigma2 D₁) (hc₂ : c ≤ sigma2 D₂)
    (hC₁ : sigma1 D₁ ≤ C) (hC₂ : sigma1 D₂ ≤ C) (A : Mat2ℂ) :
    c ^ 2 * sigma2 A ≤ sigma2 (D₁ * A * D₂) ∧ sigma2 (D₁ * A * D₂) ≤ C ^ 2 * sigma2 A := by
  have hC : 0 ≤ C := (sigma1_nonneg D₁).trans hC₁
  constructor
  · have h1 : sigma2 D₁ * sigma2 A ≤ sigma2 (D₁ * A) := sigma2_mul_sigma2_le_sigma2_mul D₁ A
    have h2 : sigma2 (D₁ * A) * sigma2 D₂ ≤ sigma2 (D₁ * A * D₂) :=
      sigma2_mul_sigma2_le_sigma2_mul (D₁ * A) D₂
    have h3 : c * sigma2 A ≤ sigma2 D₁ * sigma2 A :=
      mul_le_mul_of_nonneg_right hc₁ (sigma2_nonneg A)
    have h4 : (c * sigma2 A) * c ≤ sigma2 (D₁ * A) * sigma2 D₂ :=
      mul_le_mul (h3.trans h1) hc₂ hc (sigma2_nonneg _)
    calc c ^ 2 * sigma2 A = (c * sigma2 A) * c := by ring
      _ ≤ sigma2 (D₁ * A) * sigma2 D₂ := h4
      _ ≤ sigma2 (D₁ * A * D₂) := h2
  · have h1 : sigma2 (D₁ * A * D₂) ≤ sigma2 (D₁ * A) * sigma1 D₂ := sigma2_mul_le_right (D₁ * A) D₂
    have h2 : sigma2 (D₁ * A) ≤ sigma1 D₁ * sigma2 A := sigma2_mul_le_left D₁ A
    have h3 : sigma1 D₁ * sigma2 A ≤ C * sigma2 A :=
      mul_le_mul_of_nonneg_right hC₁ (sigma2_nonneg A)
    have h4 : sigma2 (D₁ * A) * sigma1 D₂ ≤ (C * sigma2 A) * C :=
      mul_le_mul (h2.trans h3) hC₂ (sigma1_nonneg D₂) (mul_nonneg hC (sigma2_nonneg A))
    calc sigma2 (D₁ * A * D₂) ≤ sigma2 (D₁ * A) * sigma1 D₂ := h1
      _ ≤ (C * sigma2 A) * C := h4
      _ = C ^ 2 * sigma2 A := by ring

/-- First singular value of an arbitrary complex $2 \times 2$ diagonal matrix is
$\max\{\lvert z\rvert, \lvert w\rvert\}$. -/
theorem sigma1_diagonal (z w : ℂ) : sigma1 (Matrix.diagonal ![z, w]) = max ‖z‖ ‖w‖ := by
  rw [sigma1_def, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i : Fin 2 ↦ ‖(![z, w] : Fin 2 → ℂ) i‖₊) =
      max ‖z‖₊ ‖w‖₊ := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm]

/-- Second singular value of an arbitrary complex $2 \times 2$ diagonal matrix is
$\min\{\lvert z\rvert, \lvert w\rvert\}$. -/
theorem sigma2_diagonal (z w : ℂ) : sigma2 (Matrix.diagonal ![z, w]) = min ‖z‖ ‖w‖ := by
  rw [sigma2_def, ← sigma1_def, sigma1_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul]
  by_cases h : max ‖z‖ ‖w‖ = 0
  · have hz : ‖z‖ = 0 := le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg z)
    have hw : ‖w‖ = 0 := le_antisymm ((le_max_right _ _).trans_eq h) (norm_nonneg w)
    simp [hz, hw]
  · rw [div_eq_iff h, min_mul_max]

/-- Right-multiplying `colMat u v` by `Matrix.diagonal ![a, b]` scales the two columns. -/
theorem colMat_mul_diagonal (u v : EuclideanSpace ℂ (Fin 2)) (a b : ℂ) :
    colMat u v * Matrix.diagonal ![a, b] = colMat (a • u) (b • v) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_diagonal, mul_comm]

/-- Any two unit vectors in the same projective line `lineSubmodule p` have the same image norm
under any $2 \times 2$ matrix $A$. -/
theorem norm_toEuclideanLin_eq_of_unit_mem {p : CP1} {u₁ u₂ : EuclideanSpace ℂ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hm₁ : u₁ ∈ lineSubmodule p)
    (hu₂ : ‖u₂‖ = 1) (hm₂ : u₂ ∈ lineSubmodule p) (A : Mat2ℂ) :
    ‖A.toEuclideanLin u₁‖ = ‖A.toEuclideanLin u₂‖ := by
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂
  have hp : lineSubmodule p = ℂ ∙ u₂ := by
    rw [← (ne_zero_mem_lineSubmodule_iff hu₂_ne p).1 hm₂, lineSubmodule_ofNeZero hu₂_ne]
  rw [hp, Submodule.mem_span_singleton] at hm₁
  rcases hm₁ with ⟨α, hα⟩
  have hα_norm : ‖α‖ = 1 := by
    have := congrArg norm hα
    rw [norm_smul, hu₂, mul_one, hu₁] at this
    exact this
  rw [← hα, map_smul, norm_smul, hα_norm, one_mul]

/-- Any vector in `lineSubmodule p` equals its Hermitian projection onto any unit representative
`e ∈ lineSubmodule p`. -/
private theorem eq_inner_smul_of_mem_lineSubmodule {p : CP1} {e v : EuclideanSpace ℂ (Fin 2)}
    (he : ‖e‖ = 1) (he_mem : e ∈ lineSubmodule p) (hv_mem : v ∈ lineSubmodule p) :
    inner ℂ e v • e = v := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hp : lineSubmodule p = ℂ ∙ e := by
    rw [← (ne_zero_mem_lineSubmodule_iff he_ne p).1 he_mem, lineSubmodule_ofNeZero he_ne]
  rw [hp, Submodule.mem_span_singleton] at hv_mem
  rcases hv_mem with ⟨c, rfl⟩
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

end ConjugationAndDiagonal

/-! ### 2. Diagonalization from dominated splitting -/

section Diagonalization

/-- Chosen unit representative vector $\vec{u}(j) \in E^u(j)$ for each $j \in \mathbb{Z}$. -/
def diagUnitU (Eu : ℤ → CP1) (j : ℤ) : EuclideanSpace ℂ (Fin 2) :=
  (exists_unitVec_mem_lineSubmodule (Eu j)).choose

/-- Chosen unit representative vector $\vec{s}(j) \in E^s(j)$ for each $j \in \mathbb{Z}$. -/
def diagUnitS (Es : ℤ → CP1) (j : ℤ) : EuclideanSpace ℂ (Fin 2) :=
  (exists_unitVec_mem_lineSubmodule (Es j)).choose

/-- `diagUnitU Eu j` is a unit vector. -/
theorem norm_diagUnitU (Eu : ℤ → CP1) (j : ℤ) : ‖diagUnitU Eu j‖ = 1 :=
  (exists_unitVec_mem_lineSubmodule (Eu j)).choose_spec.1

/-- `diagUnitU Eu j` belongs to `lineSubmodule (Eu j)`. -/
theorem diagUnitU_mem (Eu : ℤ → CP1) (j : ℤ) : diagUnitU Eu j ∈ lineSubmodule (Eu j) :=
  (exists_unitVec_mem_lineSubmodule (Eu j)).choose_spec.2

/-- `diagUnitS Es j` is a unit vector. -/
theorem norm_diagUnitS (Es : ℤ → CP1) (j : ℤ) : ‖diagUnitS Es j‖ = 1 :=
  (exists_unitVec_mem_lineSubmodule (Es j)).choose_spec.1

/-- `diagUnitS Es j` belongs to `lineSubmodule (Es j)`. -/
theorem diagUnitS_mem (Es : ℤ → CP1) (j : ℤ) : diagUnitS Es j ∈ lineSubmodule (Es j) :=
  (exists_unitVec_mem_lineSubmodule (Es j)).choose_spec.2

/-- Diagonalizing change-of-basis matrix $D(j) = (\vec{u}(j), \vec{s}(j))$ (Section 3, L422). -/
def diagMat (Eu Es : ℤ → CP1) (j : ℤ) : Mat2ℂ :=
  colMat (diagUnitU Eu j) (diagUnitS Es j)

/-- Unfolding identity for `diagMat`. -/
theorem diagMat_def (Eu Es : ℤ → CP1) (j : ℤ) :
    diagMat Eu Es j = colMat (diagUnitU Eu j) (diagUnitS Es j) := by rfl

/-- Unstable diagonal eigenvalue $\lambda_j^+$ defined by
$B(j) \vec{u}(j) = \lambda_j^+ \vec{u}(j + 1)$ (Section 3, L431). -/
def lamPlus (B : ℤ → Mat2ℂ) (Eu : ℤ → CP1) (j : ℤ) : ℂ :=
  inner ℂ (diagUnitU Eu (j + 1)) ((B j).toEuclideanLin (diagUnitU Eu j))

/-- Unfolding identity for `lamPlus`. -/
theorem lamPlus_def (B : ℤ → Mat2ℂ) (Eu : ℤ → CP1) (j : ℤ) :
    lamPlus B Eu j = inner ℂ (diagUnitU Eu (j + 1)) ((B j).toEuclideanLin (diagUnitU Eu j)) := by
  rfl

/-- Stable diagonal eigenvalue $\lambda_j^-$ defined by
$B(j) \vec{s}(j) = \lambda_j^- \vec{s}(j + 1)$ (Section 3, L431). -/
def lamMinus (B : ℤ → Mat2ℂ) (Es : ℤ → CP1) (j : ℤ) : ℂ :=
  inner ℂ (diagUnitS Es (j + 1)) ((B j).toEuclideanLin (diagUnitS Es j))

/-- Unfolding identity for `lamMinus`. -/
theorem lamMinus_def (B : ℤ → Mat2ℂ) (Es : ℤ → CP1) (j : ℤ) :
    lamMinus B Es j = inner ℂ (diagUnitS Es (j + 1)) ((B j).toEuclideanLin (diagUnitS Es j)) := by
  rfl

/-- Diagonalized matrix sequence $\Lambda(j) = \mathrm{diag}(\lambda_j^+, \lambda_j^-)$
(`\eqref{eq:diagonalized}`). -/
def diagSeq (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (j : ℤ) : Mat2ℂ :=
  Matrix.diagonal ![lamPlus B Eu j, lamMinus B Es j]

/-- Unfolding identity for `diagSeq`. -/
theorem diagSeq_def (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (j : ℤ) :
    diagSeq B Eu Es j = Matrix.diagonal ![lamPlus B Eu j, lamMinus B Es j] := by rfl

/-- Under $B$-invariance of $E^u$, $B(j) \vec{u}(j) = \lambda_j^+ \vec{u}(j + 1)$. -/
theorem toEuclideanLin_diagUnitU {B : ℤ → Mat2ℂ} {Eu : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (j : ℤ) :
    (B j).toEuclideanLin (diagUnitU Eu j) = lamPlus B Eu j • diagUnitU Eu (j + 1) := by
  have hmem : (B j).toEuclideanLin (diagUnitU Eu j) ∈ lineSubmodule (Eu (j + 1)) :=
    (lineInvariant_iff_forall_unit.1 ((isBInvariant_def B Eu).1 hEu j)) (diagUnitU Eu j)
      (norm_diagUnitU Eu j) (diagUnitU_mem Eu j)
  exact (eq_inner_smul_of_mem_lineSubmodule (norm_diagUnitU Eu (j + 1))
    (diagUnitU_mem Eu (j + 1)) hmem).symm

/-- Under $B$-invariance of $E^s$, $B(j) \vec{s}(j) = \lambda_j^- \vec{s}(j + 1)$. -/
theorem toEuclideanLin_diagUnitS {B : ℤ → Mat2ℂ} {Es : ℤ → CP1}
    (hEs : IsBInvariant B Es) (j : ℤ) :
    (B j).toEuclideanLin (diagUnitS Es j) = lamMinus B Es j • diagUnitS Es (j + 1) := by
  have hmem : (B j).toEuclideanLin (diagUnitS Es j) ∈ lineSubmodule (Es (j + 1)) :=
    (lineInvariant_iff_forall_unit.1 ((isBInvariant_def B Es).1 hEs j)) (diagUnitS Es j)
      (norm_diagUnitS Es j) (diagUnitS_mem Es j)
  exact (eq_inner_smul_of_mem_lineSubmodule (norm_diagUnitS Es (j + 1))
    (diagUnitS_mem Es (j + 1)) hmem).symm

/-- Determinant modulus of $D(j)$ equals $d(E^u(j), E^s(j)) / 2$ (`\eqref{eq:boundedD}`). -/
theorem norm_det_diagMat (Eu Es : ℤ → CP1) (j : ℤ) :
    ‖(diagMat Eu Es j).det‖ = cp1Dist (Eu j) (Es j) / 2 := by
  let u₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨diagUnitU Eu j, mem_sphere_zero_iff_norm.2 (norm_diagUnitU Eu j)⟩
  let s₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨diagUnitS Es j, mem_sphere_zero_iff_norm.2 (norm_diagUnitS Es j)⟩
  have hu : mk 1 u₀ = Eu j := (unit_mem_lineSubmodule_iff u₀ (Eu j)).1 (diagUnitU_mem Eu j)
  have hs : mk 1 s₀ = Es j := (unit_mem_lineSubmodule_iff s₀ (Es j)).1 (diagUnitS_mem Es j)
  have hd : cp1Dist (Eu j) (Es j) = 2 * ‖(diagMat Eu Es j).det‖ := by
    rw [← hu, ← hs, cp1Dist_mk]
    rfl
  linarith

/-- Nonvanishing determinant of $D(j)$ when $E^u(j)$ and $E^s(j)$ are separated. -/
theorem det_diagMat_ne_zero {Eu Es : ℤ → CP1} {j : ℤ}
    (hpos : 0 < cp1Dist (Eu j) (Es j)) : (diagMat Eu Es j).det ≠ 0 := by
  intro h0
  have hdet := norm_det_diagMat Eu Es j
  rw [h0, norm_zero] at hdet
  linarith

/-- Uniform operator-norm upper bound $\|D(j)\| \le 2$ since the columns of $D(j)$ are unit
vectors. -/
theorem norm_diagMat_le_two (Eu Es : ℤ → CP1) (j : ℤ) : ‖diagMat Eu Es j‖ ≤ 2 := by
  have hmax : maxNorm (diagMat Eu Es j) ≤ 1 := by
    rw [maxNorm_def]
    have hu0 : ‖diagUnitU Eu j 0‖ ≤ 1 :=
      (PiLp.norm_apply_le (diagUnitU Eu j) 0).trans_eq (norm_diagUnitU Eu j)
    have hu1 : ‖diagUnitU Eu j 1‖ ≤ 1 :=
      (PiLp.norm_apply_le (diagUnitU Eu j) 1).trans_eq (norm_diagUnitU Eu j)
    have hs0 : ‖diagUnitS Es j 0‖ ≤ 1 :=
      (PiLp.norm_apply_le (diagUnitS Es j) 0).trans_eq (norm_diagUnitS Es j)
    have hs1 : ‖diagUnitS Es j 1‖ ≤ 1 :=
      (PiLp.norm_apply_le (diagUnitS Es j) 1).trans_eq (norm_diagUnitS Es j)
    simp only [diagMat_def, colMat_apply, ↓reduceIte, Fin.one_eq_zero_iff]
    exact max_le (max_le hu0 hs0) (max_le hu1 hs1)
  have h1 : sigma1 (diagMat Eu Es j) ≤ 2 * maxNorm (diagMat Eu Es j) :=
    sigma1_le_two_mul_maxNorm _
  rw [sigma1_def] at h1
  linarith

/-- Uniform lower bound $\sigma_2(D(j)) \ge \delta / 4$ under separation
$d(E^u(j), E^s(j)) \ge \delta > 0$. -/
theorem sigma2_diagMat_ge {Eu Es : ℤ → CP1} {δ : ℝ} {j : ℤ}
    (hδ : 0 < δ) (hsep : δ ≤ cp1Dist (Eu j) (Es j)) :
    δ / 4 ≤ sigma2 (diagMat Eu Es j) := by
  have hdet_ne : (diagMat Eu Es j).det ≠ 0 := det_diagMat_ne_zero (lt_of_lt_of_le hδ hsep)
  have hnorm_pos : 0 < ‖diagMat Eu Es j‖ :=
    norm_pos_iff.2 (fun h ↦ hdet_ne (by simp [h]))
  have hnorm_le : ‖diagMat Eu Es j‖ ≤ 2 := norm_diagMat_le_two Eu Es j
  have hdet_ge : δ / 2 ≤ ‖(diagMat Eu Es j).det‖ := by
    rw [norm_det_diagMat]; linarith
  rw [sigma2_def, le_div_iff₀ hnorm_pos]
  nlinarith

/-- Uniform operator-norm upper bound $\|D(j)^{-1}\| \le 4 / \delta$ under separation
$d(E^u(j), E^s(j)) \ge \delta > 0$. -/
theorem norm_diagMat_inv_le {Eu Es : ℤ → CP1} {δ : ℝ} {j : ℤ}
    (hδ : 0 < δ) (hsep : δ ≤ cp1Dist (Eu j) (Es j)) :
    ‖(diagMat Eu Es j)⁻¹‖ ≤ 4 / δ := by
  have hdet_ne : (diagMat Eu Es j).det ≠ 0 := det_diagMat_ne_zero (lt_of_lt_of_le hδ hsep)
  have hs2 : δ / 4 ≤ sigma2 (diagMat Eu Es j) := sigma2_diagMat_ge hδ hsep
  rw [← sigma1_def, sigma1_inv hdet_ne]
  calc (sigma2 (diagMat Eu Es j))⁻¹ ≤ (δ / 4)⁻¹ := inv_anti₀ (by positivity) hs2
    _ = 4 / δ := by field_simp

/-- Uniform lower bound $\sigma_2(D(j)^{-1}) \ge 1 / 2$ whenever $d(E^u(j), E^s(j)) > 0$. -/
theorem sigma2_diagMat_inv_ge {Eu Es : ℤ → CP1} {j : ℤ}
    (hpos : 0 < cp1Dist (Eu j) (Es j)) :
    (1 / 2 : ℝ) ≤ sigma2 (diagMat Eu Es j)⁻¹ := by
  have hdet_ne : (diagMat Eu Es j).det ≠ 0 := det_diagMat_ne_zero hpos
  have hnorm_pos : 0 < sigma1 (diagMat Eu Es j) :=
    sigma1_pos_iff.2 (fun h ↦ hdet_ne (by simp [h]))
  have hnorm_le : sigma1 (diagMat Eu Es j) ≤ 2 := by
    rw [sigma1_def]; exact norm_diagMat_le_two Eu Es j
  rw [sigma2_inv hdet_ne]
  calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    _ ≤ (sigma1 (diagMat Eu Es j))⁻¹ := inv_anti₀ hnorm_pos hnorm_le

/-- Semiconjugacy identity $B(j) D(j) = D(j + 1) \Lambda(j)$ (Section 3, L435). -/
theorem mul_diagMat_eq {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es) (j : ℤ) :
    B j * diagMat Eu Es j = diagMat Eu Es (j + 1) * diagSeq B Eu Es j := by
  rw [diagMat_def, mul_colMat, toEuclideanLin_diagUnitU hEu j, toEuclideanLin_diagUnitS hEs j,
    diagMat_def, diagSeq_def, colMat_mul_diagonal]

/-- Conjugation identity $D(j + 1)^{-1} B(j) D(j) = \Lambda(j)$ (`\eqref{eq:B_conj_Lambda}`). -/
theorem diagSeq_eq_conj {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es)
    (hpos : ∀ j : ℤ, 0 < cp1Dist (Eu j) (Es j)) (j : ℤ) :
    diagSeq B Eu Es j = (diagMat Eu Es (j + 1))⁻¹ * B j * diagMat Eu Es j := by
  have hdet : (diagMat Eu Es (j + 1)).det ≠ 0 := det_diagMat_ne_zero (hpos (j + 1))
  calc diagSeq B Eu Es j
      = 1 * diagSeq B Eu Es j := (Matrix.one_mul _).symm
    _ = ((diagMat Eu Es (j + 1))⁻¹ * diagMat Eu Es (j + 1)) * diagSeq B Eu Es j := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
    _ = (diagMat Eu Es (j + 1))⁻¹ * (diagMat Eu Es (j + 1) * diagSeq B Eu Es j) := by
        rw [Matrix.mul_assoc]
    _ = (diagMat Eu Es (j + 1))⁻¹ * (B j * diagMat Eu Es j) := by
        rw [← mul_diagMat_eq hEu hEs j]
    _ = (diagMat Eu Es (j + 1))⁻¹ * B j * diagMat Eu Es j := by
        rw [← Matrix.mul_assoc]

/-- Iterated semiconjugacy $B_n(j) D(j) = D(j + n) \Lambda_n(j)$ (Section 3, L451). -/
theorem seqProd_mul_diagMat {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es) (n : ℕ) (j : ℤ) :
    seqProd B n j * diagMat Eu Es j =
      diagMat Eu Es (j + n) * seqProd (diagSeq B Eu Es) n j :=
  seqProd_mul_conj (mul_diagMat_eq hEu hEs) n j

/-- Iterated conjugation $B_n(j) = D(j + n) \Lambda_n(j) D(j)^{-1}$ (Section 3, L559). -/
theorem seqProd_eq_conj_diagSeq {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es)
    (hpos : ∀ j : ℤ, 0 < cp1Dist (Eu j) (Es j)) (n : ℕ) (j : ℤ) :
    seqProd B n j =
      diagMat Eu Es (j + n) * seqProd (diagSeq B Eu Es) n j * (diagMat Eu Es j)⁻¹ := by
  have hdet : (diagMat Eu Es j).det ≠ 0 := det_diagMat_ne_zero (hpos j)
  calc seqProd B n j
      = seqProd B n j * 1 := (Matrix.mul_one _).symm
    _ = seqProd B n j * (diagMat Eu Es j * (diagMat Eu Es j)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
    _ = (seqProd B n j * diagMat Eu Es j) * (diagMat Eu Es j)⁻¹ := by
        rw [← Matrix.mul_assoc]
    _ = diagMat Eu Es (j + n) * seqProd (diagSeq B Eu Es) n j * (diagMat Eu Es j)⁻¹ := by
        rw [seqProd_mul_diagMat hEu hEs n j]

/-- Iterated action of $B_n(j)$ on $\vec{u}(j)$ multiplies by $\prod_{k=0}^{n-1} \lambda_{j+k}^+$.
-/
theorem seqProd_toEuclideanLin_diagUnitU {B : ℤ → Mat2ℂ} {Eu : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (n : ℕ) (j : ℤ) :
    (seqProd B n j).toEuclideanLin (diagUnitU Eu j) =
      (∏ k ∈ Finset.range n, lamPlus B Eu (j + k)) • diagUnitU Eu (j + n) := by
  induction n with
  | zero =>
    simp only [seqProd_zero, Finset.prod_range_zero, one_smul, Nat.cast_zero, add_zero]
    ext i; simp [toEuclideanLin]
  | succ n ih =>
    have hmul : (seqProd B (n + 1) j).toEuclideanLin (diagUnitU Eu j) =
        (B (j + n)).toEuclideanLin ((seqProd B n j).toEuclideanLin (diagUnitU Eu j)) := by
      ext i; simp [seqProd_succ, toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hmul, ih, map_smul, toEuclideanLin_diagUnitU hEu (j + n), smul_smul,
      Finset.prod_range_succ, mul_comm, show j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by
        push_cast; ring]

/-- Iterated action of $B_n(j)$ on $\vec{s}(j)$ multiplies by $\prod_{k=0}^{n-1} \lambda_{j+k}^-$.
-/
theorem seqProd_toEuclideanLin_diagUnitS {B : ℤ → Mat2ℂ} {Es : ℤ → CP1}
    (hEs : IsBInvariant B Es) (n : ℕ) (j : ℤ) :
    (seqProd B n j).toEuclideanLin (diagUnitS Es j) =
      (∏ k ∈ Finset.range n, lamMinus B Es (j + k)) • diagUnitS Es (j + n) := by
  induction n with
  | zero =>
    simp only [seqProd_zero, Finset.prod_range_zero, one_smul, Nat.cast_zero, add_zero]
    ext i; simp [toEuclideanLin]
  | succ n ih =>
    have hmul : (seqProd B (n + 1) j).toEuclideanLin (diagUnitS Es j) =
        (B (j + n)).toEuclideanLin ((seqProd B n j).toEuclideanLin (diagUnitS Es j)) := by
      ext i; simp [seqProd_succ, toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hmul, ih, map_smul, toEuclideanLin_diagUnitS hEs (j + n), smul_smul,
      Finset.prod_range_succ, mul_comm, show j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by
        push_cast; ring]

/-- Norm of $B_n(j) u$ for any unit vector $u \in E^u(j)$ equals
$\prod_{k=0}^{n-1} \lvert\lambda_{j+k}^+\rvert$. -/
theorem norm_seqProd_toEuclideanLin_unit_Eu {B : ℤ → Mat2ℂ} {Eu : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (n : ℕ) (j : ℤ) {u : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hm : u ∈ lineSubmodule (Eu j)) :
    ‖(seqProd B n j).toEuclideanLin u‖ = ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
  rw [norm_toEuclideanLin_eq_of_unit_mem hu hm (norm_diagUnitU Eu j) (diagUnitU_mem Eu j),
    seqProd_toEuclideanLin_diagUnitU hEu n j, norm_smul, norm_diagUnitU, mul_one, norm_prod]

/-- Norm of $B_n(j) s$ for any unit vector $s \in E^s(j)$ equals
$\prod_{k=0}^{n-1} \lvert\lambda_{j+k}^-\rvert$. -/
theorem norm_seqProd_toEuclideanLin_unit_Es {B : ℤ → Mat2ℂ} {Es : ℤ → CP1}
    (hEs : IsBInvariant B Es) (n : ℕ) (j : ℤ) {s : EuclideanSpace ℂ (Fin 2)}
    (hs : ‖s‖ = 1) (hm : s ∈ lineSubmodule (Es j)) :
    ‖(seqProd B n j).toEuclideanLin s‖ = ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ := by
  rw [norm_toEuclideanLin_eq_of_unit_mem hs hm (norm_diagUnitS Es j) (diagUnitS_mem Es j),
    seqProd_toEuclideanLin_diagUnitS hEs n j, norm_smul, norm_diagUnitS, mul_one, norm_prod]

/-- Upper bound $\lvert\lambda_j^+\rvert \le \|B(j)\|$. -/
theorem norm_lamPlus_le {B : ℤ → Mat2ℂ} {Eu : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (j : ℤ) : ‖lamPlus B Eu j‖ ≤ ‖B j‖ := by
  have h1 := norm_toEuclideanLin_le_sigma1 (B j) (diagUnitU Eu j)
  rw [toEuclideanLin_diagUnitU hEu j, norm_smul, norm_diagUnitU, norm_diagUnitU, mul_one,
    mul_one, sigma1_def] at h1
  exact h1

/-- Upper bound $\lvert\lambda_j^-\rvert \le \|B(j)\|$. -/
theorem norm_lamMinus_le {B : ℤ → Mat2ℂ} {Es : ℤ → CP1}
    (hEs : IsBInvariant B Es) (j : ℤ) : ‖lamMinus B Es j‖ ≤ ‖B j‖ := by
  have h1 := norm_toEuclideanLin_le_sigma1 (B j) (diagUnitS Es j)
  rw [toEuclideanLin_diagUnitS hEs j, norm_smul, norm_diagUnitS, norm_diagUnitS, mul_one,
    mul_one, sigma1_def] at h1
  exact h1

/-- Uniform operator-norm bound $\|\Lambda(j)\| \le \|B(j)\|$. -/
theorem norm_diagSeq_le {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es) (j : ℤ) :
    ‖diagSeq B Eu Es j‖ ≤ ‖B j‖ := by
  rw [← sigma1_def, diagSeq_def, sigma1_diagonal]
  exact max_le (norm_lamPlus_le hEu j) (norm_lamMinus_le hEs j)

/-- Explicit formula for `sigma1 (seqProd (diagSeq B Eu Es) n j)`. -/
theorem sigma1_seqProd_diagSeq (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (n : ℕ) (j : ℤ) :
    sigma1 (seqProd (diagSeq B Eu Es) n j) =
      max (∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖)
        (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) := by
  have hdiag : seqProd (diagSeq B Eu Es) n j =
      Matrix.diagonal ![∏ k ∈ Finset.range n, lamPlus B Eu (j + k),
        ∏ k ∈ Finset.range n, lamMinus B Es (j + k)] :=
    seqProd_diagonal (lamPlus B Eu) (lamMinus B Es) n j
  rw [hdiag, sigma1_diagonal, norm_prod, norm_prod]

/-- Explicit formula for `sigma2 (seqProd (diagSeq B Eu Es) n j)`. -/
theorem sigma2_seqProd_diagSeq (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (n : ℕ) (j : ℤ) :
    sigma2 (seqProd (diagSeq B Eu Es) n j) =
      min (∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖)
        (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) := by
  have hdiag : seqProd (diagSeq B Eu Es) n j =
      Matrix.diagonal ![∏ k ∈ Finset.range n, lamPlus B Eu (j + k),
        ∏ k ∈ Finset.range n, lamMinus B Es (j + k)] :=
    seqProd_diagonal (lamPlus B Eu) (lamMinus B Es) n j
  rw [hdiag, sigma2_diagonal, norm_prod, norm_prod]

/-- Uniform lower bound `\eqref{eq:lambdaPlusBoundedBelow}`:
$\lvert\lambda_j^+\rvert \ge \frac{c_0 \delta}{8 M^{N - 1}} > 0$ for all $j \in \mathbb{Z}$,
with explicit lower bound depending only on $(M, \delta, N, c_0)$. -/
theorem lamPlus_bounded_below {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {M δ c₀ lam : ℝ} {N : ℕ}
    (hM : 0 < M) (hδ : 0 < δ) (hlam : 1 < lam) (hN : 0 < N)
    (hB : ∀ j : ℤ, ‖B j‖ ≤ M)
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es)
    (hsep : ∀ j : ℤ, δ ≤ cp1Dist (Eu j) (Es j))
    (hdom : ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
        lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖)
    (hnormN : ∀ j : ℤ, c₀ ≤ ‖seqProd B N j‖) (j : ℤ) :
    c₀ * δ / (8 * M ^ (N - 1)) ≤ ‖lamPlus B Eu j‖ := by
  have hpos : ∀ k : ℤ, 0 < cp1Dist (Eu k) (Es k) := fun k ↦ lt_of_lt_of_le hδ (hsep k)
  have hconj := seqProd_eq_conj_diagSeq hEu hEs hpos N j
  have hD1 : sigma1 (diagMat Eu Es (j + N)) ≤ 2 := by
    rw [sigma1_def]; exact norm_diagMat_le_two Eu Es (j + N)
  have hD2 : sigma1 (diagMat Eu Es j)⁻¹ ≤ 4 / δ := by
    rw [sigma1_def]; exact norm_diagMat_inv_le hδ (hsep j)
  have hBN_le : sigma1 (seqProd B N j) ≤ (8 / δ) * sigma1 (seqProd (diagSeq B Eu Es) N j) := by
    rw [hconj]
    have h1 := sigma1_mul_le (diagMat Eu Es (j + N) * seqProd (diagSeq B Eu Es) N j)
      (diagMat Eu Es j)⁻¹
    have h2 := sigma1_mul_le (diagMat Eu Es (j + N)) (seqProd (diagSeq B Eu Es) N j)
    have h3 : sigma1 (diagMat Eu Es (j + N)) * sigma1 (seqProd (diagSeq B Eu Es) N j) ≤
        2 * sigma1 (seqProd (diagSeq B Eu Es) N j) :=
      mul_le_mul_of_nonneg_right hD1 (sigma1_nonneg _)
    have h4 := mul_le_mul (h2.trans h3) hD2 (sigma1_nonneg _)
      (mul_nonneg (by norm_num) (sigma1_nonneg _))
    calc sigma1 (diagMat Eu Es (j + N) * seqProd (diagSeq B Eu Es) N j * (diagMat Eu Es j)⁻¹)
        ≤ 2 * sigma1 (seqProd (diagSeq B Eu Es) N j) * (4 / δ) := h1.trans h4
      _ = (8 / δ) * sigma1 (seqProd (diagSeq B Eu Es) N j) := by ring
  have hdom_j : lam * (∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖) <
      ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
    have h := hdom j (diagUnitU Eu j) (diagUnitS Es j)
      (norm_diagUnitU Eu j) (diagUnitU_mem Eu j) (norm_diagUnitS Es j) (diagUnitS_mem Es j)
    rwa [norm_seqProd_toEuclideanLin_unit_Eu hEu N j (norm_diagUnitU Eu j) (diagUnitU_mem Eu j),
      norm_seqProd_toEuclideanLin_unit_Es hEs N j (norm_diagUnitS Es j) (diagUnitS_mem Es j)] at h
  have hprod_le : ∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖ ≤
      ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
    have hnn : 0 ≤ ∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith
  have hsig_eq : sigma1 (seqProd (diagSeq B Eu Es) N j) =
      ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
    rw [sigma1_seqProd_diagSeq, max_eq_left hprod_le]
  have hprod_ge : c₀ * δ / 8 ≤ ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
    have h0 : c₀ ≤ (8 / δ) * ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
      rw [sigma1_def] at hBN_le
      have := (hnormN j).trans hBN_le
      rwa [hsig_eq] at this
    have hmul := mul_le_mul_of_nonneg_left h0 hδ.le
    have hsimp : δ * ((8 / δ) * ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖) =
        8 * ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by field_simp [hδ.ne']
    linarith
  have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  have hprod_split : ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ =
      ‖lamPlus B Eu j‖ * ∏ k ∈ Finset.range (N - 1), ‖lamPlus B Eu (j + (k + 1 : ℕ))‖ := by
    conv_lhs => rw [hN_eq]
    rw [Finset.prod_range_succ']
    simp [mul_comm]
  have htail_le : ∏ k ∈ Finset.range (N - 1), ‖lamPlus B Eu (j + (k + 1 : ℕ))‖ ≤ M ^ (N - 1) := by
    have hstep : ∀ m : ℕ, ∏ k ∈ Finset.range m, ‖lamPlus B Eu (j + (k + 1 : ℕ))‖ ≤ M ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih ((norm_lamPlus_le hEu _).trans (hB _)) (norm_nonneg _)
          (pow_nonneg hM.le m)
    exact hstep (N - 1)
  have hle_mul : c₀ * δ / 8 ≤ ‖lamPlus B Eu j‖ * M ^ (N - 1) := by
    calc c₀ * δ / 8 ≤ ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := hprod_ge
      _ = ‖lamPlus B Eu j‖ * ∏ k ∈ Finset.range (N - 1), ‖lamPlus B Eu (j + (k + 1 : ℕ))‖ :=
          hprod_split
      _ ≤ ‖lamPlus B Eu j‖ * M ^ (N - 1) := mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 8 * M ^ (N - 1))]
  linarith

/-- Uniform norm lower bound $\eta^n \le \|B_n(j)\|$ from the lower bound on $\lambda_j^+$. -/
theorem norm_seqProd_ge_pow_of_lamPlus_ge {B : ℤ → Mat2ℂ} {Eu : ℤ → CP1} {η : ℝ}
    (hη : 0 ≤ η) (hEu : IsBInvariant B Eu) (hlam : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖)
    (n : ℕ) (j : ℤ) : η ^ n ≤ ‖seqProd B n j‖ := by
  have hprod : η ^ n ≤ ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hlam _) hη (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hu := norm_toEuclideanLin_le_sigma1 (seqProd B n j) (diagUnitU Eu j)
  rw [norm_seqProd_toEuclideanLin_unit_Eu hEu n j (norm_diagUnitU Eu j) (diagUnitU_mem Eu j),
    norm_diagUnitU, mul_one, sigma1_def] at hu
  exact hprod.trans hu

/-- Condition `(d)'` (`\eqref{eq:equiv_c4}`): if $B \in \ell^\infty(\mathbb{Z},
\mathrm{M}(2, \mathbb{C}))$ admits a dominated splitting, then
$\inf_{j \in \mathbb{Z}} \|B_n(j)\| > 0$ for every $n \in \mathbb{N}$ (in particular for all
$n \ge 1$). -/
theorem norm_seqProd_pos_of_dominatedSplitting {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplitting B) (n : ℕ) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ j : ℤ, c_n ≤ ‖seqProd B n j‖ := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasDominatedSplitting_def B).1 hds with ⟨Eu, Es, hdsW⟩
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hdsW with
    ⟨hEu, hEs, ⟨δ, hδ, hsep⟩, N, hN, ⟨lam, hlam, hdom⟩, ⟨c₀, hc₀, hnormN⟩⟩
  let η : ℝ := c₀ * δ / (8 * M ^ (N - 1))
  have hη_pos : 0 < η := by positivity
  have hη : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖ := fun j ↦
    lamPlus_bounded_below hM hδ hlam hN (fun k ↦ (hBM k).le) hEu hEs hsep hdom hnormN j
  exact ⟨η ^ n, pow_pos hη_pos n, fun j ↦ norm_seqProd_ge_pow_of_lamPlus_ge hη_pos.le hEu hη n j⟩

end Diagonalization

/-! ### 3. Exponential domination gap (Lemma `\label{l:DominationImpliesWSVG}`) -/

section ExponentialDominationGap

/-- Block-split identity for products over `Finset.range (a + b)`. -/
private theorem prod_range_add_shift (f : ℤ → ℝ) (j : ℤ) (a b : ℕ) :
    ∏ k ∈ Finset.range (a + b), f (j + k) =
      (∏ k ∈ Finset.range a, f (j + k)) * (∏ k ∈ Finset.range b, f ((j + a) + k)) := by
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1; push_cast; ring

/-- Iteration of $N$-step domination over $m$ blocks of length $N$. -/
private theorem prod_lamPlus_ge_lam_pow_mul_prod_lamMinus {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {lam : ℝ} {N : ℕ} (hlam : 1 < lam)
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es)
    (hdom : ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
        lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖)
    (m : ℕ) (j : ℤ) :
    lam ^ m * (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es (j + k)‖) ≤
      ∏ k ∈ Finset.range (m * N), ‖lamPlus B Eu (j + k)‖ := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hstep : lam * (∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖) ≤
        ∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖ := by
      have h := hdom j (diagUnitU Eu j) (diagUnitS Es j)
        (norm_diagUnitU Eu j) (diagUnitU_mem Eu j) (norm_diagUnitS Es j) (diagUnitS_mem Es j)
      rw [norm_seqProd_toEuclideanLin_unit_Eu hEu N j (norm_diagUnitU Eu j) (diagUnitU_mem Eu j),
        norm_seqProd_toEuclideanLin_unit_Es hEs N j (norm_diagUnitS Es j) (diagUnitS_mem Es j)] at h
      exact h.le
    have hsplit : (m + 1) * N = N + m * N := by ring
    rw [hsplit, prod_range_add_shift (fun x ↦ ‖lamMinus B Es x‖) j N (m * N),
      prod_range_add_shift (fun x ↦ ‖lamPlus B Eu x‖) j N (m * N), pow_succ']
    have hnn_step : 0 ≤ lam * ∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖ :=
      mul_nonneg (by linarith) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hnn_tail : 0 ≤ lam ^ m * ∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + N) + k)‖ :=
      mul_nonneg (pow_nonneg (by linarith) m) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    calc lam * lam ^ m * ((∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖) *
            (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + N) + k)‖))
        = (lam * ∏ k ∈ Finset.range N, ‖lamMinus B Es (j + k)‖) *
            (lam ^ m * ∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + N) + k)‖) := by ring
      _ ≤ (∏ k ∈ Finset.range N, ‖lamPlus B Eu (j + k)‖) *
            (∏ k ∈ Finset.range (m * N), ‖lamPlus B Eu ((j + N) + k)‖) :=
          mul_le_mul hstep (ih (j + N)) hnn_tail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Core uniform exponential gap on the diagonal products
$c \mu^n \prod_{k=0}^{n-1} \lvert\lambda_{j+k}^-\rvert <
\prod_{k=0}^{n-1} \lvert\lambda_{j+k}^+\rvert$ for all $n \ge 0$ and $j \in \mathbb{Z}$, with
explicit $\mu = \lambda^{1/N} > 1$ and $c = (\eta / (M \mu))^N \in (0, 1)$. -/
theorem prod_lamPlus_gt_prod_lamMinus_uniform {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {M η lam : ℝ} {N : ℕ}
    (hM : 0 < M) (hη : 0 < η) (hηM : η ≤ M) (hlam : 1 < lam) (hN : 0 < N)
    (hB : ∀ j : ℤ, ‖B j‖ ≤ M)
    (hEu : IsBInvariant B Eu) (hEs : IsBInvariant B Es)
    (hlamPlus_ge : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖)
    (hdom : ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
        lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖)
    (n : ℕ) (j : ℤ) :
    (η / (M * lam ^ (1 / (N : ℝ)))) ^ N * (lam ^ (1 / (N : ℝ))) ^ n *
        (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) <
      ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
  let μ : ℝ := lam ^ (1 / (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hμ_gt : 1 < μ := Real.one_lt_rpow hlam (by positivity)
  have hμ_pos : 0 < μ := by linarith
  have hμ_pow_N : μ ^ N = lam := by
    rw [← Real.rpow_natCast μ N, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ lam)]
    simp [hN_pos.ne']
  let q : ℝ := η / (M * μ)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  let c : ℝ := q ^ N
  have hc_pos : 0 < c := pow_pos hq_pos N
  change c * μ ^ n * (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) <
    ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖
  let m : ℕ := n / N
  let r : ℕ := n % N
  have hr_lt : r < N := Nat.mod_lt n hN
  have hn_eq : n = r + m * N := by
    have hdiv := Nat.div_add_mod n N
    have hm : m * N = N * (n / N) := Nat.mul_comm _ _
    omega
  have hU_pos : 0 < ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
    have hge : ∀ m : ℕ, η ^ m ≤ ∏ k ∈ Finset.range m, ‖lamPlus B Eu (j + k)‖ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hlamPlus_ge _) hη.le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact lt_of_lt_of_le (pow_pos hη n) (hge n)
  by_cases hS0 : ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ = 0
  · rw [hS0, mul_zero]; exact hU_pos
  · have hS_pos : 0 < ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ :=
      lt_of_le_of_ne (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Ne.symm hS0)
    have hS_split : ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ =
        (∏ k ∈ Finset.range r, ‖lamMinus B Es (j + k)‖) *
          (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖) := by
      conv_lhs => rw [hn_eq]
      exact prod_range_add_shift (fun x ↦ ‖lamMinus B Es x‖) j r (m * N)
    have hU_split : ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ =
        (∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖) *
          (∏ k ∈ Finset.range (m * N), ‖lamPlus B Eu ((j + r) + k)‖) := by
      conv_lhs => rw [hn_eq]
      exact prod_range_add_shift (fun x ↦ ‖lamPlus B Eu x‖) j r (m * N)
    have hS_tail_pos : 0 < ∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖ := by
      rw [hS_split] at hS_pos
      exact pos_of_mul_pos_right hS_pos (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hSr_le : ∏ k ∈ Finset.range r, ‖lamMinus B Es (j + k)‖ ≤ M ^ r := by
      have hstep : ∀ s : ℕ, ∏ k ∈ Finset.range s, ‖lamMinus B Es (j + k)‖ ≤ M ^ s := by
        intro s; induction s with
        | zero => simp
        | succ s ih =>
          rw [Finset.prod_range_succ, pow_succ]
          exact mul_le_mul ih ((norm_lamMinus_le hEs _).trans (hB _)) (norm_nonneg _)
            (pow_nonneg hM.le s)
      exact hstep r
    have hUr_ge : η ^ r ≤ ∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖ := by
      have hstep : ∀ s : ℕ, η ^ s ≤ ∏ k ∈ Finset.range s, ‖lamPlus B Eu (j + k)‖ := by
        intro s; induction s with
        | zero => simp
        | succ s ih =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul ih (hlamPlus_ge _) hη.le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      exact hstep r
    have hc_lt_qr : c < q ^ r := pow_lt_pow_right_of_lt_one₀ hq_pos hq_lt hr_lt
    have hqr_id : q ^ r * (μ ^ r * M ^ r) = η ^ r := by
      have hmul : q * (μ * M) = η := by
        dsimp [q]; field_simp [hM.ne', hμ_pos.ne']
      calc q ^ r * (μ ^ r * M ^ r) = (q * (μ * M)) ^ r := by ring
        _ = η ^ r := by rw [hmul]
    have hhead_lt : c * μ ^ r * (∏ k ∈ Finset.range r, ‖lamMinus B Es (j + k)‖) <
        ∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖ := by
      calc c * μ ^ r * (∏ k ∈ Finset.range r, ‖lamMinus B Es (j + k)‖)
          ≤ c * μ ^ r * M ^ r :=
            mul_le_mul_of_nonneg_left hSr_le (mul_nonneg hc_pos.le (pow_nonneg hμ_pos.le r))
        _ = c * (μ ^ r * M ^ r) := by ring
        _ < q ^ r * (μ ^ r * M ^ r) := mul_lt_mul_of_pos_right hc_lt_qr (by positivity)
        _ = η ^ r := hqr_id
        _ ≤ ∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖ := hUr_ge
    have htail_le : μ ^ (m * N) * (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖) ≤
        ∏ k ∈ Finset.range (m * N), ‖lamPlus B Eu ((j + r) + k)‖ := by
      have hpow : μ ^ (m * N) = lam ^ m := by
        rw [mul_comm m N, pow_mul, hμ_pow_N]
      rw [hpow]
      exact prod_lamPlus_ge_lam_pow_mul_prod_lamMinus hlam hEu hEs hdom m (j + r)
    have hμ_split : μ ^ n = μ ^ r * μ ^ (m * N) := by rw [hn_eq, pow_add]
    have htail_pos : 0 < μ ^ (m * N) *
        (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖) :=
      mul_pos (pow_pos hμ_pos _) hS_tail_pos
    have hUr_pos : 0 < ∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖ :=
      lt_of_lt_of_le (pow_pos hη r) hUr_ge
    calc c * μ ^ n * (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖)
        = (c * μ ^ r * (∏ k ∈ Finset.range r, ‖lamMinus B Es (j + k)‖)) *
            (μ ^ (m * N) * (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖)) := by
          rw [hμ_split, hS_split]; ring
      _ < (∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖) *
            (μ ^ (m * N) * (∏ k ∈ Finset.range (m * N), ‖lamMinus B Es ((j + r) + k)‖)) :=
          mul_lt_mul_of_pos_right hhead_lt htail_pos
      _ ≤ (∏ k ∈ Finset.range r, ‖lamPlus B Eu (j + k)‖) *
            (∏ k ∈ Finset.range (m * N), ‖lamPlus B Eu ((j + r) + k)‖) :=
          mul_le_mul_of_nonneg_left htail_le hUr_pos.le
      _ = ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := hU_split.symm

/-- Extracted diagonal lower-bound and exponential-gap parameters from boundedness and dominated
splitting, avoiding repeated setup across Section 3 theorems. -/
private theorem diag_exp_gap_of_ds {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) :
    ∃ η c μ : ℝ, 0 < η ∧ 0 < c ∧ c < 1 ∧ 1 < μ ∧
      (∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖) ∧
      ∀ (n : ℕ) (j : ℤ),
        c * μ ^ n * (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) <
          ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hds with
    ⟨hEu, hEs, ⟨δ, hδ, hsep⟩, N, hN, ⟨lam, hlam, hdom⟩, ⟨c₀, hc₀, hnormN⟩⟩
  let η : ℝ := c₀ * δ / (8 * M ^ (N - 1))
  have hη_pos : 0 < η := by positivity
  have hlamPlus_ge : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖ := fun j ↦
    lamPlus_bounded_below hM hδ hlam hN (fun k ↦ (hBM k).le) hEu hEs hsep hdom hnormN j
  have hηM : η ≤ M := (hlamPlus_ge 0).trans ((norm_lamPlus_le hEu 0).trans (hBM 0).le)
  let μ : ℝ := lam ^ (1 / (N : ℝ))
  have hμ_gt : 1 < μ := Real.one_lt_rpow hlam (by positivity)
  have hq_pos : 0 < η / (M * μ) := by positivity
  have hq_lt : η / (M * μ) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  let c : ℝ := (η / (M * μ)) ^ N
  have hc_pos : 0 < c := pow_pos hq_pos N
  have hc_lt : c < 1 := pow_lt_one₀ hq_pos.le hq_lt hN.ne'
  refine ⟨η, c, μ, hη_pos, hc_pos, hc_lt, hμ_gt, hlamPlus_ge, fun n j ↦ ?_⟩
  exact prod_lamPlus_gt_prod_lamMinus_uniform hM hη_pos hηM hlam hN (fun k ↦ (hBM k).le)
    hEu hEs hlamPlus_ge hdom n j

/-- Lemma `\label{l:DominationImpliesWSVG}` and `\eqref{eq:exp_gap}`: if
$B \in \ell^\infty(\mathbb{Z}, \mathrm{M}(2, \mathbb{C}))$ admits a dominated splitting
$(E^u, E^s)$, then there exist $c > 0$ and $\mu > 1$ such that for all $n \ge 1$ and $j \in
\mathbb{Z}$,
$\|B_n(j) u\| > c \mu^n \|B_n(j) s\|$ for all unit vectors $u \in E^u(j), s \in E^s(j)$, and
$\sigma_1(B_n(j)) > c \mu^n \sigma_2(B_n(j))$. -/
theorem domination_implies_wsvg {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) :
    ∃ c μ : ℝ, 0 < c ∧ 1 < μ ∧
      ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
        (∀ u s : EuclideanSpace ℂ (Fin 2),
          ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
            c * μ ^ n * ‖(seqProd B n j).toEuclideanLin s‖ <
              ‖(seqProd B n j).toEuclideanLin u‖) ∧
        c * μ ^ n * sigma2 (seqProd B n j) < sigma1 (seqProd B n j) := by
  obtain ⟨_, c, μ, _, hc_pos, _, hμ_gt, _, hgap⟩ := diag_exp_gap_of_ds hB hds
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hds with ⟨hEu, hEs, _⟩
  refine ⟨c, μ, hc_pos, hμ_gt, fun n j _hn ↦ ?_⟩
  have hvecs : ∀ u s : EuclideanSpace ℂ (Fin 2),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
        c * μ ^ n * ‖(seqProd B n j).toEuclideanLin s‖ < ‖(seqProd B n j).toEuclideanLin u‖ := by
    intro u s hu hmu hs hms
    rw [norm_seqProd_toEuclideanLin_unit_Eu hEu n j hu hmu,
      norm_seqProd_toEuclideanLin_unit_Es hEs n j hs hms]
    exact hgap n j
  refine ⟨hvecs, ?_⟩
  have hs2 : sigma2 (seqProd B n j) ≤ ‖(seqProd B n j).toEuclideanLin (diagUnitS Es j)‖ := by
    simpa [norm_diagUnitS] using sigma2_mul_norm_le (seqProd B n j) (diagUnitS Es j)
  have hu1 : ‖(seqProd B n j).toEuclideanLin (diagUnitU Eu j)‖ ≤ sigma1 (seqProd B n j) := by
    simpa [norm_diagUnitU] using norm_toEuclideanLin_le_sigma1 (seqProd B n j) (diagUnitU Eu j)
  have hvs := hvecs (diagUnitU Eu j) (diagUnitS Es j)
    (norm_diagUnitU Eu j) (diagUnitU_mem Eu j) (norm_diagUnitS Es j) (diagUnitS_mem Es j)
  calc c * μ ^ n * sigma2 (seqProd B n j)
      ≤ c * μ ^ n * ‖(seqProd B n j).toEuclideanLin (diagUnitS Es j)‖ :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ < ‖(seqProd B n j).toEuclideanLin (diagUnitU Eu j)‖ := hvs
    _ ≤ sigma1 (seqProd B n j) := hu1

end ExponentialDominationGap

/-! ### 4. Diagonal (SVG), strong (FI), and conjugation transfer to `B` -/

section DiagonalAndTransfer

/-- Identity `\eqref{eq:norm=lamba+}`: there exists $\widetilde{N} \in \mathbb{N}$ such that for
all $n \ge \widetilde{N}$ and all $j \in \mathbb{Z}$,
$\sigma_1(\Lambda_n(j)) = \prod_{k=0}^{n-1} \lvert\lambda_{j+k}^+\rvert$. -/
theorem exists_sigma1_diagSeq_eq_prod_lamPlus {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) :
    ∃ Ntilde : ℕ, ∀ (n : ℕ) (j : ℤ), Ntilde ≤ n →
      sigma1 (seqProd (diagSeq B Eu Es) n j) = ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
  obtain ⟨_, c, μ, _, hc_pos, _, hμ_gt, _, hgap⟩ := diag_exp_gap_of_ds hB hds
  obtain ⟨Ntilde, hNtilde⟩ := pow_unbounded_of_one_lt c⁻¹ hμ_gt
  refine ⟨Ntilde, fun n j hn ↦ ?_⟩
  have h1_le : 1 ≤ c * μ ^ n := by
    have hpow : c⁻¹ ≤ μ ^ n :=
      hNtilde.le.trans (pow_le_pow_right₀ hμ_gt.le hn)
    have := mul_le_mul_of_nonneg_left hpow hc_pos.le
    rwa [mul_inv_cancel₀ hc_pos.ne'] at this
  have hle : ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ ≤
      ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
    have hnn : 0 ≤ ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have := hgap n j
    nlinarith
  rw [sigma1_seqProd_diagSeq, max_eq_left hle]

/-- Uniform pointwise (SVG) and strong (FI) bounds for the diagonal sequence $\Lambda$ from the
exponential gap on diagonal products. -/
private theorem diagSeq_svg_and_sfi_pointwise {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {η c μ : ℝ} (hη : 0 < η) (hc : 0 < c) (hc_lt : c < 1) (hμ : 1 < μ)
    (hlamPlus_ge : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖)
    (hgap : ∀ (n : ℕ) (j : ℤ),
      c * μ ^ n * (∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) <
        ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖) :
    (∀ (n : ℕ) (j : ℤ), seqProd (diagSeq B Eu Es) (n + 1) j ≠ 0) ∧
    (∀ (n : ℕ) (j : ℤ),
      sigma2 (seqProd (diagSeq B Eu Es) n j) / sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) ≤
        (η * c)⁻¹ * μ ^ (-(n : ℤ)) ∧
      sigma2 (seqProd (diagSeq B Eu Es) n (j + 1)) / sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) ≤
        (η * c)⁻¹ * μ ^ (-(n : ℤ))) ∧
    (∀ (n : ℕ) (j : ℤ),
      sigma1 (seqProd (diagSeq B Eu Es) n j) / sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) ≤
        (η * c)⁻¹ ∧
      sigma1 (seqProd (diagSeq B Eu Es) n (j + 1)) / sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) ≤
        (η * c)⁻¹) := by
  have hμ_pos : 0 < μ := by linarith
  have hU_pos : ∀ (n : ℕ) (j : ℤ), 0 < ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
    intro n j
    exact Finset.prod_pos fun k _ ↦ lt_of_lt_of_le hη (hlamPlus_ge (j + k))
  have hsig1_ge_U : ∀ (n : ℕ) (j : ℤ),
      ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ ≤ sigma1 (seqProd (diagSeq B Eu Es) n j) := by
    intro n j
    rw [sigma1_seqProd_diagSeq]
    exact le_max_left _ _
  have hsig2_le_S : ∀ (n : ℕ) (j : ℤ),
      sigma2 (seqProd (diagSeq B Eu Es) n j) ≤ ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ := by
    intro n j
    rw [sigma2_seqProd_diagSeq]
    exact min_le_right _ _
  have hsig1_le_cU : ∀ (n : ℕ) (j : ℤ),
      sigma1 (seqProd (diagSeq B Eu Es) n j) ≤ c⁻¹ * ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ :=
    by
    intro n j
    rw [sigma1_seqProd_diagSeq]
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ c⁻¹ := one_le_inv₀ hc |>.2 hc_lt.le
      simpa using mul_le_mul_of_nonneg_right h1 (hU_pos n j).le
    · have hpow : 1 ≤ μ ^ n := one_le_pow₀ hμ.le
      have hS_nn : 0 ≤ ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : c * ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ ≤
          ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := by
        have hc_le : c ≤ c * μ ^ n := by nlinarith
        have hstep : c * ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ ≤
            c * μ ^ n * ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖ :=
          mul_le_mul_of_nonneg_right hc_le hS_nn
        exact hstep.trans (hgap n j).le
      calc ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖
          = c⁻¹ * (c * ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) := by
            field_simp [hc.ne']
        _ ≤ c⁻¹ * ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
  have hU_succ_left : ∀ (n : ℕ) (j : ℤ),
      η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖) ≤
        ∏ k ∈ Finset.range (n + 1), ‖lamPlus B Eu (j + k)‖ := by
    intro n j
    rw [Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range n, _)]
    exact mul_le_mul_of_nonneg_right (hlamPlus_ge (j + n)) (hU_pos n j).le
  have hU_succ_right : ∀ (n : ℕ) (j : ℤ),
      η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖) ≤
        ∏ k ∈ Finset.range (n + 1), ‖lamPlus B Eu (j + k)‖ := by
    intro n j
    have hsplit : ∏ k ∈ Finset.range (n + 1), ‖lamPlus B Eu (j + k)‖ =
        ‖lamPlus B Eu j‖ * ∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖ := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 2; push_cast; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hlamPlus_ge j) (hU_pos n (j + 1)).le
  refine ⟨fun n j ↦ ?_, fun n j ↦ ⟨?_, ?_⟩, fun n j ↦ ⟨?_, ?_⟩⟩
  · exact sigma1_pos_iff.1 (lt_of_lt_of_le (hU_pos (n + 1) j) (hsig1_ge_U (n + 1) j))
  · have hden_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      lt_of_lt_of_le (hU_pos (n + 1) j) (hsig1_ge_U (n + 1) j)
    rw [div_le_iff₀ hden_pos, _root_.zpow_neg, zpow_natCast]
    have hstep : (η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n j) ≤
        sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) := by
      calc (η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n j)
          = η * (c * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n j)) := by ring
        _ ≤ η * (c * μ ^ n * ∏ k ∈ Finset.range n, ‖lamMinus B Es (j + k)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsig2_le_S n j) (by positivity)) hη.le
        _ ≤ η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖) :=
            mul_le_mul_of_nonneg_left (hgap n j).le hη.le
        _ ≤ ∏ k ∈ Finset.range (n + 1), ‖lamPlus B Eu (j + k)‖ := hU_succ_left n j
        _ ≤ sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) := hsig1_ge_U (n + 1) j
    calc sigma2 (seqProd (diagSeq B Eu Es) n j)
        = (η * c)⁻¹ * (μ ^ n)⁻¹ * ((η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n j)) := by
          field_simp [hη.ne', hc.ne', hμ_pos.ne']
      _ ≤ (η * c)⁻¹ * (μ ^ n)⁻¹ * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
  · have hden_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      lt_of_lt_of_le (hU_pos (n + 1) j) (hsig1_ge_U (n + 1) j)
    rw [div_le_iff₀ hden_pos, _root_.zpow_neg, zpow_natCast]
    have hstep : (η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1)) ≤
        sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) := by
      calc (η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1))
          = η * (c * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1))) := by ring
        _ ≤ η * (c * μ ^ n * ∏ k ∈ Finset.range n, ‖lamMinus B Es ((j + 1) + k)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsig2_le_S n (j + 1)) (by positivity)) hη.le
        _ ≤ η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖) :=
            mul_le_mul_of_nonneg_left (hgap n (j + 1)).le hη.le
        _ ≤ ∏ k ∈ Finset.range (n + 1), ‖lamPlus B Eu (j + k)‖ := hU_succ_right n j
        _ ≤ sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) := hsig1_ge_U (n + 1) j
    calc sigma2 (seqProd (diagSeq B Eu Es) n (j + 1))
        = (η * c)⁻¹ * (μ ^ n)⁻¹ *
            ((η * c) * μ ^ n * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1))) := by
          field_simp [hη.ne', hc.ne', hμ_pos.ne']
      _ ≤ (η * c)⁻¹ * (μ ^ n)⁻¹ * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
  · have hden_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      lt_of_lt_of_le (hU_pos (n + 1) j) (hsig1_ge_U (n + 1) j)
    rw [div_le_iff₀ hden_pos]
    have hden_ge : η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖) ≤
        sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      (hU_succ_left n j).trans (hsig1_ge_U (n + 1) j)
    calc sigma1 (seqProd (diagSeq B Eu Es) n j)
        ≤ c⁻¹ * ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖ := hsig1_le_cU n j
      _ = (η * c)⁻¹ * (η * ∏ k ∈ Finset.range n, ‖lamPlus B Eu (j + k)‖) := by
          field_simp [hη.ne', hc.ne']
      _ ≤ (η * c)⁻¹ * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  · have hden_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      lt_of_lt_of_le (hU_pos (n + 1) j) (hsig1_ge_U (n + 1) j)
    rw [div_le_iff₀ hden_pos]
    have hden_ge : η * (∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖) ≤
        sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      (hU_succ_right n j).trans (hsig1_ge_U (n + 1) j)
    calc sigma1 (seqProd (diagSeq B Eu Es) n (j + 1))
        ≤ c⁻¹ * ∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖ := hsig1_le_cU n (j + 1)
      _ = (η * c)⁻¹ * (η * ∏ k ∈ Finset.range n, ‖lamPlus B Eu ((j + 1) + k)‖) := by
          field_simp [hη.ne', hc.ne']
      _ ≤ (η * c)⁻¹ * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Lemma (Section 3, L499–527): the diagonalized sequence $\Lambda$ satisfies (SVG). -/
theorem diag_hasSVG {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) :
    HasSVG (diagSeq B Eu Es) := by
  obtain ⟨η, c, μ, hη_pos, hc_pos, hc_lt, hμ_gt, hlamPlus_ge, hgap⟩ := diag_exp_gap_of_ds hB hds
  obtain ⟨hne, hsvg, _⟩ := diagSeq_svg_and_sfi_pointwise hη_pos hc_pos hc_lt hμ_gt hlamPlus_ge hgap
  rw [hasSVG_def]
  refine ⟨2 * (η * c)⁻¹, μ, ?_⟩
  rw [hasSVGWith_def]
  refine ⟨by positivity, hμ_gt, hne, fun n ↦
    ⟨(η * c)⁻¹ * μ ^ (-(n : ℤ)), ?_, fun j ↦ max_le (hsvg n j).1 (hsvg n j).2⟩⟩
  have hzpow : 0 < μ ^ (-(n : ℤ)) := zpow_pos (by linarith) _
  have hinv : 0 < (η * c)⁻¹ := by positivity
  nlinarith

/-- Lemma (Section 3, L530–548): the diagonalized sequence $\Lambda$ satisfies strong (FI)
(`\eqref{eq:sFI}`). -/
theorem diag_hasStrongFI {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) :
    HasStrongFI (diagSeq B Eu Es) := by
  obtain ⟨η, c, μ, hη_pos, hc_pos, hc_lt, hμ_gt, hlamPlus_ge, hgap⟩ := diag_exp_gap_of_ds hB hds
  obtain ⟨hne, _, hsfi⟩ := diagSeq_svg_and_sfi_pointwise hη_pos hc_pos hc_lt hμ_gt hlamPlus_ge hgap
  rw [hasStrongFI_def]
  exact ⟨(η * c)⁻¹, by positivity, hne, fun n j _hn ↦ hsfi n j⟩

/-- Uniform quantitative Section 3 theorem (L550–571): given uniform parameters
$(M, \delta, c_0, \lambda, N)$, there exist constants $(C, \mu, \varepsilon)$ depending **only**
on $(M, \delta, c_0, \lambda, N)$ such that every sequence $B$ admitting a dominated splitting
with those parameters satisfies `HasSVGWith B C μ` and `HasFIWith B C μ ε` (and strong (FI)
with constant $C / 2$). -/
theorem hasSVGAndFI_of_dominatedSplitting_uniform
    {M δ c₀ lam : ℝ} {N : ℕ}
    (hM : 0 < M) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hlam : 1 < lam) (hN : 0 < N) :
    ∃ C μ ε : ℝ, 0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ ∧
      ∀ (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1),
        (∀ j : ℤ, ‖B j‖ ≤ M) →
        IsBInvariant B Eu →
        IsBInvariant B Es →
        (∀ j : ℤ, δ ≤ cp1Dist (Eu j) (Es j)) →
        (∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
          ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
            lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖) →
        (∀ j : ℤ, c₀ ≤ ‖seqProd B N j‖) →
        HasSVGWith B C μ ∧ HasFIWith B C μ ε := by
  let μ : ℝ := lam ^ (1 / (N : ℝ))
  have hμ_gt : 1 < μ := Real.one_lt_rpow hlam (by positivity)
  let η : ℝ := c₀ * δ / (8 * M ^ (N - 1))
  have hη_pos : 0 < η := by positivity
  let c : ℝ := (η / (M * μ)) ^ N
  have hc_pos : 0 < c := pow_pos (by positivity) N
  let cD : ℝ := δ / 4
  let CD : ℝ := 4 / δ
  have hcD_pos : 0 < cD := by positivity
  have hCD_pos : 0 < CD := by positivity
  let K : ℝ := CD ^ 2 / cD ^ 2
  have hK_pos : 0 < K := by positivity
  let C₀ : ℝ := K * (η * c)⁻¹
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨2 * C₀, μ, 1 / 2, by positivity, hμ_gt, by norm_num, by linarith, ?_⟩
  intro B Eu Es hB hEu hEs hsep hdom hnormN
  have hδ_le_two : δ ≤ 2 := (hsep 0).trans (cp1Dist_le_two (Eu 0) (Es 0))
  have hpos : ∀ j : ℤ, 0 < cp1Dist (Eu j) (Es j) := fun j ↦ lt_of_lt_of_le hδ (hsep j)
  have hlamPlus_ge : ∀ j : ℤ, η ≤ ‖lamPlus B Eu j‖ := fun j ↦
    lamPlus_bounded_below hM hδ hlam hN hB hEu hEs hsep hdom hnormN j
  have hηM : η ≤ M := (hlamPlus_ge 0).trans ((norm_lamPlus_le hEu 0).trans (hB 0))
  have hq_pos : 0 < η / (M * μ) := by positivity
  have hq_lt : η / (M * μ) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hc_lt : c < 1 := pow_lt_one₀ hq_pos.le hq_lt hN.ne'
  have hgap := fun n j ↦ prod_lamPlus_gt_prod_lamMinus_uniform hM hη_pos hηM hlam hN hB hEu hEs
    hlamPlus_ge hdom n j
  obtain ⟨hne_Λ, hsvg_Λ, hsfi_Λ⟩ :=
    diagSeq_svg_and_sfi_pointwise hη_pos hc_pos hc_lt hμ_gt hlamPlus_ge hgap
  have hD_bounds : ∀ (n : ℕ) (j : ℤ),
      cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) ≤ sigma1 (seqProd B n j) ∧
      sigma1 (seqProd B n j) ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) ∧
      cD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n j) ≤ sigma2 (seqProd B n j) ∧
      sigma2 (seqProd B n j) ≤ CD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n j) := by
    intro n j
    rw [seqProd_eq_conj_diagSeq hEu hEs hpos n j]
    have hc1 : cD ≤ sigma2 (diagMat Eu Es (j + n)) := sigma2_diagMat_ge hδ (hsep (j + n))
    have hc2 : cD ≤ sigma2 (diagMat Eu Es j)⁻¹ := by
      have : cD ≤ 1 / 2 := by dsimp [cD]; linarith
      exact this.trans (sigma2_diagMat_inv_ge (hpos j))
    have hC1 : sigma1 (diagMat Eu Es (j + n)) ≤ CD := by
      have h2 : (2 : ℝ) ≤ CD := by
        dsimp [CD]
        rw [le_div_iff₀ hδ]
        linarith
      rw [sigma1_def]
      exact (norm_diagMat_le_two Eu Es (j + n)).trans h2
    have hC2 : sigma1 (diagMat Eu Es j)⁻¹ ≤ CD := by
      rw [sigma1_def]; exact norm_diagMat_inv_le hδ (hsep j)
    have hs1 := sigma1_mul_mul_bounds hcD_pos.le hc1 hc2 hC1 hC2 (seqProd (diagSeq B Eu Es) n j)
    have hs2 := sigma2_mul_mul_bounds hcD_pos.le hc1 hc2 hC1 hC2 (seqProd (diagSeq B Eu Es) n j)
    exact ⟨hs1.1, hs1.2, hs2.1, hs2.2⟩
  have hne_B : ∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0 := by
    intro n j
    have hΛ_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      sigma1_pos_iff.2 (hne_Λ n j)
    have hB_pos : 0 < sigma1 (seqProd B (n + 1) j) :=
      lt_of_lt_of_le (mul_pos (pow_pos hcD_pos 2) hΛ_pos) (hD_bounds (n + 1) j).1
    exact sigma1_pos_iff.1 hB_pos
  have hsvg_B : ∀ (n : ℕ) (j : ℤ),
      sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C₀ * μ ^ (-(n : ℤ)) ∧
      sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C₀ * μ ^ (-(n : ℤ)) := by
    intro n j
    have hΛ_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      sigma1_pos_iff.2 (hne_Λ n j)
    have hnum1 : 0 ≤ CD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n j) :=
      mul_nonneg (sq_nonneg _) (sigma2_nonneg _)
    have hnum2 : 0 ≤ CD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1)) :=
      mul_nonneg (sq_nonneg _) (sigma2_nonneg _)
    constructor
    · calc sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j)
          ≤ (CD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n j)) /
              (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
            div_le_div₀ hnum1 (hD_bounds n j).2.2.2 (by positivity) (hD_bounds (n + 1) j).1
        _ = K * (sigma2 (seqProd (diagSeq B Eu Es) n j) /
              sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
            dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
        _ ≤ K * ((η * c)⁻¹ * μ ^ (-(n : ℤ))) := mul_le_mul_of_nonneg_left (hsvg_Λ n j).1 hK_pos.le
        _ = C₀ * μ ^ (-(n : ℤ)) := by dsimp [C₀]; ring
    · calc sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)
          ≤ (CD ^ 2 * sigma2 (seqProd (diagSeq B Eu Es) n (j + 1))) /
              (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
            div_le_div₀ hnum2 (hD_bounds n (j + 1)).2.2.2 (by positivity) (hD_bounds (n + 1) j).1
        _ = K * (sigma2 (seqProd (diagSeq B Eu Es) n (j + 1)) /
              sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
            dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
        _ ≤ K * ((η * c)⁻¹ * μ ^ (-(n : ℤ))) := mul_le_mul_of_nonneg_left (hsvg_Λ n j).2 hK_pos.le
        _ = C₀ * μ ^ (-(n : ℤ)) := by dsimp [C₀]; ring
  have hsfi_B : ∀ (n : ℕ) (j : ℤ),
      sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C₀ ∧
      sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C₀ := by
    intro n j
    have hΛ_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) :=
      sigma1_pos_iff.2 (hne_Λ n j)
    have hnum1 : 0 ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) :=
      mul_nonneg (sq_nonneg _) (sigma1_nonneg _)
    have hnum2 : 0 ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n (j + 1)) :=
      mul_nonneg (sq_nonneg _) (sigma1_nonneg _)
    constructor
    · calc sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j)
          ≤ (CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j)) /
              (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
            div_le_div₀ hnum1 (hD_bounds n j).2.1 (by positivity) (hD_bounds (n + 1) j).1
        _ = K * (sigma1 (seqProd (diagSeq B Eu Es) n j) /
              sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
            dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
        _ ≤ K * (η * c)⁻¹ := mul_le_mul_of_nonneg_left (hsfi_Λ n j).1 hK_pos.le
    · calc sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)
          ≤ (CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n (j + 1))) /
              (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
            div_le_div₀ hnum2 (hD_bounds n (j + 1)).2.1 (by positivity) (hD_bounds (n + 1) j).1
        _ = K * (sigma1 (seqProd (diagSeq B Eu Es) n (j + 1)) /
              sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
            dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
        _ ≤ K * (η * c)⁻¹ := mul_le_mul_of_nonneg_left (hsfi_Λ n j).2 hK_pos.le
  constructor
  · rw [hasSVGWith_def]
    refine ⟨by positivity, hμ_gt, hne_B, fun n ↦
      ⟨C₀ * μ ^ (-(n : ℤ)), ?_, fun j ↦ max_le (hsvg_B n j).1 (hsvg_B n j).2⟩⟩
    have hzpow : 0 < μ ^ (-(n : ℤ)) := zpow_pos (by linarith) _
    nlinarith
  · rw [hasFIWith_def]
    refine ⟨by positivity, hμ_gt, by norm_num, by linarith, hne_B, fun n _hn ↦
      ⟨C₀, ?_, fun j ↦ max_le (hsfi_B n j).1 (hsfi_B n j).2⟩⟩
    have hexp : 0 ≤ (1 - (1 / 2 : ℝ)) * (n : ℝ) := by positivity
    have hpow : 1 ≤ μ ^ ((1 - (1 / 2 : ℝ)) * (n : ℝ)) := Real.one_le_rpow hμ_gt.le hexp
    nlinarith

/-- Strong (FI) (`\eqref{eq:sFI}`) holds for every bounded sequence admitting a dominated
splitting. -/
theorem hasStrongFI_of_dominatedSplitting {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplitting B) : HasStrongFI B := by
  rcases (hasDominatedSplitting_def B).1 hds with ⟨Eu, Es, hdsW⟩
  obtain ⟨η, c, μ, hη_pos, hc_pos, hc_lt, hμ_gt, hlamPlus_ge, hgap⟩ := diag_exp_gap_of_ds hB hdsW
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hdsW with
    ⟨hEu, hEs, ⟨δ, hδ, hsep⟩, _⟩
  obtain ⟨hne_Λ, _, hsfi_Λ⟩ :=
    diagSeq_svg_and_sfi_pointwise hη_pos hc_pos hc_lt hμ_gt hlamPlus_ge hgap
  have hδ_le_two : δ ≤ 2 := (hsep 0).trans (cp1Dist_le_two (Eu 0) (Es 0))
  have hpos : ∀ j : ℤ, 0 < cp1Dist (Eu j) (Es j) := fun j ↦ lt_of_lt_of_le hδ (hsep j)
  let cD : ℝ := δ / 4
  let CD : ℝ := 4 / δ
  have hcD_pos : 0 < cD := by positivity
  have hCD_pos : 0 < CD := by positivity
  let K : ℝ := CD ^ 2 / cD ^ 2
  have hK_pos : 0 < K := by positivity
  have hD_s1 : ∀ (n : ℕ) (j : ℤ),
      cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) ≤ sigma1 (seqProd B n j) ∧
      sigma1 (seqProd B n j) ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) := by
    intro n j
    rw [seqProd_eq_conj_diagSeq hEu hEs hpos n j]
    have hc1 : cD ≤ sigma2 (diagMat Eu Es (j + n)) := sigma2_diagMat_ge hδ (hsep (j + n))
    have hc2 : cD ≤ sigma2 (diagMat Eu Es j)⁻¹ :=
      (show cD ≤ 1 / 2 by dsimp [cD]; linarith).trans (sigma2_diagMat_inv_ge (hpos j))
    have hC1 : sigma1 (diagMat Eu Es (j + n)) ≤ CD := by
      rw [sigma1_def]
      exact (norm_diagMat_le_two Eu Es (j + n)).trans (by dsimp [CD]; rw [le_div_iff₀ hδ]; linarith)
    have hC2 : sigma1 (diagMat Eu Es j)⁻¹ ≤ CD := by
      rw [sigma1_def]; exact norm_diagMat_inv_le hδ (hsep j)
    exact sigma1_mul_mul_bounds hcD_pos.le hc1 hc2 hC1 hC2 (seqProd (diagSeq B Eu Es) n j)
  have hne_B : ∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0 := fun n j ↦
    sigma1_pos_iff.1 (lt_of_lt_of_le
      (mul_pos (pow_pos hcD_pos 2) (sigma1_pos_iff.2 (hne_Λ n j))) (hD_s1 (n + 1) j).1)
  rw [hasStrongFI_def]
  refine ⟨K * (η * c)⁻¹, by positivity, hne_B, fun n j _hn ↦ ?_⟩
  have hΛ_pos : 0 < sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j) := sigma1_pos_iff.2 (hne_Λ n j)
  have hnum1 : 0 ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j) :=
    mul_nonneg (sq_nonneg _) (sigma1_nonneg _)
  have hnum2 : 0 ≤ CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n (j + 1)) :=
    mul_nonneg (sq_nonneg _) (sigma1_nonneg _)
  constructor
  · calc sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j)
        ≤ (CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n j)) /
            (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
          div_le_div₀ hnum1 (hD_s1 n j).2 (by positivity) (hD_s1 (n + 1) j).1
      _ = K * (sigma1 (seqProd (diagSeq B Eu Es) n j) /
            sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
          dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
      _ ≤ K * (η * c)⁻¹ := mul_le_mul_of_nonneg_left (hsfi_Λ n j).1 hK_pos.le
  · calc sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)
        ≤ (CD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) n (j + 1))) /
            (cD ^ 2 * sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) :=
          div_le_div₀ hnum2 (hD_s1 n (j + 1)).2 (by positivity) (hD_s1 (n + 1) j).1
      _ = K * (sigma1 (seqProd (diagSeq B Eu Es) n (j + 1)) /
            sigma1 (seqProd (diagSeq B Eu Es) (n + 1) j)) := by
          dsimp [K]; field_simp [hcD_pos.ne', hΛ_pos.ne']
      _ ≤ K * (η * c)⁻¹ := mul_le_mul_of_nonneg_left (hsfi_Λ n j).2 hK_pos.le

/-- Section 3 main conclusion (L550–571, "only if" direction of Theorem `\label{t:main}`):
every bounded $\mathrm{M}(2, \mathbb{C})$-sequence admitting a dominated splitting satisfies
both (SVG) and (FI) with a common rate parameter $\mu > 1$. -/
theorem hasSVGAndFI_of_dominatedSplitting {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplitting B) : HasSVGAndFI B := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasDominatedSplitting_def B).1 hds with ⟨Eu, Es, hdsW⟩
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hdsW with
    ⟨hEu, hEs, ⟨δ, hδ, hsep⟩, N, hN, ⟨lam, hlam, hdom⟩, ⟨c₀, hc₀, hnormN⟩⟩
  obtain ⟨C, μ, ε, _, _, _, _, hunif⟩ :=
    hasSVGAndFI_of_dominatedSplitting_uniform hM hδ hc₀ hlam hN
  rw [hasSVGAndFI_def]
  exact ⟨C, μ, ε, hunif B Eu Es (fun j ↦ (hBM j).le) hEu hEs hsep hdom hnormN⟩

end DiagonalAndTransfer

end Papers.arxiv_2501_15940
