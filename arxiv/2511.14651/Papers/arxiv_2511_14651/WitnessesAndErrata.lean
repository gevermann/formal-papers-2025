module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14651.TruncatedEVD
public import Papers.arxiv_2511_14651.TruncatedSVDIterativeSummary
public import Papers.arxiv_2511_14651.TruncatedSVDNonSquareSummary

import Mathlib.Tactic.FinCases

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Concrete complex-matrix witnesses demonstrating joint satisfiability of the truncated SVD and
truncated EVD hypothesis bundles on non-degenerate matrices, together with compiling
counterexamples for the five formula discrepancies in `main.tex`
(documented in `README.md#formalization-notes`).

## Main declarations

- **Joint intended-domain witnesses**:
  - `squareSVD2x2_isTruncatedSVD`: concrete `2 × 2` complex unitary-phase truncated SVD (`t = 1`)
    with distinct positive singular values `3` and `1`.
  - `tallSVD3x2_isTallTruncatedSVD`: concrete `3 × 2` tall truncated SVD (`t = 1`) with non-zero
    orthogonal complement `U_top` and distinct positive singular values `4` and `2`.
  - `wideSVD2x3_isWideTruncatedSVD`: concrete `2 × 3` wide truncated SVD (`t = 1`) with non-zero
    orthogonal complement `V_top` and distinct positive singular values `4` and `2`.
  - `nonHermitianEVD2x2_isTruncatedEVD`: concrete `2 × 2` non-Hermitian truncated EVD (`p = 1`)
    with distinct eigenvalues `2` and `5` and non-orthogonal eigenvectors.
- **Source discrepancy counterexamples**:
  - `erratum_line338_plus_sign_fails`: Section 2.3 (line 338) `+` sign in `\widetilde{\dd V}_1`
    violates the diagonal gauge constraint (line 305) when `U₀ᴴ dA V₀` has imaginary diagonal.
  - `erratum_line419_442_wide_projector_nonzero`: Section 2.4 (lines 419, 442) wide complement
    projector `(1 : Matrix (Fin 3) (Fin 3) ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ` is `m × m` (`3 × 3`)
    and non-zero, confirming `\mathbb{1}_m` rather than `\mathbb{1}_n` (`2 × 2`).
  - `erratum_line470_cross_block_nonzero`: Section 2.5 (line 470) cross block
    `U₀ * U₀ᴴ * dA * (1 - V₀ * V₀ᴴ)` is non-zero on a `2 × 2` tSVD, where `V_perp₀` has shape
    `2 × 1` and cannot left-multiply `(1 - V₀ * V₀ᴴ)` of shape `2 × 2`.
  - `erratum_line504_506_non_square_projector_fails`: Section 2.5 (lines 504, 506) on a `3 × 2`
    tall tSVD, `U_perp₀ * U_perp₀ᴴ ≠ (1 : Matrix (Fin 3) (Fin 3) ℂ) - U₀ * U₀ᴴ` while
    `U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ` equals
    `A * ((1 : Matrix (Fin 2) (Fin 2) ℂ) - V₀ * V₀ᴴ)` with `\mathbb{1}_m` (`2 × 2`).
  - `erratum_line620_missing_factor_fails`: Section 3.2 (line 620) omitting `1 / xbar_{mk}` in front
    of `\widetilde{\dd x}_{2_{mk}}` violates `\dd x_{mk} = 0` (line 619) when `xbar_{mk} = 2`.

## Source correspondence & errata

Correspondence with `main.tex`: validates joint non-vacuity for
Sections 2.1–2.5 and Section 3, and provides compiling counterexamples for the five discrepancies
catalogued in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix
open scoped Matrix

section IntendedDomainWitnesses

/-- Concrete `2 × 2` complex matrix with unitary phase `diag(i, 1)` and singular values `3 > 1`. -/
def witnessSquareA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 * Complex.I
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Left singular vector `U₀ = ![Complex.I, 0]` for `witnessSquareA`. -/
def witnessSquareU : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then Complex.I else 0

/-- Discarded left singular vector `U_perp₀ = ![0, 1]` for `witnessSquareA`. -/
def witnessSquareUPerp : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Kept singular value matrix `S₀ = diag(3)` for `witnessSquareA`. -/
def witnessSquareS : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 3

/-- Discarded singular value matrix `S_perp₀ = diag(1)` for `witnessSquareA`. -/
def witnessSquareSPerp : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Kept right singular vector `V₀ = ![1, 0]` for `witnessSquareA`. -/
def witnessSquareV : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Discarded right singular vector `V_perp₀ = ![0, 1]` for `witnessSquareA`. -/
def witnessSquareVPerp : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Joint intended-domain witness for square `IsTruncatedSVD` (`2 × 2`, `t = 1`, distinct positive
singular values `3 ≠ 1`). -/
theorem squareSVD2x2_isTruncatedSVD :
    IsTruncatedSVD witnessSquareA witnessSquareU witnessSquareS witnessSquareV
      witnessSquareUPerp witnessSquareSPerp witnessSquareVPerp ∧
      Fintype.card (Fin 2) = Fintype.card (Fin 1) + Fintype.card (Fin 1) ∧
      (∀ i, 0 < witnessSquareS i i) ∧
      (∀ i j, witnessSquareSPerp i i ≠ witnessSquareS j j) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessSquareA, witnessSquareU, witnessSquareS, witnessSquareV,
        witnessSquareUPerp, witnessSquareSPerp, witnessSquareVPerp, Matrix.mul_apply, mul_comm]
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i; fin_cases i; simp [witnessSquareS]
  · intro i; fin_cases i; simp [witnessSquareSPerp]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareU, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareV, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareUPerp, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareVPerp, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareUPerp, witnessSquareU, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareU, witnessSquareUPerp, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareVPerp, witnessSquareV, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareV, witnessSquareVPerp, Matrix.mul_apply]
  · intro i; fin_cases i; norm_num [witnessSquareS]
  · intro i j; fin_cases i; fin_cases j; norm_num [witnessSquareSPerp, witnessSquareS]

/-- Concrete `3 × 2` tall complex matrix `diag(4, 2)` padded by a zero row. -/
def witnessTallA : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 4
    else if i = 1 ∧ j = 1 then 2
    else 0

/-- Standard basis column `e_k` in `ℂ^3`. -/
def stdCol3 (k : Fin 3) : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = k then 1 else 0

/-- Kept singular value `diag(4)` for tall/wide `3 × 2` witnesses. -/
def witnessRectS : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 4

/-- Discarded singular value `diag(2)` for tall/wide `3 × 2` witnesses. -/
def witnessRectSPerp : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 2

/-- Joint intended-domain witness for `IsTallTruncatedSVD` (`3 × 2`, `t = 1`) with non-trivial
orthogonal complement `U_top = stdCol3 2`. -/
theorem tallSVD3x2_isTallTruncatedSVD :
    IsTallTruncatedSVD witnessTallA (stdCol3 0) witnessRectS witnessSquareV
      (stdCol3 1) witnessRectSPerp witnessSquareVPerp (stdCol3 2) ∧
      Fintype.card (Fin 3) = Fintype.card (Fin 1) + Fintype.card (Fin 1) + Fintype.card (Fin 1) ∧
      Fintype.card (Fin 2) = Fintype.card (Fin 1) + Fintype.card (Fin 1) ∧
      (∀ i, 0 < witnessRectS i i) ∧
      (∀ i j, witnessRectSPerp i i ≠ witnessRectS j j) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessTallA, stdCol3, witnessRectS, witnessSquareV, witnessRectSPerp,
        witnessSquareVPerp, Matrix.mul_apply]
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i; fin_cases i; simp [witnessRectS]
  · intro i; fin_cases i; simp [witnessRectSPerp]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareV, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareVPerp, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareVPerp, witnessSquareV, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [witnessSquareV, witnessSquareVPerp, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [stdCol3, Matrix.mul_apply]
  · intro i; fin_cases i; norm_num [witnessRectS]
  · intro i j; fin_cases i; fin_cases j; norm_num [witnessRectSPerp, witnessRectS]

/-- Joint intended-domain witness for `IsWideTruncatedSVD` (`2 × 3`, `t = 1`) with non-trivial
right orthogonal complement `V_top = stdCol3 2`. -/
theorem wideSVD2x3_isWideTruncatedSVD :
    IsWideTruncatedSVD witnessTallAᴴ witnessSquareV witnessRectS (stdCol3 0)
      witnessSquareVPerp witnessRectSPerp (stdCol3 1) (stdCol3 2) := by
  obtain ⟨h, _, _, _, _⟩ := tallSVD3x2_isTallTruncatedSVD
  refine ⟨⟨?_, h.1.s_isDiag, h.1.sPerp_isDiag, h.1.s_nonneg, h.1.sPerp_nonneg,
    h.1.v_conjTranspose_mul, h.1.u_conjTranspose_mul, h.1.vPerp_conjTranspose_mul,
    h.1.uPerp_conjTranspose_mul, h.1.vPerp_conjTranspose_mul_v, h.1.v_conjTranspose_mul_vPerp,
    h.1.uPerp_conjTranspose_mul_u, h.1.u_conjTranspose_mul_uPerp⟩,
    h.uTop_conjTranspose_mul, h.uTop_conjTranspose_mul_u, h.uTop_conjTranspose_mul_uPerp,
    h.u_conjTranspose_mul_uTop, h.uPerp_conjTranspose_mul_uTop⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessTallA, stdCol3, witnessRectS, witnessSquareV, witnessRectSPerp,
      witnessSquareVPerp, Matrix.mul_apply]

/-- Concrete `2 × 2` non-Hermitian matrix `[[2, 1], [0, 5]]` with distinct eigenvalues `2 ≠ 5`
and non-orthogonal eigenvectors. -/
def witnessEVDA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 5
    else 0

/-- Kept right eigenvector `xbar = ![2, 0]` normalized so `xbar 0 0 = 2`. -/
def witnessEVDX : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 2 else 0

/-- Discarded right eigenvector `xbar_perp = ![1, 3]` for eigenvalue `5`. -/
def witnessEVDXPerp : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 3

/-- Kept left eigenvector `ybar = ![1/2, -1/6]`. -/
noncomputable def witnessEVDY : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 / 2 else -(1 / 6)

/-- Discarded left eigenvector `ybar_perp = ![0, 1/3]`. -/
noncomputable def witnessEVDYPerp : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else 1 / 3

/-- Kept eigenvalue `diag(2)`. -/
def witnessEVDLam : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ 2

/-- Discarded eigenvalue `diag(5)`. -/
def witnessEVDLamPerp : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ 5

/-- Joint intended-domain witness for non-Hermitian `IsTruncatedEVD` (`2 × 2`, `p = 1`) with
distinct eigenvalues `2 ≠ 5` and non-zero gauge entry `xbar 0 0 = 2`. -/
theorem nonHermitianEVD2x2_isTruncatedEVD :
    IsTruncatedEVD witnessEVDA witnessEVDX witnessEVDLam witnessEVDY
      witnessEVDXPerp witnessEVDLamPerp witnessEVDYPerp ∧
      (∀ i j, witnessEVDLamPerp i i ≠ witnessEVDLam j j) ∧
      witnessEVDX 0 0 ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · ext i j; fin_cases i; fin_cases j
    simp [witnessEVDY, witnessEVDX, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessEVDYPerp, witnessEVDXPerp, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessEVDYPerp, witnessEVDX, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessEVDY, witnessEVDXPerp, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEVDX, witnessEVDY, witnessEVDXPerp, witnessEVDYPerp, Matrix.mul_apply]
    norm_num
  · ext i j; fin_cases i; all_goals
      (fin_cases j
       simp [witnessEVDA, witnessEVDX, witnessEVDLam, Matrix.mul_apply])
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEVDA, witnessEVDXPerp, witnessEVDLamPerp, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  · intro i j; fin_cases i; fin_cases j; norm_num [witnessEVDLamPerp, witnessEVDLam]
  · norm_num [witnessEVDX]

end IntendedDomainWitnesses

section SourceErrataCounterexamples

/-- Counterexample for Section 2.3 (line 338): on the `2 × 2` tSVD `squareSVD2x2_isTruncatedSVD`
with perturbation `dA = diag(1, 0)`, the literal `+` sign in line 338 makes
`1 ⊙ (U1_paper + V1_paperᴴ) = 0`, contradicting `svdSummaryDiagGauge = diag(-i / 3)` from
line 305, whereas the repaired `-` sign (`svdSummaryV1Symm`) matches `svdSummaryDiagGauge`. -/
theorem erratum_line338_plus_sign_fails :
    let dA : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let U1_paper := svdSummaryU1Symm witnessSquareU witnessSquareS witnessSquareV dA
    let V1_paper := invSqDiffKernel (diag witnessSquareS) ⊙
        (witnessSquareS.map Complex.ofReal * witnessSquareUᴴ * dA * witnessSquareV +
          witnessSquareVᴴ * dAᴴ * witnessSquareU * witnessSquareS.map Complex.ofReal) +
      (1 / 2 : ℂ) • svdSummaryDiagGauge witnessSquareU witnessSquareS witnessSquareV dA
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊙ (U1_paper + V1_paperᴴ) ≠
      svdSummaryDiagGauge witnessSquareU witnessSquareS witnessSquareV dA := by
  intro dA U1_paper V1_paper h_eq
  have h0 := svdSquare_paper_plus_gauge_defect witnessSquareU
    squareSVD2x2_isTruncatedSVD.1.s_isDiag witnessSquareV dA
  have h_entry : (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      svdSummaryDiagGauge witnessSquareU witnessSquareS witnessSquareV dA 0 0 :=
    congrArg (fun M ↦ M 0 0) (h0.symm.trans h_eq)
  have h_simp : -Complex.I - Complex.I = (0 : ℂ) := by
    simpa [svdSummaryDiagGauge_def, witnessSquareU, witnessSquareS, witnessSquareV, dA,
      Matrix.mul_apply, Fin.sum_univ_two] using h_entry.symm
  have him := congrArg Complex.im h_simp
  norm_num at him

/-- Counterexample for Section 2.4 (lines 419 and 442): on the `2 × 3` wide tSVD (`n = 2 < m = 3`),
the complement projector `(1 : Matrix (Fin 3) (Fin 3) ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ` has
size `m × m = 3 × 3` (not `n × n = 2 × 2`) and equals `V_top₀ * V_top₀ᴴ ≠ 0`. -/
theorem erratum_line419_442_wide_projector_nonzero :
    (1 : Matrix (Fin 3) (Fin 3) ℂ) - stdCol3 0 * (stdCol3 0)ᴴ - stdCol3 1 * (stdCol3 1)ᴴ ≠ 0 := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h
  simp [stdCol3, Matrix.mul_apply] at h22

/-- Counterexample for Section 2.5 (line 470): on the `2 × 2` tSVD `squareSVD2x2_isTruncatedSVD`
with `dA = ![![0, 1], ![0, 0]]`, the cross block `U₀ * U₀ᴴ * dA * (1 - V₀ * V₀ᴴ)` is non-zero
(entry `(0, 1)` equals `1`), whereas `V_perp₀ : Matrix (Fin 2) (Fin 1) ℂ` has shape `2 × 1` and
cannot left-multiply `(1 - V₀ * V₀ᴴ)` of shape `2 × 2`. -/
theorem erratum_line470_cross_block_nonzero :
    let dA : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    witnessSquareU * witnessSquareUᴴ * dA * ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      witnessSquareV * witnessSquareVᴴ) ≠ 0 := by
  intro dA h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  simp [witnessSquareU, witnessSquareV, dA, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Counterexample for Section 2.5 (lines 504 and 506): on the `3 × 2` tall tSVD
`tallSVD3x2_isTallTruncatedSVD` (`n = 3 > m = 2`), `U_perp₀ * U_perp₀ᴴ ≠ 1 - U₀ * U₀ᴴ`
(violating line 504 without `U_top`), while `U_perp₀ * S_perp₀.map ofReal * V_perp₀ᴴ` equals
`A * ((1 : Matrix (Fin 2) (Fin 2) ℂ) - V₀ * V₀ᴴ)` using `\mathbb{1}_m` (`2 × 2`) rather than
`\mathbb{1}_n` (`3 × 3`, line 506). -/
theorem erratum_line504_506_non_square_projector_fails :
    stdCol3 1 * (stdCol3 1)ᴴ ≠
      (1 : Matrix (Fin 3) (Fin 3) ℂ) - stdCol3 0 * (stdCol3 0)ᴴ ∧
    stdCol3 1 * witnessRectSPerp.map Complex.ofReal * witnessSquareVPerpᴴ =
      witnessTallA * ((1 : Matrix (Fin 2) (Fin 2) ℂ) - witnessSquareV * witnessSquareVᴴ) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h
    simp [stdCol3, Matrix.mul_apply] at h22
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessTallA, stdCol3, witnessRectSPerp, witnessSquareV, witnessSquareVPerp,
        Matrix.mul_apply]

/-- Counterexample for Section 3.2 (line 620): on `nonHermitianEVD2x2_isTruncatedEVD` where
`xbar 0 0 = 2`, taking `dx = ![0, -12]` (`dx 0 0 = 0`, `evdDxTilde2 0 0 = -4`), the unscaled
formula `-(0 + evdDxTilde2 0 0) = 4` gives `xbar 0 0 * 4 + evdDxTilde2 0 0 = 4 ≠ 0` (violating
line 619), whereas `evdDxTilde1_diag_eq` gives `-2` and `2 * (-2) + (-4)` is repaired to `0`. -/
theorem erratum_line620_missing_factor_fails :
    let dx : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 0 else -12
    let t2 := evdDxTilde2 witnessEVDX witnessEVDY dx
    let diag_paper : ℂ :=
      -((1 / witnessEVDX 0 0) *
          (∑ l ∈ Finset.univ.erase (0 : Fin 1),
            witnessEVDX 0 l * evdDxTilde1 witnessEVDY dx l 0) + t2 0 0)
    witnessEVDX 0 0 * diag_paper + t2 0 0 ≠ 0 ∧
      witnessEVDX 0 0 * evdDxTilde1 witnessEVDY dx 0 0 + t2 0 0 = 0 := by
  intro dx t2 diag_paper
  have hrep := evdDxTilde1_diag_eq witnessEVDX witnessEVDY dx (fun _ ↦ 0) (k := 0)
    (by norm_num [witnessEVDX]) (by simp [dx])
  refine ⟨?_, ?_⟩
  · simp [diag_paper, t2, evdDxTilde2_def, witnessEVDX, witnessEVDY, dx, Matrix.mul_apply,
      Fin.sum_univ_two]
    norm_num
  · rw [hrep]
    simp [t2, evdDxTilde2_def, witnessEVDX, witnessEVDY, dx, Matrix.mul_apply, Fin.sum_univ_two]

end SourceErrataCounterexamples

end Papers.arxiv_2511_14651
