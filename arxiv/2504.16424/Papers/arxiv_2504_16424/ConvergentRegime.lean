module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16424.HermitianBlockPartner
public import Papers.arxiv_2504_16424.MatrixContinuedFraction
public import Papers.arxiv_2504_16424.TridiagonalFactorization

import Mathlib.Tactic.LinearCombination

/-!
# Convergent Matrix Continued Fractions and `ℓ²` Resolvent Limit

End-to-end integration of the Hermitian block-tridiagonal partner, UFL resolvent factorization, and
scalar matrix-continued-fraction (MCF) recurrence for complex-symmetric tridiagonal Hamiltonians
(`arXiv:2504.16424`, Subsections 4.1–4.3 and Section 5), together with the complete analysis of the
convergent benchmark model (`\label{spedi}`, Table 1 `\label{pexp3b}`: `α = σ = 1`, `β = 4`,
`γ = 1 / 2`).

## Main declarations

* `diagBlock2_eq_hermitianMat2`, `offDiagBlock2_eq_hermitianMat2`,
  `blockPartnerBlocks_eq_tridiagMat`,
  `exists_singularValues_complexSymTridiag_eq_iff_det_blockSchurDiag_eq_zero`,
  `blockSchurDiag_const_sub_eq_hermitianMat2`, `blockSchurDiag_const_zero_eq_hermitianMat2`,
  `blockCFSeq_const_zero_eq_inv_hermitianMat2`,
  `blockHermitianPartner_const_sub_smul_inv_zero_block`,
  `exists_singularValues_complexSymTridiag_const_iff_mcfDet_eq_zero`.
* `spediRoot1`–`spediRoot4`, `eval_fixedPointQuartic_spedi`,
  `eval_fixedPointQuartic_spedi_eq_zero_iff`, `spediRoot_strict_order`, `spediRoot_decimal_bounds`,
  `spediFixedPoint1`–`spediFixedPoint4`, `isMcfFixedPoint_spedi_iff`.
* `spediBasin`, `mcfStep_mem_spediBasin`, `abs_mcfStep_spedi_sub_le`, `spediOrbit`,
  `spediOrbit_zero_eq`–`spediOrbit_three_eq`, `isValidMcfOrbit_spediOrbit`,
  `abs_spediOrbit_sub_spediFixedPoint2_le`, `tendsto_spediOrbit`.
* `spediGreenMatrix`, `spediInfPartnerCLM`, `opNorm_offDiagBlock2_mul_spediGreenMatrix_lt`,
  `opNorm_spediGreenMatrix_mul_offDiagBlock2_lt`, `exists_unstable_eigenvector_spediFixedPoint1`,
  `exists_unstable_eigenvector_spediFixedPoint3`, `exists_unstable_eigenvector_spediFixedPoint4`,
  `exists_spedi_infTridiagCLM_resolvent_equiv`, `tendsto_spedi_blockCFSeq_zero`,
  `tendsto_spedi_blockHermitianPartner_inv_zero_block`.

## Source correspondence

* `main.tex`: `\label{matrix}`, Table 1, and `\label{spedi}`
  (lines 1125–1243).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ENNReal Matrix

namespace Papers.arxiv_2504_16424

/-! ### 1. End-to-End Finite Bridge Across Wave 1 Modules -/

/-- Identification of `diagBlock2 β γ` with `hermitianMat2 0 0 β γ`. -/
theorem diagBlock2_eq_hermitianMat2 (β γ : ℝ) : diagBlock2 β γ = hermitianMat2 0 0 β γ := by
  ext ⟨i, _⟩ ⟨j, _⟩; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp
/-- Identification of `offDiagBlock2 α` with `hermitianMat2 0 0 α 0`. -/
theorem offDiagBlock2_eq_hermitianMat2 (α : ℝ) : offDiagBlock2 α = hermitianMat2 0 0 α 0 := by
  ext ⟨i, _⟩ ⟨j, _⟩; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp
/-- `blockPartnerBlocks N α β γ` equals `tridiagMat` built from `diagBlock2` and `offDiagBlock2`. -/
theorem blockPartnerBlocks_eq_tridiagMat (N : ℕ) (α β γ : ℕ → ℝ) :
    blockPartnerBlocks N α β γ = tridiagMat N (fun k ↦ diagBlock2 (β k) (γ k))
      (fun k ↦ offDiagBlock2 (α k)) (fun k ↦ offDiagBlock2 (α k)) := by
  rw [blockPartnerBlocks_def, tridiagMat_def]
/-- Shifting `blockHermitianPartner N α β γ` by `z • 1` flattens the shifted block `tridiagMat`. -/
theorem blockHermitianPartner_sub_smul_eq_comp_tridiagMat (N : ℕ) (α β γ : ℕ → ℝ) (z : ℂ) :
    blockHermitianPartner N α β γ - z • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) =
      (tridiagMat N (fun k ↦ diagBlock2 (β k) (γ k) - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun k ↦ offDiagBlock2 (α k)) (fun k ↦ offDiagBlock2 (α k))).comp
        (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ := by
  rw [blockHermitianPartner_def, blockPartnerBlocks_eq_tridiagMat, comp_tridiagMat_sub_smul]
private lemma isRoot_charpoly_iff_det_sub_smul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (z : ℂ) : M.charpoly.IsRoot z ↔ (M - z • (1 : Matrix ι ι ℂ)).det = 0 := by
  have hscalar : (Matrix.scalar ι z : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, hscalar,
    show z • (1 : Matrix ι ι ℂ) - M = -(M - z • (1 : Matrix ι ι ℂ)) by abel,
    Matrix.det_neg, mul_eq_zero]; simp
/-- **End-to-end singular-value MCF secular theorem.** For `0 < N`, `0 ≤ σ`, and nonsingular
trailing `2 × 2` Schur blocks
(`1 ≤ k < N`), `σ` is a singular value of `complexSymTridiag N α β γ` iff
`(blockSchurDiag ... 0).det = 0`. -/
theorem exists_singularValues_complexSymTridiag_eq_iff_det_blockSchurDiag_eq_zero
    {N : ℕ} (hN : 0 < N) (α β γ : ℕ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSchur : ∀ k, 1 ≤ k → k < N → (blockSchurDiag N (fun j ↦ diagBlock2 (β j) (γ j))
      (fun j ↦ offDiagBlock2 (α j)) (fun j ↦ offDiagBlock2 (α j)) (σ : ℂ) k).det ≠ 0) :
    (∃ i : Fin N, (Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues i = σ) ↔
      (blockSchurDiag N (fun j ↦ diagBlock2 (β j) (γ j))
        (fun j ↦ offDiagBlock2 (α j)) (fun j ↦ offDiagBlock2 (α j)) (σ : ℂ) 0).det = 0 := by
  rw [← isRoot_charpoly_blockHermitianPartner_iff_exists_singularValues_eq N α β γ hσ,
    isRoot_charpoly_iff_det_sub_smul_eq_zero, blockHermitianPartner_sub_smul_eq_comp_tridiagMat,
    det_comp_block_tridiagMat_eq_zero_iff hN hSchur]
/-- **Constant-parameter backward MCF iteration bridge.** When the first `N` iterates of
`mcfStep α σ β γ` from `mcfInit σ β γ` have nonzero `mcfDet`, the `(N - k)`-th `2 × 2` Schur block
of the `(N + 1)`-block constant-parameter partner equals `hermitianMat2 u_k u_k x_k y_k`
(`k ≤ N`). -/
theorem blockSchurDiag_const_sub_eq_hermitianMat2 (N : ℕ) (α σ β γ : ℝ)
    (hdet : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) {k : ℕ} (hk : k ≤ N) :
    blockSchurDiag (N + 1) (fun _ ↦ diagBlock2 β γ)
        (fun _ ↦ offDiagBlock2 α) (fun _ ↦ offDiagBlock2 α) (σ : ℂ) (N - k) =
      let (u, x, y) := (mcfStep α σ β γ)^[k] (mcfInit σ β γ); hermitianMat2 u u x y := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, Function.iterate_zero_apply, blockSchurDiag_def,
      blockCFSeq_of_ge _ _ _ _ (le_refl (N + 1)), Matrix.mul_zero, Matrix.zero_mul, sub_zero,
      diagBlock2_eq_hermitianMat2, hermitianMat2_init_step, mcfInit_def]
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    rw [blockSchurDiag_def, show N - (k + 1) + 1 = N - k by omega,
      blockCFSeq_of_lt _ _ _ _ (by omega : N - k < N + 1), ih hklt.le,
      diagBlock2_eq_hermitianMat2, offDiagBlock2_eq_hermitianMat2, Function.iterate_succ_apply']
    rcases hpk : (mcfStep α σ β γ)^[k] (mcfInit σ β γ) with ⟨uk, xk, yk⟩
    exact hermitianMat2_diag_step α σ β γ uk xk yk (hpk ▸ hdet k hklt)
/-- Top `(0, 0)` Schur block of the `(N + 1)`-block constant-parameter partner via the `N`-th
scalar MCF iterate. -/
theorem blockSchurDiag_const_zero_eq_hermitianMat2 (N : ℕ) (α σ β γ : ℝ)
    (hdet : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) :
    blockSchurDiag (N + 1) (fun _ ↦ diagBlock2 β γ)
        (fun _ ↦ offDiagBlock2 α) (fun _ ↦ offDiagBlock2 α) (σ : ℂ) 0 =
      let (u, x, y) := (mcfStep α σ β γ)^[N] (mcfInit σ β γ); hermitianMat2 u u x y := by
  simpa only [Nat.sub_self] using blockSchurDiag_const_sub_eq_hermitianMat2 N α σ β γ hdet le_rfl
/-- Top continued-fraction matrix `blockCFSeq (N + 1) ... 0` for constant parameters `(α, β, γ)`. -/
theorem blockCFSeq_const_zero_eq_inv_hermitianMat2 (N : ℕ) (α σ β γ : ℝ)
    (hdet : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) :
    blockCFSeq (N + 1) (fun _ ↦ diagBlock2 β γ)
        (fun _ ↦ offDiagBlock2 α) (fun _ ↦ offDiagBlock2 α) (σ : ℂ) 0 =
      (let (u, x, y) := (mcfStep α σ β γ)^[N] (mcfInit σ β γ); hermitianMat2 u u x y)⁻¹ := by
  rw [blockCFSeq_of_lt _ _ _ _ (Nat.succ_pos N),
    blockSchurDiag_const_zero_eq_hermitianMat2 N α σ β γ hdet]
private lemma det_blockSchurDiag_const_ne_zero (N : ℕ) (α σ β γ : ℝ)
    (hdet : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) {j : ℕ}
    (hj : j < N + 1) (hdj : mcfDet ((mcfStep α σ β γ)^[N - j] (mcfInit σ β γ)) ≠ 0) :
    (blockSchurDiag (N + 1) (fun _ ↦ diagBlock2 β γ)
      (fun _ ↦ offDiagBlock2 α) (fun _ ↦ offDiagBlock2 α) (σ : ℂ) j).det ≠ 0 := by
  rw [show j = N - (N - j) by omega,
    blockSchurDiag_const_sub_eq_hermitianMat2 N α σ β γ hdet (by omega)]
  rcases hpk : (mcfStep α σ β γ)^[N - j] (mcfInit σ β γ) with ⟨uk, xk, yk⟩
  rw [det_hermitianMat2, mcfDet4_diag]; exact Complex.ofReal_ne_zero.mpr (hpk ▸ hdj)
/-- Top-left `(0, 0)` `2 × 2` resolvent block of `(blockHermitianPartner (N + 1) ... - σ • 1)⁻¹`
equals `(hermitianMat2 u_N u_N x_N y_N)⁻¹` when all iterates `0 ≤ n ≤ N` have nonzero `mcfDet`. -/
theorem blockHermitianPartner_const_sub_smul_inv_zero_block (N : ℕ) (α σ β γ : ℝ)
    (hdet : ∀ n ≤ N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) :
    Matrix.of (fun r s : Fin 2 ↦
      (blockHermitianPartner (N + 1) (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ γ) -
        (σ : ℂ) • (1 : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ))⁻¹
          ((0 : Fin (N + 1)), r) ((0 : Fin (N + 1)), s)) =
      (let (u, x, y) := (mcfStep α σ β γ)^[N] (mcfInit σ β γ); hermitianMat2 u u x y)⁻¹ := by
  have hdet' : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0 :=
    fun n hn ↦ hdet n hn.le
  rw [blockHermitianPartner_sub_smul_eq_comp_tridiagMat,
    ← blockCFSeq_const_zero_eq_inv_hermitianMat2 N α σ β γ hdet']
  exact comp_block_tridiagMat_inv_zero_block (Nat.succ_pos N) fun j hj ↦
    det_blockSchurDiag_const_ne_zero N α σ β γ hdet' hj (hdet (N - j) (by omega))
/-- Constant-parameter singular-value secular equation via `mcfDet` of the `N`-th MCF iterate. -/
theorem exists_singularValues_complexSymTridiag_const_iff_mcfDet_eq_zero
    (N : ℕ) (α : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (β γ : ℝ)
    (hdet : ∀ n < N, mcfDet ((mcfStep α σ β γ)^[n] (mcfInit σ β γ)) ≠ 0) :
    (∃ i : Fin (N + 1), (Matrix.toEuclideanLin
        (complexSymTridiag (N + 1) (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ γ))).singularValues i = σ) ↔
      mcfDet ((mcfStep α σ β γ)^[N] (mcfInit σ β γ)) = 0 := by
  rw [exists_singularValues_complexSymTridiag_eq_iff_det_blockSchurDiag_eq_zero (Nat.succ_pos N)
      _ _ _ hσ (fun j _ hjN ↦ det_blockSchurDiag_const_ne_zero N α σ β γ hdet hjN
        (hdet (N - j) (by omega))),
    blockSchurDiag_const_zero_eq_hermitianMat2 N α σ β γ hdet]
  rcases (mcfStep α σ β γ)^[N] (mcfInit σ β γ) with ⟨uN, xN, yN⟩
  rw [det_hermitianMat2, mcfDet4_diag, Complex.ofReal_eq_zero]

/-! ### 2. Example 1 (`\label{spedi}`: `α = σ = 1, β = 4, γ = 1 / 2`) — Exact Roots &
Fixed Points -/

/-- First (smallest) real root of `fixedPointQuartic 1 4 (1 / 2)`. -/
def spediRoot1 : ℝ := -1 / 2 - 1 / 12 * √(306 + 6 * √1833)
theorem spediRoot1_def : spediRoot1 = -1 / 2 - 1 / 12 * √(306 + 6 * √1833) := by rfl
/-- Second (unique stable) real root of `fixedPointQuartic 1 4 (1 / 2)`. -/
def spediRoot2 : ℝ := -1 / 2 - 1 / 12 * √(306 - 6 * √1833)
theorem spediRoot2_def : spediRoot2 = -1 / 2 - 1 / 12 * √(306 - 6 * √1833) := by rfl
/-- Third real root of `fixedPointQuartic 1 4 (1 / 2)`. -/
def spediRoot3 : ℝ := -1 / 2 + 1 / 12 * √(306 - 6 * √1833)
theorem spediRoot3_def : spediRoot3 = -1 / 2 + 1 / 12 * √(306 - 6 * √1833) := by rfl
/-- Fourth (largest) real root of `fixedPointQuartic 1 4 (1 / 2)`. -/
def spediRoot4 : ℝ := -1 / 2 + 1 / 12 * √(306 + 6 * √1833)
theorem spediRoot4_def : spediRoot4 = -1 / 2 + 1 / 12 * √(306 + 6 * √1833) := by rfl
private lemma spedi_radicand_minus_pos : 0 < 306 - 6 * √(1833 : ℝ) := by
  have hsq : (6 * √(1833 : ℝ)) ^ 2 < 306 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  nlinarith [Real.sqrt_nonneg 1833]
private lemma spedi_radicand_plus_pos : 0 < 306 + 6 * √(1833 : ℝ) := by positivity
/-- Exact linear-factor decomposition of `fixedPointQuartic 1 4 (1 / 2)` over `ℝ`. -/
theorem eval_fixedPointQuartic_spedi (u : ℝ) :
    (fixedPointQuartic 1 4 (1 / 2)).eval u =
      -3 * (u - spediRoot1) * (u - spediRoot2) * (u - spediRoot3) * (u - spediRoot4) := by
  rw [eval_fixedPointQuartic_biquadratic, spediRoot1_def, spediRoot2_def, spediRoot3_def,
    spediRoot4_def]
  set sp := √(306 + 6 * √(1833 : ℝ)); set sm := √(306 - 6 * √(1833 : ℝ))
  have hsp2 : sp ^ 2 = 306 + 6 * √(1833 : ℝ) := Real.sq_sqrt spedi_radicand_plus_pos.le
  have hsm2 : sm ^ 2 = 306 - 6 * √(1833 : ℝ) := Real.sq_sqrt spedi_radicand_minus_pos.le
  have hs1833 : (√(1833 : ℝ)) ^ 2 = 1833 := Real.sq_sqrt (by positivity)
  have hprod : sp ^ 2 * sm ^ 2 = 27648 := by
    rw [hsp2, hsm2]
    linear_combination -36 * hs1833 + (by norm_num : (306 : ℝ) ^ 2 - 36 * 1833 = 27648)
  have hsum : sp ^ 2 + sm ^ 2 = 612 := by linarith
  linear_combination -((u + 1 / 2) ^ 2 / 48) * hsum + (1 / 6912) * hprod
/-- Classification of all real roots of `fixedPointQuartic 1 4 (1 / 2)`. -/
theorem eval_fixedPointQuartic_spedi_eq_zero_iff (u : ℝ) :
    (fixedPointQuartic 1 4 (1 / 2)).eval u = 0 ↔
      u = spediRoot1 ∨ u = spediRoot2 ∨ u = spediRoot3 ∨ u = spediRoot4 := by
  rw [eval_fixedPointQuartic_spedi]
  simp only [mul_eq_zero, sub_eq_zero, show (-3 : ℝ) ≠ 0 by norm_num, false_or]; tauto
/-- Strict ordering `spediRoot1 < spediRoot2 < spediRoot3 < spediRoot4`. -/
theorem spediRoot_strict_order :
    spediRoot1 < spediRoot2 ∧ spediRoot2 < spediRoot3 ∧ spediRoot3 < spediRoot4 := by
  rw [spediRoot1_def, spediRoot2_def, spediRoot3_def, spediRoot4_def]
  have hsm_pos : 0 < √(306 - 6 * √(1833 : ℝ)) := Real.sqrt_pos.mpr spedi_radicand_minus_pos
  have h1833 : 0 < √(1833 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlt : √(306 - 6 * √(1833 : ℝ)) < √(306 + 6 * √(1833 : ℝ)) :=
    Real.sqrt_lt_sqrt spedi_radicand_minus_pos.le (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma sqrt_Ioo_of_sq {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (h1 : a ^ 2 < y) (h2 : y < b ^ 2) : a < √y ∧ √y < b :=
  ⟨(Real.sqrt_sq ha).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg a) h1),
    (Real.sqrt_lt_sqrt hy h2).trans_eq (Real.sqrt_sq hb)⟩
private lemma spedi_sqrt_plus_bounds :
    12 * (1477093291 / 10 ^ 9 + 1 / 2 : ℝ) < √(306 + 6 * √(1833 : ℝ)) ∧
      √(306 + 6 * √(1833 : ℝ)) < 12 * (1477093293 / 10 ^ 9 + 1 / 2 : ℝ) := by
  set a : ℝ := 12 * (1477093291 / 10 ^ 9 + 1 / 2); set b : ℝ := 12 * (1477093293 / 10 ^ 9 + 1 / 2)
  have hs : (6 * √(1833 : ℝ)) ^ 2 = 65988 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have ha1 : (a ^ 2 - 306) ^ 2 < (6 * √(1833 : ℝ)) ^ 2 ∧ 0 < a ^ 2 - 306 := by
    rw [hs]; dsimp [a]; norm_num
  have hb1 : (6 * √(1833 : ℝ)) ^ 2 < (b ^ 2 - 306) ^ 2 ∧ 0 < b ^ 2 - 306 := by
    rw [hs]; dsimp [b]; norm_num
  exact sqrt_Ioo_of_sq (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    spedi_radicand_plus_pos.le (by nlinarith only [ha1.1, ha1.2, Real.sqrt_nonneg 1833])
    (by nlinarith only [hb1.1, hb1.2, Real.sqrt_nonneg 1833])
private lemma spedi_sqrt_minus_bounds :
    12 * (8403948006 / 10 ^ 11 + 1 / 2 : ℝ) < √(306 - 6 * √(1833 : ℝ)) ∧
      √(306 - 6 * √(1833 : ℝ)) < 12 * (8403948008 / 10 ^ 11 + 1 / 2 : ℝ) := by
  set a : ℝ := 12 * (8403948006 / 10 ^ 11 + 1 / 2); set b : ℝ := 12 * (8403948008 / 10 ^ 11 + 1 / 2)
  have hs : (6 * √(1833 : ℝ)) ^ 2 = 65988 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hb1 : (306 - b ^ 2) ^ 2 < (6 * √(1833 : ℝ)) ^ 2 ∧ 0 < 306 - b ^ 2 := by
    rw [hs]; dsimp [b]; norm_num
  have ha1 : (6 * √(1833 : ℝ)) ^ 2 < (306 - a ^ 2) ^ 2 ∧ 0 < 306 - a ^ 2 := by
    rw [hs]; dsimp [a]; norm_num
  exact sqrt_Ioo_of_sq (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    spedi_radicand_minus_pos.le (by nlinarith only [ha1.1, ha1.2, Real.sqrt_nonneg 1833])
    (by nlinarith only [hb1.1, hb1.2, Real.sqrt_nonneg 1833])
/-- Tight decimal enclosures for all four roots in `\label{spedi}` (matching line 1233). -/
theorem spediRoot_decimal_bounds :
    |spediRoot1 - (-2.477093292)| < 1 / 10 ^ 9 ∧ |spediRoot2 - (-1.084039480)| < 1 / 10 ^ 9 ∧
      |spediRoot3 - 0.08403948007| < 1 / 10 ^ 10 ∧ |spediRoot4 - 1.477093292| < 1 / 10 ^ 9 := by
  obtain ⟨hp_lo, hp_hi⟩ := spedi_sqrt_plus_bounds; obtain ⟨hm_lo, hm_hi⟩ := spedi_sqrt_minus_bounds
  rw [spediRoot1_def, spediRoot2_def, spediRoot3_def, spediRoot4_def]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
/-- First nonsingular MCF fixed-point triple `(u, x, y)` for `\label{spedi}`. -/
def spediFixedPoint1 : ℝ × ℝ × ℝ :=
  (spediRoot1, 4 * spediRoot1 / (2 * spediRoot1 + 1), -(1 / 2) * spediRoot1)
theorem spediFixedPoint1_def : spediFixedPoint1 =
    (spediRoot1, 4 * spediRoot1 / (2 * spediRoot1 + 1), -(1 / 2) * spediRoot1) := by rfl
@[simp, grind =] theorem spediFixedPoint1_fst : spediFixedPoint1.1 = spediRoot1 := by rfl
@[simp, grind =] theorem spediFixedPoint1_snd_fst :
    spediFixedPoint1.2.1 = 4 * spediRoot1 / (2 * spediRoot1 + 1) := by rfl
@[simp, grind =] theorem spediFixedPoint1_snd_snd :
    spediFixedPoint1.2.2 = -(1 / 2) * spediRoot1 := by rfl
/-- Second (unique stable) nonsingular MCF fixed-point triple `(u, x, y)` for `\label{spedi}`. -/
def spediFixedPoint2 : ℝ × ℝ × ℝ :=
  (spediRoot2, 4 * spediRoot2 / (2 * spediRoot2 + 1), -(1 / 2) * spediRoot2)
theorem spediFixedPoint2_def : spediFixedPoint2 =
    (spediRoot2, 4 * spediRoot2 / (2 * spediRoot2 + 1), -(1 / 2) * spediRoot2) := by rfl
@[simp, grind =] theorem spediFixedPoint2_fst : spediFixedPoint2.1 = spediRoot2 := by rfl
@[simp, grind =] theorem spediFixedPoint2_snd_fst :
    spediFixedPoint2.2.1 = 4 * spediRoot2 / (2 * spediRoot2 + 1) := by rfl
@[simp, grind =] theorem spediFixedPoint2_snd_snd :
    spediFixedPoint2.2.2 = -(1 / 2) * spediRoot2 := by rfl
/-- Third nonsingular MCF fixed-point triple `(u, x, y)` for `\label{spedi}`. -/
def spediFixedPoint3 : ℝ × ℝ × ℝ :=
  (spediRoot3, 4 * spediRoot3 / (2 * spediRoot3 + 1), -(1 / 2) * spediRoot3)
theorem spediFixedPoint3_def : spediFixedPoint3 =
    (spediRoot3, 4 * spediRoot3 / (2 * spediRoot3 + 1), -(1 / 2) * spediRoot3) := by rfl
@[simp, grind =] theorem spediFixedPoint3_fst : spediFixedPoint3.1 = spediRoot3 := by rfl
@[simp, grind =] theorem spediFixedPoint3_snd_fst :
    spediFixedPoint3.2.1 = 4 * spediRoot3 / (2 * spediRoot3 + 1) := by rfl
@[simp, grind =] theorem spediFixedPoint3_snd_snd :
    spediFixedPoint3.2.2 = -(1 / 2) * spediRoot3 := by rfl
/-- Fourth nonsingular MCF fixed-point triple `(u, x, y)` for `\label{spedi}`. -/
def spediFixedPoint4 : ℝ × ℝ × ℝ :=
  (spediRoot4, 4 * spediRoot4 / (2 * spediRoot4 + 1), -(1 / 2) * spediRoot4)
theorem spediFixedPoint4_def : spediFixedPoint4 =
    (spediRoot4, 4 * spediRoot4 / (2 * spediRoot4 + 1), -(1 / 2) * spediRoot4) := by rfl
@[simp, grind =] theorem spediFixedPoint4_fst : spediFixedPoint4.1 = spediRoot4 := by rfl
@[simp, grind =] theorem spediFixedPoint4_snd_fst :
    spediFixedPoint4.2.1 = 4 * spediRoot4 / (2 * spediRoot4 + 1) := by rfl
@[simp, grind =] theorem spediFixedPoint4_snd_snd :
    spediFixedPoint4.2.2 = -(1 / 2) * spediRoot4 := by rfl

private lemma isMcfFixedPoint_spedi_of_eval_zero {u : ℝ}
    (hu : (fixedPointQuartic 1 4 (1 / 2)).eval u = 0) :
    IsMcfFixedPoint 1 1 4 (1 / 2) (u, 4 * u / (2 * u + 1), -(1 / 2) * u) := by
  rw [show -(1 / 2 : ℝ) * u = -(1 / 2 * u) / 1 by ring]
  exact isMcfFixedPoint_of_eval_fixedPointQuartic_eq_zero (by norm_num) (by norm_num) hu
private lemma mcfDet_spedi_of_eval_zero {u : ℝ}
    (hu : (fixedPointQuartic 1 4 (1 / 2)).eval u = 0) :
    mcfDet (u, 4 * u / (2 * u + 1), -(1 / 2) * u) = -u / (u + 1) := by
  rw [show -(1 / 2 : ℝ) * u = -(1 / 2 * u) / 1 by ring]
  exact mcfDet_of_eval_fixedPointQuartic_eq_zero (by norm_num) (by norm_num) hu

/-- Exact classification of all nonsingular real MCF fixed points for `\label{spedi}`
(`α = σ = 1`, `β = 4`, `γ = 1 / 2`). -/
theorem isMcfFixedPoint_spedi_iff {p : ℝ × ℝ × ℝ} :
    IsMcfFixedPoint 1 1 4 (1 / 2) p ↔ p = spediFixedPoint1 ∨ p = spediFixedPoint2 ∨
      p = spediFixedPoint3 ∨ p = spediFixedPoint4 := by
  constructor
  · rcases p with ⟨u, x, y⟩; intro h
    obtain ⟨hu, hlin_y, -⟩ := isMcfFixedPoint_one_imp h
    have h2u := two_mul_add_ne_zero_of_eval_fixedPointQuartic_eq_zero (by norm_num) (by norm_num) hu
    have hx_eq : x = 4 * u / (2 * u + 1) := by
      rw [eq_div_iff h2u]; linarith [h.two_mul_add_mul_snd_fst]
    have hy_eq : y = -(1 / 2) * u := by linarith
    subst hx_eq hy_eq
    rcases (eval_fixedPointQuartic_spedi_eq_zero_iff u).mp hu with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rintro (rfl | rfl | rfl | rfl) <;> refine isMcfFixedPoint_spedi_of_eval_zero
      ((eval_fixedPointQuartic_spedi_eq_zero_iff _).mpr ?_) <;> simp

/-! ### 3. Trapping Basin, `1 / 4`-Contraction, Table 1 Orbit & Unique Stability -/

/-- Compact invariant slice in `ℝ³` trapping `mcfInit 1 4 (1 / 2)` and `spediFixedPoint2`. -/
def spediBasin : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-6 / 5) (-1) ∧ p.2.1 ∈ Set.Icc (7 / 2) 4 ∧ p.2.2 = -p.1 / 2}
theorem spediBasin_def : spediBasin =
    {p | p.1 ∈ Set.Icc (-6 / 5) (-1) ∧ p.2.1 ∈ Set.Icc (7 / 2) 4 ∧ p.2.2 = -p.1 / 2} := by rfl
@[simp, grind =] theorem mem_spediBasin_iff {p : ℝ × ℝ × ℝ} : p ∈ spediBasin ↔
    p.1 ∈ Set.Icc (-6 / 5) (-1) ∧ p.2.1 ∈ Set.Icc (7 / 2) 4 ∧ p.2.2 = -p.1 / 2 := Iff.rfl

/-- The initial state `mcfInit 1 4 (1 / 2) = (-1, 4, 1 / 2)` lies in `spediBasin`. -/
theorem mcfInit_mem_spediBasin : mcfInit 1 4 (1 / 2) ∈ spediBasin := by
  rw [mem_spediBasin_iff, mcfInit_fst, mcfInit_snd_fst, mcfInit_snd_snd, Set.mem_Icc, Set.mem_Icc]
  norm_num
/-- The second fixed point `spediFixedPoint2` lies in `spediBasin`. -/
theorem spediFixedPoint2_mem_spediBasin : spediFixedPoint2 ∈ spediBasin := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp spediRoot_decimal_bounds.2.1
  rw [mem_spediBasin_iff, spediFixedPoint2_fst, spediFixedPoint2_snd_fst, spediFixedPoint2_snd_snd,
    Set.mem_Icc, Set.mem_Icc]
  have hden_pos : 0 < -(2 * spediRoot2 + 1) := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, by ring⟩
  · rw [← neg_div_neg_eq (4 * spediRoot2), le_div_iff₀ hden_pos]; linarith
  · rw [← neg_div_neg_eq (4 * spediRoot2), div_le_iff₀ hden_pos]; linarith
/-- `spediFixedPoint1` lies strictly outside `spediBasin`. -/
theorem spediFixedPoint1_notMem_spediBasin : spediFixedPoint1 ∉ spediBasin := fun h ↦ by
  obtain ⟨_, h1_hi⟩ := abs_lt.mp spediRoot_decimal_bounds.1
  have hu := h.1.1; rw [spediFixedPoint1_fst] at hu; linarith
/-- `spediFixedPoint3` lies strictly outside `spediBasin`. -/
theorem spediFixedPoint3_notMem_spediBasin : spediFixedPoint3 ∉ spediBasin := fun h ↦ by
  obtain ⟨h3_lo, _⟩ := abs_lt.mp spediRoot_decimal_bounds.2.2.1
  have hu := h.1.2; rw [spediFixedPoint3_fst] at hu; linarith
/-- `spediFixedPoint4` lies strictly outside `spediBasin`. -/
theorem spediFixedPoint4_notMem_spediBasin : spediFixedPoint4 ∉ spediBasin := fun h ↦ by
  obtain ⟨h4_lo, _⟩ := abs_lt.mp spediRoot_decimal_bounds.2.2.2
  have hu := h.1.2; rw [spediFixedPoint4_fst] at hu; linarith

/-- Uniform determinant bound `mcfDet p ≤ -11` across `spediBasin`. -/
theorem mcfDet_le_of_mem_spediBasin {p : ℝ × ℝ × ℝ} (hp : p ∈ spediBasin) : mcfDet p ≤ -11 := by
  rcases p with ⟨u, x, y⟩; rcases hp with ⟨⟨hu1, hu2⟩, ⟨hx1, hx2⟩, hy⟩
  dsimp only at hu1 hu2 hx1 hx2 hy; rw [mcfDet_mk, hy]
  have hu_sq : u ^ 2 ≤ (6 / 5) ^ 2 := by nlinarith only [hu1, hu2]
  have hx_sq : (7 / 2) ^ 2 ≤ x ^ 2 := by nlinarith only [hx1]
  linarith [show (-u / 2) ^ 2 = u ^ 2 / 4 by ring]
/-- Every point of `spediBasin` has nonzero `mcfDet`. -/
theorem mcfDet_ne_zero_of_mem_spediBasin {p : ℝ × ℝ × ℝ} (hp : p ∈ spediBasin) : mcfDet p ≠ 0 := by
  linarith [mcfDet_le_of_mem_spediBasin hp]
/-- Forward invariance of `spediBasin` under `mcfStep 1 1 4 (1 / 2)`. -/
theorem mcfStep_mem_spediBasin {p : ℝ × ℝ × ℝ} (hp : p ∈ spediBasin) :
    mcfStep 1 1 4 (1 / 2) p ∈ spediBasin := by
  have hd_le : mcfDet p ≤ -11 := mcfDet_le_of_mem_spediBasin hp
  have hnd_pos : 0 < -mcfDet p := by linarith
  rcases hp with ⟨⟨hu1, hu2⟩, ⟨hx1, hx2⟩, hy⟩
  have hlin := mcfStep_linear_invariant 1 1 4 (1 / 2) (p := p) (by linarith)
  have hud : p.1 / mcfDet p = (-p.1) / (-mcfDet p) := (neg_div_neg_eq _ _).symm
  have hxd : p.2.1 / mcfDet p = -(p.2.1 / (-mcfDet p)) := by symm; rw [div_neg, neg_neg]
  have hu_bds : 0 ≤ (-p.1) / (-mcfDet p) ∧ (-p.1) / (-mcfDet p) ≤ 1 / 5 :=
    ⟨div_nonneg (by linarith) hnd_pos.le, (div_le_iff₀ hnd_pos).mpr (by linarith)⟩
  have hx_bds : 0 ≤ p.2.1 / (-mcfDet p) ∧ p.2.1 / (-mcfDet p) ≤ 1 / 2 :=
    ⟨div_nonneg (by linarith) hnd_pos.le, (div_le_iff₀ hnd_pos).mpr (by linarith)⟩
  rw [mem_spediBasin_iff, Set.mem_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by linarith⟩
  · rw [mcfStep_fst, one_pow, one_mul, hud]; linarith
  · rw [mcfStep_fst, one_pow, one_mul, hud]; linarith
  · rw [mcfStep_snd_fst, one_pow, one_mul, hxd]; linarith
  · rw [mcfStep_snd_fst, one_pow, one_mul, hxd]; linarith

/-- Explicit `1 / 4`-Lipschitz contraction of `mcfStep 1 1 4 (1 / 2)` on `spediBasin`. -/
theorem abs_mcfStep_spedi_sub_le {p q : ℝ × ℝ × ℝ} (hp : p ∈ spediBasin) (hq : q ∈ spediBasin) :
    |(mcfStep 1 1 4 (1 / 2) p).1 - (mcfStep 1 1 4 (1 / 2) q).1| +
        |(mcfStep 1 1 4 (1 / 2) p).2.1 - (mcfStep 1 1 4 (1 / 2) q).2.1| ≤
      (1 / 4) * (|p.1 - q.1| + |p.2.1 - q.2.1|) := by
  have hdp_le := mcfDet_le_of_mem_spediBasin hp; have hdq_le := mcfDet_le_of_mem_spediBasin hq
  have hdp_ne : mcfDet p ≠ 0 := by linarith
  have hdq_ne : mcfDet q ≠ 0 := by linarith
  have hprod_ge : 121 ≤ mcfDet p * mcfDet q := by nlinarith only [hdp_le, hdq_le]
  have hprod_pos : 0 < mcfDet p * mcfDet q := by linarith
  rcases p with ⟨u₁, x₁, y₁⟩; rcases q with ⟨u₂, x₂, y₂⟩
  rcases hp with ⟨⟨hu₁_lo, hu₁_hi⟩, ⟨hx₁_lo, hx₁_hi⟩, hy₁⟩
  rcases hq with ⟨⟨hu₂_lo, hu₂_hi⟩, ⟨hx₂_lo, hx₂_hi⟩, hy₂⟩
  dsimp only at hu₁_lo hu₁_hi hx₁_lo hx₁_hi hy₁ hu₂_lo hu₂_hi hx₂_lo hx₂_hi hy₂ ⊢
  set d₁ := mcfDet (u₁, x₁, y₁); set d₂ := mcfDet (u₂, x₂, y₂)
  have hd₁_eq : d₁ = 3 / 4 * u₁ ^ 2 - x₁ ^ 2 := by dsimp [d₁]; rw [mcfDet_mk, hy₁]; ring
  have hd₂_eq : d₂ = 3 / 4 * u₂ ^ 2 - x₂ ^ 2 := by dsimp [d₂]; rw [mcfDet_mk, hy₂]; ring
  have hdiff_u : (mcfStep 1 1 4 (1 / 2) (u₁, x₁, y₁)).1 -
      (mcfStep 1 1 4 (1 / 2) (u₂, x₂, y₂)).1 = (u₂ * d₁ - u₁ * d₂) / (d₁ * d₂) := by
    rw [mcfStep_fst, mcfStep_fst]; change (-1 - 1 ^ 2 * (u₁ / d₁)) - (-1 - 1 ^ 2 * (u₂ / d₂)) = _
    field_simp [hdp_ne, hdq_ne]; ring
  have hdiff_x : (mcfStep 1 1 4 (1 / 2) (u₁, x₁, y₁)).2.1 -
      (mcfStep 1 1 4 (1 / 2) (u₂, x₂, y₂)).2.1 = (x₁ * d₂ - x₂ * d₁) / (d₁ * d₂) := by
    rw [mcfStep_snd_fst, mcfStep_snd_fst]
    change (4 + 1 ^ 2 * (x₁ / d₁)) - (4 + 1 ^ 2 * (x₂ / d₂)) = _; field_simp [hdp_ne, hdq_ne]; ring
  have hc1 : |3 / 4 * u₁ * u₂ + x₁ ^ 2| ≤ 427 / 25 :=
    (abs_of_nonneg (by nlinarith only [hu₁_hi, hu₂_hi, hx₁_lo])).trans_le
      (by nlinarith only [hu₁_lo, hu₁_hi, hu₂_lo, hu₂_hi, hx₁_lo, hx₁_hi])
  have hc2 : |-u₁ * (x₁ + x₂)| ≤ 240 / 25 :=
    (abs_of_nonneg (by nlinarith only [hu₁_hi, hx₁_lo, hx₂_lo])).trans_le
      (by nlinarith only [hu₁_lo, hu₁_hi, hx₁_lo, hx₁_hi, hx₂_lo, hx₂_hi])
  have hc3 : |-(3 / 4 * x₂ * (u₁ + u₂))| ≤ 180 / 25 :=
    (abs_of_nonneg (by nlinarith only [hu₁_hi, hu₂_hi, hx₂_lo])).trans_le
      (by nlinarith only [hu₁_lo, hu₁_hi, hu₂_lo, hu₂_hi, hx₂_lo, hx₂_hi])
  have hc4 : |3 / 4 * u₂ ^ 2 + x₁ * x₂| ≤ 427 / 25 :=
    (abs_of_nonneg (by nlinarith only [hx₁_lo, hx₂_lo])).trans_le
      (by nlinarith only [hu₂_lo, hu₂_hi, hx₁_lo, hx₁_hi, hx₂_lo, hx₂_hi])
  have habs_u : |u₂ * d₁ - u₁ * d₂| ≤ 427 / 25 * |u₁ - u₂| + 240 / 25 * |x₁ - x₂| := by
    rw [show u₂ * d₁ - u₁ * d₂ = (3 / 4 * u₁ * u₂ + x₁ ^ 2) * (u₁ - u₂) +
      (-u₁ * (x₁ + x₂)) * (x₁ - x₂) by rw [hd₁_eq, hd₂_eq]; ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
  have habs_x : |x₁ * d₂ - x₂ * d₁| ≤ 180 / 25 * |u₁ - u₂| + 427 / 25 * |x₁ - x₂| := by
    rw [show x₁ * d₂ - x₂ * d₁ = (-(3 / 4 * x₂ * (u₁ + u₂))) * (u₁ - u₂) +
      (3 / 4 * u₂ ^ 2 + x₁ * x₂) * (x₁ - x₂) by rw [hd₁_eq, hd₂_eq]; ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
  have htot : |u₂ * d₁ - u₁ * d₂| + |x₁ * d₂ - x₂ * d₁| ≤ (121 / 4) * (|u₁ - u₂| + |x₁ - x₂|) := by
    linarith [habs_u, habs_x, abs_nonneg (u₁ - u₂), abs_nonneg (x₁ - x₂)]
  have hnonneg : 0 ≤ |u₁ - u₂| + |x₁ - x₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [hdiff_u, hdiff_x, abs_div, abs_div, abs_of_pos hprod_pos, ← add_div, div_le_iff₀ hprod_pos]
  exact htot.trans (by nlinarith only [hprod_ge, hnonneg])

/-- Forward MCF orbit `(u_n, x_n, y_n)` tabulated in Table 1. -/
def spediOrbit (n : ℕ) : ℝ × ℝ × ℝ := (mcfStep 1 1 4 (1 / 2))^[n] (mcfInit 1 4 (1 / 2))
theorem spediOrbit_def (n : ℕ) :
    spediOrbit n = (mcfStep 1 1 4 (1 / 2))^[n] (mcfInit 1 4 (1 / 2)) := by rfl
@[simp, grind =] theorem spediOrbit_zero : spediOrbit 0 = mcfInit 1 4 (1 / 2) := by rfl
@[simp, grind =] theorem spediOrbit_succ (n : ℕ) :
    spediOrbit (n + 1) = mcfStep 1 1 4 (1 / 2) (spediOrbit n) := by
  rw [spediOrbit_def, spediOrbit_def, Function.iterate_succ_apply']
/-- Table 1 at `n = 0`: `(-1, 4, 1 / 2)`. -/
theorem spediOrbit_zero_eq : spediOrbit 0 = (-1, 4, 1 / 2) := by rw [spediOrbit_zero, mcfInit_def]
/-- Table 1 at `n = 1`: `(-65 / 61, 228 / 61, 65 / 122)`. -/
theorem spediOrbit_one_eq : spediOrbit 1 = (-65 / 61, 228 / 61, 65 / 122) := by
  rw [spediOrbit_succ, spediOrbit_zero_eq, mcfStep_def, mcfDet_mk]; norm_num
/-- Table 1 at `n = 2`: `(-3461 / 3201, 3964 / 1067, 3461 / 6402)`. -/
theorem spediOrbit_two_eq : spediOrbit 2 = (-3461 / 3201, 3964 / 1067, 3461 / 6402) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, spediOrbit_succ, spediOrbit_one_eq, mcfStep_def, mcfDet_mk]
  norm_num
/-- Table 1 iterate `n = 3`. -/
theorem spediOrbit_three_eq :
    spediOrbit 3 = (-179337 / 165493, 614404 / 165493, 179337 / 330986) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, spediOrbit_succ, spediOrbit_two_eq, mcfStep_def, mcfDet_mk]
  norm_num
/-- Every iterate `spediOrbit n` remains inside `spediBasin`. -/
theorem spediOrbit_mem_spediBasin (n : ℕ) : spediOrbit n ∈ spediBasin := by
  induction n with
  | zero => rw [spediOrbit_zero]; exact mcfInit_mem_spediBasin
  | succ k ih => rw [spediOrbit_succ]; exact mcfStep_mem_spediBasin ih
/-- The Table 1 sequence `spediOrbit` is a globally nonsingular valid MCF orbit. -/
theorem isValidMcfOrbit_spediOrbit : IsValidMcfOrbit 1 1 4 (1 / 2) spediOrbit := by
  rw [isValidMcfOrbit_iff]
  exact fun n ↦ ⟨mcfDet_ne_zero_of_mem_spediBasin (spediOrbit_mem_spediBasin n), spediOrbit_succ n⟩
/-- Geometric error bound `(1 / 4) ^ n * (7 / 10)` for `spediOrbit n` converging to
`spediFixedPoint2`. -/
theorem abs_spediOrbit_sub_spediFixedPoint2_le (n : ℕ) :
    |(spediOrbit n).1 - spediFixedPoint2.1| + |(spediOrbit n).2.1 - spediFixedPoint2.2.1| ≤
      (1 / 4) ^ n * (7 / 10) := by
  have hfp : mcfStep 1 1 4 (1 / 2) spediFixedPoint2 = spediFixedPoint2 :=
    (isMcfFixedPoint_iff.mp (isMcfFixedPoint_spedi_iff.mpr (Or.inr (Or.inl rfl)))).2
  induction n with
  | zero =>
    rw [pow_zero, one_mul, spediOrbit_zero_eq]
    rcases spediFixedPoint2_mem_spediBasin with ⟨⟨hu1, hu2⟩, ⟨hx1, hx2⟩, -⟩
    linarith [abs_le.mpr ⟨show -(1 / 5) ≤ (-1 : ℝ) - spediFixedPoint2.1 by linarith, by linarith⟩,
      abs_le.mpr ⟨show -(1 / 2) ≤ (4 : ℝ) - spediFixedPoint2.2.1 by linarith, by linarith⟩]
  | succ k ih =>
    rw [spediOrbit_succ, ← hfp]
    exact (abs_mcfStep_spedi_sub_le (spediOrbit_mem_spediBasin k)
      spediFixedPoint2_mem_spediBasin).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ']; ring))
/-- Convergence of the Table 1 MCF sequence `spediOrbit` to `spediFixedPoint2`. -/
theorem tendsto_spediOrbit : Filter.Tendsto spediOrbit Filter.atTop (nhds spediFixedPoint2) := by
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (7 / 10)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (7 / 10 : ℝ)
  have hu : Filter.Tendsto (fun n : ℕ ↦ (spediOrbit n).1) Filter.atTop (nhds spediFixedPoint2.1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans
        (abs_spediOrbit_sub_spediFixedPoint2_le n)) hzero
  have hx : Filter.Tendsto (fun n : ℕ ↦ (spediOrbit n).2.1) Filter.atTop
      (nhds spediFixedPoint2.2.1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans
        (abs_spediOrbit_sub_spediFixedPoint2_le n)) hzero
  have hy : Filter.Tendsto (fun n : ℕ ↦ (spediOrbit n).2.2) Filter.atTop
      (nhds spediFixedPoint2.2.2) := by
    rw [funext fun n ↦ (spediOrbit_mem_spediBasin n).2.2, spediFixedPoint2_mem_spediBasin.2.2]
    exact (hu.neg).div_const 2
  exact hu.prodMk_nhds (hx.prodMk_nhds hy)

/-! ### 4. Stability of `spediFixedPoint2`, Instability of the Other Three Fixed Points, and
`N = ∞` `ℓ²` Resolvent Convergence -/

private lemma opNorm_toEuclideanLin_le_of_frob_sq_le (M : Matrix (Fin 2) (Fin 2) ℂ) {c : ℝ}
    (hc : 0 ≤ c) (hfrob : ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 ≤ c ^ 2) :
    ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w ↦ ?_
  change ‖Matrix.toEuclideanLin M w‖ ≤ c * ‖w‖
  have hw_sq : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hMw_sq : ‖Matrix.toEuclideanLin M w‖ ^ 2 =
      ‖Matrix.toEuclideanLin M w 0‖ ^ 2 + ‖Matrix.toEuclideanLin M w 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hrow (i : Fin 2) : ‖Matrix.toEuclideanLin M w i‖ ^ 2 ≤
      (‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    have happ : Matrix.toEuclideanLin M w i = M i 0 * w 0 + M i 1 * w 1 := by
      change (M *ᵥ w.ofLp) i = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htri : ‖Matrix.toEuclideanLin M w i‖ ≤ ‖M i 0‖ * ‖w 0‖ + ‖M i 1‖ * ‖w 1‖ := by
      rw [happ]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    nlinarith only [htri, norm_nonneg (Matrix.toEuclideanLin M w i),
      sq_nonneg (‖M i 0‖ * ‖w 1‖ - ‖M i 1‖ * ‖w 0‖)]
  have hsq : ‖Matrix.toEuclideanLin M w‖ ^ 2 ≤ (c * ‖w‖) ^ 2 :=
    (show _ ≤ (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)
      by linarith [hMw_sq, hrow 0, hrow 1]).trans
      ((mul_le_mul_of_nonneg_right hfrob (by positivity)).trans_eq (by rw [← hw_sq, mul_pow]))
  nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanLin M w), mul_nonneg hc (norm_nonneg w)]

private lemma sq_norm_ofReal_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp [sq]

private lemma frob_sq_offDiagBlock2_mul_inv_hermitianMat2 (u x y : ℝ) (hd : mcfDet (u, x, y) ≠ 0) :
    let F := (hermitianMat2 u u x y)⁻¹
    (‖(offDiagBlock2 1 * F) 0 0‖ ^ 2 + ‖(offDiagBlock2 1 * F) 0 1‖ ^ 2 +
        ‖(offDiagBlock2 1 * F) 1 0‖ ^ 2 + ‖(offDiagBlock2 1 * F) 1 1‖ ^ 2 =
      2 * (u ^ 2 + x ^ 2 + y ^ 2) / mcfDet (u, x, y) ^ 2) ∧
    (‖(F * offDiagBlock2 1) 0 0‖ ^ 2 + ‖(F * offDiagBlock2 1) 0 1‖ ^ 2 +
        ‖(F * offDiagBlock2 1) 1 0‖ ^ 2 + ‖(F * offDiagBlock2 1) 1 1‖ ^ 2 =
      2 * (u ^ 2 + x ^ 2 + y ^ 2) / mcfDet (u, x, y) ^ 2) := by
  have hd4 : mcfDet4 u u x y ≠ 0 := by rwa [mcfDet4_diag]
  dsimp only; rw [inv_hermitianMat2 u u x y hd4, mcfDet4_diag]
  set d := mcfDet (u, x, y); set G := ((1 / d : ℝ) : ℂ) • hermitianMat2 u u (-x) (-y)
  have hG00 : G 0 0 = ((u / d : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by simp [G]; ring
  have hG01 : G 0 1 = ((-x / d : ℝ) : ℂ) + Complex.I * ((-y / d : ℝ) : ℂ) := by simp [G]; ring
  have hG10 : G 1 0 = ((-x / d : ℝ) : ℂ) + Complex.I * ((y / d : ℝ) : ℂ) := by simp [G]; ring
  have hG11 : G 1 1 = ((u / d : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by simp [G]; ring
  have hL (i j : Fin 2) : (offDiagBlock2 1 * G) i j = G (1 - i) j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hR (i j : Fin 2) : (G * offDiagBlock2 1) i j = G i (1 - j) := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩ <;> simp only [hL, hR, show (1 : Fin 2) - 0 = 1 by decide,
    show (1 : Fin 2) - 1 = 0 by decide, hG00, hG01, hG10, hG11, sq_norm_ofReal_add_I_mul] <;> ring

/-- Asymptotic `2 × 2` Green's matrix `F_*` at `spediFixedPoint2`. -/
def spediGreenMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  (hermitianMat2 spediFixedPoint2.1 spediFixedPoint2.1
    spediFixedPoint2.2.1 spediFixedPoint2.2.2)⁻¹
theorem spediGreenMatrix_def : spediGreenMatrix =
    (hermitianMat2 spediFixedPoint2.1 spediFixedPoint2.1
      spediFixedPoint2.2.1 spediFixedPoint2.2.2)⁻¹ := by rfl

private lemma spediFixedPoint2_frob_sq_le :
    2 * (spediFixedPoint2.1 ^ 2 + spediFixedPoint2.2.1 ^ 2 + spediFixedPoint2.2.2 ^ 2) /
        mcfDet spediFixedPoint2 ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp spediRoot_decimal_bounds.2.1
  have hu_bds : (-109 / 100 : ℝ) ≤ spediRoot2 ∧ spediRoot2 ≤ -108 / 100 :=
    ⟨by linarith, by linarith⟩
  have hden_pos : 0 < -(2 * spediRoot2 + 1) := by linarith
  have hx_lo : (371 / 100 : ℝ) ≤ spediFixedPoint2.2.1 := by
    rw [spediFixedPoint2_snd_fst, ← neg_div_neg_eq (4 * spediRoot2), le_div_iff₀ hden_pos]; linarith
  have hx_hi : spediFixedPoint2.2.1 ≤ 372 / 100 := by
    rw [spediFixedPoint2_snd_fst, ← neg_div_neg_eq (4 * spediRoot2), div_le_iff₀ hden_pos]; linarith
  have hu_sq : spediRoot2 ^ 2 ≤ (109 / 100) ^ 2 := by nlinarith only [hu_bds.1, hu_bds.2]
  have hx_sq : (371 / 100) ^ 2 ≤ spediFixedPoint2.2.1 ^ 2 ∧
      spediFixedPoint2.2.1 ^ 2 ≤ (372 / 100) ^ 2 :=
    ⟨by nlinarith only [hx_lo], by nlinarith only [hx_lo, hx_hi]⟩
  have hy_sq : spediFixedPoint2.2.2 ^ 2 = spediRoot2 ^ 2 / 4 := by
    rw [spediFixedPoint2_snd_snd]; ring
  have hd_le : mcfDet spediFixedPoint2 ≤ -25 / 2 := by
    rw [show spediFixedPoint2 = (spediFixedPoint2.1, spediFixedPoint2.2.1,
      spediFixedPoint2.2.2) from rfl, mcfDet_mk, hy_sq, spediFixedPoint2_fst]
    linarith [sq_nonneg spediRoot2, hx_sq.1]
  have hd_sq : (25 / 2 : ℝ) ^ 2 ≤ mcfDet spediFixedPoint2 ^ 2 := by nlinarith only [hd_le]
  rw [div_le_iff₀ (by linarith : 0 < mcfDet spediFixedPoint2 ^ 2), spediFixedPoint2_fst, hy_sq]
  linarith [hx_sq.2]

/-- Linear stability of `spediFixedPoint2`: `‖offDiagBlock2 1 * F_*‖ < 1 / 2 < 1`. -/
theorem opNorm_offDiagBlock2_mul_spediGreenMatrix_lt :
    ‖(Matrix.toEuclideanLin (offDiagBlock2 1 * spediGreenMatrix)).toContinuousLinearMap‖ <
      1 / 2 := by
  have hd := mcfDet_ne_zero_of_mem_spediBasin spediFixedPoint2_mem_spediBasin
  have hfrob := (frob_sq_offDiagBlock2_mul_inv_hermitianMat2
    spediFixedPoint2.1 spediFixedPoint2.2.1 spediFixedPoint2.2.2 hd).1
  rw [← spediGreenMatrix_def] at hfrob
  linarith [opNorm_toEuclideanLin_le_of_frob_sq_le _ (by positivity)
    (hfrob.trans_le spediFixedPoint2_frob_sq_le)]
/-- Right-multiplied coupling norm bound `‖F_* * offDiagBlock2 1‖ < 1 / 2 < 1`. -/
theorem opNorm_spediGreenMatrix_mul_offDiagBlock2_lt :
    ‖(Matrix.toEuclideanLin (spediGreenMatrix * offDiagBlock2 1)).toContinuousLinearMap‖ <
      1 / 2 := by
  have hd := mcfDet_ne_zero_of_mem_spediBasin spediFixedPoint2_mem_spediBasin
  have hfrob := (frob_sq_offDiagBlock2_mul_inv_hermitianMat2
    spediFixedPoint2.1 spediFixedPoint2.2.1 spediFixedPoint2.2.2 hd).2
  rw [← spediGreenMatrix_def] at hfrob
  linarith [opNorm_toEuclideanLin_le_of_frob_sq_le _ (by positivity)
    (hfrob.trans_le spediFixedPoint2_frob_sq_le)]

private def spediEigenvec (s : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ((s / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)
private lemma exists_unstable_eigenvector_of_slice {p : ℝ × ℝ × ℝ} {s : ℝ}
    (hs : s ^ 2 = 3) (hy : p.2.2 = -(1 / 2) * p.1) (hd : mcfDet p ≠ 0)
    (hμ : 2 < (-p.2.1 + s / 2 * p.1) / mcfDet p) :
    let F := (hermitianMat2 p.1 p.1 p.2.1 p.2.2)⁻¹
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (μ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      v ≠ 0 ∧ 2 < |μ| ∧ Matrix.toEuclideanLin (offDiagBlock2 1 * F) v = (μ : ℂ) • v ∧
      X.IsHermitian ∧ X ≠ 0 ∧ 4 < μ ^ 2 ∧
      offDiagBlock2 1 * F * X * F * offDiagBlock2 1 = ((μ ^ 2 : ℝ) : ℂ) • X := by
  rcases p with ⟨u, x, y⟩; dsimp only at hy hd hμ ⊢
  set d := mcfDet (u, x, y); have hd4 : mcfDet4 u u x y ≠ 0 := by rwa [mcfDet4_diag]
  set F := (hermitianMat2 u u x y)⁻¹; set M := offDiagBlock2 1 * F
  set v := spediEigenvec s; set μ := (-x + s / 2 * u) / d
  set X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ v i * star (v j)
  have hF_eq : F = ((1 / d : ℝ) : ℂ) • hermitianMat2 u u (-x) (-y) := by
    dsimp only [F]; rw [inv_hermitianMat2 u u x y hd4, mcfDet4_diag]
  have hMv : M *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
    ext ⟨i, hi⟩; have hsC : (s : ℂ) ^ 2 = 3 := by exact_mod_cast hs
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    match i with
    | 0 =>
      change (M *ᵥ v.ofLp) 0 = (μ : ℂ) * v 0
      simp only [M, hF_eq, v, spediEigenvec, μ, hy, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply, offDiagBlock2_zero_zero, offDiagBlock2_zero_one, Matrix.smul_apply,
        hermitianMat2_apply_one_zero, hermitianMat2_apply_one_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp [hdC]; ring
    | 1 =>
      change (M *ᵥ v.ofLp) 1 = (μ : ℂ) * v 1
      simp only [M, hF_eq, v, spediEigenvec, μ, hy, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply, offDiagBlock2_one_zero, offDiagBlock2_one_one, Matrix.smul_apply,
        hermitianMat2_apply_zero_zero, hermitianMat2_apply_zero_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp [hdC]; linear_combination (u : ℂ) * Complex.I_sq - (u : ℂ) * hsC
  have hF_herm : Fᴴ = F := by
    rw [hF_eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hermitianMat2_isHermitian u u (-x) (-y)).eq]
  have hM_herm : Mᴴ = F * offDiagBlock2 1 := by
    rw [Matrix.conjTranspose_mul, offDiagBlock2_conjTranspose, hF_herm]
  have hX_herm : X.IsHermitian := by ext i j; simp [X, Matrix.conjTranspose_apply, mul_comm]
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h)
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have h00 : X 0 0 = 0 := congrFun (congrFun h0 0) 0; simp [X, v, spediEigenvec] at h00
  have hMXM : M * X * Mᴴ = ((μ ^ 2 : ℝ) : ℂ) • X := by
    ext i j
    have h1 : M i 0 * v 0 + M i 1 * v 1 = (μ : ℂ) * v i := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMv i
    have h2 : M j 0 * v 0 + M j 1 * v 1 = (μ : ℂ) * v j := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMv j
    have hrow : (M * X * Mᴴ) i j =
        (M i 0 * v 0 + M i 1 * v 1) * star (M j 0 * v 0 + M j 1 * v 1) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, X,
        Matrix.of_apply, star_add, star_mul]; ring
    rw [hrow, h1, h2]; simp only [X, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, sq]; ring
  refine ⟨v, μ, X, hv_ne, lt_of_lt_of_le hμ (le_abs_self μ), (WithLp.ofLp_injective 2) hMv,
    hX_herm, hX_ne, by nlinarith only [hμ], ?_⟩
  simpa only [M, hM_herm, Matrix.mul_assoc] using hMXM

private lemma sqrt_three_gt : (173 / 100 : ℝ) < √3 :=
  (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 173 / 100)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num))
private lemma exists_unstable_eigenvector_of_pos_spediRoot {u : ℝ} (hu_pos : 0 < u)
    (hu0 : (fixedPointQuartic 1 4 (1 / 2)).eval u = 0) :
    let p := (u, 4 * u / (2 * u + 1), -(1 / 2) * u)
    let F := (hermitianMat2 p.1 p.1 p.2.1 p.2.2)⁻¹
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (μ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      v ≠ 0 ∧ 2 < |μ| ∧ Matrix.toEuclideanLin (offDiagBlock2 1 * F) v = (μ : ℂ) • v ∧
      X.IsHermitian ∧ X ≠ 0 ∧ 4 < μ ^ 2 ∧
      offDiagBlock2 1 * F * X * F * offDiagBlock2 1 = ((μ ^ 2 : ℝ) : ℂ) • X := by
  set p := (u, 4 * u / (2 * u + 1), -(1 / 2) * u)
  have hd_eq : mcfDet p = -u / (u + 1) := mcfDet_spedi_of_eval_zero hu0
  have h1 : 0 < u + 1 := by linarith
  have h2 : 0 < 2 * u + 1 := by linarith
  have hd_neg : mcfDet p < 0 := by rw [hd_eq]; exact div_neg_of_neg_of_pos (by linarith) h1
  have h2d : 2 * (-mcfDet p) < p.2.1 := by
    rw [hd_eq, neg_div, neg_neg, ← mul_div_assoc]
    change 2 * u / (u + 1) < 4 * u / (2 * u + 1)
    rw [div_lt_div_iff₀ h1 h2]; nlinarith only [hu_pos]
  have hs_pos : 0 < √3 / 2 * u := mul_pos (by positivity) hu_pos
  have hμ : 2 < (-p.2.1 + -√3 / 2 * p.1) / mcfDet p := by
    rw [← neg_div_neg_eq (-p.2.1 + -√3 / 2 * p.1) (mcfDet p), lt_div_iff₀ (by linarith)]
    change 2 * -mcfDet p < -(-p.2.1 + -√3 / 2 * u); linarith
  exact exists_unstable_eigenvector_of_slice (by rw [neg_sq, Real.sq_sqrt (by positivity)]) rfl
    hd_neg.ne hμ

/-- Linear instability of `spediFixedPoint1`: `offDiagBlock2 1 * F₁` has an eigenvector with real
eigenvalue `|μ| > 2`, and `X ↦ B F₁ X F₁ B` has a nonzero Hermitian eigenmatrix with `μ ^ 2 > 4`. -/
theorem exists_unstable_eigenvector_spediFixedPoint1 :
    let F := (hermitianMat2 spediFixedPoint1.1 spediFixedPoint1.1
      spediFixedPoint1.2.1 spediFixedPoint1.2.2)⁻¹
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (μ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      v ≠ 0 ∧ 2 < |μ| ∧ Matrix.toEuclideanLin (offDiagBlock2 1 * F) v = (μ : ℂ) • v ∧
      X.IsHermitian ∧ X ≠ 0 ∧ 4 < μ ^ 2 ∧
      offDiagBlock2 1 * F * X * F * offDiagBlock2 1 = ((μ ^ 2 : ℝ) : ℂ) • X := by
  have hd_eq : mcfDet spediFixedPoint1 = -spediRoot1 / (spediRoot1 + 1) :=
    mcfDet_spedi_of_eval_zero ((eval_fixedPointQuartic_spedi_eq_zero_iff _).mpr (Or.inl rfl))
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp spediRoot_decimal_bounds.1; have hs3 := sqrt_three_gt
  have hd_neg : mcfDet spediFixedPoint1 < 0 := by
    rw [hd_eq]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hd_gt : -17 / 10 < mcfDet spediFixedPoint1 := by
    rw [hd_eq, ← neg_div_neg_eq (-spediRoot1) (spediRoot1 + 1), neg_neg,
      lt_div_iff₀ (by linarith)]; linarith
  have hx_gt : (5 / 2 : ℝ) < spediFixedPoint1.2.1 := by
    rw [spediFixedPoint1_snd_fst, ← neg_div_neg_eq (4 * spediRoot1) (2 * spediRoot1 + 1),
      lt_div_iff₀ (by linarith)]; linarith
  have hμ :
      2 < (-spediFixedPoint1.2.1 + √3 / 2 * spediFixedPoint1.1) / mcfDet spediFixedPoint1 := by
    rw [spediFixedPoint1_fst,
      ← neg_div_neg_eq (-spediFixedPoint1.2.1 + √3 / 2 * spediRoot1) (mcfDet spediFixedPoint1),
      lt_div_iff₀ (by linarith)]; nlinarith only [hu_lo, hu_hi, hs3, hd_gt, hx_gt]
  exact exists_unstable_eigenvector_of_slice (Real.sq_sqrt (by positivity)) rfl hd_neg.ne hμ
/-- Linear instability of `spediFixedPoint3`: `offDiagBlock2 1 * F₃` has an eigenvector with real
eigenvalue `|μ| > 2`, and `X ↦ B F₃ X F₃ B` has a nonzero Hermitian eigenmatrix with `μ ^ 2 > 4`. -/
theorem exists_unstable_eigenvector_spediFixedPoint3 :
    let F := (hermitianMat2 spediFixedPoint3.1 spediFixedPoint3.1
      spediFixedPoint3.2.1 spediFixedPoint3.2.2)⁻¹
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (μ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      v ≠ 0 ∧ 2 < |μ| ∧ Matrix.toEuclideanLin (offDiagBlock2 1 * F) v = (μ : ℂ) • v ∧
      X.IsHermitian ∧ X ≠ 0 ∧ 4 < μ ^ 2 ∧
      offDiagBlock2 1 * F * X * F * offDiagBlock2 1 = ((μ ^ 2 : ℝ) : ℂ) • X := by
  obtain ⟨hu_lo, _⟩ := abs_lt.mp spediRoot_decimal_bounds.2.2.1
  exact exists_unstable_eigenvector_of_pos_spediRoot (by linarith)
    ((eval_fixedPointQuartic_spedi_eq_zero_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
/-- Linear instability of `spediFixedPoint4`: `offDiagBlock2 1 * F₄` has an eigenvector with real
eigenvalue `|μ| > 2`, and `X ↦ B F₄ X F₄ B` has a nonzero Hermitian eigenmatrix with `μ ^ 2 > 4`. -/
theorem exists_unstable_eigenvector_spediFixedPoint4 :
    let F := (hermitianMat2 spediFixedPoint4.1 spediFixedPoint4.1
      spediFixedPoint4.2.1 spediFixedPoint4.2.2)⁻¹
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (μ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      v ≠ 0 ∧ 2 < |μ| ∧ Matrix.toEuclideanLin (offDiagBlock2 1 * F) v = (μ : ℂ) • v ∧
      X.IsHermitian ∧ X ≠ 0 ∧ 4 < μ ^ 2 ∧
      offDiagBlock2 1 * F * X * F * offDiagBlock2 1 = ((μ ^ 2 : ℝ) : ℂ) • X := by
  obtain ⟨hu_lo, _⟩ := abs_lt.mp spediRoot_decimal_bounds.2.2.2
  exact exists_unstable_eigenvector_of_pos_spediRoot (by linarith)
    ((eval_fixedPointQuartic_spedi_eq_zero_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))))

/-- Uniform operator-norm bound for the constant `2 × 2` blocks of `\label{spedi}`. -/
theorem spedi_blocks_bdd :
    ∃ M : ℝ, ∀ k : ℕ,
      ‖(fun _ : ℕ ↦ (Matrix.toEuclideanLin (diagBlock2 4 (1 / 2))).toContinuousLinearMap) k‖ ≤ M ∧
      ‖(fun _ : ℕ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap) k‖ ≤ M ∧
      ‖(fun _ : ℕ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap) k‖ ≤ M :=
  ⟨max ‖(Matrix.toEuclideanLin (diagBlock2 4 (1 / 2))).toContinuousLinearMap‖
    ‖(Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap‖,
    fun _ ↦ ⟨le_max_left _ _, le_max_right _ _, le_max_right _ _⟩⟩
/-- Bounded infinite-dimensional block-tridiagonal partner on `ℓ²(ℕ; ℂ²)` for `\label{spedi}`. -/
def spediInfPartnerCLM :
    lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2 →L[ℂ]
      lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2 :=
  infTridiagCLM (fun _ ↦ (Matrix.toEuclideanLin (diagBlock2 4 (1 / 2))).toContinuousLinearMap)
    (fun _ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap)
    (fun _ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap) spedi_blocks_bdd
theorem spediInfPartnerCLM_def : spediInfPartnerCLM =
    infTridiagCLM (fun _ ↦ (Matrix.toEuclideanLin (diagBlock2 4 (1 / 2))).toContinuousLinearMap)
      (fun _ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap)
      (fun _ ↦ (Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap)
      spedi_blocks_bdd := by rfl
/-- `spediInfPartnerCLM` agrees coordinatewise with `blockPartnerFormalDiff` on `ℓ²(ℕ; ℂ²)`. -/
@[simp, grind =]
theorem spediInfPartnerCLM_apply (Ψ : lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2) (k : ℕ) :
    spediInfPartnerCLM Ψ k = blockPartnerFormalDiff (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1 / 2)
      (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) k := by
  rw [spediInfPartnerCLM_def]; cases k <;> simp [infTridiagCLM_apply_zero, infTridiagCLM_apply_succ]

private lemma toContinuousLinearMap_toEuclideanLin_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Matrix.toEuclideanLin P).toContinuousLinearMap).comp
      ((Matrix.toEuclideanLin Q).toContinuousLinearMap) =
      (Matrix.toEuclideanLin (P * Q)).toContinuousLinearMap := by
  ext v i; change (P *ᵥ (Q *ᵥ v.ofLp)) i = ((P * Q) *ᵥ v.ofLp) i; rw [Matrix.mulVec_mulVec]
private lemma toContinuousLinearMap_toEuclideanLin_one :
    (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i; change ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v.ofLp) i = v i; rw [Matrix.one_mulVec]

/-- **Infinite-dimensional (`N = ∞`) `ℓ²` resolvent equivalence for `\label{spedi}`.** The operator
`spediInfPartnerCLM - (1 : ℂ) • id` admits a continuous linear equivalence `R_equiv` whose inverse
acts on site `0` via `(Matrix.toEuclideanLin spediGreenMatrix).toContinuousLinearMap`. -/
theorem exists_spedi_infTridiagCLM_resolvent_equiv :
    ∃ R_equiv : lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2 ≃L[ℂ]
        lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2,
      R_equiv.toContinuousLinearMap = spediInfPartnerCLM -
        (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2) ∧
      ∀ v : EuclideanSpace ℂ (Fin 2), (R_equiv.symm (lp.single 2 0 v)) 0 =
        (Matrix.toEuclideanLin spediGreenMatrix).toContinuousLinearMap v := by
  let D_mat := hermitianMat2 spediFixedPoint2.1 spediFixedPoint2.1
    spediFixedPoint2.2.1 spediFixedPoint2.2.2
  let D_CLM := (Matrix.toEuclideanLin D_mat).toContinuousLinearMap
  let F_CLM := (Matrix.toEuclideanLin spediGreenMatrix).toContinuousLinearMap
  have hfp : IsMcfFixedPoint 1 1 4 (1 / 2) spediFixedPoint2 :=
    isMcfFixedPoint_spedi_iff.mpr (Or.inr (Or.inl rfl))
  have hd4 : mcfDet4 spediFixedPoint2.1 spediFixedPoint2.1
      spediFixedPoint2.2.1 spediFixedPoint2.2.2 ≠ 0 := by
    rw [mcfDet4_diag]; exact (isMcfFixedPoint_iff.mp hfp).1
  have hmat_fp : diagBlock2 4 (1 / 2) - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      offDiagBlock2 1 * (spediGreenMatrix * offDiagBlock2 1) = D_mat := by
    rw [← Matrix.mul_assoc, diagBlock2_eq_hermitianMat2, offDiagBlock2_eq_hermitianMat2,
      spediGreenMatrix_def]
    exact ((hermitianMat2_fixedPoint_iff_isMcfFixedPoint 1 1 4 (1 / 2)
      spediFixedPoint2.1 spediFixedPoint2.2.1 spediFixedPoint2.2.2).mpr hfp).2
  have hD : ∀ _ : ℕ, D_CLM = (Matrix.toEuclideanLin (diagBlock2 4 (1 / 2))).toContinuousLinearMap -
      (1 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) -
      ((Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap).comp
        (F_CLM.comp ((Matrix.toEuclideanLin (offDiagBlock2 1)).toContinuousLinearMap)) := fun _ ↦ by
    dsimp only [F_CLM]; rw [toContinuousLinearMap_toEuclideanLin_mul,
      toContinuousLinearMap_toEuclideanLin_mul]; ext v i
    have hv : (D_mat *ᵥ v.ofLp) i = ((diagBlock2 4 (1 / 2) - (1 : ℂ) • 1 -
        offDiagBlock2 1 * (spediGreenMatrix * offDiagBlock2 1)) *ᵥ v.ofLp) i := by rw [hmat_fp]
    simpa [D_CLM, Matrix.sub_mulVec, Matrix.smul_mulVec] using hv
  rw [spediInfPartnerCLM_def]
  exact exists_infTridiagCLM_resolvent_equiv spedi_blocks_bdd
    ⟨max ‖F_CLM‖ ‖D_CLM‖, fun _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩ hD
    (fun _ ↦ by dsimp only [D_CLM, F_CLM]; rw [toContinuousLinearMap_toEuclideanLin_mul,
      spediGreenMatrix_def, hermitianMat2_mul_inv _ _ _ _ hd4,
      toContinuousLinearMap_toEuclideanLin_one])
    (fun _ ↦ by dsimp only [D_CLM, F_CLM]; rw [toContinuousLinearMap_toEuclideanLin_mul,
      spediGreenMatrix_def, inv_mul_hermitianMat2 _ _ _ _ hd4,
      toContinuousLinearMap_toEuclideanLin_one])
    ⟨1 / 2, by norm_num,
      fun _ ↦ by dsimp only [F_CLM]; rw [toContinuousLinearMap_toEuclideanLin_mul]
                 exact opNorm_offDiagBlock2_mul_spediGreenMatrix_lt.le,
      fun _ ↦ by dsimp only [F_CLM]; rw [toContinuousLinearMap_toEuclideanLin_mul]
                 exact opNorm_spediGreenMatrix_mul_offDiagBlock2_lt.le⟩
private lemma hermitianMat2_eq_basis_sum (u v x y : ℝ) :
    hermitianMat2 u v x y = (u : ℂ) • hermitianMat2 1 0 0 0 + (v : ℂ) • hermitianMat2 0 1 0 0 +
      (x : ℂ) • hermitianMat2 0 0 1 0 + (y : ℂ) • hermitianMat2 0 0 0 1 := by
  ext ⟨i, _⟩ ⟨j, _⟩; match i, j with
  | 0, 0 | 1, 1 => simp | 0, 1 | 1, 0 => simp [mul_comm, sub_eq_add_neg]
private lemma tendsto_hermitianMat2 {u v x y : ℕ → ℝ} {u₀ v₀ x₀ y₀ : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds u₀)) (hv : Filter.Tendsto v Filter.atTop (nhds v₀))
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) (hy : Filter.Tendsto y Filter.atTop (nhds y₀)) :
    Filter.Tendsto (fun n ↦ hermitianMat2 (u n) (v n) (x n) (y n))
      Filter.atTop (nhds (hermitianMat2 u₀ v₀ x₀ y₀)) := by
  have hc {f : ℕ → ℝ} {a : ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds a)) :
      Filter.Tendsto (fun n ↦ (f n : ℂ)) Filter.atTop (nhds (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hf
  rw [funext fun n ↦ hermitianMat2_eq_basis_sum (u n) (v n) (x n) (y n),
    hermitianMat2_eq_basis_sum u₀ v₀ x₀ y₀]
  exact (((hc hu).smul_const _).add ((hc hv).smul_const _)).add
    ((hc hx).smul_const _) |>.add ((hc hy).smul_const _)
private lemma tendsto_spediOrbit_inv_hermitianMat2 :
    Filter.Tendsto (fun N : ℕ ↦ (hermitianMat2 (spediOrbit N).1 (spediOrbit N).1
      (spediOrbit N).2.1 (spediOrbit N).2.2)⁻¹) Filter.atTop (nhds spediGreenMatrix) := by
  have hu := continuous_fst.continuousAt.tendsto.comp tendsto_spediOrbit
  have hx := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp tendsto_spediOrbit
  have hy := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp tendsto_spediOrbit
  have hdet_tendsto : Filter.Tendsto (fun N : ℕ ↦ mcfDet (spediOrbit N)) Filter.atTop
      (nhds (mcfDet spediFixedPoint2)) := by
    rw [funext fun N ↦ mcfDet_def (spediOrbit N), mcfDet_def]
    exact ((hu.pow 2).sub (hx.pow 2)).sub (hy.pow 2)
  have hd_fp := mcfDet_ne_zero_of_mem_spediBasin spediFixedPoint2_mem_spediBasin
  have hd_fp4 : mcfDet4 spediFixedPoint2.1 spediFixedPoint2.1
      spediFixedPoint2.2.1 spediFixedPoint2.2.2 ≠ 0 := by rwa [mcfDet4_diag]
  rw [spediGreenMatrix_def, inv_hermitianMat2 _ _ _ _ hd_fp4, mcfDet4_diag]
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div hdet_tendsto hd_fp)).smul
      (tendsto_hermitianMat2 hu hu hx.neg hy.neg)).congr fun N ↦ ?_
  have hdN : mcfDet4 (spediOrbit N).1 (spediOrbit N).1
      (spediOrbit N).2.1 (spediOrbit N).2.2 ≠ 0 := by
    rw [mcfDet4_diag]; exact mcfDet_ne_zero_of_mem_spediBasin (spediOrbit_mem_spediBasin N)
  rw [inv_hermitianMat2 _ _ _ _ hdN, mcfDet4_diag]
  simp only [Function.comp_apply, Pi.div_apply, Prod.mk.eta]
/-- **Finite-to-infinite MCF convergence.** As `N → ∞`, the
`(N + 1)`-truncation top `2 × 2` continued-fraction Green's matrices `blockCFSeq (N + 1) ... 0`
converge in `Matrix (Fin 2) (Fin 2) ℂ` to `spediGreenMatrix`. -/
theorem tendsto_spedi_blockCFSeq_zero :
    Filter.Tendsto (fun N : ℕ ↦ blockCFSeq (N + 1) (fun _ ↦ diagBlock2 4 (1 / 2))
      (fun _ ↦ offDiagBlock2 1) (fun _ ↦ offDiagBlock2 1) (1 : ℂ) 0)
      Filter.atTop (nhds spediGreenMatrix) :=
  tendsto_spediOrbit_inv_hermitianMat2.congr fun N ↦ by
    simpa only [Complex.ofReal_one, ← spediOrbit_def] using
      (blockCFSeq_const_zero_eq_inv_hermitianMat2 N 1 1 4 (1 / 2) fun n _ ↦
        mcfDet_ne_zero_of_mem_spediBasin (spediOrbit_mem_spediBasin n)).symm
/-- As `N → ∞`, the top-left `(0, 0)` `2 × 2` resolvent block of the finite `(N + 1)`-site
Hermitian block partner `(blockHermitianPartner (N + 1) ... - 1)⁻¹` converges to
`spediGreenMatrix`. -/
theorem tendsto_spedi_blockHermitianPartner_inv_zero_block :
    Filter.Tendsto (fun N : ℕ ↦ Matrix.of (fun r s : Fin 2 ↦
      (blockHermitianPartner (N + 1) (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1 / 2) -
        (1 : ℂ) • (1 : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ))⁻¹
          ((0 : Fin (N + 1)), r) ((0 : Fin (N + 1)), s)))
      Filter.atTop (nhds spediGreenMatrix) :=
  tendsto_spediOrbit_inv_hermitianMat2.congr fun N ↦ by
    simpa only [Complex.ofReal_one, ← spediOrbit_def] using
      (blockHermitianPartner_const_sub_smul_inv_zero_block N 1 1 4 (1 / 2) fun n _ ↦
        mcfDet_ne_zero_of_mem_spediBasin (spediOrbit_mem_spediBasin n)).symm

end Papers.arxiv_2504_16424
end
