module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Papers.arxiv_2503_07965.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Linear Gardner Energy and Special Linear Trace Minimization

This module formalizes Section 2.1 of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`,
*On Minimizing Phase Space Energies*), solving the trace minimization problem over `SL(2n)` and
deriving the closed-form formula and attainment characterization for the linear Gardner energy
`E_{SL(2n)}`.

## Main declarations

* `Papers.arxiv_2503_07965.exists_mem_specialOrthogonalGroup_diagonal` and
  `Papers.arxiv_2503_07965.exists_mem_specialOrthogonalGroup_diagonal_posDef`: special
  orthogonal (`SO`) diagonalization of symmetric and positive definite real matrices.
* `Papers.arxiv_2503_07965.trace_conj_specialOrthogonal_eq_diagonal`,
  `Papers.arxiv_2503_07965.trace_diagonal_mul_eq_mul_transpose_self`,
  `Papers.arxiv_2503_07965.posDef_root_mul_transpose_self`, and
  `Papers.arxiv_2503_07965.det_root_mul_transpose_self`: trace reduction and matrix-root
  factorization `X = Y Yᵀ` with `Y = D_H^{1/2} Bᵀ D_V^{1/2}`.
* `Papers.arxiv_2503_07965.geom_mean_det_le_trace_of_posDef` and
  `Papers.arxiv_2503_07965.trace_eq_geom_mean_det_iff`: arithmetic-geometric mean inequality on
  eigenvalues of positive definite matrices on `PhaseSpace n` and scalar-multiple equality
  characterization.
* `Papers.arxiv_2503_07965.trace_specialLinearGroup_ge`,
  `Papers.arxiv_2503_07965.trace_diagonal_specialLinearGroup_eq_iff`,
  `Papers.arxiv_2503_07965.trace_specialLinearGroup_eq_iff`, and
  `Papers.arxiv_2503_07965.iInf_trace_specialLinearGroup_eq`: sharp lower bound, exact `SO(2n)`
  minimizer characterization in both diagonalized and coordinate-free forms, and `SL(2n)` trace
  infimum.
* `Papers.arxiv_2503_07965.linearGardnerEnergy_eq`,
  `Papers.arxiv_2503_07965.linearGardnerEnergy_eq_of_pos_on_open`,
  `Papers.arxiv_2503_07965.linearGardnerEnergy_eq_general`, and
  `Papers.arxiv_2503_07965.exists_eq_linearGardnerEnergy`: closed-form formula and attainment
  for the linear Gardner energy.

## Source correspondence

* Section 2.1 (`2nd_draft.tex`, lines 132–137): `exists_mem_specialOrthogonalGroup_diagonal`,
  `specialOrthogonalConjEquiv`, `trace_conj_specialOrthogonal_eq_diagonal`,
  `trace_diagonal_mul_eq_mul_transpose_self` (Eq. 6), `posDef_root_mul_transpose_self`, and
  `det_root_mul_transpose_self`.
* Section 2.1 (`2nd_draft.tex`, lines 138–142): `geom_mean_det_le_trace_of_posDef`,
  `trace_eq_geom_mean_det_iff`, `trace_specialLinearGroup_ge` (Eq. `\ref{eqn9}`),
  `trace_diagonal_specialLinearGroup_eq_iff`, `trace_specialLinearGroup_eq_iff`,
  `gardnerMinimizerSL`, and `iInf_trace_specialLinearGroup_eq`.
* Section 2.1 (`2nd_draft.tex`, lines 142–144): `linearGardnerEnergy_eq` (Eq. `\ref{gardner}`),
  `linearGardnerEnergy_eq_of_pos_on_open`, `linearGardnerEnergy_eq_general`, and
  `exists_eq_linearGardnerEnergy`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory
open scoped Matrix.SpecialLinearGroup MatrixOrder

namespace Papers.arxiv_2503_07965

/-! ### Special Orthogonal Diagonalization and `SL` Reparametrization -/

/-- Every special orthogonal matrix lies in the special linear group since `det O = 1`. -/
def specialOrthogonalToSL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix.specialOrthogonalGroup ι ℝ) : Matrix.SpecialLinearGroup ι ℝ :=
  ⟨O.1, (mem_specialOrthogonalGroup_iff.mp O.2).2⟩

lemma specialOrthogonalToSL_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix.specialOrthogonalGroup ι ℝ) :
    specialOrthogonalToSL O = ⟨O.1, (mem_specialOrthogonalGroup_iff.mp O.2).2⟩ := by rfl

@[simp]
lemma coe_specialOrthogonalToSL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix.specialOrthogonalGroup ι ℝ) :
    ((specialOrthogonalToSL O : Matrix.SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = O.1 := by rfl

private lemma mul_transpose_of_mem_so {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ) : O * Oᵀ = 1 :=
  (mem_orthogonalGroup_iff ι ℝ).mp (mem_specialOrthogonalGroup_iff.mp hO).1

private lemma transpose_mul_of_mem_so {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ) : Oᵀ * O = 1 :=
  (mem_orthogonalGroup_iff' ι ℝ).mp (mem_specialOrthogonalGroup_iff.mp hO).1

private lemma transpose_mem_so {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ) :
    Oᵀ ∈ Matrix.specialOrthogonalGroup ι ℝ :=
  mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff ι ℝ).mpr
        (by rw [transpose_transpose]; exact transpose_mul_of_mem_so hO),
      by rw [det_transpose, (mem_specialOrthogonalGroup_iff.mp hO).2]⟩

/-- Every real symmetric matrix `M` can be orthogonally diagonalized by a special orthogonal
matrix `O` satisfying `Oᵀ * M * O = diagonal d`, where `d` is the eigenvalue tuple of `M`. -/
theorem exists_mem_specialOrthogonalGroup_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ∃ O ∈ Matrix.specialOrthogonalGroup ι ℝ,
      Oᵀ * M * O = diagonal (isHermitian_iff_isSymm.mpr hM).eigenvalues := by
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1
    have hU_orth : U ∈ Matrix.orthogonalGroup ι ℝ := hH.eigenvectorUnitary.2
    have hU_diag : Uᵀ * M * U = diagonal hH.eigenvalues := by
      have h := hH.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
        using h
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU_orth with hdet1 | hdet_neg1
    · exact ⟨U, mem_specialOrthogonalGroup_iff.mpr ⟨hU_orth, hdet1⟩, hU_diag⟩
    · let R : Matrix ι ι ℝ := (TauCeti.orthogonalDiagonalReflection ℝ i₀).1
      have hR_orth : R ∈ Matrix.orthogonalGroup ι ℝ :=
        (TauCeti.orthogonalDiagonalReflection ℝ i₀).2
      have hR_det : R.det = -1 := TauCeti.det_orthogonalDiagonalReflection ℝ i₀
      have hR_eq : R = diagonal (Function.update (1 : ι → ℝ) i₀ (-1)) :=
        TauCeti.coe_orthogonalDiagonalReflection ℝ i₀
      refine ⟨U * R, ?_, ?_⟩
      · refine mem_specialOrthogonalGroup_iff.mpr ⟨Submonoid.mul_mem _ hU_orth hR_orth, ?_⟩
        rw [det_mul, hdet_neg1, hR_det]; ring
      · calc (U * R)ᵀ * M * (U * R)
            = Rᵀ * (Uᵀ * M * U) * R := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = diagonal hH.eigenvalues := by
                rw [hU_diag, hR_eq, diagonal_transpose, diagonal_mul_diagonal,
                  diagonal_mul_diagonal]
                congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi]
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨1, Submonoid.one_mem _, Matrix.ext fun i _ ↦ h_empty.elim i⟩

/-- Positive definite specialization of special orthogonal diagonalization: there exist a special
orthogonal matrix `O` and strictly positive diagonal entries `d : ι → ℝ` such that
`Oᵀ * M * O = diagonal d` and `M = O * diagonal d * Oᵀ`. -/
theorem exists_mem_specialOrthogonalGroup_diagonal_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ (O : Matrix ι ι ℝ) (d : ι → ℝ),
      O ∈ Matrix.specialOrthogonalGroup ι ℝ ∧ (∀ i, 0 < d i) ∧
        Oᵀ * M * O = diagonal d ∧ M = O * diagonal d * Oᵀ := by
  obtain ⟨O, hO, hdiag⟩ :=
    exists_mem_specialOrthogonalGroup_diagonal (isHermitian_iff_isSymm.mp hM.isHermitian)
  refine ⟨O, hM.isHermitian.eigenvalues, hO, fun i ↦ hM.eigenvalues_pos i, hdiag, ?_⟩
  calc M = (O * Oᵀ) * M * (O * Oᵀ) := by
          rw [mul_transpose_of_mem_so hO, Matrix.one_mul, Matrix.mul_one]
    _ = O * (Oᵀ * M * O) * Oᵀ := by simp only [Matrix.mul_assoc]
    _ = O * diagonal hM.isHermitian.eigenvalues * Oᵀ := by rw [hdiag]

/-- Reparametrization `B ↦ O_V * B * O_Hᵀ` of the special linear group induced by two special
orthogonal matrices `O_V` and `O_H`. -/
def specialOrthogonalConjEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O_V O_H : Matrix.specialOrthogonalGroup ι ℝ) :
    Matrix.SpecialLinearGroup ι ℝ ≃ Matrix.SpecialLinearGroup ι ℝ where
  toFun B := ⟨O_V.1 * B.1 * O_H.1ᵀ, by
    rw [det_mul, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.mp O_V.2).2, B.2,
      (mem_specialOrthogonalGroup_iff.mp O_H.2).2, mul_one, mul_one]⟩
  invFun A := ⟨O_V.1ᵀ * A.1 * O_H.1, by
    rw [det_mul, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.mp O_V.2).2, A.2,
      (mem_specialOrthogonalGroup_iff.mp O_H.2).2, mul_one, mul_one]⟩
  left_inv B := Subtype.ext <| by
    simp only [Matrix.mul_assoc]
    rw [transpose_mul_of_mem_so O_H.2, Matrix.mul_one, ← Matrix.mul_assoc O_V.1ᵀ O_V.1 B.1,
      transpose_mul_of_mem_so O_V.2, Matrix.one_mul]
  right_inv A := Subtype.ext <| by
    simp only [Matrix.mul_assoc]
    rw [mul_transpose_of_mem_so O_H.2, Matrix.mul_one, ← Matrix.mul_assoc O_V.1 O_V.1ᵀ A.1,
      mul_transpose_of_mem_so O_V.2, Matrix.one_mul]

@[simp]
lemma coe_specialOrthogonalConjEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O_V O_H : Matrix.specialOrthogonalGroup ι ℝ) (B : Matrix.SpecialLinearGroup ι ℝ) :
    ((specialOrthogonalConjEquiv O_V O_H B : Matrix.SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) =
      O_V.1 * B.1 * O_H.1ᵀ := by rfl

@[simp]
lemma coe_specialOrthogonalConjEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O_V O_H : Matrix.specialOrthogonalGroup ι ℝ) (A : Matrix.SpecialLinearGroup ι ℝ) :
    (((specialOrthogonalConjEquiv O_V O_H).symm A :
      Matrix.SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = O_V.1ᵀ * A.1 * O_H.1 := by rfl

/-! ### Trace Reduction and Matrix Root Factorization -/

/-- Under `O_Vᵀ V O_V = diagonal d_V` and the special orthogonal diagonalization
`O_Hᵀ H O_H = diagonal d_H`, writing `A = O_V B O_Hᵀ` reduces `tr(V A H Aᵀ)` to
`tr(diagonal d_V * B * diagonal d_H * Bᵀ)`. -/
theorem trace_conj_specialOrthogonal_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V H O_V O_H : Matrix ι ι ℝ}
    (hOH : O_H ∈ Matrix.specialOrthogonalGroup ι ℝ)
    {d_V d_H : ι → ℝ} (hdV : O_Vᵀ * V * O_V = diagonal d_V)
    (hdH : O_Hᵀ * H * O_H = diagonal d_H) (B : Matrix ι ι ℝ) :
    (V * (O_V * B * O_Hᵀ) * H * (O_V * B * O_Hᵀ)ᵀ).trace =
      (diagonal d_V * B * diagonal d_H * Bᵀ).trace := by
  have hH_eq : H = O_H * diagonal d_H * O_Hᵀ := by
    calc H = (O_H * O_Hᵀ) * H * (O_H * O_Hᵀ) := by
            rw [mul_transpose_of_mem_so hOH, Matrix.one_mul, Matrix.mul_one]
      _ = O_H * (O_Hᵀ * H * O_H) * O_Hᵀ := by simp only [Matrix.mul_assoc]
      _ = O_H * diagonal d_H * O_Hᵀ := by rw [hdH]
  have hinner : (O_V * B * O_Hᵀ) * H * (O_V * B * O_Hᵀ)ᵀ =
      O_V * (B * diagonal d_H * Bᵀ) * O_Vᵀ := by
    rw [hH_eq]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O_Hᵀ O_H (Bᵀ * O_Vᵀ), transpose_mul_of_mem_so hOH, Matrix.one_mul,
      ← Matrix.mul_assoc O_Hᵀ O_H _, transpose_mul_of_mem_so hOH, Matrix.one_mul]
  calc (V * (O_V * B * O_Hᵀ) * H * (O_V * B * O_Hᵀ)ᵀ).trace
      = (V * ((O_V * B * O_Hᵀ) * H * (O_V * B * O_Hᵀ)ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (O_V * (B * diagonal d_H * Bᵀ) * O_Vᵀ)).trace := by rw [hinner]
    _ = ((O_Vᵀ * V * O_V) * (B * diagonal d_H * Bᵀ)).trace := by
          rw [← Matrix.mul_assoc V, Matrix.trace_mul_comm _ O_Vᵀ]; simp only [Matrix.mul_assoc]
    _ = (diagonal d_V * B * diagonal d_H * Bᵀ).trace := by rw [hdV]; simp only [Matrix.mul_assoc]

/-- Matrix-root factorization of the diagonalized trace objective: for nonnegative diagonal entries
`d_V` and `d_H`, `tr(diagonal d_V * B * diagonal d_H * Bᵀ) = tr(Y * Yᵀ)` where
`Y = diagonal (√d_H) * Bᵀ * diagonal (√d_V)`. -/
theorem trace_diagonal_mul_eq_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_V d_H : ι → ℝ} (hd_V : ∀ i, 0 ≤ d_V i) (hd_H : ∀ i, 0 ≤ d_H i) (B : Matrix ι ι ℝ) :
    (diagonal d_V * B * diagonal d_H * Bᵀ).trace =
      ((diagonal (fun i ↦ √(d_H i)) * Bᵀ * diagonal (fun i ↦ √(d_V i))) *
        (diagonal (fun i ↦ √(d_H i)) * Bᵀ * diagonal (fun i ↦ √(d_V i)))ᵀ).trace := by
  let S_V : Matrix ι ι ℝ := diagonal (fun i ↦ √(d_V i))
  let S_H : Matrix ι ι ℝ := diagonal (fun i ↦ √(d_H i))
  have hSV_sq : S_V * S_V = diagonal d_V := by
    dsimp [S_V]; rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd_V i)
  have hSH_sq : S_H * S_H = diagonal d_H := by
    dsimp [S_H]; rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd_H i)
  calc (diagonal d_V * B * diagonal d_H * Bᵀ).trace
      = ((diagonal d_V * B * diagonal d_H * Bᵀ)ᵀ).trace := (trace_transpose _).symm
    _ = (B * (diagonal d_H * (Bᵀ * diagonal d_V))).trace := by
          simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    _ = ((S_H * S_H) * (Bᵀ * (S_V * S_V) * B)).trace := by
          rw [Matrix.trace_mul_comm B, hSH_sq, hSV_sq]; simp only [Matrix.mul_assoc]
    _ = (S_H * Bᵀ * S_V * (S_V * B * S_H)).trace := by
          rw [Matrix.mul_assoc S_H S_H, Matrix.trace_mul_comm S_H]; simp only [Matrix.mul_assoc]
    _ = ((S_H * Bᵀ * S_V) * (S_H * Bᵀ * S_V)ᵀ).trace := by
          simp only [S_V, S_H, transpose_mul, transpose_transpose, diagonal_transpose,
            Matrix.mul_assoc]

/-- For strictly positive diagonal entries `d_V, d_H` and `B ∈ SL`, the factored matrix
`X = Y * Yᵀ` with `Y = diagonal (√d_H) * Bᵀ * diagonal (√d_V)` is positive definite. -/
theorem posDef_root_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_V d_H : ι → ℝ} (hd_V : ∀ i, 0 < d_V i) (hd_H : ∀ i, 0 < d_H i)
    (B : Matrix.SpecialLinearGroup ι ℝ) :
    ((diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i))) *
      (diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i)))ᵀ).PosDef := by
  let Y : Matrix ι ι ℝ := diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i))
  have hY_det_pos : 0 < Y.det := by
    dsimp [Y]; rw [det_mul, det_mul, det_diagonal, det_diagonal, det_transpose, B.2, mul_one]
    exact mul_pos (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hd_H i))
      (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hd_V i))
  have huY : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY_det_pos.ne'
  have hinj : Function.Injective Y.vecMul := fun u v huv ↦ by
    have h1 : u ᵥ* Y = v ᵥ* Y := huv
    calc u = (u ᵥ* Y) ᵥ* Y⁻¹ := by rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ huY, vecMul_one]
      _ = (v ᵥ* Y) ᵥ* Y⁻¹ := by rw [h1]
      _ = v := by rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ huY, vecMul_one]
  simpa [Y, conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.mul_conjTranspose_self Y hinj

/-- For nonnegative diagonal entries `d_V, d_H` obtained from orthogonal diagonalizations of `V`
and `H`, and any `B ∈ SL`, the factored matrix `X = Y * Yᵀ` has determinant `det(V * H)`. -/
theorem det_root_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V H O_V O_H : Matrix ι ι ℝ}
    (hOV : O_V ∈ Matrix.specialOrthogonalGroup ι ℝ)
    (hOH : O_H ∈ Matrix.specialOrthogonalGroup ι ℝ)
    {d_V d_H : ι → ℝ} (hd_V : ∀ i, 0 ≤ d_V i) (hd_H : ∀ i, 0 ≤ d_H i)
    (hdV : O_Vᵀ * V * O_V = diagonal d_V) (hdH : O_Hᵀ * H * O_H = diagonal d_H)
    (B : Matrix.SpecialLinearGroup ι ℝ) :
    ((diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i))) *
      (diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i)))ᵀ).det = (V * H).det := by
  let Y : Matrix ι ι ℝ := diagonal (fun i ↦ √(d_H i)) * B.1ᵀ * diagonal (fun i ↦ √(d_V i))
  have hdet_diag : ∀ {M O : Matrix ι ι ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ)
      {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (heq : Oᵀ * M * O = diagonal d),
      (∏ i, √(d i)) * (∏ i, √(d i)) = M.det := by
    intro M O hO d hd heq
    rw [← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hd i), ← det_diagonal, ← heq,
      det_mul, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.mp hO).2, one_mul, mul_one]
  have hY_det : Y.det = (∏ i, √(d_H i)) * (∏ i, √(d_V i)) := by
    dsimp [Y]; rw [det_mul, det_mul, det_diagonal, det_diagonal, det_transpose, B.2, mul_one]
  change (Y * Yᵀ).det = (V * H).det
  rw [det_mul, det_transpose, hY_det]
  calc ((∏ i, √(d_H i)) * (∏ i, √(d_V i))) * ((∏ i, √(d_H i)) * (∏ i, √(d_V i)))
      = ((∏ i, √(d_V i)) * (∏ i, √(d_V i))) * ((∏ i, √(d_H i)) * (∏ i, √(d_H i))) := by ring
    _ = (V * H).det := by rw [hdet_diag hOV hd_V hdV, hdet_diag hOH hd_H hdH, det_mul]

/-! ### Eigenvalue AM-GM Inequality and Exact Equality Characterization -/

private lemma card_phaseSpaceIdx (n : ℕ) :
    (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
  rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring

private lemma eigenvalues_geom_arith_identities {n : ℕ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.PosDef) :
    (∏ i ∈ Finset.univ, hX.isHermitian.eigenvalues i ^ ((2 * n : ℝ)⁻¹)) =
      X.det ^ ((2 * n : ℝ)⁻¹) ∧
    (∑ i ∈ Finset.univ, (2 * n : ℝ)⁻¹ * hX.isHermitian.eigenvalues i) =
      (2 * n : ℝ)⁻¹ * X.trace := by
  refine ⟨?_, ?_⟩
  · rw [Real.finsetProd_rpow Finset.univ hX.isHermitian.eigenvalues
      (fun i _ ↦ (hX.eigenvalues_pos i).le)]
    have hdet : X.det = ∏ i, hX.isHermitian.eigenvalues i := by
      simpa using hX.isHermitian.det_eq_prod_eigenvalues
    rw [hdet]
  · rw [← Finset.mul_sum]
    have htr : X.trace = ∑ i, hX.isHermitian.eigenvalues i := by
      simpa using hX.isHermitian.trace_eq_sum_eigenvalues
    rw [htr]

/-- Arithmetic-geometric mean inequality on the eigenvalues of a positive definite matrix `X` on
`2n`-dimensional phase space (`n ≠ 0`): `2n * (det X)^{1/(2n)} ≤ tr X`. -/
theorem geom_mean_det_le_trace_of_posDef {n : ℕ} [NeZero n]
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.PosDef) :
    (2 * n : ℝ) * X.det ^ ((2 * n : ℝ)⁻¹) ≤ X.trace := by
  have hn_pos : (0 : ℝ) < 2 * n := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), (2 * n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_phaseSpaceIdx]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (2 * n : ℝ)⁻¹)
    hX.isHermitian.eigenvalues (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_sum
    (fun i _ ↦ (hX.eigenvalues_pos i).le)
  rcases eigenvalues_geom_arith_identities hX with ⟨hprod, hsum⟩
  rw [hprod, hsum] at hamgm
  calc (2 * n : ℝ) * X.det ^ ((2 * n : ℝ)⁻¹)
      ≤ (2 * n : ℝ) * ((2 * n : ℝ)⁻¹ * X.trace) := mul_le_mul_of_nonneg_left hamgm hn_pos.le
    _ = X.trace := by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

/-- Equality in the trace-determinant AM-GM inequality on `2n`-dimensional phase space (`n ≠ 0`)
holds if and only if `X` is the scalar multiple `(det X)^{1/(2n)} • 1` of the identity matrix. -/
theorem trace_eq_geom_mean_det_iff {n : ℕ} [NeZero n]
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.PosDef) :
    X.trace = (2 * n : ℝ) * X.det ^ ((2 * n : ℝ)⁻¹) ↔
      X = X.det ^ ((2 * n : ℝ)⁻¹) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  have hn_pos : (0 : ℝ) < 2 * n := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  constructor
  · intro htr_eq
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), (2 * n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_phaseSpaceIdx]
      exact mul_inv_cancel₀ hn_pos.ne'
    rcases eigenvalues_geom_arith_identities hX with ⟨hprod, hsum⟩
    have heq_mean :
        (∏ i ∈ Finset.univ, hX.isHermitian.eigenvalues i ^ ((2 * n : ℝ)⁻¹)) =
          ∑ i ∈ Finset.univ, (2 * n : ℝ)⁻¹ * hX.isHermitian.eigenvalues i := by
      rw [hprod, hsum, htr_eq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
      (fun _ ↦ (2 * n : ℝ)⁻¹) hX.isHermitian.eigenvalues (fun _ _ ↦ inv_pos.mpr hn_pos) hw_sum
      (fun i _ ↦ (hX.eigenvalues_pos i).le)).mp heq_mean
    have heig : hX.isHermitian.eigenvalues = fun _ ↦ X.det ^ ((2 * n : ℝ)⁻¹) := by
      ext j; rw [hconst j (Finset.mem_univ j), ← heq_mean, hprod]
    let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := hX.isHermitian.eigenvectorUnitary.1
    have hUUs : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hX.isHermitian.eigenvectorUnitary.2
    have hspec : X = U * diagonal hX.isHermitian.eigenvalues * Uᵀ := by
      have h0 := hX.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h0
    have hdiag_smul :
        diagonal (fun _ : Fin n ⊕ Fin n ↦ X.det ^ ((2 * n : ℝ)⁻¹)) =
          X.det ^ ((2 * n : ℝ)⁻¹) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [hspec, heig, hdiag_smul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUs]
  · intro hX_eq
    calc X.trace
        = (X.det ^ ((2 * n : ℝ)⁻¹) •
            (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).trace :=
          congrArg Matrix.trace hX_eq
      _ = (2 * n : ℝ) * X.det ^ ((2 * n : ℝ)⁻¹) := by
          rw [trace_smul, smul_eq_mul, trace_one, card_phaseSpaceIdx, mul_comm]

/-- For positive definite `V` and `H` on `PhaseSpace n` (`n ≠ 0`) and every `A ∈ SL(2n)`,
`2n * det(V * H)^{1/(2n)} ≤ tr(V A H Aᵀ)`. -/
theorem trace_specialLinearGroup_ge {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
    (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) ≤ (V * A.1 * H * A.1ᵀ).trace := by
  obtain ⟨O_V, d_V, hOV, hd_V, hdV_eq, _⟩ := exists_mem_specialOrthogonalGroup_diagonal_posDef hV
  obtain ⟨O_H, d_H, hOH, hd_H, hdH_eq, _⟩ := exists_mem_specialOrthogonalGroup_diagonal_posDef hH
  let B := (specialOrthogonalConjEquiv ⟨O_V, hOV⟩ ⟨O_H, hOH⟩).symm A
  have hA_eq : A.1 = O_V * B.1 * O_Hᵀ :=
    (congrArg Subtype.val
      ((specialOrthogonalConjEquiv ⟨O_V, hOV⟩ ⟨O_H, hOH⟩).apply_symm_apply A)).symm
  rw [hA_eq, trace_conj_specialOrthogonal_eq_diagonal hOH hdV_eq hdH_eq,
    trace_diagonal_mul_eq_mul_transpose_self (fun i ↦ (hd_V i).le) (fun i ↦ (hd_H i).le)]
  have hX_pd := posDef_root_mul_transpose_self hd_V hd_H B
  have hX_det := det_root_mul_transpose_self hOV hOH (fun i ↦ (hd_V i).le) (fun i ↦ (hd_H i).le)
    hdV_eq hdH_eq B
  simpa only [hX_det] using geom_mean_det_le_trace_of_posDef hX_pd

private lemma posDef_diagonal_of_so_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M O : Matrix ι ι ℝ} (hM : M.PosDef) (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ)
    {d : ι → ℝ} (hd : Oᵀ * M * O = diagonal d) (i : ι) : 0 < d i := by
  have horth := transpose_mul_of_mem_so hO
  have hinj : Function.Injective O.mulVec := fun u v huv ↦ by
    have h1 : O *ᵥ u = O *ᵥ v := huv
    calc u = (Oᵀ * O) *ᵥ u := by rw [horth, one_mulVec]
      _ = Oᵀ *ᵥ (O *ᵥ v) := by rw [← mulVec_mulVec, h1]
      _ = v := by rw [mulVec_mulVec, horth, one_mulVec]
  have hpd_conj : (Oᵀ * M * O).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same hinj
  rw [hd] at hpd_conj
  exact (posDef_diagonal_iff.mp hpd_conj) i

/-- Exact equality condition in diagonalized coordinates: for `B ∈ SL(2n)` (`n ≠ 0`),
`tr(D_V B D_H Bᵀ) = 2n * det(V * H)^{1/(2n)}` holds if and only if
`B = det(H * V)^{1/(4n)} • (D_V^{-1/2} O D_H^{-1/2})` for some `O ∈ SO(2n)`. -/
theorem trace_diagonal_specialLinearGroup_eq_iff {n : ℕ} [NeZero n]
    {V H O_V O_H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (hOV : O_V ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hOH : O_H ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ)
    {d_V d_H : Fin n ⊕ Fin n → ℝ}
    (hdV : O_Vᵀ * V * O_V = diagonal d_V) (hdH : O_Hᵀ * H * O_H = diagonal d_H)
    (B : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
    (diagonal d_V * B.1 * diagonal d_H * B.1ᵀ).trace =
      (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) ↔
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ,
        B.1 = (H * V).det ^ ((4 * n : ℝ)⁻¹) •
          (diagonal (fun i ↦ (√(d_V i))⁻¹) * O * diagonal (fun i ↦ (√(d_H i))⁻¹)) := by
  have hd_V : ∀ i, 0 < d_V i := posDef_diagonal_of_so_conj hV hOV hdV
  have hd_H : ∀ i, 0 < d_H i := posDef_diagonal_of_so_conj hH hOH hdH
  let S_V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := diagonal (fun i ↦ √(d_V i))
  let S_Vi : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := diagonal (fun i ↦ (√(d_V i))⁻¹)
  let S_H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := diagonal (fun i ↦ √(d_H i))
  let S_Hi : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := diagonal (fun i ↦ (√(d_H i))⁻¹)
  let Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := S_H * B.1ᵀ * S_V
  have hSV_inv : S_Vi * S_V = 1 := by
    dsimp [S_Vi, S_V]; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_V i)).ne'
  have hSH_inv : S_H * S_Hi = 1 := by
    dsimp [S_Hi, S_H]; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_H i)).ne'
  have hdet_comm : (H * V).det = (V * H).det := by rw [det_mul, det_mul, mul_comm]
  have hdet_pos : 0 < (V * H).det := by rw [det_mul]; exact mul_pos hV.det_pos hH.det_pos
  let r : ℝ := (H * V).det ^ ((4 * n : ℝ)⁻¹)
  have hr_pos : 0 < r := by dsimp [r]; rw [hdet_comm]; exact Real.rpow_pos_of_pos hdet_pos _
  have hr_sq : r * r = (V * H).det ^ ((2 * n : ℝ)⁻¹) := by
    dsimp [r]; rw [hdet_comm, ← Real.rpow_add hdet_pos]; congr 1
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp; ring
  have hX_pd : (Y * Yᵀ).PosDef := posDef_root_mul_transpose_self hd_V hd_H B
  have hX_det : (Y * Yᵀ).det = (V * H).det :=
    det_root_mul_transpose_self hOV hOH (fun i ↦ (hd_V i).le) (fun i ↦ (hd_H i).le) hdV hdH B
  rw [trace_diagonal_mul_eq_mul_transpose_self (fun i ↦ (hd_V i).le) (fun i ↦ (hd_H i).le)]
  change (Y * Yᵀ).trace = (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) ↔ _
  rw [← hX_det, trace_eq_geom_mean_det_iff hX_pd, hX_det, ← hr_sq]
  constructor
  · intro hYY
    let O : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := r⁻¹ • Yᵀ
    have hYT : Yᵀ = S_V * B.1 * S_H := by
      dsimp [Y, S_V, S_H]
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      rw [mem_orthogonalGroup_iff']
      dsimp [O]
      rw [transpose_transpose, smul_mul_smul_comm, hYY, smul_smul]
      have h1 : r⁻¹ * r⁻¹ * (r * r) = 1 := by
        have hr0 : r ≠ 0 := hr_pos.ne'
        field_simp
      rw [h1, one_smul]
    have hO_det_pos : 0 < O.det := by
      dsimp [O]; rw [hYT, det_smul, det_mul, det_mul, B.2, mul_one]
      have hSV_det : 0 < S_V.det := by
        dsimp [S_V]; rw [det_diagonal]; exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hd_V i)
      have hSH_det : 0 < S_H.det := by
        dsimp [S_H]; rw [det_diagonal]; exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hd_H i)
      exact mul_pos (pow_pos (inv_pos.mpr hr_pos) _) (mul_pos hSV_det hSH_det)
    have hO_det : O.det = 1 := by
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hO_orth with h1 | hneg1
      · exact h1
      · linarith
    refine ⟨O, mem_specialOrthogonalGroup_iff.mpr ⟨hO_orth, hO_det⟩, ?_⟩
    dsimp [O]
    rw [hYT, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    calc B.1 = (S_Vi * S_V) * B.1 * (S_H * S_Hi) := by
              rw [hSV_inv, hSH_inv, Matrix.one_mul, Matrix.mul_one]
      _ = S_Vi * (S_V * B.1 * S_H) * S_Hi := by simp only [Matrix.mul_assoc]
  · rintro ⟨O, hO, hB_eq⟩
    have hY_eq : Y = r • Oᵀ := by
      dsimp [Y]
      rw [hB_eq, transpose_smul]
      simp only [S_H, S_V, transpose_mul, diagonal_transpose, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 1
      calc S_H * (S_Hi * (Oᵀ * S_Vi)) * S_V
          = (S_H * S_Hi) * Oᵀ * (S_Vi * S_V) := by simp only [Matrix.mul_assoc]
        _ = Oᵀ := by rw [hSH_inv, hSV_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hY_eq, transpose_smul, transpose_transpose, smul_mul_smul_comm, transpose_mul_of_mem_so hO]

private lemma det_gardnerMinimizer_eq_one {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    {O : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    ((H * V).det ^ ((4 * n : ℝ)⁻¹) •
      (V ^ (-(1 / 2 : ℝ)) * O * H ^ (-(1 / 2 : ℝ)))).det = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hHV_pos : 0 < (H * V).det := by rw [det_mul]; exact mul_pos hH.det_pos hV.det_pos
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [det_smul, hcard, det_mul (V ^ (-(1 / 2 : ℝ)) * O), det_mul (V ^ (-(1 / 2 : ℝ))) O,
    (mem_specialOrthogonalGroup_iff.mp hO).2, mul_one]
  have hdetV : (V ^ (-(1 / 2 : ℝ))).det = V.det ^ (-(1 / 2 : ℝ)) := by
    simpa using hV.posSemidef.det_rpow (-(1 / 2 : ℝ))
  have hdetH : (H ^ (-(1 / 2 : ℝ))).det = H.det ^ (-(1 / 2 : ℝ)) := by
    simpa using hH.posSemidef.det_rpow (-(1 / 2 : ℝ))
  rw [hdetV, hdetH, ← Real.rpow_natCast, ← Real.rpow_mul hHV_pos.le]
  have hexp : ((4 * n : ℝ)⁻¹) * ((2 * n : ℕ) : ℝ) = (1 / 2 : ℝ) := by push_cast; field_simp; ring
  rw [hexp, det_mul, Real.mul_rpow hH.det_pos.le hV.det_pos.le]
  calc (H.det ^ (1 / 2 : ℝ) * V.det ^ (1 / 2 : ℝ)) *
        (V.det ^ (-(1 / 2 : ℝ)) * H.det ^ (-(1 / 2 : ℝ)))
      = (H.det ^ (1 / 2 : ℝ) * H.det ^ (-(1 / 2 : ℝ))) *
          (V.det ^ (1 / 2 : ℝ) * V.det ^ (-(1 / 2 : ℝ))) := by ring
    _ = H.det ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) * V.det ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hH.det_pos, ← Real.rpow_add hV.det_pos]
    _ = 1 := by simp

/-- Canonical `SO(2n)`-parametrized family of special linear minimizers
`det(H * V)^{1/(4n)} • (V^{-1/2} O H^{-1/2}) ∈ SL(2n)` for positive definite `V` and `H`
(`n ≠ 0`). -/
noncomputable def gardnerMinimizerSL {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (O : Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ :=
  ⟨(H * V).det ^ ((4 * n : ℝ)⁻¹) • (V ^ (-(1 / 2 : ℝ)) * O.1 * H ^ (-(1 / 2 : ℝ))),
    det_gardnerMinimizer_eq_one hV hH O.2⟩

@[simp]
lemma coe_gardnerMinimizerSL {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (O : Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    ((gardnerMinimizerSL hV hH O : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      (H * V).det ^ ((4 * n : ℝ)⁻¹) • (V ^ (-(1 / 2 : ℝ)) * O.1 * H ^ (-(1 / 2 : ℝ))) := by rfl

private lemma rpow_neg_half_eq_conj_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M O : Matrix ι ι ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup ι ℝ)
    {d : ι → ℝ} (hd_pos : ∀ i, 0 < d i) (hM_eq : M = O * diagonal d * Oᵀ) :
    M ^ (-(1 / 2 : ℝ)) = O * diagonal (fun i ↦ (√(d i))⁻¹) * Oᵀ := by
  have hO_unitary : O ∈ Matrix.unitaryGroup ι ℝ := (mem_specialOrthogonalGroup_iff.mp hO).1
  have hD_psd : (diagonal d).PosSemidef := PosSemidef.diagonal fun i ↦ (hd_pos i).le
  have hconj : M ^ (-(1 / 2 : ℝ)) = O * (diagonal d) ^ (-(1 / 2 : ℝ)) * Oᵀ := by
    conv_lhs => rw [hM_eq]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hD_psd.rpow_unitary_conj hO_unitary (-(1 / 2 : ℝ))
  rw [hconj]
  have hdiag : (diagonal d) ^ (-(1 / 2 : ℝ)) = diagonal (fun i ↦ (√(d i))⁻¹) := by
    have hr : (diagonal d) ^ (-(1 / 2 : ℝ)) = diagonal (fun i ↦ d i ^ (-(1 / 2 : ℝ))) := by
      simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ (hd_pos i).le) (-(1 / 2 : ℝ))
    rw [hr]; congr 1; ext i
    simp [Real.rpow_neg (hd_pos i).le, Real.sqrt_eq_rpow]
  rw [hdiag]

/-- Coordinate-free equality condition for the `SL(2n)` trace lower bound (`n ≠ 0`):
`tr(V A H Aᵀ) = 2n * det(V * H)^{1/(2n)}` holds if and only if
`A = det(H * V)^{1/(4n)} • (V^{-1/2} O H^{-1/2})` for some `O ∈ SO(2n)`. -/
theorem trace_specialLinearGroup_eq_iff {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
    (V * A.1 * H * A.1ᵀ).trace = (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) ↔
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ,
        A.1 = (H * V).det ^ ((4 * n : ℝ)⁻¹) • (V ^ (-(1 / 2 : ℝ)) * O * H ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨O_V, d_V, hOV, hd_V, hdV_eq, hV_eq⟩ :=
    exists_mem_specialOrthogonalGroup_diagonal_posDef hV
  obtain ⟨O_H, d_H, hOH, hd_H, hdH_eq, hH_eq⟩ :=
    exists_mem_specialOrthogonalGroup_diagonal_posDef hH
  let B := (specialOrthogonalConjEquiv ⟨O_V, hOV⟩ ⟨O_H, hOH⟩).symm A
  have hA_B : A.1 = O_V * B.1 * O_Hᵀ :=
    (congrArg Subtype.val
      ((specialOrthogonalConjEquiv ⟨O_V, hOV⟩ ⟨O_H, hOH⟩).apply_symm_apply A)).symm
  have hVrpow := rpow_neg_half_eq_conj_inv_sqrt hOV hd_V hV_eq
  have hHrpow := rpow_neg_half_eq_conj_inv_sqrt hOH hd_H hH_eq
  have hOV_orth := transpose_mul_of_mem_so hOV
  have hOH_orth := transpose_mul_of_mem_so hOH
  rw [hA_B, trace_conj_specialOrthogonal_eq_diagonal hOH hdV_eq hdH_eq,
    trace_diagonal_specialLinearGroup_eq_iff hV hH hOV hOH hdV_eq hdH_eq B]
  constructor
  · rintro ⟨O, hO, hB_eq⟩
    refine ⟨O_V * O * O_Hᵀ,
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hOV hO) (transpose_mem_so hOH), ?_⟩
    rw [hB_eq, hVrpow, hHrpow, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc O_V * (diagonal (fun i ↦ (√(d_V i))⁻¹) * O * diagonal (fun i ↦ (√(d_H i))⁻¹)) * O_Hᵀ
        = O_V * diagonal (fun i ↦ (√(d_V i))⁻¹) * (O_Vᵀ * O_V) * O *
            (O_Hᵀ * O_H) * diagonal (fun i ↦ (√(d_H i))⁻¹) * O_Hᵀ := by
              rw [hOV_orth, hOH_orth, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = O_V * diagonal (fun i ↦ (√(d_V i))⁻¹) * O_Vᵀ * (O_V * O * O_Hᵀ) *
            (O_H * diagonal (fun i ↦ (√(d_H i))⁻¹) * O_Hᵀ) := by simp only [Matrix.mul_assoc]
  · rintro ⟨O', hO', h_eq⟩
    refine ⟨O_Vᵀ * O' * O_H,
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_so hOV) hO') hOH, ?_⟩
    have hB_val : B.1 = O_Vᵀ * (O_V * B.1 * O_Hᵀ) * O_H := by
      calc B.1 = (O_Vᵀ * O_V) * B.1 * (O_Hᵀ * O_H) := by
                rw [hOV_orth, hOH_orth, Matrix.one_mul, Matrix.mul_one]
        _ = O_Vᵀ * (O_V * B.1 * O_Hᵀ) * O_H := by simp only [Matrix.mul_assoc]
    rw [hB_val, h_eq, hVrpow, hHrpow, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc O_Vᵀ * (O_V * diagonal (fun i ↦ (√(d_V i))⁻¹) * O_Vᵀ * O' *
          (O_H * diagonal (fun i ↦ (√(d_H i))⁻¹) * O_Hᵀ)) * O_H
        = (O_Vᵀ * O_V) * diagonal (fun i ↦ (√(d_V i))⁻¹) * (O_Vᵀ * O' * O_H) *
            diagonal (fun i ↦ (√(d_H i))⁻¹) * (O_Hᵀ * O_H) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (√(d_V i))⁻¹) * (O_Vᵀ * O' * O_H) *
            diagonal (fun i ↦ (√(d_H i))⁻¹) := by
              rw [hOV_orth, hOH_orth, Matrix.one_mul, Matrix.mul_one]

/-- Every member of `gardnerMinimizerSL hV hH O` attains the minimum trace
`2n * det(V * H)^{1/(2n)}`. -/
theorem trace_gardnerMinimizerSL {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (O : Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    (V * (gardnerMinimizerSL hV hH O).1 * H * (gardnerMinimizerSL hV hH O).1ᵀ).trace =
      (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) :=
  (trace_specialLinearGroup_eq_iff hV hH (gardnerMinimizerSL hV hH O)).mpr ⟨O.1, O.2, rfl⟩

/-! ### Trace Infimum over `SL(2n)` -/

/-- For positive definite `V` and `H` on `PhaseSpace n` (`n ≠ 0`), the infimum of
`tr(V A H Aᵀ)` over `A ∈ SL(2n)` equals `2n * det(V * H)^{1/(2n)}`. -/
theorem iInf_trace_specialLinearGroup_eq {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (⨅ A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, (V * A.1 * H * A.1ᵀ).trace) =
      (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) := by
  apply le_antisymm
  · refine ciInf_le_of_le ?_ (gardnerMinimizerSL hV hH 1) (trace_gardnerMinimizerSL hV hH 1).le
    exact ⟨(2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹), by
      rintro _ ⟨A, rfl⟩; exact trace_specialLinearGroup_ge hV hH A⟩
  · exact le_ciInf fun A ↦ trace_specialLinearGroup_ge hV hH A

/-- Base case `n = 0` of the `SL(2n)` trace infimum: on `Fin 0 ⊕ Fin 0`, every matrix trace is
`0`. -/
theorem iInf_trace_specialLinearGroup_zero
    (V H : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ) :
    (⨅ A : Matrix.SpecialLinearGroup (Fin 0 ⊕ Fin 0) ℝ, (V * A.1 * H * A.1ᵀ).trace) = 0 := by
  have hzero : (fun A : Matrix.SpecialLinearGroup (Fin 0 ⊕ Fin 0) ℝ ↦
      (V * A.1 * H * A.1ᵀ).trace) = fun _ ↦ 0 := by ext A; simp [Matrix.trace]
  rw [hzero, ciInf_const]

/-! ### Linear Gardner Energy Formula and Attainment -/

private lemma measurePreserving_mulVec_inv {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
    MeasurePreserving (fun z : PhaseSpace n ↦ A.1⁻¹ *ᵥ z)
      (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)) := by
  have huA : IsUnit A.1.det := by simp [A.2]
  have hdet_inv : A.1⁻¹.det = 1 := by
    have hmul : A.1.det * A.1⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ huA, Matrix.det_one]
    rwa [A.2, one_mul] at hmul
  let f : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := Matrix.toLin' A.1⁻¹
  have hdet_lin : LinearMap.det f ≠ 0 := by rw [LinearMap.det_toLin', hdet_inv]; exact one_ne_zero
  have hmp : MeasurePreserving f (volume : Measure (Fin n ⊕ Fin n → ℝ))
      (volume : Measure (Fin n ⊕ Fin n → ℝ)) :=
    ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_lin, LinearMap.det_toLin',
        hdet_inv, inv_one, abs_one, ENNReal.ofReal_one, one_smul]⟩
  exact hmp

/-- Evaluating the distribution energy at the centering translation
`b = centerOfMass f₀ - A⁻¹ *ᵥ P.d` achieves the translation-minimized value
`P.V₀ * particleNumber f₀ + tr(P.V * A * covarianceMatrix f₀ * Aᵀ)`. -/
theorem distributionEnergy_optimalTranslate {n : ℕ} (P : CenteredQuadraticPotential n)
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) {f₀ : PhaseSpace n → ℝ}
    (hf : Integrable f₀)
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    distributionEnergy P.eval (linearTransformDist A.1 (centerOfMass f₀ - A.1⁻¹ *ᵥ P.d) f₀) =
      P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace := by
  have hdetA : |A.1.det| = 1 := by simp [A.2]
  have huA : IsUnit A.1.det := by simp [A.2]
  rw [distributionEnergy_def]
  simp only [CenteredQuadraticPotential.eval_apply, linearTransformDist_apply]
  have hshift :
      (∫ z : PhaseSpace n, (P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d))) *
        f₀ (A.1⁻¹ *ᵥ z + (centerOfMass f₀ - A.1⁻¹ *ᵥ P.d))) =
        ∫ y : PhaseSpace n, (P.V₀ + dotProduct y (P.V *ᵥ y)) *
          f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀) := by
    rw [← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
      (fun y : PhaseSpace n ↦
        (P.V₀ + dotProduct y (P.V *ᵥ y)) * f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀)) (-P.d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have h1 : z + -P.d = z - P.d := (sub_eq_add_neg z P.d).symm
    have h2 : A.1⁻¹ *ᵥ z + (centerOfMass f₀ - A.1⁻¹ *ᵥ P.d) =
        A.1⁻¹ *ᵥ (z + -P.d) + centerOfMass f₀ := by rw [mulVec_add, mulVec_neg]; abel
    rw [h2, h1]
  rw [hshift]
  have hf_shift : Integrable (fun w : PhaseSpace n ↦ f₀ (w + centerOfMass f₀)) :=
    ((measurePreserving_add_right (volume : Measure (PhaseSpace n))
      (centerOfMass f₀)).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hmp_inv := measurePreserving_mulVec_inv A
  have hcent_int : Integrable (fun y : PhaseSpace n ↦ f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀)) :=
    (hmp_inv.integrable_comp hf_shift.aestronglyMeasurable).mpr hf_shift
  have hquad_int :
      Integrable (fun y : PhaseSpace n ↦
        dotProduct y (P.V *ᵥ y) * f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀)) := by
    let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := A.1ᵀ * P.V * A.1
    have h1 : Integrable (fun w : PhaseSpace n ↦
        dotProduct (A.1 *ᵥ w) (P.V *ᵥ (A.1 *ᵥ w)) * f₀ (w + centerOfMass f₀)) := by
      have hexp : (fun w : PhaseSpace n ↦
            dotProduct (A.1 *ᵥ w) (P.V *ᵥ (A.1 *ᵥ w)) * f₀ (w + centerOfMass f₀)) =
            fun w ↦ ∑ k, ∑ l, M k l * (w k * w l * f₀ (w + centerOfMass f₀)) := by
        ext w
        have h1' : dotProduct (A.1 *ᵥ w) (P.V *ᵥ (A.1 *ᵥ w)) = dotProduct w (M *ᵥ w) := by
          dsimp [M]
          rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
            Matrix.mul_assoc]
        rw [h1']; simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hexp]
      exact integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hint k l).const_mul (M k l)
    refine ((hmp_inv.integrable_comp h1.aestronglyMeasurable).mpr h1).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hmul_inv : A.1 *ᵥ (A.1⁻¹ *ᵥ y) = y := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, one_mulVec]
    dsimp only [Function.comp_apply]
    rw [hmul_inv]
  have hsplit :
      (fun y : PhaseSpace n ↦
        (P.V₀ + dotProduct y (P.V *ᵥ y)) * f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀)) =
        fun y ↦ P.V₀ * f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀) +
          dotProduct y (P.V *ᵥ y) * f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀) := by ext y; ring
  have hmass : (∫ y : PhaseSpace n, f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀)) = particleNumber f₀ := by
    rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
      (fun y : PhaseSpace n ↦ f₀ (A.1⁻¹ *ᵥ y + centerOfMass f₀))]
    have h2 : (∫ w : PhaseSpace n, f₀ (A.1⁻¹ *ᵥ (A.1 *ᵥ w) + centerOfMass f₀)) =
        ∫ w : PhaseSpace n, f₀ (w + centerOfMass f₀) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec])
    rw [h2, MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
      f₀ (centerOfMass f₀), particleNumber_def]
  rw [hsplit, integral_add (hcent_int.const_mul P.V₀) hquad_int, integral_const_mul, hmass,
    integral_quadForm_comp_eq_trace P.V A hint]

/-- A nonnegative integrable phase-space distribution that is strictly positive on a nonempty open
set has strictly positive particle number `N = ∫ f₀ > 0`. -/
theorem particleNumber_pos_of_pos_on_open {n : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf : Integrable f₀)
    {U : Set (PhaseSpace n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_pos : ∀ z ∈ U, 0 < f₀ z) :
    0 < particleNumber f₀ := by
  rw [particleNumber_def]
  exact (integral_pos_iff_support_of_nonneg hf_nonneg hf).mpr
    (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono fun z hz ↦ (hU_pos z hz).ne'))

/-- Closed-form formula for the linear Gardner energy of a centered quadratic potential (`n ≠ 0`):
`E_{SL(2n)} = N V₀ + 2n * det(V * H)^{1/(2n)}`. -/
theorem linearGardnerEnergy_eq {n : ℕ} [NeZero n] (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGardnerEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        (2 * n : ℝ) * (P.V * covarianceMatrix f₀).det ^ ((2 * n : ℝ)⁻¹) := by
  rw [linearGardnerEnergy_def]
  have hinner : ∀ A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ,
      (⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist A.1 b f₀)) =
        P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace :=
    fun A ↦ iInf_translate_distributionEnergy P hV A hN hf hzm hint
  simp only [hinner]
  apply le_antisymm
  · let A₀ := gardnerMinimizerSL hV hH 1
    refine ciInf_le_of_le ?_ A₀ ?_
    · refine ⟨particleNumber f₀ * P.V₀ +
        (2 * n : ℝ) * (P.V * covarianceMatrix f₀).det ^ ((2 * n : ℝ)⁻¹), ?_⟩
      rintro _ ⟨A, rfl⟩
      linarith [trace_specialLinearGroup_ge hV hH A]
    · rw [trace_gardnerMinimizerSL hV hH 1]; ring_nf; rfl
  · exact le_ciInf fun A ↦ by linarith [trace_specialLinearGroup_ge hV hH A]

/-- Closed-form linear Gardner energy for a nonnegative integrable distribution that is strictly
positive on a nonempty open set (`n ≠ 0`), automatically discharging `N > 0` and positive
definiteness of `covarianceMatrix f₀`. -/
theorem linearGardnerEnergy_eq_of_pos_on_open {n : ℕ} [NeZero n]
    (P : CenteredQuadraticPotential n) (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    {U : Set (PhaseSpace n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_pos : ∀ z ∈ U, 0 < f₀ z) :
    linearGardnerEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        (2 * n : ℝ) * (P.V * covarianceMatrix f₀).det ^ ((2 * n : ℝ)⁻¹) :=
  linearGardnerEnergy_eq P hV (posDef_covarianceMatrix hf_nonneg hint hU_open hU_ne hU_pos)
    (particleNumber_pos_of_pos_on_open hf_nonneg hf hU_open hU_ne hU_pos) hf hzm hint

/-- Closed-form linear Gardner energy for a general quadratic potential
`ℰ(z) = a + b · z + zᵀ V z` (`n ≠ 0`) via completing the square (`P.toCentered`). -/
theorem linearGardnerEnergy_eq_general {n : ℕ} [NeZero n] (P : QuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGardnerEnergy P.eval f₀ =
      particleNumber f₀ * P.toCentered.V₀ +
        (2 * n : ℝ) * (P.V * covarianceMatrix f₀).det ^ ((2 * n : ℝ)⁻¹) := by
  have heq : P.eval = P.toCentered.eval := funext fun z ↦ (P.toCentered_eval hV z).symm
  have hVc : P.toCentered.V.PosDef := P.toCentered_V.symm ▸ hV
  rw [heq, linearGardnerEnergy_eq P.toCentered hVc hH hN hf hzm hint,
    QuadraticPotential.toCentered_V]

/-- Attainment of the linear Gardner energy for a centered quadratic potential (`n ≠ 0`): there
exists `(A, b) ∈ SL(2n) × PhaseSpace n` achieving `E[f₀(A⁻¹ · + b)] = E_{SL(2n)}`. -/
theorem exists_eq_linearGardnerEnergy {n : ℕ} [NeZero n] (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
      distributionEnergy P.eval (linearTransformDist A.1 b f₀) =
        linearGardnerEnergy P.eval f₀ := by
  let A₀ := gardnerMinimizerSL hV hH 1
  refine ⟨A₀, centerOfMass f₀ - A₀.1⁻¹ *ᵥ P.d, ?_⟩
  rw [distributionEnergy_optimalTranslate P A₀ hf hint, trace_gardnerMinimizerSL hV hH 1,
    linearGardnerEnergy_eq P hV hH hN hf hzm hint]
  ring

/-- Attainment of the linear Gardner energy for a general quadratic potential (`n ≠ 0`). -/
theorem exists_eq_linearGardnerEnergy_general {n : ℕ} [NeZero n] (P : QuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
      distributionEnergy P.eval (linearTransformDist A.1 b f₀) =
        linearGardnerEnergy P.eval f₀ := by
  have heq : P.eval = P.toCentered.eval := funext fun z ↦ (P.toCentered_eval hV z).symm
  have hVc : P.toCentered.V.PosDef := P.toCentered_V.symm ▸ hV
  rw [heq]
  exact exists_eq_linearGardnerEnergy P.toCentered hVc hH hN hf hzm hint

end Papers.arxiv_2503_07965
