module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren,
   "On computing the zeros of a class of Sobolev orthogonal polynomials",
   arXiv:2503.20567v1 (2025-03-26), https://arxiv.org/abs/2503.20567v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical definitions, theorems, and proofs formalized in Lean 4 with
   documented statement repairs; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2503_20567.ComradeSymmetrization

/-!
# Spectral Parameter Regimes, Non-Real Root Separation, and Eigenvalue Conditioning

This module formalizes the parameter symmetry, boundary spectral regimes, non-real spectrum
separation, and left/right eigenvector eigenvalue condition number analysis for the Sobolev
Hessenberg-plus-spike matrix `sobolevX α κ n` and symmetrized comrade matrix
`sobolevComradeC α κ n`.

## Main declarations

* `sobolevX_swap`, `sobolevDelta_swap`, `sobolevDiagScaling_swap`,
  `sobolevComradeOffDiag_swap`, `sobolevSymTridiagT_swap`,
  `sobolevComradeC_swap`: exact `α ↔ κ` parameter symmetry across `sobolevX`, `sobolevDelta`,
  `sobolevSymTridiagT`, and `sobolevComradeC`.
* `splits_charpoly_sobolevX_zero_left`, `splits_charpoly_sobolevX_zero_right`,
  `nodup_roots_charpoly_sobolevX_zero_left`,
  `nodup_roots_charpoly_sobolevX_zero_right`,
  `card_roots_charpoly_sobolevX_zero_left`,
  `card_roots_charpoly_sobolevX_zero_right`,
  `pos_of_mem_spectrum_sobolevX_zero_left`,
  `pos_of_mem_spectrum_sobolevX_zero_right`,
  `zero_notMem_spectrum_sobolevX_zero_left`,
  `zero_notMem_spectrum_sobolevX_zero_right`, and the matching `sobolevComradeC`
  corollaries: real splitting, simplicity, cardinality, and strict positivity of the spectrum at
  `α = 0, -1 < κ` and `κ = 0, -1 < α`.
* `sobolevX_row_zero_eq_zero_of_neg_one_left`,
  `sobolevX_row_zero_eq_zero_of_neg_one_right`, `det_sobolevX_neg_one_left`,
  `det_sobolevX_neg_one_right`, `zero_mem_spectrum_sobolevX_neg_one_left`,
  `zero_mem_spectrum_sobolevX_neg_one_right`,
  `zero_mem_spectrum_sobolevComradeC_neg_one_left`,
  `zero_mem_spectrum_sobolevComradeC_neg_one_right`: zero row, zero determinant, and
  membership of `0` in the spectrum at `α = -1` and `κ = -1`.
* `sobolevTrailingSym`, `sobolevTrailingSym_def`, `sobolevTrailingSym_apply`,
  `sobolevTrailingSym_swap`, `isSymm_sobolevTrailingSym`,
  `isHermitian_sobolevTrailingSym`,
  `sobolevTrailingSym_eq_symTridiag`, `charpoly_sobolevComradeC_neg_one_left`,
  `charpoly_sobolevComradeC_neg_one_right`, `dotProduct_sobolevTrailingSym_neg_one`,
  `posDef_sobolevTrailingSym_neg_one_left`, `posDef_sobolevTrailingSym_neg_one_right`,
  `splits_charpoly_sobolevX_neg_one_left`, `splits_charpoly_sobolevX_neg_one_right`,
  `splits_charpoly_sobolevComradeC_neg_one_left`,
  `splits_charpoly_sobolevComradeC_neg_one_right`,
  `spectrum_sobolevComradeC_eq_spectrum_sobolevX`,
  `pos_of_mem_spectrum_sobolevTrailingSym_neg_one_left`,
  `pos_of_mem_spectrum_sobolevTrailingSym_neg_one_right`,
  `nonneg_of_mem_spectrum_sobolevX_neg_one_left`,
  `nonneg_of_mem_spectrum_sobolevX_neg_one_right`,
  `pos_of_mem_spectrum_sobolevX_neg_one_left_of_ne_zero`,
  `pos_of_mem_spectrum_sobolevX_neg_one_right_of_ne_zero`,
  `isLeast_spectrum_sobolevX_neg_one_left`,
  `isLeast_spectrum_sobolevX_neg_one_right`,
  `nonneg_of_mem_spectrum_sobolevComradeC_neg_one_left`,
  `nonneg_of_mem_spectrum_sobolevComradeC_neg_one_right`,
  `pos_of_mem_spectrum_sobolevComradeC_neg_one_left_of_ne_zero`,
  `pos_of_mem_spectrum_sobolevComradeC_neg_one_right_of_ne_zero`,
  `isLeast_spectrum_sobolevComradeC_neg_one_left`,
  `isLeast_spectrum_sobolevComradeC_neg_one_right`: trailing `m × m` symmetric block,
  exact sum-of-squares positive definiteness, real splitting, and proof that `0` is the minimum
  eigenvalue at `α = -1, -1 ≤ κ` and `κ = -1, -1 ≤ α`.
* `sobolevX_nonreal_spectrum_fin_two`: concrete `n = 2, α = 2, κ = 2` non-real spectrum
  witness with `(X - C 8)^2 + C 8` characteristic polynomial, empty real spectrum, and explicit
  complex eigenvalue `8 + 2 * Real.sqrt 2 * Complex.I`.
* `eigCondNumber`, `eigCondNumber_def`, `eigCondNumber_nonneg`,
  `eigCondNumber_symm`, `one_le_eigCondNumber`,
  `eigCondNumber_orthogonal_conj`, `abs_sub_eigenvalue_le_eigCondNumber_mul`,
  `sobolev_eigCondNumber_fin_two_witness`: eigenvalue condition number `|⟪w, v⟫|⁻¹`,
  orthogonal similarity invariance, first-order perturbation bound, and a concrete `Fin 2`
  conditioning witness comparing orthogonal similarity against non-orthogonal diagonal scaling.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  822–825 and 882–977), `experiment1.tex` (line 5), and `experiment4.tex` (lines 1–6):
  - `experiment1.tex:5`: `splits_charpoly_sobolevX_zero_left`,
    `splits_charpoly_sobolevX_zero_right`, `splits_charpoly_sobolevX_neg_one_left`,
    `splits_charpoly_sobolevX_neg_one_right`, and `sobolevX_nonreal_spectrum_fin_two`.
  - `experiment4.tex:5-6`: `zero_mem_spectrum_sobolevX_neg_one_left`,
    `zero_mem_spectrum_sobolevX_neg_one_right`, `nonneg_of_mem_spectrum_sobolevX_neg_one_left`,
    `nonneg_of_mem_spectrum_sobolevX_neg_one_right`, `isLeast_spectrum_sobolevX_neg_one_left`,
    `isLeast_spectrum_sobolevX_neg_one_right`.
  - `Sobolev_hypergeometric_A.tex:822-825, 922-923`: `eigCondNumber`, `one_le_eigCondNumber`,
    `eigCondNumber_orthogonal_conj`, `abs_sub_eigenvalue_le_eigCondNumber_mul`,
    `sobolev_eigCondNumber_fin_two_witness`.
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Parameter Symmetry -/

section ParameterSymmetry

/-- Symmetry of `sobolevX α κ n` under swapping the parameters `α` and `κ`. -/
theorem sobolevX_swap {K : Type*} [Field K] (α κ : K) (n : ℕ) :
    sobolevX α κ n = sobolevX κ α n := by
  ext i j
  rw [sobolevX_apply, sobolevX_apply]
  split_ifs <;> ring

/-- Symmetry of `sobolevDelta α κ k` under swapping `α` and `κ`. -/
theorem sobolevDelta_swap (α κ : ℝ) (k : ℕ) : sobolevDelta α κ k = sobolevDelta κ α k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sobolevDelta_zero]
  | one => simp [sobolevDelta_one]
  | more m _ ih1 =>
    rw [sobolevDelta_def, sobolevDelta_def]
    dsimp only
    rw [ih1, mul_comm ((((m : ℝ) + 2 + α) / ((m : ℝ) + 2)))]

/-- Symmetry of `sobolevDiagScaling α κ n` under swapping `α` and `κ`. -/
theorem sobolevDiagScaling_swap (α κ : ℝ) (n : ℕ) :
    sobolevDiagScaling α κ n = sobolevDiagScaling κ α n := by
  ext i j
  simp [sobolevDiagScaling_apply, sobolevDelta_swap]

/-- Symmetry of `sobolevComradeOffDiag α κ j` under swapping `α` and `κ`. -/
theorem sobolevComradeOffDiag_swap (α κ : ℝ) (j : ℕ) :
    sobolevComradeOffDiag α κ j = sobolevComradeOffDiag κ α j := by
  rw [sobolevComradeOffDiag_def, sobolevComradeOffDiag_def]
  split_ifs
  · rw [mul_comm (α + 1)]
  · rw [mul_comm ((j : ℝ) + 1 + α)]

/-- Symmetry of `sobolevSymTridiagT α κ n` under swapping `α` and `κ`. -/
theorem sobolevSymTridiagT_swap (α κ : ℝ) (n : ℕ) :
    sobolevSymTridiagT α κ n = sobolevSymTridiagT κ α n := by
  rw [sobolevSymTridiagT_def, sobolevSymTridiagT_def]
  congr 1
  · funext i
    rw [sobolevX_swap]
  · funext j
    rw [sobolevComradeOffDiag_swap]

/-- Symmetry of `sobolevComradeC α κ n` under swapping `α` and `κ`. -/
theorem sobolevComradeC_swap (α κ : ℝ) (n : ℕ) :
    sobolevComradeC α κ n = sobolevComradeC κ α n := by
  rw [sobolevComradeC_def, sobolevComradeC_def, sobolevDiagScaling_swap, sobolevX_swap]

end ParameterSymmetry

/-! ### Section 2: Real, Simple, Positive Spectrum at `α = 0` or `κ = 0` -/

section ZeroParameterRegime

private lemma add_one_add_nat_ne_zero_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℕ) :
    α + 1 + (k : ℝ) ≠ 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma zero_left_nonvan {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    ∀ k < n, (0 : ℝ) + 1 + (k : ℝ) ≠ 0 ∧ κ + 1 + (k : ℝ) ≠ 0 := fun k _ ↦
  ⟨add_one_add_nat_ne_zero_of_neg_one_lt (by norm_num) k,
    add_one_add_nat_ne_zero_of_neg_one_lt hκ k⟩

/-- At `α = 0` and `-1 < κ`, the characteristic polynomial of `sobolevX 0 κ n` splits over `ℝ`. -/
theorem splits_charpoly_sobolevX_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevX (0 : ℝ) κ n).charpoly.Splits := by
  rw [charpoly_sobolevX_eq (zero_left_nonvan hκ n)]
  exact (splits_sobolevHypergeometricPoly_zero_left hκ n).C_mul _

/-- At `κ = 0` and `-1 < α`, the characteristic polynomial of `sobolevX α 0 n` splits over `ℝ`. -/
theorem splits_charpoly_sobolevX_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevX α (0 : ℝ) n).charpoly.Splits := by
  rw [sobolevX_swap]
  exact splits_charpoly_sobolevX_zero_left hα n

/-- At `α = 0` and `-1 < κ`, all eigenvalues of `sobolevX 0 κ n` are simple. -/
theorem nodup_roots_charpoly_sobolevX_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevX (0 : ℝ) κ n).charpoly.roots.Nodup := by
  rw [← roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX (zero_left_nonvan hκ n)]
  exact nodup_roots_sobolevHypergeometricPoly_zero_left hκ n

/-- At `κ = 0` and `-1 < α`, all eigenvalues of `sobolevX α 0 n` are simple. -/
theorem nodup_roots_charpoly_sobolevX_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevX α (0 : ℝ) n).charpoly.roots.Nodup := by
  rw [sobolevX_swap]
  exact nodup_roots_charpoly_sobolevX_zero_left hα n

/-- At `α = 0` and `-1 < κ`, `(sobolevX 0 κ n).charpoly` has `n` real roots counted with
multiplicity. -/
theorem card_roots_charpoly_sobolevX_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevX (0 : ℝ) κ n).charpoly.roots.card = n := by
  rw [← roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX (zero_left_nonvan hκ n)]
  exact card_roots_sobolevHypergeometricPoly_zero_left hκ n

/-- At `κ = 0` and `-1 < α`, `(sobolevX α 0 n).charpoly` has `n` real roots counted with
multiplicity. -/
theorem card_roots_charpoly_sobolevX_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevX α (0 : ℝ) n).charpoly.roots.card = n := by
  rw [sobolevX_swap]
  exact card_roots_charpoly_sobolevX_zero_left hα n

/-- At `α = 0` and `-1 < κ`, every real eigenvalue of `sobolevX 0 κ n` is strictly positive. -/
theorem pos_of_mem_spectrum_sobolevX_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) {x : ℝ}
    (hx : x ∈ spectrum ℝ (sobolevX (0 : ℝ) κ n)) : 0 < x := by
  rw [mem_spectrum_iff_isRoot_charpoly] at hx
  have hmem : x ∈ (sobolevX (0 : ℝ) κ n).charpoly.roots :=
    (mem_roots (sobolevX (0 : ℝ) κ n).charpoly_monic.ne_zero).mpr hx
  rw [← roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX (zero_left_nonvan hκ n)] at hmem
  exact pos_of_mem_roots_sobolevHypergeometricPoly_zero_left hκ n hmem

/-- At `κ = 0` and `-1 < α`, every real eigenvalue of `sobolevX α 0 n` is strictly positive. -/
theorem pos_of_mem_spectrum_sobolevX_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ}
    (hx : x ∈ spectrum ℝ (sobolevX α (0 : ℝ) n)) : 0 < x := by
  rw [sobolevX_swap] at hx
  exact pos_of_mem_spectrum_sobolevX_zero_left hα n hx

/-- At `α = 0` and `-1 < κ`, `0` is not in the spectrum of `sobolevX 0 κ n`. -/
theorem zero_notMem_spectrum_sobolevX_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (0 : ℝ) ∉ spectrum ℝ (sobolevX (0 : ℝ) κ n) :=
  fun h ↦ lt_irrefl (0 : ℝ) (pos_of_mem_spectrum_sobolevX_zero_left hκ n h)

/-- At `κ = 0` and `-1 < α`, `0` is not in the spectrum of `sobolevX α 0 n`. -/
theorem zero_notMem_spectrum_sobolevX_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (0 : ℝ) ∉ spectrum ℝ (sobolevX α (0 : ℝ) n) :=
  fun h ↦ lt_irrefl (0 : ℝ) (pos_of_mem_spectrum_sobolevX_zero_right hα n h)

/-- For `-1 ≤ α` and `-1 ≤ κ`, `sobolevComradeC α κ n` and `sobolevX α κ n` share the same real
spectrum. -/
theorem spectrum_sobolevComradeC_eq_spectrum_sobolevX {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    (n : ℕ) : spectrum ℝ (sobolevComradeC α κ n) = spectrum ℝ (sobolevX α κ n) := by
  ext x
  simp [mem_spectrum_iff_isRoot_charpoly, charpoly_sobolevComradeC_eq_charpoly_sobolevX hα hκ n]

/-- At `α = 0` and `-1 < κ`, `(sobolevComradeC 0 κ n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevComradeC_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevComradeC (0 : ℝ) κ n).charpoly.Splits := by
  rw [charpoly_sobolevComradeC_eq_charpoly_sobolevX (by norm_num) hκ.le n]
  exact splits_charpoly_sobolevX_zero_left hκ n

/-- At `κ = 0` and `-1 < α`, `(sobolevComradeC α 0 n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevComradeC_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevComradeC α (0 : ℝ) n).charpoly.Splits := by
  rw [sobolevComradeC_swap]
  exact splits_charpoly_sobolevComradeC_zero_left hα n

/-- At `α = 0` and `-1 < κ`, all eigenvalues of `sobolevComradeC 0 κ n` are simple. -/
theorem nodup_roots_charpoly_sobolevComradeC_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevComradeC (0 : ℝ) κ n).charpoly.roots.Nodup := by
  rw [charpoly_sobolevComradeC_eq_charpoly_sobolevX (by norm_num) hκ.le n]
  exact nodup_roots_charpoly_sobolevX_zero_left hκ n

/-- At `κ = 0` and `-1 < α`, all eigenvalues of `sobolevComradeC α 0 n` are simple. -/
theorem nodup_roots_charpoly_sobolevComradeC_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevComradeC α (0 : ℝ) n).charpoly.roots.Nodup := by
  rw [sobolevComradeC_swap]
  exact nodup_roots_charpoly_sobolevComradeC_zero_left hα n

/-- At `α = 0` and `-1 < κ`, `(sobolevComradeC 0 κ n).charpoly` has `n` real roots counted with
multiplicity. -/
theorem card_roots_charpoly_sobolevComradeC_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (sobolevComradeC (0 : ℝ) κ n).charpoly.roots.card = n := by
  rw [charpoly_sobolevComradeC_eq_charpoly_sobolevX (by norm_num) hκ.le n]
  exact card_roots_charpoly_sobolevX_zero_left hκ n

/-- At `κ = 0` and `-1 < α`, `(sobolevComradeC α 0 n).charpoly` has `n` real roots counted with
multiplicity. -/
theorem card_roots_charpoly_sobolevComradeC_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (sobolevComradeC α (0 : ℝ) n).charpoly.roots.card = n := by
  rw [sobolevComradeC_swap]
  exact card_roots_charpoly_sobolevComradeC_zero_left hα n

/-- At `α = 0` and `-1 < κ`, every real eigenvalue of `sobolevComradeC 0 κ n` is strictly positive.
-/
theorem pos_of_mem_spectrum_sobolevComradeC_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) {x : ℝ}
    (hx : x ∈ spectrum ℝ (sobolevComradeC (0 : ℝ) κ n)) : 0 < x := by
  rw [spectrum_sobolevComradeC_eq_spectrum_sobolevX (by norm_num) hκ.le n] at hx
  exact pos_of_mem_spectrum_sobolevX_zero_left hκ n hx

/-- At `κ = 0` and `-1 < α`, every real eigenvalue of `sobolevComradeC α 0 n` is strictly positive.
-/
theorem pos_of_mem_spectrum_sobolevComradeC_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ}
    (hx : x ∈ spectrum ℝ (sobolevComradeC α (0 : ℝ) n)) : 0 < x := by
  rw [sobolevComradeC_swap] at hx
  exact pos_of_mem_spectrum_sobolevComradeC_zero_left hα n hx

/-- At `α = 0` and `-1 < κ`, `0` is not in the spectrum of `sobolevComradeC 0 κ n`. -/
theorem zero_notMem_spectrum_sobolevComradeC_zero_left {κ : ℝ} (hκ : -1 < κ) (n : ℕ) :
    (0 : ℝ) ∉ spectrum ℝ (sobolevComradeC (0 : ℝ) κ n) :=
  fun h ↦ lt_irrefl (0 : ℝ) (pos_of_mem_spectrum_sobolevComradeC_zero_left hκ n h)

/-- At `κ = 0` and `-1 < α`, `0` is not in the spectrum of `sobolevComradeC α 0 n`. -/
theorem zero_notMem_spectrum_sobolevComradeC_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (0 : ℝ) ∉ spectrum ℝ (sobolevComradeC α (0 : ℝ) n) :=
  fun h ↦ lt_irrefl (0 : ℝ) (pos_of_mem_spectrum_sobolevComradeC_zero_right hα n h)

end ZeroParameterRegime

/-! ### Section 3: Boundary Regime at `α = -1` and `κ = -1` -/

section NegOneBoundaryRegime

/-- At `α = -1` and `1 ≤ n`, row `0` of `sobolevX (-1) κ n` vanishes identically. -/
theorem sobolevX_row_zero_eq_zero_of_neg_one_left {K : Type*} [Field K] (κ : K)
    {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : sobolevX (-1 : K) κ n ⟨0, hn⟩ j = 0 := by
  rw [sobolevX_apply]
  dsimp only
  split_ifs <;> first | contradiction | omega | ring

/-- At `κ = -1` and `1 ≤ n`, row `0` of `sobolevX α (-1) n` vanishes identically. -/
theorem sobolevX_row_zero_eq_zero_of_neg_one_right {K : Type*} [Field K] (α : K)
    {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : sobolevX α (-1 : K) n ⟨0, hn⟩ j = 0 := by
  rw [sobolevX_swap]
  exact sobolevX_row_zero_eq_zero_of_neg_one_left α hn j

/-- At `α = -1` and `1 ≤ n`, `det (sobolevX (-1) κ n) = 0`. -/
theorem det_sobolevX_neg_one_left {K : Type*} [Field K] (κ : K) {n : ℕ} (hn : 1 ≤ n) :
    (sobolevX (-1 : K) κ n).det = 0 :=
  det_eq_zero_of_row_eq_zero ⟨0, hn⟩ (sobolevX_row_zero_eq_zero_of_neg_one_left κ hn)

/-- At `κ = -1` and `1 ≤ n`, `det (sobolevX α (-1) n) = 0`. -/
theorem det_sobolevX_neg_one_right {K : Type*} [Field K] (α : K) {n : ℕ} (hn : 1 ≤ n) :
    (sobolevX α (-1 : K) n).det = 0 :=
  det_eq_zero_of_row_eq_zero ⟨0, hn⟩ (sobolevX_row_zero_eq_zero_of_neg_one_right α hn)

/-- At `α = -1` and `1 ≤ n`, `0` belongs to `spectrum K (sobolevX (-1) κ n)`. -/
theorem zero_mem_spectrum_sobolevX_neg_one_left {K : Type*} [Field K] (κ : K)
    {n : ℕ} (hn : 1 ≤ n) : (0 : K) ∈ spectrum K (sobolevX (-1 : K) κ n) := by
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, isUnit_iff_isUnit_det,
    det_sobolevX_neg_one_left κ hn, isUnit_zero_iff]
  exact zero_ne_one

/-- At `κ = -1` and `1 ≤ n`, `0` belongs to `spectrum K (sobolevX α (-1) n)`. -/
theorem zero_mem_spectrum_sobolevX_neg_one_right {K : Type*} [Field K] (α : K)
    {n : ℕ} (hn : 1 ≤ n) : (0 : K) ∈ spectrum K (sobolevX α (-1 : K) n) := by
  rw [sobolevX_swap]
  exact zero_mem_spectrum_sobolevX_neg_one_left α hn

/-- The trailing `m × m` principal symmetric tridiagonal block obtained by deleting row and column
`0` from `sobolevSymTridiagT α κ (m + 1)`. -/
noncomputable def sobolevTrailingSym (α κ : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (sobolevSymTridiagT α κ (m + 1)).submatrix Fin.succ Fin.succ

/-- Definitional expansion of `sobolevTrailingSym`. -/
theorem sobolevTrailingSym_def (α κ : ℝ) (m : ℕ) :
    sobolevTrailingSym α κ m =
      (sobolevSymTridiagT α κ (m + 1)).submatrix Fin.succ Fin.succ := rfl

/-- Entrywise evaluation of `sobolevTrailingSym`. -/
@[simp, grind =]
theorem sobolevTrailingSym_apply (α κ : ℝ) (m : ℕ) (i j : Fin m) :
    sobolevTrailingSym α κ m i j = sobolevSymTridiagT α κ (m + 1) i.succ j.succ := rfl

/-- Parameter symmetry of `sobolevTrailingSym`. -/
theorem sobolevTrailingSym_swap (α κ : ℝ) (m : ℕ) :
    sobolevTrailingSym α κ m = sobolevTrailingSym κ α m := by
  rw [sobolevTrailingSym_def, sobolevTrailingSym_def, sobolevSymTridiagT_swap]

/-- Symmetry of `sobolevTrailingSym`. -/
theorem isSymm_sobolevTrailingSym (α κ : ℝ) (m : ℕ) : (sobolevTrailingSym α κ m).IsSymm := by
  rw [sobolevTrailingSym_def, IsSymm, transpose_submatrix,
    (isSymm_sobolevSymTridiagT α κ (m + 1)).eq]

/-- Hermiticity over `ℝ` of `sobolevTrailingSym`. -/
theorem isHermitian_sobolevTrailingSym (α κ : ℝ) (m : ℕ) :
    (sobolevTrailingSym α κ m).IsHermitian :=
  isSymm_sobolevTrailingSym α κ m

/-- Explicit symmetric tridiagonal form of `sobolevTrailingSym α κ m`: diagonal
`2 * i + 3 + α + κ` and off-diagonal `-Real.sqrt ((j + 2 + α) * (j + 2 + κ))`. -/
theorem sobolevTrailingSym_eq_symTridiag (α κ : ℝ) (m : ℕ) :
    sobolevTrailingSym α κ m =
      symTridiag m (fun i ↦ 2 * (i.1 : ℝ) + 3 + α + κ)
        (fun j ↦ -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ))) := by
  ext i j
  rw [sobolevTrailingSym_def, submatrix_apply, sobolevSymTridiagT_def]
  by_cases hij : i = j
  · subst hij
    rw [symTridiag_apply_self, symTridiag_apply_self, sobolevX_apply_diag α κ (by simp)]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  · have hsucc_ne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
    have hi_lt : i.1 < m := i.isLt
    have hj_lt : j.1 < m := j.isLt
    by_cases h1 : i.1 + 1 = j.1
    · have hsub1 : symTridiag m (fun i ↦ 2 * (i.1 : ℝ) + 3 + α + κ)
          (fun j ↦ -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ))) i j =
          -Real.sqrt (((i.1 : ℝ) + 2 + α) * ((i.1 : ℝ) + 2 + κ)) := by
        have hs := symTridiag_succ (fun i : Fin m ↦ 2 * (i.1 : ℝ) + 3 + α + κ)
          (fun j : Fin (m - 1) ↦ -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ)))
          ⟨i.1, by omega⟩
        have hia : (⟨i.1, by omega⟩ : Fin m) = i := rfl
        have hja : (⟨i.1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rwa [hia, hja] at hs
      have hsub2 : symTridiag (m + 1) (fun k ↦ sobolevX α κ (m + 1) k k)
          (fun k ↦ sobolevComradeOffDiag α κ k.1) i.succ j.succ =
          sobolevComradeOffDiag α κ i.succ.1 := by
        have hs := symTridiag_succ (fun k : Fin (m + 1) ↦ sobolevX α κ (m + 1) k k)
          (fun k : Fin m ↦ sobolevComradeOffDiag α κ k.1)
          ⟨i.succ.1, by simp only [Fin.val_succ]; omega⟩
        have hia : (⟨i.succ.1, by omega⟩ : Fin (m + 1)) = i.succ := rfl
        have hja : (⟨i.succ.1 + 1, by simp only [Fin.val_succ]; omega⟩ : Fin (m + 1)) = j.succ :=
          Fin.ext (by simp [h1])
        rwa [hia, hja] at hs
      rw [hsub1, hsub2, sobolevComradeOffDiag_of_pos α κ (by simp)]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    · by_cases h2 : j.1 + 1 = i.1
      · have hsub1 : symTridiag m (fun i ↦ 2 * (i.1 : ℝ) + 3 + α + κ)
            (fun j ↦ -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ))) i j =
            -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ)) := by
          have hs := symTridiag_pred (fun i : Fin m ↦ 2 * (i.1 : ℝ) + 3 + α + κ)
            (fun j : Fin (m - 1) ↦ -Real.sqrt (((j.1 : ℝ) + 2 + α) * ((j.1 : ℝ) + 2 + κ)))
            ⟨j.1, by omega⟩
          have hja : (⟨j.1, by omega⟩ : Fin m) = j := rfl
          have hia : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rwa [hia, hja] at hs
        have hsub2 : symTridiag (m + 1) (fun k ↦ sobolevX α κ (m + 1) k k)
            (fun k ↦ sobolevComradeOffDiag α κ k.1) i.succ j.succ =
            sobolevComradeOffDiag α κ j.succ.1 := by
          have hs := symTridiag_pred (fun k : Fin (m + 1) ↦ sobolevX α κ (m + 1) k k)
            (fun k : Fin m ↦ sobolevComradeOffDiag α κ k.1)
            ⟨j.succ.1, by simp only [Fin.val_succ]; omega⟩
          have hja : (⟨j.succ.1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
          have hia : (⟨j.succ.1 + 1, by simp only [Fin.val_succ]; omega⟩ : Fin (m + 1)) =
              i.succ := Fin.ext (by simp [h2])
          rwa [hia, hja] at hs
        rw [hsub1, hsub2, sobolevComradeOffDiag_of_pos α κ (by simp)]
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      · have h1' : i.succ.1 + 1 ≠ j.succ.1 := by simp [h1]
        have h2' : j.succ.1 + 1 ≠ i.succ.1 := by simp [h2]
        rw [symTridiag_eq_zero_of_dist_gt_one _ _ hsucc_ne h1' h2',
          symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

/-- Characteristic polynomial factorization at `α = -1` and `-1 ≤ κ`:
`(sobolevComradeC (-1) κ (m + 1)).charpoly = X * (sobolevTrailingSym (-1) κ m).charpoly`. -/
theorem charpoly_sobolevComradeC_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (m : ℕ) :
    (sobolevComradeC (-1 : ℝ) κ (m + 1)).charpoly =
      X * (sobolevTrailingSym (-1 : ℝ) κ m).charpoly := by
  have hrow0 : ∀ j : Fin (m + 1), sobolevComradeC (-1 : ℝ) κ (m + 1) 0 j = 0 := fun j ↦ by
    rw [sobolevComradeC_apply_mul_inv (by norm_num) hκ]
    have hx : sobolevX (-1 : ℝ) κ (m + 1) ⟨0, Nat.succ_pos m⟩ j = 0 :=
      sobolevX_row_zero_eq_zero_of_neg_one_left κ (Nat.succ_pos m) j
    change sobolevDelta (-1) κ 0 * sobolevX (-1 : ℝ) κ (m + 1) ⟨0, Nat.succ_pos m⟩ j *
      (sobolevDelta (-1) κ j.1)⁻¹ = 0
    rw [hx, mul_zero, zero_mul]
  have htrail : (sobolevComradeC (-1 : ℝ) κ (m + 1)).submatrix Fin.succ Fin.succ =
      sobolevTrailingSym (-1 : ℝ) κ m := by
    ext i j
    rw [submatrix_apply, sobolevComradeC_eq_symTridiagT_add_rankOne (by norm_num) hκ,
      Matrix.add_apply, vecMulVec_apply, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero j.1),
      mul_zero, add_zero, sobolevTrailingSym_def, submatrix_apply]
  have hsub : ((sobolevComradeC (-1 : ℝ) κ (m + 1)).charmatrix).submatrix Fin.succ
      (0 : Fin (m + 1)).succAbove = (sobolevTrailingSym (-1 : ℝ) κ m).charmatrix := by
    ext i j
    rw [Fin.succAbove_zero, submatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, ← htrail, submatrix_apply]
    · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      simp [charmatrix_apply_ne, hij, hne, ← htrail, submatrix_apply]
  rw [charpoly, det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hc00 : (sobolevComradeC (-1 : ℝ) κ (m + 1)).charmatrix 0 0 = X := by
      rw [charmatrix_apply_eq, hrow0 0, map_zero, sub_zero]
    rw [Fin.val_zero, pow_zero, one_mul, hc00, hsub, charpoly]
  · intro j _ hj
    have hc0j : (sobolevComradeC (-1 : ℝ) κ (m + 1)).charmatrix 0 j = 0 := by
      rw [charmatrix_apply_ne _ _ _ hj.symm, hrow0 j, map_zero, neg_zero]
    rw [hc0j, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ 0) hnot

/-- Characteristic polynomial factorization at `κ = -1` and `-1 ≤ α`:
`(sobolevComradeC α (-1) (m + 1)).charpoly = X * (sobolevTrailingSym α (-1) m).charpoly`. -/
theorem charpoly_sobolevComradeC_neg_one_right {α : ℝ} (hα : -1 ≤ α) (m : ℕ) :
    (sobolevComradeC α (-1 : ℝ) (m + 1)).charpoly =
      X * (sobolevTrailingSym α (-1 : ℝ) m).charpoly := by
  rw [sobolevComradeC_swap, sobolevTrailingSym_swap]
  exact charpoly_sobolevComradeC_neg_one_left hα m

private lemma dotProduct_mulVec_symTridiag (k : ℕ) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ)
    (v : Fin (k + 1) → ℝ) :
    v ⬝ᵥ symTridiag (k + 1) a b *ᵥ v =
      (∑ r : Fin (k + 1), a r * v r ^ 2) + 2 * ∑ i : Fin k, b i * (v i.castSucc * v i.succ) := by
  have hmul : ∀ r : Fin (k + 1), (symTridiag (k + 1) a b *ᵥ v) r =
      a r * v r +
        (if h : r.1 < k then b ⟨r.1, h⟩ * v ⟨r.1 + 1, by omega⟩ else 0) +
        (if h : 0 < r.1 then b ⟨r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0) := by
    intro r
    rw [mulVec, dotProduct]
    have hterm : ∀ c : Fin (k + 1), symTridiag (k + 1) a b r c * v c =
        (if c = r then a r * v r else 0) +
        (if h : r.1 < k ∧ c.1 = r.1 + 1 then
          b ⟨r.1, h.1⟩ * v ⟨r.1 + 1, by omega⟩ else 0) +
        (if h : 0 < r.1 ∧ c.1 = r.1 - 1 then
          b ⟨r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0) := by
      intro c
      by_cases hrc : r = c
      · subst hrc
        rw [symTridiag_apply_self, ite_eq_left rfl, dite_eq_right (by omega),
          dite_eq_right (by omega), add_zero, add_zero]
      · rw [ite_eq_right (Ne.symm hrc)]
        have hr_lt : r.1 < k + 1 := r.isLt
        have hc_lt : c.1 < k + 1 := c.isLt
        by_cases h1 : r.1 + 1 = c.1
        · have hc_eq : c = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hsub1 : symTridiag (k + 1) a b r c = b ⟨r.1, by omega⟩ := by
            have hs := symTridiag_succ a b ⟨r.1, by omega⟩
            have hca : (⟨r.1 + 1, by omega⟩ : Fin (k + 1)) = c := hc_eq.symm
            have hra : (⟨r.1, by omega⟩ : Fin (k + 1)) = r := rfl
            rwa [hra, hca] at hs
          have hvc : v c = v ⟨r.1 + 1, by omega⟩ := congrArg v hc_eq
          rw [hsub1, dite_eq_left ⟨by omega, h1.symm⟩, dite_eq_right (by omega),
            zero_add, add_zero, hvc]
        · rw [dite_eq_right (fun h ↦ h1 h.2.symm)]
          by_cases h2 : c.1 + 1 = r.1
          · have hc_eq : c = ⟨r.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hsub2 : symTridiag (k + 1) a b r c = b ⟨r.1 - 1, by omega⟩ := by
              have hs := symTridiag_pred a b ⟨r.1 - 1, by omega⟩
              have hra : (⟨r.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = r := Fin.ext (by dsimp; omega)
              have hca : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) = c := hc_eq.symm
              rwa [hra, hca] at hs
            have hvc : v c = v ⟨r.1 - 1, by omega⟩ := congrArg v hc_eq
            rw [hsub2, dite_eq_left ⟨by omega, by omega⟩, zero_add, zero_add, hvc]
          · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hrc h1 h2,
              dite_eq_right (fun h ↦ h2 (by omega)), zero_mul, add_zero, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hd : (∑ c : Fin (k + 1), if c = r then a r * v r else 0) = a r * v r := by simp
    have hsup : (∑ c : Fin (k + 1), if h : r.1 < k ∧ c.1 = r.1 + 1 then
        b ⟨r.1, h.1⟩ * v ⟨r.1 + 1, by omega⟩ else 0) =
        if h : r.1 < k then b ⟨r.1, h⟩ * v ⟨r.1 + 1, by omega⟩ else 0 := by
      by_cases hr : r.1 < k
      · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r.1 + 1, by omega⟩]
        · rw [dite_eq_left ⟨hr, rfl⟩]
        · intro c _ hc
          rw [dite_eq_right (fun h ↦ hc (Fin.ext h.2))]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [dite_eq_right hr, Finset.sum_eq_zero]
        intro c _
        rw [dite_eq_right (fun h ↦ hr h.1)]
    have hsub : (∑ c : Fin (k + 1), if h : 0 < r.1 ∧ c.1 = r.1 - 1 then
        b ⟨r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0) =
        if h : 0 < r.1 then b ⟨r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0 := by
      by_cases hr : 0 < r.1
      · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
        · rw [dite_eq_left ⟨hr, rfl⟩]
        · intro c _ hc
          rw [dite_eq_right (fun h ↦ hc (Fin.ext h.2))]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [dite_eq_right hr, Finset.sum_eq_zero]
        intro c _
        rw [dite_eq_right (fun h ↦ hr h.1)]
    rw [hd, hsup, hsub]
  simp_rw [dotProduct, hmul, mul_add, Finset.sum_add_distrib]
  have hdiag : (∑ r : Fin (k + 1), v r * (a r * v r)) = ∑ r : Fin (k + 1), a r * v r ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  have hsup_sum : (∑ r : Fin (k + 1),
      v r * if h : r.1 < k then b ⟨r.1, h⟩ * v ⟨r.1 + 1, by omega⟩ else 0) =
      ∑ i : Fin k, b i * (v i.castSucc * v i.succ) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last k).1 < k := by simp
    rw [dite_eq_right hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : i.castSucc.1 < k := i.isLt
    rw [dite_eq_left hi_lt]
    have h_eq : (⟨i.castSucc.1, hi_lt⟩ : Fin k) = i := Fin.ext rfl
    have hs_eq : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rw [h_eq, hs_eq]
    ring
  have hsub_sum : (∑ r : Fin (k + 1),
      v r * if h : 0 < r.1 then b ⟨r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin k, b i * (v i.castSucc * v i.succ) := by
    rw [Fin.sum_univ_succ]
    have hzero : ¬ (0 : ℕ) < (0 : Fin (k + 1)).1 := by simp
    rw [dite_eq_right hzero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left (by simp)]
    have h_eq : (⟨i.succ.1 - 1, by simp⟩ : Fin k) = i := Fin.ext (by simp)
    have hc_eq : (⟨i.succ.1 - 1, by simp⟩ : Fin (k + 1)) = i.castSucc := Fin.ext (by simp)
    rw [h_eq, hc_eq]
    ring
  rw [hdiag, hsup_sum, hsub_sum, two_mul, add_assoc]

/-- Exact sum-of-squares quadratic-form identity for `sobolevTrailingSym (-1) κ (m + 1)` when
`-1 ≤ κ`. -/
theorem dotProduct_sobolevTrailingSym_neg_one {κ : ℝ} (hκ : -1 ≤ κ) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ sobolevTrailingSym (-1 : ℝ) κ (m + 1) *ᵥ v =
      (1 + κ) * v 0 ^ 2 + ((m : ℝ) + 1) * v (Fin.last m) ^ 2 +
        ∑ i : Fin m,
          (Real.sqrt ((i.1 : ℝ) + 1) * v i.castSucc -
            Real.sqrt ((i.1 : ℝ) + 2 + κ) * v i.succ) ^ 2 := by
  rw [sobolevTrailingSym_eq_symTridiag, dotProduct_mulVec_symTridiag]
  have hsq_exp : ∀ i : Fin m,
      (Real.sqrt ((i.1 : ℝ) + 1) * v i.castSucc -
          Real.sqrt ((i.1 : ℝ) + 2 + κ) * v i.succ) ^ 2 =
        ((i.1 : ℝ) + 1) * v i.castSucc ^ 2 + ((i.1 : ℝ) + 2 + κ) * v i.succ ^ 2 -
          2 * Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2 + κ)) *
            (v i.castSucc * v i.succ) := by
    intro i
    have hi1 : (0 : ℝ) ≤ (i.1 : ℝ) + 1 := by positivity
    have hi2 : (0 : ℝ) ≤ (i.1 : ℝ) + 2 + κ := by
      have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
      linarith
    have hmul : Real.sqrt ((i.1 : ℝ) + 1) * Real.sqrt ((i.1 : ℝ) + 2 + κ) =
        Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2 + κ)) := (Real.sqrt_mul hi1 _).symm
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hi1, Real.sq_sqrt hi2]
    linear_combination -2 * v i.castSucc * v i.succ * hmul
  simp_rw [hsq_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hleft : ((m : ℝ) + 1) * v (Fin.last m) ^ 2 +
      ∑ i : Fin m, ((i.1 : ℝ) + 1) * v i.castSucc ^ 2 =
      ∑ r : Fin (m + 1), ((r.1 : ℝ) + 1) * v r ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_comm]
    simp only [Fin.val_castSucc]
  have hright : (1 + κ) * v 0 ^ 2 + ∑ i : Fin m, ((i.1 : ℝ) + 2 + κ) * v i.succ ^ 2 =
      ∑ r : Fin (m + 1), ((r.1 : ℝ) + 1 + κ) * v r ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiag : (∑ r : Fin (m + 1), (2 * (r.1 : ℝ) + 3 + (-1) + κ) * v r ^ 2) =
      (∑ r : Fin (m + 1), ((r.1 : ℝ) + 1) * v r ^ 2) +
        (∑ r : Fin (m + 1), ((r.1 : ℝ) + 1 + κ) * v r ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hcross : (2 * ∑ i : Fin m, -Real.sqrt (((i.1 : ℝ) + 2 + (-1)) * ((i.1 : ℝ) + 2 + κ)) *
      (v i.castSucc * v i.succ)) =
      -(∑ i : Fin m, 2 * Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2 + κ)) *
        (v i.castSucc * v i.succ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hdiag, ← hleft, ← hright, hcross]
  ring

/-- For `-1 ≤ κ`, the trailing `m × m` symmetric block `sobolevTrailingSym (-1) κ m` is positive
definite. -/
theorem posDef_sobolevTrailingSym_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (m : ℕ) :
    (sobolevTrailingSym (-1 : ℝ) κ m).PosDef := by
  rcases m with _ | k
  · exact PosDef.of_dotProduct_mulVec_pos (isHermitian_sobolevTrailingSym (-1) κ 0)
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx
  · refine PosDef.of_dotProduct_mulVec_pos (isHermitian_sobolevTrailingSym (-1) κ (k + 1))
      fun v hv ↦ ?_
    rw [star_trivial, dotProduct_sobolevTrailingSym_neg_one hκ k v]
    have h1 : 0 ≤ (1 + κ) * v 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ ((k : ℝ) + 1) * v (Fin.last k) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have h3 : 0 ≤ ∑ i : Fin k, (Real.sqrt ((i.1 : ℝ) + 1) * v i.castSucc -
        Real.sqrt ((i.1 : ℝ) + 2 + κ) * v i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne' (add_nonneg (add_nonneg h1 h2) h3) fun hz ↦ hv ?_
    have hz2 : ((k : ℝ) + 1) * v (Fin.last k) ^ 2 = 0 := by linarith
    have hz3 : ∑ i : Fin k, (Real.sqrt ((i.1 : ℝ) + 1) * v i.castSucc -
        Real.sqrt ((i.1 : ℝ) + 2 + κ) * v i.succ) ^ 2 = 0 := by linarith
    have hlast : v (Fin.last k) = 0 := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hkpos.ne')
    have hstep : ∀ i : Fin k,
        Real.sqrt ((i.1 : ℝ) + 1) * v i.castSucc = Real.sqrt ((i.1 : ℝ) + 2 + κ) * v i.succ := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hz3
      intro i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
    have hdown : ∀ d : ℕ, d ≤ k → v ⟨k - d, by omega⟩ = 0 := by
      intro d hd
      induction d with
      | zero => simpa [Fin.last] using hlast
      | succ d ih =>
        let i : Fin k := ⟨k - (d + 1), by omega⟩
        have hsi : i.succ = ⟨k - d, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hci : i.castSucc = ⟨k - (d + 1), by omega⟩ := rfl
        have hrec := hstep i
        rw [hsi, ih (by omega), mul_zero] at hrec
        have hsqpos : (0 : ℝ) < Real.sqrt ((i.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        rw [← hci]
        exact (mul_eq_zero.mp hrec).resolve_left hsqpos.ne'
    ext j
    have hj := hdown (k - j.1) (Nat.sub_le k j.1)
    have hjle : j.1 ≤ k := Nat.le_of_lt_succ j.isLt
    have hkeq : (⟨k - (k - j.1), by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp; omega)
    rwa [hkeq] at hj

/-- For `-1 ≤ α`, the trailing `m × m` symmetric block `sobolevTrailingSym α (-1) m` is positive
definite. -/
theorem posDef_sobolevTrailingSym_neg_one_right {α : ℝ} (hα : -1 ≤ α) (m : ℕ) :
    (sobolevTrailingSym α (-1 : ℝ) m).PosDef := by
  rw [sobolevTrailingSym_swap]
  exact posDef_sobolevTrailingSym_neg_one_left hα m

/-- At `α = -1` and `-1 ≤ κ`, `(sobolevComradeC (-1) κ n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevComradeC_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ) :
    (sobolevComradeC (-1 : ℝ) κ n).charpoly.Splits := by
  cases n with
  | zero =>
    rw [charpoly, det_fin_zero]
    exact Splits.one
  | succ m =>
    rw [charpoly_sobolevComradeC_neg_one_left hκ m]
    exact Splits.X.mul (isHermitian_sobolevTrailingSym (-1) κ m).splits_charpoly

/-- At `κ = -1` and `-1 ≤ α`, `(sobolevComradeC α (-1) n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevComradeC_neg_one_right {α : ℝ} (hα : -1 ≤ α) (n : ℕ) :
    (sobolevComradeC α (-1 : ℝ) n).charpoly.Splits := by
  rw [sobolevComradeC_swap]
  exact splits_charpoly_sobolevComradeC_neg_one_left hα n

/-- At `α = -1` and `-1 ≤ κ`, `(sobolevX (-1) κ n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevX_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ) :
    (sobolevX (-1 : ℝ) κ n).charpoly.Splits := by
  rw [← charpoly_sobolevComradeC_eq_charpoly_sobolevX (by norm_num) hκ n]
  exact splits_charpoly_sobolevComradeC_neg_one_left hκ n

/-- At `κ = -1` and `-1 ≤ α`, `(sobolevX α (-1) n).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_sobolevX_neg_one_right {α : ℝ} (hα : -1 ≤ α) (n : ℕ) :
    (sobolevX α (-1 : ℝ) n).charpoly.Splits := by
  rw [sobolevX_swap]
  exact splits_charpoly_sobolevX_neg_one_left hα n

/-- At `α = -1`, `-1 ≤ κ`, and `1 ≤ n`, `0` belongs to `spectrum ℝ (sobolevComradeC (-1) κ n)`. -/
theorem zero_mem_spectrum_sobolevComradeC_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) {n : ℕ}
    (hn : 1 ≤ n) : (0 : ℝ) ∈ spectrum ℝ (sobolevComradeC (-1 : ℝ) κ n) := by
  rw [spectrum_sobolevComradeC_eq_spectrum_sobolevX (by norm_num) hκ n]
  exact zero_mem_spectrum_sobolevX_neg_one_left κ hn

/-- At `κ = -1`, `-1 ≤ α`, and `1 ≤ n`, `0` belongs to `spectrum ℝ (sobolevComradeC α (-1) n)`. -/
theorem zero_mem_spectrum_sobolevComradeC_neg_one_right {α : ℝ} (hα : -1 ≤ α) {n : ℕ}
    (hn : 1 ≤ n) : (0 : ℝ) ∈ spectrum ℝ (sobolevComradeC α (-1 : ℝ) n) := by
  rw [sobolevComradeC_swap]
  exact zero_mem_spectrum_sobolevComradeC_neg_one_left hα hn

/-- For `-1 ≤ κ`, every real eigenvalue of `sobolevTrailingSym (-1) κ m` is strictly positive. -/
theorem pos_of_mem_spectrum_sobolevTrailingSym_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (m : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevTrailingSym (-1 : ℝ) κ m)) : 0 < μ := by
  have hT := isHermitian_sobolevTrailingSym (-1) κ m
  rw [hT.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact (posDef_sobolevTrailingSym_neg_one_left hκ m).eigenvalues_pos i

/-- For `-1 ≤ α`, every real eigenvalue of `sobolevTrailingSym α (-1) m` is strictly positive. -/
theorem pos_of_mem_spectrum_sobolevTrailingSym_neg_one_right {α : ℝ} (hα : -1 ≤ α) (m : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevTrailingSym α (-1 : ℝ) m)) : 0 < μ := by
  rw [sobolevTrailingSym_swap] at hμ
  exact pos_of_mem_spectrum_sobolevTrailingSym_neg_one_left hα m hμ

/-- At `α = -1` and `-1 ≤ κ`, every nonzero eigenvalue of `sobolevX (-1) κ n` is strictly
positive. -/
theorem pos_of_mem_spectrum_sobolevX_neg_one_left_of_ne_zero {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevX (-1 : ℝ) κ n)) (hne : μ ≠ 0) : 0 < μ := by
  cases n with
  | zero =>
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly, det_fin_zero] at hμ
    simp at hμ
  | succ m =>
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def,
      ← charpoly_sobolevComradeC_eq_charpoly_sobolevX (by norm_num) hκ (m + 1),
      charpoly_sobolevComradeC_neg_one_left hκ m, eval_mul, eval_X, mul_eq_zero] at hμ
    have hroot : (sobolevTrailingSym (-1 : ℝ) κ m).charpoly.IsRoot μ := hμ.resolve_left hne
    rw [← mem_spectrum_iff_isRoot_charpoly] at hroot
    exact pos_of_mem_spectrum_sobolevTrailingSym_neg_one_left hκ m hroot

/-- At `κ = -1` and `-1 ≤ α`, every nonzero eigenvalue of `sobolevX α (-1) n` is strictly
positive. -/
theorem pos_of_mem_spectrum_sobolevX_neg_one_right_of_ne_zero {α : ℝ} (hα : -1 ≤ α) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevX α (-1 : ℝ) n)) (hne : μ ≠ 0) : 0 < μ := by
  rw [sobolevX_swap] at hμ
  exact pos_of_mem_spectrum_sobolevX_neg_one_left_of_ne_zero hα n hμ hne

/-- At `α = -1` and `-1 ≤ κ`, every real eigenvalue of `sobolevX (-1) κ n` is nonnegative. -/
theorem nonneg_of_mem_spectrum_sobolevX_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevX (-1 : ℝ) κ n)) : 0 ≤ μ := by
  by_cases h0 : μ = 0
  · exact h0.ge
  · exact (pos_of_mem_spectrum_sobolevX_neg_one_left_of_ne_zero hκ n hμ h0).le

/-- At `κ = -1` and `-1 ≤ α`, every real eigenvalue of `sobolevX α (-1) n` is nonnegative. -/
theorem nonneg_of_mem_spectrum_sobolevX_neg_one_right {α : ℝ} (hα : -1 ≤ α) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevX α (-1 : ℝ) n)) : 0 ≤ μ := by
  rw [sobolevX_swap] at hμ
  exact nonneg_of_mem_spectrum_sobolevX_neg_one_left hα n hμ

/-- At `α = -1`, `-1 ≤ κ`, and `1 ≤ n`, `0` is the least eigenvalue in
`spectrum ℝ (sobolevX (-1) κ n)`. -/
theorem isLeast_spectrum_sobolevX_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (spectrum ℝ (sobolevX (-1 : ℝ) κ n)) 0 :=
  ⟨zero_mem_spectrum_sobolevX_neg_one_left κ hn,
    fun _ hμ ↦ nonneg_of_mem_spectrum_sobolevX_neg_one_left hκ n hμ⟩

/-- At `κ = -1`, `-1 ≤ α`, and `1 ≤ n`, `0` is the least eigenvalue in
`spectrum ℝ (sobolevX α (-1) n)`. -/
theorem isLeast_spectrum_sobolevX_neg_one_right {α : ℝ} (hα : -1 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (spectrum ℝ (sobolevX α (-1 : ℝ) n)) 0 :=
  ⟨zero_mem_spectrum_sobolevX_neg_one_right α hn,
    fun _ hμ ↦ nonneg_of_mem_spectrum_sobolevX_neg_one_right hα n hμ⟩

/-- At `α = -1` and `-1 ≤ κ`, every nonzero eigenvalue of `sobolevComradeC (-1) κ n` is strictly
positive. -/
theorem pos_of_mem_spectrum_sobolevComradeC_neg_one_left_of_ne_zero {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevComradeC (-1 : ℝ) κ n)) (hne : μ ≠ 0) : 0 < μ := by
  rw [spectrum_sobolevComradeC_eq_spectrum_sobolevX (by norm_num) hκ n] at hμ
  exact pos_of_mem_spectrum_sobolevX_neg_one_left_of_ne_zero hκ n hμ hne

/-- At `κ = -1` and `-1 ≤ α`, every nonzero eigenvalue of `sobolevComradeC α (-1) n` is strictly
positive. -/
theorem pos_of_mem_spectrum_sobolevComradeC_neg_one_right_of_ne_zero {α : ℝ} (hα : -1 ≤ α) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevComradeC α (-1 : ℝ) n)) (hne : μ ≠ 0) : 0 < μ := by
  rw [sobolevComradeC_swap] at hμ
  exact pos_of_mem_spectrum_sobolevComradeC_neg_one_left_of_ne_zero hα n hμ hne

/-- At `α = -1` and `-1 ≤ κ`, every real eigenvalue of `sobolevComradeC (-1) κ n` is nonnegative. -/
theorem nonneg_of_mem_spectrum_sobolevComradeC_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevComradeC (-1 : ℝ) κ n)) : 0 ≤ μ := by
  rw [spectrum_sobolevComradeC_eq_spectrum_sobolevX (by norm_num) hκ n] at hμ
  exact nonneg_of_mem_spectrum_sobolevX_neg_one_left hκ n hμ

/-- At `κ = -1` and `-1 ≤ α`, every real eigenvalue of `sobolevComradeC α (-1) n` is nonnegative. -/
theorem nonneg_of_mem_spectrum_sobolevComradeC_neg_one_right {α : ℝ} (hα : -1 ≤ α) (n : ℕ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sobolevComradeC α (-1 : ℝ) n)) : 0 ≤ μ := by
  rw [sobolevComradeC_swap] at hμ
  exact nonneg_of_mem_spectrum_sobolevComradeC_neg_one_left hα n hμ

/-- At `α = -1`, `-1 ≤ κ`, and `1 ≤ n`, `0` is the least eigenvalue in
`spectrum ℝ (sobolevComradeC (-1) κ n)`. -/
theorem isLeast_spectrum_sobolevComradeC_neg_one_left {κ : ℝ} (hκ : -1 ≤ κ) {n : ℕ}
    (hn : 1 ≤ n) : IsLeast (spectrum ℝ (sobolevComradeC (-1 : ℝ) κ n)) 0 :=
  ⟨zero_mem_spectrum_sobolevComradeC_neg_one_left hκ hn,
    fun _ hμ ↦ nonneg_of_mem_spectrum_sobolevComradeC_neg_one_left hκ n hμ⟩

/-- At `κ = -1`, `-1 ≤ α`, and `1 ≤ n`, `0` is the least eigenvalue in
`spectrum ℝ (sobolevComradeC α (-1) n)`. -/
theorem isLeast_spectrum_sobolevComradeC_neg_one_right {α : ℝ} (hα : -1 ≤ α) {n : ℕ}
    (hn : 1 ≤ n) : IsLeast (spectrum ℝ (sobolevComradeC α (-1) n)) 0 :=
  ⟨zero_mem_spectrum_sobolevComradeC_neg_one_right hα hn,
    fun _ hμ ↦ nonneg_of_mem_spectrum_sobolevComradeC_neg_one_right hα n hμ⟩

end NegOneBoundaryRegime

/-! ### Section 4: Non-Real Spectrum Witness -/

section NonRealSpectrumWitness

/-- Non-real spectrum witness at `n = 2`, `α = 2`, `κ = 2`:
`sobolevX 2 2 2` has characteristic polynomial `(X - C 8) ^ 2 + C 8`, strictly positive everywhere
on `ℝ`, so its characteristic polynomial does not split over `ℝ`, its real spectrum is empty, and
`8 + 2 * Real.sqrt 2 * Complex.I` lies in its complex spectrum. -/
theorem sobolevX_nonreal_spectrum_fin_two :
    (sobolevX (2 : ℝ) 2 2).charpoly = (X - C 8) ^ 2 + C 8 ∧
      (∀ x : ℝ, 0 < (sobolevX (2 : ℝ) 2 2).charpoly.eval x) ∧
      ¬ (sobolevX (2 : ℝ) 2 2).charpoly.Splits ∧
      spectrum ℝ (sobolevX (2 : ℝ) 2 2) = ∅ ∧
      8 + 2 * Real.sqrt 2 * Complex.I ∈
        spectrum ℂ ((sobolevX (2 : ℝ) 2 2).map Complex.ofReal) := by
  have htr : (sobolevX (2 : ℝ) 2 2).trace = 16 := by
    rw [trace_fin_two]
    norm_num [sobolevX_apply]
  have hdet : (sobolevX (2 : ℝ) 2 2).det = 72 := by
    rw [det_fin_two]
    norm_num [sobolevX_apply]
  have hcp : (sobolevX (2 : ℝ) 2 2).charpoly = (X - C 8) ^ 2 + C 8 := by
    rw [charpoly_fin_two, htr, hdet]
    simp only [map_ofNat]
    ring
  have hpos : ∀ x : ℝ, 0 < (sobolevX (2 : ℝ) 2 2).charpoly.eval x := by
    intro x
    rw [hcp]
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
    positivity
  have hnsplit : ¬ (sobolevX (2 : ℝ) 2 2).charpoly.Splits := by
    intro hs
    have hdeg : (sobolevX (2 : ℝ) 2 2).charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (sobolevX (2 : ℝ) 2 2).charpoly_monic.ne_zero,
        charpoly_natDegree_eq_dim]
      simp
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    exact (hpos x).ne' hx
  have hempty : spectrum ℝ (sobolevX (2 : ℝ) 2 2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def] at hx
    exact (hpos x).ne' hx
  have hcomplex : 8 + 2 * Real.sqrt 2 * Complex.I ∈
      spectrum ℂ ((sobolevX (2 : ℝ) 2 2).map Complex.ofReal) := by
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def]
    have htrC : ((sobolevX (2 : ℝ) 2 2).map Complex.ofReal).trace = 16 := by
      rw [trace_fin_two]
      simp [Matrix.map_apply, sobolevX_apply]
      norm_num
    have hdetC : ((sobolevX (2 : ℝ) 2 2).map Complex.ofReal).det = 72 := by
      rw [det_fin_two]
      simp [Matrix.map_apply, sobolevX_apply]
      norm_num
    have hcpC : ((sobolevX (2 : ℝ) 2 2).map Complex.ofReal).charpoly = (X - C 8) ^ 2 + C 8 := by
      rw [charpoly_fin_two, htrC, hdetC]
      simp only [map_ofNat]
      ring
    rw [hcpC]
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    calc (8 + 2 * (Real.sqrt 2 : ℂ) * Complex.I - 8) ^ 2 + 8
        = 4 * ((Real.sqrt 2 : ℂ) ^ 2) * Complex.I ^ 2 + 8 := by ring
      _ = 4 * 2 * (-1) + 8 := by rw [hsq, Complex.I_sq]
      _ = 0 := by norm_num
  exact ⟨hcp, hpos, hnsplit, hempty, hcomplex⟩

end NonRealSpectrumWitness

/-! ### Section 5: Eigenvalue Condition Number and Perturbation Bound -/

section EigenvalueConditioning

/-- The eigenvalue condition number `|inner ℝ w v|⁻¹` associated with a pair of left and right
vectors `w, v : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eigCondNumber {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |inner ℝ w v|⁻¹

/-- Definitional expansion of `eigCondNumber`. -/
theorem eigCondNumber_def {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    eigCondNumber w v = |inner ℝ w v|⁻¹ := rfl

/-- Nonnegativity of `eigCondNumber`. -/
theorem eigCondNumber_nonneg {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ eigCondNumber w v := by
  rw [eigCondNumber_def]
  exact inv_nonneg.mpr (abs_nonneg _)

/-- Symmetry of `eigCondNumber` in `w` and `v`. -/
theorem eigCondNumber_symm {n : ℕ} (w v : EuclideanSpace ℝ (Fin n)) :
    eigCondNumber w v = eigCondNumber v w := by
  rw [eigCondNumber_def, eigCondNumber_def, real_inner_comm]

/-- For unit vectors `w, v : EuclideanSpace ℝ (Fin n)` with `inner ℝ w v ≠ 0`,
`1 ≤ eigCondNumber w v`. -/
theorem one_le_eigCondNumber {n : ℕ} {w v : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hinner : inner ℝ w v ≠ 0) :
    1 ≤ eigCondNumber w v := by
  rw [eigCondNumber_def]
  have hle : |inner ℝ w v| ≤ 1 := by
    simpa [hw, hv] using abs_real_inner_le_norm w v
  exact one_le_inv₀ (abs_pos.mpr hinner) |>.mpr hle

private lemma inner_toLp_transpose_mulVec_of_mem_orthogonalGroup {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 (Qᵀ *ᵥ x.ofLp)) (WithLp.toLp 2 (Qᵀ *ᵥ y.ofLp)) = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change (Qᵀ *ᵥ y.ofLp) ⬝ᵥ (Qᵀ *ᵥ x.ofLp) = y.ofLp ⬝ᵥ x.ofLp
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hQ,
    one_mulVec]

/-- Orthogonal similarity transformation by `Q ∈ orthogonalGroup (Fin n) ℝ` preserves vector norms
and `eigCondNumber w v`. -/
theorem eigCondNumber_orthogonal_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (w v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Qᵀ *ᵥ w.ofLp)‖ = ‖w‖ ∧
      ‖WithLp.toLp 2 (Qᵀ *ᵥ v.ofLp)‖ = ‖v‖ ∧
      eigCondNumber (WithLp.toLp 2 (Qᵀ *ᵥ w.ofLp)) (WithLp.toLp 2 (Qᵀ *ᵥ v.ofLp)) =
        eigCondNumber w v := by
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (Qᵀ *ᵥ x.ofLp)‖ = ‖x‖ := fun x ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      inner_toLp_transpose_mulVec_of_mem_orthogonalGroup hQ x x]
  refine ⟨hnorm w, hnorm v, ?_⟩
  rw [eigCondNumber_def, eigCondNumber_def,
    inner_toLp_transpose_mulVec_of_mem_orthogonalGroup hQ w v]

/-- First-order eigenvalue perturbation bound: if `w` is a unit left eigenvector of `A` with
eigenvalue `lam₀`, `v` is a unit right eigenvector of `A + E` with eigenvalue `μ`, and
`inner ℝ w v ≠ 0`, then `|μ - lam₀| ≤ eigCondNumber w v * ‖E‖`. -/
theorem abs_sub_eigenvalue_le_eigCondNumber_mul {n : ℕ}
    (A E : Matrix (Fin n) (Fin n) ℝ) {w v : EuclideanSpace ℝ (Fin n)} {lam₀ μ : ℝ}
    (hw_eig : w.ofLp ᵥ* A = lam₀ • w.ofLp)
    (hv_eig : (A + E) *ᵥ v.ofLp = μ • v.ofLp)
    (hw_norm : ‖w‖ = 1) (hv_norm : ‖v‖ = 1) (hinner : inner ℝ w v ≠ 0) :
    |μ - lam₀| ≤ eigCondNumber w v * ‖E‖ := by
  have hinner_diff : (μ - lam₀) * inner ℝ w v = inner ℝ w (WithLp.toLp 2 (E *ᵥ v.ofLp)) := by
    have hL : inner ℝ w (WithLp.toLp 2 ((A + E) *ᵥ v.ofLp)) = μ * inner ℝ w v := by
      have hvec : WithLp.toLp 2 ((A + E) *ᵥ v.ofLp) = μ • v := by
        apply WithLp.ofLp_injective 2
        simpa using hv_eig
      rw [hvec, inner_smul_right]
    have hR : inner ℝ w (WithLp.toLp 2 ((A + E) *ᵥ v.ofLp)) =
        lam₀ * inner ℝ w v + inner ℝ w (WithLp.toLp 2 (E *ᵥ v.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      change ((A + E) *ᵥ v.ofLp) ⬝ᵥ w.ofLp =
        lam₀ * (v.ofLp ⬝ᵥ w.ofLp) + (E *ᵥ v.ofLp) ⬝ᵥ w.ofLp
      rw [add_mulVec, add_dotProduct]
      congr 1
      rw [dotProduct_comm, dotProduct_mulVec, hw_eig, smul_dotProduct, smul_eq_mul,
        dotProduct_comm]
    linarith
  have hcs : |(μ - lam₀) * inner ℝ w v| ≤ ‖E‖ := by
    rw [hinner_diff]
    have h1 := abs_real_inner_le_norm w (WithLp.toLp 2 (E *ᵥ v.ofLp))
    have h2 : ‖WithLp.toLp 2 (E *ᵥ v.ofLp)‖ ≤ ‖E‖ * ‖v‖ := by
      simpa using E.l2_opNorm_mulVec v
    rw [hw_norm, one_mul] at h1
    rw [hv_norm, mul_one] at h2
    exact h1.trans h2
  rw [abs_mul] at hcs
  have hpos : 0 < |inner ℝ w v| := abs_pos.mpr hinner
  rw [eigCondNumber_def, inv_mul_eq_div]
  exact (le_div_iff₀ hpos).mpr hcs

/-- Concrete `Fin 2` eigenvalue conditioning witness at `n = 2, α = 1, κ = 1`:
`sobolevComradeC 1 1 2 = sobolevX 1 1 2` has eigenvalue `3` with unit left/right eigenvectors `w`
and `v` giving `eigCondNumber w v = Real.sqrt 85 / 6 ≥ 1`; orthogonal similarity preserves
`eigCondNumber`, whereas the non-orthogonal diagonal similarity `S = diagonal ![1, 16]` preserves
the eigenvalue `3` while strictly increasing `eigCondNumber` to `Real.sqrt 1105 / 12`. -/
theorem sobolev_eigCondNumber_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := sobolevX 1 1 2
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 5, 2 / Real.sqrt 5]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / Real.sqrt 17, 1 / Real.sqrt 17]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (16 : ℝ)]
    let wS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8 / Real.sqrt 65, 1 / Real.sqrt 65]
    let vS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 17, 4 / Real.sqrt 17]
    sobolevComradeC 1 1 2 = A ∧
      w.ofLp ᵥ* A = (3 : ℝ) • w.ofLp ∧
      A *ᵥ v.ofLp = (3 : ℝ) • v.ofLp ∧
      ‖w‖ = 1 ∧ ‖v‖ = 1 ∧
      eigCondNumber w v = Real.sqrt 85 / 6 ∧
      1 ≤ eigCondNumber w v ∧
      Q ∈ orthogonalGroup (Fin 2) ℝ ∧
      eigCondNumber (WithLp.toLp 2 (Qᵀ *ᵥ w.ofLp)) (WithLp.toLp 2 (Qᵀ *ᵥ v.ofLp)) =
        eigCondNumber w v ∧
      wS.ofLp ᵥ* (S * A * S⁻¹) = (3 : ℝ) • wS.ofLp ∧
      (S * A * S⁻¹) *ᵥ vS.ofLp = (3 : ℝ) • vS.ofLp ∧
      ‖wS‖ = 1 ∧ ‖vS‖ = 1 ∧
      eigCondNumber wS vS = Real.sqrt 1105 / 12 ∧
      eigCondNumber w v < eigCondNumber wS vS := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := sobolevX 1 1 2
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 5, 2 / Real.sqrt 5]
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / Real.sqrt 17, 1 / Real.sqrt 17]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  set S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (16 : ℝ)]
  set wS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8 / Real.sqrt 65, 1 / Real.sqrt 65]
  set vS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 17, 4 / Real.sqrt 17]
  have hC_eq : sobolevComradeC 1 1 2 = A := by
    ext i j
    rw [sobolevComradeC_apply_mul_inv (by norm_num) (by norm_num)]
    fin_cases i <;> fin_cases j <;> simp [A, sobolevDelta_zero, sobolevDelta_one]
  have hA_entry : ∀ i j : Fin 2, A i j =
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | _, _ => 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, sobolevX_apply]
  have hw_eig : w.ofLp ᵥ* A = (3 : ℝ) • w.ofLp := by
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, w, hA_entry] <;> ring
  have hv_eig : A *ᵥ v.ofLp = (3 : ℝ) • v.ofLp := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, v, hA_entry] <;> ring
  have hnorm_pair : ∀ (a b r : ℝ), 0 < r → a ^ 2 + b ^ 2 = r →
      ‖WithLp.toLp 2 ![a / Real.sqrt r, b / Real.sqrt r]‖ = 1 := fun a b r hr hab ↦ by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    calc Real.sqrt (a / Real.sqrt r * (a / Real.sqrt r) + b / Real.sqrt r * (b / Real.sqrt r))
        = Real.sqrt ((a ^ 2 + b ^ 2) / Real.sqrt r ^ 2) := by ring_nf
      _ = Real.sqrt (r / r) := by rw [hab, hsq]
      _ = 1 := by rw [div_self hr.ne', Real.sqrt_one]
  have hw_norm : ‖w‖ = 1 := hnorm_pair 1 2 5 (by norm_num) (by norm_num)
  have hv_norm : ‖v‖ = 1 := hnorm_pair 4 1 17 (by norm_num) (by norm_num)
  have hinner_wv : inner ℝ w v = 6 / Real.sqrt 85 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, w, v, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hmul : Real.sqrt 17 * Real.sqrt 5 = Real.sqrt 85 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    field_simp
    rw [← hmul]
    ring
  have hcond_wv : eigCondNumber w v = Real.sqrt 85 / 6 := by
    rw [eigCondNumber_def, hinner_wv, abs_of_pos (by positivity), inv_div]
  have hcond_ge : 1 ≤ eigCondNumber w v :=
    one_le_eigCondNumber hw_norm hv_norm (by rw [hinner_wv]; positivity)
  have hQ_mem : Q ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Q]
  have hQ_cond := (eigCondNumber_orthogonal_conj hQ_mem w v).2.2
  have hS_inv : S⁻¹ = diagonal ![1, (1 / 16 : ℝ)] := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hSAS_entry : ∀ i j : Fin 2, (S * A * S⁻¹) i j =
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => -1 / 4 | 1, 0 => -8 | 1, 1 => 5 | _, _ => 0 := by
    intro i j
    rw [hS_inv, mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num [hA_entry]
  have hwS_eig : wS.ofLp ᵥ* (S * A * S⁻¹) = (3 : ℝ) • wS.ofLp := by
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, wS, hSAS_entry] <;> ring
  have hvS_eig : (S * A * S⁻¹) *ᵥ vS.ofLp = (3 : ℝ) • vS.ofLp := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, vS, hSAS_entry] <;> ring
  have hwS_norm : ‖wS‖ = 1 := hnorm_pair 8 1 65 (by norm_num) (by norm_num)
  have hvS_norm : ‖vS‖ = 1 := hnorm_pair 1 4 17 (by norm_num) (by norm_num)
  have hinner_S : inner ℝ wS vS = 12 / Real.sqrt 1105 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, wS, vS, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hmul : Real.sqrt 17 * Real.sqrt 65 = Real.sqrt 1105 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    field_simp
    rw [← hmul]
    ring
  have hcond_S : eigCondNumber wS vS = Real.sqrt 1105 / 12 := by
    rw [eigCondNumber_def, hinner_S, abs_of_pos (by positivity), inv_div]
  have hlt_cond : eigCondNumber w v < eigCondNumber wS vS := by
    rw [hcond_wv, hcond_S]
    have hsqrt_scale : Real.sqrt 85 / 6 = Real.sqrt 340 / 12 := by
      have h340 : Real.sqrt 340 = 2 * Real.sqrt 85 := by
        rw [show (340 : ℝ) = 2 ^ 2 * 85 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h340]
      ring
    rw [hsqrt_scale]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨hC_eq, hw_eig, hv_eig, hw_norm, hv_norm, hcond_wv, hcond_ge, hQ_mem, hQ_cond,
    hwS_eig, hvS_eig, hwS_norm, hvS_norm, hcond_S, hlt_cond⟩

end EigenvalueConditioning

end Papers.«arxiv_2503_20567»
