module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Spectral Radius of `2 × 2` Nonnegative Matrices and Collatz's Generalized Contraction Theorem

Closed-form spectral radius formulas, small-gain criteria, and resolvent positivity for `2 × 2`
entrywise nonnegative real matrices, together with Collatz's vector-norm generalized Banach
fixed-point theorem on products of complete normed spaces.

## Main declarations

* `Papers.arxiv_2503_09471.mat2x2`, `Papers.arxiv_2503_09471.mat2x2_trace`,
  `Papers.arxiv_2503_09471.mat2x2_det`: constructor and algebraic simplifications for `2 × 2`
  real matrices.
* `Papers.arxiv_2503_09471.perronRoot_fin_two_eq_max`,
  `Papers.arxiv_2503_09471.continuous_perronRoot_fin_two`,
  `Papers.arxiv_2503_09471.perronRoot_fin_two_eq`,
  `Papers.arxiv_2503_09471.perronRoot_fin_two_eq_trace_of_det_eq_zero`: exact formula and global
  continuity of `Matrix.perronRoot` on `Matrix (Fin 2) (Fin 2) ℝ`, specializing on entrywise
  nonnegative matrices to `(M.trace + √((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2` and to
  `M.trace` when `M.det = 0`.
* `Papers.arxiv_2503_09471.perronRoot_fin_two_lt_one_iff`,
  `Papers.arxiv_2503_09471.spectralRadius_fin_two_lt_one_iff`: exact trace-determinant small-gain
  characterization `Matrix.perronRoot M < 1 ↔ -1 + M.trace < M.det ∧ M.det < 1` for entrywise
  nonnegative `2 × 2` matrices.
* `Papers.arxiv_2503_09471.diag_lt_one_of_perronRoot_lt_one`,
  `Papers.arxiv_2503_09471.one_sub_trace_add_det_pos`,
  `Papers.arxiv_2503_09471.isUnit_one_sub_of_perronRoot_lt_one`,
  `Papers.arxiv_2503_09471.inv_one_sub_fin_two_of_ne_zero`,
  `Papers.arxiv_2503_09471.inv_one_sub_fin_two`,
  `Papers.arxiv_2503_09471.inv_one_sub_nonneg`,
  `Papers.arxiv_2503_09471.inv_one_sub_diag_pos`: diagonal bounds, positivity of
  `1 - M.trace + M.det`, invertibility of `1 - M`, explicit `2 × 2` adjugate inverse formula, and
  entrywise nonnegativity and diagonal strict positivity of `(1 - M)⁻¹`.
* `Papers.arxiv_2503_09471.tendsto_perronRoot_fin_two`,
  `Papers.arxiv_2503_09471.eventually_perronRoot_fin_two_lt_one`: limit preservation and eventual
  subcriticality `Matrix.perronRoot (P t) < 1` along converging families of `2 × 2` matrices.
* `Papers.arxiv_2503_09471.IsCollatzContraction`,
  `Papers.arxiv_2503_09471.collatz_contraction_on_closed_prod`,
  `Papers.arxiv_2503_09471.collatz_contraction_existsUnique`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.existsUnique_fixedPoint`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.fixedPoint`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.tendsto_iterate_fixedPoint`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.fixedPoint_mem_prod_of_isClosed`,
  `Papers.arxiv_2503_09471.norm_le_of_isFixedPt_collatz`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.norm_fixedPoint_le`,
  `Papers.arxiv_2503_09471.IsCollatzContraction.norm_fixedPoint_le_of_add`: Collatz's generalized
  Banach fixed-point theorem, global Picard iteration convergence, closed product-set invariance,
  and explicit `(1 - M)⁻¹` componentwise norm bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09471v1`):
* `\label{ISGC}` and the remark following `\label{th:main-result}` (`main.tex` lines 259–262,
  292–295): `perronRoot_fin_two_lt_one_iff`, `spectralRadius_fin_two_lt_one_iff`.
* Step 2 of `\label{th:main-result}` (`main.tex` lines 356–416, 437–441): `inv_one_sub_fin_two`,
  `inv_one_sub_nonneg`, `IsCollatzContraction`, `collatz_contraction_on_closed_prod`,
  `IsCollatzContraction.existsUnique_fixedPoint`, `IsCollatzContraction.tendsto_iterate_fixedPoint`,
  `IsCollatzContraction.fixedPoint_mem_prod_of_isClosed`,
  `IsCollatzContraction.norm_fixedPoint_le`, `IsCollatzContraction.norm_fixedPoint_le_of_add`.
* `\label{sledstvie}` and `\label{ex2}` (`main.tex` lines 518–536, 686–696):
  `eventually_perronRoot_fin_two_lt_one`, `perronRoot_fin_two_eq_trace_of_det_eq_zero`.

## Formalization Notes

In `main.tex` lines 271–273 and 410–425 (`arXiv:2503.09471v1`), the displayed componentwise
expansions after multiplying by `(I - Π(t₀))⁻¹` write `1 - π₁₁(t₀)` in the first component and
`1 - π₂₂(t₀)` in the second component (and line 414 writes `‖g₂‖_{ω₁,T}` in place of
`‖g₂‖_{ω₂,T}`), whereas lines 395–401 display the adjugate matrix with diagonal entries
`1 - π₂₂(t₀)` and `1 - π₁₁(t₀)`. Here `inv_one_sub_fin_two` and
`IsCollatzContraction.norm_fixedPoint_le` prove the exact adjugate coefficients `1 - M 1 1` in the
first component and `1 - M 0 0` in the second component.
-/

public section

open scoped Matrix NNReal ENNReal Topology
open Filter Set

namespace Papers.arxiv_2503_09471

/-! ### 1. `2 × 2` real matrix constructor and basic algebra -/

section Mat2x2

/-- Explicit constructor for a `2 × 2` real matrix with entries `m₀₀`, `m₀₁`, `m₁₀`, `m₁₁`. -/
@[expose] def mat2x2 (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => m₀₀ | 0, 1 => m₀₁ | 1, 0 => m₁₀ | 1, 1 => m₁₁

theorem mat2x2_def (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) :
    mat2x2 m₀₀ m₀₁ m₁₀ m₁₁ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => m₀₀ | 0, 1 => m₀₁ | 1, 0 => m₁₀ | 1, 1 => m₁₁ := rfl

@[simp, grind =] theorem mat2x2_apply_zero_zero (a b c d : ℝ) : mat2x2 a b c d 0 0 = a := rfl
@[simp, grind =] theorem mat2x2_apply_zero_one (a b c d : ℝ) : mat2x2 a b c d 0 1 = b := rfl
@[simp, grind =] theorem mat2x2_apply_one_zero (a b c d : ℝ) : mat2x2 a b c d 1 0 = c := rfl
@[simp, grind =] theorem mat2x2_apply_one_one (a b c d : ℝ) : mat2x2 a b c d 1 1 = d := rfl

/-- Every `2 × 2` real matrix equals `mat2x2` of its four entries. -/
theorem eq_mat2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = mat2x2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The trace of `mat2x2 a b c d` is `a + d`. -/
@[simp, grind =]
theorem mat2x2_trace (a b c d : ℝ) : (mat2x2 a b c d).trace = a + d := by
  rw [Matrix.trace_fin_two]; rfl

/-- The determinant of `mat2x2 a b c d` is `a * d - b * c`. -/
@[simp, grind =]
theorem mat2x2_det (a b c d : ℝ) : (mat2x2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

/-- Entrywise nonnegativity of `mat2x2 a b c d` holds iff all four entries are nonnegative. -/
theorem mat2x2_nonneg_iff {a b c d : ℝ} :
    (∀ i j, 0 ≤ mat2x2 a b c d i j) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [mat2x2_apply_zero_zero, mat2x2_apply_zero_one, mat2x2_apply_one_zero,
    mat2x2_apply_one_one]
  tauto

end Mat2x2

/-! ### 2. Closed-form Perron root, small-gain criterion, and `(1 - M)⁻¹` for `2 × 2` matrices -/

section PerronRootFinTwo

private lemma trace_sq_sub_four_det_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

private lemma discr_fin_two_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 :=
  add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hM 0 1)) (hM 1 0))

private lemma trace_fin_two_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ M.trace := by
  rw [Matrix.trace_fin_two]
  exact add_nonneg (hM 0 0) (hM 1 1)

private lemma mem_spectrum_map_ofReal_fin_two_iff_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  have htr : (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
    simp [Matrix.trace_fin_two]
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by
    simp [Matrix.det_fin_two]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp [htr, hdet]

/-- Exact closed-form formula for the real Perron root (spectral radius) of an arbitrary `2 × 2`
real matrix `M`, covering both real-eigenvalue and complex-conjugate-eigenvalue regimes:
`Matrix.perronRoot M = max ((|M.trace| + √(M.trace ^ 2 - 4 * M.det)) / 2) (√M.det)`
(where `Real.sqrt` vanishes on nonpositive arguments). -/
theorem perronRoot_fin_two_eq_max (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.perronRoot M =
      max ((|M.trace| + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) (Real.sqrt M.det) := by
  rcases le_or_gt 0 (M.trace ^ 2 - 4 * M.det) with hΔ | hΔ
  · set s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hΔ
    have hs2c : (s : ℂ) ^ 2 = (M.trace : ℂ) ^ 2 - 4 * (M.det : ℂ) := by exact_mod_cast hs2
    set r₁ : ℝ := (M.trace + s) / 2
    set r₂ : ℝ := (M.trace - s) / 2
    set ρ : ℝ := (|M.trace| + s) / 2
    have hρ_nn : 0 ≤ ρ := by positivity
    have heig (z : ℂ) : z ∈ spectrum ℂ (M.map Complex.ofReal) ↔
        z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
      rw [mem_spectrum_map_ofReal_fin_two_iff_quad]
      have hfac : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := by
        simp only [r₁, r₂]
        push_cast
        linear_combination hs2c / 4
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hr₁_le : |r₁| ≤ ρ := by
      rw [abs_le]
      constructor <;> dsimp [r₁, ρ] <;> linarith [le_abs_self M.trace, neg_le_abs M.trace]
    have hr₂_le : |r₂| ≤ ρ := by
      rw [abs_le]
      constructor <;> dsimp [r₂, ρ] <;> linarith [le_abs_self M.trace, neg_le_abs M.trace]
    have hspec : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal ρ := by
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        rcases (heig z).mp hz with rfl | rfl
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hr₁_le
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hr₂_le
      · rcases le_or_gt 0 M.trace with htr | htr
        · refine le_iSup₂_of_le (r₁ : ℂ) ((heig (r₁ : ℂ)).mpr (Or.inl rfl)) ?_
          have hr₁_eq : r₁ = ρ := by simp [r₁, ρ, abs_of_nonneg htr]
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, hr₁_eq,
            Real.norm_of_nonneg hρ_nn]
        · refine le_iSup₂_of_le (r₂ : ℂ) ((heig (r₂ : ℂ)).mpr (Or.inr rfl)) ?_
          have hr₂_eq : |r₂| = ρ := by
            have : r₂ = -ρ := by dsimp [r₂, ρ]; rw [abs_of_neg htr]; ring
            rw [this, abs_neg, abs_of_nonneg hρ_nn]
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, hr₂_eq]
    have hdet_le : Real.sqrt M.det ≤ ρ := by
      rcases le_or_gt M.det 0 with hd | hd
      · rw [Real.sqrt_eq_zero_of_nonpos hd]
        exact hρ_nn
      · have hd_sq : M.det ≤ (|M.trace| / 2) ^ 2 := by
          rw [div_pow, _root_.sq_abs]
          linarith
        calc Real.sqrt M.det ≤ Real.sqrt ((|M.trace| / 2) ^ 2) := Real.sqrt_le_sqrt hd_sq
          _ = |M.trace| / 2 := Real.sqrt_sq (by positivity)
          _ ≤ ρ := by dsimp [ρ]; linarith
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hρ_nn, max_eq_left hdet_le]
  · have hdet_pos : 0 < M.det := by nlinarith [sq_nonneg M.trace]
    have hneg_nn : 0 ≤ 4 * M.det - M.trace ^ 2 := by linarith
    set u : ℝ := Real.sqrt (4 * M.det - M.trace ^ 2)
    have hu2 : u ^ 2 = 4 * M.det - M.trace ^ 2 := Real.sq_sqrt hneg_nn
    have hu2c : (u : ℂ) ^ 2 = 4 * (M.det : ℂ) - (M.trace : ℂ) ^ 2 := by exact_mod_cast hu2
    set r₁ : ℂ := ⟨M.trace / 2, u / 2⟩
    set r₂ : ℂ := ⟨M.trace / 2, -(u / 2)⟩
    have heig (z : ℂ) : z ∈ spectrum ℂ (M.map Complex.ofReal) ↔ z = r₁ ∨ z = r₂ := by
      rw [mem_spectrum_map_ofReal_fin_two_iff_quad]
      have hfac : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = (z - r₁) * (z - r₂) := by
        have hr₁_eq : r₁ = ((M.trace / 2 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [r₁]
        have hr₂_eq : r₂ = ((M.trace / 2 : ℝ) : ℂ) - ((u / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [r₂]
        rw [hr₁_eq, hr₂_eq]
        push_cast; ring_nf; rw [Complex.I_sq]; linear_combination -hu2c / 4
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hr₁_norm : ‖r₁‖ = Real.sqrt M.det := by
      have hsq : ‖r₁‖ ^ 2 = M.det := by
        rw [Complex.sq_norm, Complex.normSq_mk]; linear_combination hu2 / 4
      rw [← hsq, Real.sqrt_sq (norm_nonneg r₁)]
    have hr₂_norm : ‖r₂‖ = Real.sqrt M.det := by
      have hsq : ‖r₂‖ ^ 2 = M.det := by
        rw [Complex.sq_norm, Complex.normSq_mk]; linear_combination hu2 / 4
      rw [← hsq, Real.sqrt_sq (norm_nonneg r₂)]
    have hspec : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal (Real.sqrt M.det) := by
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        rcases (heig z).mp hz with rfl | rfl
        · rw [hr₁_norm]
        · rw [hr₂_norm]
      · refine le_iSup₂_of_le r₁ ((heig r₁).mpr (Or.inl rfl)) ?_
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hr₁_norm]
    have hsqrt0 : Real.sqrt (M.trace ^ 2 - 4 * M.det) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hΔ.le
    have htr_le : (|M.trace| + 0) / 2 ≤ Real.sqrt M.det := by
      rw [add_zero]
      have hd_sq : (|M.trace| / 2) ^ 2 ≤ M.det := by
        rw [div_pow, _root_.sq_abs]
        linarith
      calc |M.trace| / 2 = Real.sqrt ((|M.trace| / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt M.det := Real.sqrt_le_sqrt hd_sq
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (Real.sqrt_nonneg M.det), hsqrt0,
      max_eq_right htr_le]

/-- Continuity of `Matrix.perronRoot` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem continuous_perronRoot_fin_two :
    Continuous (Matrix.perronRoot : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
  have heq : (Matrix.perronRoot : Matrix (Fin 2) (Fin 2) ℝ → ℝ) = fun M ↦
      max ((|M 0 0 + M 1 1| + Real.sqrt ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)))
        / 2) (Real.sqrt (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
    ext M
    rw [perronRoot_fin_two_eq_max, Matrix.trace_fin_two, Matrix.det_fin_two]
  rw [heq]
  have h00 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 := continuous_apply_apply 0 0
  have h01 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1 := continuous_apply_apply 0 1
  have h10 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0 := continuous_apply_apply 1 0
  have h11 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1 := continuous_apply_apply 1 1
  have htr : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 + M 1 1 := h00.add h11
  have hdet : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
    (h00.mul h11).sub (h01.mul h10)
  exact (((htr.abs.add ((htr.pow 2 |>.sub (continuous_const.mul hdet)).sqrt)).div_const 2).max
    hdet.sqrt)

/-- **Closed-form Perron root of a `2 × 2` nonnegative matrix**: for any entrywise nonnegative
`M : Matrix (Fin 2) (Fin 2) ℝ`,
`Matrix.perronRoot M = (M.trace + √((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2`. -/
theorem perronRoot_fin_two_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    Matrix.perronRoot M =
      (M.trace + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2 := by
  have htr : 0 ≤ M.trace := trace_fin_two_nonneg hM
  have hs_nn : 0 ≤ Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) := Real.sqrt_nonneg _
  rw [perronRoot_fin_two_eq_max, abs_of_nonneg htr, trace_sq_sub_four_det_eq]
  refine max_eq_left ?_
  rcases le_or_gt M.det 0 with hd | hd
  · rw [Real.sqrt_eq_zero_of_nonpos hd]
    positivity
  · have hd_sq : M.det ≤ (M.trace / 2) ^ 2 := by
      have h := discr_fin_two_nonneg hM
      rw [← trace_sq_sub_four_det_eq] at h
      linarith
    calc Real.sqrt M.det ≤ Real.sqrt ((M.trace / 2) ^ 2) := Real.sqrt_le_sqrt hd_sq
      _ = M.trace / 2 := Real.sqrt_sq (by positivity)
      _ ≤ (M.trace + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2 := by linarith

/-- For any entrywise nonnegative `2 × 2` real matrix with zero determinant, the Perron root
equals its trace. -/
theorem perronRoot_fin_two_eq_trace_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hdet : M.det = 0) :
    Matrix.perronRoot M = M.trace := by
  rw [perronRoot_fin_two_eq hM, ← trace_sq_sub_four_det_eq, hdet, mul_zero, sub_zero,
    Real.sqrt_sq (trace_fin_two_nonneg hM)]
  ring

/-- Each diagonal entry of an entrywise nonnegative `2 × 2` matrix is bounded above by its Perron
root. -/
theorem diag_le_perronRoot_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (i : Fin 2) : M i i ≤ Matrix.perronRoot M := by
  have habs : |M 0 0 - M 1 1| ≤ Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ 4 * M 0 1 * M 1 0 :=
      mul_nonneg (mul_nonneg (by norm_num) (hM 0 1)) (hM 1 0)
    linarith
  have h1 := le_abs_self (M 0 0 - M 1 1)
  have h2 := neg_le_abs (M 0 0 - M 1 1)
  revert i
  rw [Fin.forall_fin_two, perronRoot_fin_two_eq hM, Matrix.trace_fin_two]
  constructor <;> linarith

/-- **Trace-determinant small-gain criterion for `2 × 2` nonnegative matrices**: for any entrywise
nonnegative `M : Matrix (Fin 2) (Fin 2) ℝ`,
`Matrix.perronRoot M < 1 ↔ -1 + M.trace < M.det ∧ M.det < 1`. -/
theorem perronRoot_fin_two_lt_one_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    Matrix.perronRoot M < 1 ↔ -1 + M.trace < M.det ∧ M.det < 1 := by
  set s : ℝ := Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := by
    rw [Real.sq_sqrt (discr_fin_two_nonneg hM), trace_sq_sub_four_det_eq]
  constructor
  · intro hlt
    have h00_lt : M 0 0 < 1 := (diag_le_perronRoot_fin_two hM 0).trans_lt hlt
    have h11_lt : M 1 1 < 1 := (diag_le_perronRoot_fin_two hM 1).trans_lt hlt
    rw [perronRoot_fin_two_eq hM] at hlt
    have hs_lt : s < 2 - M.trace := by change (M.trace + s) / 2 < 1 at hlt; linarith
    have hsq_lt : s ^ 2 < (2 - M.trace) ^ 2 :=
      pow_lt_pow_left₀ hs_lt hs_nn (by decide)
    have hdet_gt : -1 + M.trace < M.det := by nlinarith [hs_sq, hsq_lt]
    have hdet_lt : M.det < 1 := by
      rw [Matrix.det_fin_two]
      have hoff : 0 ≤ M 0 1 * M 1 0 := mul_nonneg (hM 0 1) (hM 1 0)
      have hprod : M 0 0 * M 1 1 < 1 := by nlinarith [hM 0 0, hM 1 1, h00_lt, h11_lt]
      linarith
    exact ⟨hdet_gt, hdet_lt⟩
  · rintro ⟨hdet_gt, hdet_lt⟩
    have h2_pos : 0 < 2 - M.trace := by linarith
    have hsq_lt : s ^ 2 < (2 - M.trace) ^ 2 := by nlinarith [hs_sq, hdet_gt]
    have hs_lt : s < 2 - M.trace := by nlinarith [hs_nn, h2_pos, hsq_lt]
    rw [perronRoot_fin_two_eq hM]
    change (M.trace + s) / 2 < 1
    linarith

/-- Companion `ENNReal` small-gain characterization: for any entrywise nonnegative
`M : Matrix (Fin 2) (Fin 2) ℝ`,
`spectralRadius ℂ (M.map Complex.ofReal) < 1 ↔ -1 + M.trace < M.det ∧ M.det < 1`. -/
theorem spectralRadius_fin_two_lt_one_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 ↔ -1 + M.trace < M.det ∧ M.det < 1 := by
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one, perronRoot_fin_two_lt_one_iff hM]

/-- If `M` is entrywise nonnegative and `Matrix.perronRoot M < 1`, then both diagonal entries lie
in `[0, 1)`. -/
theorem diag_lt_one_of_perronRoot_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) :
    (0 ≤ M 0 0 ∧ M 0 0 < 1) ∧ (0 ≤ M 1 1 ∧ M 1 1 < 1) :=
  ⟨⟨hM 0 0, (diag_le_perronRoot_fin_two hM 0).trans_lt hρ⟩,
   ⟨hM 1 1, (diag_le_perronRoot_fin_two hM 1).trans_lt hρ⟩⟩

/-- If `M` is entrywise nonnegative and `Matrix.perronRoot M < 1`, then
`0 < 1 - M.trace + M.det`. -/
theorem one_sub_trace_add_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) : 0 < 1 - M.trace + M.det := by
  have h := (perronRoot_fin_two_lt_one_iff hM).mp hρ
  linarith

/-- If `M` is entrywise nonnegative and `Matrix.perronRoot M < 1`, then `1 - M` is invertible. -/
theorem isUnit_one_sub_of_perronRoot_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : Matrix.perronRoot M < 1) : IsUnit (1 - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_one_sub_fin_two]
  exact (one_sub_trace_add_det_pos hM hρ).ne'

/-- Explicit `2 × 2` adjugate inverse formula for `1 - M` whenever `1 - M.trace + M.det ≠ 0`. -/
theorem inv_one_sub_fin_two_of_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 1 - M.trace + M.det ≠ 0) :
    (1 - M)⁻¹ =
      (1 - M.trace + M.det)⁻¹ • mat2x2 (1 - M 1 1) (M 0 1) (M 1 0) (1 - M 0 0) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.smul_apply, smul_eq_mul, mat2x2_apply_zero_zero,
      mat2x2_apply_one_zero, zero_sub]
    calc (1 - M 0 0) * ((1 - M.trace + M.det)⁻¹ * (1 - M 1 1)) +
          -M 0 1 * ((1 - M.trace + M.det)⁻¹ * M 1 0)
        = (1 - M.trace + M.det)⁻¹ * (1 - M.trace + M.det) := by
            rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
      _ = 1 := inv_mul_cancel₀ hdet
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.smul_apply, smul_eq_mul, mat2x2_apply_zero_one,
      mat2x2_apply_one_one, zero_sub]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne one_ne_zero, Matrix.smul_apply, smul_eq_mul, mat2x2_apply_zero_zero,
      mat2x2_apply_one_zero, zero_sub]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne one_ne_zero, Matrix.smul_apply, smul_eq_mul, mat2x2_apply_zero_one,
      mat2x2_apply_one_one, zero_sub]
    calc -M 1 0 * ((1 - M.trace + M.det)⁻¹ * M 0 1) +
          (1 - M 1 1) * ((1 - M.trace + M.det)⁻¹ * (1 - M 0 0))
        = (1 - M.trace + M.det)⁻¹ * (1 - M.trace + M.det) := by
            rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
      _ = 1 := inv_mul_cancel₀ hdet

/-- Explicit `2 × 2` adjugate inverse formula for `1 - M` when `M` is entrywise nonnegative and
`Matrix.perronRoot M < 1`. -/
theorem inv_one_sub_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) :
    (1 - M)⁻¹ =
      (1 - M.trace + M.det)⁻¹ • mat2x2 (1 - M 1 1) (M 0 1) (M 1 0) (1 - M 0 0) :=
  inv_one_sub_fin_two_of_ne_zero (one_sub_trace_add_det_pos hM hρ).ne'

/-- If `M` is entrywise nonnegative and `Matrix.perronRoot M < 1`, then every entry of `(1 - M)⁻¹`
is nonnegative. -/
theorem inv_one_sub_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) (i j : Fin 2) : 0 ≤ (1 - M)⁻¹ i j := by
  simpa using Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt
    (fun r c ↦ hM r c) hρ i j

/-- If `M` is entrywise nonnegative and `Matrix.perronRoot M < 1`, then both diagonal entries of
`(1 - M)⁻¹` are strictly positive. -/
theorem inv_one_sub_diag_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) (i : Fin 2) : 0 < (1 - M)⁻¹ i i := by
  have hpos := one_sub_trace_add_det_pos hM hρ
  have hdiag := diag_lt_one_of_perronRoot_lt_one hM hρ
  rw [inv_one_sub_fin_two hM hρ]; revert i; rw [Fin.forall_fin_two]
  exact ⟨mul_pos (inv_pos.mpr hpos) (sub_pos.mpr hdiag.2.2),
    mul_pos (inv_pos.mpr hpos) (sub_pos.mpr hdiag.1.2)⟩

/-- Limit preservation for `Matrix.perronRoot` along any converging family of `2 × 2` real
matrices. -/
theorem tendsto_perronRoot_fin_two {α : Type*} {l : Filter α}
    {P : α → Matrix (Fin 2) (Fin 2) ℝ} {P_lim : Matrix (Fin 2) (Fin 2) ℝ}
    (htend : Tendsto P l (𝓝 P_lim)) :
    Tendsto (fun t ↦ Matrix.perronRoot (P t)) l (𝓝 (Matrix.perronRoot P_lim)) :=
  (continuous_perronRoot_fin_two.tendsto P_lim).comp htend

/-- If `P : α → Matrix (Fin 2) (Fin 2) ℝ` converges along `atTop` to `P_lim` with
`Matrix.perronRoot P_lim < 1`, then there exists a threshold `t₀_star` such that
`Matrix.perronRoot (P t₀) < 1` for all `t₀ ≥ t₀_star`. -/
theorem eventually_perronRoot_fin_two_lt_one {α : Type*} [Preorder α] [Nonempty α]
    [IsDirected α (· ≤ ·)] {P : α → Matrix (Fin 2) (Fin 2) ℝ}
    {P_lim : Matrix (Fin 2) (Fin 2) ℝ} (htend : Tendsto P atTop (𝓝 P_lim))
    (hρ : Matrix.perronRoot P_lim < 1) :
    ∃ t₀_star : α, ∀ t₀, t₀_star ≤ t₀ → Matrix.perronRoot (P t₀) < 1 :=
  ((tendsto_perronRoot_fin_two htend).eventually (gt_mem_nhds hρ)).exists_forall_of_atTop

end PerronRootFinTwo

/-! ### 3. Collatz vector-norm generalized Banach contraction theorem -/

section CollatzContraction

/-- Componentwise order preservation under `(1 - M)⁻¹`: if `M` is entrywise nonnegative with
`Matrix.perronRoot M < 1` and `(1 - M) *ᵥ ![x₁, x₂] ≤ ![b₁, b₂]`, then `(x₁, x₂)` is bounded
componentwise by `(1 - M)⁻¹ *ᵥ ![b₁, b₂]`. -/
theorem le_inv_one_sub_of_sub_mul_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hρ : Matrix.perronRoot M < 1) {x₁ x₂ b₁ b₂ : ℝ}
    (h₁ : x₁ - (M 0 0 * x₁ + M 0 1 * x₂) ≤ b₁)
    (h₂ : x₂ - (M 1 0 * x₁ + M 1 1 * x₂) ≤ b₂) :
    x₁ ≤ ((1 - M 1 1) * b₁ + M 0 1 * b₂) / (1 - M.trace + M.det) ∧
      x₂ ≤ (M 1 0 * b₁ + (1 - M 0 0) * b₂) / (1 - M.trace + M.det) := by
  have hD : 0 < 1 - M.trace + M.det := one_sub_trace_add_det_pos hM hρ
  have hdiag := diag_lt_one_of_perronRoot_lt_one hM hρ
  have hc₀ : 0 ≤ 1 - M 1 1 := sub_nonneg.mpr hdiag.2.2.le
  have hc₁ : 0 ≤ 1 - M 0 0 := sub_nonneg.mpr hdiag.1.2.le
  constructor
  · rw [le_div_iff₀ hD]
    have hmul₁ := mul_le_mul_of_nonneg_left h₁ hc₀
    have hmul₂ := mul_le_mul_of_nonneg_left h₂ (hM 0 1)
    have hid : x₁ * (1 - M.trace + M.det) =
        (1 - M 1 1) * (x₁ - (M 0 0 * x₁ + M 0 1 * x₂)) +
          M 0 1 * (x₂ - (M 1 0 * x₁ + M 1 1 * x₂)) := by
      rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
    linarith
  · rw [le_div_iff₀ hD]
    have hmul₁ := mul_le_mul_of_nonneg_left h₁ (hM 1 0)
    have hmul₂ := mul_le_mul_of_nonneg_left h₂ hc₁
    have hid : x₂ * (1 - M.trace + M.det) =
        M 1 0 * (x₁ - (M 0 0 * x₁ + M 0 1 * x₂)) +
          (1 - M 0 0) * (x₂ - (M 1 0 * x₁ + M 1 1 * x₂)) := by
      rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
    linarith

/-- Every entrywise nonnegative `2 × 2` matrix `M` with `Matrix.perronRoot M < 1` admits strictly
positive weights `w₀, w₁ > 0` and a scalar contraction factor `q ∈ [0, 1)` such that
`M *ᵥ ![w₀, w₁] ≤ q • ![w₀, w₁]`, constructed explicitly via `Matrix.perronWeight M 1`. -/
theorem exists_pos_weights_of_perronRoot_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : Matrix.perronRoot M < 1) :
    ∃ w₀ > 0, ∃ w₁ > 0, ∃ q ∈ Ico (0 : ℝ) 1,
      M 0 0 * w₀ + M 0 1 * w₁ ≤ q * w₀ ∧ M 1 0 * w₀ + M 1 1 * w₁ ≤ q * w₁ := by
  let w : Fin 2 → ℝ := Matrix.perronWeight M 1
  have hw₀_pos : 0 < w 0 := Matrix.perronWeight_pos (fun r c ↦ hM r c) hρ 0
  have hw₁_pos : 0 < w 1 := Matrix.perronWeight_pos (fun r c ↦ hM r c) hρ 1
  have hmul : M *ᵥ w = (1 : ℝ) • w - fun _ ↦ 1 := Matrix.mulVec_perronWeight hρ
  have heq₀ : M 0 0 * w 0 + M 0 1 * w 1 = w 0 - 1 := by
    have h0 := congrFun hmul 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have heq₁ : M 1 0 * w 0 + M 1 1 * w 1 = w 1 - 1 := by
    have h1 := congrFun hmul 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hw₀_ge_one : 1 ≤ w 0 := by
    have hnn : 0 ≤ M 0 0 * w 0 + M 0 1 * w 1 :=
      add_nonneg (mul_nonneg (hM 0 0) hw₀_pos.le) (mul_nonneg (hM 0 1) hw₁_pos.le)
    linarith
  have hw₁_ge_one : 1 ≤ w 1 := by
    have hnn : 0 ≤ M 1 0 * w 0 + M 1 1 * w 1 :=
      add_nonneg (mul_nonneg (hM 1 0) hw₀_pos.le) (mul_nonneg (hM 1 1) hw₁_pos.le)
    linarith
  set q : ℝ := max (1 - 1 / w 0) (1 - 1 / w 1)
  have hq_nn : 0 ≤ q := le_trans (sub_nonneg.mpr ((div_le_one hw₀_pos).mpr hw₀_ge_one))
    (le_max_left _ _)
  have hq_lt : q < 1 := max_lt_iff.mpr
    ⟨by linarith [div_pos zero_lt_one hw₀_pos], by linarith [div_pos zero_lt_one hw₁_pos]⟩
  refine ⟨w 0, hw₀_pos, w 1, hw₁_pos, q, ⟨hq_nn, hq_lt⟩, ?_, ?_⟩
  · calc M 0 0 * w 0 + M 0 1 * w 1 = (1 - 1 / w 0) * w 0 := by
          rw [heq₀]; field_simp [hw₀_pos.ne']
      _ ≤ q * w 0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hw₀_pos.le
  · calc M 1 0 * w 0 + M 1 1 * w 1 = (1 - 1 / w 1) * w 1 := by
          rw [heq₁]; field_simp [hw₁_pos.ne']
      _ ≤ q * w 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) hw₁_pos.le

section NormedProduct

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]

/-- A map `T : X₁ × X₂ → X₁ × X₂` is a Collatz contraction with gain matrix `M` if `M` is entrywise
nonnegative with `Matrix.perronRoot M < 1` and `T` satisfies the componentwise `2 × 2` matrix
Lipschitz bound controlled by `M`. -/
@[expose] def IsCollatzContraction (M : Matrix (Fin 2) (Fin 2) ℝ) (T : X₁ × X₂ → X₁ × X₂) :
    Prop :=
  (∀ i j, 0 ≤ M i j) ∧ Matrix.perronRoot M < 1 ∧
    (∀ u v : X₁ × X₂, ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖) ∧
    (∀ u v : X₁ × X₂, ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖)

theorem isCollatzContraction_def (M : Matrix (Fin 2) (Fin 2) ℝ) (T : X₁ × X₂ → X₁ × X₂) :
    IsCollatzContraction M T ↔
      (∀ i j, 0 ≤ M i j) ∧ Matrix.perronRoot M < 1 ∧
        (∀ u v : X₁ × X₂, ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖) ∧
        (∀ u v : X₁ × X₂, ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖) :=
  Iff.rfl

@[simp, grind =]
theorem isCollatzContraction_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (T : X₁ × X₂ → X₁ × X₂) :
    IsCollatzContraction M T ↔
      (∀ i j, 0 ≤ M i j) ∧ Matrix.perronRoot M < 1 ∧
        (∀ u v : X₁ × X₂, ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖) ∧
        (∀ u v : X₁ × X₂, ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖) :=
  Iff.rfl

/-- Every Collatz contraction on `X₁ × X₂` is continuous. -/
theorem IsCollatzContraction.continuous {M : Matrix (Fin 2) (Fin 2) ℝ} {T : X₁ × X₂ → X₁ × X₂}
    (hT : IsCollatzContraction M T) : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, Prod.tendsto_iff]
  have hf : Tendsto (fun u : X₁ × X₂ ↦ ‖u.1 - v.1‖) (𝓝 v) (𝓝 0) := by
    simpa using ((continuous_fst.sub (continuous_const (y := v.1))).norm).tendsto v
  have hs : Tendsto (fun u : X₁ × X₂ ↦ ‖u.2 - v.2‖) (𝓝 v) (𝓝 0) := by
    simpa using ((continuous_snd.sub (continuous_const (y := v.2))).norm).tendsto v
  have h1 : Tendsto (fun u : X₁ × X₂ ↦ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖) (𝓝 v) (𝓝 0) := by
    simpa using (hf.const_mul (M 0 0)).add (hs.const_mul (M 0 1))
  have h2 : Tendsto (fun u : X₁ × X₂ ↦ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖) (𝓝 v) (𝓝 0) := by
    simpa using (hf.const_mul (M 1 0)).add (hs.const_mul (M 1 1))
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ hT.2.2.1 u v) h1),
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ hT.2.2.2 u v) h2)⟩

/-- **Collatz's Componentwise Norm Estimate** for any fixed point `u_star` (`T u_star = u_star`):
if `‖(T 0).1‖ ≤ b₁` and `‖(T 0).2‖ ≤ b₂`, then `(‖u_star.1‖, ‖u_star.2‖)` is bounded componentwise
by `(1 - M)⁻¹ *ᵥ ![b₁, b₂]`. -/
theorem norm_le_of_isFixedPt_collatz {M : Matrix (Fin 2) (Fin 2) ℝ} {T : X₁ × X₂ → X₁ × X₂}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : Matrix.perronRoot M < 1)
    (hT₁ : ∀ u v : X₁ × X₂, ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖)
    (hT₂ : ∀ u v : X₁ × X₂, ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖)
    {u_star : X₁ × X₂} (hfix : T u_star = u_star) {b₁ b₂ : ℝ}
    (hb₁ : ‖(T 0).1‖ ≤ b₁) (hb₂ : ‖(T 0).2‖ ≤ b₂) :
    ‖u_star.1‖ ≤ ((1 - M 1 1) * b₁ + M 0 1 * b₂) / (1 - M.trace + M.det) ∧
      ‖u_star.2‖ ≤ (M 1 0 * b₁ + (1 - M 0 0) * b₂) / (1 - M.trace + M.det) := by
  refine le_inv_one_sub_of_sub_mul_le hM hρ ?_ ?_
  · have htri : ‖u_star.1‖ ≤ ‖(T 0).1‖ + ‖(T u_star).1 - (T 0).1‖ := by
      calc ‖u_star.1‖ = ‖(T u_star).1‖ := congrArg (fun x ↦ ‖x.1‖) hfix.symm
        _ ≤ ‖(T 0).1‖ + ‖(T u_star).1 - (T 0).1‖ := by
            simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (T u_star).1 (T 0).1 0
    have hlip := hT₁ u_star 0; simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hlip; linarith
  · have htri : ‖u_star.2‖ ≤ ‖(T 0).2‖ + ‖(T u_star).2 - (T 0).2‖ := by
      calc ‖u_star.2‖ = ‖(T u_star).2‖ := congrArg (fun x ↦ ‖x.2‖) hfix.symm
        _ ≤ ‖(T 0).2‖ + ‖(T u_star).2 - (T 0).2‖ := by
            simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (T u_star).2 (T 0).2 0
    have hlip := hT₂ u_star 0; simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hlip; linarith

private lemma collatz_weighted_step
    {M : Matrix (Fin 2) (Fin 2) ℝ} {T : X₁ × X₂ → X₁ × X₂} {C₁ : Set X₁} {C₂ : Set X₂}
    (hmaps : MapsTo T (C₁ ×ˢ C₂) (C₁ ×ˢ C₂)) (hM : ∀ i j, 0 ≤ M i j)
    (hT₁ : ∀ u ∈ C₁ ×ˢ C₂, ∀ v ∈ C₁ ×ˢ C₂,
      ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖)
    (hT₂ : ∀ u ∈ C₁ ×ˢ C₂, ∀ v ∈ C₁ ×ˢ C₂,
      ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖)
    {w₀ w₁ q : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hq_nn : 0 ≤ q)
    (hMw₀ : M 0 0 * w₀ + M 0 1 * w₁ ≤ q * w₀)
    (hMw₁ : M 1 0 * w₀ + M 1 1 * w₁ ≤ q * w₁)
    {u v : X₁ × X₂} (hu : u ∈ C₁ ×ˢ C₂) (hv : v ∈ C₁ ×ˢ C₂) (k : ℕ) :
    max (‖(T^[k] u).1 - (T^[k] v).1‖ / w₀) (‖(T^[k] u).2 - (T^[k] v).2‖ / w₁) ≤
      q ^ k * max (‖u.1 - v.1‖ / w₀) (‖u.2 - v.2‖ / w₁) := by
  let δ : X₁ × X₂ → X₁ × X₂ → ℝ := fun a b ↦ max (‖a.1 - b.1‖ / w₀) (‖a.2 - b.2‖ / w₁)
  have hδ_nn (a b : X₁ × X₂) : 0 ≤ δ a b :=
    le_trans (div_nonneg (norm_nonneg _) hw₀.le) (le_max_left _ _)
  have hfst_le (a b : X₁ × X₂) : ‖a.1 - b.1‖ ≤ δ a b * w₀ :=
    (div_le_iff₀ hw₀).mp (le_max_left _ _)
  have hsnd_le (a b : X₁ × X₂) : ‖a.2 - b.2‖ ≤ δ a b * w₁ :=
    (div_le_iff₀ hw₁).mp (le_max_right _ _)
  have hstep {a b : X₁ × X₂} (ha : a ∈ C₁ ×ˢ C₂) (hb : b ∈ C₁ ×ˢ C₂) :
      δ (T a) (T b) ≤ q * δ a b := by
    refine max_le ((div_le_iff₀ hw₀).mpr ?_) ((div_le_iff₀ hw₁).mpr ?_)
    · calc ‖(T a).1 - (T b).1‖ ≤ M 0 0 * ‖a.1 - b.1‖ + M 0 1 * ‖a.2 - b.2‖ := hT₁ a ha b hb
        _ ≤ M 0 0 * (δ a b * w₀) + M 0 1 * (δ a b * w₁) :=
            add_le_add (mul_le_mul_of_nonneg_left (hfst_le a b) (hM 0 0))
              (mul_le_mul_of_nonneg_left (hsnd_le a b) (hM 0 1))
        _ = δ a b * (M 0 0 * w₀ + M 0 1 * w₁) := by ring
        _ ≤ δ a b * (q * w₀) := mul_le_mul_of_nonneg_left hMw₀ (hδ_nn a b)
        _ = q * δ a b * w₀ := by ring
    · calc ‖(T a).2 - (T b).2‖ ≤ M 1 0 * ‖a.1 - b.1‖ + M 1 1 * ‖a.2 - b.2‖ := hT₂ a ha b hb
        _ ≤ M 1 0 * (δ a b * w₀) + M 1 1 * (δ a b * w₁) :=
            add_le_add (mul_le_mul_of_nonneg_left (hfst_le a b) (hM 1 0))
              (mul_le_mul_of_nonneg_left (hsnd_le a b) (hM 1 1))
        _ = δ a b * (M 1 0 * w₀ + M 1 1 * w₁) := by ring
        _ ≤ δ a b * (q * w₁) := mul_le_mul_of_nonneg_left hMw₁ (hδ_nn a b)
        _ = q * δ a b * w₁ := by ring
  change δ (T^[k] u) (T^[k] v) ≤ q ^ k * δ u v
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc δ (T (T^[k] u)) (T (T^[k] v))
        ≤ q * δ (T^[k] u) (T^[k] v) := hstep (hmaps.iterate k hu) (hmaps.iterate k hv)
      _ ≤ q * (q ^ k * δ u v) := mul_le_mul_of_nonneg_left ih hq_nn
      _ = q * q ^ k * δ u v := by ring

section Complete

variable [CompleteSpace X₁] [CompleteSpace X₂]

/-- **Collatz's Generalized Banach Contraction Theorem on Closed Product Subsets**: if `C₁ ⊆ X₁`
and `C₂ ⊆ X₂` are closed subsets with `u₀ ∈ C₁ ×ˢ C₂`, `T` maps `C₁ ×ˢ C₂` into `C₁ ×ˢ C₂`, and `T`
satisfies the componentwise `2 × 2` matrix Lipschitz bound on `C₁ ×ˢ C₂` with entrywise nonnegative
`M` satisfying `Matrix.perronRoot M < 1`, then `T` has a unique fixed point `u_star` in `C₁ ×ˢ C₂`
and the Picard iterates `T^[k] v₀` converge to `u_star` from every initial point `v₀ ∈ C₁ ×ˢ C₂`. -/
theorem collatz_contraction_on_closed_prod {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} {C₁ : Set X₁} {C₂ : Set X₂}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {u₀ : X₁ × X₂} (hu₀ : u₀ ∈ C₁ ×ˢ C₂)
    (hmaps : MapsTo T (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hM : ∀ i j, 0 ≤ M i j) (hρ : Matrix.perronRoot M < 1)
    (hT₁ : ∀ u ∈ C₁ ×ˢ C₂, ∀ v ∈ C₁ ×ˢ C₂,
      ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖)
    (hT₂ : ∀ u ∈ C₁ ×ˢ C₂, ∀ v ∈ C₁ ×ˢ C₂,
      ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖) :
    ∃ u_star : X₁ × X₂, u_star ∈ C₁ ×ˢ C₂ ∧ T u_star = u_star ∧
      (∀ v ∈ C₁ ×ˢ C₂, T v = v → v = u_star) ∧
      ∀ v₀ ∈ C₁ ×ˢ C₂, Tendsto (fun k ↦ T^[k] v₀) atTop (𝓝 u_star) := by
  obtain ⟨w₀, hw₀, w₁, hw₁, q, ⟨hq_nn, hq_lt⟩, hMw₀, hMw₁⟩ :=
    exists_pos_weights_of_perronRoot_lt_one hM hρ
  let δ : X₁ × X₂ → X₁ × X₂ → ℝ := fun u v ↦ max (‖u.1 - v.1‖ / w₀) (‖u.2 - v.2‖ / w₁)
  have hδ_nn (u v : X₁ × X₂) : 0 ≤ δ u v :=
    le_trans (div_nonneg (norm_nonneg _) hw₀.le) (le_max_left _ _)
  have hfst_le (u v : X₁ × X₂) : ‖u.1 - v.1‖ ≤ δ u v * w₀ :=
    (div_le_iff₀ hw₀).mp (le_max_left _ _)
  have hsnd_le (u v : X₁ × X₂) : ‖u.2 - v.2‖ ≤ δ u v * w₁ :=
    (div_le_iff₀ hw₁).mp (le_max_right _ _)
  have hδ_iter {u v : X₁ × X₂} (hu : u ∈ C₁ ×ˢ C₂) (hv : v ∈ C₁ ×ˢ C₂) (k : ℕ) :
      δ (T^[k] u) (T^[k] v) ≤ q ^ k * δ u v :=
    collatz_weighted_step hmaps hM hT₁ hT₂ hw₀ hw₁ hq_nn hMw₀ hMw₁ hu hv k
  have hcauchy₁ : CauchySeq fun k ↦ (T^[k] u₀).1 :=
    cauchySeq_of_le_geometric q (w₀ * δ u₀ (T u₀)) hq_lt fun k ↦ by
      rw [dist_eq_norm, Function.iterate_succ_apply]
      nlinarith [hfst_le (T^[k] u₀) (T^[k] (T u₀)), hδ_iter hu₀ (hmaps hu₀) k, hw₀]
  have hcauchy₂ : CauchySeq fun k ↦ (T^[k] u₀).2 :=
    cauchySeq_of_le_geometric q (w₁ * δ u₀ (T u₀)) hq_lt fun k ↦ by
      rw [dist_eq_norm, Function.iterate_succ_apply]
      nlinarith [hsnd_le (T^[k] u₀) (T^[k] (T u₀)), hδ_iter hu₀ (hmaps hu₀) k, hw₁]
  obtain ⟨u₁_star, hu₁_lim⟩ := cauchySeq_tendsto_of_complete hcauchy₁
  obtain ⟨u₂_star, hu₂_lim⟩ := cauchySeq_tendsto_of_complete hcauchy₂
  set u_star : X₁ × X₂ := (u₁_star, u₂_star)
  have hu_mem : u_star ∈ C₁ ×ˢ C₂ :=
    ⟨hC₁.mem_of_tendsto hu₁_lim (Eventually.of_forall fun k ↦ (hmaps.iterate k hu₀).1),
     hC₂.mem_of_tendsto hu₂_lim (Eventually.of_forall fun k ↦ (hmaps.iterate k hu₀).2)⟩
  have hTu_lim : Tendsto (fun k ↦ T (T^[k] u₀)) atTop (𝓝 (T u_star)) := by
    rw [Prod.tendsto_iff]
    have hn₁ := tendsto_iff_norm_sub_tendsto_zero.mp hu₁_lim
    have hn₂ := tendsto_iff_norm_sub_tendsto_zero.mp hu₂_lim
    have hr₁ : Tendsto (fun k ↦ M 0 0 * ‖(T^[k] u₀).1 - u_star.1‖ +
        M 0 1 * ‖(T^[k] u₀).2 - u_star.2‖) atTop (𝓝 0) := by
      simpa using (hn₁.const_mul (M 0 0)).add (hn₂.const_mul (M 0 1))
    have hr₂ : Tendsto (fun k ↦ M 1 0 * ‖(T^[k] u₀).1 - u_star.1‖ +
        M 1 1 * ‖(T^[k] u₀).2 - u_star.2‖) atTop (𝓝 0) := by
      simpa using (hn₁.const_mul (M 1 0)).add (hn₂.const_mul (M 1 1))
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hT₁ _ (hmaps.iterate k hu₀) _ hu_mem) hr₁),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hT₂ _ (hmaps.iterate k hu₀) _ hu_mem) hr₂)⟩
  have hshift_lim : Tendsto (fun k ↦ T (T^[k] u₀)) atTop (𝓝 u_star) :=
    ((tendsto_add_atTop_iff_nat 1).mpr (hu₁_lim.prodMk_nhds hu₂_lim)).congr
      fun k ↦ Function.iterate_succ_apply' T k u₀
  have hfix : T u_star = u_star := tendsto_nhds_unique hTu_lim hshift_lim
  have hfix_iter (k : ℕ) : T^[k] u_star = u_star := Function.IsFixedPt.iterate hfix k
  have huniq : ∀ v ∈ C₁ ×ˢ C₂, T v = v → v = u_star := fun v hv hTv ↦ by
    have hle : δ v u_star ≤ q * δ v u_star := by
      simpa only [Function.iterate_one, pow_one, hTv, hfix] using hδ_iter hv hu_mem 1
    have hzero : δ v u_star ≤ 0 := by nlinarith [hδ_nn v u_star, hq_lt, hle]
    exact Prod.ext
      (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [hfst_le v u_star, hw₀, hzero])))
      (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [hsnd_le v u_star, hw₁, hzero])))
  have hconv : ∀ v₀ ∈ C₁ ×ˢ C₂, Tendsto (fun k ↦ T^[k] v₀) atTop (𝓝 u_star) := fun v₀ hv₀ ↦ by
    rw [Prod.tendsto_iff]
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have h1 : Tendsto (fun k : ℕ ↦ w₀ * δ v₀ u_star * q ^ k) atTop (𝓝 0) := by
      simpa using hpow0.const_mul (w₀ * δ v₀ u_star)
    have h2 : Tendsto (fun k : ℕ ↦ w₁ * δ v₀ u_star * q ^ k) atTop (𝓝 0) := by
      simpa using hpow0.const_mul (w₁ * δ v₀ u_star)
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          have hb : ‖(T^[k] v₀).1 - (T^[k] u_star).1‖ ≤ w₀ * δ v₀ u_star * q ^ k := by
            nlinarith [hfst_le (T^[k] v₀) (T^[k] u_star), hδ_iter hv₀ hu_mem k, hw₀]
          simpa only [hfix_iter k] using hb) h1),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          have hb : ‖(T^[k] v₀).2 - (T^[k] u_star).2‖ ≤ w₁ * δ v₀ u_star * q ^ k := by
            nlinarith [hsnd_le (T^[k] v₀) (T^[k] u_star), hδ_iter hv₀ hu_mem k, hw₁]
          simpa only [hfix_iter k] using hb) h2)⟩
  exact ⟨u_star, hu_mem, hfix, huniq, hconv⟩

/-- **Collatz's Generalized Banach Contraction Theorem** on a product of complete normed spaces:
if `T : X₁ × X₂ → X₁ × X₂` satisfies the componentwise `2 × 2` matrix Lipschitz bound with
entrywise nonnegative `M` satisfying `Matrix.perronRoot M < 1`, then `T` has a unique fixed point
`u_star : X₁ × X₂` and `T^[k] u₀ → u_star` as `k → ∞` from every initial point `u₀ : X₁ × X₂`. -/
theorem collatz_contraction_existsUnique {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hM : ∀ i j, 0 ≤ M i j) (hρ : Matrix.perronRoot M < 1)
    (hT₁ : ∀ u v : X₁ × X₂, ‖(T u).1 - (T v).1‖ ≤ M 0 0 * ‖u.1 - v.1‖ + M 0 1 * ‖u.2 - v.2‖)
    (hT₂ : ∀ u v : X₁ × X₂, ‖(T u).2 - (T v).2‖ ≤ M 1 0 * ‖u.1 - v.1‖ + M 1 1 * ‖u.2 - v.2‖) :
    ∃ u_star : X₁ × X₂, T u_star = u_star ∧ (∀ v, T v = v → v = u_star) ∧
      ∀ u₀ : X₁ × X₂, Tendsto (fun k ↦ T^[k] u₀) atTop (𝓝 u_star) := by
  obtain ⟨u_star, -, hfix, huniq, hconv⟩ :=
    collatz_contraction_on_closed_prod (C₁ := univ) (C₂ := univ) isClosed_univ isClosed_univ
      (u₀ := 0) ⟨ trivial, trivial ⟩ (fun _ _ ↦ ⟨ trivial, trivial ⟩) hM hρ
      (fun u _ v _ ↦ hT₁ u v) (fun u _ v _ ↦ hT₂ u v)
  exact ⟨u_star, hfix, fun v hv ↦ huniq v ⟨trivial, trivial⟩ hv,
    fun u₀ ↦ hconv u₀ ⟨trivial, trivial⟩⟩

/-- Existence and uniqueness of a fixed point for any `IsCollatzContraction M T` on a product of
complete normed spaces. -/
theorem IsCollatzContraction.existsUnique_fixedPoint {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) :
    ∃! u_star : X₁ × X₂, T u_star = u_star := by
  obtain ⟨u_star, hfix, huniq, -⟩ :=
    collatz_contraction_existsUnique hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  exact ⟨u_star, hfix, huniq⟩

/-- The unique fixed point of a Collatz contraction `T : X₁ × X₂ → X₁ × X₂`. -/
@[expose] noncomputable def IsCollatzContraction.fixedPoint {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) : X₁ × X₂ :=
  hT.existsUnique_fixedPoint.choose

theorem IsCollatzContraction.fixedPoint_def {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) :
    hT.fixedPoint = hT.existsUnique_fixedPoint.choose := rfl

@[simp, grind =]
theorem IsCollatzContraction.isFixedPt_fixedPoint {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) :
    Function.IsFixedPt T hT.fixedPoint ↔ True :=
  iff_true_intro hT.existsUnique_fixedPoint.choose_spec.1

/-- The unique fixed point `hT.fixedPoint` satisfies `T hT.fixedPoint = hT.fixedPoint`. -/
theorem IsCollatzContraction.apply_fixedPoint {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) :
    T hT.fixedPoint = hT.fixedPoint :=
  hT.existsUnique_fixedPoint.choose_spec.1

/-- Any fixed point of a Collatz contraction `T` equals `hT.fixedPoint`. -/
theorem IsCollatzContraction.eq_fixedPoint_of_isFixedPt {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) {v : X₁ × X₂} (hv : T v = v) :
    v = hT.fixedPoint :=
  hT.existsUnique_fixedPoint.choose_spec.2 v hv

/-- Characterization of `hT.fixedPoint` by the fixed-point equation `T v = v`. -/
@[simp]
theorem IsCollatzContraction.fixedPoint_eq_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) {v : X₁ × X₂} :
    hT.fixedPoint = v ↔ T v = v :=
  ⟨fun h ↦ h ▸ hT.apply_fixedPoint, fun hv ↦ (hT.eq_fixedPoint_of_isFixedPt hv).symm⟩

/-- **Global Picard iteration convergence**: for any initial point `u₀ : X₁ × X₂`, the iterates
`T^[k] u₀` converge to `hT.fixedPoint` as `k → ∞`. -/
theorem IsCollatzContraction.tendsto_iterate_fixedPoint {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) (u₀ : X₁ × X₂) :
    Tendsto (fun k ↦ T^[k] u₀) atTop (𝓝 hT.fixedPoint) := by
  obtain ⟨u_star, hfix, -, hconv⟩ :=
    collatz_contraction_existsUnique hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  rw [← hT.eq_fixedPoint_of_isFixedPt hfix]
  exact hconv u₀

/-- **Closed product-subset invariance** for `hT.fixedPoint`: if `C₁ ⊆ X₁` and `C₂ ⊆ X₂` are
closed subsets, `u₀ ∈ C₁ ×ˢ C₂`, and `T` maps `C₁ ×ˢ C₂` into `C₁ ×ˢ C₂`, then the unique fixed
point `hT.fixedPoint` satisfies `(hT.fixedPoint).1 ∈ C₁ ∧ (hT.fixedPoint).2 ∈ C₂`. -/
theorem IsCollatzContraction.fixedPoint_mem_prod_of_isClosed {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) {C₁ : Set X₁} {C₂ : Set X₂}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {u₀ : X₁ × X₂} (hu₀ : u₀ ∈ C₁ ×ˢ C₂)
    (hmaps : MapsTo T (C₁ ×ˢ C₂) (C₁ ×ˢ C₂)) :
    (hT.fixedPoint).1 ∈ C₁ ∧ (hT.fixedPoint).2 ∈ C₂ := by
  have hlim := hT.tendsto_iterate_fixedPoint u₀
  have hiter (k : ℕ) : T^[k] u₀ ∈ C₁ ×ˢ C₂ := hmaps.iterate k hu₀
  exact ⟨hC₁.mem_of_tendsto hlim.fst_nhds (Eventually.of_forall fun k ↦ (hiter k).1),
    hC₂.mem_of_tendsto hlim.snd_nhds (Eventually.of_forall fun k ↦ (hiter k).2)⟩

/-- **Collatz Componentwise Norm Estimate** for `hT.fixedPoint`: if `‖(T 0).1‖ ≤ b₁` and
`‖(T 0).2‖ ≤ b₂`, then
`‖(hT.fixedPoint).1‖ ≤ ((1 - M 1 1) * b₁ + M 0 1 * b₂) / (1 - M.trace + M.det)` and
`‖(hT.fixedPoint).2‖ ≤ (M 1 0 * b₁ + (1 - M 0 0) * b₂) / (1 - M.trace + M.det)`. -/
theorem IsCollatzContraction.norm_fixedPoint_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    {T : X₁ × X₂ → X₁ × X₂} (hT : IsCollatzContraction M T) {b₁ b₂ : ℝ}
    (hb₁ : ‖(T 0).1‖ ≤ b₁) (hb₂ : ‖(T 0).2‖ ≤ b₂) :
    ‖(hT.fixedPoint).1‖ ≤ ((1 - M 1 1) * b₁ + M 0 1 * b₂) / (1 - M.trace + M.det) ∧
      ‖(hT.fixedPoint).2‖ ≤ (M 1 0 * b₁ + (1 - M 0 0) * b₂) / (1 - M.trace + M.det) :=
  norm_le_of_isFixedPt_collatz hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 hT.apply_fixedPoint hb₁ hb₂

/-- Specialization of `IsCollatzContraction.norm_fixedPoint_le` to operators of the form
`T u = (Q₁ + F₁ u, Q₂ + F₂ u)` with `F₁ 0 = 0`, `F₂ 0 = 0`, `‖Q₁‖ ≤ b₁`, and `‖Q₂‖ ≤ b₂`. -/
theorem IsCollatzContraction.norm_fixedPoint_le_of_add {M : Matrix (Fin 2) (Fin 2) ℝ}
    {Q₁ : X₁} {Q₂ : X₂} {F₁ : X₁ × X₂ → X₁} {F₂ : X₁ × X₂ → X₂}
    (hT : IsCollatzContraction M (fun u ↦ (Q₁ + F₁ u, Q₂ + F₂ u)))
    (hF₁ : F₁ 0 = 0) (hF₂ : F₂ 0 = 0) {b₁ b₂ : ℝ} (hb₁ : ‖Q₁‖ ≤ b₁) (hb₂ : ‖Q₂‖ ≤ b₂) :
    ‖(hT.fixedPoint).1‖ ≤ ((1 - M 1 1) * b₁ + M 0 1 * b₂) / (1 - M.trace + M.det) ∧
      ‖(hT.fixedPoint).2‖ ≤ (M 1 0 * b₁ + (1 - M 0 0) * b₂) / (1 - M.trace + M.det) := by
  refine hT.norm_fixedPoint_le ?_ ?_
  · simpa [hF₁] using hb₁
  · simpa [hF₂] using hb₂

end Complete

end NormedProduct

end CollatzContraction

end Papers.arxiv_2503_09471
