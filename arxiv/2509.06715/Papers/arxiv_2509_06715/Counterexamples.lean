module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2509_06715.Defs
public import Papers.arxiv_2509_06715.DoublyStochastic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 1 Counterexamples and Lemma 3.1 Erratum (`arXiv:2509.06715`)

This module provides shared `Fin 2` spectral stability helpers and formalizes the explicit
counterexamples from Section 1 and the Lemma 3.1 erratum of Banerjee and Chaudhury
(`arXiv:2509.06715`):

- `TwoByTwo`: `Fin 2` spectral and positive-semidefiniteness helpers (`fin_two_matrix_eq`,
  `det_sub_fin_two_entries`, `charpoly_det_fin_two`, `posSemidef_fin_two_of_nonneg`,
  `real_eig_mem_spectrum`, `exists_gt_one_mem_spectrum_of_det_one_sub_neg`,
  `exists_lt_neg_one_mem_spectrum_of_det_neg_one_sub_neg`, `isSchurStable_fin_two_entries`, and
  `isSchurStable_fin_two_iff`).
- Remark 1.3 (`swapMat2`): necessity of primitivity of `W` for Schur stability of `P(t)` and
  `R(t)`, with full matrix identities (`opP_swapMat2_eq`, `opR_swapMat2_eq`) and full spectra
  (`spectrum_opP_swapMat2`, `spectrum_opR_swapMat2`).
- Remark 1.4 (`wCounter1`, `bCounter1`): necessity of `πᵀ B e > 0` in Theorem 1.1.
- Example 1.1 (`wCounter2`, `hCounter2`, `sCounter2`, `bCounter2`): necessity of `B e ≤ ϱ(B) e` in
  Conjecture 1.1 (`counterexample2_properties`, `counterexample2_unstable`).
- Erratum counterexample to Lemma 3.1 (`erratumMat1`): `z ↦ ϱ((1 + z))` is not
  complex-differentiable at `0`.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex Filter Topology

public section

/-! ### Auxiliary `2 × 2` Spectral Lemmas -/

section TwoByTwo

/-- Entrywise characterization of `2 × 2` matrices over any type. -/
lemma fin_two_matrix_eq {R : Type*} (M : Matrix (Fin 2) (Fin 2) R)
    (a b c d : R) (h00 : M 0 0 = a) (h01 : M 0 1 = b)
    (h10 : M 1 0 = c) (h11 : M 1 1 = d) :
    M = !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Determinant of `r • 1 - !![a, b; c, d]` in terms of its entries. -/
lemma det_sub_fin_two_entries (r a b c d : ℝ) :
    (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, b; c, d]).det =
      (r - a) * (r - d) - b * c := by
  simp [Matrix.det_fin_two]

/-- Characteristic determinant of a `2 × 2` real matrix mapped into `ℂ`. -/
lemma charpoly_det_fin_two (μ : ℂ) (a b c d : ℝ) :
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ -
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).det =
      (μ - (a : ℂ)) * (μ - (d : ℂ)) - (b : ℂ) * (c : ℂ) := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.det_fin_two]
  simp

/-- A symmetric `2 × 2` real matrix with nonnegative diagonal and nonnegative determinant is
positive semidefinite. -/
lemma posSemidef_fin_two_of_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : b ^ 2 ≤ a * d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      subst hb0
      nlinarith [sq_nonneg (x 1)]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsq : 0 ≤ (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_nonneg (x 1)]
      nlinarith

/-- Any real root of `det(r I - M) = 0` belongs to `spectrum ℂ (M.map Complex.ofRealHom)`. -/
lemma real_eig_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {r : ℝ} (hdet : (r • (1 : Matrix ι ι ℝ) - M).det = 0) :
    (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap :
      algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - M.map Complex.ofRealHom =
        Complex.ofRealHom.mapMatrix (r • (1 : Matrix ι ι ℝ) - M) := by
    ext i j
    rw [Matrix.algebraMap_eq_diagonal]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hmap, ← Complex.ofRealHom.map_det, hdet, map_zero]

/-- If `det(I - M) < 0` for a `2 × 2` real matrix `M`, then `M` has a real eigenvalue `r > 1`. -/
lemma exists_gt_one_mem_spectrum_of_det_one_sub_neg {a b c d : ℝ}
    (h1 : (1 - a) * (1 - d) - b * c < 0) :
    ∃ r : ℝ, 1 < r ∧
      (r : ℂ) ∈ spectrum ℂ
        ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) := by
  let p : ℝ → ℝ := fun r ↦ (r - a) * (r - d) - b * c
  let R : ℝ := |a| + |d| + |b * c| + 2
  have h1R : 1 < R := by linarith [abs_nonneg a, abs_nonneg d, abs_nonneg (b * c)]
  have hR0 : 2 ≤ R - a := by linarith [le_abs_self a, abs_nonneg d, abs_nonneg (b * c)]
  have hR1 : |b * c| + 2 ≤ R - d := by linarith [le_abs_self d, abs_nonneg a]
  have hpR : 0 < p R := by
    have hprod : 2 * (|b * c| + 2) ≤ (R - a) * (R - d) := by nlinarith [abs_nonneg (b * c)]
    dsimp only [p]
    linarith [le_abs_self (b * c), abs_nonneg (b * c)]
  obtain ⟨r, hrIcc, hpr⟩ :=
    intermediate_value_Icc h1R.le (by fun_prop : Continuous p).continuousOn ⟨le_of_lt h1, hpR.le⟩
  have hr_ne1 : r ≠ 1 := fun h ↦ ne_of_lt h1 (h ▸ hpr)
  refine ⟨r, lt_of_le_of_ne hrIcc.1 (Ne.symm hr_ne1), real_eig_mem_spectrum ?_⟩
  rwa [det_sub_fin_two_entries]

/-- If `det(I - M) ≤ 0` for a `2 × 2` real matrix `M`, then `M` has a real eigenvalue `r ≥ 1`. -/
lemma exists_ge_one_mem_spectrum_of_det_one_sub_nonpos {a b c d : ℝ}
    (h1 : (1 - a) * (1 - d) - b * c ≤ 0) :
    ∃ r : ℝ, 1 ≤ r ∧
      (r : ℂ) ∈ spectrum ℂ
        ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · obtain ⟨r, hr, hmem⟩ := exists_gt_one_mem_spectrum_of_det_one_sub_neg hlt
    exact ⟨r, hr.le, hmem⟩
  · refine ⟨1, le_rfl, real_eig_mem_spectrum ?_⟩
    rwa [det_sub_fin_two_entries]

/-- If `det(-I - M) < 0` for a `2 × 2` real matrix `M`, then `M` has a real eigenvalue
`r < -1`. -/
lemma exists_lt_neg_one_mem_spectrum_of_det_neg_one_sub_neg {a b c d : ℝ}
    (h1 : (-1 - a) * (-1 - d) - b * c < 0) :
    ∃ r : ℝ, r < -1 ∧
      (r : ℂ) ∈ spectrum ℂ
        ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) := by
  let p : ℝ → ℝ := fun r ↦ (r - a) * (r - d) - b * c
  let R : ℝ := |a| + |d| + |b * c| + 2
  have hmRm1 : -R < -1 := by linarith [abs_nonneg a, abs_nonneg d, abs_nonneg (b * c)]
  have hR0 : 2 ≤ R + a := by linarith [neg_abs_le a, abs_nonneg d, abs_nonneg (b * c)]
  have hR1 : |b * c| + 2 ≤ R + d := by linarith [neg_abs_le d, abs_nonneg a]
  have hpmR : 0 < p (-R) := by
    have hprod : 2 * (|b * c| + 2) ≤ (R + a) * (R + d) := by nlinarith [abs_nonneg (b * c)]
    dsimp only [p]
    have heq : (-R - a) * (-R - d) = (R + a) * (R + d) := by ring
    linarith [le_abs_self (b * c), abs_nonneg (b * c)]
  obtain ⟨r, hrIcc, hpr⟩ :=
    intermediate_value_Icc' hmRm1.le (by fun_prop : Continuous p).continuousOn
      ⟨le_of_lt h1, hpmR.le⟩
  have hr_nem1 : r ≠ -1 := fun h ↦ ne_of_lt h1 (h ▸ hpr)
  refine ⟨r, lt_of_le_of_ne hrIcc.2 hr_nem1, real_eig_mem_spectrum ?_⟩
  rwa [det_sub_fin_two_entries]

/-- If `det(-I - M) ≤ 0` for a `2 × 2` real matrix `M`, then `M` has a real eigenvalue
`r ≤ -1`. -/
lemma exists_le_neg_one_mem_spectrum_of_det_neg_one_sub_nonpos {a b c d : ℝ}
    (h1 : (-1 - a) * (-1 - d) - b * c ≤ 0) :
    ∃ r : ℝ, r ≤ -1 ∧
      (r : ℂ) ∈ spectrum ℂ
        ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · obtain ⟨r, hr, hmem⟩ := exists_lt_neg_one_mem_spectrum_of_det_neg_one_sub_neg hlt
    exact ⟨r, hr.le, hmem⟩
  · refine ⟨-1, le_rfl, real_eig_mem_spectrum ?_⟩
    rwa [det_sub_fin_two_entries]

/-- Jury stability sufficiency criterion for a `2 × 2` real matrix. -/
lemma isSchurStable_fin_two_entries {a b c d : ℝ}
    (h1 : 0 < (1 - a) * (1 - d) - b * c)
    (h2 : 0 < (-1 - a) * (-1 - d) - b * c)
    (h3 : a * d - b * c < 1) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum]
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    charpoly_det_fin_two] at hμ
  let tr : ℝ := a + d
  let detVal : ℝ := a * d - b * c
  have h1' : 0 < 1 - tr + detVal := by dsimp only [tr, detVal]; linarith
  have h2' : 0 < 1 + tr + detVal := by dsimp only [tr, detVal]; linarith
  have hchar : μ ^ 2 - (tr : ℂ) * μ + (detVal : ℂ) = 0 := by
    dsimp only [tr, detVal]; push_cast; linear_combination hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 - tr * μ.re + detVal = 0 := by
    have := congrArg Complex.re hchar; simp [sq] at this; linarith
  have him : μ.im * (2 * μ.re - tr) = 0 := by
    have := congrArg Complex.im hchar; simp [sq] at this; linarith
  rcases mul_eq_zero.mp him with hy0 | hx_tr
  · have hquad : μ.re ^ 2 - tr * μ.re + detVal = 0 := by rw [hy0] at hre; linarith
    have hlt1 : μ.re < 1 := by
      by_contra hge; push Not at hge
      have : 0 < μ.re ^ 2 - tr * μ.re + detVal := by nlinarith
      linarith
    have hgt1 : -1 < μ.re := by
      by_contra hle; push Not at hle
      have : 0 < μ.re ^ 2 - tr * μ.re + detVal := by nlinarith
      linarith
    have hnorm : ‖μ‖ = |μ.re| := by rw [← Complex.re_add_im μ, hy0]; simp [Complex.norm_real]
    rw [hnorm]; exact abs_lt.mpr ⟨hgt1, hlt1⟩
  · have hnsq : Complex.normSq μ = detVal := by rw [Complex.normSq_apply]; nlinarith
    have hnorm_sq : ‖μ‖ ^ 2 < 1 := by rw [Complex.sq_norm, hnsq]; exact h3
    nlinarith [norm_nonneg μ]

/-- Complete Jury stability characterization for a `2 × 2` real matrix. -/
lemma isSchurStable_fin_two_iff {a b c d : ℝ} :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable ↔
      0 < (1 - a) * (1 - d) - b * c ∧
      0 < (-1 - a) * (-1 - d) - b * c ∧
      a * d - b * c < 1 := by
  refine ⟨fun hstab ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ isSchurStable_fin_two_entries h1 h2 h3⟩
  rw [isSchurStable_iff_forall_mem_spectrum] at hstab
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨r, hr1, hrmem⟩ := exists_ge_one_mem_spectrum_of_det_one_sub_nonpos hle
    have hlt := hstab (r : ℂ) hrmem
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hlt; linarith
  · by_contra hle; push Not at hle
    obtain ⟨r, hrm1, hrmem⟩ := exists_le_neg_one_mem_spectrum_of_det_neg_one_sub_nonpos hle
    have hlt := hstab (r : ℂ) hrmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt; linarith
  · let tr : ℝ := a + d
    let detVal : ℝ := a * d - b * c
    let Δ : ℝ := tr ^ 2 - 4 * detVal
    rcases lt_or_ge Δ 0 with hΔ | hΔ
    · have hs2 : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (by linarith)
      let μ : ℂ := ⟨tr / 2, Real.sqrt (-Δ) / 2⟩
      have hμ_mem :
          μ ∈ spectrum ℂ
            ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) := by
        rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
          charpoly_det_fin_two]
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_im,
            Complex.ofReal_im, sub_zero, mul_zero, Complex.zero_re, μ]
          dsimp only [tr, detVal, Δ] at hs2 ⊢; linarith
        · simp only [Complex.sub_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
            Complex.ofReal_im, sub_zero, mul_zero, zero_mul, Complex.zero_im, μ]
          dsimp only [tr]; ring
      have hlt := hstab μ hμ_mem
      have hsq : ‖μ‖ ^ 2 = detVal := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [μ]; dsimp only [tr, detVal, Δ] at hs2 ⊢; linarith
      nlinarith [norm_nonneg μ]
    · have hs2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      let r₁ : ℝ := (tr + Real.sqrt Δ) / 2
      let r₂ : ℝ := (tr - Real.sqrt Δ) / 2
      have hmem (r : ℝ) (hr : (r - a) * (r - d) - b * c = 0) :
          (r : ℂ) ∈ spectrum ℂ
            ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) :=
        real_eig_mem_spectrum (by rwa [det_sub_fin_two_entries])
      have hlt₁ : |r₁| < 1 := by
        have hm := hmem r₁ (by dsimp only [r₁]; dsimp only [tr, detVal, Δ] at hs2 ⊢; linarith)
        simpa [Complex.norm_real] using hstab (r₁ : ℂ) hm
      have hlt₂ : |r₂| < 1 := by
        have hm := hmem r₂ (by dsimp only [r₂]; dsimp only [tr, detVal, Δ] at hs2 ⊢; linarith)
        simpa [Complex.norm_real] using hstab (r₂ : ℂ) hm
      have hprod : r₁ * r₂ = detVal := by
        dsimp only [r₁, r₂]; dsimp only [tr, detVal, Δ] at hs2 ⊢; linarith
      have habs : |detVal| < 1 := by
        rw [← hprod, abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂]
      exact (abs_lt.mp habs).2

end TwoByTwo

/-! ### Explicit Counterexamples (Section 1) and Lemma 3.1 Erratum -/

section Counterexamples

/-- The `2 × 2` permutation matrix `[[0, 1], [1, 0]]` in Remark 1.3 (`eq:example_W_irr`). -/
def swapMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Definitional expansion of `swapMat2`. -/
lemma swapMat2_def : swapMat2 = !![0, 1; 1, 0] := by rw [swapMat2]

private lemma swapMat2_sq : swapMat2 ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, swapMat2]

private lemma swapMat2_pow_two_mul (k : ℕ) : swapMat2 ^ (2 * k) = 1 := by
  rw [pow_mul, swapMat2_sq, one_pow]

private lemma swapMat2_pow_two_mul_add_one (k : ℕ) : swapMat2 ^ (2 * k + 1) = swapMat2 := by
  rw [pow_succ, swapMat2_pow_two_mul, one_mul]

/-- Remark 1.3 (`rmk:necessary`): `swapMat2` is row-stochastic and irreducible, but not
primitive. -/
theorem swapMat2_rowStochastic_irreducible_not_primitive :
    swapMat2 ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      swapMat2.IsIrreducible ∧ ¬ swapMat2.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ swapMat2 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [swapMat2]
  have hstoch : swapMat2 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩
    ext i; fin_cases i <;> simp [swapMat2, Matrix.mulVec, dotProduct]
  have hirr : swapMat2.IsIrreducible := by
    refine (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact ⟨2, by omega, by simp [swapMat2_sq]⟩
    · exact ⟨1, by omega, by simp [swapMat2]⟩
    · exact ⟨1, by omega, by simp [swapMat2]⟩
    · exact ⟨2, by omega, by simp [swapMat2_sq]⟩
  have hnprim : ¬ swapMat2.IsPrimitive := by
    rintro ⟨_, k, _, hpos⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h01 := hpos 0 1
      rw [← two_mul, swapMat2_pow_two_mul] at h01; simp at h01
    · have h00 := hpos 0 0
      rw [swapMat2_pow_two_mul_add_one] at h00; simp [swapMat2] at h00
  exact ⟨hstoch, hirr, hnprim⟩

/-- Remark 1.3 (`rmk:necessary`): for `W = B = swapMat2`, `P(t) = W - t I`. -/
theorem opP_swapMat2_eq (t : ℝ) :
    opP swapMat2 swapMat2 t = swapMat2 - t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [opP_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hsq : swapMat2 * swapMat2 = 1 := by simpa [sq] using swapMat2_sq
  rw [hsq]

/-- Remark 1.3 (`rmk:necessary`): for `W = B = swapMat2`, the spectrum of `P(t)` is
`{-(1 + t), 1 - t}`. -/
theorem spectrum_opP_swapMat2 (t : ℝ) :
    spectrum ℂ ((opP swapMat2 swapMat2 t).map Complex.ofRealHom) =
      {(-(1 + t) : ℂ), ((1 - t : ℝ) : ℂ)} := by
  have hP_eq : opP swapMat2 swapMat2 t = !![-t, 1; 1, -t] := by
    rw [opP_swapMat2_eq]
    refine fin_two_matrix_eq _ (-t) 1 1 (-t) ?_ ?_ ?_ ?_ <;> simp [swapMat2]
  rw [hP_eq]; ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    charpoly_det_fin_two]
  have hfac :
      (μ - ((-t : ℝ) : ℂ)) * (μ - ((-t : ℝ) : ℂ)) - ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
        (μ - (-(1 + t) : ℂ)) * (μ - ((1 - t : ℝ) : ℂ)) := by push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Remark 1.3 (`rmk:necessary`): for `W = B = swapMat2`, `P(t)` is not Schur stable for any
`t > 0`. -/
theorem not_isSchurStable_opP_swapMat2 {t : ℝ} (ht : 0 < t) :
    ¬ (opP swapMat2 swapMat2 t).IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum]; push Not
  have hmem : (-(1 + t) : ℂ) ∈ spectrum ℂ ((opP swapMat2 swapMat2 t).map Complex.ofRealHom) := by
    rw [spectrum_opP_swapMat2]; exact Set.mem_insert _ _
  refine ⟨(-(1 + t) : ℂ), hmem, ?_⟩
  have heq : (-(1 + t) : ℂ) = ((-(1 + t) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith

/-- Remark 1.3 (`rmk:necessary`, `eq:example_B=E/2`): for `W = swapMat2` and
`B = (1 / 2) • !![1, 1; 1, 1]`, `I + t B` is invertible and
`R(t) = (1 / (2 * (t + 1))) • !![-t, t + 2; t + 2, -t]` for `t > 0`. -/
theorem opR_swapMat2_eq {t : ℝ} (ht : 0 < t) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
    IsUnit (1 + t • B) ∧
      opR swapMat2 B t = (1 / (2 * (t + 1))) • !![-t, t + 2; t + 2, -t] := by
  dsimp only
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1B_eq : 1 + t • B = !![1 + t / 2, t / 2; t / 2, 1 + t / 2] := by
    refine fin_two_matrix_eq _ (1 + t / 2) (t / 2) (t / 2) (1 + t / 2) ?_ ?_ ?_ ?_ <;>
      (simp [B]; ring)
  have hdet : IsUnit (1 + t • B).det := by
    rw [h1B_eq, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]; linarith
  let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / (t + 1)) • !![1 + t / 2, -t / 2; -t / 2, 1 + t / 2]
  have hmul : (1 + t • B) * C = 1 := by
    rw [h1B_eq]; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, C]
    fin_cases i <;> fin_cases j <;> (simp; field_simp; ring)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet, ?_⟩
  rw [opR_def, Matrix.inv_eq_right_inv hmul]; ext i j
  simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, C, swapMat2]
  fin_cases i <;> fin_cases j <;> (simp; field_simp; ring)

/-- Remark 1.3 (`rmk:necessary`, `eq:example_B=E/2`): for `W = swapMat2` and
`B = (1 / 2) • !![1, 1; 1, 1]`, the spectrum of `R(t)` is `{-1, 1 / (t + 1)}` for `t > 0`. -/
theorem spectrum_opR_swapMat2 {t : ℝ} (ht : 0 < t) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
    spectrum ℂ ((opR swapMat2 B t).map Complex.ofRealHom) =
      {(-1 : ℂ), ((1 / (t + 1) : ℝ) : ℂ)} := by
  dsimp only
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
  have ht1 : t + 1 ≠ 0 := by linarith
  have hR_eq :
      opR swapMat2 B t =
        !![-t / (2 * (t + 1)), (t + 2) / (2 * (t + 1));
           (t + 2) / (2 * (t + 1)), -t / (2 * (t + 1))] := by
    rw [(opR_swapMat2_eq ht).2]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> (simp; field_simp)
  rw [hR_eq]; ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    charpoly_det_fin_two]
  have hd :
      (((-t / (2 * (t + 1))) - ((t + 2) / (2 * (t + 1))) : ℝ) : ℂ) = (-1 : ℂ) := by
    have h : (-t / (2 * (t + 1))) - ((t + 2) / (2 * (t + 1))) = (-1 : ℝ) := by field_simp; ring
    rw [h]; simp
  have hs :
      (((-t / (2 * (t + 1))) + ((t + 2) / (2 * (t + 1))) : ℝ) : ℂ) =
        ((1 / (t + 1) : ℝ) : ℂ) := by
    have h : (-t / (2 * (t + 1))) + ((t + 2) / (2 * (t + 1))) = 1 / (t + 1) := by
      field_simp; ring
    rw [h]
  have hfac :
      (μ - ((-t / (2 * (t + 1)) : ℝ) : ℂ)) * (μ - ((-t / (2 * (t + 1)) : ℝ) : ℂ)) -
        (((t + 2) / (2 * (t + 1)) : ℝ) : ℂ) * (((t + 2) / (2 * (t + 1)) : ℝ) : ℂ) =
        (μ - (-1 : ℂ)) * (μ - ((1 / (t + 1) : ℝ) : ℂ)) := by
    rw [← hd, ← hs]; push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Remark 1.3 (`rmk:necessary`, `eq:example_B=E/2`): for `W = swapMat2` and
`B = (1 / 2) • !![1, 1; 1, 1]`, `R(t)` is not Schur stable for any `t > 0`. -/
theorem not_isSchurStable_opR_swapMat2 {t : ℝ} (ht : 0 < t) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
    ¬ (opR swapMat2 B t).IsSchurStable := by
  dsimp only
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]
  rw [isSchurStable_iff_forall_mem_spectrum]; push Not
  have hmem : (-1 : ℂ) ∈ spectrum ℂ ((opR swapMat2 B t).map Complex.ofRealHom) := by
    rw [spectrum_opR_swapMat2 ht]; exact Set.mem_insert _ _
  exact ⟨-1, hmem, by norm_num⟩

/-- Remark 1.4 (`rmk:counterexample1`, `eq:counterexample1`): primitive stochastic matrix `W`. -/
noncomputable def wCounter1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![7, 3; 6, 4]

/-- Remark 1.4 (`rmk:counterexample1`, `eq:counterexample1`): matrix `B` with `πᵀ B e < 0`. -/
noncomputable def bCounter1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![34, -65; -65, 126]

/-- Definitional expansion of `wCounter1`. -/
lemma wCounter1_def : wCounter1 = (1 / 10 : ℝ) • !![7, 3; 6, 4] := by rw [wCounter1]

/-- Definitional expansion of `bCounter1`. -/
lemma bCounter1_def : bCounter1 = (1 / 10 : ℝ) • !![34, -65; -65, 126] := by rw [bCounter1]

private lemma wCounter1_eq : wCounter1 = !![7 / 10, 3 / 10; 6 / 10, 4 / 10] := by
  refine fin_two_matrix_eq _ (7 / 10) (3 / 10) (6 / 10) (4 / 10) ?_ ?_ ?_ ?_ <;>
    norm_num [wCounter1]

private lemma bCounter1_eq : bCounter1 = !![34 / 10, -65 / 10; -65 / 10, 126 / 10] := by
  refine fin_two_matrix_eq _ (34 / 10) (-65 / 10) (-65 / 10) (126 / 10) ?_ ?_ ?_ ?_ <;>
    norm_num [bCounter1]

/-- Remark 1.4 (`rmk:counterexample1`): `wCounter1` is primitive and row-stochastic with
left Perron eigenvector `π = ![2 / 3, 1 / 3]`, and `πᵀ B e = -1 / 30 < 0`. -/
theorem counterexample1_perron_and_neg_slope :
    ∃ (hPrim : wCounter1.IsPrimitive) (hStoch : wCounter1 ∈ Matrix.rowStochastic ℝ (Fin 2)),
      leftPerronVec hPrim.isIrreducible hStoch = ![2 / 3, 1 / 3] ∧
        leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bCounter1 *ᵥ (1 : Fin 2 → ℝ)) = -1 / 30 := by
  have hnn : ∀ i j, 0 ≤ wCounter1 i j := fun i j ↦ by
    rw [wCounter1_eq]; fin_cases i <;> fin_cases j <;> norm_num
  have hPrim : wCounter1.IsPrimitive := ⟨hnn, 1, by omega, fun i j ↦ by
    rw [pow_one, wCounter1_eq]; fin_cases i <;> fin_cases j <;> norm_num⟩
  have hStoch : wCounter1 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩
    rw [wCounter1_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hπ : leftPerronVec hPrim.isIrreducible hStoch = ![2 / 3, 1 / 3] := by
    refine (leftPerronVec_unique hPrim.isIrreducible hStoch (fun i ↦ by fin_cases i <;> norm_num)
      ?_ (by simp [dotProduct]; norm_num)).symm
    rw [wCounter1_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  refine ⟨hPrim, hStoch, hπ, ?_⟩
  rw [hπ, bCounter1_eq]; simp [Matrix.mulVec, dotProduct]; norm_num

private lemma gt_one_rad_of_det_one_sub_neg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0 < 0) :
    1 < M.realSpectralRadius ∧ ¬ M.IsSchurStable := by
  obtain ⟨r, hr1, hrmem⟩ := exists_gt_one_mem_spectrum_of_det_one_sub_neg h1
  have hM : !![M 0 0, M 0 1; M 1 0, M 1 1] = M :=
    (fin_two_matrix_eq _ _ _ _ _ rfl rfl rfl rfl).symm
  rw [hM] at hrmem
  have hle : r ≤ M.realSpectralRadius := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r)] using
      norm_le_realSpectralRadius hrmem
  have hrad : 1 < M.realSpectralRadius := lt_of_lt_of_le hr1 hle
  exact ⟨hrad, fun hs ↦ by linarith [(isSchurStable_iff_realSpectralRadius_lt_one M).mp hs]⟩

/-- Remark 1.4 (`rmk:counterexample1`): for all `0 < t < 1 / 2`, both `ϱ(P(t)) > 1` and
`ϱ(R(t)) > 1`, so neither `P(t)` nor `R(t)` is Schur stable. -/
theorem counterexample1_unstable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    1 < (opP wCounter1 bCounter1 t).realSpectralRadius ∧
      ¬ (opP wCounter1 bCounter1 t).IsSchurStable ∧
      1 < (opR wCounter1 bCounter1 t).realSpectralRadius ∧
      ¬ (opR wCounter1 bCounter1 t).IsSchurStable := by
  obtain ⟨ht0, ht12⟩ := ht
  have hquad_neg : -t * (30 - 59 * t) / 1000 < 0 := by
    have hpos : 0 < t * (30 - 59 * t) := mul_pos ht0 (by linarith)
    linarith
  have hP_eq :
      opP wCounter1 bCounter1 t =
        !![7 / 10 - (43 / 100) * t, 3 / 10 + (77 / 100) * t;
           6 / 10 + (56 / 100) * t, 4 / 10 - (114 / 100) * t] := by
    rw [opP_def, wCounter1_eq, bCounter1_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply] <;> ring
  have hPneg :
      (1 - opP wCounter1 bCounter1 t 0 0) * (1 - opP wCounter1 bCounter1 t 1 1) -
        opP wCounter1 bCounter1 t 0 1 * opP wCounter1 bCounter1 t 1 0 < 0 := by
    rw [hP_eq]
    have heq :
        (1 - (7 / 10 - (43 / 100) * t)) * (1 - (4 / 10 - (114 / 100) * t)) -
          (3 / 10 + (77 / 100) * t) * (6 / 10 + (56 / 100) * t) =
          -t * (30 - 59 * t) / 1000 := by ring
    simpa [heq] using hquad_neg
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1 + t • bCounter1
  have hG_eq :
      G = !![1 + (34 / 10) * t, (-65 / 10) * t; (-65 / 10) * t, 1 + (126 / 10) * t] := by
    dsimp only [G]; rw [bCounter1_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have hGdet_pos : 0 < G.det := by
    rw [hG_eq, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]; nlinarith
  have hIR_fac :
      G * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - opR wCounter1 bCounter1 t) =
        1 - wCounter1 + t • (bCounter1 * wCounter1) := by
    rw [one_smul, opR_def, sub_add_eq_sub_sub, mul_sub, mul_sub, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGdet_pos.ne'), one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, wCounter1_eq, bCounter1_eq, Matrix.mul_apply] <;> ring
  have hRHS_eq :
      1 - wCounter1 + t • (bCounter1 * wCounter1) =
        !![3 / 10 - (152 / 100) * t, -3 / 10 - (158 / 100) * t;
           -6 / 10 + (301 / 100) * t, 6 / 10 + (309 / 100) * t] := by
    rw [wCounter1_eq, bCounter1_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have hRdet :
      ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - opR wCounter1 bCounter1 t).det < 0 := by
    have hmul_det := congrArg Matrix.det hIR_fac
    rw [Matrix.det_mul, hRHS_eq, Matrix.det_fin_two, Matrix.det_fin_two,
      Matrix.det_fin_two] at hmul_det
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one] at hmul_det
    have hrhs :
        (3 / 10 - 152 / 100 * t) * (6 / 10 + 309 / 100 * t) -
          (-3 / 10 - 158 / 100 * t) * (-6 / 10 + 301 / 100 * t) =
          -t * (30 - 59 * t) / 1000 := by ring
    rw [hrhs] at hmul_det
    have hneg :
        G.det * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - opR wCounter1 bCounter1 t).det <
          0 := by rw [Matrix.det_fin_two, Matrix.det_fin_two, hmul_det]; exact hquad_neg
    nlinarith
  have hRneg :
      (1 - opR wCounter1 bCounter1 t 0 0) * (1 - opR wCounter1 bCounter1 t 1 1) -
        opR wCounter1 bCounter1 t 0 1 * opR wCounter1 bCounter1 t 1 0 < 0 := by
    rwa [← det_sub_fin_two_entries]
  exact ⟨(gt_one_rad_of_det_one_sub_neg _ hPneg).1, (gt_one_rad_of_det_one_sub_neg _ hPneg).2,
    (gt_one_rad_of_det_one_sub_neg _ hRneg).1, (gt_one_rad_of_det_one_sub_neg _ hRneg).2⟩

/-- Example 1.1 (`ex:counterexample2`, `eq:counterexample2`): primitive stochastic matrix `W`. -/
noncomputable def wCounter2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![0, 2; 1, 1]

/-- Example 1.1 (`ex:counterexample2`, `eq:counterexample2`): blur matrix `H`. -/
noncomputable def hCounter2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • !![48, 52; 52, 48]

/-- Example 1.1 (`ex:counterexample2`, `eq:counterexample2`): subsampling matrix `S`. -/
def sCounter2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- Example 1.1 (`ex:counterexample2`, `eq:counterexample2`): matrix `B = (S H)ᵀ (S H)`. -/
noncomputable def bCounter2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (sCounter2 * hCounter2)ᵀ * (sCounter2 * hCounter2)

/-- Definitional expansion of `wCounter2`. -/
lemma wCounter2_def : wCounter2 = (1 / 2 : ℝ) • !![0, 2; 1, 1] := by rw [wCounter2]

/-- Definitional expansion of `hCounter2`. -/
lemma hCounter2_def : hCounter2 = (1 / 100 : ℝ) • !![48, 52; 52, 48] := by rw [hCounter2]

/-- Definitional expansion of `sCounter2`. -/
lemma sCounter2_def : sCounter2 = !![1, 0] := by rw [sCounter2]

/-- Definitional expansion of `bCounter2`. -/
lemma bCounter2_def : bCounter2 = (sCounter2 * hCounter2)ᵀ * (sCounter2 * hCounter2) := by
  rw [bCounter2]

private lemma wCounter2_eq : wCounter2 = !![0, 1; 1 / 2, 1 / 2] := by
  refine fin_two_matrix_eq _ 0 1 (1 / 2) (1 / 2) ?_ ?_ ?_ ?_ <;> norm_num [wCounter2]

private lemma bCounter2_eq : bCounter2 = !![144 / 625, 156 / 625; 156 / 625, 169 / 625] := by
  refine fin_two_matrix_eq _ (144 / 625) (156 / 625) (156 / 625) (169 / 625) ?_ ?_ ?_ ?_ <;>
    simp [bCounter2, sCounter2, hCounter2, Matrix.mul_apply] <;> norm_num

/-- Example 1.1 (`ex:counterexample2`): `wCounter2` is primitive and row-stochastic with
normalized left Perron eigenvector `π = ![1 / 3, 2 / 3]` (unnormalized `![1 / 2, 1]`),
`bCounter2` is positive semidefinite with `πᵀ B e > 0`, `ϱ(B) = 313 / 625`, and
`3.9936 < 2 / ϱ(B) < 3.9937`, while `B e ≤ ϱ(B) e` fails at index `1`. -/
theorem counterexample2_properties :
    ∃ (hPrim : wCounter2.IsPrimitive) (hStoch : wCounter2 ∈ Matrix.rowStochastic ℝ (Fin 2)),
      leftPerronVec hPrim.isIrreducible hStoch = ![1 / 3, 2 / 3] ∧
        wCounter2ᵀ *ᵥ ![1 / 2, 1] = ![1 / 2, 1] ∧
        bCounter2.PosSemidef ∧
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bCounter2 *ᵥ (1 : Fin 2 → ℝ)) ∧
        bCounter2.realSpectralRadius = 313 / 625 ∧
        (39936 / 10000 < 2 / bCounter2.realSpectralRadius ∧
          2 / bCounter2.realSpectralRadius < 39937 / 10000) ∧
        ¬ (∀ i, (bCounter2 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bCounter2.realSpectralRadius) := by
  have hnn : ∀ i j, 0 ≤ wCounter2 i j := fun i j ↦ by
    rw [wCounter2_eq]; fin_cases i <;> fin_cases j <;> norm_num
  have hPrim : wCounter2.IsPrimitive := ⟨hnn, 2, by omega, fun i j ↦ by
    rw [wCounter2_eq]; fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply]⟩
  have hStoch : wCounter2 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩
    rw [wCounter2_eq]; ext i; (fin_cases i <;> simp [Matrix.mulVec, dotProduct]); norm_num
  have hπ : leftPerronVec hPrim.isIrreducible hStoch = ![1 / 3, 2 / 3] := by
    refine (leftPerronVec_unique hPrim.isIrreducible hStoch (fun i ↦ by fin_cases i <;> norm_num)
      ?_ (by simp [dotProduct]; norm_num)).symm
    rw [wCounter2_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hπ_unnorm : wCounter2ᵀ *ᵥ ![1 / 2, 1] = ![1 / 2, 1] := by
    rw [wCounter2_eq]; ext i; (fin_cases i <;> simp [Matrix.mulVec, dotProduct]); norm_num
  have hPSD : bCounter2.PosSemidef := by
    rw [bCounter2_eq]
    exact posSemidef_fin_two_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hπBe : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bCounter2 *ᵥ (1 : Fin 2 → ℝ)) := by
    rw [hπ, bCounter2_eq]; simp [Matrix.mulVec, dotProduct]; norm_num
  have hρB : bCounter2.realSpectralRadius = 313 / 625 := by
    rw [bCounter2_eq]; apply le_antisymm
    · apply realSpectralRadius_le_of_forall_mem_spectrum (by norm_num)
      intro μ hμ
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        charpoly_det_fin_two] at hμ
      push_cast at hμ
      have hchar : μ * (μ - (313 / 625 : ℂ)) = 0 := by linear_combination hμ
      rcases mul_eq_zero.mp hchar with rfl | hsub
      · norm_num
      · rw [sub_eq_zero.mp hsub]; norm_num
    · have hmem :
          ((313 / 625 : ℝ) : ℂ) ∈
            spectrum ℂ ((!![144 / 625, 156 / 625; 156 / 625, 169 / 625] :
              Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) :=
        real_eig_mem_spectrum (by rw [det_sub_fin_two_entries]; norm_num)
      have hle := norm_le_realSpectralRadius hmem
      rw [Complex.norm_real] at hle; norm_num at hle; exact hle
  have hbound :
      39936 / 10000 < 2 / bCounter2.realSpectralRadius ∧
        2 / bCounter2.realSpectralRadius < 39937 / 10000 := by rw [hρB]; norm_num
  have hnot_le : ¬ (∀ i, (bCounter2 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bCounter2.realSpectralRadius) := by
    intro hall
    have h1 := hall 1; rw [hρB, bCounter2_eq] at h1
    simp [Matrix.mulVec, dotProduct] at h1; norm_num at h1
  exact ⟨hPrim, hStoch, hπ, hπ_unnorm, hPSD, hπBe, hρB, hbound, hnot_le⟩

/-- Example 1.1 (`ex:counterexample2`): for all `386 / 100 < t < 2 / ϱ(B)`, `P(t)` has an
eigenvalue `< -1` and is not Schur stable. -/
theorem counterexample2_unstable {t : ℝ}
    (ht : t ∈ Set.Ioo (386 / 100 : ℝ) (2 / bCounter2.realSpectralRadius)) :
    ¬ (opP wCounter2 bCounter2 t).IsSchurStable := by
  intro hstab
  have hP_eq :
      opP wCounter2 bCounter2 t =
        !![-(156 / 625) * t, 1 - (169 / 625) * t;
           1 / 2 - (300 / 1250) * t, 1 / 2 - (325 / 1250) * t] := by
    rw [opP_def, wCounter2_eq, bCounter2_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply] <;> ring
  have hneg :
      (-1 - -(156 / 625) * t) * (-1 - (1 / 2 - (325 / 1250) * t)) -
        (1 - (169 / 625) * t) * (1 / 2 - (300 / 1250) * t) < 0 := by
    have heq :
        (-1 - -(156 / 625) * t) * (-1 - (1 / 2 - (325 / 1250) * t)) -
          (1 - (169 / 625) * t) * (1 / 2 - (300 / 1250) * t) =
          1 - (162 / 625) * t := by ring
    rw [heq]; linarith [ht.1]
  obtain ⟨r, hr, hrmem⟩ := exists_lt_neg_one_mem_spectrum_of_det_neg_one_sub_neg hneg
  rw [← hP_eq] at hrmem; rw [isSchurStable_iff_forall_mem_spectrum] at hstab
  have hlt := hstab (r : ℂ) hrmem
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt; linarith

/-- One-dimensional analytic matrix family `M(z) = (1 + z)` exhibiting the counterexample to
Lemma 3.1 (`lemma:perturbationrho`, `arXiv:2509.06715`). -/
def erratumMat1 (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1 + z

/-- Definitional expansion of `erratumMat1`. -/
lemma erratumMat1_def (z : ℂ) : erratumMat1 z = Matrix.of fun _ _ ↦ 1 + z := by rw [erratumMat1]

/-- Entry formula for `erratumMat1`. -/
@[simp]
lemma erratumMat1_apply (z : ℂ) (i j : Fin 1) : erratumMat1 z i j = 1 + z := by
  rw [erratumMat1]; rfl

/-- `erratumMat1 0` has simple dominant eigenvalue `1`, and
`spectralRadiusC (erratumMat1 z) = ‖1 + z‖` for all `z : ℂ`. -/
theorem erratumMat1_spectrum_and_spectralRadiusC (z : ℂ) :
    (erratumMat1 0).charpoly.rootMultiplicity (1 : ℂ) = 1 ∧
      (∀ μ ∈ spectrum ℂ (erratumMat1 0), μ ≠ 1 → ‖μ‖ < ‖(1 : ℂ)‖) ∧
      spectralRadiusC (erratumMat1 z) = ‖1 + z‖ := by
  have hspec : ∀ w : ℂ, spectrum ℂ (erratumMat1 w) = {1 + w} := fun w ↦ by
    ext μ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.algebraMap_eq_diagonal, Matrix.det_fin_one]
    simp [erratumMat1, sub_eq_zero]
  have hchar0 : (erratumMat1 0).charpoly = Polynomial.X - Polynomial.C (1 : ℂ) := by
    rw [Matrix.charpoly, Matrix.det_fin_one]; simp [erratumMat1]
  have hmult : (erratumMat1 0).charpoly.rootMultiplicity (1 : ℂ) = 1 := by
    rw [hchar0, Polynomial.rootMultiplicity_X_sub_C]; simp
  refine ⟨hmult, fun μ hμ hμ1 ↦ ?_, ?_⟩
  · rw [hspec 0, add_zero, Set.mem_singleton_iff] at hμ; exact absurd hμ hμ1
  · apply le_antisymm
    · apply spectralRadiusC_le_of_forall_mem_spectrum (norm_nonneg _)
      intro μ hμ; rw [hspec z, Set.mem_singleton_iff] at hμ; rw [hμ]
    · exact norm_le_spectralRadiusC (by rw [hspec z]; exact Set.mem_singleton _)

/-- Counterexample to Lemma 3.1 (`lemma:perturbationrho`, `arXiv:2509.06715`): although
`M(z) = (1 + z)` is entire and `M(0) = (1)` has simple dominant eigenvalue `1`, the spectral
radius `z ↦ ϱ(M(z)) = ‖1 + z‖` is not complex-differentiable at `z = 0`. -/
theorem not_differentiableAt_spectralRadiusC_one_add :
    ¬ DifferentiableAt ℂ (fun z ↦ (spectralRadiusC (erratumMat1 z) : ℂ)) 0 := by
  intro hd
  set f : ℂ → ℂ := fun z ↦ (spectralRadiusC (erratumMat1 z) : ℂ)
  set f' : ℂ := deriv f 0
  let D : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ
  have hfR : HasFDerivAt f D 0 := hd.hasDerivAt.restrictScalars ℝ
  have hre_deriv : f' = 1 := by
    have hcomp : HasFDerivAt (fun t : ℝ ↦ f (Complex.ofRealCLM t))
        (D.comp Complex.ofRealCLM) 0 :=
      HasFDerivAt.comp (0 : ℝ) (by simpa using hfR) Complex.ofRealCLM.hasFDerivAt
    have hev : (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) =ᶠ[nhds 0]
        fun t : ℝ ↦ f (Complex.ofRealCLM t) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      simp only [f, Complex.ofRealCLM_apply,
        (erratumMat1_spectrum_and_spectralRadiusC (t : ℂ)).2.2]
      have h1t : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
      rw [h1t, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hline : HasFDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ) h1.hasFDerivAt
    simpa [D] using DFunLike.congr_fun ((hcomp.congr_of_eventuallyEq hev).unique hline) (1 : ℝ)
  have him_deriv : f' * Complex.I = 0 := by
    let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
    have hcomp : HasFDerivAt (fun t : ℝ ↦ f (L t)) (D.comp L) 0 :=
      HasFDerivAt.comp (0 : ℝ) (by simpa using hfR) L.hasFDerivAt
    have heven : ∀ t : ℝ, f (L (-t)) = f (L t) := fun t ↦ by
      simp only [f, L, ContinuousLinearMap.toSpanSingleton_apply, real_smul,
        (erratumMat1_spectrum_and_spectralRadiusC _).2.2]
      have hconj :
          (1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = star ((1 : ℂ) + (t : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hconj, norm_star]
    have hneg : HasFDerivAt (fun t : ℝ ↦ f (L (-t)))
        ((D.comp L).comp (-ContinuousLinearMap.id ℝ ℝ)) 0 :=
      HasFDerivAt.comp (0 : ℝ) (by simpa using hcomp) (hasFDerivAt_id (0 : ℝ)).neg
    have hneg' : HasFDerivAt (fun t : ℝ ↦ f (L t))
        ((D.comp L).comp (-ContinuousLinearMap.id ℝ ℝ)) 0 := by
      have hfn : (fun t : ℝ ↦ f (L (-t))) = (fun t : ℝ ↦ f (L t)) := funext heven
      rwa [hfn] at hneg
    have h1 := DFunLike.congr_fun (hcomp.unique hneg') (1 : ℝ)
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', L,
      ContinuousLinearMap.toSpanSingleton_apply, neg_apply, ContinuousLinearMap.id_apply,
      one_smul, real_smul, Complex.ofReal_one, Complex.ofReal_neg, neg_mul] at h1
    have h2 : 2 * (f' * Complex.I) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hre_deriv, one_mul] at him_deriv
  exact Complex.I_ne_zero him_deriv

/-- Counterexample to Lemma 3.4 (`lemma:superstochastic`, `arXiv:2509.06715`) without the tacit
`p ≠ 0` hypothesis: `swapMat2` is irreducible with `swapMat2.realSpectralRadius = 1`, and
`p = 0` satisfies `p ≥ 0` and `p ≤ swapMat2 *ᵥ p`, yet `¬ VecPos 0`. -/
theorem superstochastic_zero_counterexample :
    swapMat2.IsIrreducible ∧
      swapMat2.realSpectralRadius = 1 ∧
      VecNonneg (0 : Fin 2 → ℝ) ∧
      (∀ i, (0 : Fin 2 → ℝ) i ≤ (swapMat2 *ᵥ (0 : Fin 2 → ℝ)) i) ∧
      ¬ VecPos (0 : Fin 2 → ℝ) := by
  obtain ⟨hStoch, hIrr, _⟩ := swapMat2_rowStochastic_irreducible_not_primitive
  refine ⟨hIrr, realSpectralRadius_rowStochastic hStoch, vecNonneg_iff.mpr fun _ ↦ le_rfl,
    fun i ↦ by simp, fun hpos ↦ ?_⟩
  exact lt_irrefl (0 : ℝ) (vecPos_iff.mp hpos 0)

/-- Counterexample to the proof step in Lemma 3.2 (`manuscript.tex:573`) claiming that
`C⁻¹ = (λ I + t (λ - 1) B)⁻¹` is Hermitian for `B.PosSemidef`, `‖λ‖ ≥ 1`, and `t > 0`:
for `B = 1 : Matrix (Fin 1) (Fin 1) ℝ`, `λ = I`, and `t = 1`, `C⁻¹` is not Hermitian. -/
theorem cMatrix_inv_not_isHermitian :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
      1 ≤ ‖Complex.I‖ ∧
      (0 : ℝ) < 1 ∧
      ¬ (cMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Complex.I 1)⁻¹.IsHermitian := by
  refine ⟨Matrix.PosSemidef.one, by simp, zero_lt_one, fun hHerm ↦ ?_⟩
  have hC : cMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Complex.I 1 =
      Matrix.of fun _ _ ↦ (-1 + 2 * Complex.I : ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [cMatrix_apply, ↓reduceIte, Complex.ofReal_one, mul_one, Matrix.one_apply,
      Matrix.of_apply]
    ring
  have hinv : (cMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Complex.I 1)⁻¹ =
      Matrix.of fun _ _ ↦ (-1 + 2 * Complex.I : ℂ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hC]
    ext i j
    fin_cases i; fin_cases j
    have hne : (-1 + 2 * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    simp [Matrix.mul_apply, hne]
  have h00 : ((cMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Complex.I 1)⁻¹)ᴴ 0 0 =
      (cMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Complex.I 1)⁻¹ 0 0 :=
    congrFun (congrFun hHerm 0) 0
  rw [hinv] at h00
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def] at h00
  have him := congrArg Complex.im h00
  have hinv_im : ((-1 + 2 * Complex.I : ℂ)⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    norm_num [Complex.normSq]
  rw [Complex.conj_im] at him
  exact hinv_im (by linarith)

end Counterexamples

end

end Papers.arxiv_2509_06715
