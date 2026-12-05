module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.GaussianCondReg
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Nonlinear Regression under AR(1) Toeplitz Gaussian Covariates (`arXiv:2501.17520`)

AR(1) Toeplitz covariance `Σ_{i,j} = ρ^{|i - j|}` via `Matrix.toeplitz`, positive definiteness for
`|ρ| < 1`, Schur complements at coordinates `0` and `1`, Gaussian half-space second moments, exact
Total Sobol Index formulas for the Scornet piecewise-quadratic regression model, and 5-dimensional
counterexamples from Angel Reyero-Lobo, Pierre Neuvial, and Bertrand Thirion (`arXiv:2501.17520`).

## Main declarations
- `arOneToeplitzCov`, `arOneToeplitzCov_isToeplitz`, `arOneToeplitzCov_posDef`,
  `gaussianCoordRegSlope_zero_arOneToeplitzCov`, `gaussianCoordCondVar_zero_arOneToeplitzCov`,
  `gaussianCoordRegMean_zero_arOneToeplitzCov`, `gaussianCoordRegSlope_one_arOneToeplitzCov`,
  `gaussianCoordCondVar_one_arOneToeplitzCov`, `gaussianCoordRegMean_one_arOneToeplitzCov`.
- `map_neg_multivariateGaussian_zero`, `integral_pos_halfspace_sq_eq_neg_halfspace_sq`,
  `integral_pos_halfspace_sq_eq_half_cov`.
- `scornetNonlinearReg`, `scornetReducedPred`, `condExp_scornetNonlinearReg_zero`,
  `condExp_scornetNonlinearReg_one`, `totalSobolIndex_scornetNonlinearReg_zero`,
  `totalSobolIndex_scornetNonlinearReg_zero_unit`, `totalSobolIndex_scornetNonlinearReg_one`,
  `scornetNonlinearReg_errata_counterexamples`.

## Source correspondence
- `aistat_sobol-CPI.tex`: Appendix J (`\label{ex:LOCO-nonlin}`,
  lines 1691–1718), Section 5 (line 614), & Appendix I (lines 1450, 1485).

## Formalization Notes
In Appendix J (`\label{ex:LOCO-nonlin}`, `arXiv:2501.17520`), line 1716 omits `α²` from line 1709
when `|α| ≠ 1`, and line 1717 writes `ρ² / 2` in place of `α² / 2`; verified on `Fin 5` (`ρ = 1/2`)
by `scornetNonlinearReg_errata_counterexamples`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

/-! ### 1. AR(1) Toeplitz covariance matrix and positive definiteness -/

section ToeplitzMatrix

/-- Symmetric `p × p` AR(1) Toeplitz covariance matrix with entries `ρ ^ |(i : ℤ) - (j : ℤ)|`. -/
def arOneToeplitzCov (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.toeplitz p fun k ↦ ρ ^ k.natAbs
/-- Definitional equality for `arOneToeplitzCov`. -/
theorem arOneToeplitzCov_def (p : ℕ) (ρ : ℝ) :
    arOneToeplitzCov p ρ = Matrix.toeplitz p fun k ↦ ρ ^ k.natAbs := rfl
/-- `arOneToeplitzCov` is a Toeplitz matrix in the sense of `Matrix.IsToeplitz`. -/
theorem arOneToeplitzCov_isToeplitz (p : ℕ) (ρ : ℝ) : (arOneToeplitzCov p ρ).IsToeplitz :=
  Matrix.isToeplitz_toeplitz p _
/-- Entrywise evaluation of `arOneToeplitzCov`. -/
@[simp, grind =] theorem arOneToeplitzCov_apply (p : ℕ) (ρ : ℝ) (i j : Fin p) :
    arOneToeplitzCov p ρ i j = ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rw [arOneToeplitzCov_def, Matrix.toeplitz_apply,
    show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, Int.natAbs_neg]
/-- Diagonal entries of `arOneToeplitzCov` equal `1`. -/
theorem arOneToeplitzCov_diag (p : ℕ) (ρ : ℝ) (i : Fin p) :
    arOneToeplitzCov p ρ i i = 1 := by simp
/-- Symmetry of `arOneToeplitzCov`. -/
theorem arOneToeplitzCov_isSymm (p : ℕ) (ρ : ℝ) : (arOneToeplitzCov p ρ).IsSymm :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, arOneToeplitzCov_apply]
    rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, Int.natAbs_neg]
private lemma arOneToeplitzCov_isHermitian (p : ℕ) (ρ : ℝ) : (arOneToeplitzCov p ρ).IsHermitian :=
  Matrix.ext fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (arOneToeplitzCov_isSymm p ρ).apply i j

private lemma quadForm_arOneToeplitzCov_succ_succ (p : ℕ) (ρ : ℝ) (x : Fin (p + 2) → ℝ) :
    let y : Fin (p + 1) → ℝ := fun i ↦ x i.succ + if i = 0 then ρ * x 0 else 0
    (star x ⬝ᵥ (arOneToeplitzCov (p + 2) ρ).mulVec x) =
      (1 - ρ ^ 2) * (x 0) ^ 2 + (star y ⬝ᵥ (arOneToeplitzCov (p + 1) ρ).mulVec y) := by
  intro y; simp_rw [star_trivial, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; arg 2; arg 2; ext i; rw [Fin.sum_univ_succ]
  rw [Finset.sum_add_distrib]
  simp only [arOneToeplitzCov_apply, Fin.val_zero, CharP.cast_eq_zero, sub_self, Int.natAbs_zero,
    pow_zero, zero_sub, sub_zero, Int.natAbs_neg]
  have hnat (k : Fin (p + 1)) : Int.natAbs (k.succ : ℤ) = k.1 + 1 := by simp [Fin.val_succ]; omega
  have hdiff (i j : Fin (p + 1)) :
      Int.natAbs ((i.succ : ℤ) - (j.succ : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    congr 1; simp [Fin.val_succ]
  simp_rw [hnat, hdiff]
  have hexp (i j : Fin (p + 1)) : y i * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * y j) =
      x i.succ * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * x j.succ) +
      (if i = 0 then (ρ * x 0) * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * x j.succ) else 0) +
      (if j = 0 then x i.succ * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * (ρ * x 0)) else 0) +
      (if j = 0 then if i = 0 then
        (ρ * x 0) * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * (ρ * x 0)) else 0 else 0) := by
    dsimp [y]; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin (p + 1) ↦
    if i = 0 then (ρ * x 0) * (ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) * x j.succ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
    zero_sub, sub_zero, Int.natAbs_neg, Int.natAbs_natCast, pow_zero]
  rw [show (∑ j : Fin (p + 1), ρ * x 0 * (ρ ^ j.1 * x j.succ)) =
        ∑ j, x 0 * (ρ ^ (j.1 + 1) * x j.succ) from Finset.sum_congr rfl fun _ _ ↦ by
        rw [pow_succ]; ring,
    show (∑ i : Fin (p + 1), x i.succ * (ρ ^ i.1 * (ρ * x 0))) =
        ∑ i, x i.succ * (ρ ^ (i.1 + 1) * x 0) from Finset.sum_congr rfl fun _ _ ↦ by
        rw [pow_succ]; ring]; ring

/-- `arOneToeplitzCov p ρ` is positive definite for every dimension `p : ℕ` whenever `|ρ| < 1`. -/
theorem arOneToeplitzCov_posDef (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) : (arOneToeplitzCov p ρ).PosDef := by
  induction p with
  | zero =>
    exact Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨arOneToeplitzCov_isHermitian 0 ρ, fun {x} hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | succ p ih =>
    cases p with
    | zero =>
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨arOneToeplitzCov_isHermitian 1 ρ, fun {x} hx ↦ ?_⟩
      change 0 < star x ⬝ᵥ (arOneToeplitzCov 1 ρ).mulVec x
      rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      simp only [Pi.star_apply, star_trivial, arOneToeplitzCov_diag, one_mul]
      exact mul_self_pos.mpr fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    | succ q =>
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨arOneToeplitzCov_isHermitian (q + 2) ρ, fun {x} hx ↦ ?_⟩
      rw [quadForm_arOneToeplitzCov_succ_succ q ρ x]
      let y : Fin (q + 1) → ℝ := fun i ↦ x i.succ + if i = 0 then ρ * x 0 else 0
      have h1ρ : 0 < 1 - ρ ^ 2 := by
        have hsq : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
        linarith
      by_cases hx0 : x 0 = 0
      · have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
          ext i; exact Fin.cases hx0 (fun j ↦ by simpa [y, hx0] using congrFun hy0 j) i)
        have hx0_sq : (1 - ρ ^ 2) * (x 0) ^ 2 = 0 := by rw [hx0]; ring
        linarith [ih.dotProduct_mulVec_pos hy_ne]
      · linarith [mul_pos h1ρ (sq_pos_iff.mpr hx0), ih.posSemidef.dotProduct_mulVec_nonneg y]

end ToeplitzMatrix

/-! ### 2. Exact Schur complements at coordinates `0` and `1` -/

section SchurComplements

private lemma gaussianCoordRegSlope_eq_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {w : {l : ι // l ≠ j} → ℝ}
    (hw : ∀ k : {l : ι // l ≠ j}, ∑ l : {l : ι // l ≠ j}, S k.1 l.1 * w l = S j k.1) :
    gaussianCoordRegSlope j S = w := by
  let M : Matrix {l : ι // l ≠ j} {l : ι // l ≠ j} ℝ := S.submatrix Subtype.val Subtype.val
  have hM : M.PosDef := hS.submatrix Subtype.val_injective
  have hInv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  apply hM.mulVec_injective; ext k; simp only [Matrix.mulVec, dotProduct]
  have hSlope : ∑ l : {l : ι // l ≠ j}, S k.1 l.1 * gaussianCoordRegSlope j S l = S j k.1 := by
    simp_rw [gaussianCoordRegSlope_of_posDef j hM, Finset.mul_sum]
    have hmul (m : {l : ι // l ≠ j}) :
        ∑ l : {l : ι // l ≠ j}, S k.1 l.1 * (S j m.1 * M⁻¹ m l) =
          if m = k then S j m.1 else 0 := by
      have hentry : (M⁻¹ * M) m k = if m = k then 1 else 0 := by rw [hInv, Matrix.one_apply]
      rw [Matrix.mul_apply] at hentry
      have hsum : ∑ l : {l : ι // l ≠ j}, S k.1 l.1 * (S j m.1 * M⁻¹ m l) =
          S j m.1 * ∑ l : {l : ι // l ≠ j}, M⁻¹ m l * M l k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsym : S k.1 l.1 = M l k := by simpa [M] using (hS.isHermitian.apply k.1 l.1).symm
        rw [hsym]; ring
      rw [hsum, hentry]; split_ifs <;> ring
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simpa using hmul k
    · intro m _ hmk; simpa [hmk] using hmul m
    · simp
  exact hSlope.trans (hw k).symm

private lemma gaussianCoordCondVar_eq_sub_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) : gaussianCoordCondVar j S =
      S j j - ∑ l : {l : ι // l ≠ j}, gaussianCoordRegSlope j S l * S l.1 j := by
  have hM := hS.submatrix (Subtype.val_injective : Function.Injective fun l : {l // l ≠ j} ↦ l.1)
  rw [gaussianCoordCondVar_of_posDef j hM, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [gaussianCoordRegSlope_of_posDef j hM, Finset.sum_mul]
private lemma sum_subtype_single {ι : Type*} [Fintype ι] [DecidableEq ι] {j a : ι}
    (ha : a ≠ j) (f : {l : ι // l ≠ j} → ℝ) :
    (∑ l : {l : ι // l ≠ j}, if l.1 = a then f l else 0) = f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]; · simp
  · intro l _ hl; have hne : l.1 ≠ a := fun h ↦ hl (Subtype.ext h); simp [hne]
  · simp
private lemma sum_subtype_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {j a b : ι}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) (f : {l : ι // l ≠ j} → ℝ) :
    (∑ l : {l : ι // l ≠ j}, if l.1 = a ∨ l.1 = b then f l else 0) = f ⟨a, ha⟩ + f ⟨b, hb⟩ := by
  have h (l : {l : ι // l ≠ j}) : (if l.1 = a ∨ l.1 = b then f l else 0) =
      (if l.1 = a then f l else 0) + (if l.1 = b then f l else 0) := by
    by_cases hla : l.1 = a; · simp [hla, hab]
    · by_cases hlb : l.1 = b <;> simp [hla, hlb, hab.symm]
  simp_rw [h, Finset.sum_add_distrib, sum_subtype_single ha, sum_subtype_single hb]
private lemma fin_one_val_add_two (p : ℕ) : (1 : Fin (p + 2)).1 = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < p + 2)
private lemma fin1_ne0_2 (p : ℕ) : (1 : Fin (p + 2)) ≠ 0 :=
  fun h ↦ one_ne_zero ((fin_one_val_add_two p).symm.trans (congrArg Fin.val h))
private lemma fin_one_val_add_three (p : ℕ) : (1 : Fin (p + 3)).1 = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < p + 3)
private lemma fin_two_val_add_three (p : ℕ) : (2 : Fin (p + 3)).1 = 2 :=
  Nat.mod_eq_of_lt (by omega : 2 < p + 3)
private lemma fin0_ne1_3 (p : ℕ) : (0 : Fin (p + 3)) ≠ 1 :=
  fun h ↦ zero_ne_one ((congrArg Fin.val h).trans (fin_one_val_add_three p))
private lemma fin2_ne1_3 (p : ℕ) : (2 : Fin (p + 3)) ≠ 1 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_two_val_add_three p, fin_one_val_add_three p] at hv; omega
private lemma fin0_ne2_3 (p : ℕ) : (0 : Fin (p + 3)) ≠ 2 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [Fin.val_zero, fin_two_val_add_three p] at hv; omega

/-- Conditional regression slope of coordinate `0` on `X^{-0}` under `arOneToeplitzCov (p + 2) ρ`.
-/
theorem gaussianCoordRegSlope_zero_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (l : {l : Fin (p + 2) // l ≠ 0}) :
    gaussianCoordRegSlope 0 (arOneToeplitzCov (p + 2) ρ) l = if l.1 = 1 then ρ else 0 := by
  refine congrFun (gaussianCoordRegSlope_eq_of_mulVec (j := (0 : Fin (p + 2)))
    (arOneToeplitzCov_posDef (p + 2) hρ)
    (w := fun m : {l : Fin (p + 2) // l ≠ 0} ↦ if m.1 = 1 then ρ else 0) fun k ↦ ?_) l
  simp_rw [mul_ite, mul_zero]; rw [sum_subtype_single (fin1_ne0_2 p)]
  simp only [arOneToeplitzCov_apply, Fin.val_zero, CharP.cast_eq_zero, zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast, fin_one_val_add_two p]
  have hk_pos : 1 ≤ k.1.1 := by
    by_contra hlt; exact k.2 (Fin.ext (Nat.lt_one_iff.mp (not_le.mp hlt)))
  rw [show Int.natAbs ((k.1.1 : ℤ) - (1 : ℕ)) = k.1.1 - 1 by omega, ← pow_succ,
    Nat.sub_add_cancel hk_pos]

/-- Conditional variance `Var(X^0 | X^{-0}) = 1 - ρ ^ 2` under `arOneToeplitzCov (p + 2) ρ`. -/
theorem gaussianCoordCondVar_zero_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianCoordCondVar 0 (arOneToeplitzCov (p + 2) ρ) = 1 - ρ ^ 2 := by
  rw [gaussianCoordCondVar_eq_sub_dotProduct 0 (arOneToeplitzCov_posDef (p + 2) hρ)]
  simp_rw [gaussianCoordRegSlope_zero_arOneToeplitzCov p hρ, ite_mul, zero_mul]
  rw [sum_subtype_single (fin1_ne0_2 p)]
  simp only [arOneToeplitzCov_diag, arOneToeplitzCov_apply, Fin.val_zero, CharP.cast_eq_zero,
    sub_zero, Int.natAbs_natCast, fin_one_val_add_two p, pow_one, sq]

/-- Conditional expectation `E[X^0 | X^{-0} = xMinus] = ρ * xMinus 1` under
`arOneToeplitzCov (p + 2) ρ` (`|ρ| < 1`). -/
theorem gaussianCoordRegMean_zero_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (xMinus : EuclideanSpace ℝ {l : Fin (p + 2) // l ≠ 0}) :
    gaussianCoordRegMean 0 0 (arOneToeplitzCov (p + 2) ρ) xMinus =
      ρ * xMinus ⟨⟨1, by omega⟩, by simp⟩ := by
  rw [gaussianCoordRegMean_zero_eq_dotProduct, dotProduct]
  simp_rw [gaussianCoordRegSlope_zero_arOneToeplitzCov p hρ, mul_ite, mul_zero]
  rw [sum_subtype_single (fin1_ne0_2 p), show (⟨1, fin1_ne0_2 p⟩ : {l : Fin (p + 2) // l ≠ 0}) =
    ⟨⟨1, by omega⟩, by simp⟩ from Subtype.ext (Fin.ext (fin_one_val_add_two p)), mul_comm]

/-- Conditional regression slope of coordinate `1` on `X^{-1}` under `arOneToeplitzCov (p + 3) ρ`.
-/
theorem gaussianCoordRegSlope_one_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (l : {l : Fin (p + 3) // l ≠ 1}) :
    gaussianCoordRegSlope 1 (arOneToeplitzCov (p + 3) ρ) l =
      if l.1 = 0 ∨ l.1 = 2 then ρ / (1 + ρ ^ 2) else 0 := by
  have h1ρ2 : 1 + ρ ^ 2 ≠ 0 := by positivity
  refine congrFun (gaussianCoordRegSlope_eq_of_mulVec (j := (1 : Fin (p + 3)))
    (arOneToeplitzCov_posDef (p + 3) hρ)
    (w := fun m : {l : Fin (p + 3) // l ≠ 1} ↦
      if m.1 = 0 ∨ m.1 = 2 then ρ / (1 + ρ ^ 2) else 0) fun k ↦ ?_) l
  simp_rw [mul_ite, mul_zero]; rw [sum_subtype_pair (fin0_ne1_3 p) (fin2_ne1_3 p) (fin0_ne2_3 p)]
  simp only [arOneToeplitzCov_apply, Fin.val_zero, CharP.cast_eq_zero, sub_zero,
    Int.natAbs_natCast, fin_one_val_add_three p, fin_two_val_add_three p]
  have hk_ne1 : k.1.1 ≠ 1 := fun h ↦ k.2 (Fin.ext (h.trans (fin_one_val_add_three p).symm))
  by_cases hk0 : k.1.1 = 0
  · rw [hk0]; norm_num; field_simp [h1ρ2]
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k.1.1 = d + 2 := ⟨k.1.1 - 2, by omega⟩
    rw [show Int.natAbs ((k.1.1 : ℤ) - (2 : ℕ)) = d by omega,
      show Int.natAbs ((1 : ℕ) - (k.1.1 : ℤ)) = d + 1 by omega, hd, pow_add, pow_succ]
    field_simp [h1ρ2]; ring

/-- Conditional variance `Var(X^1 | X^{-1}) = (1 - ρ ^ 2) / (1 + ρ ^ 2)` under
`arOneToeplitzCov (p + 3) ρ`. -/
theorem gaussianCoordCondVar_one_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianCoordCondVar 1 (arOneToeplitzCov (p + 3) ρ) = (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
  have h1ρ2 : 1 + ρ ^ 2 ≠ 0 := by positivity
  rw [gaussianCoordCondVar_eq_sub_dotProduct 1 (arOneToeplitzCov_posDef (p + 3) hρ)]
  simp_rw [gaussianCoordRegSlope_one_arOneToeplitzCov p hρ, ite_mul, zero_mul]
  rw [sum_subtype_pair (fin0_ne1_3 p) (fin2_ne1_3 p) (fin0_ne2_3 p)]
  simp only [arOneToeplitzCov_diag, arOneToeplitzCov_apply, Fin.val_zero, CharP.cast_eq_zero,
    fin_one_val_add_three p, fin_two_val_add_three p]
  norm_num; field_simp [h1ρ2]; ring

/-- Conditional expectation `E[X^1 | X^{-1} = xMinus] = (ρ / (1 + ρ ^ 2)) * (xMinus 0 + xMinus 2)`
under `arOneToeplitzCov (p + 3) ρ` (`|ρ| < 1`). -/
theorem gaussianCoordRegMean_one_arOneToeplitzCov (p : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (xMinus : EuclideanSpace ℝ {l : Fin (p + 3) // l ≠ 1}) :
    gaussianCoordRegMean 1 0 (arOneToeplitzCov (p + 3) ρ) xMinus =
      (ρ / (1 + ρ ^ 2)) *
        (xMinus ⟨⟨0, by omega⟩, fun h ↦ by
            simpa [Nat.mod_eq_of_lt (by omega : 1 < p + 3)] using congrArg Fin.val h⟩ +
          xMinus ⟨⟨2, by omega⟩, fun h ↦ by
            simpa [Nat.mod_eq_of_lt (by omega : 1 < p + 3)] using congrArg Fin.val h⟩) := by
  rw [gaussianCoordRegMean_zero_eq_dotProduct, dotProduct]
  simp_rw [gaussianCoordRegSlope_one_arOneToeplitzCov p hρ, mul_ite, mul_zero]
  rw [sum_subtype_pair (fin0_ne1_3 p) (fin2_ne1_3 p) (fin0_ne2_3 p)]
  have heq0 : (⟨0, fin0_ne1_3 p⟩ : {l : Fin (p + 3) // l ≠ 1}) =
      ⟨⟨0, by omega⟩, fun h ↦ by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < p + 3)] using congrArg Fin.val h⟩ :=
    Subtype.ext (Fin.ext (Fin.val_zero (p + 3)))
  have heq2 : (⟨2, fin2_ne1_3 p⟩ : {l : Fin (p + 3) // l ≠ 1}) =
      ⟨⟨2, by omega⟩, fun h ↦ by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < p + 3)] using congrArg Fin.val h⟩ :=
    Subtype.ext (Fin.ext (fin_two_val_add_three p))
  rw [heq0, heq2]; change xMinus _ * _ + xMinus _ * _ = _; ring

end SchurComplements

/-! ### 3. Central symmetry and Gaussian half-space second moments -/

section HalfspaceMoments

private lemma measurable_pos_sq {ι : Type*} (i k : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ if 0 < x k then (x i) ^ 2 else 0) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_eval_euclideanSpace k))
    ((measurable_eval_euclideanSpace i).pow_const 2) measurable_const
private lemma measurable_neg_sq {ι : Type*} (i k : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ if x k < 0 then (x i) ^ 2 else 0) :=
  Measurable.ite (measurableSet_lt (measurable_eval_euclideanSpace k) measurable_const)
    ((measurable_eval_euclideanSpace i).pow_const 2) measurable_const

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Central symmetry of centered `multivariateGaussian 0 S` under negation. -/
theorem map_neg_multivariateGaussian_zero (S : Matrix ι ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x ↦ -x) =
      multivariateGaussian 0 S := by
  by_cases hS : S.PosSemidef
  · have h := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS
      (0 : EuclideanSpace ℝ ι) (-1 : ℝ)
    simpa [show (fun z : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι) + (-1 : ℝ) • z) =
      fun z ↦ -z by ext; simp] using h
  · rw [multivariateGaussian_of_not_posSemidef 0 hS,
      Measure.map_dirac' continuous_neg.measurable 0, neg_zero]

private lemma memLp_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (i : ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) p (multivariateGaussian μ S) :=
  (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι)).comp_memLp'
    (IsGaussian.memLp_id (multivariateGaussian μ S) p hp)

private lemma integral_eval_sq_multivariateGaussian_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) : ∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂multivariateGaussian 0 S = S i i := by
  have hvar := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i
  rw [variance_eq_sub (memLp_eval_multivariateGaussian 0 S i ENNReal.ofNat_ne_top),
    TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
  simpa using hvar

/-- By central symmetry of `X ~ N(0, S)`, `E[(X^i)^2 1_{X^k > 0}] = E[(X^i)^2 1_{X^k < 0}]`. -/
theorem integral_pos_halfspace_sq_eq_neg_halfspace_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (i k : ι) :
    ∫ ω, (if 0 < X ω k then (X ω i) ^ 2 else 0) ∂P =
      ∫ ω, (if X ω k < 0 then (X ω i) ^ 2 else 0) ∂P := by
  rw [← integral_map hX.aemeasurable (measurable_pos_sq i k).aestronglyMeasurable,
    ← integral_map hX.aemeasurable (measurable_neg_sq i k).aestronglyMeasurable, hX.map_eq]
  conv_lhs => rw [← map_neg_multivariateGaussian_zero S]
  rw [integral_map continuous_neg.measurable.aemeasurable
    (measurable_pos_sq i k).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp)

/-- For `X ~ N(0, S)` with `S` positive semidefinite and `0 < S k k`, `E[(X^i)^2 1_{X^k > 0}]`
equals `S i i / 2`. -/
theorem integral_pos_halfspace_sq_eq_half_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (i : ι) {k : ι} (hk : 0 < S k k) :
    ∫ ω, (if 0 < X ω k then (X ω i) ^ 2 else 0) ∂P = S i i / 2 := by
  have hsqInt : Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i) ^ 2) (multivariateGaussian 0 S) :=
    (memLp_eval_multivariateGaussian 0 S i ENNReal.ofNat_ne_top).integrable_sq
  have hfPosInt := hsqInt.mono' (measurable_pos_sq i k).aestronglyMeasurable
    (.of_forall fun x ↦ by split_ifs <;> simp [sq_nonneg])
  have hfNegInt := hsqInt.mono' (measurable_neg_sq i k).aestronglyMeasurable
    (.of_forall fun x ↦ by split_ifs <;> simp [sq_nonneg])
  have hNullZero : (multivariateGaussian 0 S) {x : EuclideanSpace ℝ ι | x k = 0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS
      (i := k)
    have : NullSingletonClass (gaussianReal 0 (S k k).toNNReal) :=
      nullSingletonClass_gaussianReal fun hz ↦ by linarith [Real.toNNReal_eq_zero.mp hz]
    change (multivariateGaussian 0 S) ((fun x : EuclideanSpace ℝ ι ↦ x k) ⁻¹' {0}) = 0
    rw [hmp.measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet]; simp
  have hae : (fun x : EuclideanSpace ℝ ι ↦ (if 0 < x k then (x i) ^ 2 else 0) +
      if x k < 0 then (x i) ^ 2 else 0) =ᵐ[multivariateGaussian 0 S] fun x ↦ (x i) ^ 2 := by
    rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hNullZero
    rcases lt_trichotomy (x k) 0 with hlt | heq | hgt
    · exact (hx (by simp [hlt, not_lt.mpr hlt.le])).elim
    · exact heq
    · exact (hx (by simp [hgt, not_lt.mpr hgt.le])).elim
  have hsum : (∫ ω, (if 0 < X ω k then (X ω i) ^ 2 else 0) ∂P) +
      ∫ ω, (if X ω k < 0 then (X ω i) ^ 2 else 0) ∂P = S i i := by
    rw [← integral_map hX.aemeasurable (measurable_pos_sq i k).aestronglyMeasurable,
      ← integral_map hX.aemeasurable (measurable_neg_sq i k).aestronglyMeasurable, hX.map_eq,
      ← integral_add hfPosInt hfNegInt, integral_congr_ae hae,
      integral_eval_sq_multivariateGaussian_zero hS i]
  linarith [integral_pos_halfspace_sq_eq_neg_halfspace_sq hX i k]

end HalfspaceMoments

/-! ### 4. Scornet nonlinear regression, Total Sobol Index, and errata counterexamples -/

section ScornetNonlinear

/-- Piecewise-quadratic regression `m(x) = α x_0 x_1 1_{x_2 > 0} + β x_3 x_4 1_{x_2 < 0}`. -/
noncomputable def scornetNonlinearReg {q : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin (q + 5))) : ℝ :=
  (if 0 < x 2 then α * x 0 * x 1 else 0) + (if x 2 < 0 then β * x 3 * x 4 else 0)
/-- Definitional equality for `scornetNonlinearReg`. -/
theorem scornetNonlinearReg_def {q : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin (q + 5))) :
    scornetNonlinearReg α β x =
      (if 0 < x 2 then α * x 0 * x 1 else 0) + (if x 2 < 0 then β * x 3 * x 4 else 0) := rfl
/-- Reduced conditional expectation predictor `m_{-j}(x^{-j})` under Gaussian covariance `S`. -/
noncomputable def scornetReducedPred {q : ℕ} (j : Fin (q + 5)) (α β : ℝ)
    (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (xMinus : EuclideanSpace ℝ {l : Fin (q + 5) // l ≠ j}) : ℝ :=
  scornetNonlinearReg α β (reassembleCoord j xMinus (gaussianCoordRegMean j 0 S xMinus))
/-- Definitional equality for `scornetReducedPred`. -/
theorem scornetReducedPred_def {q : ℕ} (j : Fin (q + 5)) (α β : ℝ)
    (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (xMinus : EuclideanSpace ℝ {l : Fin (q + 5) // l ≠ j}) : scornetReducedPred j α β S xMinus =
      scornetNonlinearReg α β (reassembleCoord j xMinus (gaussianCoordRegMean j 0 S xMinus)) := rfl
/-- Measurability of `scornetNonlinearReg`. -/
@[fun_prop] theorem measurable_scornetNonlinearReg {q : ℕ} (α β : ℝ) :
    Measurable (scornetNonlinearReg (q := q) α β) :=
  (Measurable.ite (measurableSet_lt measurable_const (measurable_eval_euclideanSpace 2))
    (by fun_prop) measurable_const).add
    (Measurable.ite (measurableSet_lt (measurable_eval_euclideanSpace 2) measurable_const)
      (by fun_prop) measurable_const)
/-- Measurability of `scornetReducedPred`. -/
@[fun_prop] theorem measurable_scornetReducedPred {q : ℕ} (j : Fin (q + 5)) (α β : ℝ)
    (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ) : Measurable (scornetReducedPred j α β S) :=
  (measurable_scornetNonlinearReg α β).comp ((measurable_reassembleCoord j).comp
    (measurable_id.prodMk (measurable_gaussianCoordRegMean j 0 S)))
private lemma fin_val_ofNat_5 (q k : ℕ) (hk : k < q + 5) :
    (OfNat.ofNat k : Fin (q + 5)).1 = k := Nat.mod_eq_of_lt hk
private lemma fin1_ne_0 (q : ℕ) : (1 : Fin (q + 5)) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_val_ofNat_5 q 1 (by omega), Fin.val_zero] at hv; omega
private lemma fin2_ne_0 (q : ℕ) : (2 : Fin (q + 5)) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_val_ofNat_5 q 2 (by omega), Fin.val_zero] at hv; omega
private lemma fin0_ne_1 (q : ℕ) : (0 : Fin (q + 5)) ≠ 1 := (fin1_ne_0 q).symm
private lemma fin2_ne_1 (q : ℕ) : (2 : Fin (q + 5)) ≠ 1 := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [fin_val_ofNat_5 q 2 (by omega), fin_val_ofNat_5 q 1 (by omega)] at hv; omega

/-- Explicit formula for `scornetReducedPred 0`. -/
theorem scornetReducedPred_zero_eq {q : ℕ} (α β : ℝ) (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (x : EuclideanSpace ℝ (Fin (q + 5))) : scornetReducedPred 0 α β S (dropCoord 0 x) =
      (if 0 < x 2 then α * gaussianCoordRegMean 0 0 S (dropCoord 0 x) * x 1 else 0) +
        (if x 2 < 0 then β * x 3 * x 4 else 0) := by
  have hne (k : ℕ) (_ : 0 < k) (hkq : k < q + 5) : (OfNat.ofNat k : Fin (q + 5)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [fin_val_ofNat_5 q k hkq, Fin.val_zero] at hv; omega
  rw [scornetReducedPred_def, reassembleCoord_dropCoord, scornetNonlinearReg_def]
  simp [hne 1 (by omega) (by omega), hne 2 (by omega) (by omega),
    hne 3 (by omega) (by omega), hne 4 (by omega) (by omega)]
/-- Explicit formula for `scornetReducedPred 1`. -/
theorem scornetReducedPred_one_eq {q : ℕ} (α β : ℝ) (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (x : EuclideanSpace ℝ (Fin (q + 5))) : scornetReducedPred 1 α β S (dropCoord 1 x) =
      (if 0 < x 2 then α * x 0 * gaussianCoordRegMean 1 0 S (dropCoord 1 x) else 0) +
        (if x 2 < 0 then β * x 3 * x 4 else 0) := by
  have hne (k : ℕ) (hk1 : k ≠ 1) (hkq : k < q + 5) : (OfNat.ofNat k : Fin (q + 5)) ≠ 1 :=
    fun h ↦ hk1 ((fin_val_ofNat_5 q k hkq).symm.trans
      ((congrArg Fin.val h).trans (fin_val_ofNat_5 q 1 (by omega))))
  rw [scornetReducedPred_def, reassembleCoord_dropCoord, scornetNonlinearReg_def]
  simp [fin0_ne_1 q, hne 2 (by omega) (by omega),
    hne 3 (by omega) (by omega), hne 4 (by omega) (by omega)]
private lemma scornetSub_zero {q : ℕ} (α β : ℝ) (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (x : EuclideanSpace ℝ (Fin (q + 5))) :
    scornetNonlinearReg α β x - scornetReducedPred 0 α β S (dropCoord 0 x) =
      (if 0 < dropCoord 0 x ⟨2, fin2_ne_0 q⟩ then α * dropCoord 0 x ⟨1, fin1_ne_0 q⟩ else 0) *
        (x 0 - gaussianCoordRegMean 0 0 S (dropCoord 0 x)) := by
  rw [scornetReducedPred_zero_eq, scornetNonlinearReg_def, dropCoord_apply, dropCoord_apply]
  change ((if 0 < x 2 then α * x 0 * x 1 else 0) + (if x 2 < 0 then β * x 3 * x 4 else 0)) -
    ((if 0 < x 2 then α * gaussianCoordRegMean 0 0 S (dropCoord 0 x) * x 1 else 0) +
      (if x 2 < 0 then β * x 3 * x 4 else 0)) =
    (if 0 < x 2 then α * x 1 else 0) * (x 0 - gaussianCoordRegMean 0 0 S (dropCoord 0 x))
  by_cases h1 : 0 < x 2 <;> by_cases h2 : x 2 < 0 <;> simp [h1, h2] <;> ring
private lemma scornetSub_one {q : ℕ} (α β : ℝ) (S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ)
    (x : EuclideanSpace ℝ (Fin (q + 5))) :
    scornetNonlinearReg α β x - scornetReducedPred 1 α β S (dropCoord 1 x) =
      (if 0 < dropCoord 1 x ⟨2, fin2_ne_1 q⟩ then α * dropCoord 1 x ⟨0, fin0_ne_1 q⟩ else 0) *
        (x 1 - gaussianCoordRegMean 1 0 S (dropCoord 1 x)) := by
  rw [scornetReducedPred_one_eq, scornetNonlinearReg_def, dropCoord_apply, dropCoord_apply]
  change ((if 0 < x 2 then α * x 0 * x 1 else 0) + (if x 2 < 0 then β * x 3 * x 4 else 0)) -
    ((if 0 < x 2 then α * x 0 * gaussianCoordRegMean 1 0 S (dropCoord 1 x) else 0) +
      (if x 2 < 0 then β * x 3 * x 4 else 0)) =
    (if 0 < x 2 then α * x 0 else 0) * (x 1 - gaussianCoordRegMean 1 0 S (dropCoord 1 x))
  by_cases h1 : 0 < x 2 <;> by_cases h2 : x 2 < 0 <;> simp [h1, h2] <;> ring

private lemma condExp_of_sub_eq_mul_gaussianResidual {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (j : ι) (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hXm : Measurable X) {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus c : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P) (hmMinus : Measurable mMinus) (hc : Measurable c)
    (hcL2 : MemLp (fun ω ↦ c (dropCoord j (X ω))) 2 P)
    (hSub : ∀ x, m x - mMinus (dropCoord j x) =
      c (dropCoord j x) * (x j - gaussianCoordRegMean j 0 S (dropCoord j x))) :
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    P[fun ω ↦ m (X ω) |
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ mMinus (dropCoord j (X ω)) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  have hZ : Measurable Z := (measurable_dropCoord j).comp hXm
  let g : Ω → ℝ := fun ω ↦ mMinus (Z ω)
  let r : Ω → ℝ := fun ω ↦ X ω j - gaussianCoordRegMean j 0 S (Z ω)
  have hrMeas : Measurable r :=
    ((measurable_eval_euclideanSpace j).comp hXm).sub
      ((measurable_gaussianCoordRegMean j 0 S).comp hZ)
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hrL2 : MemLp r 2 P := (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
    ⟨hrMeas, (hasLaw_gaussianResidual j hX hS).map_eq⟩
  have hhrInt : Integrable (fun ω ↦ c (Z ω) * r ω) P := hcL2.integrable_mul hrL2
  have hgInt : Integrable g P := by
    rw [show g = fun ω ↦ m (X ω) - c (Z ω) * r ω by ext ω; linarith [hSub (X ω)]]
    exact (hmL2.integrable one_le_two).sub hhrInt
  have hrCE : P[r | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 :=
    (condExp_indep_eq hrMeas.comap_le hZ.comap_le (comap_measurable r).stronglyMeasurable
      hInn.2.1).trans (.of_forall fun _ ↦ hInn.2.2)
  have hhrCE : P[fun ω ↦ c (Z ω) * r ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left
      (hc.stronglyMeasurable.comp_measurable (comap_measurable Z)) hhrInt
      (hrL2.integrable one_le_two)).trans ?_
    filter_upwards [hrCE] with ω hω using by simp [hω]
  have hgCE : P[g | MeasurableSpace.comap Z inferInstance] = g :=
    condExp_of_stronglyMeasurable hZ.comap_le
      (hmMinus.stronglyMeasurable.comp_measurable (comap_measurable Z)) hgInt
  rw [show (fun ω ↦ m (X ω)) = g + fun ω ↦ c (Z ω) * r ω by
    ext ω; dsimp [g, r, Z]; linarith [hSub (X ω)]]
  refine (condExp_add hgInt hhrInt (MeasurableSpace.comap Z inferInstance)).trans ?_
  filter_upwards [hhrCE] with ω hω
  change P[g | MeasurableSpace.comap Z inferInstance] ω +
      P[fun ω' ↦ c (Z ω') * r ω' | MeasurableSpace.comap Z inferInstance] ω = g ω
  rw [hgCE, hω]; simp

private lemma totalSobolIndex_of_sub_eq_mul_gaussianResidual {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ}
    {S : Matrix ι ι ℝ} (j : ι) (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hXm : Measurable X) (hYm : Measurable Y) (hYL2 : MemLp Y 2 P)
    {m : EuclideanSpace ℝ ι → ℝ} (hm : Measurable m)
    (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P) (hNoise : HasAdditiveNoise P X Y m)
    {mMinus c : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmMinus : Measurable mMinus) (hc : Measurable c)
    (hcL2 : MemLp (fun ω ↦ c (dropCoord j (X ω))) 2 P)
    (hSub : ∀ x, m x - mMinus (dropCoord j x) =
      c (dropCoord j x) * (x j - gaussianCoordRegMean j 0 S (dropCoord j x))) :
    totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus =
      (∫ ω, (c (dropCoord j (X ω))) ^ 2 ∂P) * gaussianCoordCondVar j S := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmCE := (hNoise.condExp_eq hXm hYm (hYL2.integrable one_le_two)
    (hmL2.integrable one_le_two)).symm
  have hle : MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
    change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
  have hcongr : P[fun ω ↦ m (X ω) |
      MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] =ᵐ[P]
      P[P[Y | MeasurableSpace.comap X inferInstance] |
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] := condExp_congr_ae hmCE
  have hmMinusCE := (condExp_of_sub_eq_mul_gaussianResidual j hX hS hXm hmL2 hmMinus hc hcL2
    hSub).symm.trans (hcongr.trans (condExp_condExp_of_le (f := Y) hle hXm.comap_le))
  rw [totalSobolIndex_sq_eq_integral_sq hXm hm hmMinus hYL2 hmCE hmMinusCE,
    show (fun ω ↦ (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2) =
      fun ω ↦ (c (dropCoord j (X ω))) ^ 2 *
        (X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω))) ^ 2 by ext ω; rw [hSub, mul_pow]]
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hrLaw := hasLaw_gaussianResidual j hX hS
  have hrMeas : Measurable (fun ω ↦ X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω))) :=
    ((measurable_eval_euclideanSpace j).comp hXm).sub
      ((measurable_gaussianCoordRegMean j 0 S).comp ((measurable_dropCoord j).comp hXm))
  have hv : Var[fun ω ↦ X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω)); P] =
      gaussianCoordCondVar j S := by
    rw [← variance_id_map hrLaw.aemeasurable, hrLaw.map_eq, variance_id_gaussianReal]; rfl
  have hrMem : MemLp (fun ω ↦ X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω))) 2 P :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving ⟨hrMeas, hrLaw.map_eq⟩
  rw [variance_eq_sub hrMem, hInn.2.2] at hv
  have hInd : IndepFun (fun ω ↦ (c (dropCoord j (X ω))) ^ 2)
      (fun ω ↦ (X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω))) ^ 2) P :=
    hInn.2.1.symm.comp (hc.pow_const 2) (measurable_id.pow_const 2)
  rw [hInd.integral_fun_mul_eq_mul_integral
    ((hc.pow_const 2).comp ((measurable_dropCoord j).comp hXm)).aestronglyMeasurable
    (hrMeas.pow_const 2).aestronglyMeasurable, show ∫ ω, (X ω j -
      gaussianCoordRegMean j 0 S (dropCoord j (X ω))) ^ 2 ∂P = gaussianCoordCondVar j S by
    simpa using hv]
private lemma hasAdditiveNoise_self {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsZeroOrProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι → ℝ}
    (hm : Measurable m) : HasAdditiveNoise P X (fun ω ↦ m (X ω)) m := by
  rw [hasAdditiveNoise_iff]; refine ⟨hm, ?_, by simp⟩; simpa using indepFun_const_left (0 : ℝ) X

section ScornetMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {X : Ω → EuclideanSpace ℝ (Fin (q + 5))}

private lemma memLp_two_scornetNonlinearReg_of_hasLaw
    {S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hXm : Measurable X) (α β : ℝ) :
    MemLp (fun ω ↦ scornetNonlinearReg α β (X ω)) 2 P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hId4 : MemLp (fun ω ↦ ‖X ω‖) 4 P :=
    ((IsGaussian.memLp_id (multivariateGaussian 0 S) 4 ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hXm, hX.map_eq⟩).norm
  have hrpow : MemLp (fun ω ↦ ‖X ω‖ ^ (2 : ℝ)) (4 / 2) P := by simpa using hId4.norm_rpow_div 2
  rw [show (4 : ℝ≥0∞) / 2 = 2 by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]] at hrpow
  have hNormSq : MemLp (fun ω ↦ ‖X ω‖ * ‖X ω‖) 2 P := hrpow.congr_norm
    ((measurable_norm.comp hXm).mul (measurable_norm.comp hXm)).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq])
  refine (hNormSq.const_mul (|α| + |β|)).mono'
    ((measurable_scornetNonlinearReg α β).comp hXm).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hpair (γ : ℝ) (i k : Fin (q + 5)) : |γ * X ω i * X ω k| ≤ |γ| * (‖X ω‖ * ‖X ω‖) := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le (X ω) i)
      (PiLp.norm_apply_le (X ω) k) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  rw [Real.norm_eq_abs, scornetNonlinearReg_def]; refine (abs_add_le _ _).trans ?_
  have ht1 : |if 0 < X ω 2 then α * X ω 0 * X ω 1 else 0| ≤ |α| * (‖X ω‖ * ‖X ω‖) := by
    split_ifs; · exact hpair α 0 1
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg α) (mul_self_nonneg _)
  have ht2 : |if X ω 2 < 0 then β * X ω 3 * X ω 4 else 0| ≤ |β| * (‖X ω‖ * ‖X ω‖) := by
    split_ifs; · exact hpair β 3 4
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg β) (mul_self_nonneg _)
  linarith
private lemma measurable_scornetCoeff (j : Fin (q + 5)) (α : ℝ)
    (lGate Partner : {l : Fin (q + 5) // l ≠ j}) :
    Measurable (fun u : EuclideanSpace ℝ {l : Fin (q + 5) // l ≠ j} ↦
      if 0 < u lGate then α * u Partner else 0) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_eval_euclideanSpace lGate))
    (measurable_const.mul (measurable_eval_euclideanSpace Partner)) measurable_const
private lemma memLp_scornetCoeff {S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ}
    (j : Fin (q + 5)) (hX : HasLaw X (multivariateGaussian 0 S) P) (hXm : Measurable X) (α : ℝ)
    (lGate Partner : {l : Fin (q + 5) // l ≠ j}) :
    MemLp (fun ω ↦ if 0 < dropCoord j (X ω) lGate then
      α * dropCoord j (X ω) Partner else 0) 2 P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXp : MemLp (fun ω ↦ |X ω Partner.1|) 2 P :=
    ((memLp_eval_multivariateGaussian 0 S Partner.1 ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hXm, hX.map_eq⟩).abs
  refine (hXp.const_mul |α|).mono'
    ((measurable_scornetCoeff j α lGate Partner).comp
      ((measurable_dropCoord j).comp hXm)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; split_ifs
  · simp only [dropCoord_apply, abs_mul]; exact le_rfl
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg α) (abs_nonneg _)

/-- Conditional expectation of `scornetNonlinearReg α β (X ω)` given `dropCoord 0 (X ω)`. -/
theorem condExp_scornetNonlinearReg_zero {S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hXm : Measurable X)
    (α β : ℝ) :
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    P[fun ω ↦ scornetNonlinearReg α β (X ω) |
        MeasurableSpace.comap (fun ω ↦ dropCoord 0 (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ scornetReducedPred 0 α β S (dropCoord 0 (X ω)) :=
  condExp_of_sub_eq_mul_gaussianResidual 0 hX hS hXm
    (memLp_two_scornetNonlinearReg_of_hasLaw hX hXm α β) (measurable_scornetReducedPred 0 α β S)
    (measurable_scornetCoeff 0 α ⟨2, fin2_ne_0 q⟩ ⟨1, fin1_ne_0 q⟩)
    (memLp_scornetCoeff 0 hX hXm α ⟨2, fin2_ne_0 q⟩ ⟨1, fin1_ne_0 q⟩) (scornetSub_zero α β S)
/-- Conditional expectation of `scornetNonlinearReg α β (X ω)` given `dropCoord 1 (X ω)`. -/
theorem condExp_scornetNonlinearReg_one {S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hXm : Measurable X)
    (α β : ℝ) :
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    P[fun ω ↦ scornetNonlinearReg α β (X ω) |
        MeasurableSpace.comap (fun ω ↦ dropCoord 1 (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ scornetReducedPred 1 α β S (dropCoord 1 (X ω)) :=
  condExp_of_sub_eq_mul_gaussianResidual 1 hX hS hXm
    (memLp_two_scornetNonlinearReg_of_hasLaw hX hXm α β) (measurable_scornetReducedPred 1 α β S)
    (measurable_scornetCoeff 1 α ⟨2, fin2_ne_1 q⟩ ⟨0, fin0_ne_1 q⟩)
    (memLp_scornetCoeff 1 hX hXm α ⟨2, fin2_ne_1 q⟩ ⟨0, fin0_ne_1 q⟩) (scornetSub_one α β S)

private lemma totalSobolIndex_scornet_cov {Y : Ω → ℝ} {S : Matrix (Fin (q + 5)) (Fin (q + 5)) ℝ}
    (j : Fin (q + 5)) (hj2 : (2 : Fin (q + 5)) ≠ j) (Partner : {l : Fin (q + 5) // l ≠ j})
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hS2 : 0 < S 2 2)
    (hXm : Measurable X) (hYm : Measurable Y) (hYL2 : MemLp Y 2 P) (α β : ℝ)
    (hNoise : HasAdditiveNoise P X Y (scornetNonlinearReg α β))
    (hSub : ∀ x, scornetNonlinearReg α β x - scornetReducedPred j α β S (dropCoord j x) =
      (if 0 < dropCoord j x ⟨2, hj2⟩ then α * dropCoord j x Partner else 0) *
        (x j - gaussianCoordRegMean j 0 S (dropCoord j x))) :
    totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg α β) (scornetReducedPred j α β S) =
      α ^ 2 * (S Partner.1 Partner.1 / 2) * gaussianCoordCondVar j S := by
  rw [totalSobolIndex_of_sub_eq_mul_gaussianResidual j hX hS hXm hYm hYL2
    (measurable_scornetNonlinearReg α β) (memLp_two_scornetNonlinearReg_of_hasLaw hX hXm α β)
    hNoise (measurable_scornetReducedPred j α β S) (measurable_scornetCoeff j α ⟨2, hj2⟩ Partner)
    (memLp_scornetCoeff j hX hXm α ⟨2, hj2⟩ Partner) hSub]
  have hsq : (fun ω ↦ (if 0 < dropCoord j (X ω) ⟨2, hj2⟩ then
        α * dropCoord j (X ω) Partner else 0) ^ 2) =
      fun ω ↦ α ^ 2 * if 0 < X ω 2 then (X ω Partner.1) ^ 2 else 0 := by
    ext ω; rw [dropCoord_apply, dropCoord_apply]
    change (if 0 < X ω 2 then α * X ω Partner.1 else 0) ^ 2 =
      α ^ 2 * if 0 < X ω 2 then (X ω Partner.1) ^ 2 else 0
    by_cases h : 0 < X ω 2 <;> simp [h]; ring
  rw [hsq, integral_const_mul, integral_pos_halfspace_sq_eq_half_cov hX hS Partner.1 hS2]

/-- Exact Total Sobol Index at coordinate `0` under `arOneToeplitzCov (q + 5) ρ` (`|ρ| < 1`). -/
theorem totalSobolIndex_scornetNonlinearReg_zero {ρ : ℝ} (hρ : |ρ| < 1)
    (hX : HasLaw X (multivariateGaussian 0 (arOneToeplitzCov (q + 5) ρ)) P)
    (hXm : Measurable X) (α β : ℝ) :
    totalSobolIndex P X (fun ω ↦ scornetNonlinearReg α β (X ω)) 0 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg α β) (scornetReducedPred 0 α β (arOneToeplitzCov (q + 5) ρ)) =
      α ^ 2 * (1 - ρ ^ 2) / 2 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hPD := arOneToeplitzCov_posDef (q + 5) hρ
  rw [totalSobolIndex_scornet_cov (Y := fun ω ↦ scornetNonlinearReg α β (X ω)) 0 (fin2_ne_0 q)
    ⟨1, fin1_ne_0 q⟩ hX hPD.posSemidef (by simp) hXm ((measurable_scornetNonlinearReg α β).comp hXm)
    (memLp_two_scornetNonlinearReg_of_hasLaw hX hXm α β) α β
    (hasAdditiveNoise_self P (measurable_scornetNonlinearReg α β)) (scornetSub_zero α β _),
    arOneToeplitzCov_diag, gaussianCoordCondVar_zero_arOneToeplitzCov (q + 3) hρ]; ring
/-- Unit-scale (`α = 1`) specialization of `totalSobolIndex_scornetNonlinearReg_zero`. -/
theorem totalSobolIndex_scornetNonlinearReg_zero_unit {ρ : ℝ} (hρ : |ρ| < 1)
    (hX : HasLaw X (multivariateGaussian 0 (arOneToeplitzCov (q + 5) ρ)) P)
    (hXm : Measurable X) (β : ℝ) :
    totalSobolIndex P X (fun ω ↦ scornetNonlinearReg 1 β (X ω)) 0 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg 1 β) (scornetReducedPred 0 1 β (arOneToeplitzCov (q + 5) ρ)) =
      (1 - ρ ^ 2) / 2 := by
  rw [totalSobolIndex_scornetNonlinearReg_zero hρ hX hXm 1 β]; ring
/-- Exact Total Sobol Index at coordinate `1` under `arOneToeplitzCov (q + 5) ρ` (`|ρ| < 1`). -/
theorem totalSobolIndex_scornetNonlinearReg_one {ρ : ℝ} (hρ : |ρ| < 1)
    (hX : HasLaw X (multivariateGaussian 0 (arOneToeplitzCov (q + 5) ρ)) P)
    (hXm : Measurable X) (α β : ℝ) :
    totalSobolIndex P X (fun ω ↦ scornetNonlinearReg α β (X ω)) 1 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg α β) (scornetReducedPred 1 α β (arOneToeplitzCov (q + 5) ρ)) =
      (α ^ 2 / 2) * gaussianCoordCondVar 1 (arOneToeplitzCov (q + 5) ρ) ∧
    totalSobolIndex P X (fun ω ↦ scornetNonlinearReg α β (X ω)) 1 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg α β) (scornetReducedPred 1 α β (arOneToeplitzCov (q + 5) ρ)) =
      α ^ 2 * (1 - ρ ^ 2) / (2 * (1 + ρ ^ 2)) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hPD := arOneToeplitzCov_posDef (q + 5) hρ
  have h1 := totalSobolIndex_scornet_cov (Y := fun ω ↦ scornetNonlinearReg α β (X ω)) 1
    (fin2_ne_1 q) ⟨0, fin0_ne_1 q⟩ hX hPD.posSemidef (by simp) hXm
    ((measurable_scornetNonlinearReg α β).comp hXm)
    (memLp_two_scornetNonlinearReg_of_hasLaw hX hXm α β) α β
    (hasAdditiveNoise_self P (measurable_scornetNonlinearReg α β)) (scornetSub_one α β _)
  rw [arOneToeplitzCov_diag] at h1
  have hcv : gaussianCoordCondVar 1 (arOneToeplitzCov (q + 5) ρ) = (1 - ρ ^ 2) / (1 + ρ ^ 2) :=
    gaussianCoordCondVar_one_arOneToeplitzCov (q + 2) hρ
  refine ⟨by linarith, ?_⟩
  rw [h1, hcv]; have h1ρ2 : 1 + ρ ^ 2 ≠ 0 := by positivity
  field_simp [h1ρ2]

end ScornetMoments

/-- Concrete 5-dimensional AR(1) Toeplitz Gaussian counterexamples (`ρ = 1 / 2`, `|ρ| < 1`)
witnessing the omitted `α ^ 2` factor at coordinate `0` (`α = 2, β = 1`) and `ρ ^ 2 / 2` vs
`α ^ 2 / 2` at coordinate `1` (`α = 1, β = 2`). -/
theorem scornetNonlinearReg_errata_counterexamples :
    let ρ : ℝ := 1 / 2; let S := arOneToeplitzCov 5 ρ; let P := multivariateGaussian 0 S
    (|ρ| < 1 ∧ S.PosDef) ∧
    (totalSobolIndex P id (scornetNonlinearReg (q := 0) 2 1) 0 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg (q := 0) 2 1) (scornetReducedPred (q := 0) 0 2 1 S) = 3 / 2 ∧
      totalSobolIndex P id (scornetNonlinearReg (q := 0) 2 1) 0 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg (q := 0) 2 1) (scornetReducedPred (q := 0) 0 2 1 S) ≠
        (1 - ρ ^ 2) / 2) ∧
    (totalSobolIndex P id (scornetNonlinearReg (q := 0) 1 2) 1 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg (q := 0) 1 2) (scornetReducedPred (q := 0) 1 1 2 S) = 3 / 10 ∧
      totalSobolIndex P id (scornetNonlinearReg (q := 0) 1 2) 1 (fun a b ↦ (a - b) ^ 2)
        (scornetNonlinearReg (q := 0) 1 2) (scornetReducedPred (q := 0) 1 1 2 S) ≠
        (ρ ^ 2 / 2) * gaussianCoordCondVar 1 S) := by
  intro ρ S P; have hρ : |ρ| < 1 := by norm_num [ρ]
  have hId : HasLaw (id : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)) P P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h0' : totalSobolIndex P id (scornetNonlinearReg (q := 0) 2 1) 0 (fun a b ↦ (a - b) ^ 2)
      (scornetNonlinearReg (q := 0) 2 1) (scornetReducedPred (q := 0) 0 2 1 S) = 3 / 2 := by
    simpa [S, P, ρ] using (totalSobolIndex_scornetNonlinearReg_zero (q := 0) hρ hId
      measurable_id 2 1).trans (by norm_num [ρ])
  have h1' : totalSobolIndex P id (scornetNonlinearReg (q := 0) 1 2) 1 (fun a b ↦ (a - b) ^ 2)
      (scornetNonlinearReg (q := 0) 1 2) (scornetReducedPred (q := 0) 1 1 2 S) = 3 / 10 := by
    simpa [S, P, ρ] using (totalSobolIndex_scornetNonlinearReg_one (q := 0) hρ hId
      measurable_id 1 2).2.trans (by norm_num [ρ])
  have hcv1 : gaussianCoordCondVar 1 S = 3 / 5 := by
    have h := gaussianCoordCondVar_one_arOneToeplitzCov 2 hρ; norm_num [ρ] at h; exact h
  exact ⟨⟨hρ, arOneToeplitzCov_posDef 5 hρ⟩, ⟨h0', by rw [h0']; norm_num [ρ]⟩,
    ⟨h1', by rw [h1', hcv1]; norm_num [ρ]⟩⟩

end ScornetNonlinear

end Papers.arxiv_2501_17520

end
