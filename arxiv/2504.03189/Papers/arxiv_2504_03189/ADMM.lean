module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohith Reddy Mada, Rajasekhar Anguluri,
   "Structure Learning via ADMM in Networks obeying Conservation Laws", arXiv:2504.03189,
   https://arxiv.org/abs/2504.03189. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2504_03189.Defs
public import TauCeti.Analysis.Matrix.GeometricMean

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.Sqrt

/-!
# ADMM Algorithm, NARE Newton–Sylvester Step, and ICE Comparison

Formalization of Section 3 (`sec: main results`, `sec: newton`, `rem: ADMM comparision`) and the
ADMM stopping criteria in Section 4 (`sec: simulations`, lines 761–763) of Rohith Reddy Mada and
Rajasekhar Anguluri, *Structure Learning via ADMM in Networks obeying Conservation Laws*
(`arXiv:2504.03189`; `main.tex`).

## Main declarations

- `frobInner`, `frobNormSq`, `augLagrangian`, `augLagrangian_diag_eq_regMleObjective`: Frobenius
  inner product $\langle A, B\rangle = \mathrm{Tr}(A B^\top)$, squared Frobenius norm, augmented
  Lagrangian $\mathcal{L}(L, Z, \Lambda)$, and equality with $J_\lambda(L)$ on $L = Z$
  (`eq: aug lagrangian`, lines 488–517).
- `offDiagSoftThresholdMatrix`, `admmDualZUpdate`, `admmDualZUpdate_isSymm`,
  `admmDualZUpdate_isMinOn_univ`, `admmDualZUpdate_unique_minimizer`: off-diagonal
  soft-thresholding dual update and its unique global variational optimality (`eq: dual step`).
- `primalGradResidual`, `primal_quadratic_matrix_eq_iff`, `primal_nare_of_eye_and_commute`,
  `unregNegLogLik_whitened`: primal stationarity, quadratic matrix equation (`eq: MQE`),
  whitening via $\Theta_x^{1/2}$, and non-symmetric algebraic Riccati equation (`eq: NARE`).
- `nareResidual`, `nareFrechetDeriv`, `nareResidual_add_eq`, `nareResidual_newton_step_eq`: NARE
  operator, Fréchet derivative, Newton–Sylvester linearization (`eq: Sylvester`), and quadratic
  remainder (`sec: newton`, lines 568–583).
- `AdmmState`, `admmStep`, `primalResidual`, `dualResidual`, `admm_fixed_point_feasible`,
  `icePrimalClosedForm`, `icePrimalClosedForm_posDef`, `icePrimalClosedForm_spec`: Algorithm 1
  ADMM step, stopping residuals, fixed-point feasibility, and closed-form positive definite ICE
  primal update (`alg: ADMM recipe`, `rem: ADMM comparision`, `eq: naive MQE`).

## Source correspondence & errata

`main.tex`: lines 488–593 and 761–763. None in the statements
formalized here; see `README.md#formalization-notes` for typographical discrepancies in
`eq: MQE` (line 536), `eq: Sylvester` (line 579), and `eq: naive MQE` (line 587).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2504_03189

/-! ### 1. Augmented Lagrangian and Constrained Reformulation -/

section AugmentedLagrangian

/-- Frobenius inner product $\langle A, B \rangle = \mathrm{Tr}(A B^\top)$ on real square
matrices (`sec: main results`, line 499). -/
def frobInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : ℝ := (A * Bᵀ).trace

lemma frobInner_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = (A * Bᵀ).trace := by rfl

/-- Entrywise double-sum formula for `frobInner`. -/
theorem frobInner_eq_sum {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = ∑ i : n, ∑ j : n, A i j * B i j := by
  simp [frobInner_def, Matrix.trace, Matrix.mul_apply]

/-- Symmetry of the Frobenius inner product: $\langle A, B \rangle = \langle B, A \rangle$. -/
theorem frobInner_symm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_def, frobInner_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- Squared Frobenius norm $\|A\|_F^2 = \langle A, A \rangle = \mathrm{Tr}(A A^\top)$
(`sec: main results`, line 497). -/
def frobNormSq {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ := frobInner A A

lemma frobNormSq_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNormSq A = frobInner A A := by rfl

/-- Entrywise sum-of-squares formula $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
theorem frobNormSq_eq_sum_sq {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNormSq A = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
  rw [frobNormSq_def, frobInner_eq_sum]; simp only [sq]

/-- `frobNormSq A` is always nonnegative. -/
theorem frobNormSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobNormSq A = 0` iff `A = 0`. -/
theorem frobNormSq_eq_zero_iff {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j))

/-- Augmented Lagrangian $\mathcal{L}(L, Z, \Lambda) = f(L) + \lambda \|Z\|_{1,\mathrm{off}} +
\langle \Lambda, L - Z \rangle + \frac{\rho}{2} \|L - Z\|_F^2$ (`sec: main results`, line 497). -/
def augLagrangian {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (lam ρ : ℝ) (L Z Λ : Matrix n n ℝ) : ℝ :=
  unregNegLogLik S Θx L + lam * offDiagL1Norm Z + frobInner Λ (L - Z) +
    (ρ / 2) * frobNormSq (L - Z)

lemma augLagrangian_def {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (lam ρ : ℝ) (L Z Λ : Matrix n n ℝ) :
    augLagrangian S Θx lam ρ L Z Λ =
      unregNegLogLik S Θx L + lam * offDiagL1Norm Z + frobInner Λ (L - Z) +
        (ρ / 2) * frobNormSq (L - Z) := by rfl

/-- On the consensus constraint $L = Z$, the augmented Lagrangian equals the regularized MLE
objective $J_\lambda(L)$ (`sec: main results`, lines 491–498). -/
theorem augLagrangian_diag_eq_regMleObjective {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (lam ρ : ℝ) (L Λ : Matrix n n ℝ) :
    augLagrangian S Θx lam ρ L L Λ = regMleObjective S Θx lam L := by
  simp [augLagrangian_def, regMleObjective_def, frobNormSq_def, frobInner_def]

end AugmentedLagrangian

/-! ### 2. Dual $Z$-Update via Off-Diagonal Soft-Thresholding -/

section DualStep

/-- Off-diagonal matrix soft-thresholding operator: leaves diagonal entries untouched and applies
`Real.softThreshold lam` to all off-diagonal entries (`eq: dual step`, lines 521–526). -/
def offDiagSoftThresholdMatrix {n : Type*} [DecidableEq n]
    (lam : ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then M i j else Real.softThreshold lam (M i j)

lemma offDiagSoftThresholdMatrix_def {n : Type*} [DecidableEq n]
    (lam : ℝ) (M : Matrix n n ℝ) :
    offDiagSoftThresholdMatrix lam M =
      Matrix.of fun i j ↦ if i = j then M i j else Real.softThreshold lam (M i j) := by rfl

@[simp]
lemma offDiagSoftThresholdMatrix_apply_same {n : Type*} [DecidableEq n]
    (lam : ℝ) (M : Matrix n n ℝ) (i : n) :
    offDiagSoftThresholdMatrix lam M i i = M i i := by simp [offDiagSoftThresholdMatrix_def]

@[simp]
lemma offDiagSoftThresholdMatrix_apply_of_ne {n : Type*} [DecidableEq n]
    (lam : ℝ) (M : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    offDiagSoftThresholdMatrix lam M i j = Real.softThreshold lam (M i j) := by
  simp [offDiagSoftThresholdMatrix_def, hij]

/-- ADMM dual $Z$-update $Z^{k+1} = \rho^{-1} \mathrm{soft}(\rho L^{k+1} + \Lambda^k, \lambda)$
with soft thresholding applied only off the diagonal (`eq: dual step`, line 521). -/
def admmDualZUpdate {n : Type*} [DecidableEq n]
    (lam ρ : ℝ) (L Λ : Matrix n n ℝ) : Matrix n n ℝ :=
  ρ⁻¹ • offDiagSoftThresholdMatrix lam (ρ • L + Λ)

lemma admmDualZUpdate_def {n : Type*} [DecidableEq n]
    (lam ρ : ℝ) (L Λ : Matrix n n ℝ) :
    admmDualZUpdate lam ρ L Λ = ρ⁻¹ • offDiagSoftThresholdMatrix lam (ρ • L + Λ) := by rfl

@[simp]
lemma admmDualZUpdate_apply_same {n : Type*} [DecidableEq n]
    (lam ρ : ℝ) (L Λ : Matrix n n ℝ) (i : n) :
    admmDualZUpdate lam ρ L Λ i i = ρ⁻¹ * (ρ * L i i + Λ i i) := by simp [admmDualZUpdate_def]

@[simp]
lemma admmDualZUpdate_apply_of_ne {n : Type*} [DecidableEq n]
    (lam ρ : ℝ) (L Λ : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    admmDualZUpdate lam ρ L Λ i j = ρ⁻¹ * Real.softThreshold lam (ρ * L i j + Λ i j) := by
  simp [admmDualZUpdate_def, hij]

/-- `admmDualZUpdate lam ρ L Λ` preserves symmetry whenever `L` and `Λ` are symmetric. -/
theorem admmDualZUpdate_isSymm {n : Type*} [DecidableEq n]
    (lam ρ : ℝ) {L Λ : Matrix n n ℝ} (hL : L.IsSymm) (hΛ : Λ.IsSymm) :
    (admmDualZUpdate lam ρ L Λ).IsSymm := by
  ext i j
  rw [transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [admmDualZUpdate_apply_of_ne lam ρ L Λ (Ne.symm hij),
      admmDualZUpdate_apply_of_ne lam ρ L Λ hij]
    have hLij : L j i = L i j := by simpa [transpose_apply] using congrFun (congrFun hL.eq i) j
    have hΛij : Λ j i = Λ i j := by simpa [transpose_apply] using congrFun (congrFun hΛ.eq i) j
    rw [hLij, hΛij]

private lemma inv_mul_softThreshold_eq {lam ρ x : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ * Real.softThreshold lam x = Real.softThreshold (lam / ρ) (ρ⁻¹ * x) := by
  have hinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  rw [Real.softThreshold_def, Real.softThreshold_def, mul_sub,
    mul_max_of_nonneg _ _ hinv, mul_max_of_nonneg _ _ hinv, mul_zero]
  congr 2 <;> field_simp [hρ.ne']

private lemma complete_square_entry {ρ l m z : ℝ} (hρ : ρ ≠ 0) :
    m * (l - z) + (ρ / 2) * (l - z) ^ 2 =
      ρ * ((1 / 2) * (ρ⁻¹ * (ρ * l + m) - z) ^ 2) -
        (ρ / 2) * (ρ⁻¹ * (ρ * l + m)) ^ 2 + m * l + (ρ / 2) * l ^ 2 := by
  field_simp [hρ]; ring

private lemma dualObj_eq_sum_entries {n : Type*} [Fintype n] [DecidableEq n]
    (lam ρ : ℝ) (L Λ M : Matrix n n ℝ) :
    lam * offDiagL1Norm M + frobInner Λ (L - M) + (ρ / 2) * frobNormSq (L - M) =
      ∑ i : n, ∑ j : n,
        ((if i = j then 0 else lam * |M i j|) +
          Λ i j * (L i j - M i j) + (ρ / 2) * (L i j - M i j) ^ 2) := by
  rw [offDiagL1Norm_def, frobInner_eq_sum, frobNormSq_eq_sum_sq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag_split : (∑ j ∈ Finset.univ.erase i, |M i j|) =
      ∑ j : n, if i = j then 0 else |M i j| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h.symm)).symm
  rw [hdiag_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

private lemma admmDualZUpdate_entry_gap {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    (l m z : ℝ) (isDiag : Bool) :
    let u := ρ⁻¹ * (ρ * l + m)
    let zStar := if isDiag then u else ρ⁻¹ * Real.softThreshold lam (ρ * l + m)
    ((if isDiag then 0 else lam * |zStar|) + m * (l - zStar) + (ρ / 2) * (l - zStar) ^ 2) +
        (ρ / 2) * (z - zStar) ^ 2 ≤
      (if isDiag then 0 else lam * |z|) + m * (l - z) + (ρ / 2) * (l - z) ^ 2 := by
  intro u zStar
  have hsq_star := complete_square_entry (ρ := ρ) (l := l) (m := m) (z := zStar) hρ.ne'
  have hsq_z := complete_square_entry (ρ := ρ) (l := l) (m := m) (z := z) hρ.ne'
  cases isDiag
  · simp only [Bool.false_eq_true, ite_false]
    have hzstar : zStar = Real.softThreshold (lam / ρ) u := inv_mul_softThreshold_eq hρ
    have hgap := Real.proximal_gap_softThreshold (div_nonneg hlam hρ.le) u z
    rw [← hzstar] at hgap
    have hgap_scaled := mul_le_mul_of_nonneg_left hgap hρ.le
    have hlam1 : ρ * ((lam / ρ) * |zStar|) = lam * |zStar| := by field_simp [hρ.ne']
    have hlam2 : ρ * ((lam / ρ) * |z|) = lam * |z| := by field_simp [hρ.ne']
    have hquad : ρ * ((1 / 2) * (z - zStar) ^ 2) = (ρ / 2) * (z - zStar) ^ 2 := by ring
    linarith
  · simp only [ite_true, zero_add]
    have hzstar : zStar = u := rfl
    have hquad : (ρ / 2) * (z - zStar) ^ 2 = ρ * ((1 / 2) * (u - z) ^ 2) := by rw [hzstar]; ring
    have hzero : ρ * ((1 / 2) * (u - zStar) ^ 2) = 0 := by rw [hzstar, sub_self]; ring
    linarith

private lemma admmDualZUpdate_strong_convex_gap {n : Type*} [Fintype n] [DecidableEq n]
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (L Λ Z : Matrix n n ℝ) :
    (lam * offDiagL1Norm (admmDualZUpdate lam ρ L Λ) +
        frobInner Λ (L - admmDualZUpdate lam ρ L Λ) +
        (ρ / 2) * frobNormSq (L - admmDualZUpdate lam ρ L Λ)) +
        (ρ / 2) * frobNormSq (Z - admmDualZUpdate lam ρ L Λ) ≤
      lam * offDiagL1Norm Z + frobInner Λ (L - Z) + (ρ / 2) * frobNormSq (L - Z) := by
  rw [dualObj_eq_sum_entries lam ρ L Λ (admmDualZUpdate lam ρ L Λ),
    dualObj_eq_sum_entries lam ρ L Λ Z, frobNormSq_eq_sum_sq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    simpa [admmDualZUpdate_apply_same] using
      admmDualZUpdate_entry_gap hlam hρ (L i i) (Λ i i) (Z i i) true
  · simpa [hij, admmDualZUpdate_apply_of_ne lam ρ L Λ hij] using
      admmDualZUpdate_entry_gap hlam hρ (L i j) (Λ i j) (Z i j) false

/-- Global variational optimality of `admmDualZUpdate` on `Set.univ` for the dual subproblem
(`eq: dual step`, lines 513, 521). -/
theorem admmDualZUpdate_isMinOn_univ {n : Type*} [Fintype n] [DecidableEq n]
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (L Λ : Matrix n n ℝ) :
    IsMinOn
      (fun Z : Matrix n n ℝ ↦
        lam * offDiagL1Norm Z + frobInner Λ (L - Z) + (ρ / 2) * frobNormSq (L - Z))
      Set.univ (admmDualZUpdate lam ρ L Λ) := by
  rw [isMinOn_univ_iff]
  intro Z
  have hgap := admmDualZUpdate_strong_convex_gap hlam hρ L Λ Z
  have hnonneg : 0 ≤ (ρ / 2) * frobNormSq (Z - admmDualZUpdate lam ρ L Λ) :=
    mul_nonneg (by positivity) (frobNormSq_nonneg _)
  linarith

/-- Unique global minimizer characterization of `admmDualZUpdate` for the dual subproblem when
$0 \le \lambda$ and $0 < \rho$ (`eq: dual step`, lines 513, 521). -/
theorem admmDualZUpdate_unique_minimizer {n : Type*} [Fintype n] [DecidableEq n]
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (L Λ Z : Matrix n n ℝ) :
    (∀ Z' : Matrix n n ℝ,
        lam * offDiagL1Norm Z + frobInner Λ (L - Z) + (ρ / 2) * frobNormSq (L - Z) ≤
          lam * offDiagL1Norm Z' + frobInner Λ (L - Z') + (ρ / 2) * frobNormSq (L - Z')) ↔
      Z = admmDualZUpdate lam ρ L Λ := by
  refine ⟨fun hmin ↦ ?_, fun h Z' ↦ ?_⟩
  · have hle := hmin (admmDualZUpdate lam ρ L Λ)
    have hgap := admmDualZUpdate_strong_convex_gap hlam hρ L Λ Z
    have hpen_eq : (ρ / 2) * frobNormSq (Z - admmDualZUpdate lam ρ L Λ) = 0 :=
      le_antisymm (by linarith) (mul_nonneg (by positivity) (frobNormSq_nonneg _))
    have hnorm0 : frobNormSq (Z - admmDualZUpdate lam ρ L Λ) = 0 :=
      (mul_eq_zero.mp hpen_eq).resolve_left (by positivity)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hnorm0)
  · subst h; exact isMinOn_univ_iff.mp (admmDualZUpdate_isMinOn_univ hlam hρ L Λ) Z'

/-- `admmDualZUpdate lam ρ L Λ` minimizes `augLagrangian S Θx lam ρ L · Λ` over all
`Z : Matrix n n ℝ` (`eq: aug lagrangian`, line 513). -/
theorem augLagrangian_admmDualZUpdate_isMinOn_univ {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (L Λ : Matrix n n ℝ) :
    IsMinOn (fun Z : Matrix n n ℝ ↦ augLagrangian S Θx lam ρ L Z Λ)
      Set.univ (admmDualZUpdate lam ρ L Λ) := by
  rw [isMinOn_univ_iff]
  intro Z
  have hmin := isMinOn_univ_iff.mp (admmDualZUpdate_isMinOn_univ hlam hρ L Λ) Z
  simp only [augLagrangian_def]; linarith

end DualStep

/-! ### 3. Primal Gradient, Quadratic Matrix Equation, Whitening, and NARE -/

section PrimalAndNare

/-- Primal gradient residual $\nabla_L \mathcal{L}(L, Z, \Lambda) = \Theta_x L S + S L \Theta_x -
2 L^{-1} + \Lambda + \rho(L - Z)$ (`sec: main results`, lines 530–531). -/
def primalGradResidual {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (ρ : ℝ) (Z Λ L : Matrix n n ℝ) : Matrix n n ℝ :=
  Θx * L * S + S * L * Θx - (2 : ℝ) • L⁻¹ + Λ + ρ • (L - Z)

lemma primalGradResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (ρ : ℝ) (Z Λ L : Matrix n n ℝ) :
    primalGradResidual S Θx ρ Z Λ L =
      Θx * L * S + S * L * Θx - (2 : ℝ) • L⁻¹ + Λ + ρ • (L - Z) := by rfl

/-- Equivalence between the primal first-order stationarity condition and the quadratic matrix
equation obtained by pre-multiplying by $\Theta_x^{-1}$ and post-multiplying by $L$
(`eq: MQE`, lines 532–536). -/
theorem primal_quadratic_matrix_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) {Θx L : Matrix n n ℝ} (hL : L.PosDef) (hΘx : Θx.PosDef)
    (ρ : ℝ) (Z Λ : Matrix n n ℝ) :
    primalGradResidual S Θx ρ Z Λ L = 0 ↔
      L * S * L + Θx⁻¹ * S * L * Θx * L + ρ • (Θx⁻¹ * L ^ 2) +
        Θx⁻¹ * (Λ - ρ • Z) * L - (2 : ℝ) • Θx⁻¹ = 0 := by
  let _ : Invertible L := hL.isUnit.invertible
  let _ : Invertible Θx := hΘx.isUnit.invertible
  have halg :
      Θx⁻¹ * primalGradResidual S Θx ρ Z Λ L * L =
        L * S * L + Θx⁻¹ * S * L * Θx * L + ρ • (Θx⁻¹ * L ^ 2) +
          Θx⁻¹ * (Λ - ρ • Z) * L - (2 : ℝ) • Θx⁻¹ := by
    rw [primalGradResidual_def, sq]
    have hLcancel : Θx⁻¹ * L⁻¹ * L = Θx⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul, hLcancel, smul_sub]
    abel
  refine ⟨fun h0 ↦ by rw [← halg, h0, Matrix.mul_zero, Matrix.zero_mul], fun hmqe ↦ ?_⟩
  rw [← halg] at hmqe
  calc
    primalGradResidual S Θx ρ Z Λ L
        = Θx * (Θx⁻¹ * primalGradResidual S Θx ρ Z Λ L * L) * L⁻¹ := by
            simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
            simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = Θx * 0 * L⁻¹ := by rw [hmqe]
    _ = 0 := by simp

/-- Reduction of the primal optimality condition to the non-symmetric algebraic Riccati
equation (NARE) when $\Theta_x = I$ and $S L = L S$ (`eq: NARE`, lines 538–541). -/
theorem primal_nare_of_eye_and_commute {n : Type*} [Fintype n] [DecidableEq n]
    {S L : Matrix n n ℝ} (hL : L.PosDef) (hcomm : S * L = L * S)
    (ρ : ℝ) (Z Λ : Matrix n n ℝ) :
    primalGradResidual S 1 ρ Z Λ L = 0 ↔
      L * ((2 : ℝ) • S + ρ • 1) * L + (Λ - ρ • Z) * L - (2 : ℝ) • 1 = 0 := by
  rw [primal_quadratic_matrix_eq_iff S hL (PosDef.one (n := n) (R := ℝ)) ρ Z Λ]
  have hrewrite :
      L * S * L + (1 : Matrix n n ℝ)⁻¹ * S * L * 1 * L +
          ρ • ((1 : Matrix n n ℝ)⁻¹ * L ^ 2) +
          (1 : Matrix n n ℝ)⁻¹ * (Λ - ρ • Z) * L - (2 : ℝ) • (1 : Matrix n n ℝ)⁻¹ =
        L * ((2 : ℝ) • S + ρ • 1) * L + (Λ - ρ • Z) * L - (2 : ℝ) • 1 := by
    rw [inv_one, sq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
    rw [hcomm, two_smul (ℝ) (L * S * L)]
  rw [hrewrite]

/-- Whitening transformation via $W = \Theta_x^{1/2}$: preserves positive definiteness of $L_w =
W L W$ and $S_w = W^{-1} S W^{-1}$ and shifts the unregularized negative log-likelihood by the
constant $2 \log \det \Theta_x$ (`sec: main results`, line 538). -/
theorem unregNegLogLik_whitened {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) {Θx L : Matrix n n ℝ} (hΘx : Θx.PosDef) (hL : L.PosDef) :
    let W := CFC.sqrt Θx
    let Lw := W * L * W
    let Sw := W⁻¹ * S * W⁻¹
    Lw.PosDef ∧ (S.PosDef → Sw.PosDef) ∧
      unregNegLogLik S Θx L = unregNegLogLik Sw 1 Lw + 2 * Real.log Θx.det := by
  intro W Lw Sw
  have hWunit : IsUnit W := hΘx.isStrictlyPositive.isUnit_cfcSqrt Θx
  let _ : Invertible W := hWunit.invertible
  have hWW : W * W = Θx := CFC.sqrt_mul_sqrt_self Θx hΘx.posSemidef.nonneg
  have hW_herm : Wᴴ = W :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Θx)).isHermitian.eq
  have hLw_pd : Lw.PosDef := by
    have h := hL.conjTranspose_mul_mul_same (B := W) (Matrix.mulVec_injective_of_isUnit hWunit)
    rwa [hW_herm] at h
  have hSw_pd : S.PosDef → Sw.PosDef := fun hS ↦ by
    have hWinv_unit : IsUnit W⁻¹ := Matrix.isUnit_nonsing_inv_iff.2 hWunit
    have hWinv_herm : (W⁻¹)ᴴ = W⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hW_herm]
    have h := hS.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit hWinv_unit)
    rwa [hWinv_herm] at h
  refine ⟨hLw_pd, hSw_pd, ?_⟩
  have htrace : (Sw * Lw * 1 * Lw).trace = (S * L * Θx * L).trace := by
    have hprod : Sw * Lw * 1 * Lw = W⁻¹ * (S * L * Θx * L) * W := by
      simp only [Sw, Lw, Matrix.mul_one]
      calc
        (W⁻¹ * S * W⁻¹) * (W * L * W) * (W * L * W)
            = W⁻¹ * (S * (W⁻¹ * W) * L * (W * W) * L) * W := by simp only [Matrix.mul_assoc]
        _ = W⁻¹ * (S * L * Θx * L) * W := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, hWW]
    rw [hprod, Matrix.trace_mul_cycle, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hdet : Lw.det = Θx.det * L.det := by
    simp only [Lw, Matrix.det_mul]; rw [← hWW, Matrix.det_mul]; ring
  rw [unregNegLogLik_def, unregNegLogLik_def, htrace, hdet,
    Real.log_mul hΘx.det_pos.ne' hL.det_pos.ne']
  ring

end PrimalAndNare

/-! ### 4. Newton–Sylvester Solver for the NARE -/

section NewtonSylvester

/-- Non-symmetric algebraic Riccati operator
$F(L) = L (2 S + \rho I) L + (\Lambda - \rho Z) L - 2 I$ (`sec: newton`, line 576). -/
def nareResidual {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L : Matrix n n ℝ) : Matrix n n ℝ :=
  L * ((2 : ℝ) • S + ρ • 1) * L + (Λ - ρ • Z) * L - (2 : ℝ) • 1

lemma nareResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L : Matrix n n ℝ) :
    nareResidual S ρ Z Λ L =
      L * ((2 : ℝ) • S + ρ • 1) * L + (Λ - ρ • Z) * L - (2 : ℝ) • 1 := by rfl

/-- Fréchet derivative $F'(L)[H] = ((\Lambda - \rho Z) + L (2 S + \rho I)) H +
H ((2 S + \rho I) L)$ of the NARE operator (`sec: newton`, `eq: Sylvester`, lines 573–580). -/
def nareFrechetDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L H : Matrix n n ℝ) : Matrix n n ℝ :=
  ((Λ - ρ • Z) + L * ((2 : ℝ) • S + ρ • 1)) * H + H * (((2 : ℝ) • S + ρ • 1) * L)

lemma nareFrechetDeriv_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L H : Matrix n n ℝ) :
    nareFrechetDeriv S ρ Z Λ L H =
      ((Λ - ρ • Z) + L * ((2 : ℝ) • S + ρ • 1)) * H +
        H * (((2 : ℝ) • S + ρ • 1) * L) := by rfl

/-- Exact second-order expansion $F(L + H) = F(L) + F'(L)[H] + H (2 S + \rho I) H$ of the NARE
residual (`sec: newton`, lines 574–580). -/
theorem nareResidual_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L H : Matrix n n ℝ) :
    nareResidual S ρ Z Λ (L + H) =
      nareResidual S ρ Z Λ L + nareFrechetDeriv S ρ Z Λ L H +
        H * ((2 : ℝ) • S + ρ • 1) * H := by
  rw [nareResidual_def, nareResidual_def, nareFrechetDeriv_def]
  set Stilde := (2 : ℝ) • S + ρ • (1 : Matrix n n ℝ)
  set A := Λ - ρ • Z
  noncomm_ring

/-- When the increment $H$ satisfies the Newton–Sylvester equation $F'(L)[H] = -F(L)$, the
updated residual reduces purely to the quadratic remainder $H (2 S + \rho I) H$
(`sec: newton`, lines 574–580). -/
theorem nareResidual_newton_step_eq {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (ρ : ℝ) (Z Λ L H : Matrix n n ℝ)
    (hH : nareFrechetDeriv S ρ Z Λ L H = -nareResidual S ρ Z Λ L) :
    nareResidual S ρ Z Λ (L + H) = H * ((2 : ℝ) • S + ρ • 1) * H := by
  rw [nareResidual_add_eq, hH, add_neg_cancel, zero_add]

end NewtonSylvester

/-! ### 5. Algorithm 1 ADMM Step, Stopping Residuals, and ICE Comparison -/

section AlgorithmAndIceComparison

/-- State tuple $(L^k, Z^k, \Lambda^k)$ of Algorithm 1 (`alg: ADMM recipe`, lines 546–557). -/
@[ext]
structure AdmmState (p : ℕ) where
  /-- Primal matrix iterate $L^k$. -/
  L : Matrix (Fin p) (Fin p) ℝ
  /-- Consensus dual-split matrix iterate $Z^k$. -/
  Z : Matrix (Fin p) (Fin p) ℝ
  /-- Scaled Lagrange multiplier iterate $\Lambda^k$. -/
  Λ : Matrix (Fin p) (Fin p) ℝ

/-- One iteration of Algorithm 1 given the primal update $L^{k+1}$: updates $Z^{k+1}$ via
`admmDualZUpdate` and $\Lambda^{k+1} = \Lambda^k + \rho(L^{k+1} - Z^{k+1})$
(`alg: ADMM recipe`, lines 552–555). -/
def admmStep {p : ℕ} (lam ρ : ℝ) (LNext : Matrix (Fin p) (Fin p) ℝ)
    (st : AdmmState p) : AdmmState p where
  L := LNext
  Z := admmDualZUpdate lam ρ LNext st.Λ
  Λ := st.Λ + ρ • (LNext - admmDualZUpdate lam ρ LNext st.Λ)

lemma admmStep_def {p : ℕ} (lam ρ : ℝ) (LNext : Matrix (Fin p) (Fin p) ℝ) (st : AdmmState p) :
    admmStep lam ρ LNext st =
      { L := LNext, Z := admmDualZUpdate lam ρ LNext st.Λ,
        Λ := st.Λ + ρ • (LNext - admmDualZUpdate lam ρ LNext st.Λ) } := by rfl

@[simp]
lemma admmStep_L {p : ℕ} (lam ρ : ℝ) (LNext : Matrix (Fin p) (Fin p) ℝ) (st : AdmmState p) :
    (admmStep lam ρ LNext st).L = LNext := by rfl

@[simp]
lemma admmStep_Z {p : ℕ} (lam ρ : ℝ) (LNext : Matrix (Fin p) (Fin p) ℝ) (st : AdmmState p) :
    (admmStep lam ρ LNext st).Z = admmDualZUpdate lam ρ LNext st.Λ := by rfl

@[simp]
lemma admmStep_Λ {p : ℕ} (lam ρ : ℝ) (LNext : Matrix (Fin p) (Fin p) ℝ) (st : AdmmState p) :
    (admmStep lam ρ LNext st).Λ =
      st.Λ + ρ • (LNext - admmDualZUpdate lam ρ LNext st.Λ) := by rfl

/-- Primal residual $r^k = \|L^k - Z^k\|_F$ (`sec: simulations`, line 762). -/
def primalResidual {n : Type*} [Fintype n] (L Z : Matrix n n ℝ) : ℝ :=
  Real.sqrt (frobNormSq (L - Z))

lemma primalResidual_def {n : Type*} [Fintype n] (L Z : Matrix n n ℝ) :
    primalResidual L Z = Real.sqrt (frobNormSq (L - Z)) := by rfl

/-- `primalResidual L Z` is always nonnegative. -/
theorem primalResidual_nonneg {n : Type*} [Fintype n] (L Z : Matrix n n ℝ) :
    0 ≤ primalResidual L Z := by rw [primalResidual_def]; exact Real.sqrt_nonneg _

/-- `primalResidual L Z = 0` iff `L = Z`. -/
theorem primalResidual_eq_zero_iff {n : Type*} [Fintype n] (L Z : Matrix n n ℝ) :
    primalResidual L Z = 0 ↔ L = Z := by
  rw [primalResidual_def, Real.sqrt_eq_zero (frobNormSq_nonneg _), frobNormSq_eq_zero_iff,
    sub_eq_zero]

/-- Dual residual $s^k = \|\rho (Z^k - Z^{k-1})\|_F$ (`sec: simulations`, line 762). -/
def dualResidual {n : Type*} [Fintype n] (ρ : ℝ) (ZNext Z : Matrix n n ℝ) : ℝ :=
  Real.sqrt (frobNormSq (ρ • (ZNext - Z)))

lemma dualResidual_def {n : Type*} [Fintype n] (ρ : ℝ) (ZNext Z : Matrix n n ℝ) :
    dualResidual ρ ZNext Z = Real.sqrt (frobNormSq (ρ • (ZNext - Z))) := by rfl

/-- `dualResidual ρ ZNext Z` is always nonnegative. -/
theorem dualResidual_nonneg {n : Type*} [Fintype n] (ρ : ℝ) (ZNext Z : Matrix n n ℝ) :
    0 ≤ dualResidual ρ ZNext Z := by rw [dualResidual_def]; exact Real.sqrt_nonneg _

/-- Fixed-point feasibility of the dual multiplier update: whenever $\rho \ne 0$ and
$\Lambda + \rho (L - Z) = \Lambda$, the consensus constraint $L = Z$ holds
(`alg: ADMM recipe`, line 554). -/
theorem admm_fixed_point_feasible {n : Type*}
    {ρ : ℝ} (hρ : ρ ≠ 0) {L Z Λ : Matrix n n ℝ}
    (hΛ : Λ + ρ • (L - Z) = Λ) : L = Z := by
  have hsmul : ρ • (L - Z) = 0 := by
    calc
      ρ • (L - Z) = -Λ + (Λ + ρ • (L - Z)) := (neg_add_cancel_left _ _).symm
      _ = -Λ + Λ := by rw [hΛ]
      _ = 0 := neg_add_cancel _
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hρ)

/-- Any fixed point of `admmStep` with $\rho \ne 0$ satisfies $L = Z$ and has zero primal and
dual residuals (`alg: ADMM recipe`, lines 552–555, 762). -/
theorem admmStep_fixed_point_feasible {p : ℕ} {lam ρ : ℝ} (hρ : ρ ≠ 0)
    {LNext : Matrix (Fin p) (Fin p) ℝ} {st : AdmmState p}
    (hfix : admmStep lam ρ LNext st = st) :
    st.L = st.Z ∧ primalResidual st.L st.Z = 0 ∧
      dualResidual ρ (admmStep lam ρ LNext st).Z st.Z = 0 := by
  have hL : LNext = st.L := by simpa [admmStep_L] using congrArg AdmmState.L hfix
  have hZ : admmDualZUpdate lam ρ LNext st.Λ = st.Z := by
    simpa [admmStep_Z] using congrArg AdmmState.Z hfix
  have hΛ : st.Λ + ρ • (LNext - admmDualZUpdate lam ρ LNext st.Λ) = st.Λ := by
    simpa [admmStep_Λ] using congrArg AdmmState.Λ hfix
  rw [hZ, hL] at hΛ
  have hLZ : st.L = st.Z := admm_fixed_point_feasible hρ hΛ
  refine ⟨hLZ, (primalResidual_eq_zero_iff st.L st.Z).mpr hLZ, ?_⟩
  rw [admmStep_Z, hZ, dualResidual_def, sub_self, smul_zero,
    (frobNormSq_eq_zero_iff _).mpr rfl, Real.sqrt_zero]

/-- Closed-form positive definite solution
$\Theta = (2\rho)^{-1} (-M + (M^2 + 8\rho I)^{1/2})$ to the symmetric quadratic matrix equation
$\rho \Theta^2 + M \Theta = 2 I$ arising in ADMM for standard inverse covariance estimation
(`rem: ADMM comparision`, `eq: naive MQE`, lines 586–589). -/
def icePrimalClosedForm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 * ρ)⁻¹ • (-M + CFC.sqrt (M ^ 2 + (8 * ρ) • 1))

lemma icePrimalClosedForm_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : ℝ) (M : Matrix n n ℝ) :
    icePrimalClosedForm ρ M = (2 * ρ)⁻¹ • (-M + CFC.sqrt (M ^ 2 + (8 * ρ) • 1)) := by rfl

private lemma iceDiscriminant_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ} (hρ : 0 < ρ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ)).PosDef := by
  have hMherm : M.IsHermitian := hM
  have hM2 : (M ^ 2).PosSemidef := by
    rw [sq]; simpa only [hMherm.eq] using Matrix.posSemidef_conjTranspose_mul_self M
  exact Matrix.PosDef.posSemidef_add hM2 ((PosDef.one (n := n) (R := ℝ)).smul (by linarith))

private lemma commute_sqrt_iceDiscriminant {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : ℝ) (M : Matrix n n ℝ) :
    Commute (CFC.sqrt (M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ))) M := by
  have hcomm_AM : Commute (M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ)) M := by
    change (M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ)) * M =
      M * (M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ))
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, sq, Matrix.mul_assoc]
  rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal hcomm_AM NNReal.sqrt

/-- For symmetric $M$ and $\rho > 0$, `icePrimalClosedForm ρ M` solves the symmetric ICE
primal quadratic matrix equation $\rho \Theta^2 + M \Theta = 2 I$
(`rem: ADMM comparision`, `eq: naive MQE`, line 587). -/
theorem icePrimalClosedForm_spec {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ} (hρ : 0 < ρ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    let Θ := icePrimalClosedForm ρ M
    ρ • Θ ^ 2 + M * Θ = (2 : ℝ) • 1 := by
  intro Θ
  set A := M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ)
  set R := CFC.sqrt A
  have hA : A.PosDef := iceDiscriminant_posDef hρ hM
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRM : R * M = M * R := (commute_sqrt_iceDiscriminant ρ M).eq
  have hΘ_def : Θ = (2 * ρ)⁻¹ • (-M + R) := icePrimalClosedForm_def ρ M
  have hΘ_sq : Θ ^ 2 = ((2 * ρ)⁻¹ ^ 2) • ((2 : ℝ) • M ^ 2 - (2 : ℝ) • (M * R) + (8 * ρ) • 1) := by
    rw [sq, hΘ_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
    have hexp : (-M + R) * (-M + R) = M * M - M * R - R * M + R * R := by noncomm_ring
    rw [hexp, hRM, hRR]
    change M * M - M * R - M * R + (M ^ 2 + (8 * ρ) • 1) =
      (2 : ℝ) • M ^ 2 - (2 : ℝ) • (M * R) + (8 * ρ) • 1
    rw [sq, two_smul, two_smul]; abel
  have hMΘ : M * Θ = (2 * ρ)⁻¹ • (-M ^ 2 + M * R) := by
    rw [hΘ_def, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, sq]
  rw [hΘ_sq, hMΘ, smul_smul]
  have hc1 : ρ * (2 * ρ)⁻¹ ^ 2 = (2 * ρ)⁻¹ * (2 : ℝ)⁻¹ := by field_simp [hρ.ne']
  rw [hc1, ← smul_smul, ← smul_add]
  have hinner :
      (2 : ℝ)⁻¹ • ((2 : ℝ) • M ^ 2 - (2 : ℝ) • (M * R) + (8 * ρ) • (1 : Matrix n n ℝ)) +
        (-M ^ 2 + M * R) = (4 * ρ) • (1 : Matrix n n ℝ) := by
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have h1 : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
    have h8 : (2 : ℝ)⁻¹ * (8 * ρ) = 4 * ρ := by ring
    rw [h1, one_smul, one_smul, h8]; abel
  rw [hinner, smul_smul]
  have hc2 : (2 * ρ)⁻¹ * (4 * ρ) = 2 := by field_simp [hρ.ne']; ring
  rw [hc2]

/-- For symmetric $M$ and $\rho > 0$, `icePrimalClosedForm ρ M` is symmetric positive definite
(`rem: ADMM comparision`, line 589). -/
theorem icePrimalClosedForm_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ} (hρ : 0 < ρ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (icePrimalClosedForm ρ M).PosDef := by
  set Θ := icePrimalClosedForm ρ M
  set A := M ^ 2 + (8 * ρ) • (1 : Matrix n n ℝ)
  set R := CFC.sqrt A
  have hA : A.PosDef := iceDiscriminant_posDef hρ hM
  have hspec : ρ • Θ ^ 2 + M * Θ = (2 : ℝ) • 1 := icePrimalClosedForm_spec hρ hM
  have hRM : R * M = M * R := (commute_sqrt_iceDiscriminant ρ M).eq
  have hΘ_def : Θ = (2 * ρ)⁻¹ • (-M + R) := icePrimalClosedForm_def ρ M
  have hMΘ_comm : M * Θ = Θ * M := by
    rw [hΘ_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, hRM]
  have hinv_eq : Θ * ((2 : ℝ)⁻¹ • (ρ • Θ + M)) = 1 := by
    have hmul : Θ * (ρ • Θ + M) = (2 : ℝ) • 1 := by
      rw [Matrix.mul_add, Matrix.mul_smul, ← sq, ← hMΘ_comm]; exact hspec
    rw [Matrix.mul_smul, hmul, smul_smul]; norm_num
  have hunit : IsUnit Θ := by
    refine ⟨⟨Θ, (2 : ℝ)⁻¹ • (ρ • Θ + M), hinv_eq, ?_⟩, rfl⟩
    have hcomm_right : Θ * ((2 : ℝ)⁻¹ • (ρ • Θ + M)) = ((2 : ℝ)⁻¹ • (ρ • Θ + M)) * Θ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hMΘ_comm]
    rw [← hcomm_right, hinv_eq]
  have hMherm : IsSelfAdjoint M := hM
  have hR_cfc : R = cfc (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * ρ)) M := by
    have hnonneg_cfc : (0 : Matrix n n ℝ) ≤ cfc (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * ρ)) M :=
      cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    refine (CFC.sqrt_eq_iff A _ hA.posSemidef.nonneg hnonneg_cfc).2 ?_
    rw [← sq, ← cfc_pow (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * ρ)) 2 M]
    have hfun : (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * ρ) ^ 2) = (fun t : ℝ ↦ t ^ 2 + 8 * ρ) :=
      funext fun t ↦ Real.sq_sqrt (by positivity)
    rw [hfun, cfc_add (f := fun t : ℝ ↦ t ^ 2) (g := fun _ : ℝ ↦ 8 * ρ) (a := M),
      cfc_pow_id M 2, cfc_const (8 * ρ) M, Algebra.algebraMap_eq_smul_one]
  have hdiff_nonneg : (0 : Matrix n n ℝ) ≤ -M + R := by
    have heq : -M + R = cfc (fun t : ℝ ↦ -t + Real.sqrt (t ^ 2 + 8 * ρ)) M := by
      rw [hR_cfc,
        cfc_add (f := fun t : ℝ ↦ -t) (g := fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * ρ)) (a := M),
        cfc_neg (f := fun t : ℝ ↦ t) (a := M), cfc_id' ℝ M]
    rw [heq]; refine cfc_nonneg fun t _ ↦ ?_
    have habs : |t| ≤ Real.sqrt (t ^ 2 + 8 * ρ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    linarith [le_abs_self t]
  have hΘ_psd : Θ.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, hΘ_def]
    exact smul_nonneg (inv_nonneg.mpr (by linarith)) hdiff_nonneg
  exact hΘ_psd.posDef_iff_isUnit.mpr hunit

end AlgorithmAndIceComparison

end Papers.arxiv_2504_03189
