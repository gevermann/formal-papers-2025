module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Papers.arxiv_2510_26279.ChannelModel
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.Conic.RankOneHermitian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Phase-Shift Subproblem and Accelerated Projected Gradient (APG)

This file formalizes under standard Lean axioms the IRS phase-shift optimization subproblem,
closed-form Wirtinger matrix gradient derivation, Nesterov momentum schedule, element-wise
unit-modulus Euclidean projection, and accelerated projected gradient (APG) update from Section
III-D and Appendix B of Li, Wang, Lian, and Chen (`arXiv:2510.26279v1`).

## Main declarations

* `phaseResidual`, `phaseSubproblemObj`, `isHermitian_phaseResidual`,
  `isHermitian_dualUpdateResidual`:
  Frobenius-norm phase-shift subproblem objective `g(\theta) = \|E(\theta)\|_F^2`, residual
  matrix `E(\theta)`, and invariance of the Hermitian property along ADMM updates.
* `vecDiag`, `phaseGrad`, `generalPhaseGrad`, `generalPhaseGrad_eq_phaseGrad_of_isHermitian`:
  matrix diagonal extraction `\mathrm{vec}_d`, closed-form phase gradient `\nabla_\theta g(\theta)`
  for Hermitian `Y, Z`, and exact Wirtinger gradient for arbitrary possibly non-Hermitian `Y, Z`.
* `hasDerivAt_phaseSubproblemObj`, `wirtingerDeriv_phaseSubproblemObj`,
  `conjWirtingerDeriv_phaseSubproblemObj_apply`, `conjWirtingerDeriv_phaseSubproblemObj_general`,
  `conjWirtingerDeriv_phaseSubproblemObj`, `wirtingerDeriv_phaseSubproblemObj_apply`,
  `wirtingerDeriv_phaseSubproblemObj_general_eq_star`, `wirtingerDeriv_phaseSubproblemObj_eq_star`,
  `hasFDerivAt_phaseSubproblemObj_euclidean`, `fderiv_phaseSubproblemObj_euclidean_apply`:
  directional derivative, Wirtinger and conjugate Wirtinger derivatives
  `(\partial g / \partial x_n + i\,\partial g / \partial y_n) / 2` (including via
  `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`), and Fréchet derivative on
  `EuclideanSpace \mathbb{C} (\mathrm{Fin}\, M_i)` matching Appendix B.
* `apgMomentumSeq`, `apgStepSize`, `apgMomentumSeq_one`, `one_le_apgMomentumSeq_succ`,
  `one_lt_apgMomentumSeq_succ_succ`, `apgMomentumSeq_sq_sub_self`,
  `apgMomentumSeq_succ_eq_nesterovWeight`, `isNesterovWeightSeq_apgMomentumSeq_succ`,
  `apgStepSize_one`, `apgStepSize_nonneg_succ`, `apgStepSize_pos_succ_succ`,
  `apgStepSize_lt_one_succ`: Nesterov momentum recurrence `d_k`, equivalence with
  `TauCeti.nesterovWeight` and `TauCeti.IsNesterovWeightSeq`, and extrapolation step sizes
  `t_k = (d_k - 1) / d_k`.
* `unitModulusProj`, `isUnitModulusPhase_unitModulusProj`,
  `unitModulusProj_of_ne_zero_eq_unitModulusNormalize`,
  `unitModulusProj_zero_eq_unitModulusNormalize`, `norm_sub_sq_unitModulusProj_entry_le`,
  `sum_norm_sub_sq_unitModulusProj_le`, `dist_unitModulusProj_le`,
  `eq_unitModulusProj_of_sum_norm_sub_sq_eq`, `apgExtrapolate`, `apgPhaseUpdate`,
  `isUnitModulusPhase_apgPhaseUpdate`: element-wise unit-modulus projection, bridges to
  canonical `Optimization.unitModulusNormalize`, optimality and uniqueness on the unit torus
  (both entrywise sum-of-squares and `EuclideanSpace` distance), and APG iterate update.
* `nonHermitian_grad_witness`: concrete `2 \times 2` witness with non-Hermitian dual matrix
  `Z = !![0, 1; 0, 0]` showing where `phaseGrad` differs from `generalPhaseGrad` and the exact
  Wirtinger derivative, whereas both coincide whenever `Y` and `Z` are Hermitian.

## Source correspondence

* `SE.tex`, Section III-D, Eq. (11):
  `phaseResidual` and `phaseSubproblemObj`.
* `SE.tex`, Section III-D, Eq. (12):
  `apgExtrapolate` and `apgPhaseUpdate`.
* `SE.tex`, Section III-D, Eq. (13):
  `apgMomentumSeq`, `apgMomentumSeq_succ_eq_nesterovWeight`, and `apgStepSize`.
* `SE.tex`, Section III-D, Eq. (14) and
  Appendix B (Eqs. (26)--(27)): `vecDiag`, `phaseGrad`, `generalPhaseGrad`,
  `hasDerivAt_phaseSubproblemObj`, `wirtingerDeriv_phaseSubproblemObj`,
  `conjWirtingerDeriv_phaseSubproblemObj`, and `hasFDerivAt_phaseSubproblemObj_euclidean`.
* `SE.tex`, Section III-D, Eq. (15):
  `unitModulusProj` (bridged to `Optimization.unitModulusNormalize`) and its Euclidean projection
  optimality theorems (`dist_unitModulusProj_le`).

## Source discrepancies

* In `SE.tex`, Eq. (14) and Appendix B
  (Eqs. (26)--(27)) write `2 E` in place of `E + E^H` when differentiating `\|E\|_F^2`. This
  identity holds whenever `Y` and `Z` are Hermitian — which is invariant along the ADMM iterates
  starting from Hermitian initialization — whereas for non-Hermitian `Z` the exact Wirtinger
  gradient replaces `2 E` with `E + E^H` (`generalPhaseGrad`, witnessed by
  `nonHermitian_grad_witness`).
* In `SE.tex`, Section III-D immediately following Eq. (12) states
  `t_k > 0`; from Eq. (13) with `d_0 = 0`, one obtains `d_1 = 1` and hence `t_1 = 0` at `k = 1`,
  while `t_k \in (0, 1)` for all `k \ge 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

/-! ### Phase-Shift Subproblem Objective and Residual -/

/-- Residual matrix
`E(\theta) = Y - I_{M_r} - C H(\theta) G G^H H(\theta)^H + Z`
in the augmented Lagrangian phase-shift subproblem. -/
def phaseResidual {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    Matrix (Fin Mr) (Fin Mr) ℂ :=
  Y - 1 - (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ * (effectiveChannel H1 Hm H2 θ)ᴴ) + Z

/-- Definitional equation for `phaseResidual`. -/
theorem phaseResidual_def {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    phaseResidual C H1 Hm H2 G Y Z θ =
      Y - 1 -
        (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ * (effectiveChannel H1 Hm H2 θ)ᴴ) +
        Z := rfl

/-- Expression for `phaseResidual` in terms of `effectiveCovariance`. -/
theorem phaseResidual_eq_sub_effectiveCovariance {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    phaseResidual C H1 Hm H2 G Y Z θ =
      Y - effectiveCovariance C (effectiveChannel H1 Hm H2 θ) G + Z := by
  rw [phaseResidual_def, effectiveCovariance_def]
  abel

private lemma isHermitian_real_smul_gram {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    ((C : ℂ) • (H * G * Gᴴ * Hᴴ)).IsHermitian := by
  have hmul : H * G * Gᴴ * Hᴴ = (H * G) * (H * G)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (Matrix.isHermitian_mul_conjTranspose_self (H * G)).apply i j

/-- When `Y` and `Z` are Hermitian, the phase-shift residual `E(\theta)` is Hermitian. -/
theorem isHermitian_phaseResidual {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (θ : Fin Mi → ℂ) :
    (phaseResidual C H1 Hm H2 G Y Z θ).IsHermitian := by
  rw [phaseResidual_def]
  exact ((hY.sub Matrix.isHermitian_one).sub
    (isHermitian_real_smul_gram C (effectiveChannel H1 Hm H2 θ) G)).add hZ

/-- The ADMM scaled dual variable update
`Z^{k+1} = Z^k + Y^{k+1} - I_{M_r} - C H^{k+1} G^{k+1} (G^{k+1})^H (H^{k+1})^H`
preserves the Hermitian property whenever `Y^{k+1}` and `Z^k` are Hermitian. -/
theorem isHermitian_dualUpdateResidual {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (θ : Fin Mi → ℂ) :
    (Z + Y - 1 -
      (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ *
        (effectiveChannel H1 Hm H2 θ)ᴴ)).IsHermitian := by
  have heq :
      Z + Y - 1 -
        (C : ℂ) • (effectiveChannel H1 Hm H2 θ * G * Gᴴ * (effectiveChannel H1 Hm H2 θ)ᴴ) =
        phaseResidual C H1 Hm H2 G Y Z θ := by
    rw [phaseResidual_def]
    abel
  rw [heq]
  exact isHermitian_phaseResidual C H1 Hm H2 G hY hZ θ

/-- Objective function of the phase-shift subproblem:
`g(\theta) = \|Y - I_{M_r} - C H(\theta) G G^H H(\theta)^H + Z\|_F^2`. -/
def phaseSubproblemObj {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) : ℝ :=
  ‖phaseResidual C H1 Hm H2 G Y Z θ‖ ^ 2

/-- Definitional equation for `phaseSubproblemObj`. -/
theorem phaseSubproblemObj_def {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    phaseSubproblemObj C H1 Hm H2 G Y Z θ = ‖phaseResidual C H1 Hm H2 G Y Z θ‖ ^ 2 := rfl

/-- Nonnegativity of `phaseSubproblemObj`. -/
theorem phaseSubproblemObj_nonneg {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    0 ≤ phaseSubproblemObj C H1 Hm H2 G Y Z θ := sq_nonneg _

/-! ### Closed-Form Gradient and Wirtinger Calculus Derivation -/

/-- Extraction `\mathrm{vec}_d(M)` of the main diagonal of a square `M_i \times M_i` complex
matrix. -/
def vecDiag {Mi : ℕ} (M : Matrix (Fin Mi) (Fin Mi) ℂ) : Fin Mi → ℂ := fun n ↦ M n n

/-- Definitional equation for `vecDiag`. -/
theorem vecDiag_def {Mi : ℕ} (M : Matrix (Fin Mi) (Fin Mi) ℂ) :
    vecDiag M = fun n ↦ M n n := rfl

/-- Entrywise evaluation of `vecDiag`. -/
@[simp, grind =]
theorem vecDiag_apply {Mi : ℕ} (M : Matrix (Fin Mi) (Fin Mi) ℂ) (n : Fin Mi) :
    vecDiag M n = M n n := rfl

/-- Trace pairing between a square matrix `M` and a diagonal IRS reflection matrix
`\mathrm{diag}(v)`: `\mathrm{Tr}(M\,\mathrm{diag}(v)) = \sum_n \mathrm{vec}_d(M)_n v_n`. -/
theorem trace_mul_irsReflectionMatrix {Mi : ℕ} (M : Matrix (Fin Mi) (Fin Mi) ℂ)
    (v : Fin Mi → ℂ) :
    (M * irsReflectionMatrix v).trace = ∑ n : Fin Mi, vecDiag M n * v n := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, irsReflectionMatrix_apply,
    vecDiag_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [hkn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Closed-form phase-shift gradient
`\nabla_\theta g(\theta) = -2 C\,\mathrm{vec}_d(H_1^H E(\theta) H(\theta) G G^H H_m^H)`
for Hermitian `Y` and `Z`. -/
def phaseGrad {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (θ : Fin Mi → ℂ) : Fin Mi → ℂ :=
  (-2 * (C : ℂ)) •
    vecDiag (H1ᴴ * phaseResidual C H1 Hm H2 G Y Z θ *
      effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ)

/-- Definitional equation for `phaseGrad`. -/
theorem phaseGrad_def {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    phaseGrad C H1 Hm H2 G Y Z θ =
      (-2 * (C : ℂ)) •
        vecDiag (H1ᴴ * phaseResidual C H1 Hm H2 G Y Z θ *
          effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ) := rfl

/-- Entrywise evaluation of `phaseGrad`. -/
@[simp, grind =]
theorem phaseGrad_apply {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    phaseGrad C H1 Hm H2 G Y Z θ n =
      (-2 * (C : ℂ)) *
        (H1ᴴ * phaseResidual C H1 Hm H2 G Y Z θ *
          effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ) n n := rfl

/-- Exact Wirtinger gradient
`-C\,\mathrm{vec}_d(H_1^H (E(\theta) + E(\theta)^H) H(\theta) G G^H H_m^H)`
for arbitrary (possibly non-Hermitian) matrices `Y` and `Z`. -/
def generalPhaseGrad {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (θ : Fin Mi → ℂ) : Fin Mi → ℂ :=
  let E := phaseResidual C H1 Hm H2 G Y Z θ
  (-(C : ℂ)) • vecDiag (H1ᴴ * (E + Eᴴ) * effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ)

/-- Definitional equation for `generalPhaseGrad`. -/
theorem generalPhaseGrad_def {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) :
    generalPhaseGrad C H1 Hm H2 G Y Z θ =
      (-(C : ℂ)) •
        vecDiag (H1ᴴ * (phaseResidual C H1 Hm H2 G Y Z θ +
          (phaseResidual C H1 Hm H2 G Y Z θ)ᴴ) *
          effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ) := rfl

/-- Entrywise evaluation of `generalPhaseGrad`. -/
@[simp, grind =]
theorem generalPhaseGrad_apply {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    generalPhaseGrad C H1 Hm H2 G Y Z θ n =
      (-(C : ℂ)) *
        (H1ᴴ * (phaseResidual C H1 Hm H2 G Y Z θ +
          (phaseResidual C H1 Hm H2 G Y Z θ)ᴴ) *
          effectiveChannel H1 Hm H2 θ * G * Gᴴ * Hmᴴ) n n := rfl

/-- When `Y` and `Z` are Hermitian, `generalPhaseGrad` reduces identically to `phaseGrad`. -/
theorem generalPhaseGrad_eq_phaseGrad_of_isHermitian {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ) :
    generalPhaseGrad C H1 Hm H2 G Y Z θ = phaseGrad C H1 Hm H2 G Y Z θ := by
  have hE : (phaseResidual C H1 Hm H2 G Y Z θ).IsHermitian :=
    isHermitian_phaseResidual C H1 Hm H2 G hY hZ θ
  ext n
  simp only [generalPhaseGrad_apply, phaseGrad_apply, hE.eq]
  have htwo :
      phaseResidual C H1 Hm H2 G Y Z θ + phaseResidual C H1 Hm H2 G Y Z θ =
        (2 : ℂ) • phaseResidual C H1 Hm H2 G Y Z θ := by rw [two_smul]
  rw [htwo]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma effectiveChannel_add {Mr Mi Mt : ℕ} (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (θ v : Fin Mi → ℂ) :
    effectiveChannel H1 Hm H2 (θ + v) =
      effectiveChannel H1 Hm H2 θ + H1 * irsReflectionMatrix v * Hm := by
  have hdiag : irsReflectionMatrix (θ + v) = irsReflectionMatrix θ + irsReflectionMatrix v := by
    ext i j
    by_cases hij : i = j <;> simp [irsReflectionMatrix_apply, hij]
  simp only [effectiveChannel_def, hdiag, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma phaseResidual_add_expansion {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ v : Fin Mi → ℂ) :
    let H := effectiveChannel H1 Hm H2 θ
    let ΔH := H1 * irsReflectionMatrix v * Hm
    let E := phaseResidual C H1 Hm H2 G Y Z θ
    let E1 := -(C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
    let E2 := -(C : ℂ) • (ΔH * G * Gᴴ * ΔHᴴ)
    phaseResidual C H1 Hm H2 G Y Z (θ + v) = E + E1 + E2 := by
  intro H ΔH E E1 E2
  rw [phaseResidual_def, effectiveChannel_add]
  change Y - 1 - (C : ℂ) • ((H + ΔH) * G * Gᴴ * (H + ΔH)ᴴ) + Z = E + E1 + E2
  have hexp :
      (H + ΔH) * G * Gᴴ * (H + ΔH)ᴴ =
        H * G * Gᴴ * Hᴴ + (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ) +
          ΔH * G * Gᴴ * ΔHᴴ := by
    rw [Matrix.conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hexp]
  simp only [E, E1, E2, phaseResidual_def, smul_add, neg_smul]
  abel

private lemma re_trace_firstOrder_eq {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ v : Fin Mi → ℂ) :
    let H := effectiveChannel H1 Hm H2 θ
    let ΔH := H1 * irsReflectionMatrix v * Hm
    let E := phaseResidual C H1 Hm H2 G Y Z θ
    let E1 := -(C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
    (∑ i : Fin Mr, ∑ j : Fin Mr, 2 * (star (E i j) * E1 i j).re) =
      2 * ∑ n : Fin Mi, (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * v n).re := by
  intro H ΔH E E1
  have hsum_ij :
      (∑ i : Fin Mr, ∑ j : Fin Mr, 2 * (star (E i j) * E1 i j).re) =
        2 * (Eᴴ * E1).trace.re := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_sum_conj_mul]
    simp_rw [← Finset.mul_sum, ← Complex.re_sum, RCLike.star_def]
  rw [hsum_ij]
  congr 1
  have hE1_trace :
      (Eᴴ * E1).trace =
        -(C : ℂ) * ((Eᴴ * (ΔH * G * Gᴴ * Hᴴ)).trace + (Eᴴ * (H * G * Gᴴ * ΔHᴴ)).trace) := by
    simp only [E1, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
      smul_eq_mul]
  have hT1_re : (Eᴴ * (ΔH * G * Gᴴ * Hᴴ)).trace.re = (E * H * G * Gᴴ * ΔHᴴ).trace.re := by
    rw [← Complex.conj_re, ← RCLike.star_def, ← Matrix.trace_conjTranspose]
    have hconj : (Eᴴ * (ΔH * G * Gᴴ * Hᴴ))ᴴ = (H * G * Gᴴ * ΔHᴴ) * E := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hT12_re :
      ((Eᴴ * (ΔH * G * Gᴴ * Hᴴ)).trace + (Eᴴ * (H * G * Gᴴ * ΔHᴴ)).trace).re =
        (((E + Eᴴ) * H * G * Gᴴ * ΔHᴴ).trace).re := by
    rw [Complex.add_re, hT1_re, ← Complex.add_re, ← Matrix.trace_add]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hΔH_trace :
      ((E + Eᴴ) * H * G * Gᴴ * ΔHᴴ).trace =
        ∑ n : Fin Mi, vecDiag (H1ᴴ * (E + Eᴴ) * H * G * Gᴴ * Hmᴴ) n * star (v n) := by
    have hΔH_conj : ΔHᴴ = Hmᴴ * irsReflectionMatrix (star v) * H1ᴴ := by
      simp only [ΔH, Matrix.conjTranspose_mul, irsReflectionMatrix_conjTranspose, Matrix.mul_assoc]
    rw [hΔH_conj]
    have hassoc1 :
        (E + Eᴴ) * H * G * Gᴴ * (Hmᴴ * irsReflectionMatrix (star v) * H1ᴴ) =
          ((E + Eᴴ) * H * G * Gᴴ * Hmᴴ * irsReflectionMatrix (star v)) * H1ᴴ := by
      simp only [Matrix.mul_assoc]
    have hassoc2 :
        H1ᴴ * ((E + Eᴴ) * H * G * Gᴴ * Hmᴴ * irsReflectionMatrix (star v)) =
          (H1ᴴ * (E + Eᴴ) * H * G * Gᴴ * Hmᴴ) * irsReflectionMatrix (star v) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.trace_mul_comm, hassoc2, trace_mul_irsReflectionMatrix]
    rfl
  rw [hE1_trace, ← Complex.ofReal_neg C, Complex.re_ofReal_mul, hT12_re, hΔH_trace,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.re_ofReal_mul, ← Complex.conj_re]
  congr 1
  rw [generalPhaseGrad_apply]
  simp only [vecDiag_apply, RCLike.star_def, map_neg, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply, Complex.ofReal_neg, mul_assoc]
  rfl

private lemma entry_norm_le_of_coord_le {Mr Mi Mt : ℕ}
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (v : Fin Mi → ℂ) (r : ℝ) (hr : ∀ n : Fin Mi, ‖v n‖ ≤ r) (i : Fin Mr) (k : Fin Mt) :
    ‖(H1 * irsReflectionMatrix v * Hm) i k‖ ≤ (∑ n : Fin Mi, ‖H1 i n‖ * ‖Hm n k‖) * r := by
  have hleft : ∀ n : Fin Mi, (H1 * irsReflectionMatrix v) i n = H1 i n * v n := fun n ↦ by
    simp only [Matrix.mul_apply, irsReflectionMatrix_apply]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hentry : (H1 * irsReflectionMatrix v * Hm) i k = ∑ n : Fin Mi, H1 i n * v n * Hm n k := by
    simp only [Matrix.mul_apply, hleft]
  rw [hentry, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, norm_mul, mul_assoc, mul_comm (‖v n‖), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr n) (by positivity)

private lemma norm_mul3_apply_le {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin b) (Fin c) ℂ) (D : Matrix (Fin c) (Fin d) ℂ)
    (KA : Fin a → Fin b → ℝ) (KB : Fin b → Fin c → ℝ) (KD : Fin c → Fin d → ℝ)
    (hA : ∀ i k, ‖A i k‖ ≤ KA i k) (hB : ∀ k l, ‖B k l‖ ≤ KB k l)
    (hD : ∀ l j, ‖D l j‖ ≤ KD l j) (i : Fin a) (j : Fin d) :
    ‖(A * B * D) i j‖ ≤ ∑ k : Fin b, ∑ l : Fin c, KA i k * KB k l * KD l j := by
  simp only [Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
  rw [norm_mul, norm_mul]
  have hAB : ‖A i k‖ * ‖B k l‖ ≤ KA i k * KB k l :=
    mul_le_mul (hA i k) (hB k l) (norm_nonneg _) ((norm_nonneg (A i k)).trans (hA i k))
  exact mul_le_mul hAB (hD l j) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg (A i k)).trans (hA i k)) ((norm_nonneg (B k l)).trans (hB k l)))

private def mkRealInnerFunctional {Mi : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (toVec : V →ₗ[ℝ] (Fin Mi → ℂ))
    (htov : ∀ v : V, ∀ n : Fin Mi, ‖toVec v n‖ ≤ ‖v‖) (g : Fin Mi → ℂ) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ 2 * ∑ n : Fin Mi, (star (g n) * toVec v n).re
      map_add' := fun u v ↦ by
        simp only [map_add, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul]
        have hterm : ∀ n : Fin Mi, (star (g n) * ((r : ℂ) * toVec v n)).re =
            r * (star (g n) * toVec v n).re := fun n ↦ by
          rw [← mul_assoc, mul_comm (star (g n)), mul_assoc, Complex.re_ofReal_mul]
        simp_rw [hterm, ← Finset.mul_sum]
        ring }
    (2 * ∑ n : Fin Mi, ‖g n‖)
    (fun v ↦ by
      change ‖2 * ∑ n : Fin Mi, (star (g n) * toVec v n).re‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
          (Complex.abs_re_le_norm _).trans ?_))
        (by positivity)
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (htov v n) (norm_nonneg _))

private lemma quad_rem_entry_le {e e1 e2 : ℂ} {k1 k2 r : ℝ}
    (hk2 : 0 ≤ k2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (he1 : ‖e1‖ ≤ k1 * r) (he2 : ‖e2‖ ≤ k2 * r ^ 2) :
    |Complex.normSq (e1 + e2) + 2 * (star e * e2).re| ≤
      ((k1 + k2) ^ 2 + 2 * ‖e‖ * k2) * r ^ 2 := by
  have hrsq : r ^ 2 ≤ r := by nlinarith
  have he2' : ‖e2‖ ≤ k2 * r := he2.trans (mul_le_mul_of_nonneg_left hrsq hk2)
  have hsum : ‖e1 + e2‖ ≤ (k1 + k2) * r := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add he1 he2')
  have hnsq : Complex.normSq (e1 + e2) ≤ (k1 + k2) ^ 2 * r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq' (by linarith [norm_nonneg (e1 + e2)]) hsum).trans_eq (by ring)
  have hcross : |2 * (star e * e2).re| ≤ 2 * ‖e‖ * k2 * r ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos]
    have hre : |(star e * e2).re| ≤ ‖e‖ * ‖e2‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
    exact (mul_le_mul_of_nonneg_left (hre.trans (mul_le_mul_of_nonneg_left he2 (norm_nonneg _)))
      (by positivity)).trans_eq (by ring)
  calc
    |Complex.normSq (e1 + e2) + 2 * (star e * e2).re|
        ≤ |Complex.normSq (e1 + e2)| + |2 * (star e * e2).re| := abs_add_le _ _
    _ = Complex.normSq (e1 + e2) + |2 * (star e * e2).re| := by
          rw [abs_of_nonneg (Complex.normSq_nonneg _)]
    _ ≤ (k1 + k2) ^ 2 * r ^ 2 + 2 * ‖e‖ * k2 * r ^ 2 := add_le_add hnsq hcross
    _ = ((k1 + k2) ^ 2 + 2 * ‖e‖ * k2) * r ^ 2 := by ring

private lemma hasFDerivAt_phaseSubproblemObj_of_linear {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (toVec : V →ₗ[ℝ] (Fin Mi → ℂ)) (htov : ∀ v : V, ∀ n : Fin Mi, ‖toVec v n‖ ≤ ‖v‖)
    (θ : V) :
    HasFDerivAt (fun x : V ↦ phaseSubproblemObj C H1 Hm H2 G Y Z (toVec x))
      (mkRealInnerFunctional toVec htov (generalPhaseGrad C H1 Hm H2 G Y Z (toVec θ))) θ := by
  set θ₀ := toVec θ
  set L := mkRealInnerFunctional toVec htov (generalPhaseGrad C H1 Hm H2 G Y Z θ₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set H := effectiveChannel H1 Hm H2 θ₀
  set E := phaseResidual C H1 Hm H2 G Y Z θ₀
  set M := G * Gᴴ
  let KΔ : Fin Mr → Fin Mt → ℝ := fun i k ↦ ∑ n : Fin Mi, ‖H1 i n‖ * ‖Hm n k‖
  let K1 : Fin Mr → Fin Mr → ℝ := fun i j ↦
    |C| * (∑ k : Fin Mt, ∑ l : Fin Mt, KΔ i k * ‖M k l‖ * ‖Hᴴ l j‖ +
      ∑ k : Fin Mt, ∑ l : Fin Mt, ‖H i k‖ * ‖M k l‖ * KΔ j l)
  let K2 : Fin Mr → Fin Mr → ℝ := fun i j ↦
    |C| * (∑ k : Fin Mt, ∑ l : Fin Mt, KΔ i k * ‖M k l‖ * KΔ j l)
  let K : ℝ := ∑ i : Fin Mr, ∑ j : Fin Mr, ((K1 i j + K2 i j) ^ 2 + 2 * ‖E i j‖ * K2 i j)
  have hK2_nonneg : ∀ i j, 0 ≤ K2 i j := fun i j ↦
    mul_nonneg (abs_nonneg C) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _))
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    have h2 := hK2_nonneg i j; positivity
  have hrem_bound : ∀ h : V, ‖h‖ ≤ 1 →
      ‖phaseSubproblemObj C H1 Hm H2 G Y Z (toVec (θ + h)) -
        phaseSubproblemObj C H1 Hm H2 G Y Z θ₀ - L h‖ ≤ K * ‖h‖ ^ 2 := by
    intro h hh1
    set v := toVec h
    set ΔH := H1 * irsReflectionMatrix v * Hm
    set E1 := -(C : ℂ) • (ΔH * M * Hᴴ + H * M * ΔHᴴ)
    set E2 := -(C : ℂ) • (ΔH * M * ΔHᴴ)
    have hres_eq : phaseResidual C H1 Hm H2 G Y Z (toVec (θ + h)) = E + E1 + E2 := by
      rw [map_add]
      simpa only [H, ΔH, E, M, E1, E2, Matrix.mul_assoc] using
        phaseResidual_add_expansion C H1 Hm H2 G Y Z θ₀ v
    have hΔH_bound : ∀ i k, ‖ΔH i k‖ ≤ KΔ i k * ‖h‖ :=
      fun i k ↦ entry_norm_le_of_coord_le H1 Hm v ‖h‖ (htov h) i k
    have hΔH_conj : ∀ l j, ‖ΔHᴴ l j‖ ≤ KΔ j l * ‖h‖ := fun l j ↦ by
      rw [Matrix.conjTranspose_apply, norm_star]; exact hΔH_bound j l
    have hE1_bound : ∀ i j, ‖E1 i j‖ ≤ K1 i j * ‖h‖ := fun i j ↦ by
      have ht1 : ‖(ΔH * M * Hᴴ) i j‖ ≤
          ‖h‖ * ∑ k : Fin Mt, ∑ l : Fin Mt, KΔ i k * ‖M k l‖ * ‖Hᴴ l j‖ := by
        refine (norm_mul3_apply_le ΔH M Hᴴ (fun a b ↦ ‖h‖ * KΔ a b) (fun a b ↦ ‖M a b‖)
          (fun a b ↦ ‖Hᴴ a b‖) (fun a b ↦ (hΔH_bound a b).trans_eq (mul_comm _ _))
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) i j).trans_eq ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have ht2 : ‖(H * M * ΔHᴴ) i j‖ ≤
          ‖h‖ * ∑ k : Fin Mt, ∑ l : Fin Mt, ‖H i k‖ * ‖M k l‖ * KΔ j l := by
        refine (norm_mul3_apply_le H M ΔHᴴ (fun a b ↦ ‖H a b‖) (fun a b ↦ ‖M a b‖)
          (fun a b ↦ ‖h‖ * KΔ b a) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
          (fun a b ↦ (hΔH_conj a b).trans_eq (mul_comm _ _)) i j).trans_eq ?_
        have hrew : ∀ k l, ‖H i k‖ * ‖M k l‖ * (‖h‖ * KΔ j l) =
            ‖h‖ * (‖H i k‖ * ‖M k l‖ * KΔ j l) := fun k l ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum]
      simp only [E1, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, K1]
      have hadd : ‖(ΔH * M * Hᴴ + H * M * ΔHᴴ) i j‖ ≤
          (∑ k : Fin Mt, ∑ l : Fin Mt, KΔ i k * ‖M k l‖ * ‖Hᴴ l j‖ +
            ∑ k : Fin Mt, ∑ l : Fin Mt, ‖H i k‖ * ‖M k l‖ * KΔ j l) * ‖h‖ := by
        rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hadd (abs_nonneg C)).trans_eq (by ring)
    have hE2_bound : ∀ i j, ‖E2 i j‖ ≤ K2 i j * ‖h‖ ^ 2 := fun i j ↦ by
      have ht : ‖(ΔH * M * ΔHᴴ) i j‖ ≤
          (∑ k : Fin Mt, ∑ l : Fin Mt, KΔ i k * ‖M k l‖ * KΔ j l) * ‖h‖ ^ 2 := by
        refine (norm_mul3_apply_le ΔH M ΔHᴴ (fun a b ↦ ‖h‖ * KΔ a b) (fun a b ↦ ‖M a b‖)
          (fun a b ↦ ‖h‖ * KΔ b a) (fun a b ↦ (hΔH_bound a b).trans_eq (mul_comm _ _))
          (fun _ _ ↦ le_rfl) (fun a b ↦ (hΔH_conj a b).trans_eq (mul_comm _ _)) i j).trans_eq ?_
        have hrew : ∀ k l, ‖h‖ * KΔ i k * ‖M k l‖ * (‖h‖ * KΔ j l) =
            ‖h‖ ^ 2 * (KΔ i k * ‖M k l‖ * KΔ j l) := fun k l ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum, mul_comm (‖h‖ ^ 2)]
      simp only [E2, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, K2]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg C)).trans_eq (by ring)
    have hdiff_eq :
        phaseSubproblemObj C H1 Hm H2 G Y Z (toVec (θ + h)) -
          phaseSubproblemObj C H1 Hm H2 G Y Z θ₀ - L h =
          ∑ i : Fin Mr, ∑ j : Fin Mr,
            (Complex.normSq ((E1 + E2) i j) + 2 * (star (E i j) * E2 i j).re) := by
      rw [phaseSubproblemObj_def, phaseSubproblemObj_def, hres_eq,
        Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hL_trace : L h = ∑ i : Fin Mr, ∑ j : Fin Mr, 2 * (star (E i j) * E1 i j).re := by
        simp only [E, E1, H, ΔH, M, ← Matrix.mul_assoc]
        exact (re_trace_firstOrder_eq C H1 Hm H2 G Y Z θ₀ v).symm
      rw [hL_trace]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiff_eq, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      quad_rem_entry_le (hK2_nonneg i j) (norm_nonneg h) hh1 (hE1_bound i j) (hE2_bound i j))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨min 1 (c / (K + 1)), lt_min one_pos (div_pos hc (by linarith)), fun h hh ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ c / (K + 1) := (hh.trans_le (min_le_right _ _)).le
  refine (hrem_bound h hh1).trans ?_
  calc
    K * ‖h‖ ^ 2 = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ ((K + 1) * (c / (K + 1))) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hhc (norm_nonneg _) (by linarith))
            (norm_nonneg _)
    _ = c * ‖h‖ := by
          have hK1 : K + 1 ≠ 0 := by linarith
          field_simp

/-- Fréchet derivative of `phaseSubproblemObj` on `EuclideanSpace \mathbb{C} (\mathrm{Fin}\, M_i)`
for general (possibly non-Hermitian) `Y` and `Z`, expressed via `generalPhaseGrad`. -/
theorem hasFDerivAt_phaseSubproblemObj_euclidean_general {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : EuclideanSpace ℂ (Fin Mi)) :
    ∃ L : EuclideanSpace ℂ (Fin Mi) →L[ℝ] ℝ,
      HasFDerivAt (fun x : EuclideanSpace ℂ (Fin Mi) ↦ phaseSubproblemObj C H1 Hm H2 G Y Z x)
        L θ ∧ ∀ v : EuclideanSpace ℂ (Fin Mi),
          L v = 2 * ∑ n : Fin Mi, (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * v n).re :=
  ⟨_, hasFDerivAt_phaseSubproblemObj_of_linear C H1 Hm H2 G Y Z
    (WithLp.linearEquiv 2 ℝ (Fin Mi → ℂ)).toLinearMap
    (fun v n ↦ PiLp.norm_apply_le v n) θ, fun _ ↦ rfl⟩

/-- Fréchet derivative of `phaseSubproblemObj` on `EuclideanSpace \mathbb{C} (\mathrm{Fin}\, M_i)`
for Hermitian `Y` and `Z`, matching `phaseGrad`. -/
theorem hasFDerivAt_phaseSubproblemObj_euclidean {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : EuclideanSpace ℂ (Fin Mi)) :
    ∃ L : EuclideanSpace ℂ (Fin Mi) →L[ℝ] ℝ,
      HasFDerivAt (fun x : EuclideanSpace ℂ (Fin Mi) ↦ phaseSubproblemObj C H1 Hm H2 G Y Z x)
        L θ ∧ ∀ v : EuclideanSpace ℂ (Fin Mi),
          L v = 2 * ∑ n : Fin Mi, (star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n).re := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_phaseSubproblemObj_euclidean_general C H1 Hm H2 G Y Z θ
  refine ⟨L, hL, fun v ↦ ?_⟩
  rw [hLv v, generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]

/-- Evaluation of `fderiv \mathbb{R}` of `phaseSubproblemObj` on
`EuclideanSpace \mathbb{C} (\mathrm{Fin}\, M_i)` for Hermitian `Y` and `Z`. -/
theorem fderiv_phaseSubproblemObj_euclidean_apply {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ v : EuclideanSpace ℂ (Fin Mi)) :
    fderiv ℝ (fun x : EuclideanSpace ℂ (Fin Mi) ↦ phaseSubproblemObj C H1 Hm H2 G Y Z x) θ v =
      2 * ∑ n : Fin Mi, (star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n).re := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_phaseSubproblemObj_euclidean C H1 Hm H2 G hY hZ θ
  rw [hL.fderiv, hLv]

/-- Fréchet derivative of `phaseSubproblemObj` on `\mathrm{Fin}\, M_i \to \mathbb{C}` for
Hermitian `Y` and `Z`. -/
theorem hasFDerivAt_phaseSubproblemObj {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ) :
    ∃ L : (Fin Mi → ℂ) →L[ℝ] ℝ, HasFDerivAt (phaseSubproblemObj C H1 Hm H2 G Y Z) L θ ∧
      ∀ v : Fin Mi → ℂ,
        L v = 2 * ∑ n : Fin Mi, (star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n).re := by
  have hfd := hasFDerivAt_phaseSubproblemObj_of_linear C H1 Hm H2 G Y Z
    (LinearMap.id : (Fin Mi → ℂ) →ₗ[ℝ] (Fin Mi → ℂ)) (fun v n ↦ norm_le_pi_norm v n) θ
  simp only [LinearMap.id_coe, id_eq] at hfd
  refine ⟨_, hfd, fun v ↦ ?_⟩
  rw [← generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]
  rfl

/-- Directional derivative of `t \mapsto g(\theta + t v)` at `t = 0` for general (possibly
non-Hermitian) `Y` and `Z`:
`\left.\frac{d}{dt}\right|_{t=0} g(\theta + t v) =
2 \sum_n \mathrm{Re}\bigl((\nabla_{\theta,\mathrm{gen}} g(\theta)_n)^* v_n\bigr)`. -/
theorem hasDerivAt_phaseSubproblemObj_general {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ v : Fin Mi → ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z (fun n ↦ θ n + (t : ℂ) * v n))
      (2 * ∑ n : Fin Mi, (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * v n).re) 0 := by
  have hL := hasFDerivAt_phaseSubproblemObj_of_linear C H1 Hm H2 G Y Z
    (LinearMap.id : (Fin Mi → ℂ) →ₗ[ℝ] (Fin Mi → ℂ)) (fun w n ↦ norm_le_pi_norm w n) θ
  simp only [LinearMap.id_coe, id_eq] at hL
  let γ : ℝ → Fin Mi → ℂ := fun t n ↦ θ n + (t : ℂ) * v n
  have hγ : HasDerivAt γ v 0 := by
    rw [hasDerivAt_pi]
    intro n
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : ℝ ↦ γ (0 + h) n - γ 0 n - h • v n) = 0 := by
      ext h; simp [γ, Complex.real_smul]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  exact hL.comp_hasDerivAt_of_eq 0 hγ (by ext n; simp)

/-- Directional derivative of `t \mapsto g(\theta + t v)` at `t = 0` for Hermitian `Y` and `Z`:
`\left.\frac{d}{dt}\right|_{t=0} g(\theta + t v) =
2 \sum_n \mathrm{Re}\bigl((\nabla_\theta g(\theta)_n)^* v_n\bigr)`. -/
theorem hasDerivAt_phaseSubproblemObj {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ v : Fin Mi → ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z (fun n ↦ θ n + (t : ℂ) * v n))
      (2 * ∑ n : Fin Mi, (star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n).re) 0 := by
  rw [← generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]
  exact hasDerivAt_phaseSubproblemObj_general C H1 Hm H2 G Y Z θ v

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  rw [Asymptotics.isLittleO_iff] at hf
  intro c hc
  filter_upwards [hf hc] with h hh
  simpa only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.norm_real] using hh

private lemma deriv_update_add_mul {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) (n : Fin Mi) (w : ℂ) :
    deriv (fun t : ℝ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z
      (Function.update θ n (θ n + (t : ℂ) * w)) : ℂ)) 0 =
      ((2 * (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * w).re : ℝ) : ℂ) := by
  classical
  let e : Fin Mi → ℂ := Pi.single n w
  have hfun :
      (fun t : ℝ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z
        (Function.update θ n (θ n + (t : ℂ) * w)) : ℂ)) =
      (fun t : ℝ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z
        (fun m ↦ θ m + (t : ℂ) * e m) : ℂ)) := by
    ext t
    refine congrArg (fun x ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) ?_
    ext m
    by_cases hmn : m = n
    · subst hmn; simp [e]
    · simp [e, hmn]
  rw [hfun, (hasDerivAt_ofReal_comp
    (hasDerivAt_phaseSubproblemObj_general C H1 Hm H2 G Y Z θ e)).deriv]
  congr 2
  rw [Finset.sum_eq_single n]
  · simp [e]
  · intro m _ hmn; simp [e, hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Wirtinger conjugate derivative
`\frac{1}{2}\left(\frac{\partial g}{\partial x_n} + i \frac{\partial g}{\partial y_n}\right)`
of `phaseSubproblemObj` at entry `n` for arbitrary (possibly non-Hermitian) `Y` and `Z`,
matching `generalPhaseGrad`. -/
theorem wirtingerDeriv_phaseSubproblemObj_general {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) (n : Fin Mi) :
    ((deriv (fun x : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z
        (Function.update θ n (θ n + (x : ℂ)))) 0 : ℂ) +
      Complex.I * (deriv (fun y : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z
        (Function.update θ n (θ n + (y : ℂ) * Complex.I))) 0 : ℂ)) / 2 =
      generalPhaseGrad C H1 Hm H2 G Y Z θ n := by
  have hdx := deriv_update_add_mul C H1 Hm H2 G Y Z θ n 1
  have hdy := deriv_update_add_mul C H1 Hm H2 G Y Z θ n Complex.I
  simp only [mul_one] at hdx
  change deriv (fun x : ℝ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z
    (Function.update θ n (θ n + (x : ℂ))) : ℂ)) 0 = _ at hdx
  change deriv (fun y : ℝ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z
    (Function.update θ n (θ n + (y : ℂ) * Complex.I)) : ℂ)) 0 = _ at hdy
  rw [hdx, hdy]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Wirtinger conjugate derivative
`\frac{1}{2}\left(\frac{\partial g}{\partial x_n} + i \frac{\partial g}{\partial y_n}\right)`
of `phaseSubproblemObj` at entry `n` for Hermitian `Y` and `Z`, matching `phaseGrad`. -/
theorem wirtingerDeriv_phaseSubproblemObj {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    ((deriv (fun x : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z
        (Function.update θ n (θ n + (x : ℂ)))) 0 : ℂ) +
      Complex.I * (deriv (fun y : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z
        (Function.update θ n (θ n + (y : ℂ) * Complex.I))) 0 : ℂ)) / 2 =
      phaseGrad C H1 Hm H2 G Y Z θ n := by
  rw [wirtingerDeriv_phaseSubproblemObj_general C H1 Hm H2 G Y Z θ n,
    generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]

/-- Directional conjugate Wirtinger derivative `TauCeti.conjWirtingerDeriv` of the real-valued
phase-shift objective `g` at `\theta` along `v : \mathrm{Fin}\, M_i \to \mathbb{C}` for arbitrary
(possibly non-Hermitian) `Y` and `Z`, matching
`\sum_n v_n^* \nabla_{\theta,\mathrm{gen}} g(\theta)_n`. -/
theorem conjWirtingerDeriv_phaseSubproblemObj_apply {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ v : Fin Mi → ℂ) :
    TauCeti.conjWirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ v =
      ∑ n : Fin Mi, star (v n) * generalPhaseGrad C H1 Hm H2 G Y Z θ n := by
  have hfd := hasFDerivAt_phaseSubproblemObj_of_linear C H1 Hm H2 G Y Z
    (LinearMap.id : (Fin Mi → ℂ) →ₗ[ℝ] (Fin Mi → ℂ)) (fun w n ↦ norm_le_pi_norm w n) θ
  simp only [LinearMap.id_coe, id_eq] at hfd
  have hfdC :
      HasFDerivAt (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ))
        (Complex.ofRealCLM.comp
          (mkRealInnerFunctional LinearMap.id (fun w n ↦ norm_le_pi_norm w n)
            (generalPhaseGrad C H1 Hm H2 G Y Z θ))) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp θ hfd
  rw [TauCeti.conjWirtingerDeriv_apply, hfdC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  change (2 : ℂ)⁻¹ •
      (((2 * ∑ n : Fin Mi, (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * v n).re : ℝ) : ℂ) +
        Complex.I • ((2 * ∑ n : Fin Mi,
          (star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) * (Complex.I • v) n).re : ℝ) : ℂ)) =
      ∑ n : Fin Mi, star (v n) * generalPhaseGrad C H1 Hm H2 G Y Z θ n
  simp only [smul_eq_mul, Pi.smul_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Conjugate Wirtinger derivative `TauCeti.conjWirtingerDeriv` of `phaseSubproblemObj` at entry
`n` for arbitrary (possibly non-Hermitian) `Y` and `Z`, matching `generalPhaseGrad`. -/
theorem conjWirtingerDeriv_phaseSubproblemObj_general {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) (n : Fin Mi) :
    TauCeti.conjWirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ (Pi.single n 1) =
      generalPhaseGrad C H1 Hm H2 G Y Z θ n := by
  rw [conjWirtingerDeriv_phaseSubproblemObj_apply, Finset.sum_eq_single n]
  · simp
  · intro m _ hmn; simp [hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Conjugate Wirtinger derivative `TauCeti.conjWirtingerDeriv` of `phaseSubproblemObj` at entry
`n` for Hermitian `Y` and `Z`, matching `phaseGrad`. -/
theorem conjWirtingerDeriv_phaseSubproblemObj {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    TauCeti.conjWirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ (Pi.single n 1) =
      phaseGrad C H1 Hm H2 G Y Z θ n := by
  rw [conjWirtingerDeriv_phaseSubproblemObj_general C H1 Hm H2 G Y Z θ n,
    generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]

/-- Directional Wirtinger derivative `TauCeti.wirtingerDeriv` of the real-valued phase-shift
objective `g` at `\theta` along `v : \mathrm{Fin}\, M_i \to \mathbb{C}` for arbitrary
(possibly non-Hermitian) `Y` and `Z`, matching
`\sum_n v_n (\nabla_{\theta,\mathrm{gen}} g(\theta)_n)^*`. -/
theorem wirtingerDeriv_phaseSubproblemObj_apply {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ v : Fin Mi → ℂ) :
    TauCeti.wirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ v =
      ∑ n : Fin Mi, v n * star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) := by
  have hw := congrArg star (conjWirtingerDeriv_phaseSubproblemObj_apply C H1 Hm H2 G Y Z θ v)
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, ← RCLike.star_def, star_star] at hw
  simpa only [star_sum, star_mul, star_star, mul_comm] using hw

/-- Wirtinger derivative `TauCeti.wirtingerDeriv` of `phaseSubproblemObj` at entry `n` for
arbitrary (possibly non-Hermitian) `Y` and `Z`, matching `(generalPhaseGrad ...)^*`. -/
theorem wirtingerDeriv_phaseSubproblemObj_general_eq_star {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (θ : Fin Mi → ℂ) (n : Fin Mi) :
    TauCeti.wirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ (Pi.single n 1) =
      star (generalPhaseGrad C H1 Hm H2 G Y Z θ n) := by
  rw [wirtingerDeriv_phaseSubproblemObj_apply, Finset.sum_eq_single n]
  · simp
  · intro m _ hmn; simp [hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Wirtinger derivative `TauCeti.wirtingerDeriv` of `phaseSubproblemObj` at entry `n` for
Hermitian `Y` and `Z`, matching `(phaseGrad ...)^*`. -/
theorem wirtingerDeriv_phaseSubproblemObj_eq_star {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    TauCeti.wirtingerDeriv
      (fun x : Fin Mi → ℂ ↦ (phaseSubproblemObj C H1 Hm H2 G Y Z x : ℂ)) θ (Pi.single n 1) =
      star (phaseGrad C H1 Hm H2 G Y Z θ n) := by
  rw [wirtingerDeriv_phaseSubproblemObj_general_eq_star C H1 Hm H2 G Y Z θ n,
    generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 G hY hZ]

/-! ### Nesterov Momentum Schedule -/

/-- Nesterov momentum sequence defined by `d_0 = 0` and
`d_{k+1} = \frac{1 + \sqrt{1 + 4 d_k^2}}{2}`. -/
def apgMomentumSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2)) / 2

/-- Initial value `d_0 = 0` of `apgMomentumSeq`. -/
@[simp]
theorem apgMomentumSeq_zero : apgMomentumSeq 0 = 0 := rfl

/-- Recurrence relation `d_{k+1} = \frac{1 + \sqrt{1 + 4 d_k^2}}{2}` for `apgMomentumSeq`. -/
theorem apgMomentumSeq_succ (k : ℕ) :
    apgMomentumSeq (k + 1) = (1 + Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2)) / 2 := rfl

/-- First positive term `d_1 = 1` of `apgMomentumSeq`. -/
@[simp]
theorem apgMomentumSeq_one : apgMomentumSeq 1 = 1 := by simp [apgMomentumSeq]

/-- Lower bound `1 \le d_{k+1}` for all `k \in \mathbb{N}`. -/
theorem one_le_apgMomentumSeq_succ (k : ℕ) : 1 ≤ apgMomentumSeq (k + 1) := by
  rw [apgMomentumSeq_succ]
  have h1 : 1 ≤ Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (apgMomentumSeq k)])
  linarith

/-- Strict positivity `0 < d_{k+1}` for all `k \in \mathbb{N}`. -/
theorem apgMomentumSeq_succ_pos (k : ℕ) : 0 < apgMomentumSeq (k + 1) :=
  zero_lt_one.trans_le (one_le_apgMomentumSeq_succ k)

/-- Nonvanishing `d_{k+1} \ne 0` for all `k \in \mathbb{N}`. -/
theorem apgMomentumSeq_succ_ne_zero (k : ℕ) : apgMomentumSeq (k + 1) ≠ 0 :=
  (apgMomentumSeq_succ_pos k).ne'

/-- Strict lower bound `1 < d_{k+2}` for all `k \in \mathbb{N}`. -/
theorem one_lt_apgMomentumSeq_succ_succ (k : ℕ) : 1 < apgMomentumSeq (k + 2) := by
  rw [apgMomentumSeq_succ]
  have hpos : 0 < 4 * apgMomentumSeq (k + 1) ^ 2 := by
    have h1 : 1 ≤ apgMomentumSeq (k + 1) := one_le_apgMomentumSeq_succ k
    positivity
  have hsqrt : 1 < Real.sqrt (1 + 4 * apgMomentumSeq (k + 1) ^ 2) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

/-- Fundamental Nesterov quadratic recurrence `d_{k+1}^2 - d_{k+1} = d_k^2`. -/
theorem apgMomentumSeq_sq_sub_self (k : ℕ) :
    apgMomentumSeq (k + 1) ^ 2 - apgMomentumSeq (k + 1) = apgMomentumSeq k ^ 2 := by
  rw [apgMomentumSeq_succ]
  have hsq : Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2) ^ 2 = 1 + 4 * apgMomentumSeq k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpow :
      ((1 + Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2)) / 2) ^ 2 =
        (1 + 2 * Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2) +
          Real.sqrt (1 + 4 * apgMomentumSeq k ^ 2) ^ 2) / 4 := by ring
  rw [hpow, hsq]
  ring

/-- Shifted Nesterov momentum sequence `d_{k+1}` coincides with `TauCeti.nesterovWeight k` for
all `k \in \mathbb{N}`. -/
theorem apgMomentumSeq_succ_eq_nesterovWeight (k : ℕ) :
    apgMomentumSeq (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero =>
    rw [apgMomentumSeq_one, TauCeti.nesterovWeight_zero]
  | succ k ih =>
    rw [apgMomentumSeq_succ, TauCeti.nesterovWeight_succ, ih]

/-- The shifted APG momentum sequence `k \mapsto d_{k+1}` satisfies
`TauCeti.IsNesterovWeightSeq`. -/
theorem isNesterovWeightSeq_apgMomentumSeq_succ :
    TauCeti.IsNesterovWeightSeq (fun k ↦ apgMomentumSeq (k + 1)) := by
  simpa only [funext apgMomentumSeq_succ_eq_nesterovWeight] using
    TauCeti.isNesterovWeightSeq_nesterovWeight

/-- Strict monotonicity `d_{k+1} < d_{k+2}` of the Nesterov momentum sequence for `k \ge 1`. -/
theorem apgMomentumSeq_strictMono_succ (k : ℕ) :
    apgMomentumSeq (k + 1) < apgMomentumSeq (k + 2) := by
  rw [apgMomentumSeq_succ (k + 1)]
  have h1 : 1 ≤ apgMomentumSeq (k + 1) := one_le_apgMomentumSeq_succ k
  have hlt : 2 * apgMomentumSeq (k + 1) - 1 < Real.sqrt (1 + 4 * apgMomentumSeq (k + 1) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  linarith

/-- APG extrapolation step size `t_k = \frac{d_k - 1}{d_k}` for `k \ge 1`. -/
def apgStepSize (k : ℕ) : ℝ := (apgMomentumSeq k - 1) / apgMomentumSeq k

/-- Definitional equation for `apgStepSize`. -/
theorem apgStepSize_def (k : ℕ) :
    apgStepSize k = (apgMomentumSeq k - 1) / apgMomentumSeq k := rfl

/-- At `k = 1`, `d_0 = 0` yields `d_1 = 1` and hence `t_1 = 0`. -/
@[simp]
theorem apgStepSize_one : apgStepSize 1 = 0 := by simp [apgStepSize_def]

/-- Nonnegativity `0 \le t_{k+1}` of the APG extrapolation step size for all `k \in \mathbb{N}`. -/
theorem apgStepSize_nonneg_succ (k : ℕ) : 0 ≤ apgStepSize (k + 1) := by
  rw [apgStepSize_def]
  exact div_nonneg (sub_nonneg.mpr (one_le_apgMomentumSeq_succ k)) (apgMomentumSeq_succ_pos k).le

/-- Strict positivity `0 < t_{k+2}` of the APG extrapolation step size for all `k \ge 2`. -/
theorem apgStepSize_pos_succ_succ (k : ℕ) : 0 < apgStepSize (k + 2) := by
  rw [apgStepSize_def]
  exact div_pos (sub_pos.mpr (one_lt_apgMomentumSeq_succ_succ k)) (apgMomentumSeq_succ_pos (k + 1))

/-- Strict upper bound `t_{k+1} < 1` of the APG extrapolation step size for all `k \ge 1`. -/
theorem apgStepSize_lt_one_succ (k : ℕ) : apgStepSize (k + 1) < 1 := by
  rw [apgStepSize_def, div_lt_one (apgMomentumSeq_succ_pos k)]
  linarith

/-- Complementary Nesterov step-size identity `1 - t_{k+1} = 1 / d_{k+1}`. -/
theorem one_sub_apgStepSize_succ (k : ℕ) :
    1 - apgStepSize (k + 1) = 1 / apgMomentumSeq (k + 1) := by
  rw [apgStepSize_def]
  have hd : apgMomentumSeq (k + 1) ≠ 0 := apgMomentumSeq_succ_ne_zero k
  field_simp
  ring

/-- Fundamental Nesterov momentum identity `d_{k+2}^2 t_{k+2} = d_{k+1}^2`. -/
theorem apgMomentumSeq_sq_mul_apgStepSize (k : ℕ) :
    apgMomentumSeq (k + 2) ^ 2 * apgStepSize (k + 2) = apgMomentumSeq (k + 1) ^ 2 := by
  rw [apgStepSize_def]
  have hd : apgMomentumSeq (k + 2) ≠ 0 := apgMomentumSeq_succ_ne_zero (k + 1)
  have hmul :
      apgMomentumSeq (k + 2) ^ 2 * ((apgMomentumSeq (k + 2) - 1) / apgMomentumSeq (k + 2)) =
        apgMomentumSeq (k + 2) ^ 2 - apgMomentumSeq (k + 2) := by field_simp
  rw [hmul]
  exact apgMomentumSeq_sq_sub_self (k + 1)

/-! ### Element-Wise Unit-Modulus Projection and APG Update -/

/-- Element-wise Euclidean projection onto the unit-modulus torus `|\theta_n| = 1`:
`\mathrm{Proj}(\xi)_n = \xi_n / |\xi_n|` when `\xi_n \ne 0`, and `e^{j \varphi_{0,n}}` when
`\xi_n = 0`. -/
def unitModulusProj {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ) (n : Fin Mi) : ℂ :=
  if ξ n ≠ 0 then ξ n / (‖ξ n‖ : ℂ) else Complex.exp (Complex.I * (φ0 n : ℂ))

/-- Definitional equation for `unitModulusProj`. -/
theorem unitModulusProj_def {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ) (n : Fin Mi) :
    unitModulusProj φ0 ξ n =
      if ξ n ≠ 0 then ξ n / (‖ξ n‖ : ℂ) else Complex.exp (Complex.I * (φ0 n : ℂ)) := rfl

/-- Evaluation of `unitModulusProj` at a nonzero coordinate `\xi_n \ne 0`. -/
theorem unitModulusProj_of_ne_zero {Mi : ℕ} (φ0 : Fin Mi → ℝ) {ξ : Fin Mi → ℂ} {n : Fin Mi}
    (hξ : ξ n ≠ 0) : unitModulusProj φ0 ξ n = ξ n / (‖ξ n‖ : ℂ) := by
  rw [unitModulusProj_def]
  split_ifs
  rfl

/-- Evaluation of `unitModulusProj` at a zero coordinate `\xi_n = 0`. -/
theorem unitModulusProj_of_eq_zero {Mi : ℕ} (φ0 : Fin Mi → ℝ) {ξ : Fin Mi → ℂ} {n : Fin Mi}
    (hξ : ξ n = 0) : unitModulusProj φ0 ξ n = Complex.exp (Complex.I * (φ0 n : ℂ)) := by
  rw [unitModulusProj_def]
  split_ifs with h
  · exact absurd hξ h
  · rfl

/-- The output of `unitModulusProj` satisfies `IsUnitModulusPhase` (`|\theta_n| = 1`). -/
theorem isUnitModulusPhase_unitModulusProj {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ) :
    IsUnitModulusPhase (unitModulusProj φ0 ξ) := by
  intro n
  rw [unitModulusProj_def]
  split_ifs with h
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  · rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (φ0 n)

section
open PaperLib

/-- When `\xi_n \ne 0` (or when the fallback phase `\varphi_{0,n} = 0`), `unitModulusProj` agrees
with canonical `Optimization.unitModulusNormalize`. -/
theorem unitModulusProj_of_ne_zero_eq_unitModulusNormalize {Mi : ℕ} (φ0 : Fin Mi → ℝ)
    {ξ : Fin Mi → ℂ} {n : Fin Mi} (hξ : ξ n ≠ 0) :
    unitModulusProj φ0 ξ n = Optimization.unitModulusNormalize ξ n := by
  rw [unitModulusProj_of_ne_zero φ0 hξ, Optimization.unitModulusNormalize_def]
  split_ifs with h
  · exact absurd h hξ
  · rfl

/-- With zero fallback angle `\varphi_0 = 0`, `unitModulusProj` coincides identically with
`Optimization.unitModulusNormalize`. -/
theorem unitModulusProj_zero_eq_unitModulusNormalize {Mi : ℕ} (ξ : Fin Mi → ℂ) :
    unitModulusProj (fun _ ↦ 0) ξ = Optimization.unitModulusNormalize ξ := by
  ext n
  by_cases hξ : ξ n = 0
  · simp [unitModulusProj_of_eq_zero _ hξ, Optimization.unitModulusNormalize_def, hξ]
  · exact unitModulusProj_of_ne_zero_eq_unitModulusNormalize _ hξ

end

private lemma norm_sub_sq_unit_eq {u w : ℂ} (hu : ‖u‖ = 1) :
    ‖u - w‖ ^ 2 = 1 + ‖w‖ ^ 2 - 2 * (star u * w).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hu, one_pow]
  simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma star_unitDivNorm_mul_self {z : ℂ} (hz : z ≠ 0) :
    (star (z / (‖z‖ : ℂ)) * z).re = ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdiv : star (z / (‖z‖ : ℂ)) * z = ((‖z‖ : ℝ) : ℂ) := by
    rw [star_div₀, RCLike.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [hdiv, Complex.ofReal_re]

/-- Coordinatewise Euclidean projection optimality onto the unit circle: for any `z \in \mathbb{C}`
with `|z| = 1`, `|\mathrm{Proj}(\xi)_n - \xi_n|^2 \le |z - \xi_n|^2`. -/
theorem norm_sub_sq_unitModulusProj_entry_le {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ)
    (n : Fin Mi) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖unitModulusProj φ0 ξ n - ξ n‖ ^ 2 ≤ ‖z - ξ n‖ ^ 2 := by
  have hp : ‖unitModulusProj φ0 ξ n‖ = 1 := isUnitModulusPhase_unitModulusProj φ0 ξ n
  rw [norm_sub_sq_unit_eq hp, norm_sub_sq_unit_eq hz]
  by_cases hξ : ξ n = 0
  · simp [hξ]
  · have hproj_inner : (star (unitModulusProj φ0 ξ n) * ξ n).re = ‖ξ n‖ := by
      rw [unitModulusProj_of_ne_zero φ0 hξ]
      exact star_unitDivNorm_mul_self hξ
    have hz_inner : (star z * ξ n).re ≤ ‖ξ n‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star, hz, one_mul]
    linarith

/-- Global Euclidean projection optimality onto the unit torus: for every `\theta` satisfying
`IsUnitModulusPhase \theta`,
`\sum_n |\mathrm{Proj}(\xi)_n - \xi_n|^2 \le \sum_n |\theta_n - \xi_n|^2`. -/
theorem sum_norm_sub_sq_unitModulusProj_le {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ)
    {θ : Fin Mi → ℂ} (hθ : IsUnitModulusPhase θ) :
    ∑ n : Fin Mi, ‖unitModulusProj φ0 ξ n - ξ n‖ ^ 2 ≤ ∑ n : Fin Mi, ‖θ n - ξ n‖ ^ 2 :=
  Finset.sum_le_sum fun n _ ↦ norm_sub_sq_unitModulusProj_entry_le φ0 ξ n (hθ n)

/-- Global Euclidean distance optimality of `unitModulusProj` on
`EuclideanSpace \mathbb{C} (\mathrm{Fin}\, M_i)` over the unit torus `IsUnitModulusPhase`. -/
theorem dist_unitModulusProj_le {Mi : ℕ} (φ0 : Fin Mi → ℝ) (ξ : Fin Mi → ℂ)
    {θ : Fin Mi → ℂ} (hθ : IsUnitModulusPhase θ) :
    dist (WithLp.toLp 2 (unitModulusProj φ0 ξ)) (WithLp.toLp 2 ξ) ≤
      dist (WithLp.toLp 2 θ) (WithLp.toLp 2 ξ) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa only [dist_eq_norm] using sum_norm_sub_sq_unitModulusProj_le φ0 ξ hθ

/-- Uniqueness of the Euclidean projection onto the unit torus when `\xi_n \ne 0` for all `n`. -/
theorem eq_unitModulusProj_of_sum_norm_sub_sq_eq {Mi : ℕ} (φ0 : Fin Mi → ℝ)
    {ξ : Fin Mi → ℂ} (hξ : ∀ n : Fin Mi, ξ n ≠ 0)
    {θ : Fin Mi → ℂ} (hθ : IsUnitModulusPhase θ)
    (heq : ∑ n : Fin Mi, ‖θ n - ξ n‖ ^ 2 =
      ∑ n : Fin Mi, ‖unitModulusProj φ0 ξ n - ξ n‖ ^ 2) :
    θ = unitModulusProj φ0 ξ := by
  have hterm :
      ∀ n ∈ (Finset.univ : Finset (Fin Mi)),
        ‖unitModulusProj φ0 ξ n - ξ n‖ ^ 2 = ‖θ n - ξ n‖ ^ 2 := by
    rw [← Finset.sum_eq_sum_iff_of_le
      (fun n _ ↦ norm_sub_sq_unitModulusProj_entry_le φ0 ξ n (hθ n))]
    exact heq.symm
  ext n
  have hpt : ‖unitModulusProj φ0 ξ n - ξ n‖ ^ 2 = ‖θ n - ξ n‖ ^ 2 :=
    hterm n (Finset.mem_univ n)
  set u := unitModulusProj φ0 ξ n
  have hu : ‖u‖ = 1 := isUnitModulusPhase_unitModulusProj φ0 ξ n
  have hz : ‖θ n‖ = 1 := hθ n
  rw [norm_sub_sq_unit_eq hu, norm_sub_sq_unit_eq hz] at hpt
  have hr : 0 < ‖ξ n‖ := norm_pos_iff.mpr (hξ n)
  have hproj_inner : (star u * ξ n).re = ‖ξ n‖ := by
    simp only [u, unitModulusProj_of_ne_zero φ0 (hξ n)]
    exact star_unitDivNorm_mul_self (hξ n)
  have hz_inner : (star (θ n) * ξ n).re = ‖ξ n‖ := by linarith
  have hzu_re : (star (θ n) * u).re = 1 := by
    have hrew : star (θ n) * u = ((1 / ‖ξ n‖ : ℝ) : ℂ) * (star (θ n) * ξ n) := by
      simp only [u, unitModulusProj_of_ne_zero φ0 (hξ n)]
      push_cast
      ring
    rw [hrew, Complex.re_ofReal_mul, hz_inner]
    field_simp
  have hdiff_sq : ‖θ n - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_unit_eq hz, hu, hzu_re]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- APG extrapolation step
`\omega^k = \theta^k + t_k (\theta^k - \theta^{k-1})`. -/
def apgExtrapolate {Mi : ℕ} (t : ℝ) (θ θPrev : Fin Mi → ℂ) : Fin Mi → ℂ :=
  fun n ↦ θ n + (t : ℂ) * (θ n - θPrev n)

/-- Definitional equation for `apgExtrapolate`. -/
theorem apgExtrapolate_def {Mi : ℕ} (t : ℝ) (θ θPrev : Fin Mi → ℂ) :
    apgExtrapolate t θ θPrev = fun n ↦ θ n + (t : ℂ) * (θ n - θPrev n) := rfl

/-- Entrywise evaluation of `apgExtrapolate`. -/
@[simp, grind =]
theorem apgExtrapolate_apply {Mi : ℕ} (t : ℝ) (θ θPrev : Fin Mi → ℂ) (n : Fin Mi) :
    apgExtrapolate t θ θPrev n = θ n + (t : ℂ) * (θ n - θPrev n) := rfl

/-- At `t = 0` (which occurs at iteration `k = 1` via `apgStepSize_one`), extrapolation reduces
to `\omega^1 = \theta^1`. -/
@[simp]
theorem apgExtrapolate_zero {Mi : ℕ} (θ θPrev : Fin Mi → ℂ) :
    apgExtrapolate 0 θ θPrev = θ := by
  ext n
  simp [apgExtrapolate_apply]

/-- Single APG phase-shift update:
`\theta^{k+1} = \mathrm{Proj}_{|\theta_n|=1}(\omega^k - (\tau^k)^{-1} \nabla_\theta g(\theta^k))`.
-/
def apgPhaseUpdate {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (τ t : ℝ) (φ0 : Fin Mi → ℝ) (θ θPrev : Fin Mi → ℂ) : Fin Mi → ℂ :=
  unitModulusProj φ0
    (fun n ↦ apgExtrapolate t θ θPrev n - ((1 / τ : ℝ) : ℂ) * phaseGrad C H1 Hm H2 G Y Z θ n)

/-- Definitional equation for `apgPhaseUpdate`. -/
theorem apgPhaseUpdate_def {Mr Mi Mt Ms : ℕ} (C : ℝ) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (τ t : ℝ) (φ0 : Fin Mi → ℝ) (θ θPrev : Fin Mi → ℂ) :
    apgPhaseUpdate C H1 Hm H2 G Y Z τ t φ0 θ θPrev =
      unitModulusProj φ0
        (fun n ↦ apgExtrapolate t θ θPrev n -
          ((1 / τ : ℝ) : ℂ) * phaseGrad C H1 Hm H2 G Y Z θ n) := rfl

/-- Every iterate produced by `apgPhaseUpdate` satisfies the unit-modulus constraint
`IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_apgPhaseUpdate {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Y Z : Matrix (Fin Mr) (Fin Mr) ℂ) (τ t : ℝ) (φ0 : Fin Mi → ℝ)
    (θ θPrev : Fin Mi → ℂ) :
    IsUnitModulusPhase (apgPhaseUpdate C H1 Hm H2 G Y Z τ t φ0 θ θPrev) :=
  isUnitModulusPhase_unitModulusProj φ0 _

/-! ### Non-Hermitian Dual Witness -/

/-- Explicit `2 \times 2` witness with non-Hermitian dual matrix `Z = !![0, 1; 0, 0]`, showing
that `phaseGrad` disagrees with `generalPhaseGrad` (and with the exact Wirtinger conjugate
derivative `10` at coordinate `0`) when `Z` is not Hermitian, whereas both coincide for every
Hermitian `Z'`. -/
theorem nonHermitian_grad_witness :
    let H1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; Complex.I, 1]
    let Hm : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H2 : Matrix (Fin 2) (Fin 2) ℂ := 0
    let G : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let θ : Fin 2 → ℂ := fun _ ↦ 1
    Y.IsHermitian ∧
      IsTransmitPowerFeasible G ∧
      IsUnitModulusPhase θ ∧
      ¬ Z.IsHermitian ∧
      phaseGrad 1 H1 Hm H2 G Y Z θ 0 = 10 - 2 * Complex.I ∧
      generalPhaseGrad 1 H1 Hm H2 G Y Z θ 0 = 10 ∧
      ((deriv (fun x : ℝ ↦ phaseSubproblemObj 1 H1 Hm H2 G Y Z
          (Function.update θ 0 (θ 0 + (x : ℂ)))) 0 : ℂ) +
        Complex.I * (deriv (fun y : ℝ ↦ phaseSubproblemObj 1 H1 Hm H2 G Y Z
          (Function.update θ 0 (θ 0 + (y : ℂ) * Complex.I))) 0 : ℂ)) / 2 = 10 ∧
      phaseGrad 1 H1 Hm H2 G Y Z θ ≠ generalPhaseGrad 1 H1 Hm H2 G Y Z θ ∧
      ∀ Z' : Matrix (Fin 2) (Fin 2) ℂ, Z'.IsHermitian →
        generalPhaseGrad 1 H1 Hm H2 G Y Z' θ = phaseGrad 1 H1 Hm H2 G Y Z' θ := by
  intro H1 Hm H2 G Y Z θ
  have hY : Y.IsHermitian := Matrix.isHermitian_one
  have hG : IsTransmitPowerFeasible G := by
    rw [isTransmitPowerFeasible_iff_sum_normSq]
    simp [G, Fin.sum_univ_two]
    norm_num
  have hθ : IsUnitModulusPhase θ := fun n ↦ by simp [θ]
  have hZ : ¬ Z.IsHermitian := by
    intro hHerm
    have h01 := hHerm.apply 0 1
    simp [Z] at h01
  have hpg0 : phaseGrad 1 H1 Hm H2 G Y Z θ 0 = 10 - 2 * Complex.I := by
    simp only [phaseGrad_apply, phaseResidual_def, effectiveChannel_def, irsReflectionMatrix_def,
      H1, Hm, H2, G, Y, Z, θ, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul, Complex.ofReal_one]
    apply Complex.ext
    · simp; norm_num
    · simp
  have hgg0 : generalPhaseGrad 1 H1 Hm H2 G Y Z θ 0 = 10 := by
    simp only [generalPhaseGrad_apply, phaseResidual_def, effectiveChannel_def,
      irsReflectionMatrix_def, H1, Hm, H2, G, Y, Z, θ, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul,
      Complex.ofReal_one]
    apply Complex.ext
    · simp; norm_num
    · simp
  have hwirt :
      ((deriv (fun x : ℝ ↦ phaseSubproblemObj 1 H1 Hm H2 G Y Z
          (Function.update θ 0 (θ 0 + (x : ℂ)))) 0 : ℂ) +
        Complex.I * (deriv (fun y : ℝ ↦ phaseSubproblemObj 1 H1 Hm H2 G Y Z
          (Function.update θ 0 (θ 0 + (y : ℂ) * Complex.I))) 0 : ℂ)) / 2 = 10 := by
    rw [wirtingerDeriv_phaseSubproblemObj_general, hgg0]
  have hne : phaseGrad 1 H1 Hm H2 G Y Z θ ≠ generalPhaseGrad 1 H1 Hm H2 G Y Z θ := by
    intro heq
    have h0 : phaseGrad 1 H1 Hm H2 G Y Z θ 0 = generalPhaseGrad 1 H1 Hm H2 G Y Z θ 0 :=
      congrFun heq 0
    rw [hpg0, hgg0] at h0
    have him := congrArg Complex.im h0
    simp at him
  refine ⟨hY, hG, hθ, hZ, hpg0, hgg0, hwirt, hne, fun Z' hZ' ↦ ?_⟩
  exact generalPhaseGrad_eq_phaseGrad_of_isHermitian 1 H1 Hm H2 G hY hZ' θ

end Papers.arxiv_2510_26279
