module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21889.CGNSGaussianCIR

/-!
# Conditionally Linear 1D Equilibrium Filter/Smoother Formulas and Whitening

Formalization of Section 2.3.6 (`sec:Backward_CIR_Linear`, Eq. (22) `eq:reduced_model`),
Appendix F (`sec:Linear_Dynamics_y` 1D noise whitening reduction), and the equilibrium algebraic
Riccati/Sylvester formulas of Appendix H (`sec:Back_CIR_Linear_Thm_Proof`, `main.tex:1058-1095`)
under standard Lean axioms. `main.tex:1066` prints $(\lambda^y)^2$ instead of $\lambda^y$ in
$R_{\mathrm{s}}^\infty$; `eqSmootherVar` uses the repaired Sylvester solution (see
`ErrataBackward.lean`). Also proves the exact closed-form geometric relaxation of
`mkOnlineSmootherCov` at stationary filter covariance `Rf_inf = eqFilterVar` toward
`eqSmootherVar`, its `dt → 0⁺` convergence, and uniform two-sided covariance bounds without
external `hRs_bounds` assumptions.

## Main declarations

* `Papers.arxiv_2510_21889.reducedModelCoeffs`,
  `Papers.arxiv_2510_21889.cgnsF_reducedModelCoeffs_apply`,
  `Papers.arxiv_2510_21889.onlineCovResidual_reducedModelCoeffs_apply`: 1D conditionally linear
  CGNS coefficients and `O(dt)` cancellations.
* `Papers.arxiv_2510_21889.psiVal`, `Papers.arxiv_2510_21889.eqFilterVar`,
  `Papers.arxiv_2510_21889.eqSmootherDecayRate`, `Papers.arxiv_2510_21889.eqSmootherVar`,
  `Papers.arxiv_2510_21889.eqFilterVar_riccati`,
  `Papers.arxiv_2510_21889.eqSmootherVar_sylvester`: steady-state algebraic Riccati/Sylvester
  equilibrium quantities.
* `Papers.arxiv_2510_21889.mkOnlineSmootherCov_eqFilterVar_closedForm`,
  `Papers.arxiv_2510_21889.tendsto_discreteEqSmootherVar_nhdsGT_zero`,
  `Papers.arxiv_2510_21889.mkOnlineSmootherCov_eqFilterVar_bounds`: exact geometric smoother
  covariance relaxation and uniform two-sided bounds.
* `Papers.arxiv_2510_21889.correlated1DCoeffs`, `Papers.arxiv_2510_21889.whitenedSigY`,
  `Papers.arxiv_2510_21889.whitenedLamY`, `Papers.arxiv_2510_21889.whiteningOrthoMatrix`,
  `Papers.arxiv_2510_21889.whitenedReducedCoeffs`,
  `Papers.arxiv_2510_21889.cgnsE_whitenedReducedCoeffs`: 1D orthogonal noise whitening.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.6, Eq. (22).
  - Appendix F: orthogonal whitening reduction.
  - Appendix H (`\label{sec:Back_CIR_Linear_Thm_Proof}`, `main.tex:1058-1095`): equilibrium filter
    and smoother algebraic quantities.

## Formalization Notes

* `main.tex:1066` prints $(\lambda^y)^2$ instead of $\lambda^y$
  in the steady-state smoother variance denominator; `eqSmootherVar` uses the repaired algebraic
  Sylvester solution $R_{\mathrm{s}}^\infty = (\sigma^y)^2 / (2 G^{y,\infty})$ (verified against
  the paper formula in `ErrataBackward.lean`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2510_21889

/-! ### 1. 1D Conditionally Linear System (`eq:reduced_model`) -/

section ReducedModel

private lemma mat1_eq {A B : Matrix (Fin 1) (Fin 1) ℝ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

private lemma mat1_mul_apply (A B : Matrix (Fin 1) (Fin 1) ℝ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one]

private lemma mat1_of (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = a := rfl

private lemma mat1_gram (a b c d : Matrix (Fin 1) (Fin 1) ℝ) :
    (a * bᵀ + c * dᵀ) 0 0 = a 0 0 * b 0 0 + c 0 0 * d 0 0 := by
  simp only [Matrix.add_apply, mat1_mul_apply, Matrix.transpose_apply]

private lemma mat1_inv (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  by_cases ha : a = 0
  · subst ha; simp [show (!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 0 from mat1_eq rfl]
  · exact Matrix.inv_eq_right_inv (mat1_eq (by rw [mat1_mul_apply]; exact mul_inv_cancel₀ ha))

/-- 1D conditionally linear CGNS coefficients with uncorrelated scalar additive noises. -/
def reducedModelCoeffs (lamX lamY sigX sigY fx fy : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  lambdaX := !![lamX]; fx := ![fx]; sigmaX1 := !![sigX]; sigmaX2 := 0
  lambdaY := !![lamY]; fy := ![fy]; sigmaY1 := 0; sigmaY2 := !![sigY]

section
variable (lamX lamY sigX sigY fx fy : ℝ)

/-- Field accessor simp lemma for `lambdaX` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_lambdaX :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).lambdaX = !![lamX] := (rfl)
/-- Field accessor simp lemma for `fx` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_fx :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).fx = ![fx] := (rfl)
/-- Field accessor simp lemma for `sigmaX1` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_sigmaX1 :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).sigmaX1 = !![sigX] := (rfl)
/-- Field accessor simp lemma for `sigmaX2` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_sigmaX2 :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).sigmaX2 = 0 := (rfl)
/-- Field accessor simp lemma for `lambdaY` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_lambdaY :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).lambdaY = !![lamY] := (rfl)
/-- Field accessor simp lemma for `fy` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_fy :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).fy = ![fy] := (rfl)
/-- Field accessor simp lemma for `sigmaY1` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_sigmaY1 :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).sigmaY1 = 0 := (rfl)
/-- Field accessor simp lemma for `sigmaY2` of `reducedModelCoeffs`. -/
@[simp] theorem reducedModelCoeffs_sigmaY2 :
    (reducedModelCoeffs lamX lamY sigX sigY fx fy).sigmaY2 = !![sigY] := (rfl)

/-- Observed-observed noise Gramian `!![sigX ^ 2]` of `reducedModelCoeffs`. -/
@[simp] theorem cgnsGramXX_reducedModelCoeffs :
    cgnsGramXX (reducedModelCoeffs lamX lamY sigX sigY fx fy) = !![sigX ^ 2] :=
  mat1_eq ((mat1_gram _ _ _ _).trans (by change sigX * sigX + 0 * 0 = sigX ^ 2; ring))

/-- Vanishing cross-noise Gramian `cgnsGramXY = 0` of `reducedModelCoeffs`. -/
@[simp] theorem cgnsGramXY_reducedModelCoeffs :
    cgnsGramXY (reducedModelCoeffs lamX lamY sigX sigY fx fy) = 0 :=
  mat1_eq ((mat1_gram _ _ _ _).trans (by change sigX * 0 + 0 * sigY = 0; ring))

/-- Vanishing transposed cross-noise Gramian `cgnsGramYX = 0` of `reducedModelCoeffs`. -/
@[simp] theorem cgnsGramYX_reducedModelCoeffs :
    cgnsGramYX (reducedModelCoeffs lamX lamY sigX sigY fx fy) = 0 := by
  rw [cgnsGramYX_eq_transpose_cgnsGramXY, cgnsGramXY_reducedModelCoeffs, Matrix.transpose_zero]

/-- Latent-latent noise Gramian `!![sigY ^ 2]` of `reducedModelCoeffs`. -/
@[simp] theorem cgnsGramYY_reducedModelCoeffs :
    cgnsGramYY (reducedModelCoeffs lamX lamY sigX sigY fx fy) = !![sigY ^ 2] :=
  mat1_eq ((mat1_gram _ _ _ _).trans (by change 0 * 0 + sigY * sigY = sigY ^ 2; ring))

/-- Evaluation of `cgnsGx` on `reducedModelCoeffs`. -/
@[simp] theorem cgnsGx_reducedModelCoeffs (Rf : ℝ) :
    cgnsGx (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] = !![lamX] := by
  rw [cgnsGx_of_gramXY_eq_zero (cgnsGramXY_reducedModelCoeffs _ _ _ _ _ _) _,
    reducedModelCoeffs_lambdaX]

/-- Evaluation of `cgnsGy` on `reducedModelCoeffs` at scalar covariance `Rf`. -/
@[simp] theorem cgnsGy_reducedModelCoeffs (Rf : ℝ) :
    cgnsGy (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] = !![lamY + sigY ^ 2 / Rf] := by
  let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
  rw [show cgnsGy c !![Rf] = c.lambdaY + cgnsGramYY c * !![Rf]⁻¹ from rfl,
    reducedModelCoeffs_lambdaY, cgnsGramYY_reducedModelCoeffs, mat1_inv]
  exact mat1_eq (by simp [div_eq_mul_inv])

/-- Evaluation of Kalman gain `cgnsK` on `reducedModelCoeffs`. -/
@[simp] theorem cgnsK_reducedModelCoeffs (Rf : ℝ) :
    cgnsK (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] = !![lamX / sigX ^ 2] := by
  let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
  rw [show cgnsK c !![Rf] = (cgnsGramXX c)⁻¹ * cgnsGx c !![Rf] from rfl,
    cgnsGramXX_reducedModelCoeffs, cgnsGx_reducedModelCoeffs, mat1_inv]
  exact mat1_eq (by simp [mat1_mul_apply, div_eq_mul_inv, mul_comm])

/-- Scalar `(0, 0)` entry formula for `cgnsH` on `reducedModelCoeffs`. -/
theorem cgnsH_reducedModelCoeffs_apply (Rf : ℝ) :
    cgnsH (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] 0 0 =
      Rf⁻¹ * (2 * lamY * Rf + sigY ^ 2) := by
  let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
  rw [show cgnsH c !![Rf] = !![Rf]⁻¹ * (c.lambdaY * !![Rf] + !![Rf] * c.lambdaYᵀ +
    cgnsGramYY c) from rfl, reducedModelCoeffs_lambdaY, cgnsGramYY_reducedModelCoeffs, mat1_inv]
  simp only [Matrix.add_apply, Matrix.transpose_apply, mat1_mul_apply, mat1_of]; ring

/-- Matrix formula for `cgnsH` on `reducedModelCoeffs` when `Rf ≠ 0`. -/
theorem cgnsH_reducedModelCoeffs_of_ne_zero {Rf : ℝ} (hRf : Rf ≠ 0) :
    cgnsH (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] = !![2 * lamY + sigY ^ 2 / Rf] :=
  mat1_eq (by rw [cgnsH_reducedModelCoeffs_apply, mat1_of]; field_simp [hRf])

/-- Evaluation of online propagation matrix `cgnsE` on `reducedModelCoeffs`. -/
@[simp] theorem cgnsE_reducedModelCoeffs (Rf dt : ℝ) :
    cgnsE (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] dt =
      !![1 - dt * (lamY + sigY ^ 2 / Rf)] := by
  rw [cgnsE_of_gramXY_eq_zero (cgnsGramXY_reducedModelCoeffs _ _ _ _ _ _),
    cgnsGy_reducedModelCoeffs]
  exact mat1_eq (by simp)

/-- Leading-order cancellation (`Kᵀ - λxᵀ GxxInv = 0`) leaving `cgnsF = O(dt)`. -/
theorem cgnsF_reducedModelCoeffs_apply {Rf : ℝ} (hRf : Rf ≠ 0) (dt : ℝ) :
    cgnsF (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] dt 0 0 =
      dt * ((lamY * Rf + sigY ^ 2) * (lamX / sigX ^ 2)) := by
  let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
  rw [show cgnsF c !![Rf] dt = -(!![Rf] * ((cgnsK c !![Rf])ᵀ + dt • ((cgnsGx c !![Rf])ᵀ *
      cgnsK c !![Rf] * !![Rf] * (cgnsK c !![Rf])ᵀ - !![Rf]⁻¹ * (cgnsH c !![Rf])ᵀ * !![Rf] *
      (cgnsK c !![Rf])ᵀ + c.lambdaYᵀ * (cgnsK c !![Rf])ᵀ) - c.lambdaXᵀ * ((cgnsGramXX c)⁻¹ +
      dt • (cgnsK c !![Rf] * !![Rf] * (cgnsK c !![Rf])ᵀ)))) from rfl,
    reducedModelCoeffs_lambdaX, reducedModelCoeffs_lambdaY, cgnsGx_reducedModelCoeffs,
    cgnsK_reducedModelCoeffs, cgnsGramXX_reducedModelCoeffs,
    cgnsH_reducedModelCoeffs_of_ne_zero _ _ _ _ _ _ hRf, mat1_inv, mat1_inv]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, mat1_mul_apply, mat1_of, smul_eq_mul]
  by_cases hsigX : sigX = 0
  · subst hsigX; simp
  · field_simp [hRf, hsigX]; ring

/-- Explicit `O(dt)` and `dt^2` expansion of `onlineCovResidual` for `reducedModelCoeffs`. -/
theorem onlineCovResidual_reducedModelCoeffs_apply {Rf : ℝ} (hRf : Rf ≠ 0) (dt : ℝ) :
    onlineCovResidual (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![Rf] dt 0 0 =
      sigY ^ 2 * dt + dt ^ 2 * ((lamY * Rf + sigY ^ 2) * (lamY - lamX ^ 2 * Rf / sigX ^ 2)) := by
  let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
  rw [show onlineCovResidual c !![Rf] dt = !![Rf] - cgnsE c !![Rf] dt * (1 + dt • c.lambdaY) *
      !![Rf] - dt • (cgnsF c !![Rf] dt * c.lambdaX * !![Rf]) from rfl,
    reducedModelCoeffs_lambdaX, reducedModelCoeffs_lambdaY, cgnsE_reducedModelCoeffs,
    show cgnsF c !![Rf] dt = !![cgnsF c !![Rf] dt 0 0] from mat1_eq rfl,
    cgnsF_reducedModelCoeffs_apply _ _ _ _ _ _ hRf dt]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    mat1_mul_apply, mat1_of, smul_eq_mul]
  by_cases hsigX : sigX = 0
  · subst hsigX; simp; field_simp [hRf]; ring
  · field_simp [hRf, hsigX]; ring

end

end ReducedModel

/-! ### 2. Equilibrium Filter/Smoother Quantities and Closed-Form Relaxation -/

section Equilibrium

/-- Auxiliary discriminant $\Psi := (\lambda^y \sigma^x)^2 + (\lambda^x \sigma^y)^2$. -/
def psiVal (lamX lamY sigX sigY : ℝ) : ℝ := (lamY * sigX) ^ 2 + (lamX * sigY) ^ 2

/-- Definitional unfolding of `psiVal`. -/
theorem psiVal_def (lamX lamY sigX sigY : ℝ) :
    psiVal lamX lamY sigX sigY = (lamY * sigX) ^ 2 + (lamX * sigY) ^ 2 := (rfl)

/-- Steady-state filter equilibrium variance $R_{\mathrm{f}}^\infty$ (Riccati solution). -/
noncomputable def eqFilterVar (lamX lamY sigX sigY : ℝ) : ℝ :=
  (lamY * sigX ^ 2 + sigX * √(psiVal lamX lamY sigX sigY)) / lamX ^ 2

/-- Definitional unfolding of `eqFilterVar`. -/
theorem eqFilterVar_def (lamX lamY sigX sigY : ℝ) :
    eqFilterVar lamX lamY sigX sigY =
      (lamY * sigX ^ 2 + sigX * √(psiVal lamX lamY sigX sigY)) / lamX ^ 2 := (rfl)

/-- Steady-state smoother decay rate $G^{y,\infty} = \sqrt{\Psi} / \sigma^x$. -/
noncomputable def eqSmootherDecayRate (lamX lamY sigX sigY : ℝ) : ℝ :=
  √(psiVal lamX lamY sigX sigY) / sigX

/-- Definitional unfolding of `eqSmootherDecayRate`. -/
theorem eqSmootherDecayRate_def (lamX lamY sigX sigY : ℝ) :
    eqSmootherDecayRate lamX lamY sigX sigY = √(psiVal lamX lamY sigX sigY) / sigX := (rfl)

/-- Repaired smoother equilibrium variance
$R_{\mathrm{s}}^\infty = (\sigma^y)^2 / (2 (\lambda^y + (\sigma^y)^2 / R_{\mathrm{f}}^\infty))$.
-/
noncomputable def eqSmootherVar (lamX lamY sigX sigY : ℝ) : ℝ :=
  sigY ^ 2 / (2 * (lamY + sigY ^ 2 / eqFilterVar lamX lamY sigX sigY))

/-- Definitional unfolding of `eqSmootherVar`. -/
theorem eqSmootherVar_def (lamX lamY sigX sigY : ℝ) :
    eqSmootherVar lamX lamY sigX sigY =
      sigY ^ 2 / (2 * (lamY + sigY ^ 2 / eqFilterVar lamX lamY sigX sigY)) := (rfl)

/-- Strict positivity of the discriminant `psiVal` when `lamX ≠ 0` and `0 < sigY`. -/
theorem psiVal_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigY : 0 < sigY) :
    0 < psiVal lamX lamY sigX sigY :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hlamX hsigY.ne'))

/-- Strict radical bound `|lamY * sigX| < √(psiVal lamX lamY sigX sigY)` when `lamX ≠ 0` and
`0 < sigY`. -/
theorem abs_mul_lt_sqrt_psiVal {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigY : 0 < sigY) :
    |lamY * sigX| < √(psiVal lamX lamY sigX sigY) := by
  have := sq_pos_of_ne_zero (mul_ne_zero hlamX hsigY.ne')
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs, psiVal]; linarith

/-- Strict positivity of `√(psiVal lamX lamY sigX sigY) + lamY * sigX`. -/
theorem sqrt_psiVal_add_mul_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigY : 0 < sigY) :
    0 < √(psiVal lamX lamY sigX sigY) + lamY * sigX := by
  linarith [(abs_lt.mp (abs_mul_lt_sqrt_psiVal (lamY := lamY) (sigX := sigX) hlamX hsigY)).1]

/-- Strict positivity of the equilibrium filter variance `eqFilterVar`. -/
theorem eqFilterVar_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 0 < eqFilterVar lamX lamY sigX sigY := by
  have := sqrt_psiVal_add_mul_pos (lamY := lamY) (sigX := sigX) hlamX hsigY
  rw [eqFilterVar]; exact div_pos (by nlinarith) (sq_pos_of_ne_zero hlamX)

/-- Strict positivity of the equilibrium smoother decay rate `eqSmootherDecayRate`. -/
theorem eqSmootherDecayRate_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 0 < eqSmootherDecayRate lamX lamY sigX sigY :=
  div_pos (Real.sqrt_pos.mpr (psiVal_pos hlamX hsigY)) hsigX

private lemma eqFilterVar_riccati_mul {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0)
    (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    (2 * lamY * eqFilterVar lamX lamY sigX sigY + sigY ^ 2) * sigX ^ 2 =
      lamX ^ 2 * (eqFilterVar lamX lamY sigX sigY) ^ 2 := by
  set Rf := eqFilterVar lamX lamY sigX sigY
  have hsq := congrArg (· ^ 2) (show lamX ^ 2 * Rf - lamY * sigX ^ 2 = sigX *
    √(psiVal lamX lamY sigX sigY) by dsimp only [Rf, eqFilterVar]; field_simp [hlamX]; ring)
  rw [mul_pow, Real.sq_sqrt (psiVal_pos hlamX hsigY).le, psiVal] at hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show lamX ^ 2 * ((2 * lamY * Rf + sigY ^ 2) *
    sigX ^ 2 - lamX ^ 2 * Rf ^ 2) = 0 by linarith)).resolve_left (pow_ne_zero 2 hlamX))

/-- `eqFilterVar` solves the continuous-time 1D filter algebraic Riccati equation. -/
theorem eqFilterVar_riccati {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 2 * lamY * eqFilterVar lamX lamY sigX sigY + sigY ^ 2 -
      (lamX / sigX) ^ 2 * (eqFilterVar lamX lamY sigX sigY) ^ 2 = 0 := by
  have h := eqFilterVar_riccati_mul (lamY := lamY) hlamX hsigX hsigY
  field_simp [hsigX.ne']; linarith

/-- Equilibrium smoother decay rate ratio identity. -/
theorem eqSmootherDecayRate_eq_ratio {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0)
    (hsigX : 0 < sigX) (hsigY : 0 < sigY) : √(psiVal lamX lamY sigX sigY) /
      (lamX ^ 2 * eqFilterVar lamX lamY sigX sigY) * (√(psiVal lamX lamY sigX sigY) +
      lamY * sigX) = eqSmootherDecayRate lamX lamY sigX sigY := by
  have hsum : √(psiVal lamX lamY sigX sigY) + sigX * lamY ≠ 0 := by
    linarith [sqrt_psiVal_add_mul_pos (lamY := lamY) (sigX := sigX) hlamX hsigY]
  rw [eqFilterVar, show lamY * sigX ^ 2 + sigX * √(psiVal lamX lamY sigX sigY) =
    sigX * (√(psiVal lamX lamY sigX sigY) + sigX * lamY) by ring, eqSmootherDecayRate]
  field_simp [hlamX, hsigX.ne', hsum]

/-- Identity `G^{y,\infty} = \lambda^y + (\sigma^y)^2 / R_{\mathrm{f}}^\infty`. -/
theorem eqSmootherDecayRate_eq_lamY_add {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0)
    (hsigX : 0 < sigX) (hsigY : 0 < sigY) : eqSmootherDecayRate lamX lamY sigX sigY =
      lamY + sigY ^ 2 / eqFilterVar lamX lamY sigX sigY := by
  set Rf := eqFilterVar lamX lamY sigX sigY
  have hRf_pos : 0 < Rf := eqFilterVar_pos hlamX hsigX hsigY
  have hRf : lamX ^ 2 * Rf = lamY * sigX ^ 2 + sigX * √(psiVal lamX lamY sigX sigY) := by
    dsimp only [Rf, eqFilterVar]; field_simp [hlamX]
  rw [eqSmootherDecayRate]; field_simp [hRf_pos.ne', hsigX.ne']
  nlinarith [eqFilterVar_riccati_mul (lamY := lamY) hlamX hsigX hsigY, hRf]

/-- Identification of `eqSmootherDecayRate` with `cgnsGy` evaluated at `eqFilterVar`. -/
theorem eqSmootherDecayRate_eq_cgnsGy (lamY fx fy : ℝ) {lamX sigX sigY : ℝ}
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    eqSmootherDecayRate lamX lamY sigX sigY = cgnsGy
      (reducedModelCoeffs lamX lamY sigX sigY fx fy) !![eqFilterVar lamX lamY sigX sigY] 0 0 := by
  rw [cgnsGy_reducedModelCoeffs]; exact eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY

/-- Closed-form expression `eqSmootherVar = sigX * sigY^2 / (2 * √psiVal)`. -/
theorem eqSmootherVar_eq {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : eqSmootherVar lamX lamY sigX sigY =
      sigX * sigY ^ 2 / (2 * √(psiVal lamX lamY sigX sigY)) := by
  rw [eqSmootherVar, ← eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY, eqSmootherDecayRate]
  field_simp [hsigX.ne', (Real.sqrt_pos.mpr (psiVal_pos hlamX hsigY)).ne']

/-- Strict positivity of the equilibrium smoother variance `eqSmootherVar`. -/
theorem eqSmootherVar_pos {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 0 < eqSmootherVar lamX lamY sigX sigY := by
  rw [eqSmootherVar_eq hlamX hsigX hsigY]
  have := Real.sqrt_pos.mpr (psiVal_pos (lamY := lamY) (sigX := sigX) hlamX hsigY); positivity

/-- `eqSmootherVar` solves `2 G^{y,\infty} R_s^\infty = (\sigma^y)^2`. -/
theorem eqSmootherVar_sylvester {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) : 2 * eqSmootherDecayRate lamX lamY sigX sigY *
      eqSmootherVar lamX lamY sigX sigY = sigY ^ 2 := by
  rw [eqSmootherVar, ← eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY]
  field_simp [(eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY).ne']

/-- Assimilative uncertainty reduction: `eqSmootherVar < eqFilterVar`. -/
theorem eqSmootherVar_lt_eqFilterVar {lamX lamY sigX sigY : ℝ} (hlamX : lamX ≠ 0)
    (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    eqSmootherVar lamX lamY sigX sigY < eqFilterVar lamX lamY sigX sigY := by
  rw [eqSmootherVar_eq hlamX hsigX hsigY, eqFilterVar, ← sub_pos]
  have hsqrt := Real.sqrt_pos.mpr (psiVal_pos (lamY := lamY) (sigX := sigX) hlamX hsigY)
  have hsum := (sqrt_psiVal_add_mul_pos (lamY := lamY) (sigX := sigX) hlamX hsigY).ne'
  refine lt_of_lt_of_eq (by positivity : 0 < sigX * (√(psiVal lamX lamY sigX sigY) +
    lamY * sigX) ^ 2 / (2 * lamX ^ 2 * √(psiVal lamX lamY sigX sigY))) ?_
  field_simp [hlamX, hsqrt.ne']; ring_nf
  rw [Real.sq_sqrt (psiVal_pos hlamX hsigY).le, psiVal]; ring

/-- At `Rf = eqFilterVar`, the `dt^2` terms in `E^2 Rf + onlineCovResidual` cancel identically. -/
theorem oneStepCov_eqFilterVar {lamX lamY sigX sigY : ℝ} (fx fy dt : ℝ)
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    let c := reducedModelCoeffs lamX lamY sigX sigY fx fy
    let Rf := eqFilterVar lamX lamY sigX sigY; let E := cgnsE c !![Rf] dt
    (E * !![Rf] * Eᵀ + onlineCovResidual c !![Rf] dt) 0 0 =
      Rf - (2 * lamY * Rf + sigY ^ 2) * dt := by
  intro c Rf E; have hRf_pos : 0 < Rf := eqFilterVar_pos hlamX hsigX hsigY
  rw [Matrix.add_apply, onlineCovResidual_reducedModelCoeffs_apply _ _ _ _ _ _ hRf_pos.ne',
    show E = !![1 - dt * (lamY + sigY ^ 2 / Rf)] from cgnsE_reducedModelCoeffs _ _ _ _ _ _ _ _]
  simp only [Matrix.transpose_apply, mat1_mul_apply, mat1_of]; field_simp [hRf_pos.ne', hsigX.ne']
  linear_combination dt ^ 2 * (lamY * Rf + sigY ^ 2) *
    eqFilterVar_riccati_mul (lamY := lamY) hlamX hsigX hsigY

private lemma orderedMatProd_const_fin_one (a : ℝ) (j b : ℕ) :
    orderedMatProd (fun _ ↦ (!![a] : Matrix (Fin 1) (Fin 1) ℝ)) j b 0 0 = a ^ (b - j) := by
  induction d : b - j generalizing j b with
  | zero => rw [orderedMatProd_eq_one (by omega), Matrix.one_apply_eq, pow_zero]
  | succ k ih =>
    rw [orderedMatProd_succ_left (by omega), mat1_mul_apply, mat1_of, ih (j + 1) b (by omega),
      show k = b - (j + 1) by omega, pow_succ']

private lemma onlineUpdateMatrix_const_fin_one (a : ℝ) (j n : ℕ) :
    onlineUpdateMatrix (fun _ ↦ (!![a] : Matrix (Fin 1) (Fin 1) ℝ)) j n 0 0 = a ^ (n - 1 - j) :=
  orderedMatProd_const_fin_one a j (n - 1)

/-- Exact closed-form geometric relaxation of `mkOnlineSmootherCov` when initialized at the
stationary filter equilibrium variance `eqFilterVar`. -/
theorem mkOnlineSmootherCov_eqFilterVar_closedForm {lamX lamY sigX sigY dt : ℝ}
    (fx fy : ℕ → ℝ) (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY)
    (hq : (1 - dt * eqSmootherDecayRate lamX lamY sigX sigY) ^ 2 ≠ 1) {j n : ℕ} (hjn : j ≤ n) :
    let c := fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)
    let Rf_inf := eqFilterVar lamX lamY sigX sigY
    let q := 1 - dt * eqSmootherDecayRate lamX lamY sigX sigY
    let δR := (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt
    mkOnlineSmootherCov c (fun _ ↦ !![Rf_inf]) dt j n 0 0 =
      Rf_inf - δR * (1 - (q ^ 2) ^ (n - j)) / (1 - q ^ 2) := by
  intro c Rf_inf q δR
  have hstats := mkOnlineSmoother_isOnlineSmootherStats c (fun _ _ ↦ 0) (fun _ ↦ !![Rf_inf])
    (fun _ _ ↦ 0) dt
  have hδR : (2 * lamY * Rf_inf + sigY ^ 2) * dt = δR := by
    have h := eqFilterVar_riccati (lamY := lamY) hlamX hsigX hsigY
    dsimp only [δR, Rf_inf]; linear_combination dt * h
  have hE_eq : (fun i ↦ cgnsE (c i) !![Rf_inf] dt) = fun _ ↦ !![q] := funext fun i ↦ by
    dsimp only [c, q, Rf_inf]
    rw [cgnsE_reducedModelCoeffs, ← eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY]
  have h1q : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq.symm
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjn
    rw [hstats.right_cov 0]; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hjlt
    · rw [hstats.right_cov (n + 1)]; simp
    · have hone : mkOnlineSmootherCov c (fun _ ↦ !![Rf_inf]) dt n (n + 1) 0 0 =
          Rf_inf - δR := by
        have hstep := hstats.one_step_cov (n + 1) (Nat.succ_pos n)
        rw [Nat.add_sub_cancel] at hstep
        rw [hstep]
        exact (oneStepCov_eqFilterVar (fx n) (fy n) dt hlamX hsigX hsigY).trans (by rw [hδR])
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlt) with rfl | hjlt2
      · rw [hone, Nat.add_sub_cancel_left, pow_one, mul_div_cancel_right₀ _ h1q]
      · rw [hstats.rec_cov j (n + 1) (by omega) (by omega), Nat.add_sub_cancel, Matrix.add_apply,
          mat1_mul_apply, mat1_mul_apply, Matrix.transpose_apply, Matrix.sub_apply, mat1_of, hone,
          ih hjlt2.le, hE_eq, onlineUpdateMatrix_const_fin_one, Nat.add_sub_cancel]
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ, show q ^ (n - j) * (Rf_inf - δR - Rf_inf) * q ^ (n - j) =
          -δR * (q ^ 2) ^ (n - j) by rw [← pow_mul, mul_comm 2, pow_mul]; ring]
        field_simp [h1q]; ring

/-- Exact rational simplification of the discrete asymptotic equilibrium smoother variance
`Rf_inf - δR / (1 - q ^ 2)`. -/
theorem eqFilterVar_sub_stepRatio {lamX lamY sigX sigY dt : ℝ}
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) (hdt_pos : 0 < dt)
    (hdt_lt : dt * eqSmootherDecayRate lamX lamY sigX sigY < 2) :
    let Rf_inf := eqFilterVar lamX lamY sigX sigY
    let Gy_inf := eqSmootherDecayRate lamX lamY sigX sigY
    let q := 1 - dt * Gy_inf
    let δR := (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt
    Rf_inf - δR / (1 - q ^ 2) =
      (sigY ^ 2 - Gy_inf ^ 2 * Rf_inf * dt) / (Gy_inf * (2 - Gy_inf * dt)) := by
  intro Rf_inf Gy_inf q δR
  have hGy_pos := eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY
  have hRf_pos := eqFilterVar_pos (lamY := lamY) hlamX hsigX hsigY
  have hlamY : lamY * Rf_inf = Gy_inf * Rf_inf - sigY ^ 2 := by
    have h := eqSmootherDecayRate_eq_lamY_add (lamY := lamY) hlamX hsigX hsigY
    dsimp only [Gy_inf, Rf_inf] at h ⊢; field_simp [hRf_pos.ne'] at h; linarith
  have hδR : δR = (2 * Gy_inf * Rf_inf - sigY ^ 2) * dt := by
    have h := eqFilterVar_riccati (lamY := lamY) hlamX hsigX hsigY
    dsimp only [δR, Rf_inf] at h ⊢; linear_combination -dt * h + 2 * dt * hlamY
  have hq : 1 - q ^ 2 = dt * Gy_inf * (2 - Gy_inf * dt) := by dsimp only [q]; ring
  have hGy_ne : Gy_inf ≠ 0 := hGy_pos.ne'
  have h2 : 2 - Gy_inf * dt ≠ 0 := sub_ne_zero.mpr (by linarith)
  rw [hδR, hq]
  field_simp [hdt_pos.ne', hGy_ne, h2]; ring

/-- As `dt → 0⁺`, the discrete equilibrium smoother variance converges to `eqSmootherVar`. -/
theorem tendsto_discreteEqSmootherVar_nhdsGT_zero {lamX lamY sigX sigY : ℝ}
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) :
    let Rf_inf := eqFilterVar lamX lamY sigX sigY
    let Gy_inf := eqSmootherDecayRate lamX lamY sigX sigY
    Tendsto (fun dt : ℝ ↦ Rf_inf - ((lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt) /
      (1 - (1 - dt * Gy_inf) ^ 2)) (𝓝[>] 0) (𝓝 (eqSmootherVar lamX lamY sigX sigY)) := by
  intro Rf_inf Gy_inf
  have hGy_pos := eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY
  have hsylv := eqSmootherVar_sylvester (lamY := lamY) hlamX hsigX hsigY
  have heq : eqSmootherVar lamX lamY sigX sigY =
      (sigY ^ 2 - Gy_inf ^ 2 * Rf_inf * 0) / (Gy_inf * (2 - Gy_inf * 0)) := by
    dsimp only [Gy_inf]
    rw [mul_zero, sub_zero, mul_zero, sub_zero, ← hsylv]
    field_simp [hGy_pos.ne']
  have hcont : ContinuousAt (fun dt : ℝ ↦
      (sigY ^ 2 - Gy_inf ^ 2 * Rf_inf * dt) / (Gy_inf * (2 - Gy_inf * dt))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [mul_zero, sub_zero]; exact mul_ne_zero hGy_pos.ne' two_ne_zero
  refine (heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos two_pos hGy_pos)] with dt hdt
  have hdt_lt : dt * Gy_inf < 2 := (lt_div_iff₀ hGy_pos).mp hdt.2
  exact (eqFilterVar_sub_stepRatio hlamX hsigX hsigY hdt.1 hdt_lt).symm

/-- Unconditional uniform two-sided bounds on `mkOnlineSmootherCov` initialized at
`eqFilterVar` for sufficiently small `dt`. -/
theorem mkOnlineSmootherCov_eqFilterVar_bounds {lamX lamY sigX sigY dt : ℝ}
    (fx fy : ℕ → ℝ) (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY)
    (hdt_pos : 0 < dt) (hdt_decay : 2 * eqSmootherDecayRate lamX lamY sigX sigY * dt < 1)
    (hdt_var : eqSmootherDecayRate lamX lamY sigX sigY ^ 2 *
      eqFilterVar lamX lamY sigX sigY * dt ≤ sigY ^ 2 / 2) :
    let c := fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)
    let Rf_inf := eqFilterVar lamX lamY sigX sigY
    let q := 1 - dt * eqSmootherDecayRate lamX lamY sigX sigY
    q ^ 2 ∈ Ico (0 : ℝ) 1 ∧ ∀ j n, j ≤ n →
      eqSmootherVar lamX lamY sigX sigY / 2 ≤
        mkOnlineSmootherCov c (fun _ ↦ !![Rf_inf]) dt j n 0 0 ∧
      mkOnlineSmootherCov c (fun _ ↦ !![Rf_inf]) dt j n 0 0 ≤ Rf_inf := by
  intro c Rf_inf q
  set Gy_inf := eqSmootherDecayRate lamX lamY sigX sigY
  set δR := (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt
  have hGy_pos := eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith [mul_pos hdt_pos hGy_pos]
  have hq2 : q ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith⟩
  refine ⟨hq2, fun j n hjn ↦ ?_⟩
  rw [mkOnlineSmootherCov_eqFilterVar_closedForm fx fy hlamX hsigX hsigY hq2.2.ne hjn]
  have h1q : 0 < 1 - q ^ 2 := sub_pos.mpr hq2.2
  have hpow_le : (q ^ 2) ^ (n - j) ≤ 1 := pow_le_one₀ hq2.1 hq2.2.le
  have hδR_nn : 0 ≤ δR := by positivity
  refine ⟨?_, sub_le_self _ (div_nonneg (mul_nonneg hδR_nn (sub_nonneg.mpr hpow_le)) h1q.le)⟩
  have hfrac_le : δR * (1 - (q ^ 2) ^ (n - j)) / (1 - q ^ 2) ≤ δR / (1 - q ^ 2) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hδR_nn (sub_le_self _ (pow_nonneg hq2.1 _))) h1q.le
  have hrat := eqFilterVar_sub_stepRatio hlamX hsigX hsigY hdt_pos
    (by linarith : dt * Gy_inf < 2)
  dsimp only at hrat
  have hden_pos : 0 < Gy_inf * (2 - Gy_inf * dt) := mul_pos hGy_pos (by linarith)
  have hden_le : Gy_inf * (2 - Gy_inf * dt) ≤ 2 * Gy_inf := by
    nlinarith [mul_pos hGy_pos hdt_pos]
  have hsylv : eqSmootherVar lamX lamY sigX sigY / 2 = (sigY ^ 2 / 2) / (2 * Gy_inf) := by
    dsimp only [Gy_inf]
    rw [← eqSmootherVar_sylvester (lamY := lamY) hlamX hsigX hsigY]
    field_simp [hGy_pos.ne']
  have hvar : Gy_inf ^ 2 * Rf_inf * dt ≤ sigY ^ 2 / 2 := hdt_var
  have hlow : (sigY ^ 2 / 2) / (2 * Gy_inf) ≤
      (sigY ^ 2 - Gy_inf ^ 2 * Rf_inf * dt) / (Gy_inf * (2 - Gy_inf * dt)) :=
    div_le_div₀ (by linarith [sq_nonneg sigY]) (by linarith) hden_pos hden_le
  dsimp only [Rf_inf, Gy_inf, q, δR] at hfrac_le hrat hlow hsylv ⊢
  linarith [hrat]

end Equilibrium

/-! ### 3. 1D Noise Whitening Reduction (`sec:Linear_Dynamics_y`) -/

section Whitening

/-- General 1D conditionally linear CGNS coefficients with potentially correlated noise. -/
def correlated1DCoeffs (lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  lambdaX := !![lamX]; fx := ![fx]; sigmaX1 := !![sigX1]; sigmaX2 := !![sigX2]
  lambdaY := !![lamY]; fy := ![fy]; sigmaY1 := !![sigY1]; sigmaY2 := !![sigY2]

/-- Orthogonal whitened latent noise amplitude. -/
noncomputable def whitenedSigY (sigX1 sigX2 sigY1 sigY2 : ℝ) : ℝ :=
  (sigX1 * sigY2 - sigX2 * sigY1) / √(sigX1 ^ 2 + sigX2 ^ 2)

/-- Effective latent feedback after subtracting the projection onto the observed innovation. -/
noncomputable def whitenedLamY (lamX lamY sigX1 sigX2 sigY1 sigY2 : ℝ) : ℝ :=
  lamY - (sigX1 * sigY1 + sigX2 * sigY2) / (sigX1 ^ 2 + sigX2 ^ 2) * lamX

/-- Orthonormal 2x2 whitening rotation aligning `(σ₁^x, σ₂^x)` with `(σ^x, 0)`. -/
noncomputable def whiteningOrthoMatrix (sigX1 sigX2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := √(sigX1 ^ 2 + sigX2 ^ 2); !![sigX1 / s, sigX2 / s; -sigX2 / s, sigX1 / s]

/-- Uncorrelated `reducedModelCoeffs` obtained by orthogonal noise whitening. -/
noncomputable def whitenedReducedCoeffs (lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  reducedModelCoeffs lamX (whitenedLamY lamX lamY sigX1 sigX2 sigY1 sigY2)
    √(sigX1 ^ 2 + sigX2 ^ 2) (whitenedSigY sigX1 sigX2 sigY1 sigY2) fx fy

/-- Orthogonality of `whiteningOrthoMatrix sigX1 sigX2` when `(sigX1, sigX2) ≠ (0, 0)`. -/
theorem whiteningOrthoMatrix_mul_transpose {sigX1 sigX2 : ℝ} (hσ : 0 < sigX1 ^ 2 + sigX2 ^ 2) :
    whiteningOrthoMatrix sigX1 sigX2 * (whiteningOrthoMatrix sigX1 sigX2)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [whiteningOrthoMatrix, Matrix.mul_apply,
    Fin.sum_univ_two] <;> field_simp [(Real.sqrt_pos.mpr hσ).ne'] <;>
    linarith [Real.sq_sqrt hσ.le]

/-- Alignment of the observed noise vector `![sigX1, sigX2]` onto `![√(sigX1² + sigX2²), 0]`. -/
theorem whiteningOrthoMatrix_mulVec_x {sigX1 sigX2 : ℝ} (hσ : 0 < sigX1 ^ 2 + sigX2 ^ 2) :
    whiteningOrthoMatrix sigX1 sigX2 *ᵥ ![sigX1, sigX2] = ![√(sigX1 ^ 2 + sigX2 ^ 2), 0] := by
  ext i; fin_cases i <;> simp [whiteningOrthoMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> field_simp [(Real.sqrt_pos.mpr hσ).ne'] <;>
    linarith [Real.sq_sqrt hσ.le]

/-- Projection of the latent noise vector `![sigY1, sigY2]` under `whiteningOrthoMatrix` into
observed-aligned and orthogonal components. -/
theorem whiteningOrthoMatrix_mulVec_y (sigX1 sigX2 sigY1 sigY2 : ℝ) :
    whiteningOrthoMatrix sigX1 sigX2 *ᵥ ![sigY1, sigY2] =
      ![(sigX1 * sigY1 + sigX2 * sigY2) / √(sigX1 ^ 2 + sigX2 ^ 2),
        whitenedSigY sigX1 sigX2 sigY1 sigY2] := by
  ext i; fin_cases i <;> simp [whiteningOrthoMatrix, whitenedSigY, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

section
variable (lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy : ℝ)

private lemma corr1D_gramXX :
    cgnsGramXX (correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) =
      !![sigX1 ^ 2 + sigX2 ^ 2] := mat1_eq ((mat1_gram _ _ _ _).trans
  (by change sigX1 * sigX1 + sigX2 * sigX2 = sigX1 ^ 2 + sigX2 ^ 2; ring))

private lemma corr1D_gramXY :
    cgnsGramXY (correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) =
      !![sigX1 * sigY1 + sigX2 * sigY2] := mat1_eq (mat1_gram _ _ _ _)

private lemma corr1D_gramYY :
    cgnsGramYY (correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) =
      !![sigY1 ^ 2 + sigY2 ^ 2] := mat1_eq ((mat1_gram _ _ _ _).trans
  (by change sigY1 * sigY1 + sigY2 * sigY2 = sigY1 ^ 2 + sigY2 ^ 2; ring))

/-- Orthogonal Schur noise decomposition: `(whitenedSigY)^2` equals
`(σ^y ∘ σ^y) - (σ^y ∘ σ^x)^2 / (σ^x ∘ σ^x)`. -/
theorem whitenedSigY_sq_eq_schur (hσ : 0 < sigX1 ^ 2 + sigX2 ^ 2) :
    let c := correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy
    (whitenedSigY sigX1 sigX2 sigY1 sigY2) ^ 2 =
      cgnsGramYY c 0 0 - (cgnsGramYX c 0 0) ^ 2 / cgnsGramXX c 0 0 := by
  intro c; rw [cgnsGramYX_eq_transpose_cgnsGramXY, corr1D_gramXX, corr1D_gramXY, corr1D_gramYY,
    Matrix.transpose_apply, mat1_of, mat1_of, mat1_of, whitenedSigY, div_pow, Real.sq_sqrt hσ.le]
  field_simp [hσ.ne']; ring

/-- Vanishing cross-noise Gramian `cgnsGramXY = 0` after noise whitening. -/
theorem cgnsGramXY_whitenedReducedCoeffs :
    cgnsGramXY (whitenedReducedCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) = 0 :=
  cgnsGramXY_reducedModelCoeffs _ _ _ _ _ _

/-- Invariance of the observed-observed noise Gramian `cgnsGramXX` under noise whitening. -/
theorem cgnsGramXX_whitenedReducedCoeffs (hσ : 0 < sigX1 ^ 2 + sigX2 ^ 2) :
    cgnsGramXX (whitenedReducedCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) =
      cgnsGramXX (correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) := by
  rw [whitenedReducedCoeffs, cgnsGramXX_reducedModelCoeffs, Real.sq_sqrt hσ.le, corr1D_gramXX]

/-- The online smoother propagation matrix `cgnsE` is invariant under noise whitening. -/
theorem cgnsE_whitenedReducedCoeffs (Rf dt : ℝ) (hσ : 0 < sigX1 ^ 2 + sigX2 ^ 2) :
    cgnsE (whitenedReducedCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) !![Rf] dt =
      cgnsE (correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy) !![Rf] dt := by
  let c := correlated1DCoeffs lamX lamY sigX1 sigX2 sigY1 sigY2 fx fy
  rw [whitenedReducedCoeffs, cgnsE_reducedModelCoeffs, show cgnsE c !![Rf] dt = 1 + dt •
      (cgnsGramYX c * (cgnsGramXX c)⁻¹ * (c.lambdaX + cgnsGramXY c * !![Rf]⁻¹) -
        (c.lambdaY + cgnsGramYY c * !![Rf]⁻¹)) from rfl,
    show c.lambdaX = !![lamX] from rfl, show c.lambdaY = !![lamY] from rfl,
    cgnsGramYX_eq_transpose_cgnsGramXY, corr1D_gramXX, corr1D_gramXY, corr1D_gramYY,
    mat1_inv, mat1_inv]
  apply mat1_eq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply_eq, mat1_mul_apply, mat1_of, smul_eq_mul]
  rw [whitenedLamY, whitenedSigY, div_pow, Real.sq_sqrt hσ.le]; field_simp [hσ.ne']; ring

end

end Whitening

end Papers.arxiv_2510_21889
