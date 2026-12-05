module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.LocalStability
public import Papers.arxiv_2512_10919.VariableControlStability

import Mathlib.Tactic.FinCases

/-!
# Equal Controls: Critical Thresholds $\mathcal{A}$ and $\mathcal{B}$

Uncontrolled Jacobian eigenvalues $\lambda_{\min} < \lambda_{\max} < 1$, exact equal-control
Schur-stability threshold $\mathcal{A}$, maximum-norm threshold $\mathcal{B}$, unconditional
proof that $\mathcal{A} \le \mathcal{B}$ (refuting the asymmetric counterexample claim in Appendix
Section 8.10), and deterministic Example computations for Braverman and Rodkina, *Global
stabilization of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.lambdaMax`, `RickerParams.lambdaMin`: uncontrolled
  eigenvalues $\lambda_{\max}$ and $\lambda_{\min}$ of $J_{0, 0}$.
* `RickerParams.scriptA`, `RickerParams.isSchurStable_pbcJacobian_diag_iff`,
  `RickerParams.isDiscreteLocallyAsymptoticallyStable_pbcMap_diag`: exact equal-control Schur
  threshold $\mathcal{A} = (-1 - \lambda_{\min})/(1 - \lambda_{\min})$ and local asymptotic
  stability for $\alpha \in (\mathcal{A}, 1)$.
* `RickerParams.scriptB`, `RickerParams.linftyOpNorm_pbcJacobian_diag_lt_one_iff`: maximum-norm
  threshold $\mathcal{B}$.
* `RickerParams.scriptA_le_scriptB`, `RickerParams.scriptA_lt_scriptB_iff`,
  `RickerParams.appendix810Params`, `RickerParams.appendix810_scriptA_lt_scriptB`: proof that
  $\mathcal{A} \le \mathcal{B}$ unconditionally and strict inequality at the source's claimed
  counterexample parameters.
* `RickerParams.example62_eigenvalues`: explicit uncontrolled eigenvalues
  $-(5 \pm \sqrt{37})/6$, $\mathcal{A}$, and $\mathcal{B}$ at $r = 3, s = 5/2, a = b = 1/2$.

## Source correspondence

Corresponds to the deterministic part of Sections 5.4, 6 (second example), and Appendix Section 8.10
of `Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{sec:ab}`,
* `\label{subsec:mathcalAB}`, `\label{equal_controls}`.
-/

public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2512_10919

namespace RickerParams

section EqualControls

variable (P : RickerParams)

/-- Larger eigenvalue $\lambda_{\max}$ of the uncontrolled Jacobian $J_{0, 0}$. -/
noncomputable def lambdaMax : ℝ :=
  (2 - P.p - P.q + √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)) / 2

/-- Definitional equation for `RickerParams.lambdaMax`. -/
theorem lambdaMax_def :
    P.lambdaMax =
      (2 - P.p - P.q + √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)) / 2 := by rfl

/-- Smaller eigenvalue $\lambda_{\min}$ of the uncontrolled Jacobian $J_{0, 0}$. -/
noncomputable def lambdaMin : ℝ :=
  (2 - P.p - P.q - √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)) / 2

/-- Definitional equation for `RickerParams.lambdaMin`. -/
theorem lambdaMin_def :
    P.lambdaMin =
      (2 - P.p - P.q - √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)) / 2 := by rfl

/-- Specialization of `pbcEigenvalueMax` at zero control. -/
@[simp] theorem pbcEigenvalueMax_zero_zero : P.pbcEigenvalueMax 0 0 = P.lambdaMax := by
  simp [pbcEigenvalueMax_def, lambdaMax_def, pAlpha_def, qBeta_def]

/-- Specialization of `pbcEigenvalueMin` at zero control. -/
@[simp] theorem pbcEigenvalueMin_zero_zero : P.pbcEigenvalueMin 0 0 = P.lambdaMin := by
  simp [pbcEigenvalueMin_def, lambdaMin_def, pAlpha_def, qBeta_def]

/-- Strict ordering $\lambda_{\min} < \lambda_{\max}$. -/
theorem lambdaMin_lt_lambdaMax : P.lambdaMin < P.lambdaMax := by
  simpa using (P.pbcJacobian_charpoly_roots_real zero_lt_one zero_lt_one).2.2.1

/-- Upper bound $\lambda_{\max} < 1$. -/
theorem lambdaMax_lt_one : P.lambdaMax < 1 := by
  simpa using (P.pbcJacobian_charpoly_roots_real zero_lt_one zero_lt_one).2.2.2

/-- Strict positivity $1 - \lambda_{\min} > 0$. -/
theorem one_sub_lambdaMin_pos : 0 < 1 - P.lambdaMin := by
  linarith [P.lambdaMin_lt_lambdaMax, P.lambdaMax_lt_one]

/-- Exact equal-control stability threshold
$\mathcal{A} = (-1 - \lambda_{\min}) / (1 - \lambda_{\min})$. -/
noncomputable def scriptA : ℝ := (-1 - P.lambdaMin) / (1 - P.lambdaMin)

/-- Definitional equation for `RickerParams.scriptA`. -/
theorem scriptA_def : P.scriptA = (-1 - P.lambdaMin) / (1 - P.lambdaMin) := by rfl

/-- Explicit radical formula for `RickerParams.scriptA`. -/
theorem scriptA_eq :
    P.scriptA = 1 - 4 / (P.p + P.q + √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)) := by
  set D : ℝ := √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)
  have hS_pos : 0 < P.p + P.q + D := by
    linarith [P.p_pos, P.q_pos, Real.sqrt_nonneg ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)]
  rw [scriptA_def, show 1 - P.lambdaMin = (P.p + P.q + D) / 2 by rw [lambdaMin_def]; ring,
    show -1 - P.lambdaMin = (P.p + P.q + D) / 2 - 2 by rw [lambdaMin_def]; ring]
  field_simp [hS_pos.ne']; ring

/-- Strict upper bound $\mathcal{A} < 1$. -/
theorem scriptA_lt_one : P.scriptA < 1 := by
  rw [P.scriptA_eq]
  have hp := P.p_pos; have hq := P.q_pos; have ha := P.a_pos; have hb := P.b_pos
  have hpos : 0 < P.p + P.q + √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) :=
    add_pos (add_pos hp hq) (Real.sqrt_pos.mpr (by positivity))
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) hpos]

/-- Equal-control affine shift of the smaller eigenvalue:
$\lambda_{\min}(J_{\alpha, \alpha}) = (1 - \alpha)\lambda_{\min} + \alpha$. -/
theorem pbcEigenvalueMin_diag {α : ℝ} (hα : α < 1) :
    P.pbcEigenvalueMin α α = (1 - α) * P.lambdaMin + α := by
  rw [pbcEigenvalueMin_def, lambdaMin_def, pAlpha_def, qBeta_def]
  have hdisc : ((1 - α) * P.p - (1 - α) * P.q) ^ 2 +
      4 * P.a * P.b * ((1 - α) * P.p) * ((1 - α) * P.q) =
      (1 - α) ^ 2 * ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) := by ring
  rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_pos.mpr hα).le]; ring

/-- Equal-control Schur stability characterization: for $\alpha < 1$, `P.pbcJacobian α α` is Schur
stable if and only if $\mathcal{A} < \alpha$. -/
theorem isSchurStable_pbcJacobian_diag_iff {α : ℝ} (hα : α < 1) :
    (P.pbcJacobian α α).IsSchurStable ↔ P.scriptA < α := by
  have hroots := P.pbcJacobian_charpoly_roots_real hα hα
  set lam₁ : ℝ := P.pbcEigenvalueMin α α; set lam₂ : ℝ := P.pbcEigenvalueMax α α
  have htr : (P.pbcJacobian α α).trace = lam₁ + lam₂ := by
    rw [P.pbcJacobian_trace]; dsimp [lam₁, lam₂]
    rw [pbcEigenvalueMin_def, pbcEigenvalueMax_def]; ring
  have hdet : (P.pbcJacobian α α).det = lam₁ * lam₂ := by
    rw [P.pbcJacobian_det]; dsimp [lam₁, lam₂]; rw [pbcEigenvalueMin_def, pbcEigenvalueMax_def]
    have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hα; have ha := P.a_pos; have hb := P.b_pos
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show 0 ≤ (P.pAlpha α - P.qBeta α) ^ 2 +
      4 * P.a * P.b * P.pAlpha α * P.qBeta α by positivity)
  have hmin_iff : -1 < lam₁ ↔ P.scriptA < α := by
    dsimp [lam₁]; rw [P.pbcEigenvalueMin_diag hα, scriptA_def, div_lt_iff₀ P.one_sub_lambdaMin_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hmin_iff, Matrix.isSchurStable_fin_two_iff, htr, hdet]
  have hlt1 : lam₁ < lam₂ := hroots.2.2.1; have hlt2 : lam₂ < 1 := hroots.2.2.2
  refine ⟨fun ⟨_, hplus, hdet_abs⟩ ↦ ?_, fun hgt ↦
    ⟨by nlinarith, by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩⟩
  have hdet_lt : lam₁ * lam₂ < 1 := (abs_lt.mp hdet_abs).2
  by_contra hle; push Not at hle
  rcases le_or_gt lam₂ (-1) with h2 | h2
  · nlinarith
  · nlinarith [show 1 + (lam₁ + lam₂) + lam₁ * lam₂ = (1 + lam₁) * (1 + lam₂) by ring]

/-- Equal-control local asymptotic stability for $\alpha \in (\mathcal{A}, 1)$. -/
theorem isDiscreteLocallyAsymptoticallyStable_pbcMap_diag {α : ℝ}
    (hα : α ∈ Set.Ioo P.scriptA 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α α) P.equilibrium :=
  P.lem_locstPBCpar_a hα.2 hα.2
    ((P.isSchurStable_pbcJacobian_iff hα.2 hα.2).mp
      ((P.isSchurStable_pbcJacobian_diag_iff hα.2).mpr hα.1))

/-- Intersection identity $g(p_{\mathcal{A}}) = q_{\mathcal{A}}$ at $\alpha = \beta = \mathcal{A}$.
-/
theorem g_fn_pAlpha_scriptA :
    P.g_fn (P.pAlpha P.scriptA) = P.qBeta P.scriptA := by
  set D : ℝ := √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)
  have hp := P.p_pos; have hq := P.q_pos; have ha := P.a_pos; have hb := P.b_pos
  have h4pos : 0 < 4 * P.a * P.b * P.p * P.q := by positivity
  have hD_sq : D ^ 2 = (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q :=
    Real.sq_sqrt (by positivity)
  have hD_gt : P.p - P.q < D := (le_abs_self _).trans_lt <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set S : ℝ := P.p + P.q + D
  have hS_gt : 2 * P.p < S := by dsimp [S]; linarith
  have hS_pos : 0 < S := by linarith
  rw [g_fn_apply, pAlpha_def, qBeta_def,
    show 1 - P.scriptA = 4 / S by rw [P.scriptA_eq]; dsimp [S, D]; ring]
  have hxp_lt2 : 4 / S * P.p < 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hS_pos]; linarith
  have hden_pos : 0 < 1 - (1 - P.a * P.b) / 2 * (4 / S * P.p) := by
    nlinarith [P.one_sub_ab_pos, mul_pos ha hb, show 0 < 4 / S * P.p by positivity]
  rw [div_eq_iff hden_pos.ne']; field_simp [hS_pos.ne']
  dsimp [S]; linear_combination 4 * hD_sq

/-- Maximum-norm equal-control threshold $\mathcal{B}$. -/
noncomputable def scriptB : ℝ :=
  1 - min (2 / (P.p * (1 + P.a))) (2 / (P.q * (1 + P.b)))

/-- Definitional equation for `RickerParams.scriptB`. -/
theorem scriptB_def :
    P.scriptB = 1 - min (2 / (P.p * (1 + P.a))) (2 / (P.q * (1 + P.b))) := by rfl

/-- Equivalent `max` representation of `RickerParams.scriptB`. -/
theorem scriptB_eq_one_sub_two_div_max :
    P.scriptB = 1 - 2 / max (P.p * (1 + P.a)) (P.q * (1 + P.b)) := by
  rw [scriptB_def]; congr 1
  have hX : 0 < P.p * (1 + P.a) := mul_pos P.p_pos (by linarith [P.a_pos])
  have hY : 0 < P.q * (1 + P.b) := mul_pos P.q_pos (by linarith [P.b_pos])
  rcases le_total (P.p * (1 + P.a)) (P.q * (1 + P.b)) with hle | hle
  · rw [max_eq_right hle, min_eq_right (div_le_div_of_nonneg_left (by norm_num) hX hle)]
  · rw [max_eq_left hle, min_eq_left (div_le_div_of_nonneg_left (by norm_num) hY hle)]

/-- Strict upper bound $\mathcal{B} < 1$. -/
theorem scriptB_lt_one : P.scriptB < 1 := by
  rw [P.scriptB_eq_one_sub_two_div_max]
  have hpos : 0 < 2 / max (P.p * (1 + P.a)) (P.q * (1 + P.b)) :=
    div_pos (by norm_num) (lt_max_of_lt_left (mul_pos P.p_pos (by linarith [P.a_pos])))
  linarith

/-- Characterization of $\|J_{\alpha, \alpha}\|_\infty < 1$ via `RickerParams.scriptB`. -/
theorem linftyOpNorm_pbcJacobian_diag_lt_one_iff {α : ℝ} (hα : α < 1) :
    (P.pbcJacobian α α).linftyOpNorm < 1 ↔ P.scriptB < α := by
  rw [P.pbcJacobian_linftyOpNorm hα hα, max_lt_iff]
  have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hα
  have h1den : 0 < P.p * (1 + P.a) := mul_pos P.p_pos (by linarith [P.a_pos])
  have h2den : 0 < P.q * (1 + P.b) := mul_pos P.q_pos (by linarith [P.b_pos])
  have h1 : |1 - P.pAlpha α| + P.a * P.pAlpha α < 1 ↔ 1 - 2 / (P.p * (1 + P.a)) < α := by
    rw [pAlpha_def, sub_lt_comm, lt_div_iff₀ h1den]
    rcases le_total ((1 - α) * P.p) 1 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hlhs : 1 - (1 - α) * P.p + P.a * ((1 - α) * P.p) < 1 := by
        nlinarith [P.a_lt_one, hp, P.pAlpha_def α]
      have hrhs : (1 - α) * (P.p * (1 + P.a)) < 2 := by nlinarith [P.a_lt_one]
      exact iff_of_true hlhs hrhs
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; constructor <;> intro h <;> linarith
  have h2 : |1 - P.qBeta α| + P.b * P.qBeta α < 1 ↔ 1 - 2 / (P.q * (1 + P.b)) < α := by
    rw [qBeta_def, sub_lt_comm, lt_div_iff₀ h2den]
    rcases le_total ((1 - α) * P.q) 1 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hlhs : 1 - (1 - α) * P.q + P.b * ((1 - α) * P.q) < 1 := by
        nlinarith [P.b_lt_one, hq, P.qBeta_def α]
      have hrhs : (1 - α) * (P.q * (1 + P.b)) < 2 := by nlinarith [P.b_lt_one]
      exact iff_of_true hlhs hrhs
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; constructor <;> intro h <;> linarith
  rw [h1, h2, scriptB_def]
  simp only [sub_lt_comm (a := (1 : ℝ)) (c := α), lt_min_iff]

/-- Unconditional inequality $\mathcal{A} \le \mathcal{B}$ for all `P : RickerParams`. -/
theorem scriptA_le_scriptB : P.scriptA ≤ P.scriptB := by
  rw [P.scriptA_eq, P.scriptB_eq_one_sub_two_div_max]
  set M : ℝ := max (P.p * (1 + P.a)) (P.q * (1 + P.b))
  set D : ℝ := √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)
  have hp := P.p_pos; have hq := P.q_pos; have ha := P.a_pos; have hb := P.b_pos
  have hMp : P.a * P.p ≤ M - P.p := by
    linarith [le_max_left (P.p * (1 + P.a)) (P.q * (1 + P.b))]
  have hMq : P.b * P.q ≤ M - P.q := by
    linarith [le_max_right (P.p * (1 + P.a)) (P.q * (1 + P.b))]
  have hM_pos : 0 < M := lt_max_of_lt_left (mul_pos hp (by linarith))
  have hS_pos : 0 < P.p + P.q + D := add_pos (add_pos hp hq) (Real.sqrt_pos.mpr (by positivity))
  have hprod : P.a * P.b * P.p * P.q ≤ (M - P.p) * (M - P.q) := by
    rw [show P.a * P.b * P.p * P.q = (P.a * P.p) * (P.b * P.q) by ring]
    exact mul_le_mul hMp hMq (by positivity) (by linarith [mul_pos ha hp])
  have hsq : (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q ≤ (2 * M - P.p - P.q) ^ 2 := by
    linarith [show (2 * M - P.p - P.q) ^ 2 - ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) =
      4 * ((M - P.p) * (M - P.q) - P.a * P.b * P.p * P.q) by ring]
  have hD_le : D ≤ 2 * M - P.p - P.q :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith [mul_pos ha hp, mul_pos hb hq]))
  linarith [(div_le_div_iff₀ hM_pos hS_pos).mpr (by linarith : 2 * (P.p + P.q + D) ≤ 4 * M)]

/-- Exact characterization $\mathcal{A} < \mathcal{B} \iff p (1 + a) \ne q (1 + b)$. -/
theorem scriptA_lt_scriptB_iff :
    P.scriptA < P.scriptB ↔ P.p * (1 + P.a) ≠ P.q * (1 + P.b) := by
  rw [P.scriptA_le_scriptB.lt_iff_ne]
  refine not_iff_not.mpr ?_
  rw [P.scriptA_eq, P.scriptB_eq_one_sub_two_div_max]
  set M : ℝ := max (P.p * (1 + P.a)) (P.q * (1 + P.b))
  set D : ℝ := √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q)
  have hp := P.p_pos; have hq := P.q_pos; have ha := P.a_pos; have hb := P.b_pos
  have hM_pos : 0 < M := lt_max_of_lt_left (mul_pos hp (by linarith))
  have hΔ_pos : 0 < (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by positivity
  have hS_pos : 0 < P.p + P.q + D := add_pos (add_pos hp hq) (Real.sqrt_pos.mpr hΔ_pos)
  have h2M_pos : 0 < 2 * M - P.p - P.q := by
    linarith [le_max_left (P.p * (1 + P.a)) (P.q * (1 + P.b)),
      le_max_right (P.p * (1 + P.a)) (P.q * (1 + P.b)), mul_pos ha hp, mul_pos hb hq]
  have hid : (2 * M - P.p - P.q) ^ 2 - ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) =
      4 * ((M - P.p) * (M - P.q) - P.a * P.b * P.p * P.q) := by ring
  constructor
  · intro hAB
    have hdiv : 4 / (P.p + P.q + D) = 2 / M := by linarith
    have hD_eq : D = 2 * M - P.p - P.q := by
      linarith [(div_eq_div_iff hS_pos.ne' hM_pos.ne').mp hdiv]
    have hsq_eq : (2 * M - P.p - P.q) ^ 2 = (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by
      rw [← hD_eq]; exact Real.sq_sqrt hΔ_pos.le
    rcases le_total (P.p * (1 + P.a)) (P.q * (1 + P.b)) with hle | hle
    · have hMeq : M = P.q * (1 + P.b) := max_eq_right hle
      nlinarith [mul_pos hb hq]
    · have hMeq : M = P.p * (1 + P.a) := max_eq_left hle
      nlinarith [mul_pos ha hp]
  · intro heq
    have hMeq : M = P.p * (1 + P.a) := by dsimp [M]; rw [heq, max_self]
    have hsq_eq : (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q = (2 * M - P.p - P.q) ^ 2 := by
      nlinarith
    have hD_eq : D = 2 * M - P.p - P.q := by dsimp [D]; rw [hsq_eq, Real.sqrt_sq h2M_pos.le]
    linarith [(div_eq_div_iff hS_pos.ne' hM_pos.ne').mpr
      (by linarith : 4 * M = 2 * (P.p + P.q + D))]

/-- Symmetric-competition strict comparison: when $a = b$ and $q < p$, $\mathcal{A} < \mathcal{B}$.
-/
theorem scriptA_lt_scriptB_of_a_eq_b_of_q_lt_p (hab : P.a = P.b) (hqp : P.q < P.p) :
    P.scriptA < P.scriptB :=
  P.scriptA_lt_scriptB_iff.mpr (by rw [hab]; nlinarith [P.b_pos])

/-- Valid competitive planar Ricker parameter family realizing $a = 1/2$, $b = 7/10$, $p = p_0$,
and $q = \frac{9}{10} p_0$ for any $p_0 > 0$. -/
noncomputable def appendix810Params (p₀ : ℝ) (hp₀ : 0 < p₀) : RickerParams :=
  ⟨29 / 20 * p₀, 8 / 5 * p₀, 1 / 2, 7 / 10, by norm_num, by norm_num, by norm_num,
    by norm_num, by linarith, by linarith⟩

/-- Definitional equation for `RickerParams.appendix810Params`. -/
theorem appendix810Params_def (p₀ : ℝ) (hp₀ : 0 < p₀) :
    appendix810Params p₀ hp₀ =
      ⟨29 / 20 * p₀, 8 / 5 * p₀, 1 / 2, 7 / 10, by norm_num, by norm_num, by norm_num,
        by norm_num, by linarith, by linarith⟩ := by rfl

/-- Parameter family showing $\mathcal{A} < \mathcal{B}$ (hence $\neg (\mathcal{B} < \mathcal{A})$)
for every $p_0 > 0$ at $a = 1/2$, $b = 7/10$, $p = p_0$, and $q = \frac{9}{10} p_0$. -/
theorem appendix810_scriptA_lt_scriptB (p₀ : ℝ) (hp₀ : 0 < p₀) :
    (appendix810Params p₀ hp₀).a = 1 / 2 ∧
      (appendix810Params p₀ hp₀).b = 7 / 10 ∧
      (appendix810Params p₀ hp₀).p = p₀ ∧
      (appendix810Params p₀ hp₀).q = 9 / 10 * p₀ ∧
      (appendix810Params p₀ hp₀).scriptA < (appendix810Params p₀ hp₀).scriptB ∧
      ¬ ((appendix810Params p₀ hp₀).scriptB < (appendix810Params p₀ hp₀).scriptA) := by
  let P₀ := appendix810Params p₀ hp₀
  have hr : P₀.r = 29 / 20 * p₀ := by dsimp [P₀]; rw [appendix810Params_def]
  have hs : P₀.s = 8 / 5 * p₀ := by dsimp [P₀]; rw [appendix810Params_def]
  have ha : P₀.a = 1 / 2 := by dsimp [P₀]; rw [appendix810Params_def]
  have hb : P₀.b = 7 / 10 := by dsimp [P₀]; rw [appendix810Params_def]
  have hp : P₀.p = p₀ := by rw [p_def, hr, hs, ha, hb]; ring
  have hq : P₀.q = 9 / 10 * p₀ := by rw [q_def, hr, hs, ha, hb]; ring
  have hlt : P₀.scriptA < P₀.scriptB :=
    P₀.scriptA_lt_scriptB_iff.mpr (by rw [hp, hq, ha, hb]; linarith)
  exact ⟨ha, hb, hp, hq, hlt, not_lt_of_gt hlt⟩

/-- Deterministic equal-control eigenvalues, critical thresholds $\mathcal{A}$ and $\mathcal{B}$,
and instability at $\alpha = 1/4 < \mathcal{A}$ for $r = 3, s = 5/2, a = b = 1/2$. -/
theorem example62_eigenvalues :
    example61Params.pbcJacobian 0 0 =
        Matrix.of (fun i j ↦ match i, j with
          | 0, 0 => -4 / 3
          | 0, 1 => -7 / 6
          | 1, 0 => -2 / 3
          | 1, 1 => -1 / 3) ∧
      example61Params.lambdaMin = (-5 - √37) / 6 ∧
      example61Params.lambdaMax = (-5 + √37) / 6 ∧
      example61Params.lambdaMin ∈ Set.Ioo (-1.8473 : ℝ) (-1.8470) ∧
      example61Params.lambdaMax ∈ Set.Ioo (-1 : ℝ) 1 ∧
      example61Params.scriptA ∈ Set.Ioo (0.2974 : ℝ) 0.2977 ∧
      example61Params.scriptB = 3 / 7 ∧
      (1 / 4 : ℝ) < example61Params.scriptA ∧
      ¬ (example61Params.pbcJacobian (1 / 4) (1 / 4)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (example61Params.pbcMap (1 / 4) (1 / 4)) example61Params.equilibrium := by
  have hr : example61Params.r = 3 := by rw [example61Params_def]
  have hs : example61Params.s = 5 / 2 := by rw [example61Params_def]
  have ha : example61Params.a = 1 / 2 := by rw [example61Params_def]
  have hb : example61Params.b = 1 / 2 := by rw [example61Params_def]
  have hp : example61Params.p = 7 / 3 := by rw [p_def, hr, hs, ha, hb]; norm_num
  have hq : example61Params.q = 4 / 3 := by rw [q_def, hr, hs, ha, hb]; norm_num
  have hJ : example61Params.pbcJacobian 0 0 =
      Matrix.of (fun i j ↦ match i, j with
        | 0, 0 => -4 / 3
        | 0, 1 => -7 / 6
        | 1, 0 => -2 / 3
        | 1, 1 => -1 / 3) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pAlpha_def, qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hrad : √((example61Params.p - example61Params.q) ^ 2 +
      4 * example61Params.a * example61Params.b * example61Params.p * example61Params.q) =
      √37 / 3 := by
    rw [hp, hq, ha, hb]
    rw [show (7 / 3 - 4 / 3 : ℝ) ^ 2 + 4 * (1 / 2) * (1 / 2) * (7 / 3) * (4 / 3) =
      37 * (1 / 3) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  have hmin : example61Params.lambdaMin = (-5 - √37) / 6 := by
    rw [lambdaMin_def, hrad, hp, hq]; ring
  have hmax : example61Params.lambdaMax = (-5 + √37) / 6 := by
    rw [lambdaMax_def, hrad, hp, hq]; ring
  have h37_lo : (6.082 : ℝ) < √37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.082)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h37_hi : √37 < 6.083 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.083)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmin_mem : example61Params.lambdaMin ∈ Set.Ioo (-1.8473 : ℝ) (-1.8470) := by
    rw [hmin]; exact ⟨by linarith, by linarith⟩
  have hmax_mem : example61Params.lambdaMax ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [hmax]; exact ⟨by linarith, by linarith⟩
  have hA_eq : example61Params.scriptA = 1 - 12 / (11 + √37) := by
    rw [example61Params.scriptA_eq, hrad, hp, hq,
      show (7 / 3 : ℝ) + 4 / 3 + √37 / 3 = (11 + √37) / 3 by ring, div_div_eq_mul_div]; ring
  have hA_mem : example61Params.scriptA ∈ Set.Ioo (0.2974 : ℝ) 0.2977 := by
    rw [hA_eq]
    have hden : (0 : ℝ) < 11 + √37 := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
      norm_num; exact (div_lt_iff₀ hden).mpr (by linarith)
    · rw [sub_lt_comm]
      norm_num; exact (lt_div_iff₀ hden).mpr (by linarith)
  have hB : example61Params.scriptB = 3 / 7 := by
    rw [scriptB_def, hp, hq, ha, hb]; norm_num
  have h14_lt : (1 / 4 : ℝ) < example61Params.scriptA := by linarith [hA_mem.1]
  have hnot_schur : ¬ (example61Params.pbcJacobian (1 / 4) (1 / 4)).IsSchurStable := by
    rw [example61Params.isSchurStable_pbcJacobian_diag_iff (by norm_num)]
    exact not_lt_of_gt h14_lt
  have hnot_lyap : ¬ Dynamics.IsDiscreteLyapunovStable
      (example61Params.pbcMap (1 / 4) (1 / 4)) example61Params.equilibrium := by
    apply example61Params.not_isDiscreteLyapunovStable_of_pbcEigenvalueMin_lt_neg_one
      (by norm_num) (by norm_num)
    rw [example61Params.pbcEigenvalueMin_diag (by norm_num), hmin]; linarith
  exact ⟨hJ, hmin, hmax, hmin_mem, hmax_mem, hA_mem, hB, h14_lt, hnot_schur, hnot_lyap⟩

end EqualControls

end RickerParams

end Papers.arxiv_2512_10919
