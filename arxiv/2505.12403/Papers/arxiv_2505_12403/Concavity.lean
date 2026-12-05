module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilis K. Papanikolaou, Gui Zhou, Brikena
   Kaziu, Ata Khalili, Panagiotis D. Diamantoulakis, George K. Karagiannidis, Robert Schober,
   "Resolving the Double Near-Far Problem via Wireless Powered Pinching-Antenna Networks",
   arXiv:2505.12403 (v1), https://arxiv.org/abs/2505.12403v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2505_12403.Optimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concavity of the WPPAN Rate Function, Lemma 1, and Appendix A Hessian Analysis

Formalization of Lemma 1 (`\label{lemma:1}`, Section IV-A) and its proof in Appendix A
(`\label{app:1}`, Eqs. (11)–(15)) of `arXiv:2505.12403v1`, together with the repaired Hessian
prefactor, a compiling counterexample to the printed exponent in Eq. (14)–(15), and a joint
intended-domain non-vacuity witness matching the physical parameters of Section V:

1. **Appendix A auxiliary functions (Eqs. (11)–(12))**:
   - Effective uplink SNR scale $\Psi = \rho \|g_m^u\|^2$ (`psiParam`), linear harvested-energy map
     $\varpi(\boldsymbol{\tau}_d) = \sum_{q=1}^{|\mathcal{Q}|} \tau_q^d \Phi_{\mathrm{EH},m,q}$
     (`varpiLinearMap`), perspective rate kernel
     $\hat{w}(\Psi, \varpi, \tau_m^u) = \tau_m^u \log_2(1 + \frac{\varpi}{\tau_m^u}\Psi)$ (`wHat`,
     Eq. (12)), and constraint $\mathrm{C}_3$ slack function
     $w_m(\boldsymbol{\tau}_d, \tau_m^u, v) = \hat{w}(\Psi_m, \varpi_m(\boldsymbol{\tau}_d),
     \tau_m^u) - v$ (`constraintC3Fun`, Eq. (11)).
2. **Exact first and second partial derivatives and Hessian matrix of $\hat{w}$ (Eqs. (13)–(15))**:
   - First partial derivatives `hasDerivAt_wHat_varpi`, `deriv_wHat_varpi`, `hasDerivAt_wHat_tau`,
     and `deriv_wHat_tau`.
   - Second partial derivatives `partial2_wHat_varpi_varpi`, `partial2_wHat_varpi_tau`,
     `partial2_wHat_tau_varpi`, and `partial2_wHat_tau_tau` on $\Psi \ge 0$, $\varpi \ge 0$,
     $\tau > 0$.
   - The $2 \times 2$ Hessian matrix `wHatHessian` (Eq. (13)) and its exact factorization
     `wHatHessian_eq_repaired_eq14`:
     $$\nabla^2 \hat{w}(\varpi, \tau_m^u) =
     \frac{\Psi^2}{(\Psi \varpi + \tau_m^u)^2 \log 2}
     \begin{bmatrix} -\tau_m^u & \varpi \\ \varpi & -\frac{\varpi^2}{\tau_m^u} \end{bmatrix}.$$
   - Eigenvalues `wHatEigenvalue1`
     ($\lambda_{\hat{w},1} = -\frac{\Psi^2(\varpi^2 + (\tau_m^u)^2)}
     {\tau_m^u(\Psi \varpi + \tau_m^u)^2 \log 2} \le 0$) and `wHatEigenvalue2`
     ($\lambda_{\hat{w},2} = 0$), trace, determinant, explicit eigenvector equations, and negative
     semidefiniteness `wHatHessian_negSemidef`.
3. **Discrepancy analysis for the printed exponent in Appendix A Eqs. (14)–(15)**:
   - The paper's printed Eq. (14)–(15) prefactor `paperPrintedWHatHessian` and
     `paperPrintedWHatEigenvalue1` replace $\Psi^2 / (\Psi \varpi + \tau_m^u)^2$ with
     $\Psi^4 / (\Psi^2 \varpi + \tau_m^u)^2$.
   - `paperPrintedWHatHessian_ne_wHatHessian_of_ne_one` and
     `appendix_eq14_counterexample_on_wppan` prove that for any $\Psi > 0$ with $\Psi \ne 1$ (and on
     a concrete WPPAN deployment satisfying all physical assumptions of the paper), the printed
     formula differs from the true second partial derivative $\frac{\partial^2 \hat{w}}
     {\partial \varpi^2}$.
4. **Proof of Lemma 1 and joint intended-domain non-vacuity**:
   - Monotonicity of $\hat{w}$ in $\varpi$ (`wHat_mono_varpi`), concavity of
     $x \mapsto \log_2(1 + \Psi x)$ (`concaveOn_logb_one_add_mul`), joint concavity of $\hat{w}$
     (`concaveOn_wHat_pos` and `concaveOn_wHat_nonneg`), joint concavity of `userDataRate`
     (`concaveOn_userDataRate`) and `constraintC3Fun` (`concaveOn_constraintC3Fun`), and convexity
     of the epigraph feasible set of Problem (9) (`lemma1_convex_epigraphFeasibleSet`,
     `lemma1_searchBased_convex_epigraphFeasibleSet`).
   - Concrete 3-user, 4-antenna WPPAN deployment witness `sectionV_wppan_nonvacuity_witness`
     verifying joint satisfiability of all system, energy harvesting, and optimization hypotheses
     with strictly positive achievable minimum user rate $v > 0$.

## Main declarations

- `Papers.arxiv_2505_12403.psiParam`
- `Papers.arxiv_2505_12403.varpiLinearMap`
- `Papers.arxiv_2505_12403.wHat`
- `Papers.arxiv_2505_12403.userDataRate_eq_wHat`
- `Papers.arxiv_2505_12403.constraintC3Fun`
- `Papers.arxiv_2505_12403.partialWHatVarpi`
- `Papers.arxiv_2505_12403.partialWHatTau`
- `Papers.arxiv_2505_12403.hasDerivAt_wHat_varpi`
- `Papers.arxiv_2505_12403.deriv_wHat_varpi`
- `Papers.arxiv_2505_12403.hasDerivAt_wHat_tau`
- `Papers.arxiv_2505_12403.deriv_wHat_tau`
- `Papers.arxiv_2505_12403.partial2_wHat_varpi_varpi`
- `Papers.arxiv_2505_12403.partial2_wHat_varpi_tau`
- `Papers.arxiv_2505_12403.partial2_wHat_tau_varpi`
- `Papers.arxiv_2505_12403.partial2_wHat_tau_tau`
- `Papers.arxiv_2505_12403.wHatBaseMatrix`
- `Papers.arxiv_2505_12403.wHatHessian`
- `Papers.arxiv_2505_12403.wHatHessian_eq_repaired_eq14`
- `Papers.arxiv_2505_12403.wHatEigenvalue1`
- `Papers.arxiv_2505_12403.wHatEigenvalue2`
- `Papers.arxiv_2505_12403.trace_wHatHessian`
- `Papers.arxiv_2505_12403.det_wHatHessian`
- `Papers.arxiv_2505_12403.wHatHessian_mulVec_eigenvector1`
- `Papers.arxiv_2505_12403.wHatHessian_mulVec_eigenvector2`
- `Papers.arxiv_2505_12403.wHatEigenvalues_nonpos`
- `Papers.arxiv_2505_12403.wHatHessian_quadraticForm_eq`
- `Papers.arxiv_2505_12403.wHatHessian_negSemidef`
- `Papers.arxiv_2505_12403.paperPrintedWHatHessian`
- `Papers.arxiv_2505_12403.paperPrintedWHatEigenvalue1`
- `Papers.arxiv_2505_12403.paperPrintedWHatHessian_ne_wHatHessian_of_ne_one`
- `Papers.arxiv_2505_12403.appendix_eq14_counterexample_on_wppan`
- `Papers.arxiv_2505_12403.wHat_mono_varpi`
- `Papers.arxiv_2505_12403.concaveOn_wHat_pos`
- `Papers.arxiv_2505_12403.concaveOn_wHat_nonneg`
- `Papers.arxiv_2505_12403.concaveOn_userDataRate`
- `Papers.arxiv_2505_12403.concaveOn_constraintC3Fun`
- `Papers.arxiv_2505_12403.lemma1_convex_epigraphFeasibleSet`
- `Papers.arxiv_2505_12403.lemma1_searchBased_convex_epigraphFeasibleSet`
- `Papers.arxiv_2505_12403.lemma1_greedy_convex_epigraphFeasibleSet`
- `Papers.arxiv_2505_12403.lemma1_naive_convex_epigraphFeasibleSet`
- `Papers.arxiv_2505_12403.sectionV_wppan_nonvacuity_witness`

## Source correspondence

- `arxiv.tex`, Section IV-A, Lemma 1 (`\label{lemma:1}`,
  lines 219–224): `lemma1_convex_epigraphFeasibleSet`,
  `lemma1_searchBased_convex_epigraphFeasibleSet`, `lemma1_greedy_convex_epigraphFeasibleSet`,
  `lemma1_naive_convex_epigraphFeasibleSet`.
- `arxiv.tex`, Appendix A (`\label{app:1}`, Eqs. (11)–(15),
  lines 306–338): `psiParam`, `varpiLinearMap`, `wHat`, `constraintC3Fun`, `wHatHessian`,
  `wHatHessian_eq_repaired_eq14`, `wHatEigenvalue1`, `wHatEigenvalue2`, `wHatHessian_negSemidef`,
  `concaveOn_wHat_pos`, `concaveOn_wHat_nonneg`, `concaveOn_userDataRate`,
  `concaveOn_constraintC3Fun`.
- `arxiv.tex`, Section V (lines 266–269):
  `sectionV_wppan_nonvacuity_witness`.

## Formalization Notes

- In Appendix A (`arxiv.tex:325-335`, `arXiv:2505.12403v1`), the displayed Hessian prefactor in
  Eq. (14) and nonzero eigenvalue in Eq. (15) write $\frac{\Psi^4}{(\Psi^2 \varpi + \tau_m^u)^2
  \log(2)}$ in place of $\frac{\Psi^2}{(\Psi \varpi + \tau_m^u)^2 \log(2)}$. Because both prefactors
  are nonnegative, the negative semidefiniteness of $\nabla^2 \hat{w}$, the concavity of $\hat{w}$,
  and Lemma 1 hold unchanged. We prove both the repaired identity `wHatHessian_eq_repaired_eq14`
  and the concrete discrepancy witness `appendix_eq14_counterexample_on_wppan` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12403

/-! ### 1. Appendix A Auxiliary Functions (Equations (11) and (12)) -/

section AppendixFunctions

/-- Effective uplink channel gain parameter $\Psi = \rho \|g_m^u(\mathbf{b}_m^u)\|^2$ in
Appendix A (`arxiv.tex:312`). -/
noncomputable def psiParam {N : ℕ} (rho : ℝ) (h1 h2 : Fin N → ℂ) (bU : Fin N → ℝ) : ℝ :=
  rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2

/-- Unfolding identity for `psiParam`. -/
lemma psiParam_def {N : ℕ} (rho : ℝ) (h1 h2 : Fin N → ℂ) (bU : Fin N → ℝ) :
    psiParam rho h1 h2 bU = rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2 := rfl

/-- Nonnegativity of $\Psi = \rho \|g_m^u\|^2$ for $\rho \ge 0$. -/
theorem psiParam_nonneg {N : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (h1 h2 : Fin N → ℂ) (bU : Fin N → ℝ) :
    0 ≤ psiParam rho h1 h2 bU :=
  mul_nonneg hrho (sq_nonneg _)

/-- Linear map $\varpi(\boldsymbol{\tau}_d) = \sum_{q=1}^{|\mathcal{Q}|} \tau_q^d
\Phi_{\mathrm{EH},m,q}$ from Appendix A (`arxiv.tex:312`). -/
noncomputable def varpiLinearMap {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) (h1 h2 : Fin N → ℂ) (bD : Q → Fin N → ℝ) :
    (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun tauD := totalHarvestedEnergy p P0 h1 h2 bD tauD
  map_add' x y := by
    simp only [totalHarvestedEnergy_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [totalHarvestedEnergy_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]

@[simp, grind =]
lemma varpiLinearMap_apply {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) (h1 h2 : Fin N → ℂ) (bD : Q → Fin N → ℝ) (tauD : Q → ℝ) :
    varpiLinearMap p P0 h1 h2 bD tauD = totalHarvestedEnergy p P0 h1 h2 bD tauD := rfl

/-- Perspective rate function $\hat{w}(\varpi, \tau_m^u) = \tau_m^u \log_2\left(1 +
\frac{\varpi}{\tau_m^u}\Psi\right)$ from Appendix A (Eq. (12), `arxiv.tex:314-315`). -/
noncomputable def wHat (Psi varpi tau : ℝ) : ℝ :=
  tau * Real.logb 2 (1 + (varpi / tau) * Psi)

/-- Unfolding identity for `wHat`. -/
lemma wHat_def (Psi varpi tau : ℝ) :
    wHat Psi varpi tau = tau * Real.logb 2 (1 + (varpi / tau) * Psi) := rfl

@[simp, grind =]
lemma wHat_zero_tau (Psi varpi : ℝ) : wHat Psi varpi 0 = 0 := by
  simp [wHat_def]

@[simp, grind =]
lemma wHat_zero_varpi (Psi tau : ℝ) : wHat Psi 0 tau = 0 := by
  simp [wHat_def]

@[simp, grind =]
lemma wHat_zero_psi (varpi tau : ℝ) : wHat 0 varpi tau = 0 := by
  simp [wHat_def]

/-- User $m$'s data rate $R_m$ equals the composition
$\hat{w}(\Psi_m, \varpi_m(\boldsymbol{\tau}_d), \tau_m^u)$ (`arxiv.tex:309-315`). -/
theorem userDataRate_eq_wHat {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) :
    userDataRate p P0 rho h1 h2 bD bU tauD tauU =
      wHat (psiParam rho h1 h2 bU) (varpiLinearMap p P0 h1 h2 bD tauD) tauU := by
  rw [userDataRate_def, wHat_def, psiParam_def, varpiLinearMap_apply]
  congr 2
  ring

/-- Constraint $\mathrm{C}_3$ slack function
$w = \tau_m^u \log_2\left(1 + \frac{\Psi}{\tau_m^u} \sum_{q=1}^{|\mathcal{Q}|}
\tau_q^d \Phi_{\mathrm{EH},m,q}\right) - v$ from Appendix A (Eq. (11), `arxiv.tex:309-310`). -/
noncomputable def constraintC3Fun {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU v : ℝ) : ℝ :=
  wHat (psiParam rho h1 h2 bU) (varpiLinearMap p P0 h1 h2 bD tauD) tauU - v

/-- Unfolding identity for `constraintC3Fun`. -/
lemma constraintC3Fun_def {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU v : ℝ) :
    constraintC3Fun p P0 rho h1 h2 bD bU tauD tauU v =
      wHat (psiParam rho h1 h2 bU) (varpiLinearMap p P0 h1 h2 bD tauD) tauU - v := rfl

/-- Constraint $\mathrm{C}_3$ holds for user $m$ ($v \le R_m$) if and only if
$0 \le w_m(\boldsymbol{\tau}_d, \tau_m^u, v)$. -/
theorem le_userDataRate_iff_constraintC3Fun_nonneg {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU v : ℝ) :
    v ≤ userDataRate p P0 rho h1 h2 bD bU tauD tauU ↔
      0 ≤ constraintC3Fun p P0 rho h1 h2 bD bU tauD tauU v := by
  rw [constraintC3Fun_def, ← userDataRate_eq_wHat, sub_nonneg]

end AppendixFunctions

/-! ### 2. First and Second Partial Derivatives and Hessian Matrix of $\hat{w}$ -/

section DerivativesAndHessian

/-- First partial derivative $\frac{\partial \hat{w}}{\partial \varpi}(\varpi, \tau) =
\frac{\Psi \tau}{(\Psi \varpi + \tau) \log 2}$. -/
noncomputable def partialWHatVarpi (Psi varpi tau : ℝ) : ℝ :=
  (Psi * tau) / ((Psi * varpi + tau) * Real.log 2)

/-- First partial derivative $\frac{\partial \hat{w}}{\partial \tau}(\varpi, \tau) =
\log_2\left(1 + \frac{\varpi}{\tau}\Psi\right) - \frac{\Psi \varpi}{(\Psi \varpi + \tau)\log 2}$. -/
noncomputable def partialWHatTau (Psi varpi tau : ℝ) : ℝ :=
  Real.logb 2 (1 + (varpi / tau) * Psi) - (Psi * varpi) / ((Psi * varpi + tau) * Real.log 2)

/-- For $\Psi * \varpi + \tau > 0$ and $\tau > 0$, `wHat Psi · tau` has derivative
`partialWHatVarpi Psi varpi tau` at `varpi`. -/
theorem hasDerivAt_wHat_varpi {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun x ↦ wHat Psi x tau) (partialWHatVarpi Psi varpi tau) varpi := by
  have hEq : 1 + (varpi / tau) * Psi = (Psi * varpi + tau) / tau := by
    field_simp [htau.ne']
    ring
  have harg_pos : 0 < 1 + (varpi / tau) * Psi := by
    rw [hEq]
    exact div_pos hsum htau
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + (x / tau) * Psi) (Psi / tau) varpi := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / tau) (1 / tau) varpi :=
      (hasDerivAt_id varpi).div_const tau
    have h2 : HasDerivAt (fun x : ℝ ↦ (x / tau) * Psi) ((1 / tau) * Psi) varpi :=
      h1.mul_const Psi
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 + (x / tau) * Psi) (0 + (1 / tau) * Psi) varpi :=
      (hasDerivAt_const varpi (1 : ℝ)).add h2
    exact h3.congr_deriv (by ring)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + (x / tau) * Psi))
      ((Psi / tau) / (1 + (varpi / tau) * Psi)) varpi :=
    hinner.log harg_pos.ne'
  have hlogb : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + (x / tau) * Psi))
      (((Psi / tau) / (1 + (varpi / tau) * Psi)) / Real.log 2) varpi := by
    simpa [Real.logb] using hlog.div_const (Real.log 2)
  have hmul : HasDerivAt (fun x : ℝ ↦ tau * Real.logb 2 (1 + (x / tau) * Psi))
      (tau * (((Psi / tau) / (1 + (varpi / tau) * Psi)) / Real.log 2)) varpi :=
    hlogb.const_mul tau
  refine hmul.congr_deriv ?_
  rw [partialWHatVarpi, hEq]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [htau.ne', hsum.ne', hlog2]

/-- Value of $\frac{\partial \hat{w}}{\partial \varpi}(\varpi, \tau)$ for $\tau > 0$ and
$\Psi \varpi + \tau > 0$. -/
theorem deriv_wHat_varpi {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    deriv (fun x ↦ wHat Psi x tau) varpi = partialWHatVarpi Psi varpi tau :=
  (hasDerivAt_wHat_varpi htau hsum).deriv

/-- For $\Psi * \varpi + \tau > 0$ and $\tau > 0$, `wHat Psi varpi ·` has derivative
`partialWHatTau Psi varpi tau` at `tau`. -/
theorem hasDerivAt_wHat_tau {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun t ↦ wHat Psi varpi t) (partialWHatTau Psi varpi tau) tau := by
  have hEq : 1 + (varpi / tau) * Psi = (Psi * varpi + tau) / tau := by
    field_simp [htau.ne']
    ring
  have harg_pos : 0 < 1 + (varpi / tau) * Psi := by
    rw [hEq]
    exact div_pos hsum htau
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(tau ^ 2)⁻¹) tau :=
    hasDerivAt_inv htau.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + (varpi / t) * Psi)
      (-(varpi * Psi) / tau ^ 2) tau := by
    have h1 : HasDerivAt (fun t : ℝ ↦ varpi * (t⁻¹ * Psi))
        (varpi * (-(tau ^ 2)⁻¹ * Psi)) tau :=
      (hinv.mul_const Psi).const_mul varpi
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + varpi * (t⁻¹ * Psi))
        (0 + varpi * (-(tau ^ 2)⁻¹ * Psi)) tau :=
      (hasDerivAt_const tau (1 : ℝ)).add h1
    have hcongr : (fun t : ℝ ↦ 1 + varpi * (t⁻¹ * Psi)) =
        (fun t : ℝ ↦ 1 + (varpi / t) * Psi) := by
      ext t
      ring
    rw [hcongr] at h2
    exact h2.congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + (varpi / t) * Psi))
      ((-(varpi * Psi) / tau ^ 2) / (1 + (varpi / tau) * Psi)) tau :=
    hinner.log harg_pos.ne'
  have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + (varpi / t) * Psi))
      (((-(varpi * Psi) / tau ^ 2) / (1 + (varpi / tau) * Psi)) / Real.log 2) tau := by
    simpa [Real.logb] using hlog.div_const (Real.log 2)
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.logb 2 (1 + (varpi / t) * Psi))
      (1 * Real.logb 2 (1 + (varpi / tau) * Psi) +
        tau * (((-(varpi * Psi) / tau ^ 2) / (1 + (varpi / tau) * Psi)) / Real.log 2)) tau :=
    (hasDerivAt_id tau).mul hlogb
  refine hprod.congr_deriv ?_
  rw [partialWHatTau, hEq]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [htau.ne', hsum.ne', hlog2]
  ring

/-- Value of $\frac{\partial \hat{w}}{\partial \tau}(\varpi, \tau)$ for $\tau > 0$ and
$\Psi \varpi + \tau > 0$. -/
theorem deriv_wHat_tau {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    deriv (fun t ↦ wHat Psi varpi t) tau = partialWHatTau Psi varpi tau :=
  (hasDerivAt_wHat_tau htau hsum).deriv

/-- Second partial derivative $\frac{\partial^2 \hat{w}}{\partial \varpi^2}(\varpi, \tau) =
-\frac{\Psi^2 \tau}{(\Psi \varpi + \tau)^2 \log 2}$. -/
theorem hasDerivAt_partialWHatVarpi_varpi {Psi varpi tau : ℝ}
    (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun x ↦ partialWHatVarpi Psi x tau)
      (-(Psi ^ 2 * tau) / ((Psi * varpi + tau) ^ 2 * Real.log 2)) varpi := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden_ne : (Psi * varpi + tau) * Real.log 2 ≠ 0 := mul_ne_zero hsum.ne' hlog2
  have hlin : HasDerivAt (fun x : ℝ ↦ (Psi * x + tau) * Real.log 2) (Psi * Real.log 2) varpi := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Psi * x + tau) (Psi * 1 + 0) varpi :=
      ((hasDerivAt_id varpi).const_mul Psi).add (hasDerivAt_const varpi tau)
    exact (h1.mul_const (Real.log 2)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x : ℝ ↦ (Psi * tau) / ((Psi * x + tau) * Real.log 2))
      ((0 * ((Psi * varpi + tau) * Real.log 2) - (Psi * tau) * (Psi * Real.log 2)) /
        ((Psi * varpi + tau) * Real.log 2) ^ 2) varpi :=
    (hasDerivAt_const varpi (Psi * tau)).div hlin hden_ne
  refine hquot.congr_deriv ?_
  field_simp [hsum.ne', hlog2]
  ring

/-- Closed form for $\frac{\partial^2 \hat{w}}{\partial \varpi^2}(\varpi, \tau)$. -/
theorem partial2_wHat_varpi_varpi {Psi varpi tau : ℝ}
    (hsum : 0 < Psi * varpi + tau) :
    deriv (fun x ↦ partialWHatVarpi Psi x tau) varpi =
      -(Psi ^ 2 * tau) / ((Psi * varpi + tau) ^ 2 * Real.log 2) :=
  (hasDerivAt_partialWHatVarpi_varpi hsum).deriv

/-- Mixed partial derivative $\frac{\partial}{\partial \tau}\left(\frac{\partial \hat{w}}
{\partial \varpi}\right)(\varpi, \tau) = \frac{\Psi^2 \varpi}{(\Psi \varpi + \tau)^2 \log 2}$. -/
theorem hasDerivAt_partialWHatVarpi_tau {Psi varpi tau : ℝ}
    (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun t ↦ partialWHatVarpi Psi varpi t)
      ((Psi ^ 2 * varpi) / ((Psi * varpi + tau) ^ 2 * Real.log 2)) tau := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden_ne : (Psi * varpi + tau) * Real.log 2 ≠ 0 := mul_ne_zero hsum.ne' hlog2
  have hnum : HasDerivAt (fun t : ℝ ↦ Psi * t) Psi tau := by
    simpa using (hasDerivAt_id tau).const_mul Psi
  have hden : HasDerivAt (fun t : ℝ ↦ (Psi * varpi + t) * Real.log 2) (Real.log 2) tau := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Psi * varpi + t) (0 + 1) tau :=
      (hasDerivAt_const tau (Psi * varpi)).add (hasDerivAt_id tau)
    exact (h1.mul_const (Real.log 2)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun t : ℝ ↦ (Psi * t) / ((Psi * varpi + t) * Real.log 2))
      ((Psi * ((Psi * varpi + tau) * Real.log 2) - (Psi * tau) * Real.log 2) /
        ((Psi * varpi + tau) * Real.log 2) ^ 2) tau :=
    hnum.div hden hden_ne
  refine hquot.congr_deriv ?_
  field_simp [hsum.ne', hlog2]
  ring

/-- Closed form for $\frac{\partial^2 \hat{w}}{\partial \tau \partial \varpi}(\varpi, \tau)$. -/
theorem partial2_wHat_varpi_tau {Psi varpi tau : ℝ}
    (hsum : 0 < Psi * varpi + tau) :
    deriv (fun t ↦ partialWHatVarpi Psi varpi t) tau =
      (Psi ^ 2 * varpi) / ((Psi * varpi + tau) ^ 2 * Real.log 2) :=
  (hasDerivAt_partialWHatVarpi_tau hsum).deriv

/-- Mixed partial derivative $\frac{\partial}{\partial \varpi}\left(\frac{\partial \hat{w}}
{\partial \tau}\right)(\varpi, \tau) = \frac{\Psi^2 \varpi}{(\Psi \varpi + \tau)^2 \log 2}$. -/
theorem hasDerivAt_partialWHatTau_varpi {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun x ↦ partialWHatTau Psi x tau)
      ((Psi ^ 2 * varpi) / ((Psi * varpi + tau) ^ 2 * Real.log 2)) varpi := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden_ne : (Psi * varpi + tau) * Real.log 2 ≠ 0 := mul_ne_zero hsum.ne' hlog2
  have hEq : 1 + (varpi / tau) * Psi = (Psi * varpi + tau) / tau := by
    field_simp [htau.ne']
    ring
  have harg_pos : 0 < 1 + (varpi / tau) * Psi := by
    rw [hEq]
    exact div_pos hsum htau
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + (x / tau) * Psi) (Psi / tau) varpi := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / tau) (1 / tau) varpi :=
      (hasDerivAt_id varpi).div_const tau
    have h2 : HasDerivAt (fun x : ℝ ↦ (x / tau) * Psi) ((1 / tau) * Psi) varpi :=
      h1.mul_const Psi
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 + (x / tau) * Psi) (0 + (1 / tau) * Psi) varpi :=
      (hasDerivAt_const varpi (1 : ℝ)).add h2
    exact h3.congr_deriv (by ring)
  have hlogb : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + (x / tau) * Psi))
      (((Psi / tau) / (1 + (varpi / tau) * Psi)) / Real.log 2) varpi := by
    simpa [Real.logb] using (hinner.log harg_pos.ne').div_const (Real.log 2)
  have hnum : HasDerivAt (fun x : ℝ ↦ Psi * x) Psi varpi := by
    simpa using (hasDerivAt_id varpi).const_mul Psi
  have hden : HasDerivAt (fun x : ℝ ↦ (Psi * x + tau) * Real.log 2) (Psi * Real.log 2) varpi := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Psi * x + tau) (Psi * 1 + 0) varpi :=
      ((hasDerivAt_id varpi).const_mul Psi).add (hasDerivAt_const varpi tau)
    exact (h1.mul_const (Real.log 2)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x : ℝ ↦ (Psi * x) / ((Psi * x + tau) * Real.log 2))
      ((Psi * ((Psi * varpi + tau) * Real.log 2) - (Psi * varpi) * (Psi * Real.log 2)) /
        ((Psi * varpi + tau) * Real.log 2) ^ 2) varpi :=
    hnum.div hden hden_ne
  have hsub : HasDerivAt (fun x : ℝ ↦ partialWHatTau Psi x tau)
      ((((Psi / tau) / (1 + (varpi / tau) * Psi)) / Real.log 2) -
        ((Psi * ((Psi * varpi + tau) * Real.log 2) - (Psi * varpi) * (Psi * Real.log 2)) /
          ((Psi * varpi + tau) * Real.log 2) ^ 2)) varpi :=
    hlogb.sub hquot
  refine hsub.congr_deriv ?_
  rw [hEq]
  field_simp [htau.ne', hsum.ne', hlog2]
  ring

/-- Closed form for $\frac{\partial^2 \hat{w}}{\partial \varpi \partial \tau}(\varpi, \tau)$. -/
theorem partial2_wHat_tau_varpi {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    deriv (fun x ↦ partialWHatTau Psi x tau) varpi =
      (Psi ^ 2 * varpi) / ((Psi * varpi + tau) ^ 2 * Real.log 2) :=
  (hasDerivAt_partialWHatTau_varpi htau hsum).deriv

/-- Second partial derivative $\frac{\partial^2 \hat{w}}{\partial \tau^2}(\varpi, \tau) =
-\frac{\Psi^2 \varpi^2}{\tau (\Psi \varpi + \tau)^2 \log 2}$. -/
theorem hasDerivAt_partialWHatTau_tau {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    HasDerivAt (fun t ↦ partialWHatTau Psi varpi t)
      (-(Psi ^ 2 * varpi ^ 2) / (tau * (Psi * varpi + tau) ^ 2 * Real.log 2)) tau := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden_ne : (Psi * varpi + tau) * Real.log 2 ≠ 0 := mul_ne_zero hsum.ne' hlog2
  have hEq : 1 + (varpi / tau) * Psi = (Psi * varpi + tau) / tau := by
    field_simp [htau.ne']
    ring
  have harg_pos : 0 < 1 + (varpi / tau) * Psi := by
    rw [hEq]
    exact div_pos hsum htau
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(tau ^ 2)⁻¹) tau :=
    hasDerivAt_inv htau.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + (varpi / t) * Psi)
      (-(varpi * Psi) / tau ^ 2) tau := by
    have h1 : HasDerivAt (fun t : ℝ ↦ varpi * (t⁻¹ * Psi))
        (varpi * (-(tau ^ 2)⁻¹ * Psi)) tau :=
      (hinv.mul_const Psi).const_mul varpi
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + varpi * (t⁻¹ * Psi))
        (0 + varpi * (-(tau ^ 2)⁻¹ * Psi)) tau :=
      (hasDerivAt_const tau (1 : ℝ)).add h1
    have hcongr : (fun t : ℝ ↦ 1 + varpi * (t⁻¹ * Psi)) =
        (fun t : ℝ ↦ 1 + (varpi / t) * Psi) := by
      ext t
      ring
    rw [hcongr] at h2
    exact h2.congr_deriv (by ring)
  have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + (varpi / t) * Psi))
      (((-(varpi * Psi) / tau ^ 2) / (1 + (varpi / tau) * Psi)) / Real.log 2) tau := by
    simpa [Real.logb] using (hinner.log harg_pos.ne').div_const (Real.log 2)
  have hden : HasDerivAt (fun t : ℝ ↦ (Psi * varpi + t) * Real.log 2) (Real.log 2) tau := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Psi * varpi + t) (0 + 1) tau :=
      (hasDerivAt_const tau (Psi * varpi)).add (hasDerivAt_id tau)
    exact (h1.mul_const (Real.log 2)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun t : ℝ ↦ (Psi * varpi) / ((Psi * varpi + t) * Real.log 2))
      ((0 * ((Psi * varpi + tau) * Real.log 2) - (Psi * varpi) * Real.log 2) /
        ((Psi * varpi + tau) * Real.log 2) ^ 2) tau :=
    (hasDerivAt_const tau (Psi * varpi)).div hden hden_ne
  have hsub : HasDerivAt (fun t : ℝ ↦ partialWHatTau Psi varpi t)
      ((((-(varpi * Psi) / tau ^ 2) / (1 + (varpi / tau) * Psi)) / Real.log 2) -
        ((0 * ((Psi * varpi + tau) * Real.log 2) - (Psi * varpi) * Real.log 2) /
          ((Psi * varpi + tau) * Real.log 2) ^ 2)) tau :=
    hlogb.sub hquot
  refine hsub.congr_deriv ?_
  rw [hEq]
  field_simp [htau.ne', hsum.ne', hlog2]
  ring

/-- Closed form for $\frac{\partial^2 \hat{w}}{\partial \tau^2}(\varpi, \tau)$. -/
theorem partial2_wHat_tau_tau {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    deriv (fun t ↦ partialWHatTau Psi varpi t) tau =
      -(Psi ^ 2 * varpi ^ 2) / (tau * (Psi * varpi + tau) ^ 2 * Real.log 2) :=
  (hasDerivAt_partialWHatTau_tau htau hsum).deriv

/-- The $2 \times 2$ base matrix $\begin{bmatrix} -\tau_m^u & \varpi \\ \varpi &
-\frac{\varpi^2}{\tau_m^u} \end{bmatrix}$ appearing in Eq. (14) of Appendix A
(`arxiv.tex:326-329`). -/
noncomputable def wHatBaseMatrix (varpi tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then -tau else varpi
    else
      if j = 0 then varpi else -(varpi ^ 2 / tau)

@[simp, grind =]
lemma wHatBaseMatrix_zero_zero (varpi tau : ℝ) :
    wHatBaseMatrix varpi tau 0 0 = -tau := rfl

@[simp, grind =]
lemma wHatBaseMatrix_zero_one (varpi tau : ℝ) :
    wHatBaseMatrix varpi tau 0 1 = varpi := rfl

@[simp, grind =]
lemma wHatBaseMatrix_one_zero (varpi tau : ℝ) :
    wHatBaseMatrix varpi tau 1 0 = varpi := rfl

@[simp, grind =]
lemma wHatBaseMatrix_one_one (varpi tau : ℝ) :
    wHatBaseMatrix varpi tau 1 1 = -(varpi ^ 2 / tau) := rfl

/-- The $2 \times 2$ Hessian matrix $\nabla^2 \hat{w}(\varpi, \tau_m^u)$ defined from the second
partial derivatives of $\hat{w}$ (Eq. (13), `arxiv.tex:318-323`). -/
noncomputable def wHatHessian (Psi varpi tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then deriv (fun x ↦ partialWHatVarpi Psi x tau) varpi
      else deriv (fun t ↦ partialWHatVarpi Psi varpi t) tau
    else
      if j = 0 then deriv (fun x ↦ partialWHatTau Psi x tau) varpi
      else deriv (fun t ↦ partialWHatTau Psi varpi t) tau

/-- Repaired Eq. (14) factorization of the Hessian matrix $\nabla^2 \hat{w}(\varpi, \tau_m^u)$
(`arxiv.tex:325-330`):
$$\nabla^2 \hat{w}(\varpi, \tau_m^u) =
\frac{\Psi^2}{(\Psi \varpi + \tau_m^u)^2 \log(2)}
\begin{bmatrix} -\tau_m^u & \varpi \\ \varpi & -\frac{\varpi^2}{\tau_m^u} \end{bmatrix}.$$ -/
theorem wHatHessian_eq_repaired_eq14 {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    wHatHessian Psi varpi tau =
      (Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) • wHatBaseMatrix varpi tau := by
  ext i j
  fin_cases i <;> fin_cases j
  · change deriv (fun x ↦ partialWHatVarpi Psi x tau) varpi =
      (Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * (-tau)
    rw [partial2_wHat_varpi_varpi hsum]
    ring
  · change deriv (fun t ↦ partialWHatVarpi Psi varpi t) tau =
      (Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * varpi
    rw [partial2_wHat_varpi_tau hsum]
    ring
  · change deriv (fun x ↦ partialWHatTau Psi x tau) varpi =
      (Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * varpi
    rw [partial2_wHat_tau_varpi htau hsum]
    ring
  · change deriv (fun t ↦ partialWHatTau Psi varpi t) tau =
      (Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * (-(varpi ^ 2 / tau))
    rw [partial2_wHat_tau_tau htau hsum]
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp [htau.ne', hsum.ne', hlog2]

/-- Repaired first eigenvalue $\lambda_{\hat{w},1} =
-\frac{\Psi^2(\varpi^2 + (\tau_m^u)^2)}{\tau_m^u(\Psi \varpi + \tau_m^u)^2 \log(2)}$ of
$\nabla^2 \hat{w}(\varpi, \tau_m^u)$ (Eq. (15), `arxiv.tex:333-335`). -/
noncomputable def wHatEigenvalue1 (Psi varpi tau : ℝ) : ℝ :=
  -(Psi ^ 2 * (varpi ^ 2 + tau ^ 2)) / (tau * (Psi * varpi + tau) ^ 2 * Real.log 2)

/-- Second eigenvalue $\lambda_{\hat{w},2} = 0$ of $\nabla^2 \hat{w}(\varpi, \tau_m^u)$
(`arxiv.tex:336`). -/
def wHatEigenvalue2 : ℝ := 0

/-- The trace of $\nabla^2 \hat{w}(\varpi, \tau_m^u)$ equals $\lambda_{\hat{w},1} +
\lambda_{\hat{w},2}$. -/
theorem trace_wHatHessian {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    Matrix.trace (wHatHessian Psi varpi tau) =
      wHatEigenvalue1 Psi varpi tau + wHatEigenvalue2 := by
  rw [wHatHessian_eq_repaired_eq14 htau hsum]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply,
    wHatBaseMatrix_zero_zero, wHatBaseMatrix_one_one, smul_eq_mul, wHatEigenvalue1,
    wHatEigenvalue2, add_zero]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [htau.ne', hsum.ne', hlog2]
  ring

/-- The determinant of $\nabla^2 \hat{w}(\varpi, \tau_m^u)$ vanishes, matching
$\lambda_{\hat{w},1} \lambda_{\hat{w},2} = 0$. -/
theorem det_wHatHessian {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    Matrix.det (wHatHessian Psi varpi tau) =
      wHatEigenvalue1 Psi varpi tau * wHatEigenvalue2 := by
  rw [wHatHessian_eq_repaired_eq14 htau hsum, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, wHatBaseMatrix_zero_zero, wHatBaseMatrix_zero_one,
    wHatBaseMatrix_one_zero, wHatBaseMatrix_one_one, smul_eq_mul, wHatEigenvalue2, mul_zero]
  field_simp [htau.ne']
  ring

/-- Eigenvector equation for $\lambda_{\hat{w},1}$:
$\nabla^2 \hat{w}(\varpi, \tau_m^u) [-\tau_m^u, \varpi]^\mathrm{T} =
\lambda_{\hat{w},1} [-\tau_m^u, \varpi]^\mathrm{T}$. -/
theorem wHatHessian_mulVec_eigenvector1 {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    Matrix.mulVec (wHatHessian Psi varpi tau) ![-tau, varpi] =
      wHatEigenvalue1 Psi varpi tau • ![-tau, varpi] := by
  rw [wHatHessian_eq_repaired_eq14 htau hsum]
  ext i
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  fin_cases i
  · change ∑ j : Fin 2,
        ((Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * wHatBaseMatrix varpi tau 0 j) *
          ![-tau, varpi] j =
      wHatEigenvalue1 Psi varpi tau * (-tau)
    rw [Fin.sum_univ_two, wHatBaseMatrix_zero_zero, wHatBaseMatrix_zero_one, wHatEigenvalue1]
    dsimp
    field_simp [htau.ne', hsum.ne', hlog2]
    ring
  · change ∑ j : Fin 2,
        ((Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * wHatBaseMatrix varpi tau 1 j) *
          ![-tau, varpi] j =
      wHatEigenvalue1 Psi varpi tau * varpi
    rw [Fin.sum_univ_two, wHatBaseMatrix_one_zero, wHatBaseMatrix_one_one, wHatEigenvalue1]
    dsimp
    field_simp [htau.ne', hsum.ne', hlog2]
    ring

/-- Eigenvector equation for $\lambda_{\hat{w},2} = 0$:
$\nabla^2 \hat{w}(\varpi, \tau_m^u) [\varpi, \tau_m^u]^\mathrm{T} = 0$. -/
theorem wHatHessian_mulVec_eigenvector2 {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) :
    Matrix.mulVec (wHatHessian Psi varpi tau) ![varpi, tau] =
      wHatEigenvalue2 • ![varpi, tau] := by
  rw [wHatHessian_eq_repaired_eq14 htau hsum]
  ext i
  fin_cases i
  · change ∑ j : Fin 2,
        ((Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * wHatBaseMatrix varpi tau 0 j) *
          ![varpi, tau] j =
      wHatEigenvalue2 * varpi
    rw [Fin.sum_univ_two, wHatBaseMatrix_zero_zero, wHatBaseMatrix_zero_one, wHatEigenvalue2]
    dsimp
    ring
  · change ∑ j : Fin 2,
        ((Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2)) * wHatBaseMatrix varpi tau 1 j) *
          ![varpi, tau] j =
      wHatEigenvalue2 * tau
    rw [Fin.sum_univ_two, wHatBaseMatrix_one_zero, wHatBaseMatrix_one_one, wHatEigenvalue2]
    dsimp
    field_simp [htau.ne']
    ring

/-- Non-positivity of the eigenvalues $\lambda_{\hat{w},1} \le 0$ and $\lambda_{\hat{w},2} \le 0$
for $\tau_m^u > 0$ (`arxiv.tex:337`). -/
theorem wHatEigenvalues_nonpos (Psi varpi : ℝ) {tau : ℝ} (htau : 0 < tau) :
    wHatEigenvalue1 Psi varpi tau ≤ 0 ∧ wHatEigenvalue2 ≤ 0 := by
  refine ⟨?_, le_rfl⟩
  rw [wHatEigenvalue1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : -(Psi ^ 2 * (varpi ^ 2 + tau ^ 2)) ≤ 0 := by
    have : 0 ≤ Psi ^ 2 * (varpi ^ 2 + tau ^ 2) := by positivity
    linarith
  have hden : 0 ≤ tau * (Psi * varpi + tau) ^ 2 * Real.log 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

/-- Exact quadratic form of the Hessian matrix $\nabla^2 \hat{w}(\varpi, \tau_m^u)$:
$$\mathbf{u}^\mathrm{T} \nabla^2 \hat{w}(\varpi, \tau_m^u) \mathbf{u} =
-\frac{\Psi^2 (\tau_m^u u_0 - \varpi u_1)^2}{\tau_m^u (\Psi \varpi + \tau_m^u)^2 \log(2)}.$$ -/
theorem wHatHessian_quadraticForm_eq {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) (u : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, u i * wHatHessian Psi varpi tau i j * u j) =
      -(Psi ^ 2 * (tau * u 0 - varpi * u 1) ^ 2) /
        (tau * (Psi * varpi + tau) ^ 2 * Real.log 2) := by
  rw [wHatHessian_eq_repaired_eq14 htau hsum]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, wHatBaseMatrix_zero_zero,
    wHatBaseMatrix_zero_one, wHatBaseMatrix_one_zero, wHatBaseMatrix_one_one, smul_eq_mul]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [htau.ne', hsum.ne', hlog2]
  ring

/-- Negative semidefiniteness of the Hessian matrix $\nabla^2 \hat{w}(\varpi, \tau_m^u)$ for
$\tau_m^u > 0$ and $\Psi \varpi + \tau_m^u > 0$ (`arxiv.tex:337`). -/
theorem wHatHessian_negSemidef {Psi varpi tau : ℝ}
    (htau : 0 < tau) (hsum : 0 < Psi * varpi + tau) (u : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, u i * wHatHessian Psi varpi tau i j * u j) ≤ 0 := by
  rw [wHatHessian_quadraticForm_eq htau hsum u]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : -(Psi ^ 2 * (tau * u 0 - varpi * u 1) ^ 2) ≤ 0 := by
    have : 0 ≤ Psi ^ 2 * (tau * u 0 - varpi * u 1) ^ 2 := by positivity
    linarith
  have hden : 0 ≤ tau * (Psi * varpi + tau) ^ 2 * Real.log 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

end DerivativesAndHessian

/-! ### 3. Discrepancy Analysis for the Printed Exponent in Appendix A Eqs. (14)–(15) -/

section ErrataAnalysis

/-- The matrix expression printed in Eq. (14) of Appendix A (`arxiv.tex:326-329`), which writes
$\frac{\Psi^4}{(\Psi^2 \varpi + \tau_m^u)^2 \log(2)}$ in place of
$\frac{\Psi^2}{(\Psi \varpi + \tau_m^u)^2 \log(2)}$. -/
noncomputable def paperPrintedWHatHessian (Psi varpi tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Psi ^ 4 / ((Psi ^ 2 * varpi + tau) ^ 2 * Real.log 2)) • wHatBaseMatrix varpi tau

/-- The eigenvalue expression printed in Eq. (15) of Appendix A (`arxiv.tex:334`). -/
noncomputable def paperPrintedWHatEigenvalue1 (Psi varpi tau : ℝ) : ℝ :=
  -(Psi ^ 4 * (varpi ^ 2 + tau ^ 2)) / (tau * (Psi ^ 2 * varpi + tau) ^ 2 * Real.log 2)

/-- For every $\Psi > 0$ with $\Psi \ne 1$, $\varpi \ge 0$, and $\tau_m^u > 0$, the $(0, 0)$-entry
of the printed Eq. (14) matrix `paperPrintedWHatHessian` differs from the actual second partial
derivative $\frac{\partial^2 \hat{w}}{\partial \varpi^2}(\varpi, \tau_m^u)$. -/
theorem paperPrintedWHatHessian_ne_wHatHessian_of_ne_one {Psi varpi tau : ℝ}
    (hPsi : 0 < Psi) (hPsi1 : Psi ≠ 1) (hvarpi : 0 ≤ varpi) (htau : 0 < tau) :
    paperPrintedWHatHessian Psi varpi tau 0 0 ≠ wHatHessian Psi varpi tau 0 0 := by
  have hsum1 : 0 < Psi * varpi + tau := by positivity
  have hsum2 : 0 < Psi ^ 2 * varpi + tau := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [wHatHessian_eq_repaired_eq14 htau hsum1]
  simp only [paperPrintedWHatHessian, Matrix.smul_apply, wHatBaseMatrix_zero_zero, smul_eq_mul]
  intro hEq
  have hdiv :
      Psi ^ 4 / ((Psi ^ 2 * varpi + tau) ^ 2 * Real.log 2) =
        Psi ^ 2 / ((Psi * varpi + tau) ^ 2 * Real.log 2) := by
    exact mul_right_cancel₀ (neg_ne_zero.mpr htau.ne') hEq
  have hcross :
      Psi ^ 4 * ((Psi * varpi + tau) ^ 2 * Real.log 2) =
        Psi ^ 2 * ((Psi ^ 2 * varpi + tau) ^ 2 * Real.log 2) := by
    exact (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hsum2.ne') hlog2.ne')
      (mul_ne_zero (pow_ne_zero 2 hsum1.ne') hlog2.ne')).mp hdiv
  have hcancel :
      Psi ^ 2 * (Psi * varpi + tau) ^ 2 = (Psi ^ 2 * varpi + tau) ^ 2 := by
    have h1 : (Psi ^ 2 * Real.log 2) * (Psi ^ 2 * (Psi * varpi + tau) ^ 2) =
        (Psi ^ 2 * Real.log 2) * (Psi ^ 2 * varpi + tau) ^ 2 := by
      linarith [hcross]
    exact mul_left_cancel₀ (by positivity) h1
  have hroot : Psi * (Psi * varpi + tau) = Psi ^ 2 * varpi + tau := by
    have hposL : 0 < Psi * (Psi * varpi + tau) := by positivity
    have hposR : 0 < Psi ^ 2 * varpi + tau := hsum2
    have hsq : (Psi * (Psi * varpi + tau)) ^ 2 = (Psi ^ 2 * varpi + tau) ^ 2 := by
      linarith [hcancel]
    nlinarith
  have htau_factor : (Psi - 1) * tau = 0 := by linarith [hroot]
  rcases mul_eq_zero.mp htau_factor with hPsi_eq | htau_eq
  · exact hPsi1 (sub_eq_zero.mp hPsi_eq)
  · exact htau.ne' htau_eq

/-- Concrete counterexample on genuine WPPAN physical carriers satisfying all standing and local
assumptions of `arXiv:2505.12403v1`: for $N = 1$, $d = 3$, $\eta = 3$, $\kappa = 0$, $\rho = 2$
(so $\Psi = \rho \|g_m^u\|^2 = 2 > 0$), $\varpi = 1 > 0$, and $\tau_m^u = 1 > 0$, the actual second
partial derivative $\frac{\partial^2 \hat{w}}{\partial \varpi^2}(\varpi, \tau_m^u)$ is
$-\frac{4}{9 \log 2}$, whereas the printed formula in Eq. (14) evaluates to
$-\frac{16}{25 \log 2} \ne -\frac{4}{9 \log 2}$. -/
theorem appendix_eq14_counterexample_on_wppan :
    let psiM := devicePos 0 0
    let psiP0 := feedPointPos 10 3
    let psiP : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ pinchingAntennaPos 3 0
    let h1 := deviceLoSChannel 3 1 psiM psiP
    let h2 := waveguideChannel 0 1 psiP0 psiP
    let bU := oneHotActivation (0 : Fin 1)
    let Psi := psiParam 2 h1 h2 bU
    Psi = 2 ∧
      wHatHessian Psi 1 1 0 0 = -4 / (9 * Real.log 2) ∧
      paperPrintedWHatHessian Psi 1 1 0 0 = -16 / (25 * Real.log 2) ∧
      paperPrintedWHatHessian Psi 1 1 0 0 ≠ wHatHessian Psi 1 1 0 0 := by
  intro psiM psiP0 psiP h1 h2 bU Psi
  have hdist : ‖psiM - psiP 0‖ = 3 := by
    dsimp only [psiM, psiP]
    rw [norm_devicePos_sub_pinchingAntennaPos_eq_sqrt]
    have h9 : ((0 : ℝ) - 0) ^ 2 + 0 ^ 2 + 3 ^ 2 = 3 ^ 2 := by ring
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hgain : ‖effectiveChannelGain h1 h2 bU‖ = 1 := by
    dsimp only [bU, h1, h2]
    rw [effectiveChannelGain_oneHotActivation, norm_mul,
      deviceLoSChannel_apply, norm_deviceLoSChannelEntry_of_nonneg (by norm_num),
      waveguideChannel_apply, norm_waveguideChannelEntry_zero_kappa, mul_one, hdist]
    norm_num
  have hPsi : Psi = 2 := by
    dsimp only [Psi]
    rw [psiParam_def, hgain]
    norm_num
  have htrue : wHatHessian Psi 1 1 0 0 = -4 / (9 * Real.log 2) := by
    rw [hPsi, wHatHessian_eq_repaired_eq14 (by norm_num) (by norm_num)]
    simp only [Matrix.smul_apply, wHatBaseMatrix_zero_zero, smul_eq_mul]
    ring
  have hprint : paperPrintedWHatHessian Psi 1 1 0 0 = -16 / (25 * Real.log 2) := by
    rw [hPsi]
    simp only [paperPrintedWHatHessian, Matrix.smul_apply, wHatBaseMatrix_zero_zero, smul_eq_mul]
    ring
  refine ⟨hPsi, htrue, hprint, ?_⟩
  rw [hPsi]
  exact paperPrintedWHatHessian_ne_wHatHessian_of_ne_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ErrataAnalysis

/-! ### 4. Proof of Lemma 1: Concavity of $\hat{w}$, $R_m$, and $w_m$ and Convexity of (9) -/

section Lemma1Concavity

/-- Monotonicity of $\hat{w}(\Psi, \varpi, \tau)$ in $\varpi \in \mathbb{R}$ on the domain
$1 + \frac{\varpi}{\tau}\Psi > 0$ when $\Psi \ge 0$ and $\tau \ge 0$ (`arxiv.tex:337`). -/
theorem wHat_mono_varpi {Psi varpi₁ varpi₂ tau : ℝ}
    (hPsi : 0 ≤ Psi) (htau : 0 ≤ tau) (hvarpi₁ : 0 ≤ varpi₁) (hle : varpi₁ ≤ varpi₂) :
    wHat Psi varpi₁ tau ≤ wHat Psi varpi₂ tau := by
  rcases eq_or_lt_of_le htau with rfl | htau_pos
  · simp
  · rw [wHat_def, wHat_def]
    apply mul_le_mul_of_nonneg_left _ htau
    have hdiv : varpi₁ / tau ≤ varpi₂ / tau := div_le_div_of_nonneg_right hle htau
    have hmul : (varpi₁ / tau) * Psi ≤ (varpi₂ / tau) * Psi :=
      mul_le_mul_of_nonneg_right hdiv hPsi
    have hpos₁ : 0 < 1 + (varpi₁ / tau) * Psi := by
      have : 0 ≤ (varpi₁ / tau) * Psi := by positivity
      linarith
    exact Real.logb_le_logb_of_le (by norm_num) hpos₁ (by linarith)

/-- Concavity of the natural logarithm $\log$ on $(0, \infty)$ proved via the first-order
exponential bound $\log y - \log x \le (y - x) / x$. -/
private lemma log_concavity_ineq {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  have hxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  have hbound : ∀ u > 0, Real.log u - Real.log (a * x + b * y) ≤ u / (a * x + b * y) - 1 := by
    intro u hu
    have hdiv_pos : 0 < u / (a * x + b * y) := div_pos hu hxy
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hu.ne' hxy.ne'] at h1
    exact h1
  have hx_bound := mul_le_mul_of_nonneg_left (hbound x hx) ha
  have hy_bound := mul_le_mul_of_nonneg_left (hbound y hy) hb
  have hsum :
      a * (Real.log x - Real.log (a * x + b * y)) +
        b * (Real.log y - Real.log (a * x + b * y)) ≤
      a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) :=
    add_le_add hx_bound hy_bound
  have hRHS : a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) = 0 := by
    have : a * (x / (a * x + b * y)) + b * (y / (a * x + b * y)) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_self hxy.ne']
    linarith
  have hLHS :
      a * (Real.log x - Real.log (a * x + b * y)) +
        b * (Real.log y - Real.log (a * x + b * y)) =
      a * Real.log x + b * Real.log y - (a + b) * Real.log (a * x + b * y) := by
    ring
  rw [hLHS, hab, one_mul, hRHS] at hsum
  linarith

/-- Concavity of $x \mapsto \log_2(1 + \Psi x)$ on $[0, \infty)$ for $\Psi \ge 0$. -/
theorem concaveOn_logb_one_add_mul {Psi : ℝ} (hPsi : 0 ≤ Psi) :
    ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.logb 2 (1 + x * Psi)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : 0 < 1 + x * Psi := by
    have : 0 ≤ x * Psi := mul_nonneg hx hPsi
    linarith
  have hy1 : 0 < 1 + y * Psi := by
    have : 0 ≤ y * Psi := mul_nonneg hy hPsi
    linarith
  have hcomb : 1 + (a * x + b * y) * Psi = a * (1 + x * Psi) + b * (1 + y * Psi) := by
    calc
      1 + (a * x + b * y) * Psi = (a + b) + (a * x + b * y) * Psi := by rw [hab]
      _ = a * (1 + x * Psi) + b * (1 + y * Psi) := by ring
  rw [hcomb]
  have hineq := log_concavity_ineq hx1 hy1 ha hb hab
  have hdiv := div_le_div_of_nonneg_right hineq hlog2.le
  calc
    a * (Real.log (1 + x * Psi) / Real.log 2) + b * (Real.log (1 + y * Psi) / Real.log 2)
      = (a * Real.log (1 + x * Psi) + b * Real.log (1 + y * Psi)) / Real.log 2 := by ring
    _ ≤ Real.log (a * (1 + x * Psi) + b * (1 + y * Psi)) / Real.log 2 := hdiv

/-- Joint concavity of $\hat{w}(\Psi, \varpi, \tau_m^u)$ on the closed nonnegative quadrant
$\{(\varpi, \tau_m^u) \in \mathbb{R}^2 \mid \varpi \ge 0 \wedge \tau_m^u \ge 0\}$ for $\Psi \ge 0$
(Appendix A, `arxiv.tex:337`). -/
theorem concaveOn_wHat_nonneg {Psi : ℝ} (hPsi : 0 ≤ Psi) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (fun p : ℝ × ℝ ↦ wHat Psi p.1 p.2) := by
  have hconv_dom : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    exact ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1),
      add_nonneg (mul_nonneg ha hp₁.2) (mul_nonneg hb hp₂.2)⟩
  refine ⟨hconv_dom, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rcases eq_or_lt_of_le (mul_nonneg ha hp₁.2) with ha1 | ha1_pos
  · rcases eq_or_lt_of_le (mul_nonneg hb hp₂.2) with hb2 | hb2_pos
    · have h1 : a * wHat Psi p₁.1 p₁.2 = 0 := by
        rw [wHat_def, ← mul_assoc, ← ha1, zero_mul]
      have h2 : b * wHat Psi p₂.1 p₂.2 = 0 := by
        rw [wHat_def, ← mul_assoc, ← hb2, zero_mul]
      have h3 : a * p₁.2 + b * p₂.2 = 0 := by linarith
      rw [h1, h2, h3, wHat_zero_tau, add_zero]
    · have ha1' : a * p₁.2 = 0 := ha1.symm
      have h1 : a * wHat Psi p₁.1 p₁.2 = 0 := by
        rw [wHat_def, ← mul_assoc, ha1', zero_mul]
      rw [h1, zero_add, ha1', zero_add]
      have hb_pos : 0 < b := pos_of_mul_pos_left hb2_pos hp₂.2
      have hp₂_pos : 0 < p₂.2 := pos_of_mul_pos_right hb2_pos hb
      have hle : b * p₂.1 ≤ a * p₁.1 + b * p₂.1 :=
        le_add_of_nonneg_left (mul_nonneg ha hp₁.1)
      have hmono := wHat_mono_varpi hPsi hb2_pos.le (mul_nonneg hb hp₂.1) hle
      have hscale : wHat Psi (b * p₂.1) (b * p₂.2) = b * wHat Psi p₂.1 p₂.2 := by
        rw [wHat_def, wHat_def, mul_div_mul_left p₂.1 p₂.2 hb_pos.ne', mul_assoc]
      linarith
  · rcases eq_or_lt_of_le (mul_nonneg hb hp₂.2) with hb2 | hb2_pos
    · have hb2' : b * p₂.2 = 0 := hb2.symm
      have h2 : b * wHat Psi p₂.1 p₂.2 = 0 := by
        rw [wHat_def, ← mul_assoc, hb2', zero_mul]
      rw [h2, add_zero, hb2', add_zero]
      have ha_pos : 0 < a := pos_of_mul_pos_left ha1_pos hp₁.2
      have hle : a * p₁.1 ≤ a * p₁.1 + b * p₂.1 :=
        le_add_of_nonneg_right (mul_nonneg hb hp₂.1)
      have hmono := wHat_mono_varpi hPsi ha1_pos.le (mul_nonneg ha hp₁.1) hle
      have hscale : wHat Psi (a * p₁.1) (a * p₁.2) = a * wHat Psi p₁.1 p₁.2 := by
        rw [wHat_def, wHat_def, mul_div_mul_left p₁.1 p₁.2 ha_pos.ne', mul_assoc]
      linarith
    · have ha_pos : 0 < a := pos_of_mul_pos_left ha1_pos hp₁.2
      have hb_pos : 0 < b := pos_of_mul_pos_left hb2_pos hp₂.2
      have hp₁_pos : 0 < p₁.2 := pos_of_mul_pos_right ha1_pos ha
      have hp₂_pos : 0 < p₂.2 := pos_of_mul_pos_right hb2_pos hb
      have ht_pos : 0 < a * p₁.2 + b * p₂.2 := add_pos ha1_pos hb2_pos
      let α := (a * p₁.2) / (a * p₁.2 + b * p₂.2)
      let β := (b * p₂.2) / (a * p₁.2 + b * p₂.2)
      have hα : 0 ≤ α := div_nonneg ha1_pos.le ht_pos.le
      have hβ : 0 ≤ β := div_nonneg hb2_pos.le ht_pos.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← add_div, div_self ht_pos.ne']
      have hconc := (concaveOn_logb_one_add_mul hPsi).2
        (Set.mem_Ici.mpr (div_nonneg hp₁.1 hp₁_pos.le))
        (Set.mem_Ici.mpr (div_nonneg hp₂.1 hp₂_pos.le)) hα hβ hαβ
      simp only [smul_eq_mul] at hconc
      have hcomb :
          α * (p₁.1 / p₁.2) + β * (p₂.1 / p₂.2) =
            (a * p₁.1 + b * p₂.1) / (a * p₁.2 + b * p₂.2) := by
        dsimp [α, β]
        field_simp [hp₁_pos.ne', hp₂_pos.ne', ht_pos.ne']
      rw [hcomb] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc ht_pos.le
      rw [wHat_def, wHat_def, wHat_def]
      calc
        a * (p₁.2 * Real.logb 2 (1 + (p₁.1 / p₁.2) * Psi)) +
            b * (p₂.2 * Real.logb 2 (1 + (p₂.1 / p₂.2) * Psi))
          = (a * p₁.2 + b * p₂.2) *
              (α * Real.logb 2 (1 + (p₁.1 / p₁.2) * Psi) +
                β * Real.logb 2 (1 + (p₂.1 / p₂.2) * Psi)) := by
              dsimp [α, β]
              field_simp [ht_pos.ne']
        _ ≤ (a * p₁.2 + b * p₂.2) *
              Real.logb 2 (1 + ((a * p₁.1 + b * p₂.1) / (a * p₁.2 + b * p₂.2)) * Psi) := hmul

/-- Joint concavity of $\hat{w}(\Psi, \varpi, \tau_m^u)$ on the half-open region
$\{(\varpi, \tau_m^u) \in \mathbb{R}^2 \mid \varpi \ge 0 \wedge \tau_m^u > 0\}$ for $\Psi \ge 0$. -/
theorem concaveOn_wHat_pos {Psi : ℝ} (hPsi : 0 ≤ Psi) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2} (fun p : ℝ × ℝ ↦ wHat Psi p.1 p.2) := by
  refine (concaveOn_wHat_nonneg hPsi).subset ?_ ?_
  · intro p hp
    exact ⟨hp.1, hp.2.le⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    refine ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1), ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hp₂.2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁.2) (mul_nonneg hb hp₂.2.le)

/-- Joint concavity of user $m$'s data rate $(\boldsymbol{\tau}_d, \boldsymbol{\tau}_u) \mapsto
R_m(\boldsymbol{\tau}_d, \tau_m^u)$ on the nonnegative orthant for fixed antenna activations
(`arxiv.tex:337-338`). -/
theorem concaveOn_userDataRate {N M : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 : Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (m : Fin M) :
    ConcaveOn ℝ
      {t : (Q → ℝ) × (Fin M → ℝ) | (∀ q : Q, 0 ≤ t.1 q) ∧ (∀ μ : Fin M, 0 ≤ t.2 μ)}
      (fun t : (Q → ℝ) × (Fin M → ℝ) ↦ userDataRate p P0 rho h1 h2 bD bU t.1 (t.2 m)) := by
  have hconv_dom :
      Convex ℝ {t : (Q → ℝ) × (Fin M → ℝ) | (∀ q : Q, 0 ≤ t.1 q) ∧ (∀ μ : Fin M, 0 ≤ t.2 μ)} := by
    intro t₁ ht₁ t₂ ht₂ a b ha' hb' _
    simp only [Set.mem_ofPred_eq] at ht₁ ht₂ ⊢
    exact ⟨fun q ↦ add_nonneg (mul_nonneg ha' (ht₁.1 q)) (mul_nonneg hb' (ht₂.1 q)),
      fun μ ↦ add_nonneg (mul_nonneg ha' (ht₁.2 μ)) (mul_nonneg hb' (ht₂.2 μ))⟩
  refine ⟨hconv_dom, ?_⟩
  intro t₁ ht₁ t₂ ht₂ a b ha' hb' hab
  simp only [Set.mem_ofPred_eq] at ht₁ ht₂
  simp only [userDataRate_eq_wHat]
  have hPsi : 0 ≤ psiParam rho h1 h2 bU := psiParam_nonneg hrho h1 h2 bU
  have hE₁ : 0 ≤ varpiLinearMap p P0 h1 h2 bD t₁.1 :=
    totalHarvestedEnergy_nonneg hpMax ha hP0 h1 h2 bD ht₁.1
  have hE₂ : 0 ≤ varpiLinearMap p P0 h1 h2 bD t₂.1 :=
    totalHarvestedEnergy_nonneg hpMax ha hP0 h1 h2 bD ht₂.1
  have hconc := (concaveOn_wHat_nonneg hPsi).2
    (x := (varpiLinearMap p P0 h1 h2 bD t₁.1, t₁.2 m)) ⟨hE₁, ht₁.2 m⟩
    (y := (varpiLinearMap p P0 h1 h2 bD t₂.1, t₂.2 m)) ⟨hE₂, ht₂.2 m⟩ ha' hb' hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc
  have hlin :
      varpiLinearMap p P0 h1 h2 bD (a • t₁ + b • t₂).1 =
        a * varpiLinearMap p P0 h1 h2 bD t₁.1 + b * varpiLinearMap p P0 h1 h2 bD t₂.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_eq_mul]
  have hproj : (a • t₁ + b • t₂).2 m = a * t₁.2 m + b * t₂.2 m := rfl
  rw [hlin, hproj]
  exact hconc

/-- Joint concavity of the constraint $\mathrm{C}_3$ slack function
$(\boldsymbol{\tau}_d, \boldsymbol{\tau}_u, v) \mapsto w_m(\boldsymbol{\tau}_d, \tau_m^u, v) =
R_m(\boldsymbol{\tau}_d, \tau_m^u) - v$ (Eq. (11), `arxiv.tex:309-312, 337-338`). -/
theorem concaveOn_constraintC3Fun {N M : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 : Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (m : Fin M) :
    ConcaveOn ℝ
      {x : (Q → ℝ) × (Fin M → ℝ) × ℝ |
        (∀ q : Q, 0 ≤ x.1 q) ∧ (∀ μ : Fin M, 0 ≤ x.2.1 μ)}
      (fun x : (Q → ℝ) × (Fin M → ℝ) × ℝ ↦
        constraintC3Fun p P0 rho h1 h2 bD bU x.1 (x.2.1 m) x.2.2) := by
  have hconv_dom :
      Convex ℝ {x : (Q → ℝ) × (Fin M → ℝ) × ℝ |
        (∀ q : Q, 0 ≤ x.1 q) ∧ (∀ μ : Fin M, 0 ≤ x.2.1 μ)} := by
    intro x₁ hx₁ x₂ hx₂ a b ha' hb' _
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    exact ⟨fun q ↦ add_nonneg (mul_nonneg ha' (hx₁.1 q)) (mul_nonneg hb' (hx₂.1 q)),
      fun μ ↦ add_nonneg (mul_nonneg ha' (hx₁.2 μ)) (mul_nonneg hb' (hx₂.2 μ))⟩
  refine ⟨hconv_dom, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha' hb' hab
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂
  simp only [constraintC3Fun_def, ← userDataRate_eq_wHat, smul_eq_mul]
  have hrate := (concaveOn_userDataRate hpMax ha hP0 hrho h1 h2 bD bU m).2
    (x := (x₁.1, x₁.2.1)) ⟨hx₁.1, hx₁.2⟩
    (y := (x₂.1, x₂.2.1)) ⟨hx₂.1, hx₂.2⟩ ha' hb' hab
  simp only [smul_eq_mul] at hrate
  have hv : (a • x₁ + b • x₂).2.2 = a * x₁.2.2 + b * x₂.2.2 := rfl
  have h1_eq : (a • x₁ + b • x₂).1 = (a • (x₁.1, x₁.2.1) + b • (x₂.1, x₂.2.1)).1 := rfl
  have h2_eq : (a • x₁ + b • x₂).2.1 m = (a • (x₁.1, x₁.2.1) + b • (x₂.1, x₂.2.1)).2 m := rfl
  rw [hv, h1_eq, h2_eq]
  linarith

/-- **Lemma 1 (`\label{lemma:1}`, `arxiv.tex:219-221`)**: For fixed antenna activation vectors
$\mathbf{b}^d$ and $\mathbf{b}^u$, Problem `\label{opt TS3}` (Eq. (9)) has a convex feasible set in
$(\boldsymbol{\tau}_d, \boldsymbol{\tau}_u, v)$ with linear objective $(\boldsymbol{\tau}_d,
\boldsymbol{\tau}_u, v) \mapsto v$. -/
theorem lemma1_convex_epigraphFeasibleSet {N M : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho) (T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ) :
    Convex ℝ
      {x : (Q → ℝ) × (Fin M → ℝ) × ℝ |
        IsEpigraphFeasible p P0 rho T h1 h2 bD bU x.1 x.2.1 x.2.2} := by
  intro x₁ hx₁ x₂ hx₂ a b ha' hb' hab
  simp only [Set.mem_ofPred_eq, isEpigraphFeasible_iff, isFeasibleTimeAlloc_iff] at hx₁ hx₂ ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hsumD :
        (∑ q : Q, (a • x₁ + b • x₂).1 q) =
          a * (∑ q : Q, x₁.1 q) + b * (∑ q : Q, x₂.1 q) := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsumU :
        (∑ m : Fin M, (a • x₁ + b • x₂).2.1 m) =
          a * (∑ m : Fin M, x₁.2.1 m) + b * (∑ m : Fin M, x₂.2.1 m) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsumD, hsumU]
    have h1 := mul_le_mul_of_nonneg_left hx₁.1.1 ha'
    have h2 := mul_le_mul_of_nonneg_left hx₂.1.1 hb'
    calc
      a * (∑ q : Q, x₁.1 q) + b * (∑ q : Q, x₂.1 q) +
          (a * (∑ m : Fin M, x₁.2.1 m) + b * (∑ m : Fin M, x₂.2.1 m))
        = a * ((∑ q : Q, x₁.1 q) + (∑ m : Fin M, x₁.2.1 m)) +
            b * ((∑ q : Q, x₂.1 q) + (∑ m : Fin M, x₂.2.1 m)) := by ring
      _ ≤ a * T + b * T := add_le_add h1 h2
      _ = (a + b) * T := by ring
      _ = T := by rw [hab, one_mul]
  · intro q
    exact add_nonneg (mul_nonneg ha' (hx₁.1.2.1 q)) (mul_nonneg hb' (hx₂.1.2.1 q))
  · intro m
    exact add_nonneg (mul_nonneg ha' (hx₁.1.2.2 m)) (mul_nonneg hb' (hx₂.1.2.2 m))
  · intro m
    rw [le_userDataRate_iff_constraintC3Fun_nonneg]
    have h₁ : 0 ≤ constraintC3Fun p P0 rho (h1 m) h2 bD (bU m) x₁.1 (x₁.2.1 m) x₁.2.2 :=
      (le_userDataRate_iff_constraintC3Fun_nonneg p P0 rho (h1 m) h2 bD (bU m)
        x₁.1 (x₁.2.1 m) x₁.2.2).mp (hx₁.2 m)
    have h₂ : 0 ≤ constraintC3Fun p P0 rho (h1 m) h2 bD (bU m) x₂.1 (x₂.2.1 m) x₂.2.2 :=
      (le_userDataRate_iff_constraintC3Fun_nonneg p P0 rho (h1 m) h2 bD (bU m)
        x₂.1 (x₂.2.1 m) x₂.2.2).mp (hx₂.2 m)
    have hconc := (concaveOn_constraintC3Fun hpMax ha hP0 hrho (h1 m) h2 bD (bU m) m).2
      ⟨hx₁.1.2.1, hx₁.1.2.2⟩ ⟨hx₂.1.2.1, hx₂.1.2.2⟩ ha' hb' hab
    simp only [smul_eq_mul] at hconc
    have hcomb_nonneg :
        0 ≤ a * constraintC3Fun p P0 rho (h1 m) h2 bD (bU m) x₁.1 (x₁.2.1 m) x₁.2.2 +
          b * constraintC3Fun p P0 rho (h1 m) h2 bD (bU m) x₂.1 (x₂.2.1 m) x₂.2.2 :=
      add_nonneg (mul_nonneg ha' h₁) (mul_nonneg hb' h₂)
    exact hcomb_nonneg.trans hconc

/-- Specialization of **Lemma 1** to Search-based WPPAN with
$\mathcal{Q} = \mathcal{S}$ (`NonemptyAntennaSubset N`) and $\mathbf{b}_m^u = {\mathbf{b}_m^u}^*$
given by Eq. (10) (`optimalUplinkActivation`). -/
theorem lemma1_searchBased_convex_epigraphFeasibleSet {N M : ℕ} [NeZero N]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho) (T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) :
    Convex ℝ
      {x : (NonemptyAntennaSubset N → ℝ) × (Fin M → ℝ) × ℝ |
        IsEpigraphFeasible p P0 rho T h1 h2 (searchDownlinkActivation N)
          (fun m ↦ optimalUplinkActivation (h1 m) h2) x.1 x.2.1 x.2.2} :=
  lemma1_convex_epigraphFeasibleSet hpMax ha hP0 hrho T h1 h2
    (searchDownlinkActivation N) (fun m ↦ optimalUplinkActivation (h1 m) h2)

/-- Specialization of **Lemma 1** to Greedy WPPAN ($\mathcal{Q} = \mathcal{M}$ and
$\mathbf{b}_m^d = \mathbf{b}_m^u = {\mathbf{b}_m^u}^*$, `arxiv.tex:228-230`). -/
theorem lemma1_greedy_convex_epigraphFeasibleSet {N M : ℕ} [NeZero N]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho) (T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) :
    Convex ℝ
      {x : (Fin M → ℝ) × (Fin M → ℝ) × ℝ |
        IsEpigraphFeasible p P0 rho T h1 h2 (greedyActivation h1 h2)
          (greedyActivation h1 h2) x.1 x.2.1 x.2.2} :=
  lemma1_convex_epigraphFeasibleSet hpMax ha hP0 hrho T h1 h2
    (greedyActivation h1 h2) (greedyActivation h1 h2)

/-- Specialization of **Lemma 1** to Naive WPPAN ($\mathcal{Q} = \mathcal{M}$ and one-hot
activations `naiveActivation`, `arxiv.tex:231-233`). -/
theorem lemma1_naive_convex_epigraphFeasibleSet {N M : ℕ} [NeZero N]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho) (T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) :
    Convex ℝ
      {x : (Fin M → ℝ) × (Fin M → ℝ) × ℝ |
        IsEpigraphFeasible p P0 rho T h1 h2 (naiveActivation h1 h2)
          (naiveActivation h1 h2) x.1 x.2.1 x.2.2} :=
  lemma1_convex_epigraphFeasibleSet hpMax ha hP0 hrho T h1 h2
    (naiveActivation h1 h2) (naiveActivation h1 h2)

end Lemma1Concavity

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness (Section V Physical Room Deployment) -/

section NonVacuityWitness

/-- Concrete WPPAN deployment matching Section V's physical room and hardware parameters
(`arxiv.tex:267-269`: $D_x = 10$ m, $D_y = 10$ m, waveguide height $d = 3$ m, $N = 4$ pinching
antennas, $M = 3$ users, $a_{\mathrm{EH}} = 1500$, $b_{\mathrm{EH}} = 0.0022$,
$f_c = 28 \times 10^9$ Hz, $n_{\mathrm{eff}} = 1.4$) proving that all system, energy harvesting,
concavity, and epigraph feasibility conditions are jointly satisfied with a strictly positive
achievable minimum user rate $v > 0$. -/
theorem sectionV_wppan_nonvacuity_witness :
    ∃ (p : EHParams) (Dx Dy d c fc lam neff lamG eta kappa P0 rho T : ℝ)
      (userX userY : Fin 3 → ℝ) (antX : Fin 4 → ℝ)
      (tauD tauU : Fin 3 → ℝ) (v : ℝ),
      IsValidEHParams p ∧
      p.a = 1500 ∧ p.b = 22 / 10000 ∧
      Dx = 10 ∧ Dy = 10 ∧ d = 3 ∧
      fc = 28 * (10 : ℝ) ^ (9 : ℕ) ∧ neff = 14 / 10 ∧
      eta = freeSpaceConst c fc ∧ lamG = guidedWavelength lam neff ∧
      0 < eta ∧ 0 < lam ∧ 0 < lamG ∧ 0 ≤ kappa ∧ 0 < P0 ∧ 0 < rho ∧ 0 < T ∧
      (∀ m : Fin 3, InDeploymentArea Dx Dy (userX m) (userY m)) ∧
      (∀ n : Fin 4, InWaveguideSegment Dx (antX n)) ∧
      let psiM := fun m : Fin 3 ↦ devicePos (userX m) (userY m)
      let psiP0 := feedPointPos Dx d
      let psiP := fun n : Fin 4 ↦ pinchingAntennaPos d (antX n)
      let h1 := fun m : Fin 3 ↦ deviceLoSChannel eta lam (psiM m) psiP
      let h2 := waveguideChannel kappa lamG psiP0 psiP
      let b := naiveActivation h1 h2
      IsEpigraphFeasible p P0 rho T h1 h2 b b tauD tauU v ∧
      0 < v ∧
      Convex ℝ
        {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ |
          IsEpigraphFeasible p P0 rho T h1 h2 b b x.1 x.2.1 x.2.2} := by
  let p : EHParams := ⟨1, 1500, 22 / 10000⟩
  have hp : IsValidEHParams p := by
    rw [isValidEHParams_iff]
    refine ⟨by norm_num [p], by norm_num [p], by norm_num [p]⟩
  let Dx : ℝ := 10
  let Dy : ℝ := 10
  let d : ℝ := 3
  let c : ℝ := 3 * (10 : ℝ) ^ (8 : ℕ)
  let fc : ℝ := 28 * (10 : ℝ) ^ (9 : ℕ)
  let lam : ℝ := c / fc
  let neff : ℝ := 14 / 10
  let lamG : ℝ := guidedWavelength lam neff
  let eta : ℝ := freeSpaceConst c fc
  let kappa : ℝ := 0
  let P0 : ℝ := 10
  let rho : ℝ := (10 : ℝ) ^ (12 : ℕ)
  let T : ℝ := 1
  let userX : Fin 3 → ℝ := ![-3, 0, 3]
  let userY : Fin 3 → ℝ := ![-2, 1, 2]
  let antX : Fin 4 → ℝ := ![-4, -1, 1, 4]
  let tauD : Fin 3 → ℝ := fun _ ↦ 1 / 6
  let tauU : Fin 3 → ℝ := fun _ ↦ 1 / 6
  let psiM := fun m : Fin 3 ↦ devicePos (userX m) (userY m)
  let psiP0 := feedPointPos Dx d
  let psiP := fun n : Fin 4 ↦ pinchingAntennaPos d (antX n)
  let h1 := fun m : Fin 3 ↦ deviceLoSChannel eta lam (psiM m) psiP
  let h2 := waveguideChannel kappa lamG psiP0 psiP
  let b := naiveActivation h1 h2
  let v := minUserRate p P0 rho h1 h2 b b tauD tauU
  have heta : 0 < eta := freeSpaceConst_pos (by positivity) (by positivity)
  have hlam : 0 < lam := by positivity
  have hlamG : 0 < lamG := guidedWavelength_pos hlam (by positivity)
  have hfeas : IsFeasibleTimeAlloc T tauD tauU := by
    rw [isFeasibleTimeAlloc_iff]
    refine ⟨?_, fun _ ↦ by norm_num [tauD], fun _ ↦ by norm_num [tauU]⟩
    simp [tauD, tauU, T]
    norm_num
  have hv_pos : 0 < v := by
    rcases exists_user_eq_minUserRate p P0 rho h1 h2 b b tauD tauU with ⟨m, hm⟩
    dsimp only [v]
    rw [hm, userDataRate_def]
    have htauU_pos : 0 < tauU m := by norm_num [tauU]
    apply mul_pos htauU_pos
    have hdist_pos : 0 < ‖psiM m - psiP 0‖ :=
      norm_devicePos_sub_pinchingAntennaPos_pos (by norm_num [d]) (userX m) (userY m) (antX 0)
    have hgain0_pos : 0 < ‖effectiveChannelGain (h1 m) h2 (oneHotActivation 0)‖ ^ 2 := by
      apply sq_pos_of_pos
      dsimp only [h1, h2]
      rw [effectiveChannelGain_oneHotActivation, norm_mul,
        deviceLoSChannel_apply, norm_deviceLoSChannelEntry_of_nonneg heta.le,
        waveguideChannel_apply, norm_waveguideChannelEntry_zero_kappa, mul_one]
      exact div_pos heta hdist_pos
    have hgain_pos : 0 < ‖effectiveChannelGain (h1 m) h2 (b m)‖ ^ 2 := by
      have hle := (optimalOneHotActivation_spec (h1 m) h2).2
        (oneHotActivation 0) (isOneHotActivation_oneHotActivation 0)
      exact lt_of_lt_of_le hgain0_pos hle
    have hrf_pos : 0 < receivedRFPower P0 (h1 m) h2 (b m) :=
      mul_pos hgain_pos (by norm_num [P0])
    have hslot_pos : 0 < slotHarvestedPower p P0 (h1 m) h2 (b m) :=
      harvestedPower_pos hp hrf_pos
    have hE_pos : 0 < totalHarvestedEnergy p P0 (h1 m) h2 b tauD := by
      rw [totalHarvestedEnergy_def]
      refine Finset.sum_pos' (fun q _ ↦ mul_nonneg (by norm_num [tauD])
        (slotHarvestedPower_nonneg hp.1.le hp.2.1.le (by norm_num [P0]) (h1 m) h2 (b q)))
        ⟨m, Finset.mem_univ m, mul_pos (by norm_num [tauD]) hslot_pos⟩
    have hsnr_pos :
        0 < ((rho * ‖effectiveChannelGain (h1 m) h2 (b m)‖ ^ 2) / tauU m) *
          totalHarvestedEnergy p P0 (h1 m) h2 b tauD := by
      have hrho_pos : 0 < rho := by positivity
      positivity
    exact Real.logb_pos (by norm_num) (by linarith)
  refine ⟨p, Dx, Dy, d, c, fc, lam, neff, lamG, eta, kappa, P0, rho, T,
    userX, userY, antX, tauD, tauU, v,
    hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    heta, hlam, hlamG, le_rfl, by norm_num [P0], by positivity, by norm_num [T],
    ?_, ?_, ?_, hv_pos, ?_⟩
  · intro m
    fin_cases m <;> simp [inDeploymentArea_iff, Dx, Dy, userX, userY] <;> norm_num
  · intro n
    fin_cases n <;> simp [inWaveguideSegment_iff, Dx, antX] <;> norm_num
  · exact isEpigraphFeasible_minUserRate p P0 rho T h1 h2 b b hfeas
  · exact lemma1_naive_convex_epigraphFeasibleSet hp.1.le hp.2.1.le (by norm_num [P0])
      (by positivity) T h1 h2

end NonVacuityWitness

end Papers.arxiv_2505_12403
