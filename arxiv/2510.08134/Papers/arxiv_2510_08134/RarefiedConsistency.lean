module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.RarefiedScheme

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rarefied Regime ($\varepsilon = 1$) Order Split and Full-Jacobian Restoration (`arXiv:2510.08134`)

Formalization of the second part of the Section 4.1 rarefied-regime ($\varepsilon = 1$) consistency
analysis of `manuscript.tex` from S. Sahu, E. Macca, and R. Samala,
*Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term*
(`arXiv:2510.08134`), under standard Lean axioms: second-order ($\mathcal{O}(\Delta x^3)$ step)
consistency in $u$ vs sharp first-order ($\mathcal{O}(\Delta x^2)$ step, failing
$\mathcal{O}(\Delta x^3)$) accuracy in $v$ for the componentwise diagonal-Jacobian corrector
`IsPaperRarefiedDiagCorrector`, full second-order restoration in both components for the
matrix-Jacobian CS-EBT2 corrector `IsCsEbt2SystemCorrector` (`fullRarefiedVNext`), and concrete
realization on `jinXinExpMode` with `minmodGridSlope`.

## Main declarations

- **Order split of the diagonal-Jacobian corrector**:
  `paperRarefiedDiag_u_consistent_isBigO`, `paperRarefiedDiag_u_truncationError_isBigO`,
  `paperRarefiedDiag_v_leadingError_isBigO`, `paperRarefiedDiag_v_stepError_isBigO`,
  `paperRarefiedDiag_v_truncationError_isBigO`, `not_paperRarefiedDiag_v_secondOrder`.
- **Full-Jacobian CS-EBT2 corrector & second-order restoration**: `jinXinSourceJac`,
  `hasFDerivAt_jinXinRelaxSource`, `fullRarefiedVNext`,
  `fullRarefiedVNext_sub_paperRarefiedDiagVNext`, `isCsEbt2SystemCorrector_iff_fullRarefied`,
  `fullRarefiedVNext_expansion_isBigO`, `fullRarefied_both_consistent_isBigO`.
- **Intended-domain realization on `jinXinExpMode` with `minmodGridSlope`**:
  `paperRarefiedDiag_jinXinExpMode_orderSplit`, `fullRarefied_jinXinExpMode_secondOrder`.

## Source correspondence

- `manuscript.tex`:
  - Section 4.1 (`\eqref{CENE1}` vs diagonal-Jacobian corrector):
    `paperRarefiedDiag_u_consistent_isBigO`, `paperRarefiedDiag_u_truncationError_isBigO`,
    `paperRarefiedDiag_v_leadingError_isBigO`, `paperRarefiedDiag_v_stepError_isBigO`,
    `paperRarefiedDiag_v_truncationError_isBigO`, `not_paperRarefiedDiag_v_secondOrder`,
    `paperRarefiedDiag_jinXinExpMode_orderSplit`.
  - Section 3 (`\label{CSEBT2:scheme}`) & Section 4.1 (full matrix source Jacobian $J_g$):
    `jinXinSourceJac`, `hasFDerivAt_jinXinRelaxSource`, `fullRarefiedVNext`,
    `isCsEbt2SystemCorrector_iff_fullRarefied`, `fullRarefied_both_consistent_isBigO`,
    `fullRarefied_jinXinExpMode_secondOrder`.
-/

public section

namespace Papers.arxiv_2510_08134

noncomputable section

open Filter Set Matrix NumericalAnalysis.FiniteVolume
open scoped Asymptotics Topology

/-! ### 1. Order Split of the Componentwise Diagonal-Jacobian Corrector -/

section PaperDiagOrderSplit

/-- Second-order ($\mathcal{O}(\Delta x^3)$ step) consistency in $u$ for
`IsPaperRarefiedDiagCorrector` on any $C^3$ rarefied Jin–Xin solution. -/
theorem paperRarefiedDiag_u_consistent_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ)
    {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      rarefiedUNext dt dx (U (t, xL) 0) (U (t, xR) 0) (uPrime dx xL) (uPrime dx xR)
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
      U (t + lam * dx, x) 0) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 0) :=
    (contDiff_pi.mp hU 0).comp (contDiff_const.prodMk contDiff_id)
  have hv_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 1) :=
    (contDiff_pi.mp hU 1).comp (contDiff_const.prodMk contDiff_id)
  exact ((rarefiedUNext_expansion_isBigO a lam hu_x hv_x hAu hAv hp_u hm_u hp_v hm_v).sub
    (rarefied_exact_u_expansion_isBigO a lam hU hsol t x)).congr_left fun _ ↦ by dsimp only; ring

/-- Second-order ($\mathcal{O}(\Delta x^2)$) local truncation error in $u$ when `lam ≠ 0`. -/
theorem paperRarefiedDiag_u_truncationError_isBigO (a : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U)
    (t x : ℝ) {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      (rarefiedUNext dt dx (U (t, xL) 0) (U (t, xR) 0) (uPrime dx xL) (uPrime dx xR)
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (t + lam * dx, x) 0) / dt) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  refine (Asymptotics.isBigO_const_mul_left_iff hlam).mp ?_
  refine (isBigO_div_dx_of_isBigO (paperRarefiedDiag_u_consistent_isBigO a lam hU hsol t x hAu hAv
    hp_u hm_u hp_v hm_v)).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  dsimp only; field_simp [hlam, hdx.ne']

/-- Exact leading residual $-\frac{1}{2} \lambda^2 \Delta x^2 a v_x + \mathcal{O}(\Delta x^3)$
in $v$ for `paperRarefiedDiagVNext` on any $C^3$ rarefied Jin–Xin solution. -/
theorem paperRarefiedDiag_v_leadingError_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ)
    {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      (paperRarefiedDiagVNext a dt dx (U (t, xL) 0) (U (t, xR) 0) (U (t, xL) 1) (U (t, xR) 1)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (U (t, xL) 0) (vPrime dx xL))
        (rarefiedUPred dt dx (U (t, xR) 0) (vPrime dx xR))
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (t + lam * dx, x) 1) -
      (-(lam ^ 2 * dx ^ 2 / 2) * a * deriv (fun y ↦ U (t, y) 1) x))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 0) :=
    (contDiff_pi.mp hU 0).comp (contDiff_const.prodMk contDiff_id)
  have hv_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 1) :=
    (contDiff_pi.mp hU 1).comp (contDiff_const.prodMk contDiff_id)
  exact ((paperRarefiedDiagVNext_expansion_isBigO a lam hu_x hv_x hAu hAv hp_u hm_u hp_v hm_v).sub
    (rarefied_exact_v_expansion_isBigO a lam hU hsol t x)).congr_left fun _ ↦ by dsimp only; ring

/-- First-order ($\mathcal{O}(\Delta x^2)$ step) consistency of `paperRarefiedDiagVNext` in $v$. -/
theorem paperRarefiedDiag_v_stepError_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ)
    {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      paperRarefiedDiagVNext a dt dx (U (t, xL) 0) (U (t, xR) 0) (U (t, xL) 1) (U (t, xR) 1)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (U (t, xL) 0) (vPrime dx xL))
        (rarefiedUPred dt dx (U (t, xR) 0) (vPrime dx xR))
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
      U (t + lam * dx, x) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hlead := (paperRarefiedDiag_v_leadingError_isBigO a lam hU hsol t x hAu hAv
    hp_u hm_u hp_v hm_v).trans (isBigO_dx_pow_of_le (by decide : 2 ≤ 3))
  have hquad := (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 2) (𝓝[>] 0)).const_mul_left
    (-(lam ^ 2 / 2) * a * deriv (fun y ↦ U (t, y) 1) x)
  exact (hlead.add hquad).congr_left fun _ ↦ by dsimp only; ring

/-- First-order ($\mathcal{O}(\Delta x)$) local truncation error in $v$ when `lam ≠ 0`. -/
theorem paperRarefiedDiag_v_truncationError_isBigO (a : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U)
    (t x : ℝ) {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      (paperRarefiedDiagVNext a dt dx (U (t, xL) 0) (U (t, xR) 0) (U (t, xL) 1) (U (t, xR) 1)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (U (t, xL) 0) (vPrime dx xL))
        (rarefiedUPred dt dx (U (t, xR) 0) (vPrime dx xR))
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (t + lam * dx, x) 1) / dt) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) := by
  refine (Asymptotics.isBigO_const_mul_left_iff hlam).mp ?_
  refine (isBigO_div_dx_of_isBigO (paperRarefiedDiag_v_stepError_isBigO a lam hU hsol t x hAu hAv
    hp_u hm_u hp_v hm_v)).congr' ?_ (Filter.Eventually.of_forall fun dx ↦ pow_one dx)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  dsimp only; field_simp [hlam, hdx.ne']

/-- Sharpness of first-order accuracy: when `a ≠ 0`, `lam ≠ 0`, and `v_x(t, x) ≠ 0`,
`paperRarefiedDiagVNext` fails $\mathcal{O}(\Delta x^3)$ step consistency. -/
theorem not_paperRarefiedDiag_v_secondOrder {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0)
    {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U)
    {t x : ℝ} (hvx : deriv (fun y ↦ U (t, y) 1) x ≠ 0)
    {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    ¬ ((fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      paperRarefiedDiagVNext a dt dx (U (t, xL) 0) (U (t, xR) 0) (U (t, xL) 1) (U (t, xR) 1)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (U (t, xL) 0) (vPrime dx xL))
        (rarefiedUPred dt dx (U (t, xR) 0) (vPrime dx xR))
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
      U (t + lam * dx, x) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) := by
  intro h3
  have hlead := paperRarefiedDiag_v_leadingError_isBigO a lam hU hsol t x hAu hAv
    hp_u hm_u hp_v hm_v
  have hquad : (fun dx : ℝ ↦ (lam ^ 2 / 2 * a * deriv (fun y ↦ U (t, y) 1) x) * dx ^ 2)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    (hlead.sub h3).congr_left fun _ ↦ by dsimp only; ring
  have hconst : (fun _ : ℝ ↦ lam ^ 2 / 2 * a * deriv (fun y ↦ U (t, y) 1) x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) := by
    refine (isBigO_div_dx_of_isBigO (isBigO_div_dx_of_isBigO hquad)).congr' ?_
      (Filter.Eventually.of_forall fun dx ↦ pow_one dx)
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hlam) two_ne_zero) ha) hvx
    (tendsto_nhds_unique tendsto_const_nhds
      (hconst.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)))

end PaperDiagOrderSplit

/-! ### 2. Full-Jacobian System CS-EBT2 Corrector Restores Second Order in Both Components -/

section FullSystemCorrector

/-- Source Jacobian matrix $\begin{pmatrix} 0 & 0 \\ a & -1 \end{pmatrix}$ of
`jinXinRelaxSource a`. -/
def jinXinSourceJac (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![a, -1]]

theorem jinXinSourceJac_def (a : ℝ) : jinXinSourceJac a = Matrix.of ![![0, 0], ![a, -1]] := by rfl

@[simp, grind =] theorem jinXinSourceJac_apply (a : ℝ) (i j : Fin 2) :
    jinXinSourceJac a i j = ![![0, 0], ![a, -1]] i j := by rfl

/-- Exact Fréchet derivative of `jinXinRelaxSource a` at any state `U : Fin 2 → ℝ`. -/
theorem hasFDerivAt_jinXinRelaxSource (a : ℝ) (U : Fin 2 → ℝ) :
    HasFDerivAt (jinXinRelaxSource a)
      (Matrix.toLin' (jinXinSourceJac a)).toContinuousLinearMap U := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hpi : HasFDerivAt (jinXinRelaxSource a)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => 0
        | 1 => -(p1 - a • p0)) U := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, jinXinRelaxSource_zero]; exact hasFDerivAt_const (0 : ℝ) U
    · simp only [Fin.mk_one, jinXinRelaxSource_one]
      exact (p1.hasFDerivAt.sub (p0.hasFDerivAt.const_mul a)).neg
  have heq : (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
      | 0 => 0
      | 1 => -(p1 - a • p0)) = (Matrix.toLin' (jinXinSourceJac a)).toContinuousLinearMap := by
    ext v i
    fin_cases i <;>
      simp [jinXinSourceJac_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1]
    ring
  exact heq ▸ hpi

/-- Explicit solved second-component staggered corrector update for the full matrix-Jacobian
CS-EBT2 system scheme at $\varepsilon = 1$. -/
def fullRarefiedVNext
    (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR : ℝ) : ℝ :=
  let uNext := rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR
  ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
    (dt + dt ^ 2 / 2) * (a * uNext) -
    (dt ^ 2 / 2) * ((uR - uL) / dx - a * ((vR - vL) / dx))) / (1 + dt + dt ^ 2 / 2)

section
variable (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR : ℝ)
theorem fullRarefiedVNext_def :
    fullRarefiedVNext a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR =
      let uNext := rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR
      ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
        (dt + dt ^ 2 / 2) * (a * uNext) -
        (dt ^ 2 / 2) * ((uR - uL) / dx - a * ((vR - vL) / dx))) /
        (1 + dt + dt ^ 2 / 2) := by rfl
@[simp, grind =] theorem fullRarefiedVNext_zero_dt :
    fullRarefiedVNext a 0 dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR =
      (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') := by simp [fullRarefiedVNext_def]

/-- Off-diagonal Jacobian correction distinguishing `fullRarefiedVNext` from
`paperRarefiedDiagVNext`. -/
theorem fullRarefiedVNext_sub_paperRarefiedDiagVNext :
    fullRarefiedVNext a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR -
      paperRarefiedDiagVNext a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR =
      ((dt ^ 2 / 2) * a * ((vR - vL) / dx)) / (1 + dt + dt ^ 2 / 2) := by
  rw [fullRarefiedVNext_def, paperRarefiedDiagVNext_def, ← sub_div]; congr 1; ring
end

/-- Unconditional equivalence between `IsCsEbt2SystemCorrector` with `jinXinSourceJac a` at
$\varepsilon = 1$ and `(rarefiedUNext, fullRarefiedVNext)`. -/
theorem isCsEbt2SystemCorrector_iff_fullRarefied
    (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR uNext vNext : ℝ) :
    IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a) (fun _ ↦ jinXinSourceJac a) 1 dt dx
      ![uL, vL] ![uR, vR] ![uL', vL'] ![uR', vR'] ![uPredL, vPredL] ![uPredR, vPredR]
      ![uNext, vNext] ↔
    uNext = rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR ∧
      vNext = fullRarefiedVNext a dt dx uL uR vL vR uL' uR' vL' vR'
        uPredL uPredR vPredL vPredR := by
  have hden : 1 + dt + dt ^ 2 / 2 ≠ 0 := (one_add_dt_add_half_sq_pos dt).ne'
  rw [isCsEbt2SystemCorrector_iff, rarefiedUNext_def, fullRarefiedVNext_def, rarefiedUNext_def]
  have hvec : ∀ (x y : Fin 2 → ℝ), x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := fun x y ↦
    ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hvec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, csEbt2SystemSourceApprox_apply, jinXinRelaxSource_zero,
    jinXinRelaxSource_one, jinXinFlux_zero, jinXinFlux_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.add_apply, jinXinSourceJac_apply, inv_one, one_mul, mul_zero,
    add_zero, zero_mul, sub_zero]
  refine and_congr_right fun hu ↦ ?_; rw [← hu, eq_div_iff hden]
  simp only [div_eq_mul_inv]; constructor <;> intro hv <;> linarith

private lemma fullRarefied_offDiag_diff_isBigO (a lam : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (x : ℝ) :
    (fun dx : ℝ ↦ (((lam * dx) ^ 2 / 2) * a * ((v (x + dx / 2) - v (x - dx / 2)) / dx)) /
      (1 + lam * dx + (lam * dx) ^ 2 / 2) - (lam ^ 2 * dx ^ 2 / 2) * a * deriv v x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hcd := ((isBigO_mul_dx_of_isBigO (isBigO_mul_dx_of_isBigO
    (central_diff_half_isBigO hv x))).const_mul_left (a * lam ^ 2 / 2)).trans
    (isBigO_dx_pow_of_le (by decide : 3 ≤ 4))
  have hrem := ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
    (-(a * lam ^ 3 / 2 * deriv v x))).add
    ((isBigO_dx_pow_of_le (by decide : 3 ≤ 4)).const_mul_left (-(a * lam ^ 4 / 4 * deriv v x)))
  refine ((isBigO_inv_rarefied_denom lam).mul (hcd.add hrem)).congr' ?_
    (Filter.Eventually.of_forall fun dx ↦ one_mul (dx ^ 3))
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hden : 1 + lam * dx + (lam * dx) ^ 2 / 2 ≠ 0 := (one_add_dt_add_half_sq_pos (lam * dx)).ne'
  rw [inv_mul_eq_div, div_eq_iff hden]
  conv_rhs => rw [sub_mul, div_mul_cancel₀ _ hden]
  field_simp [hdx.ne']; ring

/-- Third-order spatial-temporal Taylor expansion of `fullRarefiedVNext` as `dx → 0⁺`
(`dt = lam * dx`), matching the exact Cauchy–Kowalevski coefficient $-a v_x$ at $\Delta x^2$. -/
theorem fullRarefiedVNext_expansion_isBigO (a lam : ℝ) {u v Au Av : ℝ → ℝ}
    {uPrime vPrime : ℝ → ℝ → ℝ} {x : ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx - (deriv u (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx - (deriv u (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx - (deriv v (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx - (deriv v (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      fullRarefiedVNext a dt dx (u xL) (u xR) (v xL) (v xR)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (u xL) (vPrime dx xL)) (rarefiedUPred dt dx (u xR) (vPrime dx xR))
        (rarefiedVPred a dt dx (u xL) (v xL) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (u xR) (v xR) (uPrime dx xR) (vPrime dx xR)) -
      (v x + lam * dx * (a * u x - v x - deriv u x) +
        (lam ^ 2 * dx ^ 2 / 2) * (iteratedDeriv 2 v x - a * u x + v x + deriv u x -
          a * deriv v x))) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine ((paperRarefiedDiagVNext_expansion_isBigO a lam hu hv hAu hAv hp_u hm_u hp_v hm_v).add
    (fullRarefied_offDiag_diff_isBigO a lam hv x)).congr_left fun dx ↦ ?_
  dsimp only
  linarith [fullRarefiedVNext_sub_paperRarefiedDiagVNext a (lam * dx) dx
    (u (x - dx / 2)) (u (x + dx / 2)) (v (x - dx / 2)) (v (x + dx / 2))
    (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
    (vPrime dx (x - dx / 2)) (vPrime dx (x + dx / 2))
    (rarefiedUPred (lam * dx) dx (u (x - dx / 2)) (vPrime dx (x - dx / 2)))
    (rarefiedUPred (lam * dx) dx (u (x + dx / 2)) (vPrime dx (x + dx / 2)))
    (rarefiedVPred a (lam * dx) dx (u (x - dx / 2)) (v (x - dx / 2))
      (uPrime dx (x - dx / 2)) (vPrime dx (x - dx / 2)))
    (rarefiedVPred a (lam * dx) dx (u (x + dx / 2)) (v (x + dx / 2))
      (uPrime dx (x + dx / 2)) (vPrime dx (x + dx / 2)))]

/-- Second-order ($\mathcal{O}(\Delta x^3)$ step) consistency in BOTH components $(u, v)$ for the
full-Jacobian system CS-EBT2 corrector at $\varepsilon = 1$. -/
theorem fullRarefied_both_consistent_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ)
    {Au Av : ℝ → ℝ} {uPrime vPrime : ℝ → ℝ → ℝ}
    (hAu : DifferentiableAt ℝ Au x) (hAv : DifferentiableAt ℝ Av x)
    (hp_u : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x + dx / 2) + Au (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_u : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 0) (x - dx / 2) + Au (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ U (t, y) 1) (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      rarefiedUNext dt dx (U (t, xL) 0) (U (t, xR) 0) (uPrime dx xL) (uPrime dx xR)
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
      U (t + lam * dx, x) 0) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) ∧
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      fullRarefiedVNext a dt dx (U (t, xL) 0) (U (t, xR) 0) (U (t, xL) 1) (U (t, xR) 1)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (U (t, xL) 0) (vPrime dx xL))
        (rarefiedUPred dt dx (U (t, xR) 0) (vPrime dx xR))
        (rarefiedVPred a dt dx (U (t, xL) 0) (U (t, xL) 1) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (U (t, xR) 0) (U (t, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
      U (t + lam * dx, x) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine ⟨paperRarefiedDiag_u_consistent_isBigO a lam hU hsol t x hAu hAv hp_u hm_u hp_v hm_v, ?_⟩
  have hv_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 1) :=
    (contDiff_pi.mp hU 1).comp (contDiff_const.prodMk contDiff_id)
  refine ((paperRarefiedDiag_v_leadingError_isBigO a lam hU hsol t x hAu hAv hp_u hm_u hp_v
    hm_v).add (fullRarefied_offDiag_diff_isBigO a lam hv_x x)).congr_left fun dx ↦ ?_
  dsimp only
  linarith [fullRarefiedVNext_sub_paperRarefiedDiagVNext a (lam * dx) dx
    (U (t, x - dx / 2) 0) (U (t, x + dx / 2) 0) (U (t, x - dx / 2) 1) (U (t, x + dx / 2) 1)
    (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
    (vPrime dx (x - dx / 2)) (vPrime dx (x + dx / 2))
    (rarefiedUPred (lam * dx) dx (U (t, x - dx / 2) 0) (vPrime dx (x - dx / 2)))
    (rarefiedUPred (lam * dx) dx (U (t, x + dx / 2) 0) (vPrime dx (x + dx / 2)))
    (rarefiedVPred a (lam * dx) dx (U (t, x - dx / 2) 0) (U (t, x - dx / 2) 1)
      (uPrime dx (x - dx / 2)) (vPrime dx (x - dx / 2)))
    (rarefiedVPred a (lam * dx) dx (U (t, x + dx / 2) 0) (U (t, x + dx / 2) 1)
      (uPrime dx (x + dx / 2)) (vPrime dx (x + dx / 2)))]

end FullSystemCorrector

/-! ### 3. Intended-Domain Realization on `jinXinExpMode` with `minmodGridSlope` -/

section ExpModeRealization

private lemma jinXinExpMode_minmod_setup {a : ℝ} (ha : |a| < 1) :
    let γ : ℝ := (a + 1) / 2; let U : ℝ × ℝ → Fin 2 → ℝ := jinXinExpMode a 1 γ
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 0) dx y
    let vPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 1) dx y
    ContDiff ℝ 3 U ∧ IsJinXinSolution a 1 univ univ U ∧ deriv (fun y ↦ U (0, y) 1) 0 ≠ 0 ∧
      (∃ Au : ℝ → ℝ, DifferentiableAt ℝ Au 0 ∧
        (fun dx ↦ uPrime dx (0 + dx / 2) / dx -
          (deriv (fun y ↦ U (0, y) 0) (0 + dx / 2) + Au (0 + dx / 2) * dx))
          =O[𝓝[>] 0] (fun dx ↦ dx ^ 2) ∧
        (fun dx ↦ uPrime dx (0 - dx / 2) / dx -
          (deriv (fun y ↦ U (0, y) 0) (0 - dx / 2) + Au (0 - dx / 2) * dx))
          =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) ∧
      (∃ Av : ℝ → ℝ, DifferentiableAt ℝ Av 0 ∧
        (fun dx ↦ vPrime dx (0 + dx / 2) / dx -
          (deriv (fun y ↦ U (0, y) 1) (0 + dx / 2) + Av (0 + dx / 2) * dx))
          =O[𝓝[>] 0] (fun dx ↦ dx ^ 2) ∧
        (fun dx ↦ vPrime dx (0 - dx / 2) / dx -
          (deriv (fun y ↦ U (0, y) 1) (0 - dx / 2) + Av (0 - dx / 2) * dx))
          =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) := by
  intro γ U uPrime vPrime; have ha' := abs_lt.mp ha
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_sq : γ ^ 2 ≠ 1 := by dsimp [γ]; nlinarith
  have hβ_neg : (γ - a) / (1 * (γ ^ 2 - 1)) < 0 :=
    div_neg_of_pos_of_neg (by dsimp [γ]; linarith) (by dsimp [γ]; nlinarith)
  have hU : ContDiff ℝ 3 U := (contDiff_jinXinExpMode a 1 γ).of_le le_top
  have hu_x : ContDiff ℝ 3 (fun z ↦ U (0, z) 0) :=
    (contDiff_pi.mp hU 0).comp (contDiff_const.prodMk contDiff_id)
  have hv_x : ContDiff ℝ 3 (fun z ↦ U (0, z) 1) :=
    (contDiff_pi.mp hU 1).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hux, huxx, hvx, hvxx⟩ := jinXinExpMode_spatial_derivs a γ
  have hux_ne : deriv (fun z ↦ U (0, z) 0) 0 ≠ 0 := by rw [hux]; exact hβ_neg.ne
  have huxx_ne : iteratedDeriv 2 (fun z ↦ U (0, z) 0) 0 ≠ 0 := by
    rw [huxx]; exact pow_ne_zero 2 hβ_neg.ne
  have hvx_ne : deriv (fun z ↦ U (0, z) 1) 0 ≠ 0 := by
    rw [hvx]; exact mul_ne_zero hγ_pos.ne' hβ_neg.ne
  have hvxx_ne : iteratedDeriv 2 (fun z ↦ U (0, z) 1) 0 ≠ 0 := by
    rw [hvxx]; exact mul_ne_zero hγ_pos.ne' (pow_ne_zero 2 hβ_neg.ne)
  exact ⟨hU, isJinXinSolution_jinXinExpMode one_ne_zero hγ_sq, hvx_ne,
    exists_minmodGridSlope_smooth_expansion hu_x hux_ne huxx_ne,
    exists_minmodGridSlope_smooth_expansion hv_x hvx_ne hvxx_ne⟩

/-- Concrete realization of the rarefied order split on `jinXinExpMode a 1 ((a + 1) / 2)` at
`(0, 0)` with `minmodGridSlope` for every $|a| < 1$, $a \neq 0$, and $\lambda \neq 0$:
`rarefiedUNext` achieves $\mathcal{O}(\Delta x^3)$ step accuracy while `paperRarefiedDiagVNext`
is $\mathcal{O}(\Delta x^2)$ and fails $\mathcal{O}(\Delta x^3)$. -/
theorem paperRarefiedDiag_jinXinExpMode_orderSplit {a lam : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0)
    (hlam : lam ≠ 0) :
    let γ : ℝ := (a + 1) / 2; let U : ℝ × ℝ → Fin 2 → ℝ := jinXinExpMode a 1 γ
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 0) dx y
    let vPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 1) dx y
    IsJinXinSolution a 1 univ univ U ∧
      ((fun dx : ℝ ↦
        let dt := lam * dx; let xL := 0 - dx / 2; let xR := 0 + dx / 2
        rarefiedUNext dt dx (U (0, xL) 0) (U (0, xR) 0) (uPrime dx xL) (uPrime dx xR)
          (rarefiedVPred a dt dx (U (0, xL) 0) (U (0, xL) 1) (uPrime dx xL) (vPrime dx xL))
          (rarefiedVPred a dt dx (U (0, xR) 0) (U (0, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (0 + lam * dx, 0) 0) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) ∧
      ((fun dx : ℝ ↦
        let dt := lam * dx; let xL := 0 - dx / 2; let xR := 0 + dx / 2
        paperRarefiedDiagVNext a dt dx (U (0, xL) 0) (U (0, xR) 0) (U (0, xL) 1) (U (0, xR) 1)
          (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
          (rarefiedUPred dt dx (U (0, xL) 0) (vPrime dx xL))
          (rarefiedUPred dt dx (U (0, xR) 0) (vPrime dx xR))
          (rarefiedVPred a dt dx (U (0, xL) 0) (U (0, xL) 1) (uPrime dx xL) (vPrime dx xL))
          (rarefiedVPred a dt dx (U (0, xR) 0) (U (0, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (0 + lam * dx, 0) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2)) ∧
      ¬ ((fun dx : ℝ ↦
        let dt := lam * dx; let xL := 0 - dx / 2; let xR := 0 + dx / 2
        paperRarefiedDiagVNext a dt dx (U (0, xL) 0) (U (0, xR) 0) (U (0, xL) 1) (U (0, xR) 1)
          (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
          (rarefiedUPred dt dx (U (0, xL) 0) (vPrime dx xL))
          (rarefiedUPred dt dx (U (0, xR) 0) (vPrime dx xR))
          (rarefiedVPred a dt dx (U (0, xL) 0) (U (0, xL) 1) (uPrime dx xL) (vPrime dx xL))
          (rarefiedVPred a dt dx (U (0, xR) 0) (U (0, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (0 + lam * dx, 0) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) := by
  intro γ U uPrime vPrime
  obtain ⟨hU, hsol, hvx, ⟨Au, hAu, hp_u, hm_u⟩, ⟨Av, hAv, hp_v, hm_v⟩⟩ :=
    jinXinExpMode_minmod_setup ha
  exact ⟨hsol,
    paperRarefiedDiag_u_consistent_isBigO a lam hU hsol 0 0 hAu hAv hp_u hm_u hp_v hm_v,
    paperRarefiedDiag_v_stepError_isBigO a lam hU hsol 0 0 hAu hAv hp_u hm_u hp_v hm_v,
    not_paperRarefiedDiag_v_secondOrder ha0 hlam hU hsol hvx hAu hAv hp_u hm_u hp_v hm_v⟩

/-- Concrete realization of full second-order ($\mathcal{O}(\Delta x^3)$ step) consistency in both
components for the matrix-Jacobian CS-EBT2 corrector on `jinXinExpMode a 1 ((a + 1) / 2)` at
`(0, 0)` with `minmodGridSlope` for every $|a| < 1$. -/
theorem fullRarefied_jinXinExpMode_secondOrder {a : ℝ} (ha : |a| < 1) (lam : ℝ) :
    let γ : ℝ := (a + 1) / 2; let U : ℝ × ℝ → Fin 2 → ℝ := jinXinExpMode a 1 γ
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 0) dx y
    let vPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ U (0, z) 1) dx y
    IsJinXinSolution a 1 univ univ U ∧
      ((fun dx : ℝ ↦
        let dt := lam * dx; let xL := 0 - dx / 2; let xR := 0 + dx / 2
        rarefiedUNext dt dx (U (0, xL) 0) (U (0, xR) 0) (uPrime dx xL) (uPrime dx xR)
          (rarefiedVPred a dt dx (U (0, xL) 0) (U (0, xL) 1) (uPrime dx xL) (vPrime dx xL))
          (rarefiedVPred a dt dx (U (0, xR) 0) (U (0, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (0 + lam * dx, 0) 0) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) ∧
      ((fun dx : ℝ ↦
        let dt := lam * dx; let xL := 0 - dx / 2; let xR := 0 + dx / 2
        fullRarefiedVNext a dt dx (U (0, xL) 0) (U (0, xR) 0) (U (0, xL) 1) (U (0, xR) 1)
          (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
          (rarefiedUPred dt dx (U (0, xL) 0) (vPrime dx xL))
          (rarefiedUPred dt dx (U (0, xR) 0) (vPrime dx xR))
          (rarefiedVPred a dt dx (U (0, xL) 0) (U (0, xL) 1) (uPrime dx xL) (vPrime dx xL))
          (rarefiedVPred a dt dx (U (0, xR) 0) (U (0, xR) 1) (uPrime dx xR) (vPrime dx xR)) -
        U (0 + lam * dx, 0) 1) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) := by
  intro γ U uPrime vPrime
  obtain ⟨hU, hsol, _, ⟨Au, hAu, hp_u, hm_u⟩, ⟨Av, hAv, hp_v, hm_v⟩⟩ :=
    jinXinExpMode_minmod_setup ha
  exact ⟨hsol, fullRarefied_both_consistent_isBigO a lam hU hsol 0 0 hAu hAv hp_u hm_u hp_v hm_v⟩

end ExpModeRealization

end

end Papers.arxiv_2510_08134
