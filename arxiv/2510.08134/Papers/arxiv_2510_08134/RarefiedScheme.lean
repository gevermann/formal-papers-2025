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

public import Papers.arxiv_2510_08134.BalanceLaws
public import Papers.arxiv_2510_08134.ConsistencyTaylor
public import Papers.arxiv_2510_08134.CentralScheme

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rarefied Regime ($\varepsilon = 1$) Predictor–Corrector Scheme and Expansions (`arXiv:2510.08134`)

Formalization of the first part of the Section 4.1 rarefied-regime ($\varepsilon = 1$) consistency
analysis of `manuscript.tex` from S. Sahu, E. Macca, and R. Samala,
*Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term*
(`arXiv:2510.08134`), under standard Lean axioms: exact temporal derivatives and Cauchy–Kowalevski
expansion `\eqref{CENE1}`, genuine-carrier refutation of the prose sign slip for $u_{tt}$,
the rarefied predictor step and its bridge to `IsCsEbt2SystemPredictor`, and the componentwise
diagonal-Jacobian corrector (`IsPaperRarefiedDiagCorrector`) with its third-order spatial-temporal
Taylor expansions.

## Main declarations

- **Exact temporal derivatives, `\eqref{CENE1}` expansion & prose erratum**:
  `jinXinExpMode_spatial_derivs`, `rarefied_jinXin_time_deriv_u`,
  `rarefied_jinXin_time_deriv_v`, `rarefied_jinXin_second_time_deriv_u`,
  `rarefied_jinXin_second_time_deriv_v`, `rarefied_exact_u_expansion_isBigO`,
  `rarefied_exact_v_expansion_isBigO`, `paperWrongRarefiedUtt`,
  `rarefied_jinXin_second_time_deriv_u_sub_paperWrong`, `not_paperWrongRarefiedUtt_jinXinExpMode`.
- **Rarefied predictor step & bridge to `IsCsEbt2SystemPredictor`**:
  `IsRarefiedPredictor`, `isRarefiedPredictor_iff_csEbt2`, `rarefiedUPred`, `rarefiedVPred`,
  `isRarefiedPredictor_iff_eq`.
- **Componentwise diagonal-Jacobian corrector & Taylor expansions**:
  `IsPaperRarefiedDiagCorrector`, `one_add_dt_add_half_sq_pos`, `rarefiedUNext`,
  `paperRarefiedDiagVNext`, `isPaperRarefiedDiagCorrector_iff_eq`, `isBigO_dx_pow_of_le`,
  `isBigO_inv_rarefied_denom`, `rarefiedUNext_expansion_isBigO`,
  `paperRarefiedDiagVNext_expansion_isBigO`.

## Source correspondence

- `manuscript.tex`:
  - Section 4.1 (`\eqref{CENE1}`): `rarefied_jinXin_time_deriv_u`,
    `rarefied_jinXin_time_deriv_v`, `rarefied_jinXin_second_time_deriv_u`,
    `rarefied_jinXin_second_time_deriv_v`, `rarefied_exact_u_expansion_isBigO`,
    `rarefied_exact_v_expansion_isBigO`, `not_paperWrongRarefiedUtt_jinXinExpMode`.
  - Section 4.1 (rarefied predictor): `IsRarefiedPredictor`, `isRarefiedPredictor_iff_csEbt2`,
    `rarefiedUPred`, `rarefiedVPred`, `isRarefiedPredictor_iff_eq`.
  - Section 4.1 (componentwise diagonal-Jacobian corrector): `IsPaperRarefiedDiagCorrector`,
    `rarefiedUNext`, `paperRarefiedDiagVNext`, `isPaperRarefiedDiagCorrector_iff_eq`,
    `rarefiedUNext_expansion_isBigO`, `paperRarefiedDiagVNext_expansion_isBigO`.
-/

public section

namespace Papers.arxiv_2510_08134

noncomputable section

open Filter Set Matrix NumericalAnalysis.FiniteVolume
open scoped Asymptotics Topology

private lemma hasDerivAt_slice_fst {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w) (τ y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (s, y)) (fderiv ℝ w (τ, y) (1, 0)) τ :=
  ((hw.differentiable (by norm_num)) (τ, y)).hasFDerivAt.comp_hasDerivAt τ
    (HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ y))

private lemma hasDerivAt_slice_snd {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w) (τ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ w (τ, z)) (fderiv ℝ w (τ, y) (0, 1)) y :=
  ((hw.differentiable (by norm_num)) (τ, y)).hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y τ) (hasDerivAt_id y))

private lemma hasDerivAt_time_deriv_space {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w) (t x : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun y ↦ w (τ, y)) x)
      (deriv (fun y ↦ deriv (fun τ ↦ w (τ, y)) t) x) t := by
  set D2 := fderiv ℝ (fderiv ℝ w) (t, x)
  have hD2 : HasFDerivAt (fderiv ℝ w) D2 (t, x) :=
    ((hw.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) (t, x)).hasFDerivAt
  have ht_fd : HasDerivAt (fun τ ↦ fderiv ℝ w (τ, x) (0, 1)) (D2 (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hD2.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)))
  have hx_fd : HasDerivAt (fun y ↦ fderiv ℝ w (t, y) (1, 0)) (D2 (0, 1) (1, 0)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x
      (hD2.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x)))
  have h_eq_t : (fun τ ↦ deriv (fun y ↦ w (τ, y)) x) = fun τ ↦ fderiv ℝ w (τ, x) (0, 1) :=
    funext fun τ ↦ (hasDerivAt_slice_snd hw τ x).deriv
  have h_eq_x : (fun y ↦ deriv (fun τ ↦ w (τ, y)) t) = fun y ↦ fderiv ℝ w (t, y) (1, 0) :=
    funext fun y ↦ (hasDerivAt_slice_fst hw t y).deriv
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    (hw.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  rw [h_eq_t, h_eq_x, hx_fd.deriv, ← hsymm]; exact ht_fd

/-- Spatial first and second derivatives of `jinXinExpMode a 1 γ` at `(0, 0)`. -/
theorem jinXinExpMode_spatial_derivs (a γ : ℝ) :
    let β : ℝ := (γ - a) / (1 * (γ ^ 2 - 1)); let U := jinXinExpMode a 1 γ
    deriv (fun y ↦ U (0, y) 0) 0 = β ∧ iteratedDeriv 2 (fun y ↦ U (0, y) 0) 0 = β ^ 2 ∧
      deriv (fun y ↦ U (0, y) 1) 0 = γ * β ∧
      iteratedDeriv 2 (fun y ↦ U (0, y) 1) 0 = γ * β ^ 2 := by
  intro β U
  have hu_eq : (fun y : ℝ ↦ U (0, y) 0) = fun y ↦ Real.exp (β * y) := by ext y; simp [U, β]
  have hv_eq : (fun y : ℝ ↦ U (0, y) 1) = fun y ↦ γ * Real.exp (β * y) := by ext y; simp [U, β]
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (β * z)) (β * Real.exp (β * y)) y := fun y ↦ by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul β).exp
  have hdu : deriv (fun z ↦ Real.exp (β * z)) = fun y ↦ β * Real.exp (β * y) :=
    funext fun y ↦ (hd1 y).deriv
  have hdv : deriv (fun z ↦ γ * Real.exp (β * z)) = fun y ↦ γ * (β * Real.exp (β * y)) :=
    funext fun y ↦ ((hd1 y).const_mul γ).deriv
  rw [hu_eq, hv_eq]; refine ⟨by rw [hdu]; simp, ?_, by rw [hdv]; simp, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdu, ((hd1 0).const_mul β).deriv]; simp [sq]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdv, (((hd1 0).const_mul β).const_mul γ).deriv]
    simp [sq]

/-! ### 1. Exact Rarefied Temporal Derivatives, Cauchy–Kowalevski Expansion, and Prose Erratum -/

section ExactExpansion

/-- Exact first time derivative $u_t = -v_x$ for a rarefied ($\varepsilon = 1$) Jin–Xin solution. -/
theorem rarefied_jinXin_time_deriv_u {a : ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    deriv (fun τ ↦ U (τ, x) 0) t = -deriv (fun y ↦ U (t, y) 1) x := by
  linarith [((isJinXinSolution_iff_pde.mp hsol).1 t (mem_univ t) x (mem_univ x)).2.2]

/-- Exact first time derivative $v_t = a u - v - u_x$ for a rarefied ($\varepsilon = 1$) Jin–Xin
solution. -/
theorem rarefied_jinXin_time_deriv_v {a : ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    deriv (fun τ ↦ U (τ, x) 1) t =
      a * U (t, x) 0 - U (t, x) 1 - deriv (fun y ↦ U (t, y) 0) x := by
  have h1 := ((isJinXinSolution_iff_pde.mp hsol).2 t (mem_univ t) x (mem_univ x)).2.2
  rw [div_one] at h1; linarith

/-- Exact second time derivative $u_{tt} = u_{xx} + v_x - a u_x$ for a $C^3$ rarefied
($\varepsilon = 1$) Jin–Xin solution. -/
theorem rarefied_jinXin_second_time_deriv_u {a : ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    iteratedDeriv 2 (fun τ ↦ U (τ, x) 0) t =
      iteratedDeriv 2 (fun y ↦ U (t, y) 0) x + deriv (fun y ↦ U (t, y) 1) x -
        a * deriv (fun y ↦ U (t, y) 0) x := by
  have hu : ContDiff ℝ 3 (fun q ↦ U q 0) := contDiff_pi.mp hU 0
  have hv : ContDiff ℝ 3 (fun q ↦ U q 1) := contDiff_pi.mp hU 1
  have hu_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 0) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hv_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 1) := hv.comp (contDiff_const.prodMk contDiff_id)
  have hux_d : HasDerivAt (deriv (fun z ↦ U (t, z) 0))
      (iteratedDeriv 2 (fun y ↦ U (t, y) 0) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hu_x.deriv' (n := 2)).differentiable (by norm_num) x).hasDerivAt
  have hvt_x : HasDerivAt (fun y ↦ deriv (fun τ ↦ U (τ, y) 1) t)
      (a * deriv (fun y ↦ U (t, y) 0) x - deriv (fun y ↦ U (t, y) 1) x -
        iteratedDeriv 2 (fun y ↦ U (t, y) 0) x) x := by
    rw [show (fun y ↦ deriv (fun τ ↦ U (τ, y) 1) t) = fun y ↦
      a * U (t, y) 0 - U (t, y) 1 - deriv (fun z ↦ U (t, z) 0) y from
      funext fun y ↦ rarefied_jinXin_time_deriv_v hsol t y]
    exact (((hu_x.differentiable (by norm_num) x).hasDerivAt.const_mul a).sub
      ((hv_x.differentiable (by norm_num) x).hasDerivAt)).sub hux_d
  have hmix := (hasDerivAt_time_deriv_space hv t x).neg
  rw [hvt_x.deriv] at hmix
  have hmix' : deriv (fun τ ↦ -deriv (fun y ↦ U (τ, y) 1) x) t = _ := hmix.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun τ ↦ U (τ, x) 0) = fun τ ↦ -deriv (fun y ↦ U (τ, y) 1) x from
      funext fun τ ↦ rarefied_jinXin_time_deriv_u hsol τ x, hmix']; ring

/-- Exact second time derivative $v_{tt} = v_{xx} + u_x - a v_x - a u + v$ for a $C^3$ rarefied
($\varepsilon = 1$) Jin–Xin solution. -/
theorem rarefied_jinXin_second_time_deriv_v {a : ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    iteratedDeriv 2 (fun τ ↦ U (τ, x) 1) t =
      iteratedDeriv 2 (fun y ↦ U (t, y) 1) x + deriv (fun y ↦ U (t, y) 0) x -
        a * deriv (fun y ↦ U (t, y) 1) x - a * U (t, x) 0 + U (t, x) 1 := by
  have hu : ContDiff ℝ 3 (fun q ↦ U q 0) := contDiff_pi.mp hU 0
  have hv : ContDiff ℝ 3 (fun q ↦ U q 1) := contDiff_pi.mp hU 1
  have hu_t : ContDiff ℝ 3 (fun τ ↦ U (τ, x) 0) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hv_t : ContDiff ℝ 3 (fun τ ↦ U (τ, x) 1) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hv_x : ContDiff ℝ 3 (fun y ↦ U (t, y) 1) := hv.comp (contDiff_const.prodMk contDiff_id)
  have hut_x : deriv (fun y ↦ deriv (fun τ ↦ U (τ, y) 0) t) x =
      -iteratedDeriv 2 (fun y ↦ U (t, y) 1) x := by
    rw [show (fun y ↦ deriv (fun τ ↦ U (τ, y) 0) t) = fun y ↦ -deriv (fun z ↦ U (t, z) 1) y from
      funext fun y ↦ rarefied_jinXin_time_deriv_u hsol t y,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hv_x.deriv' (n := 2)).differentiable (by norm_num) x).hasDerivAt.neg).deriv
  have hmix := hasDerivAt_time_deriv_space hu t x; rw [hut_x] at hmix
  have hut : HasDerivAt (fun τ ↦ U (τ, x) 0) (-deriv (fun y ↦ U (t, y) 1) x) t := by
    rw [← rarefied_jinXin_time_deriv_u hsol t x]
    exact (hu_t.differentiable (by norm_num) t).hasDerivAt
  have hvt : HasDerivAt (fun τ ↦ U (τ, x) 1)
      (a * U (t, x) 0 - U (t, x) 1 - deriv (fun y ↦ U (t, y) 0) x) t := by
    rw [← rarefied_jinXin_time_deriv_v hsol t x]
    exact (hv_t.differentiable (by norm_num) t).hasDerivAt
  have hall' : deriv (fun τ ↦ a * U (τ, x) 0 - U (τ, x) 1 - deriv (fun y ↦ U (τ, y) 0) x) t = _ :=
    (((hut.const_mul a).sub hvt).sub hmix).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun τ ↦ U (τ, x) 1) = fun τ ↦
    a * U (τ, x) 0 - U (τ, x) 1 - deriv (fun y ↦ U (τ, y) 0) x from
    funext fun τ ↦ rarefied_jinXin_time_deriv_v hsol τ x, hall']; ring

/-- Third-order Cauchy–Kowalevski temporal Taylor expansion of $u(t + \lambda \Delta x, x)$ as
$\Delta x \to 0^+$ for a $C^3$ rarefied ($\varepsilon = 1$) Jin–Xin solution. -/
theorem rarefied_exact_u_expansion_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    (fun dx : ℝ ↦ U (t + lam * dx, x) 0 -
      (U (t, x) 0 - (lam * dx) * deriv (fun y ↦ U (t, y) 1) x +
        ((lam * dx) ^ 2 / 2) * (iteratedDeriv 2 (fun y ↦ U (t, y) 0) x +
          deriv (fun y ↦ U (t, y) 1) x - a * deriv (fun y ↦ U (t, y) 0) x)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_t : ContDiff ℝ 3 (fun τ ↦ U (τ, x) 0) :=
    (contDiff_pi.mp hU 0).comp (contDiff_id.prodMk contDiff_const)
  refine (taylor_order3_shift_isBigO_nhdsWithin hu_t t lam).congr_left fun dx ↦ ?_
  rw [rarefied_jinXin_time_deriv_u hsol t x, rarefied_jinXin_second_time_deriv_u hU hsol t x]; ring

/-- Third-order Cauchy–Kowalevski temporal Taylor expansion of $v(t + \lambda \Delta x, x)$ as
$\Delta x \to 0^+$ for a $C^3$ rarefied ($\varepsilon = 1$) Jin–Xin solution. -/
theorem rarefied_exact_v_expansion_isBigO (a lam : ℝ) {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    (fun dx : ℝ ↦ U (t + lam * dx, x) 1 -
      (U (t, x) 1 - (lam * dx) *
          (deriv (fun y ↦ U (t, y) 0) x + U (t, x) 1 - a * U (t, x) 0) +
        ((lam * dx) ^ 2 / 2) * (iteratedDeriv 2 (fun y ↦ U (t, y) 1) x +
          deriv (fun y ↦ U (t, y) 0) x - a * deriv (fun y ↦ U (t, y) 1) x -
          a * U (t, x) 0 + U (t, x) 1)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hv_t : ContDiff ℝ 3 (fun τ ↦ U (τ, x) 1) :=
    (contDiff_pi.mp hU 1).comp (contDiff_id.prodMk contDiff_const)
  refine (taylor_order3_shift_isBigO_nhdsWithin hv_t t lam).congr_left fun dx ↦ ?_
  rw [rarefied_jinXin_time_deriv_v hsol t x, rarefied_jinXin_second_time_deriv_v hU hsol t x]; ring

/-- Sign-reversed second time derivative expression $u_{xx} - v_x + a u_x$ from the rarefied
prose summary, reversing the signs of $v_x$ and $a u_x$. -/
def paperWrongRarefiedUtt (a ux vx uxx : ℝ) : ℝ := uxx - vx + a * ux

theorem paperWrongRarefiedUtt_def (a ux vx uxx : ℝ) :
    paperWrongRarefiedUtt a ux vx uxx = uxx - vx + a * ux := by rfl

/-- Exact discrepancy $2 (v_x - a u_x)$ between $u_{tt}$ and `paperWrongRarefiedUtt` on any $C^3$
rarefied Jin–Xin solution. -/
theorem rarefied_jinXin_second_time_deriv_u_sub_paperWrong {a : ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hU : ContDiff ℝ 3 U) (hsol : IsJinXinSolution a 1 univ univ U) (t x : ℝ) :
    iteratedDeriv 2 (fun τ ↦ U (τ, x) 0) t -
      paperWrongRarefiedUtt a (deriv (fun y ↦ U (t, y) 0) x)
        (deriv (fun y ↦ U (t, y) 1) x) (iteratedDeriv 2 (fun y ↦ U (t, y) 0) x) =
      2 * (deriv (fun y ↦ U (t, y) 1) x - a * deriv (fun y ↦ U (t, y) 0) x) := by
  rw [rarefied_jinXin_second_time_deriv_u hU hsol t x, paperWrongRarefiedUtt_def]; ring

/-- Counterexample refuting `paperWrongRarefiedUtt` on the global smooth solution
`jinXinExpMode a 1 ((a + 1) / 2)` for every $|a| < 1$. -/
theorem not_paperWrongRarefiedUtt_jinXinExpMode {a : ℝ} (ha : |a| < 1) :
    let γ : ℝ := (a + 1) / 2; let U : ℝ × ℝ → Fin 2 → ℝ := jinXinExpMode a 1 γ
    ContDiff ℝ 3 U ∧ IsJinXinSolution a 1 univ univ U ∧ 0 < U (0, 0) 0 ∧
      iteratedDeriv 2 (fun τ ↦ U (τ, 0) 0) 0 ≠
        paperWrongRarefiedUtt a (deriv (fun y ↦ U (0, y) 0) 0)
          (deriv (fun y ↦ U (0, y) 1) 0) (iteratedDeriv 2 (fun y ↦ U (0, y) 0) 0) := by
  intro γ U; have ha' := abs_lt.mp ha
  have hγ_sq : γ ^ 2 ≠ 1 := by dsimp [γ]; nlinarith
  have hU : ContDiff ℝ 3 U := (contDiff_jinXinExpMode a 1 γ).of_le le_top
  have hsol : IsJinXinSolution a 1 univ univ U := isJinXinSolution_jinXinExpMode one_ne_zero hγ_sq
  obtain ⟨hux, _, hvx, _⟩ := jinXinExpMode_spatial_derivs a γ
  refine ⟨hU, hsol, by simp [U], fun heq ↦ ?_⟩
  have hdiff := rarefied_jinXin_second_time_deriv_u_sub_paperWrong hU hsol 0 0
  rw [heq, sub_self] at hdiff
  change 0 = 2 * (deriv (fun y ↦ U (0, y) 1) 0 - a * deriv (fun y ↦ U (0, y) 0) 0) at hdiff
  rw [hux, hvx] at hdiff
  have hβ_neg : (γ - a) / (1 * (γ ^ 2 - 1)) < 0 :=
    div_neg_of_pos_of_neg (by dsimp [γ]; linarith) (by dsimp [γ]; nlinarith)
  have hga_pos : 0 < γ - a := by dsimp [γ]; linarith
  nlinarith

end ExactExpansion

/-! ### 2. Rarefied Predictor Step and Bridge to `IsCsEbt2SystemPredictor` -/

section RarefiedPredictor

/-- Rarefied ($\varepsilon = 1$) predictor step for the Jin–Xin system. -/
def IsRarefiedPredictor (a dt dx u v u' v' uPred vPred : ℝ) : Prop :=
  uPred = u - (dt / (2 * dx)) * v' ∧ vPred = v + (dt / 2) * (a * uPred - vPred - u' / dx)

section
variable (a dt dx u v u' v' uPred vPred : ℝ)
theorem isRarefiedPredictor_def :
    IsRarefiedPredictor a dt dx u v u' v' uPred vPred =
      (uPred = u - (dt / (2 * dx)) * v' ∧
        vPred = v + (dt / 2) * (a * uPred - vPred - u' / dx)) := by rfl
@[simp, grind =] theorem isRarefiedPredictor_iff :
    IsRarefiedPredictor a dt dx u v u' v' uPred vPred ↔
      uPred = u - (dt / (2 * dx)) * v' ∧
        vPred = v + (dt / 2) * (a * uPred - vPred - u' / dx) := by rfl
end

/-- Equivalence between `IsCsEbt2SystemPredictor` at $\varepsilon = 1$ on `UC = ![u, v]` and
`IsRarefiedPredictor` with MinMod cell differences. -/
theorem isRarefiedPredictor_iff_csEbt2 (a dt dx : ℝ) (UL UR : Fin 2 → ℝ) (u v uPred vPred : ℝ) :
    IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) 1 dt dx UL ![u, v] UR ![uPred, vPred] ↔
      IsRarefiedPredictor a dt dx u v
        (minmod (UR 0 - u) (u - UL 0)) (minmod (UR 1 - v) (v - UL 1)) uPred vPred := by
  rw [isCsEbt2SystemPredictor_iff, isRarefiedPredictor_iff]; constructor
  · intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, inv_one, one_mul, jinXinRelaxSource_zero, jinXinRelaxSource_one,
      vecMinmod_apply, jinXinFlux_zero, jinXinFlux_one, zero_sub, mul_neg] at h0 h1
    refine ⟨by rw [h0]; simp only [div_eq_mul_inv, mul_inv]; ring, ?_⟩
    simp only [div_eq_mul_inv] at h1 ⊢; linarith
  · rintro ⟨hu, hv⟩; ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, inv_one, one_mul, jinXinRelaxSource_zero, vecMinmod_apply, jinXinFlux_zero,
        Matrix.cons_val_one, zero_sub, mul_neg]
      rw [hu]; simp only [div_eq_mul_inv, mul_inv]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, inv_one, one_mul, jinXinRelaxSource_one, Matrix.cons_val_zero,
        vecMinmod_apply, jinXinFlux_one]
      simp only [div_eq_mul_inv] at hv ⊢; linarith

/-- Explicit solved first component $u_i^{n+1/2} = u_i^n - \frac{\Delta t}{2 \Delta x} v'_i$ of
the rarefied predictor. -/
def rarefiedUPred (dt dx u v' : ℝ) : ℝ := u - (dt / (2 * dx)) * v'

/-- Explicit solved second component of the semi-implicit rarefied predictor. -/
def rarefiedVPred (a dt dx u v u' v' : ℝ) : ℝ :=
  (v + (dt / 2) * (a * rarefiedUPred dt dx u v' - u' / dx)) / (1 + dt / 2)

section
variable (a dt dx u v u' v' : ℝ)
theorem rarefiedUPred_def : rarefiedUPred dt dx u v' = u - (dt / (2 * dx)) * v' := by rfl
theorem rarefiedVPred_def : rarefiedVPred a dt dx u v u' v' =
    (v + (dt / 2) * (a * rarefiedUPred dt dx u v' - u' / dx)) / (1 + dt / 2) := by rfl
@[simp, grind =] theorem rarefiedUPred_zero_dt : rarefiedUPred 0 dx u v' = u := by
  simp [rarefiedUPred_def]
@[simp, grind =] theorem rarefiedUPred_zero_slope : rarefiedUPred dt dx u 0 = u := by
  simp [rarefiedUPred_def]
@[simp, grind =] theorem rarefiedVPred_zero_dt : rarefiedVPred a 0 dx u v u' v' = v := by
  simp [rarefiedVPred_def]
end

/-- Unique solvability and explicit formula for `IsRarefiedPredictor` when `1 + dt / 2 ≠ 0`. -/
theorem isRarefiedPredictor_iff_eq {a dt dx u v u' v' uPred vPred : ℝ} (hdt : 1 + dt / 2 ≠ 0) :
    IsRarefiedPredictor a dt dx u v u' v' uPred vPred ↔
      uPred = rarefiedUPred dt dx u v' ∧ vPred = rarefiedVPred a dt dx u v u' v' := by
  rw [isRarefiedPredictor_iff, rarefiedUPred_def, rarefiedVPred_def, rarefiedUPred_def]
  refine and_congr_right fun hu ↦ ?_; rw [hu, eq_div_iff hdt]
  constructor <;> intro hv <;> linarith

end RarefiedPredictor

/-! ### 3. Componentwise Corrector Definitions and Taylor Expansions -/

section PaperDiagCorrector

/-- Componentwise rarefied ($\varepsilon = 1$) corrector using the scalar diagonal source
derivative $-1 - 1 = -2$ in the second equation. -/
def IsPaperRarefiedDiagCorrector
    (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR uNext vNext : ℝ) : Prop :=
  uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL) ∧
    vNext = (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
      dt * (a * uNext - vNext) -
      (dt ^ 2 / 4) * ((-1 - 1) * (a * uNext - vNext - (uR - uL) / dx))

section
variable (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR uNext vNext : ℝ)
theorem isPaperRarefiedDiagCorrector_def :
    IsPaperRarefiedDiagCorrector a dt dx uL uR vL vR uL' uR' vL' vR'
      uPredL uPredR vPredL vPredR uNext vNext =
    (uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL) ∧
      vNext = (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
        dt * (a * uNext - vNext) -
        (dt ^ 2 / 4) * ((-1 - 1) * (a * uNext - vNext - (uR - uL) / dx))) := by rfl
@[simp, grind =] theorem isPaperRarefiedDiagCorrector_iff :
    IsPaperRarefiedDiagCorrector a dt dx uL uR vL vR uL' uR' vL' vR'
      uPredL uPredR vPredL vPredR uNext vNext ↔
    uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL) ∧
      vNext = (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
        dt * (a * uNext - vNext) -
        (dt ^ 2 / 4) * ((-1 - 1) * (a * uNext - vNext - (uR - uL) / dx)) := by rfl
end

/-- Unconditional positivity $1 + \Delta t + \Delta t^2 / 2 > 0$ for all
$\Delta t \in \mathbb{R}$. -/
theorem one_add_dt_add_half_sq_pos (dt : ℝ) : 0 < 1 + dt + dt ^ 2 / 2 := by
  nlinarith [sq_nonneg (dt + 1)]

/-- Explicit first-component staggered corrector update $u_{i+1/2}^{n+1}$ in the rarefied regime. -/
def rarefiedUNext (dt dx uL uR uL' uR' vPredL vPredR : ℝ) : ℝ :=
  (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL)

/-- Explicit solved second-component staggered corrector update for
`IsPaperRarefiedDiagCorrector`. -/
def paperRarefiedDiagVNext
    (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR : ℝ) : ℝ :=
  let uNext := rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR
  ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
    (dt + dt ^ 2 / 2) * (a * uNext) - (dt ^ 2 / 2) * ((uR - uL) / dx)) / (1 + dt + dt ^ 2 / 2)

section
variable (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR : ℝ)
theorem rarefiedUNext_def : rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL) := by rfl
theorem paperRarefiedDiagVNext_def :
    paperRarefiedDiagVNext a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR =
      let uNext := rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR
      ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL) +
        (dt + dt ^ 2 / 2) * (a * uNext) - (dt ^ 2 / 2) * ((uR - uL) / dx)) /
        (1 + dt + dt ^ 2 / 2) := by rfl
@[simp, grind =] theorem rarefiedUNext_zero_dt :
    rarefiedUNext 0 dx uL uR uL' uR' vPredL vPredR =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') := by simp [rarefiedUNext_def]
@[simp, grind =] theorem paperRarefiedDiagVNext_zero_dt :
    paperRarefiedDiagVNext a 0 dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR =
      (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') := by simp [paperRarefiedDiagVNext_def]
end

/-- Unconditional unique solvability of `IsPaperRarefiedDiagCorrector` for all `dt : ℝ`. -/
theorem isPaperRarefiedDiagCorrector_iff_eq
    (a dt dx uL uR vL vR uL' uR' vL' vR' uPredL uPredR vPredL vPredR uNext vNext : ℝ) :
    IsPaperRarefiedDiagCorrector a dt dx uL uR vL vR uL' uR' vL' vR'
      uPredL uPredR vPredL vPredR uNext vNext ↔
    uNext = rarefiedUNext dt dx uL uR uL' uR' vPredL vPredR ∧
      vNext = paperRarefiedDiagVNext a dt dx uL uR vL vR uL' uR' vL' vR'
        uPredL uPredR vPredL vPredR := by
  rw [isPaperRarefiedDiagCorrector_iff, rarefiedUNext_def, paperRarefiedDiagVNext_def,
    rarefiedUNext_def]
  refine and_congr_right fun hu ↦ ?_; rw [← hu, eq_div_iff (one_add_dt_add_half_sq_pos dt).ne']
  constructor <;> intro hv <;> linarith

/-- Monotone power domination `dx ^ k = O(dx ^ m)` as `dx → 0⁺` when `m ≤ k`. -/
theorem isBigO_dx_pow_of_le {m k : ℕ} (h : m ≤ k) :
    (fun dx : ℝ ↦ dx ^ k) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ m) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with dx hdx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hdx.1.le k),
    abs_of_nonneg (pow_nonneg hdx.1.le m), ← Nat.add_sub_of_le h, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hdx.1.le m) (pow_le_one₀ hdx.1.le hdx.2.le)

private lemma isBigO_inv_one_add_half_lam (lam : ℝ) :
    (fun dx : ℝ ↦ (1 + (lam * dx) / 2)⁻¹) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hcont : ContinuousAt (fun dx : ℝ ↦ 1 + (lam * dx) / 2) 0 := by fun_prop
  have hev : ∀ᶠ dx : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < 1 + (lam * dx) / 2 :=
    hcont.eventually (Ioi_mem_nhds (by norm_num))
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with dx hdx
  have hpos : 0 < 1 + (lam * dx) / 2 := by linarith
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos hpos, inv_le_comm₀ hpos zero_lt_two]
  linarith

/-- Uniform `O(1)` bound on `(1 + lam * dx + (lam * dx)^2 / 2)⁻¹` as `dx → 0⁺`. -/
theorem isBigO_inv_rarefied_denom (lam : ℝ) :
    (fun dx : ℝ ↦ (1 + lam * dx + (lam * dx) ^ 2 / 2)⁻¹) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, Filter.Eventually.of_forall fun dx ↦ ?_⟩
  have hge : (1 / 2 : ℝ) ≤ 1 + lam * dx + (lam * dx) ^ 2 / 2 := by
    nlinarith [sq_nonneg (lam * dx + 1)]
  have hpos : 0 < 1 + lam * dx + (lam * dx) ^ 2 / 2 := by linarith
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos hpos]
  exact (inv_anti₀ (by norm_num) hge).trans_eq (by norm_num)

private lemma diff_val_isBigO {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (x : ℝ) :
    (fun dx : ℝ ↦ (w (x + dx / 2) - w (x - dx / 2)) - deriv w x * dx)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine (isBigO_mul_dx_of_isBigO (central_diff_half_isBigO hw x)).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']

private lemma diff_slope_isBigO {w Aw : ℝ → ℝ} {wPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hw : ContDiff ℝ 3 w) (hAw : DifferentiableAt ℝ Aw x)
    (hp : (fun dx ↦ wPrime dx (x + dx / 2) / dx - (deriv w (x + dx / 2) + Aw (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm : (fun dx ↦ wPrime dx (x - dx / 2) / dx - (deriv w (x - dx / 2) + Aw (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦ (wPrime dx (x + dx / 2) - wPrime dx (x - dx / 2)) -
      iteratedDeriv 2 w x * dx ^ 2) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hsd := isBigO_mul_dx_of_isBigO (isBigO_mul_dx_of_isBigO
    ((slope_diff_second_deriv_isBigO hw hAw hp hm).congr_right fun dx ↦ (pow_one dx).symm))
  refine hsd.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']

private lemma rarefiedUPred_diff_isBigO (lam : ℝ) {u v Av : ℝ → ℝ} {vPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (hAv : DifferentiableAt ℝ Av x)
    (hp_v : (fun dx ↦ vPrime dx (x + dx / 2) / dx - (deriv v (x + dx / 2) + Av (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm_v : (fun dx ↦ vPrime dx (x - dx / 2) / dx - (deriv v (x - dx / 2) + Av (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      (rarefiedUPred (lam * dx) dx (u (x + dx / 2)) (vPrime dx (x + dx / 2)) -
        rarefiedUPred (lam * dx) dx (u (x - dx / 2)) (vPrime dx (x - dx / 2))) -
      (deriv u x * dx - (lam / 2) * iteratedDeriv 2 v x * dx ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine ((diff_val_isBigO hu x).add
    ((diff_slope_isBigO hv hAv hp_v hm_v).const_mul_left (-(lam / 2)))).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  rw [rarefiedUPred_def, rarefiedUPred_def]; field_simp [hdx.ne']; ring

private lemma rarefiedVPred_diff_isBigO (a lam : ℝ) {u v Au Av : ℝ → ℝ}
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
      (rarefiedVPred a (lam * dx) dx (u (x + dx / 2)) (v (x + dx / 2))
          (uPrime dx (x + dx / 2)) (vPrime dx (x + dx / 2)) -
        rarefiedVPred a (lam * dx) dx (u (x - dx / 2)) (v (x - dx / 2))
          (uPrime dx (x - dx / 2)) (vPrime dx (x - dx / 2))) -
      (deriv v x * dx +
        (lam / 2) * (a * deriv u x - iteratedDeriv 2 u x - deriv v x) * dx ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_pr := (isBigO_mul_dx_of_isBigO
    (rarefiedUPred_diff_isBigO lam hu hv hAv hp_v hm_v)).const_mul_left (a * lam / 2)
  have hu_pr3 : (fun dx : ℝ ↦ ((lam * dx) / 2) * a *
      (rarefiedUPred (lam * dx) dx (u (x + dx / 2)) (vPrime dx (x + dx / 2)) -
        rarefiedUPred (lam * dx) dx (u (x - dx / 2)) (vPrime dx (x - dx / 2))) -
      (lam / 2) * a * deriv u x * dx ^ 2) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((hu_pr.trans (isBigO_dx_pow_of_le (by decide : 3 ≤ 4))).add
      ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
        (-(a * lam ^ 2 / 4 * iteratedDeriv 2 v x)))).congr_left fun _ ↦ by ring
  have hnum := ((((diff_val_isBigO hv x).add hu_pr3).add
    ((diff_slope_isBigO hu hAu hp_u hm_u).const_mul_left (-(lam / 2)))).add
    ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
      (-(lam ^ 2 / 4 * (a * deriv u x - iteratedDeriv 2 u x - deriv v x)))))
  have hcont : ContinuousAt (fun dx : ℝ ↦ 1 + (lam * dx) / 2) 0 := by fun_prop
  have hden_ev : ∀ᶠ dx : ℝ in 𝓝[>] (0 : ℝ), 0 < 1 + (lam * dx) / 2 :=
    (hcont.eventually (Ioi_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  refine ((isBigO_inv_one_add_half_lam lam).mul hnum).congr' ?_
    (Filter.Eventually.of_forall fun dx ↦ one_mul (dx ^ 3))
  filter_upwards [self_mem_nhdsWithin, hden_ev] with dx (hdx : 0 < dx) hden
  rw [rarefiedVPred_def, rarefiedVPred_def]
  have hne : 1 + (lam * dx) / 2 ≠ 0 := hden.ne'
  have hne2 : 2 + dx * lam ≠ 0 := by linarith
  rw [inv_mul_eq_div, div_eq_iff hne]; field_simp [hdx.ne', hne, hne2]; ring

/-- Third-order spatial-temporal Taylor expansion of `rarefiedUNext` as `dx → 0⁺`
(`dt = lam * dx`). -/
theorem rarefiedUNext_expansion_isBigO (a lam : ℝ) {u v Au Av : ℝ → ℝ}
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
      rarefiedUNext dt dx (u xL) (u xR) (uPrime dx xL) (uPrime dx xR)
        (rarefiedVPred a dt dx (u xL) (v xL) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (u xR) (v xR) (uPrime dx xR) (vPrime dx xR)) -
      (u x - lam * dx * deriv v x +
        (lam ^ 2 * dx ^ 2 / 2) * (deriv v x - a * deriv u x + iteratedDeriv 2 u x)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine ((midpoint_reconstruction_isBigO hu hAu hp_u hm_u).add
    ((rarefiedVPred_diff_isBigO a lam hu hv hAu hAv hp_u hm_u hp_v hm_v).const_mul_left
      (-lam))).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  dsimp only; rw [rarefiedUNext_def, mul_div_cancel_right₀ lam hdx.ne']; ring

/-- Third-order spatial-temporal Taylor expansion of `paperRarefiedDiagVNext` as `dx → 0⁺`
(`dt = lam * dx`). -/
theorem paperRarefiedDiagVNext_expansion_isBigO (a lam : ℝ) {u v Au Av : ℝ → ℝ}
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
      paperRarefiedDiagVNext a dt dx (u xL) (u xR) (v xL) (v xR)
        (uPrime dx xL) (uPrime dx xR) (vPrime dx xL) (vPrime dx xR)
        (rarefiedUPred dt dx (u xL) (vPrime dx xL)) (rarefiedUPred dt dx (u xR) (vPrime dx xR))
        (rarefiedVPred a dt dx (u xL) (v xL) (uPrime dx xL) (vPrime dx xL))
        (rarefiedVPred a dt dx (u xR) (v xR) (uPrime dx xR) (vPrime dx xR)) -
      (v x + lam * dx * (a * u x - v x - deriv u x) +
        (lam ^ 2 * dx ^ 2 / 2) * (iteratedDeriv 2 v x - a * u x + v x + deriv u x -
          2 * a * deriv v x)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hmid := midpoint_reconstruction_isBigO hv hAv hp_v hm_v
  have hupr := (rarefiedUPred_diff_isBigO lam hu hv hAv hp_v hm_v).const_mul_left (-lam)
  have hunext := rarefiedUNext_expansion_isBigO a lam hu hv hAu hAv hp_u hm_u hp_v hm_v
  have hfac : (fun dx : ℝ ↦ (lam * dx + (lam * dx) ^ 2 / 2) * a) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) := by
    have h1 := (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx) (𝓝[>] 0)).const_mul_left (a * lam)
    have h2 := ((isBigO_dx_pow_of_le (by decide : 1 ≤ 2)).congr_right
      fun dx ↦ pow_one dx).const_mul_left (a * lam ^ 2 / 2)
    exact (h1.add h2).congr_left fun _ ↦ by ring
  have hsrc_u := (hfac.mul hunext).congr_right (fun dx ↦ by ring : ∀ dx : ℝ, dx * dx ^ 3 = dx ^ 4)
    |>.trans (isBigO_dx_pow_of_le (by decide : 3 ≤ 4))
  have hcd := ((isBigO_mul_dx_of_isBigO (isBigO_mul_dx_of_isBigO
    (central_diff_half_isBigO hu x))).const_mul_left (-(lam ^ 2 / 2))).trans
    (isBigO_dx_pow_of_le (by decide : 3 ≤ 4))
  set c3 : ℝ := a * lam ^ 3 / 2 * (deriv v x - a * deriv u x + iteratedDeriv 2 u x) -
    a * lam ^ 3 / 2 * deriv v x - lam ^ 3 / 2 * (a * u x - v x - deriv u x) -
    lam ^ 3 / 2 * (iteratedDeriv 2 v x - a * u x + v x + deriv u x - 2 * a * deriv v x)
  set c4 : ℝ := a * lam ^ 4 / 4 * (deriv v x - a * deriv u x + iteratedDeriv 2 u x) -
    lam ^ 4 / 4 * (iteratedDeriv 2 v x - a * u x + v x + deriv u x - 2 * a * deriv v x)
  have hpoly : (fun dx : ℝ ↦ c3 * dx ^ 3 + c4 * dx ^ 4) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left c3).add
      ((isBigO_dx_pow_of_le (by decide : 3 ≤ 4)).const_mul_left c4)
  refine ((isBigO_inv_rarefied_denom lam).mul ((((hmid.add hupr).add hsrc_u).add hcd).add
    hpoly)).congr' ?_ (Filter.Eventually.of_forall fun dx ↦ one_mul (dx ^ 3))
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  dsimp only [c3, c4]
  have hden : 1 + lam * dx + (lam * dx) ^ 2 / 2 ≠ 0 := (one_add_dt_add_half_sq_pos (lam * dx)).ne'
  rw [paperRarefiedDiagVNext_def, mul_div_cancel_right₀ lam hdx.ne']
  dsimp only; rw [inv_mul_eq_div, div_eq_iff hden]
  conv_rhs => rw [sub_mul, div_mul_cancel₀ _ hden]
  field_simp [hdx.ne']; ring

end PaperDiagCorrector

end

end Papers.arxiv_2510_08134
