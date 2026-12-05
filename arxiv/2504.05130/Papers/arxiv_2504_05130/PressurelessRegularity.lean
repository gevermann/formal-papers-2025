module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.CalculusTools
public import Papers.arxiv_2504_05130.PressurelessLagrangian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global $H^1$ and $H^2$ Regularity for Viscous Pressureless Flow

Formalization of Section 2.3 (lines 278–337) of Xin Liu, *Viscous pressureless flows with free
boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

Using the uniform Jacobian bounds $1/c_1 \le \eta_x \le c_1$ and exponential kinetic energy decay
from `PressurelessLagrangian`, we prove:
1. Pointwise and $L^2$ control of $v_x$ by $\int_{-1}^1 \rho_0 v_t^2\,dx$.
2. Energy differential inequality for $v_t$ via the time-differentiated momentum equation
   `\label{cnt-vis:102}`–`\label{cnt-vis:104}` and Grönwall's inequality,
   yielding exponential decay of $\int_{-1}^1 \rho_0 v_t^2\,dx$, $\|v_x(t)\|_{L^\infty}^2$,
   and $\|v_x(t)\|_{L^2}^2$, as well as the time-weighted $L^2$
   dissipation bound for $v_{xt}$.
3. Uniform $L^2$ bound for $\eta_{xx}(t)$ (`\label{cnt-vis:108}`–`\label{cnt-vis:110}`) and
   exponential decay of $\|v_{xx}(t)\|_{L^2}^2$.

## Main declarations

- `LagrangianPressurelessRegularSol`: classical global solution with continuous second time
  derivative $v_{tt}$, from which the time-differentiated momentum balance `\label{cnt-vis:102}`
  (`pde_dt_Ioo`) is proved via Schwarz mixed-partial commutativity.
- `LagrangianPressurelessRegularSol.vx_sq_le_vt`,
  `LagrangianPressurelessRegularSol.vx_l2_le_vt`: $L^\infty$ and $L^2$ control of $v_x$ by $v_t$.
- `LagrangianPressurelessRegularSol.vt_energy_exp_decay`,
  `LagrangianPressurelessRegularSol.vx_sq_exp_decay`,
  `LagrangianPressurelessRegularSol.vx_l2_exp_decay`,
  `LagrangianPressurelessRegularSol.weighted_vxt_l2_integral_bound`: $H^1$ exponential decay and
  time-weighted dissipation bounds (`\label{cnt-vis:105}`–`\label{cnt-vis:107}`).
- `LagrangianPressurelessRegularSol.etaxx_l2_bound`,
  `LagrangianPressurelessRegularSol.vxx_l2_exp_decay`: $H^2$ uniform bound on $\eta_{xx}$ and
  exponential decay of $v_{xx}$ (`\label{cnt-vis:110}`–`\label{cnt-vis:111}`).
- `uniformTranslatingLagrangianRegularSol`: concrete moving-boundary solution witness.

## Source correspondence

`main.tex`, Section 2.3 (lines 278–337):
- `\label{cnt-vis:101}` (lines 284–286): `vx_sq_le_vt`, `vx_l2_le_vt`.
- `\label{cnt-vis:102}`–`\label{cnt-vis:104}` (lines 290–307): `vt_energy_deriv`,
  `vt_energy_diff_ineq`.
- `\label{cnt-vis:105}`–`\label{cnt-vis:107}` (lines 309–319): `vt_energy_exp_decay`,
  `vx_sq_exp_decay`, `vx_l2_exp_decay`, `weighted_vxt_l2_integral_bound`.
- `\label{cnt-vis:108}`–`\label{cnt-vis:111}` (lines 322–336): `etaxx_l2_bound`,
  `vxx_l2_exp_decay`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2504_05130

private lemma intIccReg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [Set.uIcc_of_le hab]

private lemma slice_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma swap_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun t x ↦ f x t).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
  hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma sup_norm_bound_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by norm_num⟩ hf.norm
  exact ⟨max 0 ‖f x₀‖, le_max_left _ _, fun x hx ↦
    Real.norm_eq_abs (f x) ▸ (hx₀ hx).trans (le_max_right _ _)⟩

private lemma continuousOn_spatial_integral {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, f x s) (Set.Ici 0) := by
  have hswap := swap_cont hf
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := s + 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      (hswap.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩)) (ε / 4) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun r hr_mem hr_dist ↦ ?_⟩
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) (s + 1) := by
    rw [Real.dist_eq] at hr_dist
    exact ⟨hr_mem, by linarith [(abs_lt.mp (lt_of_lt_of_le hr_dist (min_le_right _ _))).2]⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (intIccReg (by norm_num) (slice_cont hf hr_mem)) (intIccReg (by norm_num) (slice_cont hf hs))]
  calc
    |∫ x in (-1 : ℝ)..1, (f x r - f x s)|
        ≤ ∫ x in (-1 : ℝ)..1, |f x r - f x s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (intIccReg (by norm_num) ((slice_cont hf hr_mem).sub (slice_cont hf hs)).abs)
            intervalIntegrable_const fun x hx ↦ (hmod (r, x) ⟨hr_Icc, hx⟩ (s, x)
              ⟨⟨hs, by linarith⟩, hx⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hr_dist (min_le_left _ _)
    _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := by linarith

/-- Global classical solution to the Lagrangian viscous pressureless system equipped with a
continuous second time derivative $v_{tt} = \partial_t^2 v$ on $[-1, 1] \times [0, \infty)$.
The time-differentiated momentum equation `\label{cnt-vis:102}` (`pde_dt_Ioo`) is derived as a
theorem from `pde` via Schwarz mixed-partial commutativity. -/
structure LagrangianPressurelessRegularSol (μ : ℝ) (ρ₀ v₀ : ℝ → ℝ) extends
    LagrangianPressurelessSol μ ρ₀ v₀ where
  /-- Second time derivative $v_{tt}(x, t) = \partial_t^2 v(x, t)$. -/
  vtt : ℝ → ℝ → ℝ
  /-- Joint continuity of $v_{tt}$ on $[-1, 1] \times [0, \infty)$. -/
  vtt_cont : ContinuousOn vtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Time derivative $\partial_t v_t(x, t) = v_{tt}(x, t)$. -/
  hasDerivWithinAt_vt_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ vt x s) (vtt x t) (Set.Ici 0) t

namespace LagrangianPressurelessRegularSol

variable {μ : ℝ} {ρ₀ v₀ : ℝ → ℝ} (sol : LagrangianPressurelessRegularSol μ ρ₀ v₀)

/-- **Time-differentiated momentum balance** proved from the first-order
Lagrangian momentum equation `pde` via Schwarz mixed-partial commutativity:
$$\partial_x\!\left(\mu \frac{v_{xt}}{\eta_x} - \mu \frac{v_x^2}{\eta_x^2}\right) =
\rho_0(x)\,v_{tt}(x, t) \qquad \forall x \in (-1, 1),\; t \ge 0.$$ -/
theorem pde_dt_Ioo {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun ξ ↦ μ * (sol.vxt ξ t / sol.ηx ξ t) - μ * (sol.vx ξ t ^ 2 / sol.ηx ξ t ^ 2))
      (ρ₀ x * sol.vtt x t) x := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine hasDerivAt_comm_of_hasDerivWithinAt_Ioo
    (F := fun ξ s ↦ μ * (sol.vx ξ s / sol.ηx ξ s))
    (Fx := fun ξ s ↦ ρ₀ ξ * sol.vt ξ s)
    (Ft := fun ξ s ↦ μ * (sol.vxt ξ s / sol.ηx ξ s) - μ * (sol.vx ξ s ^ 2 / sol.ηx ξ s ^ 2))
    (Fxt := fun ξ s ↦ ρ₀ ξ * sol.vtt ξ s)
    (fun s hs ↦ sol.ρ₀_cont.mul (slice_cont sol.vt_cont hs))
    (hρ_prod.mul sol.vtt_cont)
    (fun s hs ξ hξ ↦ sol.toLagrangianPressurelessSol.hasDerivAt_viscousFlux_x hs hξ)
    (fun ξ hξ s hs ↦ ?_)
    (fun ξ hξ s hs ↦ (sol.hasDerivWithinAt_vt_t hξ hs).const_mul (ρ₀ ξ)) ht hx
  have hη_ne : sol.ηx ξ s ≠ 0 := (sol.ηx_pos hξ hs).ne'
  convert (hasDerivWithinAt_div_Ici (sol.hasDerivWithinAt_vx_t hξ hs)
    (sol.hasDerivWithinAt_ηx_t hξ hs) hη_ne).const_mul μ using 1
  field_simp

/-- Initial acceleration energy $\mathcal{K}_1 = \int_{-1}^1 \rho_0(x)\,v_t(x, 0)^2\,dx \ge 0$. -/
@[expose] def initialAccelEnergy : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x 0 ^ 2

theorem initialAccelEnergy_nonneg : 0 ≤ sol.initialAccelEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-! ### 1. Control of $v_x$ by $v_t$ -/

/-- Integrated acceleration identity: for all $(x, t) \in [-1, 1] \times [0, \infty)$,
$$\mu \frac{v_x(x, t)}{\eta_x(x, t)} = \int_{-1}^x \rho_0(y)\,v_t(y, t)\,dy.$$ -/
theorem viscousFlux_eq_integral_vt {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ * (sol.vx x t / sol.ηx x t) = ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t := by
  have hd1 := (sol.toLagrangianPressurelessSol.spatial_momentum_deriv hx ht).1
  have hF_cont : ∀ s ≥ 0, ContinuousOn (fun y ↦ ρ₀ y * sol.v y s) (Set.Icc (-1) 1) :=
    fun _ hs ↦ sol.ρ₀_cont.mul (slice_cont sol.v_cont hs)
  have hFt_cont : ContinuousOn (fun s y ↦ ρ₀ y * sol.vt y s).uncurry
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s y ↦ ρ₀ y).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      sol.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact h1.mul (swap_cont sol.vt_cont)
  have hF_deriv : ∀ s ≥ 0, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ ρ₀ y * sol.v y r) (ρ₀ y * sol.vt y s) (Set.Ici 0) s :=
    fun _ hs _ hy ↦ (sol.hasDerivWithinAt_v_t hy hs).const_mul (ρ₀ _)
  have hd2 := hasDerivWithinAt_integral_Ioc_left hF_cont hFt_cont hF_deriv hx ht
  have heq1 := hd1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)
  have heq2 := hd2.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)
  simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (heq1.symm.trans heq2)

/-- Zero weighted mean of acceleration $v_t(\cdot, t)$: $\int_{-1}^1 \rho_0(y)\,v_t(y, t)\,dy = 0$
for all $t \ge 0$. -/
theorem integral_rho_vt_eq_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t = 0 := by
  rw [← sol.viscousFlux_eq_integral_vt ⟨by norm_num, le_rfl⟩ ht, sol.bc_right ht, zero_div,
    mul_zero]

/-- **Pointwise $L^\infty$ bound on $v_x$**: for $\mu > 0$ and all
$(x, t) \in [-1, 1] \times [0, \infty)$,
$$v_x(x, t)^2 \le \frac{c_1^2 M_\rho}{\mu^2}\int_{-1}^1 \rho_0(y)\,v_t(y, t)^2\,dy.$$ -/
theorem vx_sq_le_vt (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    sol.vx x t ^ 2 ≤
      (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
        sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
        ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := by
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  have hflux := sol.viscousFlux_eq_integral_vt hx ht
  have hη_pos := sol.ηx_pos hx ht
  have hη_le : sol.ηx x t ≤ c₁ := (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx ht).2
  have hvx_eq : sol.vx x t = (sol.ηx x t / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hη_ne : sol.ηx x t ≠ 0 := hη_pos.ne'
    calc
      sol.vx x t = (sol.ηx x t / μ) * (μ * (sol.vx x t / sol.ηx x t)) := by field_simp
      _ = (sol.ηx x t / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t := by rw [hflux]
  have hM_def : sol.toLagrangianPressurelessSol.totalMass = ∫ y in (-1 : ℝ)..1, ρ₀ y := rfl
  have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont (fun _ hy ↦ (sol.ρ₀_pos hy).le)
    (slice_cont sol.vt_cont ht) hx
  rw [← hM_def] at hcs
  have hratio_sq : (sol.ηx x t / μ) ^ 2 ≤ (c₁ / μ) ^ 2 := by
    have h0 : 0 ≤ sol.ηx x t / μ := div_nonneg hη_pos.le hμ.le
    have hle : sol.ηx x t / μ ≤ c₁ / μ := div_le_div_of_nonneg_right hη_le hμ.le
    nlinarith
  rw [hvx_eq, mul_pow]
  calc
    (sol.ηx x t / μ) ^ 2 * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) ^ 2
        ≤ (c₁ / μ) ^ 2 * (sol.toLagrangianPressurelessSol.totalMass *
            ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) :=
          mul_le_mul hratio_sq hcs (sq_nonneg _) (sq_nonneg _)
    _ = (c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
          ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := by ring

/-- **$L^2$ bound on $v_x$**: for $\mu > 0$ and all $t \ge 0$,
$$\int_{-1}^1 v_x(x, t)^2\,dx \le
\frac{2 c_1^2 M_\rho}{\mu^2}\int_{-1}^1 \rho_0(y)\,v_t(y, t)^2\,dy.$$ -/
theorem vx_l2_le_vt (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 ≤
      (2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
        sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
        ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := by
  let K : ℝ := (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
    sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
    ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2
  calc
    ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2
        ≤ ∫ _ in (-1 : ℝ)..1, K := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccReg (by norm_num) ((slice_cont sol.vx_cont ht).pow 2))
            intervalIntegrable_const
          intro x hx
          exact sol.vx_sq_le_vt hμ hx ht
    _ = 2 * K := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          ring
    _ = (2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
          sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
          ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := by
          dsimp only [K]
          ring

/-! ### 2. $H^1$ Energy Estimate and Decay for $v_t$
(`\label{cnt-vis:103}`–`\label{cnt-vis:107}`) -/

/-- **Acceleration energy identity**: for all $t \ge 0$,
$$\frac{d}{dt}\left(\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v_t(x, t)^2\,dx\right) =
-\int_{-1}^1 \mu \frac{v_{xt}(x, t)^2}{\eta_x(x, t)}\,dx +
\int_{-1}^1 \mu \frac{v_x(x, t)^2\,v_{xt}(x, t)}{\eta_x(x, t)^2}\,dx.$$ -/
theorem vt_energy_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2)
      ((-∫ x in (-1 : ℝ)..1, μ * (sol.vxt x t ^ 2 / sol.ηx x t)) +
        ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2))
      (Set.Ici 0) t := by
  have hF_cont : ∀ s ≥ 0, ContinuousOn (fun x ↦ ρ₀ x * sol.vt x s ^ 2) (Set.Icc (-1) 1) :=
    fun _ hs ↦ sol.ρ₀_cont.mul ((slice_cont sol.vt_cont hs).pow 2)
  have hFt_cont : ContinuousOn (fun s x ↦ 2 * ρ₀ x * sol.vt x s * sol.vtt x s).uncurry
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s x ↦ ρ₀ x).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      sol.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact ((continuousOn_const.mul h1).mul (swap_cont sol.vt_cont)).mul
      (swap_cont sol.vtt_cont)
  have hF_deriv : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ ρ₀ x * sol.vt x r ^ 2)
        (2 * ρ₀ x * sol.vt x s * sol.vtt x s) (Set.Ici 0) s := by
    intro s hs x hx
    convert (HasDerivWithinAt.pow (sol.hasDerivWithinAt_vt_t hx hs) 2).const_mul (ρ₀ x) using 1
    ring
  have hd_int := hasDerivWithinAt_integral_Icc hF_cont hFt_cont hF_deriv ht
  have hibp : ∫ x in (-1 : ℝ)..1, (2 * ρ₀ x * sol.vt x t * sol.vtt x t) =
      (-2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x t ^ 2 / sol.ηx x t)) +
        2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2) := by
    have hrew1 : (fun x ↦ 2 * ρ₀ x * sol.vt x t * sol.vtt x t) =
        fun x ↦ 2 * (sol.vt x t * (ρ₀ x * sol.vtt x t)) := by
      ext x
      ring
    have hflux_cont : ContinuousOn (fun x ↦ ρ₀ x * sol.vtt x t) (Set.Icc (-1) 1) :=
      sol.ρ₀_cont.mul (slice_cont sol.vtt_cont ht)
    have hflux_val_cont : ContinuousOn
        (fun x ↦ μ * (sol.vxt x t / sol.ηx x t) - μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2))
        (Set.Icc (-1) 1) :=
      (continuousOn_const.mul ((slice_cont sol.vxt_cont ht).div (slice_cont sol.ηx_cont ht)
        fun _ hx ↦ (sol.ηx_pos hx ht).ne')).sub
        (continuousOn_const.mul (((slice_cont sol.vx_cont ht).pow 2).div
          ((slice_cont sol.ηx_cont ht).pow 2) fun _ hx ↦ pow_ne_zero 2 (sol.ηx_pos hx ht).ne'))
    rw [hrew1, intervalIntegral.integral_const_mul,
      integral_mul_deriv_eq_zero_of_Ioo
        (slice_cont sol.vt_cont ht) hflux_val_cont
        (fun x hx ↦ sol.hasDerivAt_vt_x ht ⟨hx.1.le, hx.2.le⟩)
        (fun x hx ↦ sol.pde_dt_Ioo ht hx)
        (slice_cont sol.vxt_cont ht) hflux_cont
        (by simp [sol.bc_left ht, sol.bc_dt_left ht])
        (by simp [sol.bc_right ht, sol.bc_dt_right ht])]
    have hsplit : (fun x ↦ sol.vxt x t * (μ * (sol.vxt x t / sol.ηx x t) -
        μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2))) =
        fun x ↦ μ * (sol.vxt x t ^ 2 / sol.ηx x t) -
          μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2) := by
      ext x
      ring
    have hint1 : IntervalIntegrable (fun x ↦ μ * (sol.vxt x t ^ 2 / sol.ηx x t)) volume (-1) 1 :=
      intIccReg (by norm_num) (continuousOn_const.mul
        (((slice_cont sol.vxt_cont ht).pow 2).div (slice_cont sol.ηx_cont ht)
          fun _ hx ↦ (sol.ηx_pos hx ht).ne'))
    have hint2 : IntervalIntegrable
        (fun x ↦ μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2)) volume (-1) 1 :=
      intIccReg (by norm_num) (continuousOn_const.mul
        ((((slice_cont sol.vx_cont ht).pow 2).mul (slice_cont sol.vxt_cont ht)).div
          ((slice_cont sol.ηx_cont ht).pow 2)
          fun _ hx ↦ pow_ne_zero 2 (sol.ηx_pos hx ht).ne'))
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2]
    ring
  convert hd_int.const_mul (1 / 2 : ℝ) using 1
  rw [hibp]
  ring

/-- **Differential inequality for acceleration energy**: setting
$E_1(t) = \int_{-1}^1 \rho_0(x)\,v_t(x, t)^2\,dx$ and
$D_1(t) = \int_{-1}^1 \mu \frac{v_{xt}(x, t)^2}{\eta_x(x, t)}\,dx$, for $\mu > 0$ and all $t \ge 0$,
$$E_1'(t) + \frac{1}{2} D_1(t) + \frac{c_2}{4} E_1(t) \le
\frac{c_1^5 M_\rho}{\mu} \left(\int_{-1}^1 v_x(x, t)^2\,dx\right) E_1(t).$$ -/
theorem vt_energy_diff_ineq (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    let E₁ : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2
    let E₁' : ℝ → ℝ := fun s ↦
      (-2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / sol.ηx x s)) +
        2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 * sol.vxt x s / sol.ηx x s ^ 2)
    let D₁ : ℝ := ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x t ^ 2 / sol.ηx x t)
    let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
    let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
    HasDerivWithinAt E₁ (E₁' t) (Set.Ici 0) t ∧
      E₁' t + (1 / 2 : ℝ) * D₁ + (c₂ / 4) * E₁ t ≤
        (c₁ ^ 5 * sol.toLagrangianPressurelessSol.totalMass / μ) *
          (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * E₁ t := by
  intro E₁ E₁' D₁ c₁ c₂
  refine ⟨?_, ?_⟩
  · convert (sol.vt_energy_deriv ht).const_mul 2 using 1
    · ext r
      dsimp only [E₁]
      ring
    · dsimp only [E₁']
      ring
  · have hc₁_pos : 0 < c₁ := sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
    have hyoung : 2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2) ≤
        D₁ + ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3) := by
      have hsum : D₁ + ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3) =
          ∫ x in (-1 : ℝ)..1, (μ * (sol.vxt x t ^ 2 / sol.ηx x t) +
            μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3)) :=
        (intervalIntegral.integral_add
          (intIccReg (by norm_num) (continuousOn_const.mul
            (((slice_cont sol.vxt_cont ht).pow 2).div (slice_cont sol.ηx_cont ht)
              fun _ hx ↦ (sol.ηx_pos hx ht).ne')))
          (intIccReg (by norm_num) (continuousOn_const.mul
            (((slice_cont sol.vx_cont ht).pow 4).div ((slice_cont sol.ηx_cont ht).pow 3)
              fun _ hx ↦ pow_ne_zero 3 (sol.ηx_pos hx ht).ne')))).symm
      rw [← intervalIntegral.integral_const_mul, hsum]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccReg (by norm_num) (continuousOn_const.mul (continuousOn_const.mul
          ((((slice_cont sol.vx_cont ht).pow 2).mul (slice_cont sol.vxt_cont ht)).div
            ((slice_cont sol.ηx_cont ht).pow 2)
            fun _ hx ↦ pow_ne_zero 2 (sol.ηx_pos hx ht).ne'))))
        (intIccReg (by norm_num) ((continuousOn_const.mul
          (((slice_cont sol.vxt_cont ht).pow 2).div (slice_cont sol.ηx_cont ht)
            fun _ hx ↦ (sol.ηx_pos hx ht).ne')).add (continuousOn_const.mul
          (((slice_cont sol.vx_cont ht).pow 4).div ((slice_cont sol.ηx_cont ht).pow 3)
            fun _ hx ↦ pow_ne_zero 3 (sol.ηx_pos hx ht).ne'))))
      intro x hx
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply]
      have hη_pos := sol.ηx_pos hx ht
      have hη_ne : sol.ηx x t ≠ 0 := hη_pos.ne'
      have hsq_nonneg : 0 ≤ (μ / sol.ηx x t) * (sol.vxt x t - sol.vx x t ^ 2 / sol.ηx x t) ^ 2 :=
        mul_nonneg (div_nonneg hμ.le hη_pos.le) (sq_nonneg _)
      have hid : μ * (sol.vxt x t ^ 2 / sol.ηx x t) + μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3) -
          2 * (μ * (sol.vx x t ^ 2 * sol.vxt x t / sol.ηx x t ^ 2)) =
          (μ / sol.ηx x t) * (sol.vxt x t - sol.vx x t ^ 2 / sol.ηx x t) ^ 2 := by
        field_simp
        ring
      linarith
    have hquartic : ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3) ≤
        (c₁ ^ 5 * sol.toLagrangianPressurelessSol.totalMass / μ) *
          (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * E₁ t := by
      let B_sup : ℝ := (c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) * E₁ t
      have hB_nonneg : 0 ≤ B_sup := by
        dsimp only [B_sup, E₁]
        have := hc₁_pos.le
        have := sol.toLagrangianPressurelessSol.totalMass_pos.le
        exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
            mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
      calc
        ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3)
            ≤ ∫ x in (-1 : ℝ)..1, (μ * c₁ ^ 3 * B_sup) * sol.vx x t ^ 2 := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                (intIccReg (by norm_num) (continuousOn_const.mul
                  (((slice_cont sol.vx_cont ht).pow 4).div ((slice_cont sol.ηx_cont ht).pow 3)
                    fun _ hx ↦ pow_ne_zero 3 (sol.ηx_pos hx ht).ne')))
                (intIccReg (by norm_num) (continuousOn_const.mul
                  ((slice_cont sol.vx_cont ht).pow 2)))
              intro x hx
              simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
              have hη_low : c₁⁻¹ ≤ sol.ηx x t :=
                (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx ht).1
              have hη_pos := sol.ηx_pos hx ht
              have hinv_le : (sol.ηx x t)⁻¹ ≤ c₁ := by
                rw [inv_le_comm₀ hη_pos hc₁_pos]
                exact hη_low
              have hpow_le : (sol.ηx x t ^ 3)⁻¹ ≤ c₁ ^ 3 := by
                rw [← inv_pow]
                exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_le 3
              have hvx2_le : sol.vx x t ^ 2 ≤ B_sup := sol.vx_sq_le_vt hμ hx ht
              have hvx4_le : sol.vx x t ^ 4 ≤ B_sup * sol.vx x t ^ 2 := by
                calc
                  sol.vx x t ^ 4 = sol.vx x t ^ 2 * sol.vx x t ^ 2 := by ring
                  _ ≤ B_sup * sol.vx x t ^ 2 :=
                        mul_le_mul_of_nonneg_right hvx2_le (sq_nonneg _)
              calc
                μ * (sol.vx x t ^ 4 / sol.ηx x t ^ 3)
                    = μ * ((sol.ηx x t ^ 3)⁻¹ * sol.vx x t ^ 4) := by ring
                _ ≤ μ * (c₁ ^ 3 * (B_sup * sol.vx x t ^ 2)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul hpow_le hvx4_le (by positivity) (pow_nonneg hc₁_pos.le 3))
                        hμ.le
                _ = (μ * c₁ ^ 3 * B_sup) * sol.vx x t ^ 2 := by ring
        _ = (μ * c₁ ^ 3 * B_sup) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
              intervalIntegral.integral_const_mul _ _
        _ = (c₁ ^ 5 * sol.toLagrangianPressurelessSol.totalMass / μ) *
              (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * E₁ t := by
              dsimp only [B_sup]
              have hμ_ne : μ ≠ 0 := hμ.ne'
              field_simp
    have hD₁_poinc : (c₂ / 2) * E₁ t ≤ D₁ := by
      have hM_def : sol.toLagrangianPressurelessSol.totalMass = ∫ x in (-1 : ℝ)..1, ρ₀ x := rfl
      have hpoinc := weighted_poincare_Icc sol.ρ₀_cont (fun _ hx ↦ (sol.ρ₀_pos hx).le)
        (hM_def ▸ sol.toLagrangianPressurelessSol.totalMass_pos)
        (fun x hx ↦ sol.hasDerivAt_vt_x ht hx) (slice_cont sol.vxt_cont ht)
        (sol.integral_rho_vt_eq_zero ht)
      rw [← hM_def] at hpoinc
      have hD_low : (μ / c₁) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 ≤ D₁ := by
        have hconst : (μ / c₁) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 =
            ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x t ^ 2 / c₁) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro _ _
          ring
        rw [hconst]
        dsimp only [D₁]
        apply intervalIntegral.integral_mono_on (by norm_num)
          (intIccReg (by norm_num) (continuousOn_const.mul
            (((slice_cont sol.vxt_cont ht).pow 2).div_const _)))
          (intIccReg (by norm_num) (continuousOn_const.mul
            (((slice_cont sol.vxt_cont ht).pow 2).div (slice_cont sol.ηx_cont ht)
              fun _ hx ↦ (sol.ηx_pos hx ht).ne')))
        intro x hx
        simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg (sol.vxt x t)) (sol.ηx_pos hx ht)
          (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx ht).2
        exact mul_le_mul_of_nonneg_left hdiv hμ.le
      have hrate : (c₂ / 2) * (2 * sol.toLagrangianPressurelessSol.totalMass) = μ / c₁ := by
        dsimp only [c₂, c₁]
        rw [LagrangianPressurelessSol.decayRate_def]
        have hM_ne : sol.toLagrangianPressurelessSol.totalMass ≠ 0 :=
          sol.toLagrangianPressurelessSol.totalMass_pos.ne'
        have hc₁_ne : sol.toLagrangianPressurelessSol.jacobianBound μ ≠ 0 := hc₁_pos.ne'
        field_simp
      calc
        (c₂ / 2) * E₁ t
            ≤ (c₂ / 2) * (2 * sol.toLagrangianPressurelessSol.totalMass *
                ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) :=
              mul_le_mul_of_nonneg_left hpoinc
                (half_pos (sol.toLagrangianPressurelessSol.decayRate_pos hμ)).le
        _ = ((c₂ / 2) * (2 * sol.toLagrangianPressurelessSol.totalMass)) *
              ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by ring
        _ = (μ / c₁) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by rw [hrate]
        _ ≤ D₁ := hD_low
    dsimp only [E₁']
    linarith

/-- **Exponential decay of acceleration energy**: for $\mu > 0$ and zero
initial momentum $\int_{-1}^1 \rho_0 v_0\,dx = 0$,
$$\int_{-1}^1 \rho_0(x)\,v_t(x, t)^2\,dx \le
\mathcal{K}_1 \exp\!\left(\frac{c_1^6 M_\rho \mathcal{K}_0}{\mu^2}\right) e^{-(c_2 / 4) t}.$$ -/
theorem vt_energy_exp_decay (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 ≤
      sol.initialAccelEnergy *
        Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
          sol.toLagrangianPressurelessSol.totalMass *
          sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) *
        Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t) := by
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
  let C_vt : ℝ := c₁ ^ 5 * sol.toLagrangianPressurelessSol.totalMass / μ
  let E₁ : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2
  let E₁' : ℝ → ℝ := fun s ↦
    (-2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / sol.ηx x s)) +
      2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 * sol.vxt x s / sol.ηx x s ^ 2)
  let α : ℝ → ℝ := fun s ↦ C_vt * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_spatial_integral (sol.vx_cont.pow 2))
  have hineq : ∀ s ≥ 0, E₁' s + (c₂ / 4) * E₁ s ≤ α s * E₁ s + 0 := by
    intro s hs
    obtain ⟨_, hstep⟩ := sol.vt_energy_diff_ineq hμ hs
    have hD_nonneg : 0 ≤ (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / sol.ηx x s) :=
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg hμ.le (div_nonneg (sq_nonneg _) (sol.ηx_pos hx hs).le))
    dsimp only [α, C_vt, c₁, c₂, E₁, E₁'] at *
    linarith
  have hgr := gronwall_exp_inhomog_of_deriv_le (fun s hs ↦ (sol.vt_energy_diff_ineq hμ hs).1)
    hα_cont continuousOn_const hineq ht
  have hint_zero : ∫ s in (0 : ℝ)..t,
      Real.exp ((c₂ / 4) * s - ∫ r in (0 : ℝ)..s, α r) * 0 = 0 := by simp
  rw [hint_zero, add_zero] at hgr
  have hint_vx_bd : ∫ s in (0 : ℝ)..t, α s ≤
      (c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
        sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2 := by
    dsimp only [α]
    rw [intervalIntegral.integral_const_mul]
    have hle_weighted : ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 ≤
        ∫ s in (0 : ℝ)..t, Real.exp ((c₂ / 2) * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 := by
      have hD_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
        continuousOn_spatial_integral (sol.vx_cont.pow 2)
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp ((c₂ / 2) * s)) (Set.Ici 0) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
      apply intervalIntegral.integral_mono_on ht
        (intIccReg ht (hD_cont.mono fun _ h ↦ h.1))
        (intIccReg ht ((hexp_cont.mul hD_cont).mono fun _ h ↦ h.1))
      intro s hs
      simp only [Pi.mul_apply]
      have h1 : 1 ≤ Real.exp ((c₂ / 2) * s) :=
        Real.one_le_exp (mul_nonneg
          (half_pos (sol.toLagrangianPressurelessSol.decayRate_pos hμ)).le hs.1)
      have hD_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      nlinarith
    have hw := sol.toLagrangianPressurelessSol.weighted_vx_l2_integral_bound hμ hmom ht
    have hC_nonneg : 0 ≤ C_vt := by
      dsimp only [C_vt]
      have := (sol.toLagrangianPressurelessSol.jacobianBound_pos hμ).le
      have := sol.toLagrangianPressurelessSol.totalMass_pos.le
      positivity
    calc
      C_vt * ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
          ≤ C_vt * ((c₁ / μ) * sol.toLagrangianPressurelessSol.initialKineticEnergy) :=
            mul_le_mul_of_nonneg_left (hle_weighted.trans hw) hC_nonneg
      _ = (c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2 := by
            dsimp only [C_vt]
            ring
  have hmul_exp := mul_le_mul_of_nonneg_left hgr
    (Real.exp_pos ((∫ s in (0 : ℝ)..t, α s) - (c₂ / 4) * t)).le
  have hexp_cancel :
      Real.exp ((∫ s in (0 : ℝ)..t, α s) - (c₂ / 4) * t) *
        (Real.exp ((c₂ / 4) * t - ∫ s in (0 : ℝ)..t, α s) * E₁ t) = E₁ t := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [hexp_cancel] at hmul_exp
  have hexp_split : Real.exp ((∫ s in (0 : ℝ)..t, α s) - (c₂ / 4) * t) =
      Real.exp (∫ s in (0 : ℝ)..t, α s) * Real.exp (-(c₂ / 4) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split] at hmul_exp
  calc
    E₁ t ≤ (Real.exp (∫ s in (0 : ℝ)..t, α s) * Real.exp (-(c₂ / 4) * t)) * E₁ 0 := hmul_exp
    _ ≤ (Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
          sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) *
          Real.exp (-(c₂ / 4) * t)) * sol.initialAccelEnergy := by
          apply mul_le_mul_of_nonneg_right _ sol.initialAccelEnergy_nonneg
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_vx_bd) (Real.exp_pos _).le
    _ = sol.initialAccelEnergy *
          Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) *
          Real.exp (-(c₂ / 4) * t) := by ring

/-- **Pointwise exponential decay of $v_x(x, t)^2$**: for $\mu > 0$ and
zero initial momentum, $v_x(x, t)^2 \le C\,e^{-(c_2 / 4) t}$ uniformly for $x \in [-1, 1]$. -/
theorem vx_sq_exp_decay (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    sol.vx x t ^ 2 ≤
      (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
        sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
        (sol.initialAccelEnergy *
          Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
            sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)) *
        Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t) := by
  have h1 := sol.vx_sq_le_vt hμ hx ht
  have h2 := sol.vt_energy_exp_decay hμ hmom ht
  have hcoeff : 0 ≤ sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
      sol.toLagrangianPressurelessSol.totalMass / μ ^ 2 := by
    have := (sol.toLagrangianPressurelessSol.jacobianBound_pos hμ).le
    have := sol.toLagrangianPressurelessSol.totalMass_pos.le
    positivity
  calc
    sol.vx x t ^ 2
        ≤ (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
            sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
            ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := h1
    _ ≤ (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
          sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
          (sol.initialAccelEnergy *
            Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
              sol.toLagrangianPressurelessSol.totalMass *
              sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) *
            Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t)) :=
          mul_le_mul_of_nonneg_left h2 hcoeff
    _ = _ := by ring

/-- **$L^2$ exponential decay of $v_x(t)$**: for $\mu > 0$ and zero
initial momentum, $\int_{-1}^1 v_x(x, t)^2\,dx \le C\,e^{-(c_2 / 4) t}$. -/
theorem vx_l2_exp_decay (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 ≤
      (2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
        sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
        (sol.initialAccelEnergy *
          Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
            sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)) *
        Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t) := by
  have h1 := sol.vx_l2_le_vt hμ ht
  have h2 := sol.vt_energy_exp_decay hμ hmom ht
  have hcoeff : 0 ≤ 2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
      sol.toLagrangianPressurelessSol.totalMass / μ ^ 2 := by
    have := (sol.toLagrangianPressurelessSol.jacobianBound_pos hμ).le
    have := sol.toLagrangianPressurelessSol.totalMass_pos.le
    positivity
  calc
    ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2
        ≤ (2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
            sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
            ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 := h1
    _ ≤ (2 * sol.toLagrangianPressurelessSol.jacobianBound μ ^ 2 *
          sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
          (sol.initialAccelEnergy *
            Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
              sol.toLagrangianPressurelessSol.totalMass *
              sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) *
            Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t)) :=
          mul_le_mul_of_nonneg_left h2 hcoeff
    _ = _ := by ring

/-- **Time-weighted $L^2$ dissipation bound for $v_{xt}$**: for $\mu > 0$,
zero initial momentum, and all $t \ge 0$,
$$\int_0^t e^{(c_2 / 8) s}\int_{-1}^1 v_{xt}(x, s)^2\,dx\,ds \le
\frac{2 c_1}{\mu}\left(\mathcal{K}_1 +
\frac{c_1^6 M_\rho \mathcal{K}_0 \mathcal{K}_1}{\mu^2}
\exp\!\left(\frac{c_1^6 M_\rho \mathcal{K}_0}{\mu^2}\right)\right).$$ -/
theorem weighted_vxt_l2_integral_bound (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp ((sol.toLagrangianPressurelessSol.decayRate μ / 8) * s) *
      ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 ≤
      (2 * sol.toLagrangianPressurelessSol.jacobianBound μ / μ) *
        (sol.initialAccelEnergy +
          (sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
            sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy *
            sol.initialAccelEnergy / μ ^ 2) *
            Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
              sol.toLagrangianPressurelessSol.totalMass *
              sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)) := by
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
  let C_vt : ℝ := c₁ ^ 5 * sol.toLagrangianPressurelessSol.totalMass / μ
  let K_exp : ℝ := sol.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
      sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)
  have hc₁_pos : 0 < c₁ := sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
  have hc₂_pos : 0 < c₂ := sol.toLagrangianPressurelessSol.decayRate_pos hμ
  let E₁ : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2
  let E₁' : ℝ → ℝ := fun s ↦
    (-2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / sol.ηx x s)) +
      2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 * sol.vxt x s / sol.ηx x s ^ 2)
  let D₁ : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / sol.ηx x s)
  let H : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2
  have hH_cont : ContinuousOn H (Set.Ici 0) :=
    continuousOn_spatial_integral (sol.vxt_cont.pow 2)
  let W : ℝ → ℝ := fun s ↦ Real.exp ((c₂ / 8) * s) * E₁ s
  let W' : ℝ → ℝ := fun s ↦ Real.exp ((c₂ / 8) * s) * (E₁' s + (c₂ / 8) * E₁ s)
  have hW_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp ((c₂ / 8) * r))
        ((c₂ / 8) * Real.exp ((c₂ / 8) * s)) (Set.Ici 0) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (c₂ / 8)).exp.hasDerivWithinAt
    convert hexp.mul (sol.vt_energy_diff_ineq hμ hs).1 using 1
    dsimp only [W']
    ring
  have hW_diff : DifferentiableOn ℝ W (Set.Ici 0) :=
    fun s hs ↦ (hW_deriv s hs).differentiableWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ici 0) := by
    have hE₁_cont : ContinuousOn E₁ (Set.Ici 0) :=
      fun s hs ↦ (sol.vt_energy_diff_ineq hμ hs).1.continuousWithinAt
    have hD₁_cont : ContinuousOn D₁ (Set.Ici 0) := by
      refine continuousOn_spatial_integral (continuousOn_const.mul
        ((sol.vxt_cont.pow 2).div sol.ηx_cont ?_))
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact (sol.ηx_pos hx hs).ne'
    have hD₂_cont : ContinuousOn
        (fun s ↦ ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 * sol.vxt x s / sol.ηx x s ^ 2))
        (Set.Ici 0) := by
      refine continuousOn_spatial_integral (continuousOn_const.mul
        (((sol.vx_cont.pow 2).mul sol.vxt_cont).div (sol.ηx_cont.pow 2) ?_))
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact pow_ne_zero 2 (sol.ηx_pos hx hs).ne'
    have hE₁'_cont : ContinuousOn E₁' (Set.Ici 0) :=
      (continuousOn_const.mul hD₁_cont).add (continuousOn_const.mul hD₂_cont)
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (hE₁'_cont.add (continuousOn_const.mul hE₁_cont))
  have hftc : ∫ s in (0 : ℝ)..t, W' s = W t - W 0 := by
    have hW_ab : ContinuousOn W [[0, t]] := by
      rw [Set.uIcc_of_le ht]
      exact hW_diff.continuousOn.mono fun _ h ↦ h.1
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hW_ab ?_
      (intIccReg ht (hW'_cont.mono fun _ h ↦ h.1))
    intro s hs
    rw [min_eq_left ht, max_eq_right ht] at hs
    exact (hW_deriv s hs.1.le).mono (Set.Ioi_subset_Ici hs.1.le)
  let G : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    continuousOn_spatial_integral (sol.vx_cont.pow 2)
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (μ / (2 * c₁)) * (Real.exp ((c₂ / 8) * s) * H s) ≤
        C_vt * K_exp * (Real.exp ((c₂ / 2) * s) * G s) - W' s := by
    intro s hs
    have hD_low : (μ / c₁) * H s ≤ D₁ s := by
      have hconst : (μ / c₁) * H s = ∫ x in (-1 : ℝ)..1, μ * (sol.vxt x s ^ 2 / c₁) := by
        dsimp only [H]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro _ _
        ring
      rw [hconst]
      dsimp only [D₁]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccReg (by norm_num) (continuousOn_const.mul
          (((slice_cont sol.vxt_cont hs.1).pow 2).div_const _)))
        (intIccReg (by norm_num) (continuousOn_const.mul
          (((slice_cont sol.vxt_cont hs.1).pow 2).div (slice_cont sol.ηx_cont hs.1)
            fun _ hx ↦ (sol.ηx_pos hx hs.1).ne')))
      intro x hx
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (sol.ηx_pos hx hs.1)
          (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx hs.1).2) hμ.le
    obtain ⟨_, hdiff⟩ := sol.vt_energy_diff_ineq hμ hs.1
    have hE₁_dec : E₁ s ≤ K_exp * Real.exp (-(c₂ / 4) * s) :=
      sol.vt_energy_exp_decay hμ hmom hs.1
    have hC_nonneg : 0 ≤ C_vt := by
      dsimp only [C_vt]
      have := hc₁_pos.le
      have := sol.toLagrangianPressurelessSol.totalMass_pos.le
      positivity
    have hG_nonneg : 0 ≤ G s :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hE₁_nonneg : 0 ≤ E₁ s :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hexp_pos : 0 ≤ Real.exp ((c₂ / 8) * s) := (Real.exp_pos _).le
    have hexp_prod : Real.exp ((c₂ / 8) * s) * Real.exp (-(c₂ / 4) * s) ≤
        Real.exp ((c₂ / 2) * s) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ c₂ * s := mul_nonneg hc₂_pos.le hs.1
      linarith
    have h1 : E₁' s + (c₂ / 8) * E₁ s + (μ / (2 * c₁)) * H s ≤ C_vt * G s * E₁ s := by
      have hhalf : (μ / (2 * c₁)) * H s ≤ (1 / 2 : ℝ) * D₁ s := by
        calc
          (μ / (2 * c₁)) * H s = (1 / 2 : ℝ) * ((μ / c₁) * H s) := by ring
          _ ≤ (1 / 2 : ℝ) * D₁ s := mul_le_mul_of_nonneg_left hD_low (by norm_num)
      have hc2_le : (c₂ / 8) * E₁ s ≤ (c₂ / 4) * E₁ s := by
        have : 0 ≤ c₂ * E₁ s := mul_nonneg hc₂_pos.le hE₁_nonneg
        linarith
      dsimp only [E₁', D₁, C_vt, G, E₁, c₁, c₂] at *
      linarith
    have h2 : Real.exp ((c₂ / 8) * s) * (C_vt * G s * E₁ s) ≤
        C_vt * K_exp * (Real.exp ((c₂ / 2) * s) * G s) := by
      calc
        Real.exp ((c₂ / 8) * s) * (C_vt * G s * E₁ s)
            ≤ Real.exp ((c₂ / 8) * s) * (C_vt * G s * (K_exp * Real.exp (-(c₂ / 4) * s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hE₁_dec (mul_nonneg hC_nonneg hG_nonneg)) hexp_pos
        _ = C_vt * K_exp * G s * (Real.exp ((c₂ / 8) * s) * Real.exp (-(c₂ / 4) * s)) := by ring
        _ ≤ C_vt * K_exp * G s * Real.exp ((c₂ / 2) * s) :=
              mul_le_mul_of_nonneg_left hexp_prod
                (mul_nonneg (mul_nonneg hC_nonneg (mul_nonneg sol.initialAccelEnergy_nonneg
                  (Real.exp_pos _).le)) hG_nonneg)
        _ = C_vt * K_exp * (Real.exp ((c₂ / 2) * s) * G s) := by ring
    dsimp only [W']
    nlinarith
  have hexp8_cont : ContinuousOn (fun s : ℝ ↦ Real.exp ((c₂ / 8) * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hexp2_cont : ContinuousOn (fun s : ℝ ↦ Real.exp ((c₂ / 2) * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hint_rhs_term : IntervalIntegrable
      (fun s : ℝ ↦ C_vt * K_exp * (Real.exp ((c₂ / 2) * s) * G s)) volume 0 t :=
    intIccReg ht ((continuousOn_const.mul (hexp2_cont.mul hG_cont)).mono fun _ h ↦ h.1)
  have hint_mono : ∫ s in (0 : ℝ)..t, (μ / (2 * c₁)) * (Real.exp ((c₂ / 8) * s) * H s) ≤
      ∫ s in (0 : ℝ)..t, (C_vt * K_exp * (Real.exp ((c₂ / 2) * s) * G s) - W' s) :=
    intervalIntegral.integral_mono_on ht
      (intIccReg ht (continuousOn_const.mul ((hexp8_cont.mul hH_cont).mono fun _ h ↦ h.1)))
      (hint_rhs_term.sub (intIccReg ht (hW'_cont.mono fun _ h ↦ h.1))) hstep
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_rhs_term (intIccReg ht (hW'_cont.mono fun _ h ↦ h.1)),
    intervalIntegral.integral_const_mul, hftc] at hint_mono
  have hW_nonneg : 0 ≤ W t := by
    dsimp only [W, E₁]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have hW0 : W 0 = sol.initialAccelEnergy := by
    dsimp only [W, E₁, initialAccelEnergy]
    simp only [mul_zero, Real.exp_zero, one_mul]
  rw [hW0] at hint_mono
  have hw_vx := sol.toLagrangianPressurelessSol.weighted_vx_l2_integral_bound hμ hmom ht
  have hCK_nonneg : 0 ≤ C_vt * K_exp := by
    dsimp only [C_vt, K_exp]
    have := hc₁_pos.le
    have := sol.toLagrangianPressurelessSol.totalMass_pos.le
    have := sol.initialAccelEnergy_nonneg
    positivity
  have hbd2 : (μ / (2 * c₁)) * ∫ s in (0 : ℝ)..t, Real.exp ((c₂ / 8) * s) * H s ≤
      sol.initialAccelEnergy + C_vt * K_exp *
        ((c₁ / μ) * sol.toLagrangianPressurelessSol.initialKineticEnergy) := by
    have hmul_vx := mul_le_mul_of_nonneg_left hw_vx hCK_nonneg
    linarith
  have hcoeff_pos : 0 < μ / (2 * c₁) := div_pos hμ (by linarith)
  have hdiv_res : ∫ s in (0 : ℝ)..t, Real.exp ((c₂ / 8) * s) * H s ≤
      (sol.initialAccelEnergy + C_vt * K_exp *
        ((c₁ / μ) * sol.toLagrangianPressurelessSol.initialKineticEnergy)) / (μ / (2 * c₁)) :=
    (le_div_iff₀' hcoeff_pos).mpr hbd2
  have hsimp : (sol.initialAccelEnergy + C_vt * K_exp *
      ((c₁ / μ) * sol.toLagrangianPressurelessSol.initialKineticEnergy)) / (μ / (2 * c₁)) =
      (2 * c₁ / μ) * (sol.initialAccelEnergy +
        (c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
          sol.toLagrangianPressurelessSol.initialKineticEnergy *
          sol.initialAccelEnergy / μ ^ 2) *
          Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
            sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)) := by
    dsimp only [C_vt, K_exp]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
    field_simp
  rwa [hsimp] at hdiv_res

/-! ### 3. $H^2$ Estimates for $\eta_{xx}$ and $v_{xx}$
(`\label{cnt-vis:108}`–`\label{cnt-vis:111}`) -/

/-- Explicit $L^2$ ceiling $C_{\eta_{xx}}(M_\rho)$ for $\eta_{xx}(t)$ given $|\rho_0(x)| \le M_\rho$
on $[-1, 1]$. -/
@[expose] def etaxxBoundConst (M_rho : ℝ) : ℝ :=
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
  let K_exp : ℝ := sol.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
      sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)
  let C_vx : ℝ := Real.sqrt ((c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) * K_exp)
  let C_vt : ℝ := Real.sqrt K_exp
  ((1 / μ) * (c₁ * Real.sqrt M_rho * C_vt * (8 / c₂))) *
    Real.exp ((1 / μ) * (μ * c₁ * C_vx * (8 / c₂)))

/-- **Explicit uniform $L^2$ bound on $\eta_{xx}(t)$ (`\label{cnt-vis:108}`–`\label{cnt-vis:110}`)**
given $|\rho_0(x)| \le M_\rho$ on $[-1, 1]$. -/
theorem etaxx_l2_bound_of_rho_le (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0)
    {M_rho : ℝ} (hM_rho_nonneg : 0 ≤ M_rho)
    (hM_rho_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ρ₀ x| ≤ M_rho)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, sol.ηxx x t ^ 2 ≤ (sol.etaxxBoundConst M_rho) ^ 2 := by
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
  have hc₁_pos : 0 < c₁ := sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
  have hc₂_pos : 0 < c₂ := sol.toLagrangianPressurelessSol.decayRate_pos hμ
  let C_vx : ℝ := Real.sqrt ((c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
    (sol.initialAccelEnergy *
      Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
        sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)))
  let C_vt : ℝ := Real.sqrt (sol.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
      sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2))
  let α : ℝ → ℝ := fun s ↦ μ * c₁ * C_vx * Real.exp (-(c₂ / 8) * s)
  let β : ℝ → ℝ := fun s ↦ c₁ * Real.sqrt M_rho * C_vt * Real.exp (-(c₂ / 8) * s)
  let I_α : ℝ := (1 / μ) * (μ * c₁ * C_vx * (8 / c₂))
  let I_β : ℝ := (1 / μ) * (c₁ * Real.sqrt M_rho * C_vt * (8 / c₂))
  change ∫ x in (-1 : ℝ)..1, sol.ηxx x t ^ 2 ≤ (I_β * Real.exp I_α) ^ 2
  let F : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, sol.ηxx x s ^ 2
  let F' : ℝ → ℝ := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, sol.ηxx x s * sol.vxx x s
  have hF_deriv : ∀ s ≥ 0, HasDerivWithinAt F (F' s) (Set.Ici 0) s := by
    intro s hs
    have h1_cont : ∀ r ≥ 0, ContinuousOn (fun x ↦ sol.ηxx x r ^ 2) (Set.Icc (-1) 1) :=
      fun _ hr ↦ (slice_cont sol.ηxx_cont hr).pow 2
    have h2_cont : ContinuousOn (fun r x ↦ 2 * sol.ηxx x r * sol.vxx x r).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_const.mul (swap_cont sol.ηxx_cont)).mul (swap_cont sol.vxx_cont)
    have hd : ∀ r ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun q ↦ sol.ηxx x q ^ 2)
          (2 * sol.ηxx x r * sol.vxx x r) (Set.Ici 0) r := by
      intro r hr x hx
      convert HasDerivWithinAt.pow (sol.hasDerivWithinAt_ηxx_t hx hr) 2 using 1
      ring
    convert hasDerivWithinAt_integral_Icc h1_cont h2_cont hd hs using 1
    dsimp only [F']
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro _ _
    ring
  have hF_nonneg : ∀ s ≥ 0, 0 ≤ F s :=
    fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hβ_cont : ContinuousOn β (Set.Ici 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hα_nonneg : ∀ s ≥ 0, 0 ≤ α s := fun _ _ ↦ by
    dsimp only [α]
    positivity
  have hβ_nonneg : ∀ s ≥ 0, 0 ≤ β s := fun _ _ ↦ by
    dsimp only [β]
    positivity
  have h_eps : ∀ ε > 0, Real.sqrt (F t) ≤
      (ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) := by
    intro ε hε
    let Y : ℝ → ℝ := fun s ↦ Real.sqrt (F s + ε ^ 2)
    let Y' : ℝ → ℝ := fun s ↦ (∫ x in (-1 : ℝ)..1, sol.ηxx x s * sol.vxx x s) / Y s
    have hY_pos : ∀ s ≥ 0, 0 < Y s := fun s hs ↦
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hF_nonneg s hs) (sq_pos_of_pos hε))
    have hY_sq : ∀ s ≥ 0, Y s ^ 2 = F s + ε ^ 2 := fun s hs ↦
      Real.sq_sqrt (add_nonneg (hF_nonneg s hs) (sq_nonneg ε))
    have hY_deriv : ∀ s ≥ 0, HasDerivWithinAt Y (Y' s) (Set.Ici 0) s := by
      intro s hs
      have hne : F s + ε ^ 2 ≠ 0 := by
        have := hF_nonneg s hs
        positivity
      convert HasDerivWithinAt.sqrt ((hF_deriv s hs).add_const (ε ^ 2)) hne using 1
      dsimp only [Y', Y, F']
      field_simp
    have hY_ineq : ∀ s ≥ 0, μ * (Y s * Y' s) ≤ α s * Y s ^ 2 + β s * Y s := by
      intro s hs
      have hYs := hY_pos s hs
      have hmul : μ * (Y s * Y' s) =
          ∫ x in (-1 : ℝ)..1, sol.ηxx x s * (μ * sol.vxx x s) := by
        dsimp only [Y']
        have hY_ne : Y s ≠ 0 := hYs.ne'
        have h1 : μ * (Y s * ((∫ x in (-1 : ℝ)..1, sol.ηxx x s * sol.vxx x s) / Y s)) =
            μ * ∫ x in (-1 : ℝ)..1, sol.ηxx x s * sol.vxx x s := by field_simp
        rw [h1, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro _ _
        ring
      rw [hmul]
      have hrewrite : ∫ x in (-1 : ℝ)..1, sol.ηxx x s * (μ * sol.vxx x s) =
          (∫ x in (-1 : ℝ)..1, μ * (sol.vx x s / sol.ηx x s) * sol.ηxx x s ^ 2) +
            ∫ x in (-1 : ℝ)..1, sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s) := by
        have hint_a : IntervalIntegrable
            (fun x ↦ μ * (sol.vx x s / sol.ηx x s) * sol.ηxx x s ^ 2) volume (-1) 1 :=
          intIccReg (by norm_num) ((continuousOn_const.mul
            ((slice_cont sol.vx_cont hs).div (slice_cont sol.ηx_cont hs)
              fun _ hx ↦ (sol.ηx_pos hx hs).ne')).mul ((slice_cont sol.ηxx_cont hs).pow 2))
        have hint_b : IntervalIntegrable
            (fun x ↦ sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s)) volume (-1) 1 :=
          intIccReg (by norm_num) ((slice_cont sol.ηxx_cont hs).mul
            ((sol.ρ₀_cont.mul (slice_cont sol.vt_cont hs)).mul (slice_cont sol.ηx_cont hs)))
        rw [← intervalIntegral.integral_add hint_a hint_b]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hpde := sol.pde hx hs
        have hη_ne : sol.ηx x s ≠ 0 := (sol.ηx_pos hx hs).ne'
        have hmul_pde : ρ₀ x * sol.vt x s * sol.ηx x s =
            μ * sol.vxx x s - μ * (sol.vx x s * sol.ηxx x s / sol.ηx x s) := by
          rw [hpde]
          field_simp
        calc
          sol.ηxx x s * (μ * sol.vxx x s)
              = sol.ηxx x s * (μ * (sol.vx x s * sol.ηxx x s / sol.ηx x s) +
                  ρ₀ x * sol.vt x s * sol.ηx x s) := by
                rw [hmul_pde]
                ring
          _ = μ * (sol.vx x s / sol.ηx x s) * sol.ηxx x s ^ 2 +
                sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s) := by ring
      rw [hrewrite]
      have hterm1 : ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s / sol.ηx x s) * sol.ηxx x s ^ 2 ≤
          α s * Y s ^ 2 := by
        have hvx_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.vx x s| ≤ C_vx * Real.exp (-(c₂ / 8) * s) := by
          intro x hx
          have hsq := sol.vx_sq_exp_decay hμ hmom hx hs
          have hrew_sq : (C_vx * Real.exp (-(c₂ / 8) * s)) ^ 2 =
              (c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) *
                (sol.initialAccelEnergy *
                  Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
                    sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)) *
                Real.exp (-(c₂ / 4) * s) := by
            dsimp only [C_vx, c₁, c₂]
            rw [mul_pow, Real.sq_sqrt (by
              have := hc₁_pos.le
              have := sol.toLagrangianPressurelessSol.totalMass_pos.le
              have := sol.initialAccelEnergy_nonneg
              positivity), ← Real.exp_nat_mul]
            have hexp_eq :
                Real.exp ((2 : ℕ) * (-(c₂ / 8) * s)) = Real.exp (-(c₂ / 4) * s) := by
              congr 1
              push_cast
              ring
            rw [hexp_eq]
          rw [← hrew_sq] at hsq
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
            (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
        calc
          ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s / sol.ηx x s) * sol.ηxx x s ^ 2
              ≤ ∫ x in (-1 : ℝ)..1, α s * sol.ηxx x s ^ 2 := by
                apply intervalIntegral.integral_mono_on (by norm_num)
                  (intIccReg (by norm_num) ((continuousOn_const.mul
                    ((slice_cont sol.vx_cont hs).div (slice_cont sol.ηx_cont hs)
                      fun _ hx ↦ (sol.ηx_pos hx hs).ne')).mul
                    ((slice_cont sol.ηxx_cont hs).pow 2)))
                  (intIccReg (by norm_num) (continuousOn_const.mul
                    ((slice_cont sol.ηxx_cont hs).pow 2)))
                intro x hx
                simp only [Pi.mul_apply, Pi.pow_apply]
                have hη_low : c₁⁻¹ ≤ sol.ηx x s :=
                  (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx hs).1
                have hη_pos := sol.ηx_pos hx hs
                have hinv_le : (sol.ηx x s)⁻¹ ≤ c₁ := by
                  rw [inv_le_comm₀ hη_pos hc₁_pos]
                  exact hη_low
                have hvx_le : sol.vx x s ≤ C_vx * Real.exp (-(c₂ / 8) * s) :=
                  (abs_le.mp (hvx_bd x hx)).2
                have hpos_rhs : 0 ≤ C_vx * Real.exp (-(c₂ / 8) * s) :=
                  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
                have hprod : (sol.ηx x s)⁻¹ * sol.vx x s ≤
                    c₁ * (C_vx * Real.exp (-(c₂ / 8) * s)) := by
                  nlinarith [inv_nonneg.mpr hη_pos.le]
                have hratio : μ * (sol.vx x s / sol.ηx x s) ≤ α s := by
                  dsimp only [α]
                  have heq_l : μ * (sol.vx x s / sol.ηx x s) =
                      μ * ((sol.ηx x s)⁻¹ * sol.vx x s) := by ring
                  have heq_r : μ * c₁ * C_vx * Real.exp (-(c₂ / 8) * s) =
                      μ * (c₁ * (C_vx * Real.exp (-(c₂ / 8) * s))) := by ring
                  rw [heq_l, heq_r]
                  exact mul_le_mul_of_nonneg_left hprod hμ.le
                exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = α s * F s := intervalIntegral.integral_const_mul _ _
          _ ≤ α s * Y s ^ 2 := by
                rw [hY_sq s hs]
                exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (hα_nonneg s hs)
      have hterm2 : ∫ x in (-1 : ℝ)..1, sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s) ≤
          β s * Y s := by
        have hcs := sq_integral_mul_le_integral_sq_mul (by norm_num)
          (slice_cont sol.ηxx_cont hs)
          ((sol.ρ₀_cont.mul (slice_cont sol.vt_cont hs)).mul (slice_cont sol.ηx_cont hs))
        have hsrc_bd : ∫ x in (-1 : ℝ)..1, (ρ₀ x * sol.vt x s * sol.ηx x s) ^ 2 ≤ β s ^ 2 := by
          calc
            ∫ x in (-1 : ℝ)..1, (ρ₀ x * sol.vt x s * sol.ηx x s) ^ 2
                ≤ ∫ x in (-1 : ℝ)..1, (c₁ ^ 2 * M_rho) * (ρ₀ x * sol.vt x s ^ 2) := by
                  apply intervalIntegral.integral_mono_on (by norm_num)
                    (intIccReg (by norm_num) (((sol.ρ₀_cont.mul (slice_cont sol.vt_cont hs)).mul
                      (slice_cont sol.ηx_cont hs)).pow 2))
                    (intIccReg (by norm_num) (continuousOn_const.mul
                      (sol.ρ₀_cont.mul ((slice_cont sol.vt_cont hs).pow 2))))
                  intro x hx
                  simp only [Pi.mul_apply, Pi.pow_apply]
                  have hρ_pos := (sol.ρ₀_pos hx).le
                  have hρ_le : ρ₀ x ≤ M_rho := by
                    have := hM_rho_bd x hx
                    rwa [abs_of_nonneg hρ_pos] at this
                  have hη_pos := (sol.ηx_pos hx hs).le
                  have hη_le : sol.ηx x s ≤ c₁ :=
                    (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx hs).2
                  have hη_sq : sol.ηx x s ^ 2 ≤ c₁ ^ 2 := by nlinarith
                  calc
                    (ρ₀ x * sol.vt x s * sol.ηx x s) ^ 2
                        = (sol.ηx x s ^ 2 * ρ₀ x) * (ρ₀ x * sol.vt x s ^ 2) := by ring
                    _ ≤ (c₁ ^ 2 * M_rho) * (ρ₀ x * sol.vt x s ^ 2) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul hη_sq hρ_le hρ_pos (sq_nonneg c₁))
                            (mul_nonneg hρ_pos (sq_nonneg _))
            _ = (c₁ ^ 2 * M_rho) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2 :=
                  intervalIntegral.integral_const_mul _ _
            _ ≤ (c₁ ^ 2 * M_rho) * (C_vt ^ 2 * Real.exp (-(c₂ / 4) * s)) := by
                  have hdec := sol.vt_energy_exp_decay hμ hmom hs
                  have hCvt_sq : C_vt ^ 2 = sol.initialAccelEnergy *
                      Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
                        sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) :=
                    Real.sq_sqrt (mul_nonneg sol.initialAccelEnergy_nonneg (Real.exp_pos _).le)
                  rw [hCvt_sq]
                  exact mul_le_mul_of_nonneg_left hdec (mul_nonneg (sq_nonneg c₁) hM_rho_nonneg)
            _ = β s ^ 2 := by
                  dsimp only [β]
                  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM_rho_nonneg, ← Real.exp_nat_mul]
                  have hexp_eq :
                      Real.exp (-(c₂ / 4) * s) = Real.exp ((2 : ℕ) * (-(c₂ / 8) * s)) := by
                    congr 1
                    push_cast
                    ring
                  rw [hexp_eq]
                  ring
        have hsq : (∫ x in (-1 : ℝ)..1, sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s)) ^ 2 ≤
            (β s * Y s) ^ 2 := by
          rw [mul_pow, hY_sq s hs]
          calc
            (∫ x in (-1 : ℝ)..1, sol.ηxx x s * (ρ₀ x * sol.vt x s * sol.ηx x s)) ^ 2
                ≤ F s * ∫ x in (-1 : ℝ)..1, (ρ₀ x * sol.vt x s * sol.ηx x s) ^ 2 := hcs
            _ ≤ (F s + ε ^ 2) * β s ^ 2 :=
                  mul_le_mul (by linarith [sq_nonneg ε]) hsrc_bd
                    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
                    (by linarith [hF_nonneg s hs, sq_nonneg ε])
            _ = β s ^ 2 * (F s + ε ^ 2) := by ring
        exact (abs_le.mp (abs_le.mpr (abs_le_of_sq_le_sq' hsq
          (mul_nonneg (hβ_nonneg s hs) hYs.le)))).2
      linarith
    have hgr := sqrt_gronwall_of_deriv_sq_le hμ (fun s hs ↦ (hY_pos s hs).le) hY_deriv
      hα_cont hβ_cont hα_nonneg hβ_nonneg hY_ineq ht
    have hY0 : Y 0 = ε := by
      dsimp only [Y, F]
      have h0 : ∫ x in (-1 : ℝ)..1, sol.ηxx x 0 ^ 2 = 0 := by
        have hcongr : ∫ x in (-1 : ℝ)..1, sol.ηxx x 0 ^ 2 = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by norm_num)] at hx
          dsimp only
          rw [sol.ηxx_init hx]
          ring
        rw [hcongr]
        simp
      rw [h0, zero_add]
      exact Real.sqrt_sq hε.le
    rw [hY0] at hgr
    have hF_le_Y : Real.sqrt (F t) ≤ Y t :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    exact hF_le_Y.trans hgr
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s))
      (𝓝[>] 0)
      (𝓝 (((1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s))) := by
    have hc : Continuous (fun ε : ℝ ↦
        (ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) := by
      fun_prop
    simpa only [zero_add] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsqrt_le : Real.sqrt (F t) ≤
      ((1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)
  have hint_exp8 : ∫ s in (0 : ℝ)..t, Real.exp (-(c₂ / 8) * s) ≤ 8 / c₂ := by
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(c₂ / 8) * s)) (Set.Icc 0 t) :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id (s := Set.Ici (0 : ℝ))))).mono fun _ h ↦ h.1
    have hexp_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(c₂ / 8) * s)) volume 0 t :=
      intIccReg ht hexp_cont
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ -(8 / c₂) * Real.exp (-(c₂ / 8) * r))
          (Real.exp (-(c₂ / 8) * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₂ / 8) * r))
          (-(c₂ / 8) * Real.exp (-(c₂ / 8) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(c₂ / 8))).exp
      convert hexp.const_mul (-(8 / c₂)) using 1
      have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hexp_int]
    simp only [mul_zero, Real.exp_zero]
    have hpos : 0 ≤ (8 / c₂) * Real.exp (-(c₂ / 8) * t) := by positivity
    linarith
  have hint_α_le : (1 / μ) * ∫ s in (0 : ℝ)..t, α s ≤ I_α := by
    dsimp only [α, I_α]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_exp8 (by positivity))
      (by positivity)
  have hint_β_le : (1 / μ) * ∫ s in (0 : ℝ)..t, β s ≤ I_β := by
    dsimp only [β, I_β]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_exp8 (by positivity))
      (by positivity)
  have hsqrt_bd : Real.sqrt (F t) ≤ I_β * Real.exp I_α := by
    calc
      Real.sqrt (F t)
          ≤ ((1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) :=
            hsqrt_le
      _ ≤ I_β * Real.exp I_α :=
            mul_le_mul hint_β_le (Real.exp_le_exp.mpr hint_α_le)
              (Real.exp_pos _).le (by dsimp only [I_β]; positivity)
  have hsq_bd : Real.sqrt (F t) ^ 2 ≤ (I_β * Real.exp I_α) ^ 2 := by
    have h0 := Real.sqrt_nonneg (F t)
    nlinarith
  rwa [Real.sq_sqrt (hF_nonneg t ht)] at hsq_bd

/-- **Uniform $L^2$ bound on $\eta_{xx}(t)$ (`\label{cnt-vis:108}`–`\label{cnt-vis:110}`)** -/
theorem etaxx_l2_bound (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) :
    ∃ C_eta : ℝ, 0 ≤ C_eta ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, sol.ηxx x t ^ 2 ≤ C_eta ^ 2 := by
  obtain ⟨M_rho, hM_rho_nonneg, hM_rho_bd⟩ := sup_norm_bound_on_Icc sol.ρ₀_cont
  have hc₁_pos : 0 < sol.toLagrangianPressurelessSol.jacobianBound μ :=
    sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
  have hc₂_pos : 0 < sol.toLagrangianPressurelessSol.decayRate μ :=
    sol.toLagrangianPressurelessSol.decayRate_pos hμ
  have hnn : 0 ≤ sol.etaxxBoundConst M_rho := by
    rw [etaxxBoundConst]
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (div_nonneg (by norm_num) hc₂_pos.le))) (Real.exp_pos _).le
  exact ⟨sol.etaxxBoundConst M_rho, hnn,
    fun ht ↦ sol.etaxx_l2_bound_of_rho_le hμ hmom hM_rho_nonneg hM_rho_bd ht⟩

/-- Explicit prefactor $C_{v_{xx}}(M_\rho)$ for $\|v_{xx}(t)\|_{L^2}^2$ given
$|\rho_0(x)| \le M_\rho$ on $[-1, 1]$. -/
@[expose] def vxxDecayConst (M_rho : ℝ) : ℝ :=
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let K_exp : ℝ := sol.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
      sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)
  let K_vx : ℝ := (c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) * K_exp
  2 * c₁ ^ 2 * K_vx * (sol.etaxxBoundConst M_rho) ^ 2 +
    (2 * c₁ ^ 4 * M_rho / μ ^ 2) * K_exp

/-- **Explicit $L^2$ exponential decay of $v_{xx}(t)$** given
$|\rho_0(x)| \le M_\rho$ on $[-1, 1]$. -/
theorem vxx_l2_exp_decay_of_rho_le (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0)
    {M_rho : ℝ} (hM_rho_nonneg : 0 ≤ M_rho)
    (hM_rho_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ρ₀ x| ≤ M_rho)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, sol.vxx x t ^ 2 ≤
      sol.vxxDecayConst M_rho *
        Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t) := by
  let c₁ : ℝ := sol.toLagrangianPressurelessSol.jacobianBound μ
  let c₂ : ℝ := sol.toLagrangianPressurelessSol.decayRate μ
  have hc₁_pos : 0 < c₁ := sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
  let C_eta : ℝ := sol.etaxxBoundConst M_rho
  have hC_eta_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ x in (-1 : ℝ)..1, sol.ηxx x s ^ 2 ≤ C_eta ^ 2 :=
    fun hs ↦ sol.etaxx_l2_bound_of_rho_le hμ hmom hM_rho_nonneg hM_rho_bd hs
  let K_exp : ℝ := sol.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * sol.toLagrangianPressurelessSol.totalMass *
      sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2)
  let K_vx : ℝ := (c₁ ^ 2 * sol.toLagrangianPressurelessSol.totalMass / μ ^ 2) * K_exp
  change ∫ x in (-1 : ℝ)..1, sol.vxx x t ^ 2 ≤
    (2 * c₁ ^ 2 * K_vx * C_eta ^ 2 + (2 * c₁ ^ 4 * M_rho / μ ^ 2) * K_exp) *
      Real.exp (-(c₂ / 4) * t)
  have hpoint : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      sol.vxx x t ^ 2 ≤ 2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2 +
        2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2 := by
    intro x hx
    have hpde := sol.pde hx ht
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hη_ne : sol.ηx x t ≠ 0 := (sol.ηx_pos hx ht).ne'
    have hmul : ρ₀ x * sol.vt x t * sol.ηx x t =
        μ * sol.vxx x t - μ * (sol.vx x t * sol.ηxx x t / sol.ηx x t) := by
      rw [hpde]; field_simp
    have hμvxx : μ * sol.vxx x t =
        μ * (sol.vx x t * sol.ηxx x t / sol.ηx x t) + ρ₀ x * sol.vt x t * sol.ηx x t := by
      linarith
    have hvxx_eq : sol.vxx x t =
        (sol.vx x t / sol.ηx x t) * sol.ηxx x t + (ρ₀ x * sol.vt x t * sol.ηx x t / μ) := by
      calc
        sol.vxx x t = (μ * sol.vxx x t) / μ := by field_simp
        _ = (sol.vx x t / sol.ηx x t) * sol.ηxx x t +
              (ρ₀ x * sol.vt x t * sol.ηx x t / μ) := by rw [hμvxx]; field_simp
    rw [hvxx_eq]
    nlinarith [sq_nonneg ((sol.vx x t / sol.ηx x t) * sol.ηxx x t -
      (ρ₀ x * sol.vt x t * sol.ηx x t / μ))]
  calc
    ∫ x in (-1 : ℝ)..1, sol.vxx x t ^ 2
        ≤ ∫ x in (-1 : ℝ)..1, (2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2 +
            2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intIccReg (by norm_num) ((slice_cont sol.vxx_cont ht).pow 2))
            (intIccReg (by norm_num)
              ((continuousOn_const.mul (((slice_cont sol.vx_cont ht).div (slice_cont sol.ηx_cont ht)
                fun _ hx ↦ (sol.ηx_pos hx ht).ne').pow 2)).mul ((slice_cont sol.ηxx_cont ht).pow 2)
                |>.add (continuousOn_const.mul ((((sol.ρ₀_cont.mul (slice_cont sol.vt_cont ht)).mul
                  (slice_cont sol.ηx_cont ht)).div_const μ).pow 2)))) hpoint
    _ = (∫ x in (-1 : ℝ)..1, 2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2) +
          ∫ x in (-1 : ℝ)..1, 2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2 :=
          intervalIntegral.integral_add
            (intIccReg (by norm_num) ((continuousOn_const.mul
              (((slice_cont sol.vx_cont ht).div (slice_cont sol.ηx_cont ht)
                fun _ hx ↦ (sol.ηx_pos hx ht).ne').pow 2)).mul
                ((slice_cont sol.ηxx_cont ht).pow 2)))
            (intIccReg (by norm_num) (continuousOn_const.mul
              ((((sol.ρ₀_cont.mul (slice_cont sol.vt_cont ht)).mul
                (slice_cont sol.ηx_cont ht)).div_const μ).pow 2)))
    _ ≤ (2 * c₁ ^ 2 * K_vx * C_eta ^ 2 + (2 * c₁ ^ 4 * M_rho / μ ^ 2) * K_exp) *
          Real.exp (-(c₂ / 4) * t) := by
          have ht1 : ∫ x in (-1 : ℝ)..1, 2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2 ≤
              (2 * c₁ ^ 2 * K_vx * C_eta ^ 2) * Real.exp (-(c₂ / 4) * t) := by
            calc
              ∫ x in (-1 : ℝ)..1, 2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2
                  ≤ ∫ x in (-1 : ℝ)..1,
                      (2 * c₁ ^ 2 * K_vx * Real.exp (-(c₂ / 4) * t)) * sol.ηxx x t ^ 2 := by
                    apply intervalIntegral.integral_mono_on (by norm_num)
                      (intIccReg (by norm_num) ((continuousOn_const.mul
                        (((slice_cont sol.vx_cont ht).div (slice_cont sol.ηx_cont ht)
                          fun _ hx ↦ (sol.ηx_pos hx ht).ne').pow 2)).mul
                        ((slice_cont sol.ηxx_cont ht).pow 2)))
                      (intIccReg (by norm_num) (continuousOn_const.mul
                        ((slice_cont sol.ηxx_cont ht).pow 2)))
                    intro x hx
                    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
                    have hη_pos := sol.ηx_pos hx ht
                    have hinv_le : (sol.ηx x t)⁻¹ ≤ c₁ := (inv_le_comm₀ hη_pos hc₁_pos).mpr
                      (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx ht).1
                    have hinv_sq : ((sol.ηx x t)⁻¹) ^ 2 ≤ c₁ ^ 2 := by
                      nlinarith [inv_nonneg.mpr hη_pos.le]
                    have hratio_sq : (sol.vx x t / sol.ηx x t) ^ 2 ≤
                        c₁ ^ 2 * (K_vx * Real.exp (-(c₂ / 4) * t)) := by
                      rw [div_eq_mul_inv, mul_pow, mul_comm]
                      exact mul_le_mul hinv_sq (sol.vx_sq_exp_decay hμ hmom hx ht)
                        (sq_nonneg _) (sq_nonneg c₁)
                    calc
                      2 * (sol.vx x t / sol.ηx x t) ^ 2 * sol.ηxx x t ^ 2
                          ≤ 2 * (c₁ ^ 2 * (K_vx * Real.exp (-(c₂ / 4) * t))) * sol.ηxx x t ^ 2 :=
                            mul_le_mul_of_nonneg_right
                              (mul_le_mul_of_nonneg_left hratio_sq (by norm_num)) (sq_nonneg _)
                      _ = (2 * c₁ ^ 2 * K_vx * Real.exp (-(c₂ / 4) * t)) * sol.ηxx x t ^ 2 := by
                            ring
              _ = (2 * c₁ ^ 2 * K_vx * Real.exp (-(c₂ / 4) * t)) *
                    ∫ x in (-1 : ℝ)..1, sol.ηxx x t ^ 2 := intervalIntegral.integral_const_mul _ _
              _ ≤ (2 * c₁ ^ 2 * K_vx * Real.exp (-(c₂ / 4) * t)) * C_eta ^ 2 :=
                    mul_le_mul_of_nonneg_left (hC_eta_bd ht) (by
                      have := hc₁_pos.le; have := sol.toLagrangianPressurelessSol.totalMass_pos.le
                      have := sol.initialAccelEnergy_nonneg; dsimp only [K_vx, K_exp]; positivity)
              _ = (2 * c₁ ^ 2 * K_vx * C_eta ^ 2) * Real.exp (-(c₂ / 4) * t) := by ring
          have ht2 : ∫ x in (-1 : ℝ)..1, 2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2 ≤
              ((2 * c₁ ^ 4 * M_rho / μ ^ 2) * K_exp) * Real.exp (-(c₂ / 4) * t) := by
            calc
              ∫ x in (-1 : ℝ)..1, 2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2
                  ≤ ∫ x in (-1 : ℝ)..1,
                      (2 * c₁ ^ 4 * M_rho / μ ^ 2) * (ρ₀ x * sol.vt x t ^ 2) := by
                    apply intervalIntegral.integral_mono_on (by norm_num)
                      (intIccReg (by norm_num) (continuousOn_const.mul
                        ((((sol.ρ₀_cont.mul (slice_cont sol.vt_cont ht)).mul
                          (slice_cont sol.ηx_cont ht)).div_const μ).pow 2)))
                      (intIccReg (by norm_num) (continuousOn_const.mul
                        (sol.ρ₀_cont.mul ((slice_cont sol.vt_cont ht).pow 2))))
                    intro x hx
                    simp only [Pi.mul_apply, Pi.pow_apply]
                    have hρ_pos := (sol.ρ₀_pos hx).le
                    have hρ_le : ρ₀ x ≤ M_rho := abs_of_nonneg hρ_pos ▸ hM_rho_bd x hx
                    have hη_pos := (sol.ηx_pos hx ht).le
                    have hη_le := (sol.toLagrangianPressurelessSol.jacobian_bounds hμ hx ht).2
                    have h1 : 1 ≤ c₁ := sol.toLagrangianPressurelessSol.one_le_jacobianBound hμ
                    have hη_pow4 : sol.ηx x t ^ 2 ≤ c₁ ^ 4 := by
                      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ c₁ ^ 2 by nlinarith)
                        (sq_nonneg c₁)]
                    calc
                      2 * (ρ₀ x * sol.vt x t * sol.ηx x t / μ) ^ 2
                          = (2 * sol.ηx x t ^ 2 * ρ₀ x / μ ^ 2) * (ρ₀ x * sol.vt x t ^ 2) := by
                              ring
                      _ ≤ (2 * c₁ ^ 4 * M_rho / μ ^ 2) * (ρ₀ x * sol.vt x t ^ 2) :=
                            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                              (mul_le_mul (by linarith) hρ_le hρ_pos (by positivity))
                              (sq_nonneg μ)) (mul_nonneg hρ_pos (sq_nonneg _))
              _ = (2 * c₁ ^ 4 * M_rho / μ ^ 2) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
                    intervalIntegral.integral_const_mul _ _
              _ ≤ (2 * c₁ ^ 4 * M_rho / μ ^ 2) * (K_exp * Real.exp (-(c₂ / 4) * t)) :=
                    mul_le_mul_of_nonneg_left (sol.vt_energy_exp_decay hμ hmom ht) (by positivity)
              _ = ((2 * c₁ ^ 4 * M_rho / μ ^ 2) * K_exp) * Real.exp (-(c₂ / 4) * t) := by ring
          linarith

/-- **$L^2$ exponential decay of $v_{xx}(t)$** -/
theorem vxx_l2_exp_decay (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) :
    ∃ C_vxx : ℝ, 0 ≤ C_vxx ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, sol.vxx x t ^ 2 ≤
        C_vxx * Real.exp (-(sol.toLagrangianPressurelessSol.decayRate μ / 4) * t) := by
  obtain ⟨M_rho, hM_rho_nonneg, hM_rho_bd⟩ := sup_norm_bound_on_Icc sol.ρ₀_cont
  have hc₁_pos : 0 < sol.toLagrangianPressurelessSol.jacobianBound μ :=
    sol.toLagrangianPressurelessSol.jacobianBound_pos hμ
  have hmass_nn := sol.toLagrangianPressurelessSol.totalMass_pos.le
  have hacc_nn := sol.initialAccelEnergy_nonneg
  have hKexp_nn : 0 ≤ sol.initialAccelEnergy *
      Real.exp ((sol.toLagrangianPressurelessSol.jacobianBound μ ^ 6 *
        sol.toLagrangianPressurelessSol.totalMass *
        sol.toLagrangianPressurelessSol.initialKineticEnergy) / μ ^ 2) :=
    mul_nonneg hacc_nn (Real.exp_pos _).le
  have hnn : 0 ≤ sol.vxxDecayConst M_rho := by
    rw [vxxDecayConst]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₁_pos.le 2))
        (mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hc₁_pos.le 2) hmass_nn) (sq_nonneg μ))
          hKexp_nn)) (sq_nonneg _))
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₁_pos.le 4))
        hM_rho_nonneg) (sq_nonneg μ)) hKexp_nn)
  exact ⟨sol.vxxDecayConst M_rho, hnn,
    fun ht ↦ sol.vxx_l2_exp_decay_of_rho_le hμ hmom hM_rho_nonneg hM_rho_bd ht⟩

end LagrangianPressurelessRegularSol

/-- Uniformly translating constant-density flow as a concrete global solution of
`LagrangianPressurelessRegularSol`. -/
def uniformTranslatingLagrangianRegularSol (μ ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    LagrangianPressurelessRegularSol μ (fun _ ↦ ρ_c) (fun _ ↦ u_c) where
  η x t := x + u_c * t
  ηx _ _ := 1
  ηxx _ _ := 0
  v _ _ := u_c
  vx _ _ := 0
  vxx _ _ := 0
  vt _ _ := 0
  vxt _ _ := 0
  ρ₀_cont := continuousOn_const
  ρ₀_pos _ := hρ
  v₀_cont := continuousOn_const
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const
  ηxx_cont := continuousOn_const
  v_cont := continuousOn_const
  vx_cont := continuousOn_const
  vxx_cont := continuousOn_const
  vt_cont := continuousOn_const
  vxt_cont := continuousOn_const
  hasDerivAt_η_x := fun {t} _ {x} _ ↦ by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 1
  hasDerivAt_v_x := fun {_} _ {x} _ ↦ hasDerivAt_const x u_c
  hasDerivAt_vx_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 0
  hasDerivAt_vt_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 0
  hasDerivWithinAt_η_t := fun {x} _ {t} _ ↦ by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 1
  hasDerivWithinAt_ηxx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0
  hasDerivWithinAt_v_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) u_c
  hasDerivWithinAt_vx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0
  ηx_pos := fun {_} _ {_} _ ↦ zero_lt_one
  η_init := fun {x} _ ↦ by simp
  ηx_init _ := rfl
  ηxx_init _ := rfl
  v_init _ := rfl
  bc_left _ := rfl
  bc_right _ := rfl
  bc_dt_left _ := rfl
  bc_dt_right _ := rfl
  pde := fun {_} _ {_} _ ↦ by ring
  vtt _ _ := 0
  vtt_cont := continuousOn_const
  hasDerivWithinAt_vt_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0

end Papers.arxiv_2504_05130

