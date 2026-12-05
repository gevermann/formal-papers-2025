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
public import Papers.arxiv_2504_05130.PressurelessEulerian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness, Free-Boundary Reconstruction, and Uniform Theorem 1 for Pressureless Flow

Formalization of classical solution uniqueness, Lagrangian-to-Eulerian free-boundary
bijectivity, and the sublevel-uniform **Theorem 1** (`\label{thm:pressureless}`, Remark 1(ii))
of Xin Liu,
*Viscous pressureless flows with free boundary in one space dimension: The constant viscosity
case*, `arXiv:2504.05130`.

## Main Theorems

- `LagrangianPressurelessSol.eta_strictMonoOn` & `LagrangianPressurelessSol.eta_bijOn_Icc`:
  Every global Lagrangian solution induces a strictly increasing free-boundary diffeomorphism
  $x \mapsto \eta(x, t)$ from $[-1, 1]$ onto $[\eta(-1, t), \eta(1, t)]$.
- `LagrangianPressurelessSol.unique`: Classical uniqueness of global Lagrangian solutions
  $(\eta, v)$ for given $(\rho_0, v_0)$ via a Grönwall energy difference inequality.
- `EulerianPressurelessSol.unique_of_trajectory`: Uniqueness of global Eulerian free-boundary
  solutions $(a(t), b(t), \rho, u)$ sharing initial data on $[-1, 1]$.
- `thm_pressureless_uniform`: **Uniform Theorem 1**: there exists a
  single constant $C > 0$ depending only on the sublevel bounds $(\mu, \rho_{\min}, \rho_{\max},
  E_{\max}, M_{u_y})$ — quantified *before* $(a, b, \rho, u, \mathrm{sol}, \mathrm{tr},
  \mathfrak{E}_0)$ and with no division by $\mathfrak{E}_0$ — controlling asymptotic domain length
  convergence `\eqref{asmpt:pressureless}` and the strict global energy/dissipation bound
  `\eqref{ene:total-pressureless}` ($< C\,\mathfrak{E}_0$).
- `LagrangianTrajectoryMap.thm_pressureless`: Per-solution corollary of `thm_pressureless_uniform`.
- `EulerianPressurelessSol.thm_pressureless_general` &
  `inhomogeneousTranslating_satisfies_thm1`: General-momentum version via Galilean invariance
  (Remark 1(ii)), instantiated on the spatially inhomogeneous moving-boundary flow
  `inhomogeneousTranslatingEulerianSol`.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccUt {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceUt {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma sliceDom {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩

private lemma sup_bound_Icc_ut {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc α β, |f x| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨α, Set.left_mem_Icc.mpr hab⟩ hf.norm
  exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ by simpa using hx₀ hx⟩

/-! ### 1. Free-Boundary Bijectivity & Uniqueness of Global Solutions -/

namespace LagrangianPressurelessSol

variable {μ : ℝ} {ρ₀ v₀ : ℝ → ℝ}

/-- Strict spatial monotonicity of the Lagrangian particle map $x \mapsto \eta(x, t)$ on
$[-1, 1]$ for all $t \ge 0$, since $\eta_x(x, t) > 0$. -/
theorem eta_strictMonoOn (sol : LagrangianPressurelessSol μ ρ₀ v₀) {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (fun x ↦ sol.η x t) (Set.Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (sliceUt sol.η_cont ht) fun x hx ↦ by
    rw [(sol.hasDerivAt_η_x ht (interior_subset hx)).deriv]
    exact sol.ηx_pos (interior_subset hx) ht

/-- At every $t \ge 0$, the Lagrangian particle trajectory $x \mapsto \eta(x, t)$ is a bijection
from $[-1, 1]$ onto the Eulerian closed interval $[\eta(-1, t), \eta(1, t)]$, reconstructing the
free boundary $a(t) = \eta(-1, t) < \eta(1, t) = b(t)$ and inverse Lagrangian coordinate. -/
theorem eta_bijOn_Icc (sol : LagrangianPressurelessSol μ ρ₀ v₀) {t : ℝ} (ht : 0 ≤ t) :
    Set.BijOn (fun x ↦ sol.η x t) (Set.Icc (-1 : ℝ) 1)
      (Set.Icc (sol.η (-1) t) (sol.η 1 t)) := by
  have hmono := (sol.eta_strictMonoOn ht).monotoneOn
  refine ⟨fun x hx ↦ ⟨hmono ⟨le_rfl, by norm_num⟩ hx hx.1,
    hmono hx ⟨by norm_num, le_rfl⟩ hx.2⟩, (sol.eta_strictMonoOn ht).injOn, ?_⟩
  exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (sliceUt sol.η_cont ht)

/-- **Classical uniqueness of global solutions to `\eqref{sys:plf-lg}`**: any two global
Lagrangian solutions `sol₁, sol₂ : LagrangianPressurelessSol μ ρ₀ v₀` with $\mu > 0$ coincide
everywhere on $[-1, 1] \times [0, \infty)$. -/
theorem unique (hμ : 0 < μ) (sol₁ sol₂ : LagrangianPressurelessSol μ ρ₀ v₀) :
    ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
      sol₁.η x t = sol₂.η x t ∧ sol₁.v x t = sol₂.v x t ∧
      sol₁.ηx x t = sol₂.ηx x t ∧ sol₁.vx x t = sol₂.vx x t := by
  have hcore : ∀ {t : ℝ}, 0 ≤ t →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol₁.v x t = sol₂.v x t) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol₁.ηx x t = sol₂.ηx x t) := by
    intro T hT
    let c₁ := sol₁.jacobianBound μ
    have hc₁_pos : 0 < c₁ := sol₁.jacobianBound_pos hμ
    have hc₁_eq : sol₂.jacobianBound μ = c₁ := rfl
    obtain ⟨p₀, _, hp₀⟩ :=
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_isMaxOn
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩, le_rfl, hT⟩
      (sol₂.vx_cont.mono (t := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T)
        fun p hp ↦ ⟨hp.1, hp.2.1⟩).norm
    let M_vx : ℝ := ‖sol₂.vx p₀.1 p₀.2‖
    have hMvx_nn : 0 ≤ M_vx := norm_nonneg _
    have hMvx_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) T, |sol₂.vx x s| ≤ M_vx :=
      fun x hx s hs ↦ by
        have h : ‖sol₂.vx x s‖ ≤ M_vx := hp₀ (a := (x, s)) ⟨hx, hs⟩
        rwa [Real.norm_eq_abs] at h
    let E_diff : ℝ → ℝ := fun s ↦
      (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2) +
        ∫ x in (-1 : ℝ)..1, (sol₁.ηx x s - sol₂.ηx x s) ^ 2
    let E_diff' : ℝ → ℝ := fun s ↦
      (∫ x in (-1 : ℝ)..1, 2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) *
        (sol₁.vt x s - sol₂.vt x s)) +
      ∫ x in (-1 : ℝ)..1, 2 * (sol₁.ηx x s - sol₂.ηx x s) * (sol₁.vx x s - sol₂.vx x s)
    have hρ_swap : ContinuousOn (fun s x ↦ ρ₀ x).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      sol₁.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hswap : ∀ {f : ℝ → ℝ → ℝ},
        ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) →
        ContinuousOn (fun s x ↦ f x s).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      fun hf ↦ hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hFt1_cont : ContinuousOn
        (fun r x ↦ 2 * ρ₀ x * (sol₁.v x r - sol₂.v x r) * (sol₁.vt x r - sol₂.vt x r)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      (((continuousOn_const.mul hρ_swap).mul ((hswap sol₁.v_cont).sub
        (hswap sol₂.v_cont))).mul ((hswap sol₁.vt_cont).sub (hswap sol₂.vt_cont)))
    have hFt2_cont : ContinuousOn
        (fun r x ↦ 2 * (sol₁.ηx x r - sol₂.ηx x r) * (sol₁.vx x r - sol₂.vx x r)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      ((continuousOn_const.mul ((hswap sol₁.ηx_cont).sub (hswap sol₂.ηx_cont))).mul
        ((hswap sol₁.vx_cont).sub (hswap sol₂.vx_cont)))
    have hEd_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt E_diff (E_diff' s) (Set.Icc 0 T) s := by
      intro s hs
      have hd1 := hasDerivWithinAt_integral_Icc
        (F := fun r x ↦ ρ₀ x * (sol₁.v x r - sol₂.v x r) ^ 2)
        (Ft := fun r x ↦ 2 * ρ₀ x * (sol₁.v x r - sol₂.v x r) * (sol₁.vt x r - sol₂.vt x r))
        (fun r hr ↦ sol₁.ρ₀_cont.mul (((sliceUt sol₁.v_cont hr).sub
          (sliceUt sol₂.v_cont hr)).pow 2))
        hFt1_cont
        (fun r hr x hx ↦ by
          convert (((sol₁.hasDerivWithinAt_v_t hx hr).sub
            (sol₂.hasDerivWithinAt_v_t hx hr)).pow 2).const_mul (ρ₀ x) using 1
          dsimp only [Pi.sub_apply]; ring) hs.1
      have hd2 := hasDerivWithinAt_integral_Icc
        (F := fun r x ↦ (sol₁.ηx x r - sol₂.ηx x r) ^ 2)
        (Ft := fun r x ↦ 2 * (sol₁.ηx x r - sol₂.ηx x r) * (sol₁.vx x r - sol₂.vx x r))
        (fun r hr ↦ ((sliceUt sol₁.ηx_cont hr).sub (sliceUt sol₂.ηx_cont hr)).pow 2)
        hFt2_cont
        (fun r hr x hx ↦ by
          convert ((sol₁.hasDerivWithinAt_ηx_t hx hr).sub
            (sol₂.hasDerivWithinAt_ηx_t hx hr)).pow 2 using 1
          dsimp only [Pi.sub_apply]; ring) hs.1
      exact (hd1.add hd2).mono fun _ h ↦ h.1
    let A : ℝ := μ * M_vx * c₁ ^ 2 + 1
    let K : ℝ := (c₁ / (2 * μ)) * A ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hEd_ineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E_diff' s ≤ K * E_diff s := by
      intro s hs
      have hibp : ∫ x in (-1 : ℝ)..1,
          2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) * (sol₁.vt x s - sol₂.vt x s) =
          -∫ x in (-1 : ℝ)..1, 2 * (sol₁.vx x s - sol₂.vx x s) *
            (μ * (sol₁.vx x s / sol₁.ηx x s) - μ * (sol₂.vx x s / sol₂.ηx x s)) := by
        have hrew : (fun x ↦ 2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) *
            (sol₁.vt x s - sol₂.vt x s)) =
            fun x ↦ 2 * ((sol₁.v x s - sol₂.v x s) *
              (ρ₀ x * sol₁.vt x s - ρ₀ x * sol₂.vt x s)) := by ext x; ring
        have hF_c : ContinuousOn (fun x ↦ μ * (sol₁.vx x s / sol₁.ηx x s) -
            μ * (sol₂.vx x s / sol₂.ηx x s)) (Set.Icc (-1) 1) :=
          (continuousOn_const.mul ((sliceUt sol₁.vx_cont hs.1).div (sliceUt sol₁.ηx_cont hs.1)
            fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul ((sliceUt sol₂.vx_cont hs.1).div (sliceUt sol₂.ηx_cont hs.1)
            fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne'))
        have hibp0 := integral_mul_deriv_eq_zero_of_Ioo
          (u := fun x ↦ sol₁.v x s - sol₂.v x s)
          (v := fun x ↦ μ * (sol₁.vx x s / sol₁.ηx x s) - μ * (sol₂.vx x s / sol₂.ηx x s))
          (u' := fun x ↦ sol₁.vx x s - sol₂.vx x s)
          (v' := fun x ↦ ρ₀ x * sol₁.vt x s - ρ₀ x * sol₂.vt x s)
          ((sliceUt sol₁.v_cont hs.1).sub (sliceUt sol₂.v_cont hs.1)) hF_c
          (fun _ hx ↦ (sol₁.hasDerivAt_v_x hs.1 ⟨hx.1.le, hx.2.le⟩).sub
            (sol₂.hasDerivAt_v_x hs.1 ⟨hx.1.le, hx.2.le⟩))
          (fun _ hx ↦ (sol₁.hasDerivAt_viscousFlux_x hs.1 ⟨hx.1.le, hx.2.le⟩).sub
            (sol₂.hasDerivAt_viscousFlux_x hs.1 ⟨hx.1.le, hx.2.le⟩))
          ((sliceUt sol₁.vx_cont hs.1).sub (sliceUt sol₂.vx_cont hs.1))
          ((sol₁.ρ₀_cont.mul (sliceUt sol₁.vt_cont hs.1)).sub
            (sol₁.ρ₀_cont.mul (sliceUt sol₂.vt_cont hs.1)))
          (by simp [sol₁.bc_left hs.1, sol₂.bc_left hs.1])
          (by simp [sol₁.bc_right hs.1, sol₂.bc_right hs.1])
        rw [hrew, intervalIntegral.integral_const_mul, hibp0, mul_neg,
          ← intervalIntegral.integral_const_mul]
        congr 1; apply intervalIntegral.integral_congr; intro x _; ring
      dsimp only [E_diff', E_diff]
      have hc_lhs1 : ContinuousOn (fun x ↦
          -(2 * (sol₁.vx x s - sol₂.vx x s) *
            (μ * (sol₁.vx x s / sol₁.ηx x s) - μ * (sol₂.vx x s / sol₂.ηx x s))))
          (Set.Icc (-1) 1) :=
        (((continuousOn_const (c := (2 : ℝ))).mul
          ((sliceUt sol₁.vx_cont hs.1).sub (sliceUt sol₂.vx_cont hs.1))).mul
            (((continuousOn_const (c := μ)).mul ((sliceUt sol₁.vx_cont hs.1).div
              (sliceUt sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')).sub
            ((continuousOn_const (c := μ)).mul ((sliceUt sol₂.vx_cont hs.1).div
              (sliceUt sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne')))).neg
      have hc_lhs2 : ContinuousOn (fun x ↦
          2 * (sol₁.ηx x s - sol₂.ηx x s) * (sol₁.vx x s - sol₂.vx x s)) (Set.Icc (-1) 1) :=
        (continuousOn_const.mul
          ((sliceUt sol₁.ηx_cont hs.1).sub (sliceUt sol₂.ηx_cont hs.1))).mul
          ((sliceUt sol₁.vx_cont hs.1).sub (sliceUt sol₂.vx_cont hs.1))
      have hint_lhs1 := intIccUt (by norm_num) hc_lhs1
      have hint_lhs2 := intIccUt (by norm_num) hc_lhs2
      rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add
        hint_lhs1 hint_lhs2]
      have hpt_bd : ∫ x in (-1 : ℝ)..1,
          (-(2 * (sol₁.vx x s - sol₂.vx x s) *
              (μ * (sol₁.vx x s / sol₁.ηx x s) - μ * (sol₂.vx x s / sol₂.ηx x s))) +
            2 * (sol₁.ηx x s - sol₂.ηx x s) * (sol₁.vx x s - sol₂.vx x s)) ≤
          K * ∫ x in (-1 : ℝ)..1, (sol₁.ηx x s - sol₂.ηx x s) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hc_rhs_η : ContinuousOn (fun x ↦ K * (sol₁.ηx x s - sol₂.ηx x s) ^ 2)
            (Set.Icc (-1) 1) :=
          continuousOn_const.mul
            (((sliceUt sol₁.ηx_cont hs.1).sub (sliceUt sol₂.ηx_cont hs.1)).pow 2)
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hint_lhs1.add hint_lhs2) (intIccUt (by norm_num) hc_rhs_η) ?_
        intro x hx
        have hη1_pos := sol₁.ηx_pos hx hs.1
        have hη2_pos := sol₂.ηx_pos hx hs.1
        have hη1_ne := hη1_pos.ne'
        have hη2_ne := hη2_pos.ne'
        let dvx := sol₁.vx x s - sol₂.vx x s
        let dηx := sol₁.ηx x s - sol₂.ηx x s
        let B_pt := μ * sol₂.vx x s / (sol₁.ηx x s * sol₂.ηx x s) + 1
        have halg : -(2 * dvx * (μ * (sol₁.vx x s / sol₁.ηx x s) -
            μ * (sol₂.vx x s / sol₂.ηx x s))) + 2 * dηx * dvx =
            -(2 * μ / sol₁.ηx x s) * dvx ^ 2 + 2 * B_pt * dηx * dvx := by
          dsimp only [dvx, dηx, B_pt]; field_simp; ring
        have hdiss : 2 * μ / c₁ ≤ 2 * μ / sol₁.ηx x s :=
          div_le_div_of_nonneg_left (by positivity) hη1_pos
            (sol₁.jacobian_bounds hμ hx hs.1).2
        have hinv1 : (sol₁.ηx x s)⁻¹ ≤ c₁ :=
          (inv_le_comm₀ hη1_pos hc₁_pos).mpr (sol₁.jacobian_bounds hμ hx hs.1).1
        have hinv2 : (sol₂.ηx x s)⁻¹ ≤ c₁ := by
          rw [← hc₁_eq]
          exact (inv_le_comm₀ hη2_pos (hc₁_eq ▸ hc₁_pos)).mpr (sol₂.jacobian_bounds hμ hx hs.1).1
        have hB_abs : |B_pt| ≤ A := by
          dsimp only [B_pt, A]
          have h1 : |μ * sol₂.vx x s / (sol₁.ηx x s * sol₂.ηx x s)| ≤ μ * M_vx * c₁ ^ 2 := by
            rw [abs_div, abs_mul, abs_of_pos hμ, abs_mul, abs_of_pos hη1_pos, abs_of_pos hη2_pos,
              div_eq_mul_inv, mul_inv]
            have hp : (sol₁.ηx x s)⁻¹ * (sol₂.ηx x s)⁻¹ ≤ c₁ ^ 2 := by
              nlinarith [mul_le_mul hinv1 hinv2 (inv_nonneg.mpr hη2_pos.le) hc₁_pos.le]
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (hMvx_bd x hx s hs) hμ.le) hp
              (by positivity) (by positivity)
            linarith
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
        have hB_sq : B_pt ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs B_pt]; exact pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
        have hyoung : -(2 * μ / c₁) * dvx ^ 2 + 2 * B_pt * dηx * dvx ≤
            (c₁ / (2 * μ)) * B_pt ^ 2 * dηx ^ 2 := by
          have hsq : 0 ≤ ((2 * μ / c₁) * dvx - B_pt * dηx) ^ 2 := sq_nonneg _
          have hdiv := div_nonneg hsq (show 0 ≤ 2 * μ / c₁ by positivity)
          have heq : ((2 * μ / c₁) * dvx - B_pt * dηx) ^ 2 / (2 * μ / c₁) =
              (2 * μ / c₁) * dvx ^ 2 - 2 * B_pt * dηx * dvx +
                (c₁ / (2 * μ)) * B_pt ^ 2 * dηx ^ 2 := by
            have := hμ.ne'; have := hc₁_pos.ne'; field_simp; ring
          linarith
        have hstep1 : -(2 * μ / sol₁.ηx x s) * dvx ^ 2 ≤ -(2 * μ / c₁) * dvx ^ 2 := by
          nlinarith [sq_nonneg dvx]
        have hstep2 : (c₁ / (2 * μ)) * B_pt ^ 2 * dηx ^ 2 ≤ K * dηx ^ 2 := by
          dsimp only [K]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_sq (by positivity)) (sq_nonneg dηx)
        dsimp only [dvx, dηx] at halg hstep1 hyoung hstep2
        linarith
      have hv_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _)
      nlinarith
    have hEd0 : E_diff 0 = 0 := by
      dsimp only [E_diff]
      have h1 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x 0 - sol₂.v x 0) ^ 2 =
          ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only
        rw [sol₁.v_init hx, sol₂.v_init hx]; ring
      have h2 : ∫ x in (-1 : ℝ)..1, (sol₁.ηx x 0 - sol₂.ηx x 0) ^ 2 =
          ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only
        rw [sol₁.ηx_init hx, sol₂.ηx_init hx]; ring
      rw [h1, h2]; simp
    have hEd_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ E_diff s := fun s _ ↦ add_nonneg
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _))
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have hzero := gronwall_eq_zero_of_deriv_le hEd_nn hEd0 hEd_deriv hEd_ineq ⟨hT, le_rfl⟩
    have hv_int0 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x T - sol₂.v x T) ^ 2 = 0 := by
      have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x T - sol₂.v x T) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _)
      have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, (sol₁.ηx x T - sol₂.ηx x T) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      dsimp only [E_diff] at hzero; linarith
    have hηx_int0 : ∫ x in (-1 : ℝ)..1, 1 * (sol₁.ηx x T - sol₂.ηx x T) ^ 2 = 0 := by
      have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x T - sol₂.v x T) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _)
      have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, (sol₁.ηx x T - sol₂.ηx x T) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      simp only [one_mul]; dsimp only [E_diff] at hzero; linarith
    refine ⟨fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_integral_mul_sq_eq_zero
      sol₁.ρ₀_cont (fun _ hy ↦ sol₁.ρ₀_pos hy)
      (show ContinuousOn (fun y ↦ sol₁.v y T - sol₂.v y T) (Set.Icc (-1) 1) from
        (sliceUt sol₁.v_cont hT).sub (sliceUt sol₂.v_cont hT)) hv_int0 hx),
      fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_integral_mul_sq_eq_zero
      continuousOn_const (fun _ _ ↦ zero_lt_one)
      (show ContinuousOn (fun y ↦ sol₁.ηx y T - sol₂.ηx y T) (Set.Icc (-1) 1) from
        (sliceUt sol₁.ηx_cont hT).sub (sliceUt sol₂.ηx_cont hT)) hηx_int0 hx)⟩
  intro x hx t ht
  have hv_eq := (hcore ht).1
  have hηx_eq := (hcore ht).2 x hx
  have hη_eq : sol₁.η x t = sol₂.η x t := by
    let g : ℝ → ℝ := fun s ↦ sol₁.η x s - sol₂.η x s
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have hd := (sol₁.hasDerivWithinAt_η_t hx hs).sub (sol₂.hasDerivWithinAt_η_t hx hs)
      rw [(hcore hs).1 x hx, sub_self] at hd
      exact hd
    have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Ici 0 s hs)]; simp) ht Set.self_mem_Ici
    dsimp only [g] at hconst
    rw [sol₁.η_init hx, sol₂.η_init hx, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hvx_eq : sol₁.vx x t = sol₂.vx x t := by
    have hd : HasDerivWithinAt (fun y ↦ sol₁.v y t - sol₂.v y t)
        (sol₁.vx x t - sol₂.vx x t) (Set.Icc (-1) 1) x :=
      ((sol₁.hasDerivAt_v_x ht hx).sub (sol₂.hasDerivAt_v_x ht hx)).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (sol₁.vx x t - sol₂.vx x t) (Set.Icc (-1) 1) x :=
      hd.congr (fun y hy ↦ (sub_eq_zero.mpr (hv_eq y hy)).symm)
        (sub_eq_zero.mpr (hv_eq x hx)).symm
    have hdz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc (-1) 1) x :=
      hasDerivWithinAt_const x _ 0
    have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx
    exact sub_eq_zero.mp ((hd0.derivWithin hu).symm.trans (hdz.derivWithin hu))
  exact ⟨hη_eq, hv_eq x hx, hηx_eq, hvx_eq⟩

end LagrangianPressurelessSol

/-- **Uniqueness of global Eulerian solutions**: any two global
Eulerian solutions equipped with Lagrangian trajectory bridges and sharing initial data
$(\rho(\cdot, 0), u(\cdot, 0))$ on $[-1, 1]$ have identical moving boundaries
$a_1(t) = a_2(t)$, $b_1(t) = b_2(t)$ and identical density and velocity fields on
$[a_1(t), b_1(t)]$ for all $t \ge 0$. -/
theorem EulerianPressurelessSol.unique_of_trajectory {μ : ℝ} (hμ : 0 < μ)
    {a₁ b₁ a₂ b₂ : ℝ → ℝ} {ρ₁ u₁ ρ₂ u₂ : ℝ → ℝ → ℝ}
    (sol₁ : EulerianPressurelessSol μ a₁ b₁ ρ₁ u₁) (tr₁ : LagrangianTrajectoryMap sol₁)
    (sol₂ : EulerianPressurelessSol μ a₂ b₂ ρ₂ u₂) (tr₂ : LagrangianTrajectoryMap sol₂)
    (hρ₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ₁ x 0 = ρ₂ x 0)
    (hu₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u₁ x 0 = u₂ x 0) :
    ∀ {t : ℝ}, 0 ≤ t →
      a₁ t = a₂ t ∧ b₁ t = b₂ t ∧
      ∀ {y : ℝ}, y ∈ Set.Icc (a₁ t) (b₁ t) → ρ₁ y t = ρ₂ y t ∧ u₁ y t = u₂ y t := by
  let l₁ : LagrangianPressurelessSol μ (fun x ↦ ρ₁ x 0) (fun x ↦ u₁ x 0) :=
    (tr₁.toLagrangianRegularSol hμ).toLagrangianPressurelessSol
  let raw₂ := (tr₂.toLagrangianRegularSol hμ).toLagrangianPressurelessSol
  let l₂ : LagrangianPressurelessSol μ (fun x ↦ ρ₁ x 0) (fun x ↦ u₁ x 0) :=
    { η := raw₂.η, ηx := raw₂.ηx, ηxx := raw₂.ηxx,
      v := raw₂.v, vx := raw₂.vx, vxx := raw₂.vxx, vt := raw₂.vt, vxt := raw₂.vxt,
      ρ₀_cont := l₁.ρ₀_cont, ρ₀_pos := l₁.ρ₀_pos, v₀_cont := l₁.v₀_cont,
      η_cont := raw₂.η_cont, ηx_cont := raw₂.ηx_cont, ηxx_cont := raw₂.ηxx_cont,
      v_cont := raw₂.v_cont, vx_cont := raw₂.vx_cont, vxx_cont := raw₂.vxx_cont,
      vt_cont := raw₂.vt_cont, vxt_cont := raw₂.vxt_cont,
      hasDerivAt_η_x := raw₂.hasDerivAt_η_x, hasDerivAt_ηx_x := raw₂.hasDerivAt_ηx_x,
      hasDerivAt_v_x := raw₂.hasDerivAt_v_x, hasDerivAt_vx_x := raw₂.hasDerivAt_vx_x,
      hasDerivAt_vt_x := raw₂.hasDerivAt_vt_x,
      hasDerivWithinAt_η_t := raw₂.hasDerivWithinAt_η_t,
      hasDerivWithinAt_ηx_t := raw₂.hasDerivWithinAt_ηx_t,
      hasDerivWithinAt_ηxx_t := raw₂.hasDerivWithinAt_ηxx_t,
      hasDerivWithinAt_v_t := raw₂.hasDerivWithinAt_v_t,
      hasDerivWithinAt_vx_t := raw₂.hasDerivWithinAt_vx_t,
      ηx_pos := raw₂.ηx_pos, η_init := raw₂.η_init,
      ηx_init := raw₂.ηx_init, ηxx_init := raw₂.ηxx_init,
      v_init := fun hx ↦ (raw₂.v_init hx).trans (hu₀ _ hx).symm,
      bc_left := raw₂.bc_left, bc_right := raw₂.bc_right,
      bc_dt_left := raw₂.bc_dt_left, bc_dt_right := raw₂.bc_dt_right,
      pde := fun {x} hx {_} ht ↦ by rw [hρ₀ x hx]; exact raw₂.pde hx ht }
  intro t ht
  have ha : a₁ t = a₂ t := by
    rw [← tr₁.η_left ht, ← tr₂.η_left ht]
    exact (LagrangianPressurelessSol.unique hμ l₁ l₂ ⟨le_rfl, by norm_num⟩ ht).1
  have hb : b₁ t = b₂ t := by
    rw [← tr₁.η_right ht, ← tr₂.η_right ht]
    exact (LagrangianPressurelessSol.unique hμ l₁ l₂ ⟨by norm_num, le_rfl⟩ ht).1
  refine ⟨ha, hb, fun {y} hy ↦ ?_⟩
  have hy_mem : y ∈ Set.Icc (l₁.η (-1) t) (l₁.η 1 t) := by
    change y ∈ Set.Icc (tr₁.η (-1) t) (tr₁.η 1 t)
    rwa [tr₁.η_left ht, tr₁.η_right ht]
  obtain ⟨x, hx, hx_eq⟩ := (l₁.eta_bijOn_Icc ht).surjOn hy_mem
  change tr₁.η x t = y at hx_eq
  obtain ⟨hη_x, hv_x, hηx_x, _⟩ := LagrangianPressurelessSol.unique hμ l₁ l₂ hx ht
  change tr₁.η x t = tr₂.η x t at hη_x
  change u₁ (tr₁.η x t) t = u₂ (tr₂.η x t) t at hv_x
  change tr₁.ηx x t = tr₂.ηx x t at hηx_x
  have hx_eq2 : tr₂.η x t = y := hη_x.symm.trans hx_eq
  have hm1 := tr₁.mass_conservation hx ht
  have hm2 := tr₂.mass_conservation hx ht
  rw [hx_eq] at hm1 hv_x
  rw [hx_eq2, ← hηx_x, ← hρ₀ x hx] at hm2
  rw [hx_eq2] at hv_x
  have hη_ne : tr₁.ηx x t ≠ 0 := (tr₁.ηx_pos hx ht).ne'
  exact ⟨mul_right_cancel₀ hη_ne (hm1.trans hm2.symm), hv_x⟩

/-! ### 2. Sublevel-Uniform Theorem 1 & Galilean Corollary -/

/-- **Uniform Theorem 1**: for any $\mu > 0$ and any sublevel bounds
$0 < \rho_{\min} \le \rho_{\max}$, $E_{\max} \ge 0$, $M_{u_y} \ge 0$, there exists an explicit
uniform constant $C > 0$ — quantified *before* $(a, b, \rho, u, \mathrm{sol}, \mathrm{tr},
\mathfrak{E}_0)$ and free of division by $\mathfrak{E}_0$ — such that every zero-momentum global
strong solution satisfying $\rho_{\min} \le \rho(\cdot, 0) \le \rho_{\max}$,
$|u_y(\cdot, 0)| \le M_{u_y}$, and $\int_{-1}^1 (\rho_0 + \rho_0 u_0^2 + \rho_0 u_t(0)^2) \le
\mathfrak{E}_0 \le E_{\max}$ enjoys:
1. Asymptotic domain length convergence `\eqref{asmpt:pressureless}`;
2. Strict global Eulerian energy and dissipation bound `< C * E₀`
   `\eqref{ene:total-pressureless}`. -/
theorem thm_pressureless_uniform {μ ρ_min ρ_max E_max M_uy0 : ℝ}
    (hμ : 0 < μ) (hρ_min : 0 < ρ_min) (hρ_max : ρ_min ≤ ρ_max)
    (hE_max : 0 ≤ E_max) (_hMuy0 : 0 ≤ M_uy0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
        (sol : EulerianPressurelessSol μ a b ρ u),
        LagrangianTrajectoryMap sol →
        ∀ {E₀ : ℝ},
        (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 = 0) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ_min ≤ ρ x 0 ∧ ρ x 0 ≤ ρ_max) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0) →
        (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
          (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀ →
        E₀ ≤ E_max →
        Tendsto (fun t ↦ b t - a t) atTop
          (𝓝 (∫ y in (-1 : ℝ)..1, Real.exp (-(1 / μ) * ∫ y' in (-1 : ℝ)..y, ρ y' 0 * u y' 0))) ∧
        (∀ {t : ℝ}, 0 ≤ t →
          (∫ y in (a t)..(b t), ρ y t * u y t ^ 2) +
            (∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2) +
          (∫ s in (0 : ℝ)..t,
            ((∫ y in (a s)..(b s), sol.uy y s ^ 2) +
              (∫ y in (a s)..(b s), sol.uyt y s ^ 2))) < C * E₀) := by
  have hρ_max_pos : 0 < ρ_max := hρ_min.trans_le hρ_max
  let c₁_bar : ℝ := Real.exp ((2 / μ) * E_max)
  have hc₁_bar_pos : 0 < c₁_bar := Real.exp_pos _
  let inv_c₂_bar : ℝ := c₁_bar * E_max / μ
  let A_init : ℝ := 2 + 2 * M_uy0 ^ 2
  let E_exp : ℝ := Real.exp (c₁_bar ^ 6 * E_max ^ 2 / μ ^ 2)
  let K_exp_coeff : ℝ := A_init * E_exp
  let K_vx_coeff : ℝ := (c₁_bar ^ 2 * E_max / μ ^ 2) * K_exp_coeff
  let C_eta_bar : ℝ := ((1 / μ) * (c₁_bar * Real.sqrt ρ_max *
    Real.sqrt (K_exp_coeff * E_max) * (8 * inv_c₂_bar))) *
    Real.exp ((1 / μ) * (μ * c₁_bar * Real.sqrt (K_vx_coeff * E_max) * (8 * inv_c₂_bar)))
  let C_vxx_coeff : ℝ := 2 * c₁_bar ^ 2 * K_vx_coeff * C_eta_bar ^ 2 +
    (2 * c₁_bar ^ 4 * ρ_max / μ ^ 2) * K_exp_coeff
  let V_sup_bar : ℝ := E_max / ρ_min + 8 * K_vx_coeff * E_max
  let W_vxt_coeff : ℝ := (2 * c₁_bar / μ) * A_init *
    (1 + (c₁_bar ^ 6 * E_max ^ 2 / μ ^ 2) * E_exp)
  let C₁_bar : ℝ := 1 + 2 * K_exp_coeff + 2 * c₁_bar ^ 2 * (K_vx_coeff * E_max)
  let C₂_bar : ℝ := c₁_bar * (2 * K_vx_coeff) * (4 * inv_c₂_bar) +
    4 * c₁_bar * W_vxt_coeff +
    (4 * c₁_bar ^ 3 * K_vx_coeff * (2 * K_vx_coeff * E_max) +
      4 * c₁_bar ^ 3 * V_sup_bar * C_vxx_coeff +
      4 * c₁_bar ^ 5 * V_sup_bar * K_vx_coeff * C_eta_bar ^ 2) * (4 * inv_c₂_bar)
  refine ⟨C₁_bar + C₂_bar + 1, by positivity, ?_⟩
  intro a b ρ u sol tr E₀ hmom hρ_bd huy0_bd hE₀ hE₀_max
  let lreg := tr.toLagrangianRegularSol hμ
  let lsol := lreg.toLagrangianPressurelessSol
  let c₁ : ℝ := lsol.jacobianBound μ
  let c₂ : ℝ := lsol.decayRate μ
  have hc₁_pos : 0 < c₁ := lsol.jacobianBound_pos hμ
  have hc₂_pos : 0 < c₂ := lsol.decayRate_pos hμ
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hE₀_pos : 0 < E₀ := by
    have hm_pos : 0 < ∫ y in (-1 : ℝ)..1, ρ y 0 := lsol.totalMass_pos
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    have h2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    linarith
  have hM_le_E₀ : lsol.totalMass ≤ E₀ := by
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    have h2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    change ∫ y in (-1 : ℝ)..1, ρ y 0 ≤ E₀; linarith
  have hK₀_le_E₀ : lsol.initialKineticEnergy ≤ E₀ := by
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 := lsol.totalMass_pos.le
    have h2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    change ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 ≤ E₀; linarith
  have hM_le_max : lsol.totalMass ≤ E_max := hM_le_E₀.trans hE₀_max
  have hK₀_le_max : lsol.initialKineticEnergy ≤ E_max := hK₀_le_E₀.trans hE₀_max
  have hc₁_le : c₁ ≤ c₁_bar := by
    dsimp only [c₁, c₁_bar]
    change Real.exp ((2 / μ) * Real.sqrt (lsol.totalMass * lsol.initialKineticEnergy)) ≤ _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.sqrt_sq hE_max, sq]
    exact Real.sqrt_le_sqrt (mul_le_mul hM_le_max hK₀_le_max
      lsol.initialKineticEnergy_nonneg hE_max)
  have hinv_c₂_le : 1 / c₂ ≤ inv_c₂_bar := by
    dsimp only [c₂, inv_c₂_bar]
    change 1 / (μ / (lsol.jacobianBound μ * lsol.totalMass)) ≤ _
    rw [one_div_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hc₁_le hM_le_max lsol.totalMass_pos.le hc₁_bar_pos.le) hμ.le
  have h4c₂_le : 4 / c₂ ≤ 4 * inv_c₂_bar := by
    have := mul_le_mul_of_nonneg_left hinv_c₂_le (by norm_num : (0 : ℝ) ≤ 4)
    linarith [show 4 / c₂ = 4 * (1 / c₂) by ring]
  have h8c₂_le : 8 / c₂ ≤ 8 * inv_c₂_bar := by
    have := mul_le_mul_of_nonneg_left hinv_c₂_le (by norm_num : (0 : ℝ) ≤ 8)
    linarith [show 8 / c₂ = 8 * (1 / c₂) by ring]
  have hK₁_le : lreg.initialAccelEnergy ≤ A_init * E₀ := by
    change ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x 0 ^ 2 ≤ A_init * E₀
    have hρ0_c : ContinuousOn (fun x ↦ ρ x 0) (Set.Icc (-1) 1) :=
      (sliceDom sol.ρ_cont le_rfl).mono hsub0
    have hut0_c : ContinuousOn (fun x ↦ sol.ut x 0) (Set.Icc (-1) 1) :=
      (sliceDom sol.ut_cont le_rfl).mono hsub0
    have hu0_c : ContinuousOn (fun x ↦ u x 0) (Set.Icc (-1) 1) :=
      (sliceDom sol.u_cont le_rfl).mono hsub0
    have hint1 : IntervalIntegrable (fun x ↦ 2 * (ρ x 0 * sol.ut x 0 ^ 2)) volume (-1) 1 :=
      intIccUt (by norm_num) (continuousOn_const.mul (hρ0_c.mul (hut0_c.pow 2)))
    have hint2 : IntervalIntegrable (fun x ↦ (2 * M_uy0 ^ 2) * (ρ x 0 * u x 0 ^ 2))
        volume (-1) 1 :=
      intIccUt (by norm_num) (continuousOn_const.mul (hρ0_c.mul (hu0_c.pow 2)))
    have hint_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x 0 ^ 2 ≤
        ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * sol.ut x 0 ^ 2) +
          (2 * M_uy0 ^ 2) * (ρ x 0 * u x 0 ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccUt (by norm_num) (hρ0_c.mul ((sliceUt tr.vt_cont le_rfl).pow 2)))
        (hint1.add hint2)
      intro x hx; simp only [Pi.mul_apply, Pi.pow_apply]
      have hvt0 := tr.vt_eq_material hx le_rfl; rw [tr.η_init hx] at hvt0
      have huy_sq : sol.uy x 0 ^ 2 ≤ M_uy0 ^ 2 := by
        rw [← sq_abs (sol.uy x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (huy0_bd x hx) 2
      have hvt_sq : tr.vt x 0 ^ 2 ≤ 2 * sol.ut x 0 ^ 2 + 2 * M_uy0 ^ 2 * u x 0 ^ 2 := by
        rw [hvt0]
        have h1 : (sol.ut x 0 + sol.uy x 0 * u x 0) ^ 2 ≤
            2 * sol.ut x 0 ^ 2 + 2 * (sol.uy x 0 ^ 2 * u x 0 ^ 2) := by
          linarith only [sq_nonneg (sol.ut x 0 - sol.uy x 0 * u x 0),
            show (sol.ut x 0 + sol.uy x 0 * u x 0) ^ 2 +
              (sol.ut x 0 - sol.uy x 0 * u x 0) ^ 2 =
              2 * sol.ut x 0 ^ 2 + 2 * (sol.uy x 0 ^ 2 * u x 0 ^ 2) by ring]
        have h2 := mul_le_mul_of_nonneg_right huy_sq (sq_nonneg (u x 0))
        linarith only [h1, h2]
      have hm := mul_le_mul_of_nonneg_left hvt_sq (sol.ρ_pos le_rfl (hsub0 hx)).le
      linarith only [hm, show ρ x 0 * (2 * sol.ut x 0 ^ 2 + 2 * M_uy0 ^ 2 * u x 0 ^ 2) =
        2 * (ρ x 0 * sol.ut x 0 ^ 2) + 2 * M_uy0 ^ 2 * (ρ x 0 * u x 0 ^ 2) by ring]
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have h0_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 := lsol.totalMass_pos.le
    have h1_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 := lsol.initialKineticEnergy_nonneg
    have hut_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * sol.ut x 0 ^ 2 ≤ E₀ := by
      linarith only [hE₀, h0_nn, h1_nn]
    have hu_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 ≤ E₀ := hK₀_le_E₀
    have hm_uy := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * M_uy0 ^ 2)
    have hA_eq : A_init * E₀ = 2 * E₀ + (2 * M_uy0 ^ 2) * E₀ := by dsimp only [A_init]; ring
    linarith only [hint_le, hut_le, hm_uy, hA_eq]
  have hexp_arg_le : (c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2 ≤
      c₁_bar ^ 6 * E_max ^ 2 / μ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg μ)
    have hc6 : c₁ ^ 6 ≤ c₁_bar ^ 6 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 6
    have hm1 := mul_le_mul hc6 hM_le_max lsol.totalMass_pos.le (by positivity)
    have hm2 := mul_le_mul hm1 hK₀_le_max lsol.initialKineticEnergy_nonneg (by positivity)
    linarith [show c₁_bar ^ 6 * E_max * E_max = c₁_bar ^ 6 * E_max ^ 2 by ring]
  have hEexp_le : Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2) ≤
      E_exp := Real.exp_le_exp.mpr hexp_arg_le
  let K_exp : ℝ := lreg.initialAccelEnergy *
    Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2)
  let K_vx : ℝ := (c₁ ^ 2 * lsol.totalMass / μ ^ 2) * K_exp
  have hK_exp_nn : 0 ≤ K_exp := mul_nonneg lreg.initialAccelEnergy_nonneg (Real.exp_pos _).le
  have hK_vx_nn : 0 ≤ K_vx := by
    dsimp only [K_vx]; have := hc₁_pos.le; have := lsol.totalMass_pos.le; positivity
  have hK_exp_le : K_exp ≤ K_exp_coeff * E₀ := by
    dsimp only [K_exp, K_exp_coeff]
    have hm := mul_le_mul hK₁_le hEexp_le (Real.exp_pos _).le (by positivity)
    linarith [show A_init * E₀ * E_exp = A_init * E_exp * E₀ by ring]
  have hK_vx_le : K_vx ≤ K_vx_coeff * E₀ := by
    dsimp only [K_vx, K_vx_coeff]
    have hc2 : c₁ ^ 2 ≤ c₁_bar ^ 2 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 2
    have hf : c₁ ^ 2 * lsol.totalMass / μ ^ 2 ≤ c₁_bar ^ 2 * E_max / μ ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul hc2 hM_le_max lsol.totalMass_pos.le (by positivity)) (sq_nonneg μ)
    have hm := mul_le_mul hf hK_exp_le hK_exp_nn (by positivity)
    linarith [show c₁_bar ^ 2 * E_max / μ ^ 2 * (K_exp_coeff * E₀) =
      c₁_bar ^ 2 * E_max / μ ^ 2 * K_exp_coeff * E₀ by ring]
  have hK_vx_max : K_vx ≤ K_vx_coeff * E_max :=
    hK_vx_le.trans (mul_le_mul_of_nonneg_left hE₀_max (by positivity))
  have hρ_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ρ x 0| ≤ ρ_max := fun x hx ↦ by
    rw [abs_of_pos (hρ_min.trans_le (hρ_bd x hx).1)]; exact (hρ_bd x hx).2
  have hC_eta_le : lreg.etaxxBoundConst ρ_max ≤ C_eta_bar := by
    dsimp only [C_eta_bar]
    change ((1 / μ) * (c₁ * Real.sqrt ρ_max * Real.sqrt K_exp * (8 / c₂))) *
      Real.exp ((1 / μ) * (μ * c₁ * Real.sqrt K_vx * (8 / c₂))) ≤ _
    have hK_exp_max : K_exp ≤ K_exp_coeff * E_max :=
      hK_exp_le.trans (mul_le_mul_of_nonneg_left hE₀_max (by positivity))
    have hexp_in : (1 / μ) * (μ * c₁ * Real.sqrt K_vx * (8 / c₂)) ≤
        (1 / μ) * (μ * c₁_bar * Real.sqrt (K_vx_coeff * E_max) * (8 * inv_c₂_bar)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have p1 := mul_le_mul_of_nonneg_left hc₁_le hμ.le
      have p2 := mul_le_mul p1 (Real.sqrt_le_sqrt hK_vx_max) (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul p2 h8c₂_le (by positivity) (by positivity)
    have hb4 : (1 / μ) * (c₁ * Real.sqrt ρ_max * Real.sqrt K_exp * (8 / c₂)) ≤
        (1 / μ) * (c₁_bar * Real.sqrt ρ_max * Real.sqrt (K_exp_coeff * E_max) *
          (8 * inv_c₂_bar)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb2 := mul_le_mul_of_nonneg_right hc₁_le (Real.sqrt_nonneg ρ_max)
      have hb3 := mul_le_mul hb2 (Real.sqrt_le_sqrt hK_exp_max) (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul hb3 h8c₂_le (by positivity) (by positivity)
    exact mul_le_mul hb4 (Real.exp_le_exp.mpr hexp_in) (Real.exp_pos _).le (by positivity)
  have hC_eta_nn : 0 ≤ lreg.etaxxBoundConst ρ_max := by
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (div_nonneg (by norm_num) hc₂_pos.le))) (Real.exp_pos _).le
  have hC_eta_bd : ∀ {t : ℝ}, 0 ≤ t → ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ C_eta_bar ^ 2 := by
    intro t ht
    exact (lreg.etaxx_l2_bound_of_rho_le hμ hmom hρ_max_pos.le hρ_abs ht).trans
      (pow_le_pow_left₀ hC_eta_nn hC_eta_le 2)
  have hC_vxx_le : lreg.vxxDecayConst ρ_max ≤ C_vxx_coeff * E₀ := by
    dsimp only [C_vxx_coeff]
    change 2 * c₁ ^ 2 * K_vx * lreg.etaxxBoundConst ρ_max ^ 2 +
      (2 * c₁ ^ 4 * ρ_max / μ ^ 2) * K_exp ≤ _
    have hc2 : c₁ ^ 2 ≤ c₁_bar ^ 2 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 2
    have hc4 : c₁ ^ 4 ≤ c₁_bar ^ 4 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 4
    have hsq_eta : lreg.etaxxBoundConst ρ_max ^ 2 ≤ C_eta_bar ^ 2 :=
      pow_le_pow_left₀ hC_eta_nn hC_eta_le 2
    have ht1 : 2 * c₁ ^ 2 * K_vx * lreg.etaxxBoundConst ρ_max ^ 2 ≤
        2 * c₁_bar ^ 2 * (K_vx_coeff * E₀) * C_eta_bar ^ 2 := by
      have m1 := mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by norm_num : (0 : ℝ) ≤ 2))
        hK_vx_le hK_vx_nn (by positivity)
      exact mul_le_mul m1 hsq_eta (sq_nonneg _) (by positivity)
    have ht2 : (2 * c₁ ^ 4 * ρ_max / μ ^ 2) * K_exp ≤
        (2 * c₁_bar ^ 4 * ρ_max / μ ^ 2) * (K_exp_coeff * E₀) :=
      mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc4 (by norm_num)) hρ_max_pos.le)
        (sq_nonneg μ)) hK_exp_le hK_exp_nn (by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · refine (lsol.tendsto_domain_length hμ hmom).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change tr.η 1 t - tr.η (-1) t = b t - a t
    rw [tr.η_right ht, tr.η_left ht]
  · intro T hT
    -- Part A: Pointwise energy bound at T
    have hE_T : (∫ y in (a T)..(b T), ρ y T * u y T ^ 2) +
        (∫ y in (a T)..(b T), ρ y T * sol.ut y T ^ 2) ≤ C₁_bar * E₀ := by
      have hkin_t : ∫ y in (a T)..(b T), ρ y T * u y T ^ 2 ≤ E₀ :=
        (tr.eulerian_kinetic_eq_lagrangian hT).trans_le
          ((lsol.kinetic_energy_le_initial hμ hT).trans hK₀_le_E₀)
      have hexp1 : Real.exp (-(c₂ / 4) * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (div_nonneg hc₂_pos.le (by norm_num : (0 : ℝ) ≤ 4)) hT
          linarith only [this])
      have hvt_t : ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x T ^ 2 ≤ K_exp_coeff * E₀ :=
        (lreg.vt_energy_exp_decay hμ hmom hT).trans
          (((mul_le_mul_of_nonneg_left hexp1 hK_exp_nn).trans_eq (mul_one _)).trans hK_exp_le)
      have hKvx_max_nn : 0 ≤ c₁_bar ^ 2 * (K_vx_coeff * E_max) := by positivity
      have hvx_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          sol.uy (tr.η x T) T ^ 2 ≤ c₁_bar ^ 2 * (K_vx_coeff * E_max) := by
        intro x hx
        have hsq : (sol.uy (tr.η x T) T * tr.ηx x T) ^ 2 ≤ K_vx_coeff * E_max :=
          (lreg.vx_sq_exp_decay hμ hmom hx hT).trans
            (((mul_le_mul_of_nonneg_left hexp1 hK_vx_nn).trans_eq (mul_one _)).trans hK_vx_max)
        have hη_pos := tr.ηx_pos hx hT
        have hinv : (tr.ηx x T)⁻¹ ≤ c₁_bar :=
          ((inv_le_comm₀ hη_pos hc₁_pos).mpr (lsol.jacobian_bounds hμ hx hT).1).trans hc₁_le
        have hinv_sq : ((tr.ηx x T)⁻¹) ^ 2 ≤ c₁_bar ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv 2
        rw [show sol.uy (tr.η x T) T ^ 2 =
          ((tr.ηx x T)⁻¹) ^ 2 * (sol.uy (tr.η x T) T * tr.ηx x T) ^ 2 by
            have := hη_pos.ne'; field_simp]
        exact mul_le_mul hinv_sq hsq (sq_nonneg _) (sq_nonneg c₁_bar)
      have hconv_t : ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x T) T ^ 2 * sol.uy (tr.η x T) T ^ 2 ≤
          (c₁_bar ^ 2 * (K_vx_coeff * E_max)) * E₀ := by
        calc
          ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x T) T ^ 2 * sol.uy (tr.η x T) T ^ 2
              ≤ ∫ x in (-1 : ℝ)..1,
                  (c₁_bar ^ 2 * (K_vx_coeff * E_max)) * (ρ x 0 * u (tr.η x T) T ^ 2) := by
                apply intervalIntegral.integral_mono_on (by norm_num)
                  (intIccUt (by norm_num)
                    (((sliceDom sol.ρ_cont le_rfl).mono hsub0).mul
                      ((sliceUt (tr.pull_domain_cont sol.u_cont) hT).pow 2) |>.mul
                      ((sliceUt (tr.pull_domain_cont sol.uy_cont) hT).pow 2)))
                  (intIccUt (by norm_num) (continuousOn_const.mul
                    (((sliceDom sol.ρ_cont le_rfl).mono hsub0).mul
                      ((sliceUt (tr.pull_domain_cont sol.u_cont) hT).pow 2))))
                intro x hx; simp only [Pi.mul_apply, Pi.pow_apply]
                have hm := mul_le_mul_of_nonneg_right (hvx_t x hx)
                  (mul_nonneg (sol.ρ_pos le_rfl (hsub0 hx)).le (sq_nonneg (u (tr.η x T) T)))
                linarith only [hm, show (c₁_bar ^ 2 * (K_vx_coeff * E_max)) *
                  (ρ x 0 * u (tr.η x T) T ^ 2) =
                  (c₁_bar ^ 2 * (K_vx_coeff * E_max)) * (ρ x 0 * u (tr.η x T) T ^ 2) from rfl,
                  show ρ x 0 * u (tr.η x T) T ^ 2 * sol.uy (tr.η x T) T ^ 2 =
                  sol.uy (tr.η x T) T ^ 2 * (ρ x 0 * u (tr.η x T) T ^ 2) by ring]
          _ = (c₁_bar ^ 2 * (K_vx_coeff * E_max)) *
                ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x T) T ^ 2 :=
                intervalIntegral.integral_const_mul _ _
          _ ≤ (c₁_bar ^ 2 * (K_vx_coeff * E_max)) * E₀ :=
                mul_le_mul_of_nonneg_left
                  ((lsol.kinetic_energy_le_initial hμ hT).trans hK₀_le_E₀) hKvx_max_nn
      have hut_t := tr.eulerian_ut_l2_le_lagrangian hT
      have hC1_eq : C₁_bar * E₀ =
          E₀ + 2 * (K_exp_coeff * E₀) + 2 * ((c₁_bar ^ 2 * (K_vx_coeff * E_max)) * E₀) := by
        dsimp only [C₁_bar]; ring
      linarith only [hkin_t, hvt_t, hconv_t, hut_t, hC1_eq]
    -- Part B: Integrated dissipation bound on [0, T]
    have hv_sup_bd : ∀ {s : ℝ}, 0 ≤ s → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        u (tr.η x s) s ^ 2 ≤ V_sup_bar := by
      intro s hs x hx
      have hv_slice : ContinuousOn (fun y ↦ u (tr.η y s) s ^ 2) (Set.Icc (-1) 1) :=
        (sliceUt (tr.pull_domain_cont sol.u_cont) hs).pow 2
      obtain ⟨y₀, hy₀, hy₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩ hv_slice
      have hy₀_bd : 2 * u (tr.η y₀ s) s ^ 2 ≤ E_max / ρ_min := by
        have h1 : 2 * u (tr.η y₀ s) s ^ 2 ≤ ∫ y in (-1 : ℝ)..1, u (tr.η y s) s ^ 2 := by
          have hc : 2 * u (tr.η y₀ s) s ^ 2 = ∫ _ in (-1 : ℝ)..1, u (tr.η y₀ s) s ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc]
          exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (intIccUt (by norm_num) hv_slice) fun _ hy ↦ hy₀_min hy
        have h2 : ρ_min * ∫ y in (-1 : ℝ)..1, u (tr.η y s) s ^ 2 ≤
            ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y s) s ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on (by norm_num)
            (intIccUt (by norm_num) (continuousOn_const.mul hv_slice))
            (intIccUt (by norm_num) (((sliceDom sol.ρ_cont le_rfl).mono hsub0).mul
              hv_slice))
            fun y hy ↦ mul_le_mul_of_nonneg_right (hρ_bd y hy).1 (sq_nonneg _)
        have hkin := ((lsol.kinetic_energy_le_initial hμ hs).trans hK₀_le_E₀).trans hE₀_max
        rw [le_div_iff₀ hρ_min]
        have hm1 := (mul_le_mul_of_nonneg_left h1 hρ_min.le).trans (h2.trans hkin)
        linarith only [hm1, show 2 * u (tr.η y₀ s) s ^ 2 * ρ_min =
          ρ_min * (2 * u (tr.η y₀ s) s ^ 2) by ring]
      have hvx_slice : ContinuousOn (fun z ↦ lreg.vx z s) (Set.Icc (-1) 1) :=
        sliceUt lreg.vx_cont hs
      have hsub_uIcc := Set.uIcc_subset_Icc hy₀ hx
      have hftc : ∫ z in y₀..x, lreg.vx z s = u (tr.η x s) s - u (tr.η y₀ s) s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz ↦ lreg.hasDerivAt_v_x hs (hsub_uIcc hz))
          (hvx_slice.mono hsub_uIcc).intervalIntegrable
      have habs_le : |∫ z in y₀..x, lreg.vx z s| ≤ ∫ z in (-1 : ℝ)..1, |lreg.vx z s| := by
        rcases le_total y₀ x with hyx | hxy
        · exact (intervalIntegral.abs_integral_le_integral_abs hyx).trans
            (intervalIntegral.integral_mono_interval hy₀.1 hyx hx.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (intIccUt (by norm_num) hvx_slice.abs))
        · rw [intervalIntegral.integral_symm, abs_neg]
          exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
            (intervalIntegral.integral_mono_interval hx.1 hxy hy₀.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (intIccUt (by norm_num) hvx_slice.abs))
      have habs_cs := sq_integral_mul_le_integral_sq_mul (by norm_num : (-1 : ℝ) ≤ 1)
        (continuousOn_const (c := (1 : ℝ))) hvx_slice.abs
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sq_abs] at habs_cs
      have hsq1 : (u (tr.η x s) s - u (tr.η y₀ s) s) ^ 2 ≤
          2 * ∫ z in (-1 : ℝ)..1, lreg.vx z s ^ 2 := by
        rw [← hftc, ← sq_abs (∫ z in y₀..x, lreg.vx z s)]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans (by
          linarith only [habs_cs, show (1 - (-1 : ℝ)) * ∫ z in (-1 : ℝ)..1, lreg.vx z s ^ 2 =
            2 * ∫ z in (-1 : ℝ)..1, lreg.vx z s ^ 2 by ring])
      have hvx_l2 := lreg.vx_l2_exp_decay hμ hmom hs
      have hexp1 : Real.exp (-(c₂ / 4) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (div_nonneg hc₂_pos.le (by norm_num : (0 : ℝ) ≤ 4)) hs
          linarith only [this])
      have hKvx2 : ∫ z in (-1 : ℝ)..1, lreg.vx z s ^ 2 ≤ 2 * (K_vx_coeff * E_max) := by
        have hrew : (2 * lsol.jacobianBound μ ^ 2 * lsol.totalMass / μ ^ 2) *
            (lreg.initialAccelEnergy * Real.exp ((lsol.jacobianBound μ ^ 6 * lsol.totalMass *
              lsol.initialKineticEnergy) / μ ^ 2)) = 2 * K_vx := by
          dsimp only [K_vx, K_exp, c₁]; ring
        rw [hrew] at hvx_l2
        have h1 :=
          (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg zero_le_two hK_vx_nn)).trans_eq (mul_one _)
        exact (hvx_l2.trans h1).trans (mul_le_mul_of_nonneg_left hK_vx_max (by norm_num))
      have htri : u (tr.η x s) s ^ 2 ≤
          2 * u (tr.η y₀ s) s ^ 2 + 2 * (u (tr.η x s) s - u (tr.η y₀ s) s) ^ 2 := by
        linarith only [sq_nonneg (u (tr.η x s) s - 2 * u (tr.η y₀ s) s),
          show 2 * u (tr.η y₀ s) s ^ 2 + 2 * (u (tr.η x s) s - u (tr.η y₀ s) s) ^ 2 -
            u (tr.η x s) s ^ 2 = (u (tr.η x s) s - 2 * u (tr.η y₀ s) s) ^ 2 by ring]
      have hV_def : V_sup_bar = E_max / ρ_min + 8 * K_vx_coeff * E_max := rfl
      linarith only [htri, hy₀_bd, hsq1, hKvx2, hV_def,
        show 2 * (2 * (K_vx_coeff * E_max)) = 4 * (K_vx_coeff * E_max) by ring,
        show 2 * (4 * (K_vx_coeff * E_max)) = 8 * K_vx_coeff * E_max by ring]
    have huy_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ y in (a s)..(b s), sol.uy y s ^ 2 ≤
        c₁ * (2 * K_vx) * Real.exp (-(c₂ / 4) * s) := by
      intro s hs
      rw [tr.eulerian_uy_l2_eq_lagrangian hs]
      have h1 : ∫ x in (-1 : ℝ)..1, (sol.uy (tr.η x s) s * tr.ηx x s) ^ 2 / tr.ηx x s ≤
          c₁ * ∫ x in (-1 : ℝ)..1, lreg.vx x s ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (by norm_num)
          (intIccUt (by norm_num) (((sliceUt lreg.vx_cont hs).pow 2).div (sliceUt tr.ηx_cont hs)
            fun _ hx ↦ (tr.ηx_pos hx hs).ne'))
          (intIccUt (by norm_num) (continuousOn_const.mul ((sliceUt lreg.vx_cont hs).pow 2)))
        intro x hx; simp only [Pi.mul_apply, Pi.pow_apply]
        have hη_pos := tr.ηx_pos hx hs
        have hinv : (tr.ηx x s)⁻¹ ≤ c₁ :=
          (inv_le_comm₀ hη_pos hc₁_pos).mpr (lsol.jacobian_bounds hμ hx hs).1
        change (sol.uy (tr.η x s) s * tr.ηx x s) ^ 2 / tr.ηx x s ≤
          c₁ * (sol.uy (tr.η x s) s * tr.ηx x s) ^ 2
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      have hvx_l2 := lreg.vx_l2_exp_decay hμ hmom hs
      have hrew : (2 * lsol.jacobianBound μ ^ 2 * lsol.totalMass / μ ^ 2) *
          (lreg.initialAccelEnergy * Real.exp ((lsol.jacobianBound μ ^ 6 * lsol.totalMass *
            lsol.initialKineticEnergy) / μ ^ 2)) *
          Real.exp (-(lsol.decayRate μ / 4) * s) = (2 * K_vx) * Real.exp (-(c₂ / 4) * s) := by
        dsimp only [K_vx, K_exp, c₁, c₂]; ring
      rw [hrew] at hvx_l2
      exact (h1.trans (mul_le_mul_of_nonneg_left hvx_l2 hc₁_pos.le)).trans_eq (by ring)
    have hCvxx_nn : 0 ≤ C_vxx_coeff * E₀ := by positivity
    have hVsup_nn : 0 ≤ V_sup_bar := by positivity
    have huyt_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ y in (a s)..(b s), sol.uyt y s ^ 2 ≤
        4 * c₁ * (Real.exp ((c₂ / 8) * s) * ∫ x in (-1 : ℝ)..1, lreg.vxt x s ^ 2) +
        (4 * c₁ ^ 3 * K_vx * (2 * K_vx) + 4 * c₁ ^ 3 * V_sup_bar * (C_vxx_coeff * E₀) +
          4 * c₁ ^ 5 * V_sup_bar * K_vx * C_eta_bar ^ 2) * Real.exp (-(c₂ / 4) * s) :=
      fun hs ↦ tr.eulerian_uyt_l2_bound hμ hmom hc₁_pos hc₂_pos hK_vx_nn hVsup_nn hCvxx_nn
        rfl rfl (by dsimp only [K_vx, K_exp, c₁]; ring) hv_sup_bd
        (fun hr ↦ (lreg.vxx_l2_exp_decay_of_rho_le hμ hmom hρ_max_pos.le hρ_abs hr).trans
          (mul_le_mul_of_nonneg_right hC_vxx_le (Real.exp_pos _).le)) hC_eta_bd hs
    have hint_exp4 : ∫ s in (0 : ℝ)..T, Real.exp (-(c₂ / 4) * s) ≤ 4 * inv_c₂_bar := by
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(c₂ / 4) * s)) (Set.Icc 0 T) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id (s := Set.Ici (0 : ℝ))))).mono fun _ h ↦ h.1
      have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun r : ℝ ↦ -(4 / c₂) * Real.exp (-(c₂ / 4) * r))
            (Real.exp (-(c₂ / 4) * s)) s := fun s _ ↦ by
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₂ / 4) * r))
            (-(c₂ / 4) * Real.exp (-(c₂ / 4) * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(c₂ / 4))).exp
        convert hexp.const_mul (-(4 / c₂)) using 1
        have := hc₂_pos.ne'; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (intIccUt hT hexp_cont)]
      simp only [mul_zero, Real.exp_zero]
      have hpos : 0 ≤ (4 / c₂) * Real.exp (-(c₂ / 4) * T) := by positivity
      linarith only [hpos, h4c₂_le]
    have hvxt_int : ∫ s in (0 : ℝ)..T,
        Real.exp ((c₂ / 8) * s) * ∫ x in (-1 : ℝ)..1, lreg.vxt x s ^ 2 ≤ W_vxt_coeff * E₀ := by
      have h0 := lreg.weighted_vxt_l2_integral_bound hμ hmom hT
      have h1 : (2 * c₁ / μ) *
          (lreg.initialAccelEnergy + (c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy *
            lreg.initialAccelEnergy / μ ^ 2) *
            Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2)) ≤
          W_vxt_coeff * E₀ := by
        have hfac : lreg.initialAccelEnergy +
            (c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy *
              lreg.initialAccelEnergy / μ ^ 2) *
              Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2) =
            lreg.initialAccelEnergy * (1 +
              ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2) *
                Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2)) := by
          ring
        rw [hfac]
        have harg_nn : 0 ≤ (c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hc₁_pos.le 6) lsol.totalMass_pos.le)
            lsol.initialKineticEnergy_nonneg) (sq_nonneg μ)
        have hm1 : 1 + ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2) *
            Real.exp ((c₁ ^ 6 * lsol.totalMass * lsol.initialKineticEnergy) / μ ^ 2) ≤
            1 + (c₁_bar ^ 6 * E_max ^ 2 / μ ^ 2) * E_exp :=
          add_le_add le_rfl (mul_le_mul hexp_arg_le hEexp_le (Real.exp_pos _).le (by positivity))
        have hm2 := mul_le_mul hK₁_le hm1 (by positivity) (by positivity)
        have hm3 := mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc₁_le (by norm_num : (0 : ℝ) ≤ 2)) hμ.le) hm2
          (mul_nonneg lreg.initialAccelEnergy_nonneg (by positivity)) (by positivity)
        have hW_eq : 2 * c₁_bar / μ * (A_init * E₀ *
            (1 + c₁_bar ^ 6 * E_max ^ 2 / μ ^ 2 * E_exp)) = W_vxt_coeff * E₀ := by
          dsimp only [W_vxt_coeff]; ring
        exact hm3.trans_eq hW_eq
      exact h0.trans h1
    let C_exp_loc : ℝ := c₁ * (2 * K_vx) +
      (4 * c₁ ^ 3 * K_vx * (2 * K_vx) + 4 * c₁ ^ 3 * V_sup_bar * (C_vxx_coeff * E₀) +
        4 * c₁ ^ 5 * V_sup_bar * K_vx * C_eta_bar ^ 2)
    have hC_exp_le : C_exp_loc ≤ (c₁_bar * (2 * K_vx_coeff) +
        (4 * c₁_bar ^ 3 * K_vx_coeff * (2 * K_vx_coeff * E_max) +
          4 * c₁_bar ^ 3 * V_sup_bar * C_vxx_coeff +
          4 * c₁_bar ^ 5 * V_sup_bar * K_vx_coeff * C_eta_bar ^ 2)) * E₀ := by
      have hc3 : c₁ ^ 3 ≤ c₁_bar ^ 3 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 3
      have hc5 : c₁ ^ 5 ≤ c₁_bar ^ 5 := pow_le_pow_left₀ hc₁_pos.le hc₁_le 5
      have p1 : c₁ * (2 * K_vx) ≤ c₁_bar * (2 * (K_vx_coeff * E₀)) :=
        mul_le_mul hc₁_le (mul_le_mul_of_nonneg_left hK_vx_le (by norm_num))
          (by positivity) hc₁_bar_pos.le
      have p2 : 4 * c₁ ^ 3 * K_vx * (2 * K_vx) ≤
          4 * c₁_bar ^ 3 * (K_vx_coeff * E₀) * (2 * K_vx_coeff * E_max) := by
        have q1 := mul_le_mul (mul_le_mul_of_nonneg_left hc3 (by norm_num : (0 : ℝ) ≤ 4))
          hK_vx_le hK_vx_nn (by positivity)
        have q2 : 2 * K_vx ≤ 2 * K_vx_coeff * E_max := by
          have := mul_le_mul_of_nonneg_left hK_vx_max zero_le_two
          linarith only [this, show 2 * (K_vx_coeff * E_max) = 2 * K_vx_coeff * E_max by ring]
        exact mul_le_mul q1 q2 (by positivity) (by positivity)
      have p3 : 4 * c₁ ^ 3 * V_sup_bar * (C_vxx_coeff * E₀) ≤
          4 * c₁_bar ^ 3 * V_sup_bar * (C_vxx_coeff * E₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc3 (by norm_num)) hVsup_nn) hCvxx_nn
      have p4 : 4 * c₁ ^ 5 * V_sup_bar * K_vx * C_eta_bar ^ 2 ≤
          4 * c₁_bar ^ 5 * V_sup_bar * (K_vx_coeff * E₀) * C_eta_bar ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc5 (by norm_num)) hVsup_nn) hK_vx_le hK_vx_nn
          (by positivity)) (sq_nonneg C_eta_bar)
      have hsum := add_le_add p1 (add_le_add (add_le_add p2 p3) p4)
      exact hsum.trans_eq (by ring)
    have hcont_spatial : ∀ {g : ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) →
        ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, g x s) (Set.Icc 0 T) := by
      intro g hg; rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
      obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := T + 1))).uniformContinuousOn_of_continuous
          (hg.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)) (ε / 4) (by linarith only [hε])
      refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rw [← intervalIntegral.integral_sub (intIccUt (by norm_num) (sliceUt hg hs.1))
        (intIccUt (by norm_num) (sliceUt hg ht₀.1))]
      calc
        |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
            ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                (intIccUt (by norm_num) ((sliceUt hg hs.1).sub (sliceUt hg ht₀.1)).abs)
                intervalIntegrable_const fun x hx ↦
                (hmod (x, s) ⟨hx, hs.1, by linarith only [hs.2]⟩
                  (x, t₀) ⟨hx, ht₀.1, by linarith only [ht₀.2]⟩ ?_).le
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              exact lt_of_lt_of_le hdist (min_le_left _ _)
        _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ < ε := by linarith only [hε]
    have hcont_uy : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.uy y s ^ 2) (Set.Icc 0 T) :=
      (hcont_spatial ((lreg.vx_cont.pow 2).div tr.ηx_cont
        fun p hp ↦ (tr.ηx_pos hp.1 hp.2).ne')).congr fun _ hs ↦ tr.eulerian_uy_l2_eq_lagrangian hs.1
    have hcont_uyt : ContinuousOn (fun s ↦ ∫ y in (a s)..(b s), sol.uyt y s ^ 2) (Set.Icc 0 T) :=
      (hcont_spatial (((tr.pull_domain_cont sol.uyt_cont).pow 2).mul tr.ηx_cont)).congr
        fun _ hs ↦ tr.integral_eulerian_eq_lagrangian hs.1
          ((sliceDom sol.uyt_cont hs.1).pow 2)
    have hcont_vxt : ContinuousOn
        (fun s ↦ 4 * c₁ * (Real.exp ((c₂ / 8) * s) * ∫ x in (-1 : ℝ)..1, lreg.vxt x s ^ 2))
        (Set.Icc 0 T) :=
      continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).mul (hcont_spatial (lreg.vxt_cont.pow 2)))
    have hcont_exp : ContinuousOn (fun s ↦ C_exp_loc * Real.exp (-(c₂ / 4) * s)) (Set.Icc 0 T) :=
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id))
    have hmono := intervalIntegral.integral_mono_on hT
      (intIccUt hT (hcont_uy.add hcont_uyt)) (intIccUt hT (hcont_vxt.add hcont_exp))
      fun s hs ↦ by
        have h1 := huy_bd hs.1; have h2 := huyt_bd hs.1
        have hsum := add_le_add h1 h2
        exact hsum.trans_eq (by dsimp only [Pi.add_apply]; ring)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (intIccUt hT hcont_vxt) (intIccUt hT hcont_exp),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hdiss_T : ∫ s in (0 : ℝ)..T,
        ((∫ y in (a s)..(b s), sol.uy y s ^ 2) + ∫ y in (a s)..(b s), sol.uyt y s ^ 2) ≤
        C₂_bar * E₀ := by
      have hb1 : 4 * c₁ * ∫ s in (0 : ℝ)..T,
          Real.exp ((c₂ / 8) * s) * ∫ x in (-1 : ℝ)..1, lreg.vxt x s ^ 2 ≤
          4 * c₁_bar * (W_vxt_coeff * E₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc₁_le (by norm_num)) hvxt_int
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
          (by positivity)
      have hb2 : C_exp_loc * ∫ s in (0 : ℝ)..T, Real.exp (-(c₂ / 4) * s) ≤
          ((c₁_bar * (2 * K_vx_coeff) +
            (4 * c₁_bar ^ 3 * K_vx_coeff * (2 * K_vx_coeff * E_max) +
              4 * c₁_bar ^ 3 * V_sup_bar * C_vxx_coeff +
              4 * c₁_bar ^ 5 * V_sup_bar * K_vx_coeff * C_eta_bar ^ 2)) * E₀) *
          (4 * inv_c₂_bar) :=
        mul_le_mul hC_exp_le hint_exp4
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ (Real.exp_pos _).le) (by positivity)
      exact hmono.trans ((add_le_add hb1 hb2).trans_eq (by dsimp only [C₂_bar]; ring))
    have htot := add_le_add hE_T hdiss_T
    have hstrict : (C₁_bar + C₂_bar) * E₀ < (C₁_bar + C₂_bar + 1) * E₀ := by
      linarith only [hE₀_pos, show (C₁_bar + C₂_bar + 1) * E₀ =
        (C₁_bar + C₂_bar) * E₀ + E₀ by ring]
    exact (htot.trans_eq (by ring)).trans_lt hstrict

/-- Per-solution **Theorem 1** derived directly from
`thm_pressureless_uniform`. -/
theorem LagrangianTrajectoryMap.thm_pressureless {μ : ℝ} {a b : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
    {sol : EulerianPressurelessSol μ a b ρ u} (tr : LagrangianTrajectoryMap sol)
    (hμ : 0 < μ) (hmom : ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 = 0)
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀) :
    Tendsto (fun t ↦ b t - a t) atTop
      (𝓝 (∫ y in (-1 : ℝ)..1, Real.exp (-(1 / μ) * ∫ y' in (-1 : ℝ)..y, ρ y' 0 * u y' 0))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t →
      (∫ y in (a t)..(b t), ρ y t * u y t ^ 2) +
        (∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ((∫ y in (a s)..(b s), sol.uy y s ^ 2) +
          (∫ y in (a s)..(b s), sol.uyt y s ^ 2))) < C * E₀) := by
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hρ_c := (sliceDom sol.ρ_cont le_rfl).mono hsub0
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩ hρ_c
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hρ_c
  obtain ⟨M_uy0, hMuy0_nn, hMuy0_bd⟩ := sup_bound_Icc_ut (by norm_num : (-1 : ℝ) ≤ 1)
    ((sliceDom sol.uy_cont le_rfl).mono hsub0)
  have hE₀_nn : 0 ≤ E₀ := by
    have h0 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦ (sol.ρ_pos le_rfl (hsub0 hy)).le
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    have h2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
    linarith
  obtain ⟨C, hC_pos, hunif⟩ := thm_pressureless_uniform hμ
    (sol.ρ_pos le_rfl (hsub0 hx_min)) (hmin hx_max) hE₀_nn hMuy0_nn
  obtain ⟨hlen, hene⟩ := hunif sol tr hmom
    (fun x hx ↦ ⟨hmin hx, hmax hx⟩) hMuy0_bd hE₀ le_rfl
  exact ⟨hlen, C, hC_pos, hene⟩

/-- **General-momentum Theorem 1 via Galilean invariance (Remark 1(ii))**: for any global strong
solution `sol` with $\Omega(0) = (-1, 1)$ and center-of-mass velocity
$U_0 = \frac{\int_{-1}^1 \rho_0 u_0}{\int_{-1}^1 \rho_0}$ equipped with a trajectory bridge `tr_U`
in the Galilean frame `sol.galileanShift U₀`, the domain length $b(t) - a(t)$ converges to the
zero-momentum terminal length formula applied to $u_0 - U_0$, and the Galilean-frame energy and
dissipation satisfy the strict Theorem 1 bound. -/
theorem EulerianPressurelessSol.thm_pressureless_general {μ : ℝ} {a b : ℝ → ℝ}
    {ρ u : ℝ → ℝ → ℝ} (sol : EulerianPressurelessSol μ a b ρ u) (hμ : 0 < μ)
    (U₀ : ℝ) (hU₀ : U₀ = (∫ y in (a 0)..(b 0), ρ y 0 * u y 0) / ∫ y in (a 0)..(b 0), ρ y 0)
    (tr_U : LagrangianTrajectoryMap (sol.galileanShift U₀))
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * (u y 0 - U₀) ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * (sol.ut y 0 + U₀ * sol.uy y 0) ^ 2) ≤ E₀) :
    Tendsto (fun t ↦ b t - a t) atTop
      (𝓝 (∫ y in (-1 : ℝ)..1,
        Real.exp (-(1 / μ) * ∫ y' in (-1 : ℝ)..y, ρ y' 0 * (u y' 0 - U₀)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t →
      (∫ y in (a t - U₀ * t)..(b t - U₀ * t),
        ρ (y + U₀ * t) t * (u (y + U₀ * t) t - U₀) ^ 2) +
      (∫ y in (a t - U₀ * t)..(b t - U₀ * t),
        ρ (y + U₀ * t) t * (sol.ut (y + U₀ * t) t + U₀ * sol.uy (y + U₀ * t) t) ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ((∫ y in (a s - U₀ * s)..(b s - U₀ * s), sol.uy (y + U₀ * s) s ^ 2) +
          (∫ y in (a s - U₀ * s)..(b s - U₀ * s),
            (sol.uyt (y + U₀ * s) s + U₀ * sol.uyy (y + U₀ * s) s) ^ 2))) < C * E₀) := by
  have ha0 : a 0 = -1 := by simpa [galileanLeft_apply] using tr_U.a_init
  have hb0 : b 0 = 1 := by simpa [galileanRight_apply] using tr_U.b_init
  have hmom_U : ∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 = 0 := by
    have h0 := sol.galileanShift_zero_momentum
    dsimp only at h0
    rw [← hU₀] at h0
    simpa [galileanLeft_apply, galileanRight_apply, ha0, hb0] using h0
  have hE₀_U : (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * (sol.galileanShift U₀).ut y 0 ^ 2) ≤ E₀ := by
    simpa [galileanRho_apply, galileanVel_apply,
      EulerianPressurelessSol.galileanShift_ut_apply] using hE₀
  obtain ⟨hlen, C, hC_pos, hene⟩ := tr_U.thm_pressureless hμ hmom_U hE₀_U
  refine ⟨?_, C, hC_pos, fun {t} ht ↦ ?_⟩
  · simpa [galileanLeft_apply, galileanRight_apply, galileanRho_apply, galileanVel_apply,
      sub_sub_sub_cancel_right]
      using hlen
  · simpa [galileanLeft_apply, galileanRight_apply, galileanRho_apply, galileanVel_apply,
      EulerianPressurelessSol.galileanShift_ut_apply,
      EulerianPressurelessSol.galileanShift_uy_apply,
      EulerianPressurelessSol.galileanShift_uyt_apply] using hene ht

/-- **Non-vacuity & moving-boundary instantiation of Theorem 1**: for any $\mu > 0$, $\rho_c > 0$,
$\delta > 0$, and $u_c \ne 0$, the spatially inhomogeneous, time-dependent, moving-boundary flow
`inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c` ($\rho_y \not\equiv 0$, $\rho_t \not\equiv 0$,
$\dot a = \dot b = u_c \ne 0$) satisfies all hypotheses of `thm_pressureless_uniform` in its
zero-momentum Galilean frame `inhomogeneousTranslatingEulerianSol μ ρ_c δ 0`. -/
theorem inhomogeneousTranslating_satisfies_thm1 {μ ρ_c δ u_c : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ_c) (hδ : 0 < δ) (huc : u_c ≠ 0) :
    let sol := inhomogeneousTranslatingEulerianSol μ ρ_c δ 0 hρ hδ.le
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ.le).ρy (1 / 2) 0 ≠ 0 ∧
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ.le).ρt (1 / 2) 0 ≠ 0 ∧
    Tendsto (fun t : ℝ ↦ (1 + u_c * t) - (-1 + u_c * t)) atTop (𝓝 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t →
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * (0 : ℝ) ^ 2) +
        (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * sol.ut y t ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ((∫ y in (-1 : ℝ)..1, sol.uy y s ^ 2) +
          (∫ y in (-1 : ℝ)..1, sol.uyt y s ^ 2))) < C * (2 * (ρ_c + δ))) := by
  intro sol
  let tr := inhomogeneousTranslatingBridge μ ρ_c δ 0 hρ hδ.le
  obtain ⟨hne_y, hne_t, _⟩ := inhomogeneousTranslating_nontrivial (μ := μ) hρ hδ huc
  have hmom : ∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * (0 : ℝ) = 0 := by simp
  have hE₀ : (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * (0 : ℝ) ^ 2) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * sol.ut y 0 ^ 2) ≤
      2 * (ρ_c + δ) := by
    have hm : ∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 ≤
        ∫ _ in (-1 : ℝ)..1, (ρ_c + δ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccUt (by norm_num) (by
          have hc : Continuous (fun y : ℝ ↦ inhomogeneousDensity ρ_c δ 0 y 0) := by
            simp only [inhomogeneousDensity_apply]; fun_prop
          exact hc.continuousOn))
        intervalIntegrable_const
      intro x hx
      simp only [inhomogeneousDensity_apply]
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have h1 : (1 - (x - 0 * 0) ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [sol]
    simp only [inhomogeneousTranslatingEulerianSol_ut_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero,
      intervalIntegral.integral_zero, add_zero]
    linarith
  obtain ⟨hlen, C, hC_pos, hene⟩ := tr.thm_pressureless hμ hmom hE₀
  refine ⟨hne_y, hne_t, ?_, C, hC_pos, fun {t} ht ↦ ?_⟩
  · exact tendsto_const_nhds.congr fun _ ↦ by ring
  · dsimp only [sol]; simpa using hene ht

end
end

end Papers.arxiv_2504_05130
