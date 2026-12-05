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
public import Papers.arxiv_2504_05130.AlmostPressurelessFlow

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Free-Boundary Bijectivity & Classical Uniqueness for Almost-Pressureless Flow

Formalization of Lagrangian-to-Eulerian free-boundary bijectivity and classical uniqueness of
global solutions to the compressible Navier–Stokes–Fourier system in both Lagrangian coordinates
and moving-boundary Eulerian coordinates, for
Xin Liu, *Viscous pressureless flows with free boundary in one space dimension: The constant
viscosity case*, `arXiv:2504.05130` (Theorem 2).

## Main Theorems

- `LagrangianNSFSol.eta_strictMonoOn` & `LagrangianNSFSol.eta_bijOn_Icc`:
  At every $t \ge 0$, the Lagrangian particle trajectory $x \mapsto \eta(x, t)$ is strictly
  increasing on $[-1, 1]$ and maps $[-1, 1]$ bijectively onto $[\eta(-1, t), \eta(1, t)]$.
- `LagrangianNSFSol.unique`: Classical uniqueness of global Lagrangian solutions
  $(\eta, v, \Theta)$ for given initial data $(\rho_0, v_0, \Theta_0)$ via a coupled
  velocity–Jacobian–temperature Grönwall energy difference inequality on $[0, T]$.
- `EulerianNSFSol.unique_of_trajectory`: Uniqueness of global moving-boundary Eulerian solutions
  $(a(t), b(t), \rho, u, \theta)$ sharing initial data on $[-1, 1]$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccNu {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceNu {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ}

/-- Strict spatial monotonicity of the Lagrangian particle map $x \mapsto \eta(x, t)$ on
$[-1, 1]$ for all $t \ge 0$, since $\eta_x(x, t) > 0$. -/
theorem eta_strictMonoOn (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (fun x ↦ sol.η x t) (Set.Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (sliceNu sol.η_cont ht) fun x hx ↦ by
    rw [(sol.hasDerivAt_η_x ht (interior_subset hx)).deriv]
    exact sol.ηx_pos (interior_subset hx) ht

/-- At every $t \ge 0$, the Lagrangian particle trajectory $x \mapsto \eta(x, t)$ is a bijection
from $[-1, 1]$ onto $[\eta(-1, t), \eta(1, t)]$, reconstructing the free boundary and inverse
Lagrangian coordinate. -/
theorem eta_bijOn_Icc (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) {t : ℝ} (ht : 0 ≤ t) :
    Set.BijOn (fun x ↦ sol.η x t) (Set.Icc (-1 : ℝ) 1)
      (Set.Icc (sol.η (-1) t) (sol.η 1 t)) := by
  have hmono := (sol.eta_strictMonoOn ht).monotoneOn
  refine ⟨fun x hx ↦ ⟨hmono ⟨le_rfl, by norm_num⟩ hx hx.1,
    hmono hx ⟨by norm_num, le_rfl⟩ hx.2⟩, (sol.eta_strictMonoOn ht).injOn, ?_⟩
  exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (sliceNu sol.η_cont ht)

/-- Pointwise quadratic absorption helper for the coupled NSF uniqueness energy inequality:
for $\mu_0 > 0$ and $\kappa_0 > 0$, dissipative terms $-2 \mu_0 (\delta v_x)^2 - 2 \kappa_0
(\delta \Theta_x)^2$ absorb all linear cross-couplings with $(\delta \eta_x, \delta \Theta)$. -/
private lemma nsf_diff_quadratic_bound {μ₀ κ₀ dvx dΘx dηx dΘ A₁ A₂ A₃ B₁ B₂ B₃ : ℝ}
    (hμ₀ : 0 < μ₀) (hκ₀ : 0 < κ₀) :
    -2 * μ₀ * dvx ^ 2 - 2 * κ₀ * dΘx ^ 2 +
      2 * dvx * (A₁ * dηx + A₂ * dΘ) +
      2 * dΘx * (A₃ * dηx) +
      2 * dΘ * (B₁ * dΘ + B₂ * dvx + B₃ * dηx) ≤
    ((2 * A₁ ^ 2) / μ₀ + A₃ ^ 2 / (2 * κ₀) + |B₃|) * dηx ^ 2 +
      ((2 * A₂ ^ 2) / μ₀ + B₂ ^ 2 / μ₀ + 2 * |B₁| + |B₃|) * dΘ ^ 2 := by
  have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
  have hκ₀_ne : κ₀ ≠ 0 := hκ₀.ne'
  -- Split $-2 \mu_0 dvx^2 = -\mu_0 dvx^2 - \mu_0 dvx^2$.
  have hy1 : -μ₀ * dvx ^ 2 + 2 * dvx * (A₁ * dηx + A₂ * dΘ) ≤
      ((2 * A₁ ^ 2) / μ₀) * dηx ^ 2 + ((2 * A₂ ^ 2) / μ₀) * dΘ ^ 2 := by
    have hsq1 : 0 ≤ (μ₀ * dvx - (A₁ * dηx + A₂ * dΘ)) ^ 2 / μ₀ :=
      div_nonneg (sq_nonneg _) hμ₀.le
    have hid1 : (μ₀ * dvx - (A₁ * dηx + A₂ * dΘ)) ^ 2 / μ₀ =
        μ₀ * dvx ^ 2 - 2 * dvx * (A₁ * dηx + A₂ * dΘ) +
          (A₁ * dηx + A₂ * dΘ) ^ 2 / μ₀ := by field_simp; ring
    have h2ab : (A₁ * dηx + A₂ * dΘ) ^ 2 / μ₀ ≤
        ((2 * A₁ ^ 2) / μ₀) * dηx ^ 2 + ((2 * A₂ ^ 2) / μ₀) * dΘ ^ 2 := by
      have hn : (A₁ * dηx + A₂ * dΘ) ^ 2 ≤ 2 * A₁ ^ 2 * dηx ^ 2 + 2 * A₂ ^ 2 * dΘ ^ 2 := by
        linarith only [sq_nonneg (A₁ * dηx - A₂ * dΘ),
          show (A₁ * dηx + A₂ * dΘ) ^ 2 + (A₁ * dηx - A₂ * dΘ) ^ 2 =
            2 * A₁ ^ 2 * dηx ^ 2 + 2 * A₂ ^ 2 * dΘ ^ 2 by ring]
      exact (div_le_div_of_nonneg_right hn hμ₀.le).trans_eq (by ring)
    linarith only [hsq1, hid1, h2ab]
  have hy2 : -2 * κ₀ * dΘx ^ 2 + 2 * dΘx * (A₃ * dηx) ≤
      (A₃ ^ 2 / (2 * κ₀)) * dηx ^ 2 := by
    have hsq2 : 0 ≤ (2 * κ₀ * dΘx - A₃ * dηx) ^ 2 / (2 * κ₀) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid2 : (2 * κ₀ * dΘx - A₃ * dηx) ^ 2 / (2 * κ₀) =
        2 * κ₀ * dΘx ^ 2 - 2 * dΘx * (A₃ * dηx) + (A₃ ^ 2 / (2 * κ₀)) * dηx ^ 2 := by
      field_simp; ring
    linarith only [hsq2, hid2]
  have hy3 : -μ₀ * dvx ^ 2 + 2 * dΘ * (B₂ * dvx) ≤ (B₂ ^ 2 / μ₀) * dΘ ^ 2 := by
    have hsq3 : 0 ≤ (μ₀ * dvx - B₂ * dΘ) ^ 2 / μ₀ := div_nonneg (sq_nonneg _) hμ₀.le
    have hid3 : (μ₀ * dvx - B₂ * dΘ) ^ 2 / μ₀ =
        μ₀ * dvx ^ 2 - 2 * dΘ * (B₂ * dvx) + (B₂ ^ 2 / μ₀) * dΘ ^ 2 := by
      field_simp; ring
    linarith only [hsq3, hid3]
  have hy4 : 2 * dΘ * (B₁ * dΘ) ≤ 2 * |B₁| * dΘ ^ 2 := by
    have hle : B₁ ≤ |B₁| := le_abs_self B₁
    have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg zero_le_two (sq_nonneg dΘ))
    linarith only [hm, show 2 * dΘ * (B₁ * dΘ) = B₁ * (2 * dΘ ^ 2) by ring,
      show 2 * |B₁| * dΘ ^ 2 = |B₁| * (2 * dΘ ^ 2) by ring]
  have hy5 : 2 * dΘ * (B₃ * dηx) ≤ |B₃| * dηx ^ 2 + |B₃| * dΘ ^ 2 := by
    have habs : 2 * dΘ * (B₃ * dηx) ≤ |B₃| * (2 * |dΘ| * |dηx|) := by
      calc
        2 * dΘ * (B₃ * dηx) ≤ |2 * dΘ * (B₃ * dηx)| := le_abs_self _
        _ = |B₃| * (2 * |dΘ| * |dηx|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
    have hsq : 2 * |dΘ| * |dηx| ≤ dηx ^ 2 + dΘ ^ 2 := by
      linarith only [sq_nonneg (|dηx| - |dΘ|), sq_abs dηx, sq_abs dΘ,
        show (|dηx| - |dΘ|) ^ 2 = |dηx| ^ 2 - 2 * |dΘ| * |dηx| + |dΘ| ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsq (abs_nonneg B₃)
    linarith only [habs, hm, show |B₃| * (dηx ^ 2 + dΘ ^ 2) =
      |B₃| * dηx ^ 2 + |B₃| * dΘ ^ 2 by ring]
  linarith only [hy1, hy2, hy3, hy4, hy5,
    show -2 * μ₀ * dvx ^ 2 - 2 * κ₀ * dΘx ^ 2 +
        2 * dvx * (A₁ * dηx + A₂ * dΘ) + 2 * dΘx * (A₃ * dηx) +
        2 * dΘ * (B₁ * dΘ + B₂ * dvx + B₃ * dηx) =
      (-μ₀ * dvx ^ 2 + 2 * dvx * (A₁ * dηx + A₂ * dΘ)) +
      (-2 * κ₀ * dΘx ^ 2 + 2 * dΘx * (A₃ * dηx)) +
      (-μ₀ * dvx ^ 2 + 2 * dΘ * (B₂ * dvx)) +
      (2 * dΘ * (B₁ * dΘ)) + (2 * dΘ * (B₃ * dηx)) by ring,
    show ((2 * A₁ ^ 2) / μ₀ + A₃ ^ 2 / (2 * κ₀) + |B₃|) * dηx ^ 2 +
        ((2 * A₂ ^ 2) / μ₀ + B₂ ^ 2 / μ₀ + 2 * |B₁| + |B₃|) * dΘ ^ 2 =
      (((2 * A₁ ^ 2) / μ₀) * dηx ^ 2 + ((2 * A₂ ^ 2) / μ₀) * dΘ ^ 2) +
      ((A₃ ^ 2 / (2 * κ₀)) * dηx ^ 2) + ((B₂ ^ 2 / μ₀) * dΘ ^ 2) +
      (2 * |B₁| * dΘ ^ 2) + (|B₃| * dηx ^ 2 + |B₃| * dΘ ^ 2) by ring]

/-- **Classical uniqueness of global solutions to `\eqref{sys:nsf-lg}`**: any two global
Lagrangian solutions `sol₁, sol₂ : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀` with $\mu > 0$, $\kappa > 0$,
and $M > 0$ coincide everywhere on $[-1, 1] \times [0, \infty)$. -/
theorem unique (hμ : 0 < μ) (hκ : 0 < κ) (hM : 0 < M)
    (sol₁ sol₂ : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) :
    ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
      sol₁.η x t = sol₂.η x t ∧ sol₁.v x t = sol₂.v x t ∧ sol₁.Θ x t = sol₂.Θ x t ∧
      sol₁.ηx x t = sol₂.ηx x t ∧ sol₁.vx x t = sol₂.vx x t ∧ sol₁.Θx x t = sol₂.Θx x t := by
  have hM_ne : M ≠ 0 := hM.ne'
  obtain ⟨x_ρmin, hx_ρmin, hρ_min_on⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by norm_num⟩ sol₁.ρ₀_cont
  obtain ⟨x_ρmax, _, hρ_max_on⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by norm_num⟩ sol₁.ρ₀_cont
  let ρ_min : ℝ := ρ₀ x_ρmin
  let ρ_max : ℝ := ρ₀ x_ρmax
  have hρ_min_pos : 0 < ρ_min := sol₁.ρ₀_pos hx_ρmin
  have hρ_max_pos : 0 < ρ_max := hρ_min_pos.trans_le (hρ_max_on hx_ρmin)
  have hcore : ∀ {T : ℝ}, 0 ≤ T →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol₁.v x T = sol₂.v x T) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol₁.ηx x T = sol₂.ηx x T) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol₁.Θ x T = sol₂.Θ x T) := by
    intro T hT
    have hR_comp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T) :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T))
    have hR_ne : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩, le_rfl, hT⟩
    have hsub_R : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    obtain ⟨p_η1min, hp_η1min, hη1_min⟩ :=
      hR_comp.exists_isMinOn hR_ne (sol₁.ηx_cont.mono hsub_R)
    obtain ⟨p_η2min, hp_η2min, hη2_min⟩ :=
      hR_comp.exists_isMinOn hR_ne (sol₂.ηx_cont.mono hsub_R)
    obtain ⟨p_η1max, hp_η1max, hη1_max⟩ :=
      hR_comp.exists_isMaxOn hR_ne (sol₁.ηx_cont.mono hsub_R)
    let η_min : ℝ := min (sol₁.ηx p_η1min.1 p_η1min.2) (sol₂.ηx p_η2min.1 p_η2min.2)
    let η_max : ℝ := sol₁.ηx p_η1max.1 p_η1max.2
    have hη_min_pos : 0 < η_min :=
      lt_min (sol₁.ηx_pos hp_η1min.1 hp_η1min.2.1) (sol₂.ηx_pos hp_η2min.1 hp_η2min.2.1)
    have hη_max_pos : 0 < η_max := sol₁.ηx_pos hp_η1max.1 hp_η1max.2.1
    obtain ⟨p_vx1, _, hvx1_max⟩ :=
      hR_comp.exists_isMaxOn hR_ne (sol₁.vx_cont.mono hsub_R).norm
    obtain ⟨p_vx2, _, hvx2_max⟩ :=
      hR_comp.exists_isMaxOn hR_ne (sol₂.vx_cont.mono hsub_R).norm
    obtain ⟨p_Θ2, _, hΘ2_max⟩ :=
      hR_comp.exists_isMaxOn hR_ne (sol₂.Θ_cont.mono hsub_R).norm
    obtain ⟨p_Θx2, _, hΘx2_max⟩ :=
      hR_comp.exists_isMaxOn hR_ne (sol₂.Θx_cont.mono hsub_R).norm
    let M_vx : ℝ := max ‖sol₁.vx p_vx1.1 p_vx1.2‖ ‖sol₂.vx p_vx2.1 p_vx2.2‖
    let M_Θ : ℝ := ‖sol₂.Θ p_Θ2.1 p_Θ2.2‖
    let M_Θx : ℝ := ‖sol₂.Θx p_Θx2.1 p_Θx2.2‖
    have hMvx_nn : 0 ≤ M_vx := le_max_of_le_left (norm_nonneg _)
    have hMΘ_nn : 0 ≤ M_Θ := norm_nonneg _
    have hMΘx_nn : 0 ≤ M_Θx := norm_nonneg _
    let μ₀ : ℝ := μ / η_max
    let κ₀ : ℝ := κ / η_max
    have hμ₀_pos : 0 < μ₀ := div_pos hμ hη_max_pos
    have hκ₀_pos : 0 < κ₀ := div_pos hκ hη_max_pos
    -- Uniform upper bounds on the cross-coupling coefficients over $R_T$.
    let C_A1 : ℝ := 1 + (μ * M_vx + (1 / M ^ 2) * ρ_max * M_Θ) / η_min ^ 2
    let C_A2 : ℝ := (1 / M ^ 2) * ρ_max / η_min
    let C_A3 : ℝ := κ * M_Θx / η_min ^ 2
    let C_B1 : ℝ := (1 / M ^ 2) * ρ_max * M_vx / η_min
    let C_B2 : ℝ := ((1 / M ^ 2) * ρ_max * M_Θ + 2 * μ * M_vx) / η_min
    let C_B3 : ℝ := ((1 / M ^ 2) * ρ_max * M_Θ * M_vx + μ * M_vx ^ 2) / η_min ^ 2
    let K_η : ℝ := (2 * C_A1 ^ 2) / μ₀ + C_A3 ^ 2 / (2 * κ₀) + C_B3
    let K_Θ : ℝ := ((2 * C_A2 ^ 2) / μ₀ + C_B2 ^ 2 / μ₀ + 2 * C_B1 + C_B3) / ρ_min
    let K : ℝ := max K_η K_Θ + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ K_η := by
        dsimp only [K_η, C_A1, C_A3, C_B3]; positivity
      dsimp only [K]
      linarith [le_max_left K_η K_Θ]
    let E_diff : ℝ → ℝ := fun s ↦
      (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2) +
        (∫ x in (-1 : ℝ)..1, (sol₁.ηx x s - sol₂.ηx x s) ^ 2) +
        (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.Θ x s - sol₂.Θ x s) ^ 2)
    let E_diff' : ℝ → ℝ := fun s ↦
      (∫ x in (-1 : ℝ)..1, 2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) *
        (sol₁.vt x s - sol₂.vt x s)) +
      (∫ x in (-1 : ℝ)..1, 2 * (sol₁.ηx x s - sol₂.ηx x s) *
        (sol₁.vx x s - sol₂.vx x s)) +
      (∫ x in (-1 : ℝ)..1, 2 * ρ₀ x * (sol₁.Θ x s - sol₂.Θ x s) *
        (sol₁.Θt x s - sol₂.Θt x s))
    have hρ_swap : ContinuousOn (fun s x ↦ ρ₀ x).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      sol₁.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hswap : ∀ {f : ℝ → ℝ → ℝ},
        ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) →
        ContinuousOn (fun s x ↦ f x s).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      fun hf ↦ hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hFt1 : ContinuousOn
        (fun r x ↦ 2 * ρ₀ x * (sol₁.v x r - sol₂.v x r) * (sol₁.vt x r - sol₂.vt x r)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      (((continuousOn_const.mul hρ_swap).mul ((hswap sol₁.v_cont).sub
        (hswap sol₂.v_cont))).mul ((hswap sol₁.vt_cont).sub (hswap sol₂.vt_cont)))
    have hFt2 : ContinuousOn
        (fun r x ↦ 2 * (sol₁.ηx x r - sol₂.ηx x r) * (sol₁.vx x r - sol₂.vx x r)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      ((continuousOn_const.mul ((hswap sol₁.ηx_cont).sub (hswap sol₂.ηx_cont))).mul
        ((hswap sol₁.vx_cont).sub (hswap sol₂.vx_cont)))
    have hFt3 : ContinuousOn
        (fun r x ↦ 2 * ρ₀ x * (sol₁.Θ x r - sol₂.Θ x r) * (sol₁.Θt x r - sol₂.Θt x r)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      (((continuousOn_const.mul hρ_swap).mul ((hswap sol₁.Θ_cont).sub
        (hswap sol₂.Θ_cont))).mul ((hswap sol₁.Θt_cont).sub (hswap sol₂.Θt_cont)))
    have hEd_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt E_diff (E_diff' s) (Set.Icc 0 T) s := by
      intro s hs
      have hd1 := hasDerivWithinAt_integral_Icc
        (F := fun r x ↦ ρ₀ x * (sol₁.v x r - sol₂.v x r) ^ 2)
        (Ft := fun r x ↦ 2 * ρ₀ x * (sol₁.v x r - sol₂.v x r) * (sol₁.vt x r - sol₂.vt x r))
        (fun r hr ↦ sol₁.ρ₀_cont.mul (((sliceNu sol₁.v_cont hr).sub
          (sliceNu sol₂.v_cont hr)).pow 2)) hFt1
        (fun r hr x hx ↦ by
          convert (((sol₁.hasDerivWithinAt_v_t hx hr).sub
            (sol₂.hasDerivWithinAt_v_t hx hr)).pow 2).const_mul (ρ₀ x) using 1
          dsimp only [Pi.sub_apply]; ring) hs.1
      have hd2 := hasDerivWithinAt_integral_Icc
        (F := fun r x ↦ (sol₁.ηx x r - sol₂.ηx x r) ^ 2)
        (Ft := fun r x ↦ 2 * (sol₁.ηx x r - sol₂.ηx x r) * (sol₁.vx x r - sol₂.vx x r))
        (fun r hr ↦ ((sliceNu sol₁.ηx_cont hr).sub (sliceNu sol₂.ηx_cont hr)).pow 2) hFt2
        (fun r hr x hx ↦ by
          convert ((sol₁.hasDerivWithinAt_ηx_t hx hr).sub
            (sol₂.hasDerivWithinAt_ηx_t hx hr)).pow 2 using 1
          dsimp only [Pi.sub_apply]; ring) hs.1
      have hd3 := hasDerivWithinAt_integral_Icc
        (F := fun r x ↦ ρ₀ x * (sol₁.Θ x r - sol₂.Θ x r) ^ 2)
        (Ft := fun r x ↦ 2 * ρ₀ x * (sol₁.Θ x r - sol₂.Θ x r) * (sol₁.Θt x r - sol₂.Θt x r))
        (fun r hr ↦ sol₁.ρ₀_cont.mul (((sliceNu sol₁.Θ_cont hr).sub
          (sliceNu sol₂.Θ_cont hr)).pow 2)) hFt3
        (fun r hr x hx ↦ by
          convert (((sol₁.hasDerivWithinAt_Θ_t hx hr).sub
            (sol₂.hasDerivWithinAt_Θ_t hx hr)).pow 2).const_mul (ρ₀ x) using 1
          dsimp only [Pi.sub_apply]; ring) hs.1
      exact ((hd1.add hd2).add hd3).mono fun _ h ↦ h.1
    have hEd_ineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E_diff' s ≤ K * E_diff s := by
      intro s hs
      let flux_v1 : ℝ → ℝ := fun x ↦
        μ * (sol₁.vx x s / sol₁.ηx x s) - (1 / M ^ 2) * (ρ₀ x * sol₁.Θ x s / sol₁.ηx x s)
      let flux_v2 : ℝ → ℝ := fun x ↦
        μ * (sol₂.vx x s / sol₂.ηx x s) - (1 / M ^ 2) * (ρ₀ x * sol₂.Θ x s / sol₂.ηx x s)
      let flux_Θ1 : ℝ → ℝ := fun x ↦ κ * (sol₁.Θx x s / sol₁.ηx x s)
      let flux_Θ2 : ℝ → ℝ := fun x ↦ κ * (sol₂.Θx x s / sol₂.ηx x s)
      let src_Θ1 : ℝ → ℝ := fun x ↦
        (1 / M ^ 2) * ρ₀ x * sol₁.Θ x s * (sol₁.vx x s / sol₁.ηx x s) -
          μ * (sol₁.vx x s ^ 2 / sol₁.ηx x s)
      let src_Θ2 : ℝ → ℝ := fun x ↦
        (1 / M ^ 2) * ρ₀ x * sol₂.Θ x s * (sol₂.vx x s / sol₂.ηx x s) -
          μ * (sol₂.vx x s ^ 2 / sol₂.ηx x s)
      have hflux_v_c : ContinuousOn (fun x ↦ flux_v1 x - flux_v2 x) (Set.Icc (-1) 1) := by
        dsimp only [flux_v1, flux_v2]
        exact ((continuousOn_const.mul ((sliceNu sol₁.vx_cont hs.1).div
            (sliceNu sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul ((sol₁.ρ₀_cont.mul (sliceNu sol₁.Θ_cont hs.1)).div
            (sliceNu sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne'))).sub
          ((continuousOn_const.mul ((sliceNu sol₂.vx_cont hs.1).div
            (sliceNu sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul ((sol₁.ρ₀_cont.mul (sliceNu sol₂.Θ_cont hs.1)).div
            (sliceNu sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne')))
      have hibp_v : ∫ x in (-1 : ℝ)..1,
          2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) * (sol₁.vt x s - sol₂.vt x s) =
          ∫ x in (-1 : ℝ)..1, -2 * (sol₁.vx x s - sol₂.vx x s) * (flux_v1 x - flux_v2 x) := by
        have hrew : (fun x ↦ 2 * ρ₀ x * (sol₁.v x s - sol₂.v x s) *
            (sol₁.vt x s - sol₂.vt x s)) =
            fun x ↦ 2 * ((sol₁.v x s - sol₂.v x s) *
              (ρ₀ x * sol₁.vt x s - ρ₀ x * sol₂.vt x s)) := by ext x; ring
        have hibp0 := integral_mul_deriv_eq_zero_of_Ioo
          (u := fun x ↦ sol₁.v x s - sol₂.v x s)
          (v := fun x ↦ flux_v1 x - flux_v2 x)
          (u' := fun x ↦ sol₁.vx x s - sol₂.vx x s)
          (v' := fun x ↦ ρ₀ x * sol₁.vt x s - ρ₀ x * sol₂.vt x s)
          ((sliceNu sol₁.v_cont hs.1).sub (sliceNu sol₂.v_cont hs.1)) hflux_v_c
          (fun _ hx ↦ (sol₁.hasDerivAt_v_x hs.1 ⟨hx.1.le, hx.2.le⟩).sub
            (sol₂.hasDerivAt_v_x hs.1 ⟨hx.1.le, hx.2.le⟩))
          (fun _ hx ↦ (sol₁.pde_v ⟨hx.1.le, hx.2.le⟩ hs.1).sub
            (sol₂.pde_v ⟨hx.1.le, hx.2.le⟩ hs.1))
          ((sliceNu sol₁.vx_cont hs.1).sub (sliceNu sol₂.vx_cont hs.1))
          ((sol₁.ρ₀_cont.mul (sliceNu sol₁.vt_cont hs.1)).sub
            (sol₁.ρ₀_cont.mul (sliceNu sol₂.vt_cont hs.1)))
          (by dsimp only [flux_v1, flux_v2];
              simp [sol₁.v_bc_left hs.1, sol₂.v_bc_left hs.1,
                sol₁.Θ_bc_left hs.1, sol₂.Θ_bc_left hs.1])
          (by dsimp only [flux_v1, flux_v2];
              simp [sol₁.v_bc_right hs.1, sol₂.v_bc_right hs.1,
                sol₁.Θ_bc_right hs.1, sol₂.Θ_bc_right hs.1])
        rw [hrew, intervalIntegral.integral_const_mul, hibp0, mul_neg,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr; intro x _; ring
      have hflux_Θ_c : ContinuousOn (fun x ↦ flux_Θ1 x - flux_Θ2 x) (Set.Icc (-1) 1) := by
        dsimp only [flux_Θ1, flux_Θ2]
        exact (continuousOn_const.mul ((sliceNu sol₁.Θx_cont hs.1).div
          (sliceNu sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul ((sliceNu sol₂.Θx_cont hs.1).div
            (sliceNu sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne'))
      have hsrc_Θ_c : ContinuousOn (fun x ↦ src_Θ1 x - src_Θ2 x) (Set.Icc (-1) 1) := by
        dsimp only [src_Θ1, src_Θ2]
        have hc1 : ContinuousOn src_Θ1 (Set.Icc (-1) 1) :=
          (((continuousOn_const.mul sol₁.ρ₀_cont).mul (sliceNu sol₁.Θ_cont hs.1)).mul
            ((sliceNu sol₁.vx_cont hs.1).div (sliceNu sol₁.ηx_cont hs.1)
              fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul (((sliceNu sol₁.vx_cont hs.1).pow 2).div
            (sliceNu sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne'))
        have hc2 : ContinuousOn src_Θ2 (Set.Icc (-1) 1) :=
          (((continuousOn_const.mul sol₁.ρ₀_cont).mul (sliceNu sol₂.Θ_cont hs.1)).mul
            ((sliceNu sol₂.vx_cont hs.1).div (sliceNu sol₂.ηx_cont hs.1)
              fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne')).sub
          (continuousOn_const.mul (((sliceNu sol₂.vx_cont hs.1).pow 2).div
            (sliceNu sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne'))
        exact hc1.sub hc2
      have hibp_Θ : ∫ x in (-1 : ℝ)..1,
          2 * ρ₀ x * (sol₁.Θ x s - sol₂.Θ x s) * (sol₁.Θt x s - sol₂.Θt x s) =
          ∫ x in (-1 : ℝ)..1, (-2 * (sol₁.Θx x s - sol₂.Θx x s) * (flux_Θ1 x - flux_Θ2 x) -
            2 * (sol₁.Θ x s - sol₂.Θ x s) * (src_Θ1 x - src_Θ2 x)) := by
        let dF_Θ : ℝ → ℝ := fun x ↦
          (ρ₀ x * sol₁.Θt x s + src_Θ1 x) - (ρ₀ x * sol₂.Θt x s + src_Θ2 x)
        have hdF_c : ContinuousOn dF_Θ (Set.Icc (-1) 1) :=
          ((sol₁.ρ₀_cont.mul (sliceNu sol₁.Θt_cont hs.1)).add
            (((continuousOn_const.mul sol₁.ρ₀_cont).mul (sliceNu sol₁.Θ_cont hs.1)).mul
              ((sliceNu sol₁.vx_cont hs.1).div (sliceNu sol₁.ηx_cont hs.1)
                fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne') |>.sub
              (continuousOn_const.mul (((sliceNu sol₁.vx_cont hs.1).pow 2).div
                (sliceNu sol₁.ηx_cont hs.1) fun _ hx ↦ (sol₁.ηx_pos hx hs.1).ne')))).sub
          ((sol₁.ρ₀_cont.mul (sliceNu sol₂.Θt_cont hs.1)).add
            (((continuousOn_const.mul sol₁.ρ₀_cont).mul (sliceNu sol₂.Θ_cont hs.1)).mul
              ((sliceNu sol₂.vx_cont hs.1).div (sliceNu sol₂.ηx_cont hs.1)
                fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne') |>.sub
              (continuousOn_const.mul (((sliceNu sol₂.vx_cont hs.1).pow 2).div
                (sliceNu sol₂.ηx_cont hs.1) fun _ hx ↦ (sol₂.ηx_pos hx hs.1).ne'))))
        have hibp0 := integral_mul_deriv_eq_zero_of_Ioo
          (u := fun x ↦ sol₁.Θ x s - sol₂.Θ x s)
          (v := fun x ↦ flux_Θ1 x - flux_Θ2 x)
          (u' := fun x ↦ sol₁.Θx x s - sol₂.Θx x s)
          (v' := dF_Θ)
          ((sliceNu sol₁.Θ_cont hs.1).sub (sliceNu sol₂.Θ_cont hs.1)) hflux_Θ_c
          (fun _ hx ↦ (sol₁.hasDerivAt_Θ_x hs.1 ⟨hx.1.le, hx.2.le⟩).sub
            (sol₂.hasDerivAt_Θ_x hs.1 ⟨hx.1.le, hx.2.le⟩))
          (fun x hx ↦ by
            convert (sol₁.pde_Θ ⟨hx.1.le, hx.2.le⟩ hs.1).sub
              (sol₂.pde_Θ ⟨hx.1.le, hx.2.le⟩ hs.1) using 1
            dsimp only [dF_Θ, src_Θ1, src_Θ2]; ring)
          ((sliceNu sol₁.Θx_cont hs.1).sub (sliceNu sol₂.Θx_cont hs.1)) hdF_c
          (by simp [sol₁.Θ_bc_left hs.1, sol₂.Θ_bc_left hs.1])
          (by simp [sol₁.Θ_bc_right hs.1, sol₂.Θ_bc_right hs.1])
        have hsplit : (fun x ↦ 2 * ρ₀ x * (sol₁.Θ x s - sol₂.Θ x s) *
            (sol₁.Θt x s - sol₂.Θt x s)) =
            fun x ↦ 2 * ((sol₁.Θ x s - sol₂.Θ x s) * dF_Θ x) -
              2 * (sol₁.Θ x s - sol₂.Θ x s) * (src_Θ1 x - src_Θ2 x) := by
          ext x; dsimp only [dF_Θ]; ring
        have hc_a : ContinuousOn (fun x ↦ 2 * ((sol₁.Θ x s - sol₂.Θ x s) * dF_Θ x))
            (Set.Icc (-1) 1) :=
          continuousOn_const.mul
            (((sliceNu sol₁.Θ_cont hs.1).sub (sliceNu sol₂.Θ_cont hs.1)).mul hdF_c)
        have hc_b : ContinuousOn
            (fun x ↦ 2 * (sol₁.Θ x s - sol₂.Θ x s) * (src_Θ1 x - src_Θ2 x)) (Set.Icc (-1) 1) :=
          (continuousOn_const.mul
            ((sliceNu sol₁.Θ_cont hs.1).sub (sliceNu sol₂.Θ_cont hs.1))).mul hsrc_Θ_c
        have hc_c : ContinuousOn
            (fun x ↦ -2 * (sol₁.Θx x s - sol₂.Θx x s) * (flux_Θ1 x - flux_Θ2 x))
            (Set.Icc (-1) 1) :=
          (continuousOn_const.mul
            ((sliceNu sol₁.Θx_cont hs.1).sub (sliceNu sol₂.Θx_cont hs.1))).mul hflux_Θ_c
        have hint_a := intIccNu (by norm_num) hc_a
        have hint_b := intIccNu (by norm_num) hc_b
        have hint_c := intIccNu (by norm_num) hc_c
        rw [hsplit, intervalIntegral.integral_sub hint_a hint_b,
          intervalIntegral.integral_const_mul, hibp0, mul_neg,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        have h1 : (fun x ↦ -(2 * ((sol₁.Θx x s - sol₂.Θx x s) * (flux_Θ1 x - flux_Θ2 x)))) =
            fun x ↦ -2 * (sol₁.Θx x s - sol₂.Θx x s) * (flux_Θ1 x - flux_Θ2 x) := by ext x; ring
        rw [h1, ← intervalIntegral.integral_sub hint_c hint_b]
      -- Combine all three integrals into a single spatial integral on $[-1, 1]$.
      dsimp only [E_diff', E_diff]
      rw [hibp_v, hibp_Θ]
      have hc_v : ContinuousOn
          (fun x ↦ -2 * (sol₁.vx x s - sol₂.vx x s) * (flux_v1 x - flux_v2 x))
          (Set.Icc (-1) 1) :=
        (continuousOn_const.mul
          ((sliceNu sol₁.vx_cont hs.1).sub (sliceNu sol₂.vx_cont hs.1))).mul hflux_v_c
      have hc_η : ContinuousOn
          (fun x ↦ 2 * (sol₁.ηx x s - sol₂.ηx x s) * (sol₁.vx x s - sol₂.vx x s))
          (Set.Icc (-1) 1) :=
        (continuousOn_const.mul
          ((sliceNu sol₁.ηx_cont hs.1).sub (sliceNu sol₂.ηx_cont hs.1))).mul
          ((sliceNu sol₁.vx_cont hs.1).sub (sliceNu sol₂.vx_cont hs.1))
      have hc_Θ : ContinuousOn
          (fun x ↦ -2 * (sol₁.Θx x s - sol₂.Θx x s) * (flux_Θ1 x - flux_Θ2 x) -
            2 * (sol₁.Θ x s - sol₂.Θ x s) * (src_Θ1 x - src_Θ2 x)) (Set.Icc (-1) 1) :=
        (((continuousOn_const.mul
          ((sliceNu sol₁.Θx_cont hs.1).sub (sliceNu sol₂.Θx_cont hs.1))).mul hflux_Θ_c).sub
          ((continuousOn_const.mul
            ((sliceNu sol₁.Θ_cont hs.1).sub (sliceNu sol₂.Θ_cont hs.1))).mul hsrc_Θ_c))
      have hc_R1 : ContinuousOn
          (fun x ↦ ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2) (Set.Icc (-1) 1) :=
        sol₁.ρ₀_cont.mul (((sliceNu sol₁.v_cont hs.1).sub (sliceNu sol₂.v_cont hs.1)).pow 2)
      have hc_R2 : ContinuousOn
          (fun x ↦ (sol₁.ηx x s - sol₂.ηx x s) ^ 2) (Set.Icc (-1) 1) :=
        ((sliceNu sol₁.ηx_cont hs.1).sub (sliceNu sol₂.ηx_cont hs.1)).pow 2
      have hc_R3 : ContinuousOn
          (fun x ↦ ρ₀ x * (sol₁.Θ x s - sol₂.Θ x s) ^ 2) (Set.Icc (-1) 1) :=
        sol₁.ρ₀_cont.mul (((sliceNu sol₁.Θ_cont hs.1).sub (sliceNu sol₂.Θ_cont hs.1)).pow 2)
      have hint_v := intIccNu (by norm_num) hc_v
      have hint_η := intIccNu (by norm_num) hc_η
      have hint_Θ := intIccNu (by norm_num) hc_Θ
      have hint_R1 := intIccNu (by norm_num) hc_R1
      have hint_R2 := intIccNu (by norm_num) hc_R2
      have hint_R3 := intIccNu (by norm_num) hc_R3
      rw [← intervalIntegral.integral_add hint_v hint_η,
        ← intervalIntegral.integral_add (hint_v.add hint_η) hint_Θ,
        ← intervalIntegral.integral_add hint_R1 hint_R2,
        ← intervalIntegral.integral_add (hint_R1.add hint_R2) hint_R3,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hint_v.add hint_η).add hint_Θ) (((hint_R1.add hint_R2).add hint_R3).const_mul K) ?_
      intro x hx
      dsimp only [Pi.add_apply, flux_v1, flux_v2, flux_Θ1, flux_Θ2, src_Θ1, src_Θ2]
      have hη1_pos := sol₁.ηx_pos hx hs.1
      have hη2_pos := sol₂.ηx_pos hx hs.1
      have hη1_ne := hη1_pos.ne'
      have hη2_ne := hη2_pos.ne'
      have hη1_ge : η_min ≤ sol₁.ηx x s :=
        (min_le_left _ _).trans (show sol₁.ηx p_η1min.1 p_η1min.2 ≤ sol₁.ηx x s from
          hη1_min (a := (x, s)) ⟨hx, hs⟩)
      have hη2_ge : η_min ≤ sol₂.ηx x s :=
        (min_le_right _ _).trans (show sol₂.ηx p_η2min.1 p_η2min.2 ≤ sol₂.ηx x s from
          hη2_min (a := (x, s)) ⟨hx, hs⟩)
      have hη1_le : sol₁.ηx x s ≤ η_max :=
        show sol₁.ηx x s ≤ sol₁.ηx p_η1max.1 p_η1max.2 from hη1_max (a := (x, s)) ⟨hx, hs⟩
      have hρ_ge : ρ_min ≤ ρ₀ x := hρ_min_on hx
      have hρ_le : ρ₀ x ≤ ρ_max := hρ_max_on hx
      have hρ_nn := (sol₁.ρ₀_pos hx).le
      have hvx1_bd : |sol₁.vx x s| ≤ M_vx := by
        have h : ‖sol₁.vx x s‖ ≤ ‖sol₁.vx p_vx1.1 p_vx1.2‖ := hvx1_max (a := (x, s)) ⟨hx, hs⟩
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have hvx2_bd : |sol₂.vx x s| ≤ M_vx := by
        have h : ‖sol₂.vx x s‖ ≤ ‖sol₂.vx p_vx2.1 p_vx2.2‖ := hvx2_max (a := (x, s)) ⟨hx, hs⟩
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_right _ _)
      have hΘ2_bd : |sol₂.Θ x s| ≤ M_Θ := by
        have h : ‖sol₂.Θ x s‖ ≤ M_Θ := hΘ2_max (a := (x, s)) ⟨hx, hs⟩
        rwa [Real.norm_eq_abs] at h
      have hΘx2_bd : |sol₂.Θx x s| ≤ M_Θx := by
        have h : ‖sol₂.Θx x s‖ ≤ M_Θx := hΘx2_max (a := (x, s)) ⟨hx, hs⟩
        rwa [Real.norm_eq_abs] at h
      set dvx := sol₁.vx x s - sol₂.vx x s
      set dΘx := sol₁.Θx x s - sol₂.Θx x s
      set dηx := sol₁.ηx x s - sol₂.ηx x s
      set dΘ := sol₁.Θ x s - sol₂.Θ x s
      let A₁ := 1 + (μ * sol₂.vx x s - (1 / M ^ 2) * ρ₀ x * sol₂.Θ x s) /
        (sol₁.ηx x s * sol₂.ηx x s)
      let A₂ := (1 / M ^ 2) * ρ₀ x / sol₁.ηx x s
      let A₃ := κ * sol₂.Θx x s / (sol₁.ηx x s * sol₂.ηx x s)
      let B₁ := -(1 / M ^ 2) * ρ₀ x * sol₁.vx x s / sol₁.ηx x s
      let B₂ := (-(1 / M ^ 2) * ρ₀ x * sol₂.Θ x s + μ * (sol₁.vx x s + sol₂.vx x s)) /
        sol₁.ηx x s
      let B₃ := ((1 / M ^ 2) * ρ₀ x * sol₂.Θ x s * sol₂.vx x s - μ * sol₂.vx x s ^ 2) /
        (sol₁.ηx x s * sol₂.ηx x s)
      have halg :
          -2 * dvx * ((μ * (sol₁.vx x s / sol₁.ηx x s) -
              1 / M ^ 2 * (ρ₀ x * sol₁.Θ x s / sol₁.ηx x s)) -
            (μ * (sol₂.vx x s / sol₂.ηx x s) -
              1 / M ^ 2 * (ρ₀ x * sol₂.Θ x s / sol₂.ηx x s))) +
          2 * dηx * dvx +
          (-2 * dΘx * (κ * (sol₁.Θx x s / sol₁.ηx x s) - κ * (sol₂.Θx x s / sol₂.ηx x s)) -
            2 * dΘ * ((1 / M ^ 2 * ρ₀ x * sol₁.Θ x s * (sol₁.vx x s / sol₁.ηx x s) -
                μ * (sol₁.vx x s ^ 2 / sol₁.ηx x s)) -
              (1 / M ^ 2 * ρ₀ x * sol₂.Θ x s * (sol₂.vx x s / sol₂.ηx x s) -
                μ * (sol₂.vx x s ^ 2 / sol₂.ηx x s)))) =
          -(2 * μ / sol₁.ηx x s) * dvx ^ 2 - (2 * κ / sol₁.ηx x s) * dΘx ^ 2 +
          2 * dvx * (A₁ * dηx + A₂ * dΘ) +
          2 * dΘx * (A₃ * dηx) +
          2 * dΘ * (B₁ * dΘ + B₂ * dvx + B₃ * dηx) := by
        dsimp only [dvx, dΘx, dηx, dΘ, A₁, A₂, A₃, B₁, B₂, B₃]
        field_simp; ring
      have hdiss_v : (2 * μ₀) * dvx ^ 2 ≤ (2 * μ / sol₁.ηx x s) * dvx ^ 2 := by
        have hd : 2 * μ₀ ≤ 2 * μ / sol₁.ηx x s := by
          dsimp only [μ₀]; rw [show 2 * (μ / η_max) = 2 * μ / η_max by ring]
          exact div_le_div_of_nonneg_left (by positivity) hη1_pos hη1_le
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg dvx)
      have hdiss_Θ : (2 * κ₀) * dΘx ^ 2 ≤ (2 * κ / sol₁.ηx x s) * dΘx ^ 2 := by
        have hd : 2 * κ₀ ≤ 2 * κ / sol₁.ηx x s := by
          dsimp only [κ₀]; rw [show 2 * (κ / η_max) = 2 * κ / η_max by ring]
          exact div_le_div_of_nonneg_left (by positivity) hη1_pos hη1_le
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg dΘx)
      have hquad := nsf_diff_quadratic_bound (dvx := dvx) (dΘx := dΘx) (dηx := dηx) (dΘ := dΘ)
        (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (B₁ := B₁) (B₂ := B₂) (B₃ := B₃) hμ₀_pos hκ₀_pos
      have hη_prod_ge : η_min ^ 2 ≤ sol₁.ηx x s * sol₂.ηx x s := by
        rw [sq]; exact mul_le_mul hη1_ge hη2_ge hη_min_pos.le hη1_pos.le
      -- Bound $|A_1|, |A_2|, |A_3|, |B_1|, |B_2|, |B_3|$ on $R_T$.
      have hA1_abs : |A₁| ≤ C_A1 := by
        dsimp only [A₁, C_A1]
        have hn : |μ * sol₂.vx x s - (1 / M ^ 2) * ρ₀ x * sol₂.Θ x s| ≤
            μ * M_vx + (1 / M ^ 2) * ρ_max * M_Θ := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hvx2_bd hμ.le
          · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2), abs_of_nonneg hρ_nn]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (by positivity))
              hΘ2_bd (abs_nonneg _) (by positivity)
        have hdiv_le : |(μ * sol₂.vx x s - (1 / M ^ 2) * ρ₀ x * sol₂.Θ x s) /
            (sol₁.ηx x s * sol₂.ηx x s)| ≤
            (μ * M_vx + (1 / M ^ 2) * ρ_max * M_Θ) / η_min ^ 2 := by
          rw [abs_div, abs_of_pos (mul_pos hη1_pos hη2_pos)]
          exact (div_le_div_of_nonneg_right hn (mul_pos hη1_pos hη2_pos).le).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hη_min_pos 2) hη_prod_ge)
        exact (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl hdiv_le)
      have hA2_abs : |A₂| ≤ C_A2 := by
        dsimp only [A₂, C_A2]
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_of_nonneg hρ_nn, abs_of_pos hη1_pos]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_le (by positivity)) hη1_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hη_min_pos hη1_ge)
      have hA3_abs : |A₃| ≤ C_A3 := by
        dsimp only [A₃, C_A3]
        rw [abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (mul_pos hη1_pos hη2_pos)]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΘx2_bd hκ.le)
          (mul_pos hη1_pos hη2_pos).le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hη_min_pos 2) hη_prod_ge)
      have hB1_abs : |B₁| ≤ C_B1 := by
        dsimp only [B₁, C_B1]
        rw [show -(1 / M ^ 2) * ρ₀ x * sol₁.vx x s / sol₁.ηx x s =
          -((1 / M ^ 2) * ρ₀ x * sol₁.vx x s / sol₁.ηx x s) by ring,
          abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_of_nonneg hρ_nn, abs_of_pos hη1_pos]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (by positivity))
            hvx1_bd (abs_nonneg _) (by positivity)) hη1_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hη_min_pos hη1_ge)
      have hB2_abs : |B₂| ≤ C_B2 := by
        dsimp only [B₂, C_B2]
        have hn : |-(1 / M ^ 2) * ρ₀ x * sol₂.Θ x s + μ * (sol₁.vx x s + sol₂.vx x s)| ≤
            (1 / M ^ 2) * ρ_max * M_Θ + 2 * μ * M_vx := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [show -(1 / M ^ 2) * ρ₀ x * sol₂.Θ x s = -((1 / M ^ 2) * ρ₀ x * sol₂.Θ x s) by ring,
              abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
              abs_of_nonneg hρ_nn]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (by positivity))
              hΘ2_bd (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_pos hμ]
            have hsum_vx : |sol₁.vx x s + sol₂.vx x s| ≤ 2 * M_vx :=
              (abs_add_le _ _).trans (by linarith only [hvx1_bd, hvx2_bd])
            exact (mul_le_mul_of_nonneg_left hsum_vx hμ.le).trans_eq (by ring)
        rw [abs_div, abs_of_pos hη1_pos]
        exact (div_le_div_of_nonneg_right hn hη1_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hη_min_pos hη1_ge)
      have hB3_abs : |B₃| ≤ C_B3 := by
        dsimp only [B₃, C_B3]
        have hn : |(1 / M ^ 2) * ρ₀ x * sol₂.Θ x s * sol₂.vx x s - μ * sol₂.vx x s ^ 2| ≤
            (1 / M ^ 2) * ρ_max * M_Θ * M_vx + μ * M_vx ^ 2 := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
              abs_of_nonneg hρ_nn]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (by positivity))
              hΘ2_bd (abs_nonneg _) (by positivity)) hvx2_bd (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_pos hμ, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hvx2_bd 2) hμ.le
        rw [abs_div, abs_of_pos (mul_pos hη1_pos hη2_pos)]
        exact (div_le_div_of_nonneg_right hn (mul_pos hη1_pos hη2_pos).le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hη_min_pos 2) hη_prod_ge)
      have hA1_sq : A₁ ^ 2 ≤ C_A1 ^ 2 := by
        rw [← sq_abs A₁]; exact pow_le_pow_left₀ (abs_nonneg _) hA1_abs 2
      have hA2_sq : A₂ ^ 2 ≤ C_A2 ^ 2 := by
        rw [← sq_abs A₂]; exact pow_le_pow_left₀ (abs_nonneg _) hA2_abs 2
      have hA3_sq : A₃ ^ 2 ≤ C_A3 ^ 2 := by
        rw [← sq_abs A₃]; exact pow_le_pow_left₀ (abs_nonneg _) hA3_abs 2
      have hB2_sq : B₂ ^ 2 ≤ C_B2 ^ 2 := by
        rw [← sq_abs B₂]; exact pow_le_pow_left₀ (abs_nonneg _) hB2_abs 2
      have hcoeff_η : (2 * A₁ ^ 2) / μ₀ + A₃ ^ 2 / (2 * κ₀) + |B₃| ≤ K := by
        have h1 : (2 * A₁ ^ 2) / μ₀ + A₃ ^ 2 / (2 * κ₀) + |B₃| ≤ K_η := by
          dsimp only [K_η]
          exact add_le_add (add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA1_sq zero_le_two) hμ₀_pos.le)
            (div_le_div_of_nonneg_right hA3_sq (by positivity))) hB3_abs
        dsimp only [K]; linarith only [h1, le_max_left K_η K_Θ]
      have hcoeff_Θ : ((2 * A₂ ^ 2) / μ₀ + B₂ ^ 2 / μ₀ + 2 * |B₁| + |B₃|) * dΘ ^ 2 ≤
          K * (ρ₀ x * dΘ ^ 2) := by
        have hc1 : (2 * A₂ ^ 2) / μ₀ + B₂ ^ 2 / μ₀ + 2 * |B₁| + |B₃| ≤ K_Θ * ρ_min := by
          have hsum : (2 * A₂ ^ 2) / μ₀ + B₂ ^ 2 / μ₀ + 2 * |B₁| + |B₃| ≤
              (2 * C_A2 ^ 2) / μ₀ + C_B2 ^ 2 / μ₀ + 2 * C_B1 + C_B3 :=
            add_le_add (add_le_add (add_le_add
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA2_sq zero_le_two) hμ₀_pos.le)
              (div_le_div_of_nonneg_right hB2_sq hμ₀_pos.le))
              (mul_le_mul_of_nonneg_left hB1_abs zero_le_two)) hB3_abs
          have hKΘ_eq : K_Θ * ρ_min = (2 * C_A2 ^ 2) / μ₀ + C_B2 ^ 2 / μ₀ + 2 * C_B1 + C_B3 := by
            dsimp only [K_Θ]; have := hρ_min_pos.ne'; field_simp
          exact hsum.trans_eq hKΘ_eq.symm
        have hc2 : K_Θ * ρ_min ≤ K * ρ₀ x := by
          have hK_ge : K_Θ ≤ K := by dsimp only [K]; linarith only [le_max_right K_η K_Θ]
          exact (mul_le_mul_of_nonneg_right hK_ge hρ_min_pos.le).trans
            (mul_le_mul_of_nonneg_left hρ_ge hK_pos.le)
        exact (mul_le_mul_of_nonneg_right (hc1.trans hc2) (sq_nonneg dΘ)).trans_eq (by ring)
      have hη_term := mul_le_mul_of_nonneg_right hcoeff_η (sq_nonneg dηx)
      have hv_nn : 0 ≤ K * (ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2) :=
        mul_nonneg hK_pos.le (mul_nonneg hρ_nn (sq_nonneg _))
      linarith only [halg, hdiss_v, hdiss_Θ, hquad, hη_term, hcoeff_Θ, hv_nn,
        show -(2 * μ / sol₁.ηx x s) * dvx ^ 2 - (2 * κ / sol₁.ηx x s) * dΘx ^ 2 =
          -((2 * μ / sol₁.ηx x s) * dvx ^ 2) - ((2 * κ / sol₁.ηx x s) * dΘx ^ 2) by ring,
        show -2 * μ₀ * dvx ^ 2 - 2 * κ₀ * dΘx ^ 2 =
          -((2 * μ₀) * dvx ^ 2) - ((2 * κ₀) * dΘx ^ 2) by ring,
        show K * (ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2 + dηx ^ 2 + ρ₀ x * dΘ ^ 2) =
          K * (ρ₀ x * (sol₁.v x s - sol₂.v x s) ^ 2) + K * dηx ^ 2 + K * (ρ₀ x * dΘ ^ 2) by ring]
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
      have h3 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.Θ x 0 - sol₂.Θ x 0) ^ 2 =
          ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only
        rw [sol₁.Θ_init hx, sol₂.Θ_init hx]; ring
      rw [h1, h2, h3]; simp
    have hEd_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ E_diff s := fun s _ ↦ add_nonneg
      (add_nonneg
        (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _))
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _))
    have hzero := gronwall_eq_zero_of_deriv_le hEd_nn hEd0 hEd_deriv hEd_ineq ⟨hT, le_rfl⟩
    have hn1 : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x T - sol₂.v x T) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _)
    have hn2 : 0 ≤ ∫ x in (-1 : ℝ)..1, (sol₁.ηx x T - sol₂.ηx x T) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hn3 : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.Θ x T - sol₂.Θ x T) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol₁.ρ₀_pos hx).le (sq_nonneg _)
    dsimp only [E_diff] at hzero
    have hv_int0 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.v x T - sol₂.v x T) ^ 2 = 0 := by
      linarith only [hzero, hn1, hn2, hn3]
    have hηx_int0 : ∫ x in (-1 : ℝ)..1, 1 * (sol₁.ηx x T - sol₂.ηx x T) ^ 2 = 0 := by
      simp only [one_mul]; linarith only [hzero, hn1, hn2, hn3]
    have hΘ_int0 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol₁.Θ x T - sol₂.Θ x T) ^ 2 = 0 := by
      linarith only [hzero, hn1, hn2, hn3]
    refine ⟨fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_integral_mul_sq_eq_zero
        sol₁.ρ₀_cont (fun _ hy ↦ sol₁.ρ₀_pos hy)
        (show ContinuousOn (fun y ↦ sol₁.v y T - sol₂.v y T) (Set.Icc (-1) 1) from
          (sliceNu sol₁.v_cont hT).sub (sliceNu sol₂.v_cont hT)) hv_int0 hx),
      fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_integral_mul_sq_eq_zero
        continuousOn_const (fun _ _ ↦ zero_lt_one)
        (show ContinuousOn (fun y ↦ sol₁.ηx y T - sol₂.ηx y T) (Set.Icc (-1) 1) from
          (sliceNu sol₁.ηx_cont hT).sub (sliceNu sol₂.ηx_cont hT)) hηx_int0 hx),
      fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_integral_mul_sq_eq_zero
        sol₁.ρ₀_cont (fun _ hy ↦ sol₁.ρ₀_pos hy)
        (show ContinuousOn (fun y ↦ sol₁.Θ y T - sol₂.Θ y T) (Set.Icc (-1) 1) from
          (sliceNu sol₁.Θ_cont hT).sub (sliceNu sol₂.Θ_cont hT)) hΘ_int0 hx)⟩
  intro x hx t ht
  obtain ⟨hv_eq, hηx_eq, hΘ_eq⟩ := hcore ht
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
  have hΘx_eq : sol₁.Θx x t = sol₂.Θx x t := by
    have hd : HasDerivWithinAt (fun y ↦ sol₁.Θ y t - sol₂.Θ y t)
        (sol₁.Θx x t - sol₂.Θx x t) (Set.Icc (-1) 1) x :=
      ((sol₁.hasDerivAt_Θ_x ht hx).sub (sol₂.hasDerivAt_Θ_x ht hx)).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (sol₁.Θx x t - sol₂.Θx x t) (Set.Icc (-1) 1) x :=
      hd.congr (fun y hy ↦ (sub_eq_zero.mpr (hΘ_eq y hy)).symm)
        (sub_eq_zero.mpr (hΘ_eq x hx)).symm
    have hdz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc (-1) 1) x :=
      hasDerivWithinAt_const x _ 0
    have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx
    exact sub_eq_zero.mp ((hd0.derivWithin hu).symm.trans (hdz.derivWithin hu))
  exact ⟨hη_eq, hv_eq x hx, hΘ_eq x hx, hηx_eq x hx, hvx_eq, hΘx_eq⟩

end LagrangianNSFSol

/-- **Uniqueness of global Eulerian solutions to `\eqref{sys:NSF-flow}`**: any two global
Eulerian Navier–Stokes–Fourier solutions equipped with Lagrangian trajectory bridges and sharing
initial data $(\rho(\cdot, 0), u(\cdot, 0), \theta(\cdot, 0))$ on $[-1, 1]$ have identical moving
boundaries $a_1(t) = a_2(t)$, $b_1(t) = b_2(t)$ and identical density, velocity, and temperature
fields on $[a_1(t), b_1(t)]$ for all $t \ge 0$. -/
theorem EulerianNSFSol.unique_of_trajectory {μ κ M : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hM : 0 < M)
    {a₁ b₁ a₂ b₂ : ℝ → ℝ} {ρ₁ u₁ θ₁ ρ₂ u₂ θ₂ : ℝ → ℝ → ℝ}
    (sol₁ : EulerianNSFSol μ κ M a₁ b₁ ρ₁ u₁ θ₁) (tr₁ : NSFLagrangianTrajectoryMap sol₁)
    (sol₂ : EulerianNSFSol μ κ M a₂ b₂ ρ₂ u₂ θ₂) (tr₂ : NSFLagrangianTrajectoryMap sol₂)
    (hρ₀ : ∀ x, ρ₁ x 0 = ρ₂ x 0)
    (hu₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u₁ x 0 = u₂ x 0)
    (hθ₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, θ₁ x 0 = θ₂ x 0) :
    ∀ {t : ℝ}, 0 ≤ t →
      a₁ t = a₂ t ∧ b₁ t = b₂ t ∧
      ∀ {y : ℝ}, y ∈ Set.Icc (a₁ t) (b₁ t) →
        ρ₁ y t = ρ₂ y t ∧ u₁ y t = u₂ y t ∧ θ₁ y t = θ₂ y t := by
  let l₁ := tr₁.toLagrangianNSFSol hμ
  let raw₂ := tr₂.toLagrangianNSFSol hμ
  let l₂ : LagrangianNSFSol μ κ M (fun x ↦ ρ₁ x 0) (fun x ↦ u₁ x 0) (fun x ↦ θ₁ x 0) :=
    { η := raw₂.η, ηx := raw₂.ηx, ηxx := raw₂.ηxx,
      v := raw₂.v, vx := raw₂.vx, vxx := raw₂.vxx,
      vt := raw₂.vt, vxt := raw₂.vxt, vtt := raw₂.vtt,
      Θ := raw₂.Θ, Θx := raw₂.Θx, Θxx := raw₂.Θxx,
      Θt := raw₂.Θt, Θxt := raw₂.Θxt, Θtt := raw₂.Θtt,
      ρ₀_cont := l₁.ρ₀_cont, ρ₀_pos := l₁.ρ₀_pos,
      v₀_cont := l₁.v₀_cont, Θ₀_cont := l₁.Θ₀_cont, Θ₀_nonneg := l₁.Θ₀_nonneg,
      η_cont := raw₂.η_cont, ηx_cont := raw₂.ηx_cont, ηxx_cont := raw₂.ηxx_cont,
      v_cont := raw₂.v_cont, vx_cont := raw₂.vx_cont, vxx_cont := raw₂.vxx_cont,
      vt_cont := raw₂.vt_cont, vxt_cont := raw₂.vxt_cont, vtt_cont := raw₂.vtt_cont,
      Θ_cont := raw₂.Θ_cont, Θx_cont := raw₂.Θx_cont, Θxx_cont := raw₂.Θxx_cont,
      Θt_cont := raw₂.Θt_cont, Θxt_cont := raw₂.Θxt_cont, Θtt_cont := raw₂.Θtt_cont,
      hasDerivAt_η_x := raw₂.hasDerivAt_η_x, hasDerivAt_ηx_x := raw₂.hasDerivAt_ηx_x,
      hasDerivAt_v_x := raw₂.hasDerivAt_v_x, hasDerivAt_vx_x := raw₂.hasDerivAt_vx_x,
      hasDerivAt_vt_x := raw₂.hasDerivAt_vt_x,
      hasDerivAt_Θ_x := raw₂.hasDerivAt_Θ_x, hasDerivAt_Θx_x := raw₂.hasDerivAt_Θx_x,
      hasDerivAt_Θt_x := raw₂.hasDerivAt_Θt_x,
      hasDerivWithinAt_η_t := raw₂.hasDerivWithinAt_η_t,
      hasDerivWithinAt_ηx_t := raw₂.hasDerivWithinAt_ηx_t,
      hasDerivWithinAt_v_t := raw₂.hasDerivWithinAt_v_t,
      hasDerivWithinAt_vx_t := raw₂.hasDerivWithinAt_vx_t,
      hasDerivWithinAt_vt_t := raw₂.hasDerivWithinAt_vt_t,
      hasDerivWithinAt_Θ_t := raw₂.hasDerivWithinAt_Θ_t,
      hasDerivWithinAt_Θx_t := raw₂.hasDerivWithinAt_Θx_t,
      hasDerivWithinAt_Θt_t := raw₂.hasDerivWithinAt_Θt_t,
      ηx_pos := raw₂.ηx_pos, Θ_nonneg := raw₂.Θ_nonneg,
      η_init := raw₂.η_init, ηx_init := raw₂.ηx_init,
      v_init := fun hx ↦ (raw₂.v_init hx).trans (hu₀ _ hx).symm,
      Θ_init := fun hx ↦ (raw₂.Θ_init hx).trans (hθ₀ _ hx).symm,
      v_bc_left := raw₂.v_bc_left, v_bc_right := raw₂.v_bc_right,
      vxt_bc_left := raw₂.vxt_bc_left, vxt_bc_right := raw₂.vxt_bc_right,
      Θ_bc_left := raw₂.Θ_bc_left, Θ_bc_right := raw₂.Θ_bc_right,
      Θt_bc_left := raw₂.Θt_bc_left, Θt_bc_right := raw₂.Θt_bc_right,
      pde_v := fun {x} hx {_} ht ↦ by simp_rw [hρ₀]; exact raw₂.pde_v hx ht,
      pde_Θ := fun {x} hx {_} ht ↦ by simp_rw [hρ₀]; exact raw₂.pde_Θ hx ht }
  intro t ht
  have ha : a₁ t = a₂ t := by
    rw [← tr₁.η_left ht, ← tr₂.η_left ht]
    exact (LagrangianNSFSol.unique hμ hκ hM l₁ l₂ ⟨le_rfl, by norm_num⟩ ht).1
  have hb : b₁ t = b₂ t := by
    rw [← tr₁.η_right ht, ← tr₂.η_right ht]
    exact (LagrangianNSFSol.unique hμ hκ hM l₁ l₂ ⟨by norm_num, le_rfl⟩ ht).1
  refine ⟨ha, hb, fun {y} hy ↦ ?_⟩
  have hy_mem : y ∈ Set.Icc (l₁.η (-1) t) (l₁.η 1 t) := by
    dsimp only [l₁]
    simp only [NSFLagrangianTrajectoryMap.toLagrangianNSFSol_η_apply]
    rwa [tr₁.η_left ht, tr₁.η_right ht]
  obtain ⟨x, hx, hx_eq⟩ := (l₁.eta_bijOn_Icc ht).surjOn hy_mem
  dsimp only [l₁] at hx_eq
  simp only [NSFLagrangianTrajectoryMap.toLagrangianNSFSol_η_apply] at hx_eq
  obtain ⟨hη_x, hv_x, hΘ_x, hηx_x, _, _⟩ := LagrangianNSFSol.unique hμ hκ hM l₁ l₂ hx ht
  dsimp only [l₁, l₂, raw₂] at hη_x hv_x hΘ_x hηx_x
  simp only [NSFLagrangianTrajectoryMap.toLagrangianNSFSol_η_apply,
    NSFLagrangianTrajectoryMap.toLagrangianNSFSol_v_apply,
    NSFLagrangianTrajectoryMap.toLagrangianNSFSol_Θ_apply,
    NSFLagrangianTrajectoryMap.toLagrangianNSFSol_ηx_apply] at hη_x hv_x hΘ_x hηx_x
  have hx_eq2 : tr₂.η x t = y := hη_x.symm.trans hx_eq
  have hm1 := tr₁.mass_conservation hx ht
  have hm2 := tr₂.mass_conservation hx ht
  rw [hx_eq] at hm1 hv_x hΘ_x
  rw [hx_eq2, ← hηx_x, ← hρ₀ x] at hm2
  rw [hx_eq2] at hv_x hΘ_x
  have hη_ne : tr₁.ηx x t ≠ 0 := (tr₁.ηx_pos hx ht).ne'
  exact ⟨mul_right_cancel₀ hη_ne (hm1.trans hm2.symm), hv_x, hΘ_x⟩

end
end

end Papers.arxiv_2504_05130
