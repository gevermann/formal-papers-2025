module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars T. Kyllingstad, "Co-simulation errors
   due to step size changes", arXiv:2512.13845 (v1), https://arxiv.org/abs/2512.13845. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13845.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Fluid Reservoirs Co-Simulation Example

This module formalizes Section 4 of `arXiv:2512.13845v1`: two fluid reservoirs connected by a
laminar Hagen--Poiseuille pipe, coupled in co-simulation via a pressure--flow interface with
zero-order hold (ZOH) extrapolation.

## Main declarations

- `Papers.arxiv_2512_13845.reservoir_physical_reduction`: reduction of hydrostatic reservoir
  pressures and Hagen--Poiseuille pipe flow to hydraulic capacitance $C = A_{\mathrm{r}}/(\rho g)$
  and resistance $R = 8\pi\mu L / A_{\mathrm{p}}^2$.
- `Papers.arxiv_2512_13845.reservoir_continuous_conservation`: exact conservation of total fluid
  volume $V_1(\tau) + V_2(\tau) = V_1(0) + V_2(0)$ in the coupled continuous-time system.
- `Papers.arxiv_2512_13845.reservoir_continuous_exact_diff`: exact exponential decay
  $V_1(\tau) - V_2(\tau) = (V_1(0) - V_2(0))\exp(-2\tau/(CR))$ of the volume difference.
- `Papers.arxiv_2512_13845.reservoir_step_v1` and `Papers.arxiv_2512_13845.reservoir_step_v2`:
  exact analytical step recurrences for subsystems $S_1$ and $S_2$ under ZOH coupling.
- `Papers.arxiv_2512_13845.reservoir_step_discrepancy`,
  `Papers.arxiv_2512_13845.reservoir_injection_invariance`, and
  `Papers.arxiv_2512_13845.reservoir_step_discrepancy_taylor`: exact per-step volume discrepancy
  $\Delta V[n] = V_{\mathrm{total}}[n] - V_1[n] - V_2[n]$, invariance under instantaneous fluid
  injection, and leading-order Taylor approximation matching
  $-\frac{1}{2}Q_{S_2}^{(1)}[n]\Delta t[n]^2$.
- `Papers.arxiv_2512_13845.bangBangStepSize` and
  `Papers.arxiv_2512_13845.reservoir_benchmark_step_change`: repaired bang-bang macro step-size
  controller and verification of the step-size switch at $t = 1$ after fluid injection
  $\delta V = 1$.

## Source correspondence

- Physical model and capacitance/resistance reduction (Equations (38)–(41) and Figure 7):
  `paper.tex` lines 612–636.
- Co-simulation subsystems $S_1, S_2$ and coupling equations (Equations (42)–(47) and Figure 8):
  `paper.tex` lines 646–667.
- Repaired bang-bang step-size controller and benchmark setup (Equation (48)):
  `paper.tex` lines 683–698 (see also `README.md#formalization-notes`).
- Volume discrepancy $\Delta V = V - V_1 - V_2$:
  `paper.tex` lines 710–712.
-/

public section

open MeasureTheory intervalIntegral

namespace Papers.arxiv_2512_13845

/-! ### 1. Physical Parameter Reduction -/

/-- Hydrostatic pressure $p_i = \frac{\rho g V_i}{A_{\mathrm{r}}}$ at the bottom of a reservoir
with fluid volume $V_i$ and horizontal cross-sectional area $A_{\mathrm{r}}$. -/
noncomputable def reservoirPressure (ρ g Ar V : ℝ) : ℝ :=
  ρ * g * V / Ar

/-- Definitional equation for `reservoirPressure`. -/
theorem reservoirPressure_def (ρ g Ar V : ℝ) :
    reservoirPressure ρ g Ar V = ρ * g * V / Ar := by
  simp only [reservoirPressure]

/-- Evaluation lemma for `reservoirPressure`. -/
@[simp]
theorem reservoirPressure_apply (ρ g Ar V : ℝ) :
    reservoirPressure ρ g Ar V = ρ * g * V / Ar := by
  simp only [reservoirPressure]

/-- Hydraulic capacitance $C \equiv \frac{A_{\mathrm{r}}}{\rho g}$ of each reservoir. -/
noncomputable def hydraulicCapacitance (Ar ρ g : ℝ) : ℝ :=
  Ar / (ρ * g)

/-- Definitional equation for `hydraulicCapacitance`. -/
theorem hydraulicCapacitance_def (Ar ρ g : ℝ) :
    hydraulicCapacitance Ar ρ g = Ar / (ρ * g) := by
  simp only [hydraulicCapacitance]

/-- Evaluation lemma for `hydraulicCapacitance`. -/
@[simp]
theorem hydraulicCapacitance_apply (Ar ρ g : ℝ) :
    hydraulicCapacitance Ar ρ g = Ar / (ρ * g) := by
  simp only [hydraulicCapacitance]

/-- Hydraulic resistance $R \equiv \frac{8 \pi \mu L}{A_{\mathrm{p}}^2}$ of the connecting pipe
under laminar Hagen--Poiseuille flow. -/
noncomputable def hydraulicResistance (μ L Ap : ℝ) : ℝ :=
  8 * Real.pi * μ * L / Ap ^ 2

/-- Definitional equation for `hydraulicResistance`. -/
theorem hydraulicResistance_def (μ L Ap : ℝ) :
    hydraulicResistance μ L Ap = 8 * Real.pi * μ * L / Ap ^ 2 := by
  simp only [hydraulicResistance]

/-- Evaluation lemma for `hydraulicResistance`. -/
@[simp]
theorem hydraulicResistance_apply (μ L Ap : ℝ) :
    hydraulicResistance μ L Ap = 8 * Real.pi * μ * L / Ap ^ 2 := by
  simp only [hydraulicResistance]

/-- Positivity of hydraulic capacitance $C = A_{\mathrm{r}} / (\rho g)$ for positive physical
parameters. -/
theorem hydraulicCapacitance_pos {Ar ρ g : ℝ} (hAr : 0 < Ar) (hρ : 0 < ρ) (hg : 0 < g) :
    0 < hydraulicCapacitance Ar ρ g := by
  rw [hydraulicCapacitance_apply]
  positivity

/-- Positivity of hydraulic resistance $R = 8 \pi \mu L / A_{\mathrm{p}}^2$ for positive physical
parameters. -/
theorem hydraulicResistance_pos {μ L Ap : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hAp : 0 < Ap) :
    0 < hydraulicResistance μ L Ap := by
  rw [hydraulicResistance_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Reduction of hydrostatic reservoir pressures and Hagen--Poiseuille pipe flow to hydraulic
capacitance $C = A_{\mathrm{r}} / (\rho g)$ and hydraulic resistance
$R = 8\pi\mu L / A_{\mathrm{p}}^2$:
$p_i = V_i / C$ and $p_1 - p_2 = R Q \iff Q = (V_1 - V_2) / (C R)$. -/
theorem reservoir_physical_reduction {Ar ρ g μ L Ap : ℝ}
    (hAr : 0 < Ar) (hρ : 0 < ρ) (hg : 0 < g) (hμ : 0 < μ) (hL : 0 < L) (hAp : 0 < Ap)
    (V₁ V₂ Q : ℝ) :
    let C := hydraulicCapacitance Ar ρ g
    let R := hydraulicResistance μ L Ap
    0 < C ∧ 0 < R ∧
      reservoirPressure ρ g Ar V₁ = V₁ / C ∧
      reservoirPressure ρ g Ar V₂ = V₂ / C ∧
      (reservoirPressure ρ g Ar V₁ - reservoirPressure ρ g Ar V₂ = R * Q ↔
        Q = (V₁ - V₂) / (C * R)) := by
  dsimp only
  have hC : 0 < hydraulicCapacitance Ar ρ g := hydraulicCapacitance_pos hAr hρ hg
  have hR : 0 < hydraulicResistance μ L Ap := hydraulicResistance_pos hμ hL hAp
  have hp₁ : reservoirPressure ρ g Ar V₁ = V₁ / hydraulicCapacitance Ar ρ g := by
    simp only [reservoirPressure_apply, hydraulicCapacitance_apply]
    field_simp [hAr.ne', hρ.ne', hg.ne']
  have hp₂ : reservoirPressure ρ g Ar V₂ = V₂ / hydraulicCapacitance Ar ρ g := by
    simp only [reservoirPressure_apply, hydraulicCapacitance_apply]
    field_simp [hAr.ne', hρ.ne', hg.ne']
  refine ⟨hC, hR, hp₁, hp₂, ?_⟩
  rw [hp₁, hp₂]
  have hCne : hydraulicCapacitance Ar ρ g ≠ 0 := hC.ne'
  have hRne : hydraulicResistance μ L Ap ≠ 0 := hR.ne'
  constructor
  · intro h
    calc
      Q = (hydraulicResistance μ L Ap * Q) / hydraulicResistance μ L Ap := by
        field_simp [hRne]
      _ = (V₁ / hydraulicCapacitance Ar ρ g - V₂ / hydraulicCapacitance Ar ρ g) /
            hydraulicResistance μ L Ap := by rw [← h]
      _ = (V₁ - V₂) / (hydraulicCapacitance Ar ρ g * hydraulicResistance μ L Ap) := by
        field_simp [hCne, hRne]
  · intro h
    rw [h]
    field_simp [hCne, hRne]

/-! ### 2. Exact Continuous-Time Coupled System -/

/-- Volumetric flow rate $Q(V_1, V_2) = \frac{V_1 - V_2}{C R}$ from reservoir 1 to reservoir 2. -/
noncomputable def reservoirFlow (C R V₁ V₂ : ℝ) : ℝ :=
  (V₁ - V₂) / (C * R)

/-- Definitional equation for `reservoirFlow`. -/
theorem reservoirFlow_def (C R V₁ V₂ : ℝ) :
    reservoirFlow C R V₁ V₂ = (V₁ - V₂) / (C * R) := by
  simp only [reservoirFlow]

/-- Evaluation lemma for `reservoirFlow`. -/
@[simp]
theorem reservoirFlow_apply (C R V₁ V₂ : ℝ) :
    reservoirFlow C R V₁ V₂ = (V₁ - V₂) / (C * R) := by
  simp only [reservoirFlow]

/-- Exact conservation of total fluid volume $V_1(\tau) + V_2(\tau) = V_1(0) + V_2(0)$ in the
continuous-time coupled system $\dot{V}_1 = -Q$, $\dot{V}_2 = Q$. -/
theorem reservoir_continuous_conservation {C R : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ∀ τ, HasDerivAt V₁ (-reservoirFlow C R (V₁ τ) (V₂ τ)) τ)
    (hV₂ : ∀ τ, HasDerivAt V₂ (reservoirFlow C R (V₁ τ) (V₂ τ)) τ) (τ : ℝ) :
    V₁ τ + V₂ τ = V₁ 0 + V₂ 0 := by
  have hsum : ∀ s, HasDerivAt (fun t ↦ V₁ t + V₂ t) 0 s := fun s ↦ by
    convert (hV₁ s).add (hV₂ s) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hsum s).differentiableAt)
    (fun s ↦ (hsum s).deriv) τ 0

/-- Derivative of the continuous-time volume difference $V_1(\tau) - V_2(\tau)$ satisfies
$\frac{d}{d\tau}(V_1(\tau) - V_2(\tau)) = -\frac{2}{CR}(V_1(\tau) - V_2(\tau))$. -/
theorem reservoir_continuous_diff_deriv {C R : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ∀ τ, HasDerivAt V₁ (-reservoirFlow C R (V₁ τ) (V₂ τ)) τ)
    (hV₂ : ∀ τ, HasDerivAt V₂ (reservoirFlow C R (V₁ τ) (V₂ τ)) τ) (τ : ℝ) :
    HasDerivAt (fun t ↦ V₁ t - V₂ t) (-(2 / (C * R)) * (V₁ τ - V₂ τ)) τ := by
  convert (hV₁ τ).sub (hV₂ τ) using 1
  simp only [reservoirFlow_apply]
  ring

/-- Exact exponential solution for the continuous-time volume difference:
$V_1(\tau) - V_2(\tau) = (V_1(0) - V_2(0))\exp(-2\tau/(CR))$, together with the derivative identity
$\frac{d}{d\tau}(V_1 - V_2) = -\frac{2}{CR}(V_1 - V_2)$. -/
theorem reservoir_continuous_exact_diff {C R : ℝ} (hC : 0 < C) (hR : 0 < R) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ∀ τ, HasDerivAt V₁ (-reservoirFlow C R (V₁ τ) (V₂ τ)) τ)
    (hV₂ : ∀ τ, HasDerivAt V₂ (reservoirFlow C R (V₁ τ) (V₂ τ)) τ) (τ : ℝ) :
    HasDerivAt (fun t ↦ V₁ t - V₂ t) (-(2 / (C * R)) * (V₁ τ - V₂ τ)) τ ∧
      V₁ τ - V₂ τ = (V₁ 0 - V₂ 0) * Real.exp (-2 * τ / (C * R)) := by
  have hderiv := reservoir_continuous_diff_deriv hV₁ hV₂ τ
  refine ⟨hderiv, ?_⟩
  have hCR : C * R ≠ 0 := (mul_pos hC hR).ne'
  let f : ℝ → ℝ := fun s ↦ (V₁ s - V₂ s) * Real.exp (2 * s / (C * R))
  have hf : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hd1 := reservoir_continuous_diff_deriv hV₁ hV₂ s
    have hd2 : HasDerivAt (fun t ↦ 2 * t / (C * R)) (2 / (C * R)) s := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id s).const_mul (2 / (C * R)))
    have hprod :
        HasDerivAt f
          ((-(2 / (C * R)) * (V₁ s - V₂ s)) * Real.exp (2 * s / (C * R)) +
            (V₁ s - V₂ s) * (Real.exp (2 * s / (C * R)) * (2 / (C * R)))) s :=
      (hd1.mul ((Real.hasDerivAt_exp (2 * s / (C * R))).comp s hd2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [f, Pi.mul_apply, Function.comp_apply])
    exact hprod.congr_deriv (by ring)
  have hconst : f τ = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) τ 0
  have hmul := congrArg (fun x ↦ x * Real.exp (-2 * τ / (C * R))) hconst
  dsimp only [f] at hmul
  rw [mul_zero, zero_div, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : 2 * τ / (C * R) + -2 * τ / (C * R) = 0 := by
    field_simp [hCR]
    ring
  rw [hexp0, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Derivative of the coupled continuous-time flow rate $Q(\tau) = \frac{V_1(\tau) - V_2(\tau)}{CR}$
satisfies $\dot{Q}(\tau) = -\frac{2}{CR} Q(\tau)$. -/
theorem reservoirFlow_deriv {C R : ℝ} (hC : 0 < C) (hR : 0 < R) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ∀ τ, HasDerivAt V₁ (-reservoirFlow C R (V₁ τ) (V₂ τ)) τ)
    (hV₂ : ∀ τ, HasDerivAt V₂ (reservoirFlow C R (V₁ τ) (V₂ τ)) τ) (τ : ℝ) :
    HasDerivAt (fun t ↦ reservoirFlow C R (V₁ t) (V₂ t))
      (-(2 / (C * R)) * reservoirFlow C R (V₁ τ) (V₂ τ)) τ := by
  have hCR : C * R ≠ 0 := (mul_pos hC hR).ne'
  have hd := (reservoir_continuous_diff_deriv hV₁ hV₂ τ).div_const (C * R)
  simp only [reservoirFlow_apply] at hd ⊢
  convert hd using 1
  field_simp [hCR]

/-- Within subsystem $S_2$ on $(t[n], t[n+1])$ under ZOH pressure input $u_2[n] = V_1[n]/C$,
the subsystem flow rate $Q_{S_2}(\tau) = \frac{V_1[n] - V_2(\tau)}{CR}$ satisfies
$\dot{Q}_{S_2}(\tau) = -\frac{1}{CR} Q_{S_2}(\tau)$, giving $Q_{S_2}^{(1)}[n] = -Q[n]/(CR)$. -/
theorem reservoirSubsystemFlow_deriv {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (V₁_n : ℝ)
    {V₂Cont : ℝ → ℝ} {τ : ℝ}
    (hV₂ : HasDerivAt V₂Cont ((V₁_n / C) / R - V₂Cont τ / (C * R)) τ) :
    HasDerivAt (fun s ↦ reservoirFlow C R V₁_n (V₂Cont s))
      (-reservoirFlow C R V₁_n (V₂Cont τ) / (C * R)) τ := by
  have hd :
      HasDerivAt (fun s ↦ reservoirFlow C R V₁_n (V₂Cont s))
        ((0 - ((V₁_n / C) / R - V₂Cont τ / (C * R))) / (C * R)) τ :=
    (((hasDerivAt_const τ V₁_n).sub hV₂).div_const (C * R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [reservoirFlow, Pi.sub_apply])
  exact hd.congr_deriv (by
    dsimp only [reservoirFlow]
    field_simp [hC.ne', hR.ne']
    ring)

/-! ### 3. ZOH Co-Simulation Subsystems $S_1$ and $S_2$ -/

/-- Exact discrete step recurrence for subsystem $S_1$ (`paper.tex:647-649`, `660`):
under $\dot{V}_1(\tau) = -\tilde{u}_1(\tau)$ with ZOH input $u_1[n] = y_2[n] = Q[n]$,
$V_1[n+1] = V_1[n] - Q[n] \Delta t[n]$. -/
theorem reservoir_step_v1 {t : ℕ → ℝ} (ht : StrictMono t) (C R : ℝ) (V₁ V₂ : ℕ → ℝ)
    (V₁Cont : ℝ → ℝ)
    (hV₁_grid : ∀ k, V₁Cont (t k) = V₁ k)
    (hV₁_cont : ∀ n, ContinuousOn V₁Cont (Set.Icc (t n) (t (n + 1))))
    (hV₁_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt V₁Cont (-zoh t (fun k ↦ reservoirFlow C R (V₁ k) (V₂ k)) τ) τ)
    (n : ℕ) :
    V₁ (n + 1) = V₁ n - reservoirFlow C R (V₁ n) (V₂ n) * stepSize t n := by
  let u : ℕ → ℝ := fun k ↦ -reservoirFlow C R (V₁ k) (V₂ k)
  have hderiv' : ∀ k, ∀ τ ∈ Set.Ioo (t k) (t (k + 1)), HasDerivAt V₁Cont (zoh t u τ) τ := by
    intro k τ hτ
    have hτ' : τ ∈ Set.Ioc (t k) (t (k + 1)) := ⟨hτ.1, hτ.2.le⟩
    have hz1 := zoh_eq_of_mem_Ioc ht (fun j ↦ reservoirFlow C R (V₁ j) (V₂ j)) k hτ'
    have hz2 := zoh_eq_of_mem_Ioc ht u k hτ'
    have hmatch : zoh t u τ = -zoh t (fun j ↦ reservoirFlow C R (V₁ j) (V₂ j)) τ := by
      rw [hz2, hz1]
    rw [hmatch]
    exact hV₁_deriv k τ hτ
  have hstep := zoh_ode_step ht u V₁ V₁Cont hV₁_grid hV₁_cont hderiv' n
  dsimp only [u] at hstep
  linarith

/-- Exact discrete step recurrence for subsystem $S_2$ (`paper.tex:651-655`, `661`):
integrating $\dot{V}_2(\tau) = \frac{\tilde{u}_2(\tau)}{R} - \frac{V_2(\tau)}{C R}$ with ZOH
pressure input $u_2[n] = y_1[n] = V_1[n]/C$ on $[t[n], t[n+1]]$ via the integrating factor
$\exp((\tau - t[n])/(CR))$ yields
$V_2[n+1] = V_2[n] + (V_1[n] - V_2[n])\left(1 - \exp(-\Delta t[n]/(CR))\right)$. -/
theorem reservoir_step_v2 {t : ℕ → ℝ} (ht : StrictMono t) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (V₁ V₂ : ℕ → ℝ) (V₂Cont : ℝ → ℝ)
    (hV₂_grid : ∀ k, V₂Cont (t k) = V₂ k)
    (hV₂_cont : ∀ n, ContinuousOn V₂Cont (Set.Icc (t n) (t (n + 1))))
    (hV₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt V₂Cont
        (zoh t (fun k ↦ V₁ k / C) τ / R - V₂Cont τ / (C * R)) τ)
    (n : ℕ) :
    V₂ (n + 1) =
      V₂ n + (V₁ n - V₂ n) * (1 - Real.exp (-stepSize t n / (C * R))) := by
  have hCR : C * R ≠ 0 := (mul_pos hC hR).ne'
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  let g : ℝ → ℝ := fun τ ↦ (V₂Cont τ - V₁ n) * Real.exp ((τ - t n) / (C * R))
  have hg_cont : ContinuousOn g (Set.Icc (t n) (t (n + 1))) := by
    refine ((hV₂_cont n).sub continuousOn_const).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).div_const _)
  have hg_deriv : ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt g 0 τ := by
    intro τ hτ
    have hz : zoh t (fun k ↦ V₁ k / C) τ = V₁ n / C :=
      zoh_eq_of_mem_Ioc ht (fun k ↦ V₁ k / C) n ⟨hτ.1, hτ.2.le⟩
    have hdV : HasDerivAt (fun s ↦ V₂Cont s - V₁ n)
        ((V₁ n / C) / R - V₂Cont τ / (C * R)) τ := by
      have hd := (hV₂_deriv n τ hτ).sub_const (V₁ n)
      rwa [hz] at hd
    have harg : HasDerivAt (fun s ↦ (s - t n) / (C * R)) (1 / (C * R)) τ := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id τ).sub_const (t n)).div_const (C * R))
    have hexp := (Real.hasDerivAt_exp ((τ - t n) / (C * R))).comp τ harg
    have hprod :
        HasDerivAt g
          (((V₁ n / C) / R - V₂Cont τ / (C * R)) * Real.exp ((τ - t n) / (C * R)) +
            (V₂Cont τ - V₁ n) * (Real.exp ((τ - t n) / (C * R)) * (1 / (C * R)))) τ :=
      (hdV.mul hexp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [g, Pi.mul_apply, Function.comp_apply])
    exact hprod.congr_deriv (by field_simp [hC.ne', hR.ne']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hg_cont hg_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hge : g (t (n + 1)) = g (t n) := by linarith
  dsimp only [g] at hge
  rw [hV₂_grid (n + 1), hV₂_grid n, sub_self, zero_div, Real.exp_zero, mul_one,
    ← stepSize_apply] at hge
  have hmul := congrArg (fun x ↦ x * Real.exp (-stepSize t n / (C * R))) hge
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : stepSize t n / (C * R) + -stepSize t n / (C * R) = 0 := by
    field_simp [hCR]
    ring
  rw [hexp0, Real.exp_zero, mul_one] at hmul
  linarith

/-! ### 4. Volume Discrepancy, Injection Invariance, and Taylor Expansion -/

/-- Volume discrepancy $\Delta V[n] = V_{\mathrm{total}}[n] - V_1[n] - V_2[n]$ between total
injected fluid volume and the sum of the subsystem reservoir volumes (`paper.tex:710-712`). -/
noncomputable def volumeDiscrepancy (Vtotal V₁ V₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Vtotal n - V₁ n - V₂ n

/-- Definitional equation for `volumeDiscrepancy`. -/
theorem volumeDiscrepancy_def (Vtotal V₁ V₂ : ℕ → ℝ) (n : ℕ) :
    volumeDiscrepancy Vtotal V₁ V₂ n = Vtotal n - V₁ n - V₂ n := by
  simp only [volumeDiscrepancy]

/-- Evaluation lemma for `volumeDiscrepancy`. -/
@[simp]
theorem volumeDiscrepancy_apply (Vtotal V₁ V₂ : ℕ → ℝ) (n : ℕ) :
    volumeDiscrepancy Vtotal V₁ V₂ n = Vtotal n - V₁ n - V₂ n := by
  simp only [volumeDiscrepancy]

/-- Exact single-step change in volume discrepancy across a regular step (with no external fluid
injection, $V_{\mathrm{total}}[n+1] = V_{\mathrm{total}}[n]$):
$\Delta V[n+1] - \Delta V[n] = Q[n]\Delta t[n] - C R\, Q[n](1 - \exp(-\Delta t[n]/(CR)))$. -/
theorem reservoir_step_discrepancy {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (t Vtotal V₁ V₂ : ℕ → ℝ) (n : ℕ)
    (hVtot : Vtotal (n + 1) = Vtotal n)
    (hV₁ : V₁ (n + 1) = V₁ n - reservoirFlow C R (V₁ n) (V₂ n) * stepSize t n)
    (hV₂ : V₂ (n + 1) =
      V₂ n + (V₁ n - V₂ n) * (1 - Real.exp (-stepSize t n / (C * R)))) :
    let Qn := reservoirFlow C R (V₁ n) (V₂ n)
    volumeDiscrepancy Vtotal V₁ V₂ (n + 1) - volumeDiscrepancy Vtotal V₁ V₂ n =
      Qn * stepSize t n - C * R * Qn * (1 - Real.exp (-stepSize t n / (C * R))) := by
  dsimp only
  have hCR : C * R ≠ 0 := (mul_pos hC hR).ne'
  have hdiff : V₁ n - V₂ n = C * R * reservoirFlow C R (V₁ n) (V₂ n) := by
    simp only [reservoirFlow_apply]
    field_simp [hCR]
  simp only [volumeDiscrepancy_apply, hVtot, hV₁, hV₂, hdiff]
  ring

/-- Instantaneous injection of fluid volume $\delta V$ into reservoir 1 at communication index $K$
leaves the volume discrepancy $\Delta V[K] = V_{\mathrm{total}}[K] - V_1[K] - V_2[K]$ invariant
(`paper.tex:696-712`). -/
theorem reservoir_injection_invariance (Vtotal V₁ V₂ : ℕ → ℝ) (K : ℕ) (δV : ℝ) :
    (Vtotal K + δV) - (V₁ K + δV) - V₂ K = volumeDiscrepancy Vtotal V₁ V₂ K := by
  simp only [volumeDiscrepancy_apply]
  ring

/-- Elementary second-order Taylor remainder bound for $1 - e^{-x}$ at $x \ge 0$:
$\left|(x - (1 - \exp(-x))) - \frac{x^2}{2}\right| \le \frac{x^3}{6}$. -/
private lemma abs_sub_one_sub_exp_neg_sub_sq_le {x : ℝ} (hx : 0 ≤ x) :
    |(x - (1 - Real.exp (-x))) - x ^ 2 / 2| ≤ x ^ 3 / 6 := by
  have hsq : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := fun s ↦ by
    have h : HasDerivAt (fun u : ℝ ↦ u ^ 2) (1 * s + s * 1) s :=
      ((hasDerivAt_id s).mul (hasDerivAt_id s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
    exact h.congr_deriv (by ring)
  have hcube : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s := fun s ↦ by
    have h : HasDerivAt (fun u : ℝ ↦ u ^ 3) ((2 * s) * s + s ^ 2 * 1) s :=
      ((hsq s).mul (hasDerivAt_id s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
    exact h.congr_deriv (by ring)
  have h0 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := by
    intro t _
    linarith [Real.add_one_le_exp (-t)]
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      (((continuousOn_const.sub continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 2)).sub
        (Real.continuous_exp.comp_continuousOn continuousOn_neg))
    have hf_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt f (Real.exp (-s) - (1 - s)) s := by
      intro s _
      have hd1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add ((hsq s).div_const 2)
      have hd2 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
      have h : HasDerivAt f ((0 - 1 + 2 * s / 2) - Real.exp (-s) * -1) s :=
        (hd1.sub hd2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by
            dsimp only [f, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq])
      exact h.congr_deriv (by ring)
    have hint_f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s)) := by
      refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
      linarith [h0 s hs.1]
    have hf0 : f 0 = 0 := by simp [f]
    have hft : 0 ≤ f t := by linarith
    dsimp only [f] at hft
    linarith
  let lo : ℝ → ℝ := fun s ↦ (1 - Real.exp (-s)) - (s - s ^ 2 / 2)
  let hi : ℝ → ℝ := fun s ↦ (s - s ^ 2 / 2 + s ^ 3 / 6) - (1 - Real.exp (-s))
  have hlo_cont : ContinuousOn lo (Set.Icc 0 x) :=
    ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn continuousOn_neg)).sub
      (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)))
  have hlo_deriv : ∀ s ∈ Set.Ioo 0 x, HasDerivAt lo (Real.exp (-s) - (1 - s)) s := by
    intro s _
    have hd1 := (hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)
    have hd2 := (hasDerivAt_id s).sub ((hsq s).div_const 2)
    have h : HasDerivAt lo ((0 - Real.exp (-s) * -1) - (1 - 2 * s / 2)) s :=
      (hd1.sub hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [lo, Pi.sub_apply, Function.comp_apply, id_eq])
    exact h.congr_deriv (by ring)
  have hhi_cont : ContinuousOn hi (Set.Icc 0 x) :=
    (((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
      ((continuousOn_id.pow 3).div_const 6)).sub
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn continuousOn_neg)))
  have hhi_deriv : ∀ s ∈ Set.Ioo 0 x,
      HasDerivAt hi ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
    intro s _
    have hd1 := ((hasDerivAt_id s).sub ((hsq s).div_const 2)).add ((hcube s).div_const 6)
    have hd2 := (hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)
    have h : HasDerivAt hi ((1 - 2 * s / 2 + 3 * s ^ 2 / 6) - (0 - Real.exp (-s) * -1)) s :=
      (hd1.sub hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [hi, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq])
    exact h.congr_deriv (by ring)
  have hint_lo := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hlo_cont hlo_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have hint_hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hhi_cont hhi_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have hnonneg_lo : 0 ≤ ∫ s in (0 : ℝ)..x, (Real.exp (-s) - (1 - s)) := by
    refine intervalIntegral.integral_nonneg hx fun s hs ↦ ?_
    linarith [h0 s hs.1]
  have hnonneg_hi : 0 ≤ ∫ s in (0 : ℝ)..x, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) := by
    refine intervalIntegral.integral_nonneg hx fun s hs ↦ ?_
    linarith [h1 s hs.1]
  have hlo0 : lo 0 = 0 := by simp [lo]
  have hhi0 : hi 0 = 0 := by simp [hi]
  have hlox : 0 ≤ lo x := by linarith
  have hhix : 0 ≤ hi x := by linarith
  dsimp only [lo, hi] at hlox hhix
  rw [abs_le]
  constructor <;> linarith

/-- Second-order Taylor expansion bound for the single-step volume discrepancy
(`paper.tex:541-543`, `710-712`): for $0 \le \Delta t[n]$ and $C, R > 0$,
$$\left|(\Delta V[n+1] - \Delta V[n]) - \frac{Q[n]}{2CR}\Delta t[n]^2\right|
  \le \frac{|Q[n]|}{6(CR)^2}\Delta t[n]^3,$$
confirming agreement with the leading-order formula $-\frac{1}{2}Q_{S_2}^{(1)}[n]\Delta t[n]^2$
where the subsystem-level flow derivative is $Q_{S_2}^{(1)}[n] = -Q[n]/(CR)$. -/
theorem reservoir_step_discrepancy_taylor {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (t Vtotal V₁ V₂ : ℕ → ℝ) (n : ℕ) (hdt : 0 ≤ stepSize t n)
    (hVtot : Vtotal (n + 1) = Vtotal n)
    (hV₁ : V₁ (n + 1) = V₁ n - reservoirFlow C R (V₁ n) (V₂ n) * stepSize t n)
    (hV₂ : V₂ (n + 1) =
      V₂ n + (V₁ n - V₂ n) * (1 - Real.exp (-stepSize t n / (C * R)))) :
    let Qn := reservoirFlow C R (V₁ n) (V₂ n)
    let Δt := stepSize t n
    |(volumeDiscrepancy Vtotal V₁ V₂ (n + 1) - volumeDiscrepancy Vtotal V₁ V₂ n) -
        Qn / (2 * C * R) * Δt ^ 2| ≤
      |Qn| / (6 * (C * R) ^ 2) * Δt ^ 3 := by
  dsimp only
  have hCR : 0 < C * R := mul_pos hC hR
  have hCR_ne : C * R ≠ 0 := hCR.ne'
  set x : ℝ := stepSize t n / (C * R)
  have hx : 0 ≤ x := div_nonneg hdt hCR.le
  have hstep := reservoir_step_discrepancy hC hR t Vtotal V₁ V₂ n hVtot hV₁ hV₂
  dsimp only at hstep
  have hrem :
      (volumeDiscrepancy Vtotal V₁ V₂ (n + 1) - volumeDiscrepancy Vtotal V₁ V₂ n) -
        reservoirFlow C R (V₁ n) (V₂ n) / (2 * C * R) * stepSize t n ^ 2 =
      (C * R * reservoirFlow C R (V₁ n) (V₂ n)) *
        ((x - (1 - Real.exp (-x))) - x ^ 2 / 2) := by
    rw [hstep]
    dsimp only [x]
    field_simp [hCR_ne]
  rw [hrem, abs_mul, abs_mul, abs_of_pos hCR]
  have hbound := abs_sub_one_sub_exp_neg_sub_sq_le hx
  calc
    C * R * |reservoirFlow C R (V₁ n) (V₂ n)| * |(x - (1 - Real.exp (-x))) - x ^ 2 / 2|
      ≤ C * R * |reservoirFlow C R (V₁ n) (V₂ n)| * (x ^ 3 / 6) := by
        gcongr
    _ = |reservoirFlow C R (V₁ n) (V₂ n)| / (6 * (C * R) ^ 2) * stepSize t n ^ 3 := by
        dsimp only [x]
        field_simp [hCR_ne]

/-! ### 5. Repaired Bang-Bang Step-Size Controller and Benchmark Scenario -/

/-- Repaired bang-bang macro time step-size controller (`paper.tex:686-695`): selects
$\Delta t_{\mathrm{small}}$ when the interface flow output $y_2$ exceeds threshold
$Q_{\mathrm{t}}$, and $\Delta t_{\mathrm{large}}$ otherwise. -/
noncomputable def bangBangStepSize (Qt dtSmall dtLarge y₂ : ℝ) : ℝ :=
  if y₂ > Qt then dtSmall else dtLarge

/-- Definitional equation for `bangBangStepSize`. -/
theorem bangBangStepSize_def (Qt dtSmall dtLarge y₂ : ℝ) :
    bangBangStepSize Qt dtSmall dtLarge y₂ =
      if y₂ > Qt then dtSmall else dtLarge := by
  simp only [bangBangStepSize]

/-- When $y_2 > Q_{\mathrm{t}}$, the bang-bang controller selects $\Delta t_{\mathrm{small}}$. -/
@[simp]
theorem bangBangStepSize_of_gt {Qt dtSmall dtLarge y₂ : ℝ} (h : y₂ > Qt) :
    bangBangStepSize Qt dtSmall dtLarge y₂ = dtSmall := by
  simp [bangBangStepSize, h]

/-- When $y_2 \le Q_{\mathrm{t}}$, the bang-bang controller selects $\Delta t_{\mathrm{large}}$. -/
@[simp]
theorem bangBangStepSize_of_le {Qt dtSmall dtLarge y₂ : ℝ} (h : y₂ ≤ Qt) :
    bangBangStepSize Qt dtSmall dtLarge y₂ = dtLarge := by
  simp [bangBangStepSize, not_lt.mpr h]

/-- Exact discrete co-simulation state update for the connected reservoirs with capacitance $C$,
resistance $R$, and macro step size $\Delta t$. -/
noncomputable def reservoirCosimStep (C R Δt : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let Q := reservoirFlow C R state.1 state.2
  (state.1 - Q * Δt,
   state.2 + (state.1 - state.2) * (1 - Real.exp (-Δt / (C * R))))

/-- Definitional equation for `reservoirCosimStep`. -/
theorem reservoirCosimStep_def (C R Δt : ℝ) (state : ℝ × ℝ) :
    reservoirCosimStep C R Δt state =
      let Q := reservoirFlow C R state.1 state.2
      (state.1 - Q * Δt,
       state.2 + (state.1 - state.2) * (1 - Real.exp (-Δt / (C * R)))) := by
  simp only [reservoirCosimStep]

/-- Evaluation lemma for `reservoirCosimStep`. -/
@[simp]
theorem reservoirCosimStep_apply (C R Δt V₁ V₂ : ℝ) :
    reservoirCosimStep C R Δt (V₁, V₂) =
      (V₁ - reservoirFlow C R V₁ V₂ * Δt,
       V₂ + (V₁ - V₂) * (1 - Real.exp (-Δt / (C * R)))) := by
  simp only [reservoirCosimStep]

/-- Benchmark trajectory of the connected fluid reservoirs (`paper.tex:683-698`) starting from
$V_1(0) = 0.6$, $V_2(0) = 0.4$ with $C = 1$, $R = 1$, and large macro step $\Delta t = 0.01$
prior to the fluid injection at $t = 1$. -/
noncomputable def reservoirBenchmarkState : ℕ → ℝ × ℝ
  | 0 => (0.6, 0.4)
  | n + 1 => reservoirCosimStep 1 1 0.01 (reservoirBenchmarkState n)

/-- Initial state of `reservoirBenchmarkState`. -/
@[simp]
theorem reservoirBenchmarkState_zero :
    reservoirBenchmarkState 0 = (0.6, 0.4) := by
  simp only [reservoirBenchmarkState]

/-- Step equation for `reservoirBenchmarkState`. -/
@[simp]
theorem reservoirBenchmarkState_succ (n : ℕ) :
    reservoirBenchmarkState (n + 1) =
      reservoirCosimStep 1 1 0.01 (reservoirBenchmarkState n) := by
  simp only [reservoirBenchmarkState]

/-- Flow rate $Q[n]$ along the benchmark trajectory before $t = 1$. -/
noncomputable def reservoirBenchmarkFlow (n : ℕ) : ℝ :=
  reservoirFlow 1 1 (reservoirBenchmarkState n).1 (reservoirBenchmarkState n).2

/-- At $t = 0$, the benchmark flow rate is $Q[0] = 0.2 \le 0.5$. -/
theorem reservoirBenchmarkFlow_zero :
    reservoirBenchmarkFlow 0 = 0.2 := by
  simp only [reservoirBenchmarkFlow, reservoirBenchmarkState_zero, reservoirFlow_apply]
  norm_num

/-- Along the benchmark trajectory with $C = 1$, $R = 1$, and $\Delta t = 0.01$, the flow rate
decays geometrically via $Q[n+1] = (\exp(-0.01) - 0.01) Q[n]$. -/
theorem reservoirBenchmarkFlow_succ (n : ℕ) :
    reservoirBenchmarkFlow (n + 1) =
      (Real.exp (-0.01) - 0.01) * reservoirBenchmarkFlow n := by
  simp only [reservoirBenchmarkFlow, reservoirBenchmarkState_succ, reservoirCosimStep,
    reservoirFlow_apply, mul_one, div_one]
  ring

/-- For all $n \in \mathbb{N}$ (and in particular for all $n < 100$), the benchmark flow rate
satisfies $0 < Q[n] \le 0.2 \le 0.5$. -/
theorem reservoirBenchmarkFlow_bounds (n : ℕ) :
    0 < reservoirBenchmarkFlow n ∧ reservoirBenchmarkFlow n ≤ 0.2 := by
  have hr_pos : 0 < Real.exp (-0.01) - 0.01 := by
    have hexp := Real.add_one_le_exp (-0.01 : ℝ)
    linarith
  have hr_le : Real.exp (-0.01) - 0.01 ≤ 1 := by
    have hexp : Real.exp (-0.01 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  induction n with
  | zero =>
    rw [reservoirBenchmarkFlow_zero]
    norm_num
  | succ k ih =>
    rw [reservoirBenchmarkFlow_succ]
    refine ⟨mul_pos hr_pos ih.1, ?_⟩
    calc
      (Real.exp (-0.01) - 0.01) * reservoirBenchmarkFlow k
        ≤ 1 * reservoirBenchmarkFlow k :=
          mul_le_mul_of_nonneg_right hr_le ih.1.le
      _ = reservoirBenchmarkFlow k := one_mul _
      _ ≤ 0.2 := ih.2

/-- Verification of the Section 4 benchmark scenario (`paper.tex:683-698`) with $C = 1$, $R = 1$,
$V_1(0) = 0.6$, $V_2(0) = 0.4$, $Q_{\mathrm{t}} = 0.5$, $\Delta t_{\mathrm{small}} = 0.001$, and
$\Delta t_{\mathrm{large}} = 0.01$:
1. At $t = 0$, $Q[0] = 0.2 \le 0.5$ and the controller selects $\Delta t_{\mathrm{large}} = 0.01$.
2. For all $n < 100$ under $\Delta t = 0.01$, $0 < Q[n] \le 0.2 \le 0.5$, so the controller
   maintains $\Delta t_{\mathrm{large}} = 0.01$ up to $t[100] = 1$.
3. Instantaneously adding $\delta V = 1$ to reservoir 1 at $t[100] = 1$ increases the flow rate
   to $Q^+ = Q[100] + 1 > 1 > 0.5$, causing the controller to switch to
   $\Delta t_{\mathrm{small}} = 0.001$. -/
theorem reservoir_benchmark_step_change :
    let Qt : ℝ := 0.5
    let dtSmall : ℝ := 0.001
    let dtLarge : ℝ := 0.01
    bangBangStepSize Qt dtSmall dtLarge (reservoirBenchmarkFlow 0) = dtLarge ∧
      (∀ n < 100,
        0 < reservoirBenchmarkFlow n ∧
        reservoirBenchmarkFlow n ≤ 0.2 ∧
        bangBangStepSize Qt dtSmall dtLarge (reservoirBenchmarkFlow n) = dtLarge) ∧
      constGrid 0 dtLarge 100 = 1 ∧
      let s100 := reservoirBenchmarkState 100
      let Qplus := reservoirFlow 1 1 (s100.1 + 1) s100.2
      1 < Qplus ∧ bangBangStepSize Qt dtSmall dtLarge Qplus = dtSmall := by
  dsimp only
  have h0 : bangBangStepSize 0.5 0.001 0.01 (reservoirBenchmarkFlow 0) = 0.01 := by
    apply bangBangStepSize_of_le
    rw [reservoirBenchmarkFlow_zero]
    norm_num
  have hloop : ∀ n < 100,
      0 < reservoirBenchmarkFlow n ∧
      reservoirBenchmarkFlow n ≤ 0.2 ∧
      bangBangStepSize 0.5 0.001 0.01 (reservoirBenchmarkFlow n) = 0.01 := by
    intro n _
    obtain ⟨hpos, hle⟩ := reservoirBenchmarkFlow_bounds n
    refine ⟨hpos, hle, bangBangStepSize_of_le (by linarith)⟩
  have ht100 : constGrid 0 0.01 100 = 1 := by
    simp only [constGrid_def]
    norm_num
  have h100 := (reservoirBenchmarkFlow_bounds 100).1
  have hQplus :
      reservoirFlow 1 1 ((reservoirBenchmarkState 100).1 + 1) (reservoirBenchmarkState 100).2 =
        reservoirBenchmarkFlow 100 + 1 := by
    simp only [reservoirBenchmarkFlow, reservoirFlow_apply, mul_one, div_one]
    ring
  have hgt : (1 : ℝ) <
      reservoirFlow 1 1 ((reservoirBenchmarkState 100).1 + 1) (reservoirBenchmarkState 100).2 := by
    linarith
  have hswitch :
      bangBangStepSize 0.5 0.001 0.01
        (reservoirFlow 1 1 ((reservoirBenchmarkState 100).1 + 1) (reservoirBenchmarkState 100).2) =
      0.001 :=
    bangBangStepSize_of_gt (by linarith)
  exact ⟨h0, hloop, ht100, hgt, hswitch⟩

end Papers.arxiv_2512_13845
