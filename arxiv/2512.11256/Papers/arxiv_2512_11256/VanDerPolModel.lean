module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2512_11256.OptimalControl
public import Papers.arxiv_2512_11256.DesignProblem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Van der Pol Oscillator RK4 Model and Regularity Verification

Formalization of the Section 4 numerical case-study model from
Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control
Lyapunov Functions* (`arXiv:2512.11256v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.vdpVectorField`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics`, `Papers.arxiv_2512_11256.vdpStageCost`:
  continuous-time Van der Pol oscillator dynamics, fourth-order Runge–Kutta discretization via
  `_root_.rk4Step`, and quadratic stage cost $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$.
- `Papers.arxiv_2512_11256.vdpStateSet`, `Papers.arxiv_2512_11256.vdpInputSet`,
  `Papers.arxiv_2512_11256.vdpDisturbanceSet`, `Papers.arxiv_2512_11256.vdpSystem`:
  Euclidean disk state constraint $\mathbb{X}$, input interval $\mathbb{U}$, disturbance box
  $\mathbb{W}$, compactness, convexity, and nonemptiness proofs, and the complete
  `DisturbedControlSystem 2 1` at $\tau = 0.05$.
- `Papers.arxiv_2512_11256.vdpDiscreteDynamics_contDiff`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_simplexJensenErrorBound`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_lipschitz_fderiv_euclid`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive`:
  $C^2$ regularity of the RK4 dynamics, qualitative Assumption 1 with
  $\alpha = 2$ and $\gamma \ge 0$, Lipschitz Fréchet derivative in Euclidean pair coordinates,
  and a product-$\ell_\infty$ counterexample at $\gamma = 0.05$.
- `Papers.arxiv_2512_11256.vdpStageCost_nonneg`,
  `Papers.arxiv_2512_11256.vdpStageCost_concavityDefectBound`,
  `Papers.arxiv_2512_11256.vdp_designProblem_varCount`,
  `Papers.arxiv_2512_11256.vdpSystem_bellmanValue_nonneg`,
  `Papers.arxiv_2512_11256.vdpSystem_bellmanValue_lowerSemicontinuous`:
  non-negativity and Assumption 2 with $\sigma = 0, \beta = 2$, the 2-hemisphere
  NLP variable count ($2618$), and well-posedness of the finite-horizon HJB iterates.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 4
`\label{sec::case_studies}`, lines 586–626):
- Continuous dynamics $\dot{x}_1 = x_2$, $\dot{x}_2 = -x_1 - \frac{1}{2} x_2 (1 - x_1^2) + x_1 u$
  and RK4 discretization with $\tau = 0.05$: `vdpVectorField`, `vdpDiscreteDynamics`, `vdpSystem`.
- Stage cost $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$ and constraint sets
  $\mathbb{X} = \{x \in \mathbb{R}^2 \mid x^\top x \le 9\}$, $\mathbb{U} = [-2, 2]$,
  $\mathbb{W} = [-0.005, 0.005]^2$: `vdpStageCost`, `vdpStateSet`, `vdpInputSet`,
  `vdpDisturbanceSet`.
- Twice continuous differentiability, qualitative Assumption 1 (`\label{ass::f}`, $\alpha = 2$,
  $\gamma \ge 0$), and product-$\ell_\infty$ failure at $\gamma = 0.05$:
  `vdpDiscreteDynamics_contDiff`, `vdpDiscreteDynamics_simplexJensenErrorBound`,
  `vdpDiscreteDynamics_lipschitz_fderiv_euclid`,
  `vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive`.
- Joint convexity of $L$ (Assumption 2, $\sigma = 0, \beta = 2$) and
  2-hemisphere NLP variable count ($\mathsf{f}_1 = 48$, $\mathsf{f}_2 = 265$, $\mathsf{v} = 576$,
  $n_{\mathrm{u}} = 1$): `vdpStageCost_concavityDefectBound`, `vdp_designProblem_varCount`.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### Van der Pol Vector Field, RK4 Discretization, and Stage Cost -/

/-- Nominal continuous-time Van der Pol oscillator vector field:
$\dot{x}_1 = x_2$, $\dot{x}_2 = -x_1 - \frac{1}{2} x_2 (1 - x_1^2) + x_1 u$. -/
noncomputable def vdpVectorField (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0]

/-- Function-level unfolding of `vdpVectorField`. -/
theorem vdpVectorField_def :
    vdpVectorField = fun x u ↦ ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0] := by
  unfold vdpVectorField
  rfl

/-- Pointwise evaluation of `vdpVectorField`. -/
@[simp]
theorem vdpVectorField_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpVectorField x u = ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0] := by
  unfold vdpVectorField
  rfl

/-- Discrete-time RK4 Van der Pol map $f(x, u)$ with sampling period $\tau$, defined via the
canonical 4-stage Runge–Kutta step `_root_.rk4Step`. -/
noncomputable def vdpDiscreteDynamics (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x

/-- Function-level unfolding of `vdpDiscreteDynamics`. -/
theorem vdpDiscreteDynamics_def (τ : ℝ) :
    vdpDiscreteDynamics τ =
      fun x u ↦ _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x := by
  unfold vdpDiscreteDynamics
  rfl

/-- Pointwise evaluation of `vdpDiscreteDynamics`. -/
theorem vdpDiscreteDynamics_apply (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpDiscreteDynamics τ x u = _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x := by
  unfold vdpDiscreteDynamics
  rfl

/-- Explicit 4-stage expansion of `vdpDiscreteDynamics` in terms of `vdpVectorField`. -/
theorem vdpDiscreteDynamics_eq_stages (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    let k₁ := vdpVectorField x u
    let k₂ := vdpVectorField (x + (τ / 2) • k₁) u
    let k₃ := vdpVectorField (x + (τ / 2) • k₂) u
    let k₄ := vdpVectorField (x + τ • k₃) u
    vdpDiscreteDynamics τ x u =
      x + (τ / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  dsimp only
  rw [vdpDiscreteDynamics_apply, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]

/-- Quadratic stage cost $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$. -/
noncomputable def vdpStageCost (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2)

/-- Function-level unfolding of `vdpStageCost`. -/
theorem vdpStageCost_def (τ : ℝ) :
    vdpStageCost τ = fun x u ↦ (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2) := by
  unfold vdpStageCost
  rfl

/-- Pointwise evaluation of `vdpStageCost`. -/
@[simp]
theorem vdpStageCost_apply (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpStageCost τ x u = (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2) := by
  unfold vdpStageCost
  rfl

/-- Non-negativity of the quadratic stage cost `vdpStageCost` whenever $\tau \ge 0$. -/
theorem vdpStageCost_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    0 ≤ vdpStageCost τ x u := by
  rw [vdpStageCost_apply]
  positivity

/-! ### State, Input, and Disturbance Constraint Sets -/

/-- Euclidean disk state constraint set
$\mathbb{X} = \{x \in \mathbb{R}^2 \mid x^\top x \le 9\}$. -/
def vdpStateSet : Set (Fin 2 → ℝ) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ 9}

/-- Membership characterization for `vdpStateSet`. -/
@[simp]
theorem mem_vdpStateSet_iff (x : Fin 2 → ℝ) :
    x ∈ vdpStateSet ↔ (x 0) ^ 2 + (x 1) ^ 2 ≤ 9 := by
  unfold vdpStateSet
  rfl

/-- Control constraint interval $\mathbb{U} = [-2, 2]$. -/
def vdpInputSet : Set (Fin 1 → ℝ) :=
  {u | u 0 ∈ Set.Icc (-2) 2}

/-- Membership characterization for `vdpInputSet`. -/
@[simp]
theorem mem_vdpInputSet_iff (u : Fin 1 → ℝ) :
    u ∈ vdpInputSet ↔ u 0 ∈ Set.Icc (-2) 2 := by
  unfold vdpInputSet
  rfl

/-- Disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
def vdpDisturbanceSet : Set (Fin 2 → ℝ) :=
  {w | w 0 ∈ Set.Icc (-0.005) 0.005 ∧ w 1 ∈ Set.Icc (-0.005) 0.005}

/-- Membership characterization for `vdpDisturbanceSet`. -/
@[simp]
theorem mem_vdpDisturbanceSet_iff (w : Fin 2 → ℝ) :
    w ∈ vdpDisturbanceSet ↔
      w 0 ∈ Set.Icc (-0.005) 0.005 ∧ w 1 ∈ Set.Icc (-0.005) 0.005 := by
  unfold vdpDisturbanceSet
  rfl

/-- Closedness of the state constraint set $\mathbb{X}$. -/
theorem isClosed_vdpStateSet : IsClosed vdpStateSet := by
  have heq : vdpStateSet = {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 ≤ 9} := by
    ext x
    exact mem_vdpStateSet_iff x
  rw [heq]
  exact isClosed_le (by fun_prop) continuous_const

/-- Containment of the Euclidean disk $\mathbb{X}$ in the $\ell_\infty$ closed ball of
radius $3$. -/
theorem vdpStateSet_subset_closedBall : vdpStateSet ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 3 := by
  intro x hx
  rw [mem_vdpStateSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · have h0 : x 0 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h0 (by norm_num))
  · have h1 : x 1 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by norm_num))

/-- Compactness of the state constraint set $\mathbb{X}$. -/
theorem isCompact_vdpStateSet : IsCompact vdpStateSet :=
  (isCompact_closedBall (0 : Fin 2 → ℝ) 3).of_isClosed_subset
    isClosed_vdpStateSet vdpStateSet_subset_closedBall

/-- Convexity of the state constraint set $\mathbb{X}$. -/
theorem convex_vdpStateSet : Convex ℝ vdpStateSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_vdpStateSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hid :
      (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) := by ring
  rw [hab, one_mul] at hid
  have hsq : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  nlinarith

/-- Nonemptiness of the state constraint set $\mathbb{X}$ ($0 \in \mathbb{X}$). -/
theorem nonempty_vdpStateSet : vdpStateSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpStateSet_iff, Pi.zero_apply]
  norm_num

/-- Compactness of the control constraint set $\mathbb{U} = [-2, 2]$. -/
theorem isCompact_vdpInputSet : IsCompact vdpInputSet := by
  have heq : vdpInputSet = (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-2) 2 := by
    ext u
    simp [mem_vdpInputSet_iff]
  rw [heq]
  exact (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc

/-- Convexity of the control constraint set $\mathbb{U} = [-2, 2]$. -/
theorem convex_vdpInputSet : Convex ℝ vdpInputSet := by
  intro u hu v hv a b ha hb hab
  simp only [mem_vdpInputSet_iff, Set.mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hu hv ⊢
  constructor <;> nlinarith

/-- Nonemptiness of the control constraint set $\mathbb{U}$ ($0 \in \mathbb{U}$). -/
theorem nonempty_vdpInputSet : vdpInputSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpInputSet_iff, Pi.zero_apply, Set.mem_Icc]
  constructor <;> norm_num

/-- Compactness of the disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
theorem isCompact_vdpDisturbanceSet : IsCompact vdpDisturbanceSet := by
  have heq : vdpDisturbanceSet =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-0.005) 0.005) := by
    ext w
    simp only [mem_vdpDisturbanceSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Convexity of the disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
theorem convex_vdpDisturbanceSet : Convex ℝ vdpDisturbanceSet := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [mem_vdpDisturbanceSet_iff, Set.mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hw₁ hw₂ ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hw₁.1.1, hw₁.1.2, hw₁.2.1, hw₁.2.2,
    hw₂.1.1, hw₂.1.2, hw₂.2.1, hw₂.2.2]

/-- Nonemptiness of the disturbance box $\mathbb{W}$ ($0 \in \mathbb{W}$). -/
theorem nonempty_vdpDisturbanceSet : vdpDisturbanceSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpDisturbanceSet_iff, Pi.zero_apply, Set.mem_Icc]
  constructor <;> constructor <;> norm_num

/-- Complete Van der Pol `DisturbedControlSystem` with sampling period $\tau = 0.05 = 1 / 20$. -/
noncomputable def vdpSystem : DisturbedControlSystem 2 1 where
  f := vdpDiscreteDynamics (1 / 20)
  𝕏 := vdpStateSet
  𝕌 := vdpInputSet
  𝕎 := vdpDisturbanceSet
  isClosed_𝕏 := isClosed_vdpStateSet
  convex_𝕏 := convex_vdpStateSet
  isCompact_𝕌 := isCompact_vdpInputSet
  convex_𝕌 := convex_vdpInputSet
  isCompact_𝕎 := isCompact_vdpDisturbanceSet
  convex_𝕎 := convex_vdpDisturbanceSet
  nonempty_𝕎 := nonempty_vdpDisturbanceSet

@[simp]
theorem vdpSystem_f : vdpSystem.f = vdpDiscreteDynamics (1 / 20) := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕏 : vdpSystem.𝕏 = vdpStateSet := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕌 : vdpSystem.𝕌 = vdpInputSet := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕎 : vdpSystem.𝕎 = vdpDisturbanceSet := by
  unfold vdpSystem
  rfl

/-! ### $C^2$ Regularity and Assumption 1 Verification -/

/-- Smoothness of the continuous-time Van der Pol vector field in $(x, u)$. -/
theorem vdpVectorField_contDiff_top :
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2 0) =
        fun p ↦ p.1 1 := by
      ext p
      simp [vdpVectorField_apply]
    rw [h0]
    fun_prop
  · have h1 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2 1) =
        fun p ↦ -p.1 0 - (1 / 2) * p.1 1 * (1 - (p.1 0) ^ 2) + p.1 0 * p.2 0 := by
      ext p
      simp [vdpVectorField_apply]
    rw [h1]
    fun_prop

/-- Smoothness ($C^\omega / C^\infty$) of the RK4 discrete-time map `vdpDiscreteDynamics τ`
in $(x, u)$. -/
theorem vdpDiscreteDynamics_contDiff_top (τ : ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) := by
  have h_eq : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) =
      fun p ↦ p.1 + (τ / 6 : ℝ) •
        (vdpVectorField p.1 p.2 +
          (2 : ℝ) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2 +
          (2 : ℝ) • vdpVectorField
            (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2 +
          vdpVectorField (p.1 + τ • vdpVectorField
            (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2)
            p.2) p.2) := by
    funext p
    exact vdpDiscreteDynamics_eq_stages τ p.1 p.2
  rw [h_eq]
  have hf := vdpVectorField_contDiff_top
  have hk₁ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2) := hf
  have hk₂ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) :=
    hf.comp ((contDiff_fst.add (hk₁.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₃ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + (τ / 2) •
        vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2) :=
    hf.comp ((contDiff_fst.add (hk₂.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₄ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + τ • vdpVectorField
        (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2)
        p.2) :=
    hf.comp ((contDiff_fst.add (hk₃.const_smul τ)).prodMk contDiff_snd)
  exact contDiff_fst.add
    ((((hk₁.add (hk₂.const_smul 2)).add (hk₃.const_smul 2)).add hk₄).const_smul (τ / 6))

/-- Twice continuous differentiability ($C^2$) of `vdpDiscreteDynamics τ` in $(x, u)$. -/
theorem vdpDiscreteDynamics_contDiff (τ : ℝ) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) :=
  (vdpDiscreteDynamics_contDiff_top τ).of_le le_top

/-- Continuity of `vdpDiscreteDynamics τ` on `(Fin 2 → ℝ) × (Fin 1 → ℝ)`. -/
theorem vdpDiscreteDynamics_continuous (τ : ℝ) :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) :=
  (vdpDiscreteDynamics_contDiff τ).continuous

/-- Qualitative $C^2$ Assumption 1 for the Section 4 Van der Pol system with
exponent $\alpha = 2$ and $\gamma \ge 0$. -/
theorem vdpDiscreteDynamics_simplexJensenErrorBound :
    ∃ γ ≥ (0 : ℝ), HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 γ 2 := by
  rw [vdpSystem_f, vdpSystem_𝕏, vdpSystem_𝕌]
  have hf2 : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20))) :=
    vdpDiscreteDynamics_contDiff (1 / 20)
  exact hasSimplexJensenErrorBound_of_contDiff isCompact_vdpStateSet convex_vdpStateSet
    isCompact_vdpInputSet convex_vdpInputSet hf2 0

/-- Existence of a Fréchet derivative with Lipschitz constant $\gamma \ge 0$ on
Euclidean pair coordinates `euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌)`. -/
theorem vdpDiscreteDynamics_lipschitz_fderiv_euclid :
    ∃ γ ≥ (0 : ℝ),
      ∃ DF : EuclideanSpace ℝ (Fin (2 + 1)) → EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] (Fin 2 → ℝ),
        (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
          HasFDerivAt (Function.uncurry vdpSystem.f ∘ euclidPairEquiv.symm) (DF p) p) ∧
        (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
          ∀ q ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
            ‖DF p - DF q‖ ≤ γ * ‖p - q‖) := by
  rw [vdpSystem_f, vdpSystem_𝕏, vdpSystem_𝕌]
  have hf2 : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20))) :=
    vdpDiscreteDynamics_contDiff (1 / 20)
  obtain ⟨M, hM, hDF⟩ := exists_lipschitz_fderiv_euclid_of_contDiff_isCompact
    hf2 isCompact_vdpStateSet convex_vdpStateSet isCompact_vdpInputSet convex_vdpInputSet
  have hcomp : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20)) ∘
      euclidPairEquiv.symm) :=
    euclidPairEquiv.symm.toContinuousLinearEquiv.contDiff_comp_iff.mpr hf2
  exact ⟨M, hM,
    fderiv ℝ (Function.uncurry (vdpDiscreteDynamics (1 / 20)) ∘ euclidPairEquiv.symm),
    fun p _ ↦ (hcomp.differentiable (by norm_num) p).hasFDerivAt, hDF⟩

/-- Under the product $\ell_\infty$ pair diameter `simplexPairDiameter` used in
`HasSimplexJensenErrorBound`, the value $\gamma = 0.05$ (`1 / 20`) from `CLF.tex:617` does not
hold on `vdpSystem.𝕏 × vdpSystem.𝕌` (where `CLF.tex:617` bounds the Euclidean Hessian spectral
norm rather than the product $\ell_\infty$ norm). -/
theorem vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive :
    ¬ HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 (1 / 20) 2 := by
  intro h
  rw [hasSimplexJensenErrorBound_def] at h
  let v : Fin 3 → (Fin 2 → ℝ) :=
    ![![53 / 20, 5 / 4], ![51 / 20, 23 / 20], ![51 / 20, 23 / 20]]
  let u : Fin 3 → (Fin 1 → ℝ) := ![![39 / 20], ![37 / 20], ![37 / 20]]
  let θ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hv : ∀ i, v i ∈ vdpSystem.𝕏 := by
    intro i
    rw [vdpSystem_𝕏, mem_vdpStateSet_iff]
    fin_cases i <;> norm_num [v]
  have hu : ∀ i, u i ∈ vdpSystem.𝕌 := by
    intro i
    rw [vdpSystem_𝕌, mem_vdpInputSet_iff]
    fin_cases i <;> norm_num [u]
  have hθ : θ ∈ UnitSimplex 3 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_three, θ]⟩
    fin_cases i <;> norm_num [θ]
  have hle := h.2.2 v hv u hu θ hθ
  have hdiam : simplexPairDiameter v u ≤ 1 / 10 := by
    rw [simplexPairDiameter_def]
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
    rw [Prod.norm_def, max_le_iff]
    constructor <;>
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v, u]
  have hbound : (1 / 20 : ℝ) * (simplexPairDiameter v u) ^ (2 : ℝ) ≤ 1 / 2000 := by
    have hsq : (simplexPairDiameter v u) ^ (2 : ℝ) = (simplexPairDiameter v u) ^ (2 : ℕ) := by
      norm_num
    rw [hsq]
    have h0 := simplexPairDiameter_nonneg v u
    nlinarith
  have hcoord :
      ‖(∑ i, θ i • vdpSystem.f (v i) (u i)) -
          vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≥
        |(∑ i, θ i • vdpSystem.f (v i) (u i)) 1 -
          vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i) 1| := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm ((∑ i, θ i • vdpSystem.f (v i) (u i)) -
        vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i)) 1
  have hgap : (1 / 2000 : ℝ) <
      |(∑ i, θ i • vdpSystem.f (v i) (u i)) 1 -
        vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i) 1| := by
    simp only [vdpSystem_f, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      vdpDiscreteDynamics_eq_stages, vdpVectorField_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, v, u, θ]
    norm_num
  linarith

/-! ### Stage Cost Regularity, Bellman Well-Posedness, and NLP Dimension Count -/

/-- Continuity of the Van der Pol quadratic stage cost `vdpStageCost τ`. -/
theorem vdpStageCost_continuous (τ : ℝ) :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpStageCost τ p.1 p.2) := by
  simp only [vdpStageCost_apply]
  fun_prop

/-- Because $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$ is jointly convex, Assumption 2
holds with $\sigma = 0$ and $\beta = 2$. -/
theorem vdpStageCost_concavityDefectBound {τ : ℝ} (hτ : 0 ≤ τ) :
    HasStageCostConcavityDefectBound (vdpStageCost τ) vdpStateSet vdpInputSet 0 2 := by
  refine hasStageCostConcavityDefectBound_of_convex ?_ (by norm_num)
  refine ⟨convex_vdpStateSet.prod convex_vdpInputSet, ?_⟩
  rintro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ a b ha hb hab
  simp only [vdpStageCost_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.smul_apply]
  have hid :
      (a * x₁ 1 + b * x₂ 1) ^ 2 + (a * u₁ 0 + b * u₂ 0) ^ 2 +
        a * b * ((x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) =
      (a + b) * (a * ((x₁ 1) ^ 2 + (u₁ 0) ^ 2) + b * ((x₂ 1) ^ 2 + (u₂ 0) ^ 2)) := by ring
  rw [hab, one_mul] at hid
  have hsq : 0 ≤ a * b * ((x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) := by positivity
  have hτ2 : 0 ≤ τ / 2 := by linarith
  nlinarith

/-- Decision-variable count $1 + 576(1 + 3) + (48 + 265) = 2618$ for the Van der Pol
2-hemisphere configuration ($\mathsf{f}_1 = 48, \mathsf{f}_2 = 265, \mathsf{v} = 576$). -/
theorem vdp_designProblem_varCount : designProblemVarCount 1 48 265 576 = 2618 := by
  rw [designProblemVarCount_def]

/-- Non-negativity of the finite-horizon HJB value functions for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_nonneg (k : ℕ) (x : Fin 2 → ℝ) :
    0 ≤ bellmanValue vdpSystem.f (vdpStageCost (1 / 20)) vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k x :=
  bellmanValue_nonneg (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet k x

/-- Lower semicontinuity of every finite-horizon HJB value function for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_lowerSemicontinuous (k : ℕ) :
    LowerSemicontinuous
      (bellmanValue vdpSystem.f (vdpStageCost (1 / 20)) vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k) :=
  bellmanValue_lowerSemicontinuous (vdpDiscreteDynamics_continuous (1 / 20))
    (vdpStageCost_continuous (1 / 20)).lowerSemicontinuous isClosed_vdpStateSet
    isCompact_vdpInputSet (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet k

/-- Monotonicity of the finite-horizon HJB value sequence for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_mono (x : Fin 2 → ℝ) :
    Monotone
      (fun k ↦ bellmanValue vdpSystem.f (vdpStageCost (1 / 20))
        vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k x) :=
  bellmanValue_mono (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet x

end Papers.arxiv_2512_11256
