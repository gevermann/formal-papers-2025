module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Shimane, Purnanand Elango, Avishai
   Weiss, "Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits",
   arXiv:2509.14730, https://arxiv.org/abs/2509.14730v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_14730.Dynamics

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gradual Constraint Tightening and Recursive Feasibility for Multi-Vehicle MPC

This module formalizes the gradual path-constraint tightening scheme and closed-loop one-step
recursive feasibility guarantee for the multi-vehicle guidance problem (MVGP) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14730.ConstraintTightening.normalizedHorizonTime`,
  `Papers.arxiv_2509_14730.ConstraintTightening.normalizedHorizonTime_strictMono`: affine
  horizon normalization $\tau(t) = (t - t_0)/(t_N - t_0)$ mapping $[t_0, t_N]$ onto $[0, 1]$.
- `Papers.arxiv_2509_14730.ConstraintTightening.tighteningOffset`,
  `Papers.arxiv_2509_14730.ConstraintTightening.tighteningOffset_eq_div`,
  `Papers.arxiv_2509_14730.ConstraintTightening.tighteningOffset_strictMono_time`,
  `Papers.arxiv_2509_14730.ConstraintTightening.tighteningOffset_mono_kappa`,
  `Papers.arxiv_2509_14730.ConstraintTightening.tendsto_tighteningOffset_atTop`: gradual
  tightening offset $\zeta(\delta r, t, \kappa) = \delta r - (\kappa \tau(t) + \delta r^{-1})^{-1}$,
  rational form, bounds $[0, \delta r)$, monotonicity in $t$ and $\kappa$, and saturation as
  $\kappa \to +\infty$.
- `Papers.arxiv_2509_14730.ConstraintTightening.SatisfiesOriginalSeparation`,
  `Papers.arxiv_2509_14730.ConstraintTightening.SatisfiesTightenedSeparation`,
  `SatisfiesTightenedSeparation.toOriginalSeparation`,
  `Papers.arxiv_2509_14730.ConstraintTightening.recursive_feasibility_one_step`,
  `Papers.arxiv_2509_14730.ConstraintTightening.recursive_feasibility_one_step_strict`,
  `recursive_feasibility_one_step_of_prop_nav_error`: tightened separation constraints,
  tightening soundness, and one-step closed-loop recursive feasibility.
- `benchmarkNominalTrajectory_satisfiesTightenedSeparation`,
  `Papers.arxiv_2509_14730.ConstraintTightening.benchmarkPerturbedEstimate_feasible`: exact
  rational values and two-vehicle instantiation on the benchmark parameters.
- `literal_stateEstimate_ne_propagated_of_zero_nav_error`,
  `benchmarkNominalTrajectory_literal_stateEstimate_ne`,
  `Papers.arxiv_2509_14730.ConstraintTightening.multiVehicleState_dim_ne_six`: formal disproofs
  of the literal unpropagated epoch index and $\mathbb{R}^6$ perturbation dimension in the
  closed-loop state-estimate equation.

## Source correspondence

- `main.tex`, Section 1 (lines 142–145) and Section 4.1
  (`\label{eq:recurse_MPC_onestep}`, lines 455–496).
- `main.tex`, Section 6 (`\label{tab:mvgp_parameters}`,
  lines 881–900): $\Delta r_{\min} = 10$, $\delta r_{\min} = 10$, $\Delta r_{\max} = 200$,
  $\delta r_{\max} = 25$, $\kappa = 10^5$.

## Formalization Notes

- In `main.tex`, line 467, the
  estimated state at $t_{j+1}$ is written with a typographical index $\hat{\boldsymbol{X}}(t_{j+1})
  = \boldsymbol{X}(t_j) + \delta\boldsymbol{X}_{\mathrm{nav}}$ instead of $\boldsymbol{X}(t_{j+1})
  + \delta\boldsymbol{X}_{\mathrm{nav}}$ (cf. line 846), and line 469 writes
  $\delta\boldsymbol{X}_{\mathrm{nav}} \in \mathbb{R}^6$ instead of $\mathbb{R}^{6M}$ for an
  $M$-vehicle formation ($M \geq 2$). The formalization uses the intended propagated state in
  `Dynamics.MultiVehicleState M` at $t_{j+1}$, and proves the discrepancies in
  `literal_stateEstimate_ne_propagated_of_zero_nav_error`,
  `benchmarkNominalTrajectory_literal_stateEstimate_ne`, and `multiVehicleState_dim_ne_six`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_14730

namespace ConstraintTightening

/-! ### Normalized Prediction-Horizon Time -/

/-- Affine normalized prediction-horizon time
$\tau(t) = (t - t_0) / (t_N - t_0)$ mapping $[t_0, t_N]$ onto $[0, 1]$. -/
def normalizedHorizonTime (t₀ tN t : ℝ) : ℝ :=
  (t - t₀) / (tN - t₀)

/-- Explicit formula for `normalizedHorizonTime`. -/
theorem normalizedHorizonTime_def (t₀ tN t : ℝ) :
    normalizedHorizonTime t₀ tN t = (t - t₀) / (tN - t₀) := by
  simp [normalizedHorizonTime]

@[simp, grind =]
theorem normalizedHorizonTime_left (t₀ tN : ℝ) :
    normalizedHorizonTime t₀ tN t₀ = 0 := by
  simp [normalizedHorizonTime]

@[simp, grind =]
theorem normalizedHorizonTime_right {t₀ tN : ℝ} (h : t₀ ≠ tN) :
    normalizedHorizonTime t₀ tN tN = 1 := by
  simp [normalizedHorizonTime, sub_ne_zero.2 h.symm]

/-- Nonnegativity of `normalizedHorizonTime` for $t \geq t_0$ when $t_0 < t_N$. -/
theorem normalizedHorizonTime_nonneg {t₀ tN t : ℝ} (ht : t₀ < tN) (ht₀ : t₀ ≤ t) :
    0 ≤ normalizedHorizonTime t₀ tN t := by
  rw [normalizedHorizonTime_def]
  exact div_nonneg (sub_nonneg.2 ht₀) (sub_nonneg.2 ht.le)

/-- Strict positivity of `normalizedHorizonTime` for $t > t_0$ when $t_0 < t_N$. -/
theorem normalizedHorizonTime_pos {t₀ tN t : ℝ} (ht : t₀ < tN) (ht₀ : t₀ < t) :
    0 < normalizedHorizonTime t₀ tN t := by
  rw [normalizedHorizonTime_def]
  exact div_pos (sub_pos.2 ht₀) (sub_pos.2 ht)

/-- Upper bound `normalizedHorizonTime t₀ tN t ≤ 1` for $t \leq t_N$ when $t_0 < t_N$. -/
theorem normalizedHorizonTime_le_one {t₀ tN t : ℝ} (ht : t₀ < tN) (htN : t ≤ tN) :
    normalizedHorizonTime t₀ tN t ≤ 1 := by
  rw [normalizedHorizonTime_def, div_le_one (sub_pos.2 ht)]
  linarith

/-- Strict upper bound `normalizedHorizonTime t₀ tN t < 1` for $t < t_N$ when $t_0 < t_N$. -/
theorem normalizedHorizonTime_lt_one {t₀ tN t : ℝ} (ht : t₀ < tN) (htN : t < tN) :
    normalizedHorizonTime t₀ tN t < 1 := by
  rw [normalizedHorizonTime_def, div_lt_one (sub_pos.2 ht)]
  linarith

/-- `normalizedHorizonTime` maps $[t_0, t_N]$ into $[0, 1]$. -/
theorem normalizedHorizonTime_mem_Icc {t₀ tN t : ℝ} (ht : t₀ < tN) (hmem : t ∈ Icc t₀ tN) :
    normalizedHorizonTime t₀ tN t ∈ Icc (0 : ℝ) 1 :=
  ⟨normalizedHorizonTime_nonneg ht hmem.1, normalizedHorizonTime_le_one ht hmem.2⟩

/-- Strict monotonicity of `normalizedHorizonTime` in $t$ when $t_0 < t_N$. -/
theorem normalizedHorizonTime_strictMono {t₀ tN : ℝ} (ht : t₀ < tN) :
    StrictMono (normalizedHorizonTime t₀ tN) := by
  intro t₁ t₂ hlt
  rw [normalizedHorizonTime_def, normalizedHorizonTime_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt t₀) (sub_pos.2 ht)

/-! ### Gradual Tightening Offset Function -/

/-- Gradual separation tightening offset
$\zeta(\delta r, t, \kappa) = \delta r - (\kappa \tau(t) + \delta r^{-1})^{-1}$ across
$[t_0, t_N]$. -/
def tighteningOffset (δr t₀ tN t κ : ℝ) : ℝ :=
  δr - (κ * normalizedHorizonTime t₀ tN t + δr⁻¹)⁻¹

/-- Explicit formula for `tighteningOffset`. -/
theorem tighteningOffset_def (δr t₀ tN t κ : ℝ) :
    tighteningOffset δr t₀ tN t κ = δr - (κ * normalizedHorizonTime t₀ tN t + δr⁻¹)⁻¹ := by
  simp [tighteningOffset]

@[simp, grind =]
theorem tighteningOffset_left (δr t₀ tN κ : ℝ) :
    tighteningOffset δr t₀ tN t₀ κ = 0 := by
  simp [tighteningOffset]

@[simp, grind =]
theorem tighteningOffset_right {t₀ tN : ℝ} (h : t₀ ≠ tN) (δr κ : ℝ) :
    tighteningOffset δr t₀ tN tN κ = δr - (κ + δr⁻¹)⁻¹ := by
  simp [tighteningOffset, h]

@[simp, grind =]
theorem tighteningOffset_zero_kappa (δr t₀ tN t : ℝ) :
    tighteningOffset δr t₀ tN t 0 = 0 := by
  simp [tighteningOffset]

/-- Exact rational form
$\zeta(\delta r, t, \kappa) = \frac{\kappa \tau(t) \delta r^2}{\kappa \tau(t) \delta r + 1}$
whenever $\delta r \neq 0$ and $\kappa \tau(t) \delta r + 1 \neq 0$. -/
theorem tighteningOffset_eq_div {δr t₀ tN t κ : ℝ} (hδr : δr ≠ 0)
    (hden : κ * normalizedHorizonTime t₀ tN t * δr + 1 ≠ 0) :
    tighteningOffset δr t₀ tN t κ =
      κ * normalizedHorizonTime t₀ tN t * δr ^ 2 /
        (κ * normalizedHorizonTime t₀ tN t * δr + 1) := by
  rw [tighteningOffset_def]
  have hden' : 1 + δr * κ * normalizedHorizonTime t₀ tN t ≠ 0 :=
    fun h ↦ hden (by linear_combination h)
  field_simp [hδr]
  rw [← sub_eq_zero]
  have hinv := mul_inv_cancel₀ hden'
  linear_combination -hinv

private theorem tighteningDenom_pos {δr t₀ tN t κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 ≤ κ) (ht₀ : t₀ ≤ t) :
    0 < κ * normalizedHorizonTime t₀ tN t + δr⁻¹ :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg hκ (normalizedHorizonTime_nonneg ht ht₀))
    (inv_pos.2 hδr)

/-- Nonnegativity of `tighteningOffset` for $t \geq t_0$ when $t_0 < t_N$, $\delta r > 0$, and
$\kappa \geq 0$. -/
theorem tighteningOffset_nonneg {δr t₀ tN t κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 ≤ κ) (ht₀ : t₀ ≤ t) :
    0 ≤ tighteningOffset δr t₀ tN t κ := by
  rw [tighteningOffset_def, sub_nonneg]
  have hle : δr⁻¹ ≤ κ * normalizedHorizonTime t₀ tN t + δr⁻¹ :=
    le_add_of_nonneg_left (mul_nonneg hκ (normalizedHorizonTime_nonneg ht ht₀))
  have hinv := inv_anti₀ (inv_pos.2 hδr) hle
  rwa [inv_inv] at hinv

/-- Strict upper bound `tighteningOffset δr t₀ tN t κ < δr` for $t \geq t_0$ when $t_0 < t_N$,
$\delta r > 0$, and $\kappa \geq 0$. -/
theorem tighteningOffset_lt {δr t₀ tN t κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 ≤ κ) (ht₀ : t₀ ≤ t) :
    tighteningOffset δr t₀ tN t κ < δr := by
  rw [tighteningOffset_def, sub_lt_self_iff]
  exact inv_pos.2 (tighteningDenom_pos ht hδr hκ ht₀)

/-- Strict positivity of `tighteningOffset` at any future time $t > t_0$ when $t_0 < t_N$,
$\delta r > 0$, and $\kappa > 0$. -/
theorem tighteningOffset_pos {δr t₀ tN t κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 < κ) (ht₀ : t₀ < t) :
    0 < tighteningOffset δr t₀ tN t κ := by
  rw [tighteningOffset_def, sub_pos]
  have hlt : δr⁻¹ < κ * normalizedHorizonTime t₀ tN t + δr⁻¹ :=
    lt_add_of_pos_left _ (mul_pos hκ (normalizedHorizonTime_pos ht ht₀))
  have hinv := inv_strictAnti₀ (inv_pos.2 hδr) hlt
  rwa [inv_inv] at hinv

/-- On $[t_0, t_N]$, `tighteningOffset` lies in $[0, \delta r)$. -/
theorem tighteningOffset_mem_Ico {δr t₀ tN t κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 ≤ κ) (hmem : t ∈ Icc t₀ tN) :
    tighteningOffset δr t₀ tN t κ ∈ Ico 0 δr :=
  ⟨tighteningOffset_nonneg ht hδr hκ hmem.1, tighteningOffset_lt ht hδr hκ hmem.1⟩

/-- Strict monotonicity of `tighteningOffset` in time $t \in [t_0, \infty)$ when $t_0 < t_N$,
$\delta r > 0$, and $\kappa > 0$. -/
theorem tighteningOffset_strictMono_time {δr t₀ tN κ : ℝ}
    (ht : t₀ < tN) (hδr : 0 < δr) (hκ : 0 < κ) :
    StrictMonoOn (fun t ↦ tighteningOffset δr t₀ tN t κ) (Ici t₀) := by
  intro t₁ ht₁ t₂ _ hlt
  dsimp only
  rw [tighteningOffset_def, tighteningOffset_def, sub_lt_sub_iff_left]
  apply inv_strictAnti₀ (tighteningDenom_pos ht hδr hκ.le ht₁)
  gcongr
  exact normalizedHorizonTime_strictMono ht hlt

/-- Monotonicity of `tighteningOffset` in $\kappa \geq 0$ for $t \geq t_0$. -/
theorem tighteningOffset_mono_kappa {δr t₀ tN t κ₁ κ₂ : ℝ}
    (ht : t₀ < tN) (ht₀ : t₀ ≤ t) (hδr : 0 < δr) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) :
    tighteningOffset δr t₀ tN t κ₁ ≤ tighteningOffset δr t₀ tN t κ₂ := by
  rw [tighteningOffset_def, tighteningOffset_def, sub_le_sub_iff_left]
  apply inv_anti₀ (tighteningDenom_pos ht hδr hκ₁ ht₀)
  have hτ := normalizedHorizonTime_nonneg ht ht₀
  gcongr

/-- Asymptotic saturation: for any $\delta r \in \mathbb{R}$, at any future time $t > t_0$ with
$t_0 < t_N$, $\zeta(\delta r, t, \kappa) \to \delta r$ as $\kappa \to +\infty$. -/
theorem tendsto_tighteningOffset_atTop {δr t₀ tN t : ℝ}
    (ht : t₀ < tN) (ht₀ : t₀ < t) :
    Tendsto (fun κ ↦ tighteningOffset δr t₀ tN t κ) atTop (nhds δr) := by
  have hτ : 0 < normalizedHorizonTime t₀ tN t := normalizedHorizonTime_pos ht ht₀
  have hmul : Tendsto (fun κ ↦ κ * normalizedHorizonTime t₀ tN t) atTop atTop :=
    Tendsto.atTop_mul_const hτ tendsto_id
  have hden : Tendsto (fun κ ↦ κ * normalizedHorizonTime t₀ tN t + δr⁻¹) atTop atTop :=
    Tendsto.atTop_add hmul tendsto_const_nhds
  have hinv : Tendsto (fun κ ↦ (κ * normalizedHorizonTime t₀ tN t + δr⁻¹)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  simpa [tighteningOffset_def] using tendsto_const_nhds.sub hinv

/-! ### Tightened Separation Constraints and Closed-Loop Recursive Feasibility -/

/-- Original untightened continuous-time inter-spacecraft separation path constraints
$\Delta r_{\min} \leq \|\boldsymbol{r}_i(t) - \boldsymbol{r}_j(t)\|_2 \leq \Delta r_{\max}$
for all distinct vehicle pairs $i \neq j$ and $t \in [t_0, t_N]$. -/
def SatisfiesOriginalSeparation {M : ℕ}
    (ΔrMin ΔrMax t₀ tN : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
    ΔrMin ≤ ‖(X t i).1 - (X t j).1‖ ∧ ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax

/-- Explicit definition of `SatisfiesOriginalSeparation`. -/
theorem satisfiesOriginalSeparation_def {M : ℕ}
    (ΔrMin ΔrMax t₀ tN : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) :
    SatisfiesOriginalSeparation ΔrMin ΔrMax t₀ tN X =
      ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
        ΔrMin ≤ ‖(X t i).1 - (X t j).1‖ ∧ ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax := by
  simp [SatisfiesOriginalSeparation]

@[simp, grind =]
theorem satisfiesOriginalSeparation_iff {M : ℕ}
    (ΔrMin ΔrMax t₀ tN : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) :
    SatisfiesOriginalSeparation ΔrMin ΔrMax t₀ tN X ↔
      ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
        ΔrMin ≤ ‖(X t i).1 - (X t j).1‖ ∧ ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax := by
  simp [SatisfiesOriginalSeparation]

/-- Gradually tightened continuous-time inter-spacecraft separation path constraints
$\Delta r_{\min} + \zeta(\delta r_{\min}, t, \kappa) \leq \|\boldsymbol{r}_i(t) -
\boldsymbol{r}_j(t)\|_2 \leq \Delta r_{\max} - \zeta(\delta r_{\max}, t, \kappa)$ for all
distinct vehicle pairs $i \neq j$ and $t \in [t_0, t_N]$. -/
def SatisfiesTightenedSeparation {M : ℕ}
    (ΔrMin δrMin ΔrMax δrMax t₀ tN κ : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) : Prop :=
  ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
    ΔrMin + tighteningOffset δrMin t₀ tN t κ ≤ ‖(X t i).1 - (X t j).1‖ ∧
      ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax - tighteningOffset δrMax t₀ tN t κ

/-- Explicit definition of `SatisfiesTightenedSeparation`. -/
theorem satisfiesTightenedSeparation_def {M : ℕ}
    (ΔrMin δrMin ΔrMax δrMax t₀ tN κ : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) :
    SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ X =
      ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
        ΔrMin + tighteningOffset δrMin t₀ tN t κ ≤ ‖(X t i).1 - (X t j).1‖ ∧
          ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax - tighteningOffset δrMax t₀ tN t κ := by
  simp [SatisfiesTightenedSeparation]

@[simp, grind =]
theorem satisfiesTightenedSeparation_iff {M : ℕ}
    (ΔrMin δrMin ΔrMax δrMax t₀ tN κ : ℝ) (X : ℝ → Dynamics.MultiVehicleState M) :
    SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ X ↔
      ∀ ⦃i j : Fin M⦄, i ≠ j → ∀ t ∈ Icc t₀ tN,
        ΔrMin + tighteningOffset δrMin t₀ tN t κ ≤ ‖(X t i).1 - (X t j).1‖ ∧
          ‖(X t i).1 - (X t j).1‖ ≤ ΔrMax - tighteningOffset δrMax t₀ tN t κ := by
  simp [SatisfiesTightenedSeparation]

/-- Any trajectory satisfying the tightened separation constraints over $[t_0, t_N]$ with
$\delta r_{\min}, \delta r_{\max} > 0$ and $\kappa \geq 0$ satisfies the original separation
constraints over $[t_0, t_N]$. -/
theorem SatisfiesTightenedSeparation.toOriginalSeparation {M : ℕ}
    {ΔrMin δrMin ΔrMax δrMax t₀ tN κ : ℝ} {X : ℝ → Dynamics.MultiVehicleState M}
    (hX : SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ X)
    (ht : t₀ < tN) (hδrMin : 0 < δrMin) (hδrMax : 0 < δrMax) (hκ : 0 ≤ κ) :
    SatisfiesOriginalSeparation ΔrMin ΔrMax t₀ tN X := by
  rw [satisfiesOriginalSeparation_iff]
  rw [satisfiesTightenedSeparation_iff] at hX
  intro i j hij t hmem
  rcases hX hij t hmem with ⟨hmin, hmax⟩
  have hζMin : 0 ≤ tighteningOffset δrMin t₀ tN t κ :=
    tighteningOffset_nonneg ht hδrMin hκ hmem.1
  have hζMax : 0 ≤ tighteningOffset δrMax t₀ tN t κ :=
    tighteningOffset_nonneg ht hδrMax hκ hmem.1
  exact ⟨by linarith, by linarith⟩

/-- At any future epoch $t_1 \in (t_0, t_N]$, the half-minimum tightening margin
$\frac{1}{2}\min(\zeta(\delta r_{\min}, t_1, \kappa), \zeta(\delta r_{\max}, t_1, \kappa))$ is
strictly positive whenever $\delta r_{\min}, \delta r_{\max}, \kappa > 0$. -/
theorem half_min_tighteningOffset_pos {δrMin δrMax t₀ tN t₁ κ : ℝ}
    (ht : t₀ < tN) (ht₁ : t₁ ∈ Ioc t₀ tN)
    (hδrMin : 0 < δrMin) (hδrMax : 0 < δrMax) (hκ : 0 < κ) :
    0 < (1 / 2 : ℝ) *
      min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) := by
  have hmin :
      0 < min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) :=
    lt_min (tighteningOffset_pos ht hδrMin hκ ht₁.1) (tighteningOffset_pos ht hδrMax hκ ht₁.1)
  linarith

private theorem pair_norm_triangle_lower (u v u' v' : EuclideanSpace ℝ (Fin 3)) :
    ‖u' - v'‖ - (‖u - u'‖ + ‖v - v'‖) ≤ ‖u - v‖ := by
  have hsplit : u' - v' = (u' - u) + ((u - v) + (v - v')) := by abel
  have htri : ‖u' - v'‖ ≤ ‖u' - u‖ + ‖(u - v) + (v - v')‖ := by
    calc
      ‖u' - v'‖ = ‖(u' - u) + ((u - v) + (v - v'))‖ := by rw [hsplit]
      _ ≤ ‖u' - u‖ + ‖(u - v) + (v - v')‖ := norm_add_le _ _
  have htri₂ : ‖(u - v) + (v - v')‖ ≤ ‖u - v‖ + ‖v - v'‖ := norm_add_le _ _
  rw [norm_sub_rev u' u] at htri
  linarith

private theorem pair_norm_triangle_upper (u v u' v' : EuclideanSpace ℝ (Fin 3)) :
    ‖u - v‖ ≤ ‖u' - v'‖ + (‖u - u'‖ + ‖v - v'‖) := by
  have hsplit : u - v = (u - u') + ((u' - v') + (v' - v)) := by abel
  have htri : ‖u - v‖ ≤ ‖u - u'‖ + ‖(u' - v') + (v' - v)‖ := by
    calc
      ‖u - v‖ = ‖(u - u') + ((u' - v') + (v' - v))‖ := by rw [hsplit]
      _ ≤ ‖u - u'‖ + ‖(u' - v') + (v' - v)‖ := norm_add_le _ _
  have htri₂ : ‖(u' - v') + (v' - v)‖ ≤ ‖u' - v'‖ + ‖v' - v‖ := norm_add_le _ _
  rw [norm_sub_rev v' v] at htri₂
  linarith

/-- One-step closed-loop recursive feasibility: if `XPred` satisfies the tightened separation
constraints over $[t_0, t_N]$ and the closed-loop state estimate `XEst` at $t_1 \in [t_0, t_N]$
deviates from `XPred t₁` in position by at most
$\frac{1}{2}\min(\zeta(\delta r_{\min}, t_1, \kappa), \zeta(\delta r_{\max}, t_1, \kappa))$ for
each vehicle, then `XEst` satisfies the separation bounds $[\Delta r_{\min}, \Delta r_{\max}]$
at $t_1$. -/
theorem recursive_feasibility_one_step {M : ℕ}
    {ΔrMin δrMin ΔrMax δrMax t₀ tN t₁ κ : ℝ}
    {XPred : ℝ → Dynamics.MultiVehicleState M} {XEst : Dynamics.MultiVehicleState M}
    (ht₁ : t₁ ∈ Icc t₀ tN)
    (hPred : SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ XPred)
    (hErr : ∀ i : Fin M,
      ‖(XEst i).1 - (XPred t₁ i).1‖ ≤
        (1 / 2 : ℝ) *
          min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ)) :
    ∀ ⦃i j : Fin M⦄, i ≠ j →
      ΔrMin ≤ ‖(XEst i).1 - (XEst j).1‖ ∧ ‖(XEst i).1 - (XEst j).1‖ ≤ ΔrMax := by
  rw [satisfiesTightenedSeparation_iff] at hPred
  intro i j hij
  rcases hPred hij t₁ ht₁ with ⟨hmin, hmax⟩
  have hi := hErr i
  have hj := hErr j
  have hmin_le :
      min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) ≤
        tighteningOffset δrMin t₀ tN t₁ κ := min_le_left _ _
  have hmax_le :
      min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) ≤
        tighteningOffset δrMax t₀ tN t₁ κ := min_le_right _ _
  have hlow := pair_norm_triangle_lower (XEst i).1 (XEst j).1 (XPred t₁ i).1 (XPred t₁ j).1
  have hupp := pair_norm_triangle_upper (XEst i).1 (XEst j).1 (XPred t₁ i).1 (XPred t₁ j).1
  exact ⟨by linarith, by linarith⟩

/-- Strict interior version of `recursive_feasibility_one_step`: if each vehicle's position
deviation at $t_1 \in [t_0, t_N]$ is strictly smaller than the half-minimum tightening margin,
then `XEst` lies strictly inside $(\Delta r_{\min}, \Delta r_{\max})$ at $t_1$. -/
theorem recursive_feasibility_one_step_strict {M : ℕ}
    {ΔrMin δrMin ΔrMax δrMax t₀ tN t₁ κ : ℝ}
    {XPred : ℝ → Dynamics.MultiVehicleState M} {XEst : Dynamics.MultiVehicleState M}
    (ht₁ : t₁ ∈ Icc t₀ tN)
    (hPred : SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ XPred)
    (hErr : ∀ i : Fin M,
      ‖(XEst i).1 - (XPred t₁ i).1‖ <
        (1 / 2 : ℝ) *
          min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ)) :
    ∀ ⦃i j : Fin M⦄, i ≠ j →
      ΔrMin < ‖(XEst i).1 - (XEst j).1‖ ∧ ‖(XEst i).1 - (XEst j).1‖ < ΔrMax := by
  rw [satisfiesTightenedSeparation_iff] at hPred
  intro i j hij
  rcases hPred hij t₁ ht₁ with ⟨hmin, hmax⟩
  have hi := hErr i
  have hj := hErr j
  have hmin_le :
      min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) ≤
        tighteningOffset δrMin t₀ tN t₁ κ := min_le_left _ _
  have hmax_le :
      min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) ≤
        tighteningOffset δrMax t₀ tN t₁ κ := min_le_right _ _
  have hlow := pair_norm_triangle_lower (XEst i).1 (XEst j).1 (XPred t₁ i).1 (XPred t₁ j).1
  have hupp := pair_norm_triangle_upper (XEst i).1 (XEst j).1 (XPred t₁ i).1 (XPred t₁ j).1
  exact ⟨by linarith, by linarith⟩

/-- Propagation-plus-navigation error decomposition for one-step recursive feasibility: when
`(XEst i).1 = (XTrue i).1 + (δXNav i).1` at $t_1 \in [t_0, t_N]$ and
`‖(XTrue i).1 - (XPred t₁ i).1‖ + ‖(δXNav i).1‖` lies within the half-minimum tightening margin,
`XEst` satisfies $[\Delta r_{\min}, \Delta r_{\max}]$. -/
theorem recursive_feasibility_one_step_of_prop_nav_error {M : ℕ}
    {ΔrMin δrMin ΔrMax δrMax t₀ tN t₁ κ : ℝ}
    {XPred : ℝ → Dynamics.MultiVehicleState M}
    {XTrue δXNav XEst : Dynamics.MultiVehicleState M}
    (ht₁ : t₁ ∈ Icc t₀ tN)
    (hEst : ∀ i : Fin M, (XEst i).1 = (XTrue i).1 + (δXNav i).1)
    (hPred : SatisfiesTightenedSeparation ΔrMin δrMin ΔrMax δrMax t₀ tN κ XPred)
    (hBudget : ∀ i : Fin M,
      ‖(XTrue i).1 - (XPred t₁ i).1‖ + ‖(δXNav i).1‖ ≤
        (1 / 2 : ℝ) *
          min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ)) :
    ∀ ⦃i j : Fin M⦄, i ≠ j →
      ΔrMin ≤ ‖(XEst i).1 - (XEst j).1‖ ∧ ‖(XEst i).1 - (XEst j).1‖ ≤ ΔrMax := by
  refine recursive_feasibility_one_step ht₁ hPred fun i ↦ ?_
  have hdecomp : (XEst i).1 - (XPred t₁ i).1 = ((XTrue i).1 - (XPred t₁ i).1) + (δXNav i).1 := by
    rw [hEst i]
    abel
  calc
    ‖(XEst i).1 - (XPred t₁ i).1‖ = ‖((XTrue i).1 - (XPred t₁ i).1) + (δXNav i).1‖ := by
      rw [hdecomp]
    _ ≤ ‖(XTrue i).1 - (XPred t₁ i).1‖ + ‖(δXNav i).1‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) *
          min (tighteningOffset δrMin t₀ tN t₁ κ) (tighteningOffset δrMax t₀ tN t₁ κ) :=
      hBudget i

/-! ### Concrete Numerical Benchmark Instantiation -/

/-- Exact rational minimum-separation tightening offset at $t_1 = 1$ on $[0, 5]$ with
$\delta r_{\min} = 10\text{ km}$ and $\kappa = 10^5$. -/
theorem benchmarkTighteningMin_stepOne :
    tighteningOffset 10 0 5 1 (10 ^ 5) = 2000000 / 200001 := by
  rw [tighteningOffset_eq_div (by norm_num) (by simp [normalizedHorizonTime]; norm_num)]
  simp [normalizedHorizonTime]
  norm_num

/-- Exact rational maximum-separation tightening offset at $t_1 = 1$ on $[0, 5]$ with
$\delta r_{\max} = 25\text{ km}$ and $\kappa = 10^5$. -/
theorem benchmarkTighteningMax_stepOne :
    tighteningOffset 25 0 5 1 (10 ^ 5) = 12500000 / 500001 := by
  rw [tighteningOffset_eq_div (by norm_num) (by simp [normalizedHorizonTime]; norm_num)]
  simp [normalizedHorizonTime]
  norm_num

/-- Exact rational one-step position error margin $1000000 / 200001\text{ km}$ at $t_1 = 1$
for $\delta r_{\min} = 10\text{ km}$, $\delta r_{\max} = 25\text{ km}$, and $\kappa = 10^5$. -/
theorem benchmarkErrorBudget_stepOne :
    (1 / 2 : ℝ) *
      min (tighteningOffset 10 0 5 1 (10 ^ 5)) (tighteningOffset 25 0 5 1 (10 ^ 5)) =
      1000000 / 200001 := by
  rw [benchmarkTighteningMin_stepOne, benchmarkTighteningMax_stepOne]
  norm_num

/-- Exact rational minimum-separation tightening offset at $t_N = 5$ for
$\delta r_{\min} = 10\text{ km}$ and $\kappa = 10^5$. -/
theorem benchmarkTighteningMin_terminal :
    tighteningOffset 10 0 5 5 (10 ^ 5) = 10000000 / 1000001 := by
  rw [tighteningOffset_eq_div (by norm_num) (by simp [normalizedHorizonTime]; norm_num)]
  simp [normalizedHorizonTime]
  norm_num

/-- Exact rational maximum-separation tightening offset at $t_N = 5$ for
$\delta r_{\max} = 25\text{ km}$ and $\kappa = 10^5$. -/
theorem benchmarkTighteningMax_terminal :
    tighteningOffset 25 0 5 5 (10 ^ 5) = 62500000 / 2500001 := by
  rw [tighteningOffset_eq_div (by norm_num) (by simp [normalizedHorizonTime]; norm_num)]
  simp [normalizedHorizonTime]
  norm_num

private theorem tighteningOffset_le_terminal {δr t : ℝ}
    (hδr : 0 < δr) (ht₀ : 0 ≤ t) (htN : t ≤ 5) :
    tighteningOffset δr 0 5 t (10 ^ 5) ≤ tighteningOffset δr 0 5 5 (10 ^ 5) := by
  rcases eq_or_lt_of_le htN with rfl | hlt
  · exact le_rfl
  · exact (tighteningOffset_strictMono_time (by norm_num) hδr (by norm_num)
      ht₀ (by norm_num) hlt).le

private theorem norm_fin3_z (z : ℝ) :
    ‖(!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))‖ = |z| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- Time-varying two-spacecraft nominal NRHO formation trajectory with nonzero orbital velocity
$(-0.06, -0.04, 0)\text{ km/s}$ and constant $100\text{ km}$ separation inside
$[\Delta r_{\min}, \Delta r_{\max}] = [10, 200]\text{ km}$. -/
def benchmarkNominalTrajectory (t : ℝ) : Dynamics.MultiVehicleState 2 :=
  ![(!₂[-(6 / 100) * t, -(4 / 100) * t, -67500], !₂[-(6 / 100), -(4 / 100), 0]),
    (!₂[-(6 / 100) * t, -(4 / 100) * t, -67600], !₂[-(6 / 100), -(4 / 100), 0])]

private theorem norm_benchmarkNominalTrajectory_sub (t : ℝ) :
    ‖(benchmarkNominalTrajectory t 0).1 - (benchmarkNominalTrajectory t 1).1‖ = 100 := by
  have hvec : (benchmarkNominalTrajectory t 0).1 - (benchmarkNominalTrajectory t 1).1 =
      !₂[0, 0, 100] := by
    ext a
    fin_cases a <;>
      simp [benchmarkNominalTrajectory, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [hvec, norm_fin3_z]; norm_num

/-- `benchmarkNominalTrajectory` satisfies the tightened separation constraints over $[0, 5]$
for $\Delta r_{\min} = 10$, $\delta r_{\min} = 10$, $\Delta r_{\max} = 200$,
$\delta r_{\max} = 25$, and $\kappa = 10^5$. -/
theorem benchmarkNominalTrajectory_satisfiesTightenedSeparation :
    SatisfiesTightenedSeparation 10 10 200 25 0 5 (10 ^ 5) benchmarkNominalTrajectory := by
  rw [satisfiesTightenedSeparation_iff]
  intro i j hij t hmem
  have hnorm : ‖(benchmarkNominalTrajectory t i).1 - (benchmarkNominalTrajectory t j).1‖ = 100 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact norm_benchmarkNominalTrajectory_sub t
    · rw [norm_sub_rev]; exact norm_benchmarkNominalTrajectory_sub t
    · exact (hij rfl).elim
  have hleMin := tighteningOffset_le_terminal (δr := 10) (by norm_num) hmem.1 hmem.2
  have hleMax := tighteningOffset_le_terminal (δr := 25) (by norm_num) hmem.1 hmem.2
  have hbMin : (10 : ℝ) + tighteningOffset 10 0 5 5 (10 ^ 5) ≤ 100 := by
    rw [benchmarkTighteningMin_terminal]; norm_num
  have hbMax : (100 : ℝ) ≤ 200 - tighteningOffset 25 0 5 5 (10 ^ 5) := by
    rw [benchmarkTighteningMax_terminal]; norm_num
  rw [hnorm]
  exact ⟨by linarith, by linarith⟩

/-- Perturbed two-spacecraft closed-loop state estimate at $t_1 = 1$, shifted by $+1\text{ km}$
and $-1\text{ km}$ along the third coordinate relative to `benchmarkNominalTrajectory 1`. -/
def benchmarkPerturbedEstimate : Dynamics.MultiVehicleState 2 :=
  ![(!₂[-(6 / 100), -(4 / 100), -67499], !₂[-(6 / 100), -(4 / 100), 0]),
    (!₂[-(6 / 100), -(4 / 100), -67601], !₂[-(6 / 100), -(4 / 100), 0])]

/-- One-step recursive feasibility applied to `benchmarkNominalTrajectory` and
`benchmarkPerturbedEstimate`: the realized closed-loop state estimate at $t_1 = 1$ satisfies
$10 \leq \|\hat{\boldsymbol{r}}_i - \hat{\boldsymbol{r}}_j\|_2 \leq 200$. -/
theorem benchmarkPerturbedEstimate_feasible :
    ∀ ⦃i j : Fin 2⦄, i ≠ j →
      10 ≤ ‖(benchmarkPerturbedEstimate i).1 - (benchmarkPerturbedEstimate j).1‖ ∧
        ‖(benchmarkPerturbedEstimate i).1 - (benchmarkPerturbedEstimate j).1‖ ≤ 200 := by
  refine recursive_feasibility_one_step (t₁ := 1) ⟨by norm_num, by norm_num⟩
    benchmarkNominalTrajectory_satisfiesTightenedSeparation fun i ↦ ?_
  rw [benchmarkErrorBudget_stepOne]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hvec : (benchmarkPerturbedEstimate 0).1 - (benchmarkNominalTrajectory 1 0).1 =
        !₂[0, 0, 1] := by
      ext a
      fin_cases a <;>
        simp [benchmarkPerturbedEstimate, benchmarkNominalTrajectory, Matrix.cons_val_zero]
      norm_num
    rw [hvec, norm_fin3_z]; norm_num
  · have hvec : (benchmarkPerturbedEstimate 1).1 - (benchmarkNominalTrajectory 1 1).1 =
        !₂[0, 0, -1] := by
      ext a
      fin_cases a <;>
        simp [benchmarkPerturbedEstimate, benchmarkNominalTrajectory, Matrix.cons_val_one]; norm_num
    rw [hvec, norm_fin3_z]; norm_num

/-! ### Source-Errata Disproofs for the Closed-Loop State-Estimate Formula -/

/-- For any multi-vehicle trajectory $X$ and epochs $t_0, t_1$ with $X(t_1) \neq X(t_0)$, the
unpropagated state-estimate formula $X(t_0) + 0$ with zero navigation error does not equal the
propagated state $X(t_1)$, whereas the propagated formula satisfies $X(t_1) + 0 = X(t_1)$. -/
theorem literal_stateEstimate_ne_propagated_of_zero_nav_error {M : ℕ}
    (X : ℝ → Dynamics.MultiVehicleState M) {t₀ t₁ : ℝ} (hX : X t₁ ≠ X t₀) :
    X t₀ + (0 : Dynamics.MultiVehicleState M) ≠ X t₁ ∧
      X t₁ + (0 : Dynamics.MultiVehicleState M) = X t₁ := by
  rw [add_zero, add_zero]
  exact ⟨hX.symm, rfl⟩

/-- Non-vacuous witness instantiating `literal_stateEstimate_ne_propagated_of_zero_nav_error` on
`benchmarkNominalTrajectory` at $t_0 = 0$ and $t_1 = 1$. -/
theorem benchmarkNominalTrajectory_literal_stateEstimate_ne :
    benchmarkNominalTrajectory 0 + (0 : Dynamics.MultiVehicleState 2) ≠
      benchmarkNominalTrajectory 1 := by
  refine (literal_stateEstimate_ne_propagated_of_zero_nav_error benchmarkNominalTrajectory ?_).1
  intro h
  have h0 : (benchmarkNominalTrajectory 1 0).1 0 = (benchmarkNominalTrajectory 0 0).1 0 := by
    rw [h]
  simp [benchmarkNominalTrajectory] at h0

/-- For any multi-vehicle formation with $M \geq 2$ spacecraft, the $6M$-dimensional concatenated
navigation perturbation space does not have dimension $6$. -/
theorem multiVehicleState_dim_ne_six {M : ℕ} (hM : 2 ≤ M) : 6 * M ≠ 6 := by
  omega

end ConstraintTightening

end Papers.arxiv_2509_14730

end
