module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisia Medvedeva, Alessio Franci, Fernando
   Castaños, "Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case
   Study", arXiv:2506.10203 (v1), https://arxiv.org/abs/2506.10203. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Papers.arxiv_2506_10203.RhythmicDesign
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slow Dynamics and Discrete-Time Error Inclusion

This module formalizes Section 4.2 (Slow dynamics, discrete-time behavior) of Taisia Medvedeva,
Alessio Franci, and Fernando Castaños, *Formalizing Neuromorphic Control Systems: A General
Proposal and A Rhythmic Case Study* (`arXiv:2506.10203v1`), on top of
`Papers.«arxiv-2506.10203».RhythmicDesign` and
`PaperLib.Optimization.MonotoneOperator.MaximalMonotone`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2506.10203».BetaFirstStep`, `Papers.«arxiv-2506.10203».ErrorInclusionStep`,
  `Papers.«arxiv-2506.10203».IsErrorTrajectory`, `Papers.«arxiv-2506.10203».coeffG0`,
  `Papers.«arxiv-2506.10203».coeffG1`, `Papers.«arxiv-2506.10203».coeffG2`,
  `Papers.«arxiv-2506.10203».betaFirstStep_iff_errorInclusionStep`,
  `Papers.«arxiv-2506.10203».causalBurstWidth_single_event_mem_betaFirstStep`, and
  `Papers.«arxiv-2506.10203».causalBurstWidth_single_event_mem_betaFirstStep_of_adaptationSpec`:
  first-order burst-width and error difference inclusions, slow-dynamics coefficients, and
  reduction from the causal burst-width recursion on general adaptation event sets.
* `Papers.«arxiv-2506.10203».IsErrorFixedPoint`, `Papers.«arxiv-2506.10203».errorFixedPoint`,
  `Papers.«arxiv-2506.10203».signumResolvent`,
  `Papers.«arxiv-2506.10203».mem_id_add_smul_setSignum_iff`,
  `Papers.«arxiv-2506.10203».isSetMonotone_setSignum`,
  `Papers.«arxiv-2506.10203».isMaximalMonotone_setSignum`,
  `Papers.«arxiv-2506.10203».resolvent_setSignum_eq`,
  `Papers.«arxiv-2506.10203».isErrorFixedPoint_iff`, and
  `Papers.«arxiv-2506.10203».errorFixedPoint_unique`: maximal monotonicity and resolvent of the
  multivalued signum operator and uniqueness of the fixed point
  $\tilde{\beta}_{\mathrm{fix}} = \min\{0, (g_2 - g_0)/(1 - g_1)\}$.
* `Papers.«arxiv-2506.10203».errorFixedPoint_globallyAsymptoticallyStable_of_lt`,
  `Papers.«arxiv-2506.10203».errorFixedPoint_gas_physical_witness`,
  `Papers.«arxiv-2506.10203».isErrorTrajectory_tendsto_zero_of_eq_of_neg`,
  `Papers.«arxiv-2506.10203».isErrorTrajectory_tendsto_zero_of_eq`, and
  `Papers.«arxiv-2506.10203».prop5_boundary_not_lyapunovStable`: global asymptotic stability for
  $g_0 > g_2 > 0$, global attractivity of $0$ at $g_0 = g_2 > 0$, and counterexample to Lyapunov
  stability and fixed-point invariance at the boundary $g_0 = g_2$.
* `Papers.«arxiv-2506.10203».prop6_lyapunov_decrease`,
  `Papers.«arxiv-2506.10203».prop6_ultimate_bound_repaired`,
  `Papers.«arxiv-2506.10203».prop6_periodic_orbit_counterexample`,
  `Papers.«arxiv-2506.10203».prop6_ultimate_bound_sharp`, and
  `Papers.«arxiv-2506.10203».gammaBifurcation`: one-step Lyapunov decrease, repaired sharp
  ultimate bound $\limsup_{k\to\infty}|\tilde{\beta}_k| \le g_0 + g_2$, a 3-periodic physical
  counterexample to $(g_0 + g_2)/(1 + g_1)$, a 2-periodic sharpness witness attaining $g_0 + g_2$,
  and the bifurcation gain $\gamma^\star$.

## Source correspondence

* Section 4.2, `eq:beta_recursion_3`, `eq:beta_first`, `eq:beta_error`, `eq:gs`
  (`main.tex:493-558`): `BetaFirstStep`, `ErrorInclusionStep`,
  `IsErrorTrajectory`, `coeffG0`, `coeffG1`, `coeffG2`,
  `betaFirstStep_iff_errorInclusionStep`, `causalBurstWidth_single_event_mem_betaFirstStep`,
  `causalBurstWidth_single_event_mem_betaFirstStep_of_adaptationSpec`
* Section 4.2, unlabelled Proposition 4 & `eq:beta_fix`
  (`main.tex:561-582`): `IsErrorFixedPoint`, `errorFixedPoint`,
  `signumResolvent`, `mem_id_add_smul_setSignum_iff`, `isSetMonotone_setSignum`,
  `isMaximalMonotone_setSignum`, `resolvent_setSignum_eq`, `isErrorFixedPoint_iff`,
  `errorFixedPoint_unique`
* Section 4.2, Proposition 5 (`prop:behav_1`, `eq:D_lyap_1`)
  (`main.tex:585-603`): `errorInclusionStep_of_neg`,
  `errorInclusionStep_lyapunov_diff_of_neg`, `errorInclusionStep_neg_invariant`,
  `errorInclusionStep_lt_fixedPoint_invariant`,
  `errorInclusionStep_Ioo_two_fixedPoint_zero_invariant`, `isErrorTrajectory_add_of_neg`,
  `errorInclusionStep_le_sub_of_nonneg`, `errorFixedPoint_globallyAsymptoticallyStable_of_lt`,
  `errorFixedPoint_gas_physical_witness`, `isErrorTrajectory_tendsto_zero_of_eq_of_neg`,
  `isErrorTrajectory_tendsto_zero_of_eq`, `coeffs_at_boundary_example`,
  `prop5_boundary_not_lyapunovStable`
* Section 4.2, Proposition 6 (`prop:behav_2`) & bifurcation gain $\gamma^\star$
  (`main.tex:607-643`): `prop6_lyapunov_decrease`,
  `errorInclusionStep_Icc_invariant`, `errorInclusionStep_abs_le_max`,
  `isErrorTrajectory_abs_le_max`, `prop6_ultimate_bound_repaired`,
  `periodicCounterexampleSeq`, `prop6_periodic_orbit_counterexample`, `sharpTwoPeriodicSeq`,
  `prop6_ultimate_bound_sharp`, `gammaBifurcation`, `coeffG2_eq_coeffG0_iff`
-/

public section

namespace Papers.arxiv_2506_10203

open Set Filter Topology

/-! ### Discrete-time slow dynamics and error difference inclusion -/

/-- First-order discrete-time burst-width difference inclusion
$\beta_{k+1} \in e^{-c\pi/\omega^\star} \beta_k -
\gamma \mathrm{Sgn}(\beta_k - \beta^\star) e^{-c\pi/(2\omega^\star)}$. -/
def BetaFirstStep (c ω_star γ β_star β_k β_next : ℝ) : Prop :=
  ∃ s ∈ setSignum (β_k - β_star),
    β_next =
      Real.exp (-c * (Real.pi / ω_star)) * β_k -
        γ * s * Real.exp (-c * (Real.pi / (2 * ω_star)))

@[simp]
lemma betaFirstStep_iff (c ω_star γ β_star β_k β_next : ℝ) :
    BetaFirstStep c ω_star γ β_star β_k β_next ↔
      ∃ s ∈ setSignum (β_k - β_star),
        β_next =
          Real.exp (-c * (Real.pi / ω_star)) * β_k -
            γ * s * Real.exp (-c * (Real.pi / (2 * ω_star))) :=
  Iff.rfl

/-- Discrete-time error difference inclusion step
$\tilde{\beta}_{k+1} \in -g_0 + g_1 \tilde{\beta}_k - g_2 \mathrm{Sgn}(\tilde{\beta}_k)$. -/
def ErrorInclusionStep (g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ) : Prop :=
  ∃ s ∈ setSignum β_tilde_k, β_tilde_next = -g₀ + g₁ * β_tilde_k - g₂ * s

@[simp]
lemma errorInclusionStep_iff (g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ) :
    ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next ↔
      ∃ s ∈ setSignum β_tilde_k, β_tilde_next = -g₀ + g₁ * β_tilde_k - g₂ * s :=
  Iff.rfl

/-- A sequence $\tilde{\beta} : \mathbb{N} \to \mathbb{R}$ is a trajectory of the error difference
inclusion if every consecutive pair $(\tilde{\beta}_k, \tilde{\beta}_{k+1})$ satisfies
`ErrorInclusionStep g₀ g₁ g₂`. -/
def IsErrorTrajectory (g₀ g₁ g₂ : ℝ) (β_tilde : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ErrorInclusionStep g₀ g₁ g₂ (β_tilde k) (β_tilde (k + 1))

@[simp]
lemma isErrorTrajectory_iff (g₀ g₁ g₂ : ℝ) (β_tilde : ℕ → ℝ) :
    IsErrorTrajectory g₀ g₁ g₂ β_tilde ↔
      ∀ k : ℕ, ErrorInclusionStep g₀ g₁ g₂ (β_tilde k) (β_tilde (k + 1)) :=
  Iff.rfl

/-- Slow-dynamics drift coefficient $g_0 = (1 - e^{-c\pi/\omega^\star}) \beta^\star$. -/
noncomputable def coeffG0 (c ω_star β_star : ℝ) : ℝ :=
  (1 - Real.exp (-c * (Real.pi / ω_star))) * β_star

/-- Slow-dynamics contraction factor $g_1 = e^{-c\pi/\omega^\star}$. -/
noncomputable def coeffG1 (c ω_star : ℝ) : ℝ :=
  Real.exp (-c * (Real.pi / ω_star))

/-- Slow-dynamics switching gain $g_2 = \gamma e^{-c\pi/(2\omega^\star)}$. -/
noncomputable def coeffG2 (c ω_star γ : ℝ) : ℝ :=
  γ * Real.exp (-c * (Real.pi / (2 * ω_star)))

@[simp]
lemma coeffG0_apply (c ω_star β_star : ℝ) :
    coeffG0 c ω_star β_star = (1 - Real.exp (-c * (Real.pi / ω_star))) * β_star := by
  rfl

@[simp]
lemma coeffG1_apply (c ω_star : ℝ) :
    coeffG1 c ω_star = Real.exp (-c * (Real.pi / ω_star)) := by
  rfl

@[simp]
lemma coeffG2_apply (c ω_star γ : ℝ) :
    coeffG2 c ω_star γ = γ * Real.exp (-c * (Real.pi / (2 * ω_star))) := by
  rfl

/-- The coefficient $g_1 = e^{-c\pi/\omega^\star}$ is strictly positive for all
$c, \omega^\star$. -/
lemma coeffG1_pos (c ω_star : ℝ) : 0 < coeffG1 c ω_star :=
  Real.exp_pos _

/-- For $c > 0$ and $\omega^\star > 0$, the contraction factor $g_1$ satisfies $g_1 < 1$. -/
lemma coeffG1_lt_one {c ω_star : ℝ} (hc : 0 < c) (hω : 0 < ω_star) :
    coeffG1 c ω_star < 1 := by
  rw [coeffG1_apply, Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi / ω_star := div_pos Real.pi_pos hω
  nlinarith

/-- For $c > 0$ and $\omega^\star > 0$, $g_1 \in (0, 1)$. -/
lemma coeffG1_mem_Ioo {c ω_star : ℝ} (hc : 0 < c) (hω : 0 < ω_star) :
    0 < coeffG1 c ω_star ∧ coeffG1 c ω_star < 1 :=
  ⟨coeffG1_pos c ω_star, coeffG1_lt_one hc hω⟩

/-- For $c > 0$, $\omega^\star > 0$, and $\beta^\star > 0$, the coefficient $g_0$ is strictly
positive. -/
lemma coeffG0_pos {c ω_star β_star : ℝ} (hc : 0 < c) (hω : 0 < ω_star) (hβ : 0 < β_star) :
    0 < coeffG0 c ω_star β_star := by
  have h1 : coeffG1 c ω_star < 1 := coeffG1_lt_one hc hω
  rw [coeffG1_apply] at h1
  rw [coeffG0_apply]
  exact mul_pos (sub_pos.mpr h1) hβ

/-- For $\gamma > 0$, the switching coefficient $g_2$ is strictly positive. -/
lemma coeffG2_pos (c ω_star : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < coeffG2 c ω_star γ :=
  mul_pos hγ (Real.exp_pos _)

/-- Exact equivalence between the burst-width recursion step `BetaFirstStep` and the error
difference inclusion step `ErrorInclusionStep` for $\tilde{\beta}_k = \beta_k - \beta^\star$. -/
theorem betaFirstStep_iff_errorInclusionStep (c ω_star γ β_star β_k β_next : ℝ) :
    BetaFirstStep c ω_star γ β_star β_k β_next ↔
      ErrorInclusionStep (coeffG0 c ω_star β_star) (coeffG1 c ω_star) (coeffG2 c ω_star γ)
        (β_k - β_star) (β_next - β_star) := by
  simp only [betaFirstStep_iff, errorInclusionStep_iff, coeffG0_apply, coeffG1_apply,
    coeffG2_apply]
  constructor <;> (rintro ⟨s, hs, hstep⟩; refine ⟨s, hs, by linarith⟩)

private lemma tsum_subtype_of_eq_singleton {S : Set ℝ} {τ : ℝ} (hS : S = {τ}) (f : ℝ → ℝ) :
    (∑' r : S, f r) = f τ := by
  rw [tsum_subtype S f, hS]
  rw [tsum_eq_single τ]
  · simp
  · intro r hr
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hr)]

/-- Reduction of the causal burst-width recursion on an arbitrary adaptation event set
$\mathcal{H} \subseteq \mathbb{R}$ to `BetaFirstStep` when there is a unique adaptation event
$\tau \in \mathcal{H} \cap [t_k, t_{k+1})$ with half-period step
$t_{k+1} - t_k = \pi / \omega^\star$, quarter-period lag $t_{k+1} - \tau = \pi / (2\omega^\star)$,
and polarity $\alpha_{\mathrm{h}}(\tau) \in \mathrm{Sgn}(\beta^\star - \beta(t_k))$. -/
theorem causalBurstWidth_single_event_mem_betaFirstStep (H : Set ℝ) (α_h : ℝ → ℝ)
    {c ω_star γ β_star t_k t_next τ : ℝ} (hω : 0 < ω_star) (hγ : γ ≠ 0)
    (huniq : H ∩ Ico t_k t_next = {τ})
    (hΔ : t_next - t_k = Real.pi / ω_star)
    (hτ : t_next - τ = Real.pi / (2 * ω_star))
    (hsumm :
      Summable (fun r : (H ∩ Iio t_next : Set ℝ) ↦
        α_h r * adaptiveImpulseResponse γ c (t_next - r)))
    (hα :
      α_h τ ∈
        setSignum (β_star - causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k)) :
    BetaFirstStep c ω_star γ β_star
      (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k)
      (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next) := by
  have hΔ_pos : 0 < t_next - t_k := hΔ ▸ div_pos Real.pi_pos hω
  have hlt : t_k < t_next := sub_pos.mp hΔ_pos
  have hτ_pos : 0 < t_next - τ := hτ ▸ div_pos Real.pi_pos (by linarith)
  have hstep := causalBurstWidth_step_eq H α_h hγ c hlt hsumm
  rw [tsum_subtype_of_eq_singleton huniq (fun r ↦ α_h r * adaptiveImpulseResponse γ c (t_next - r)),
    adaptiveImpulseResponse_of_pos γ c hΔ_pos, adaptiveImpulseResponse_of_pos γ c hτ_pos,
    hΔ, hτ] at hstep
  refine ⟨-α_h τ, ?_, ?_⟩
  · rw [← mem_setSignum_neg_iff]
    convert hα using 2
    ring
  · rw [hstep]
    field_simp [hγ]
    ring

/-- End-to-end derivation of `BetaFirstStep` directly from the adaptation event specification and
local strict monotonicity of the amplitude map $\hat{A}$ on a domain $D$, bridging the monotonic
burst-width recursion to the first-order slow dynamics when $\mathcal{H} \cap [t_k, t_{k+1}) =
\{\tau\}$ and the preceding actuation event satisfies $\rho_\tau = t_k$. -/
theorem causalBurstWidth_single_event_mem_betaFirstStep_of_adaptationSpec
    (A H : Set ℝ) (y dy α_h A_hat : ℝ → ℝ)
    {D : Set ℝ} {c ω_star γ β_star A_star t_k t_next τ : ℝ}
    (hω : 0 < ω_star) (hγ : γ ≠ 0)
    (hmono : StrictMonoOn A_hat D) (hβ_star : β_star ∈ D) (hstar : A_hat β_star = A_star)
    (hadapt : AdaptationEventSpec H y dy α_h A_star)
    (hy :
      ∀ r ∈ H,
        y r = A_hat (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A r)))
    (huniq : H ∩ Ico t_k t_next = {τ})
    (hρ : precedingEvent A τ = t_k)
    (hmemD : causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k ∈ D)
    (hΔ : t_next - t_k = Real.pi / ω_star)
    (hτ : t_next - τ = Real.pi / (2 * ω_star))
    (hsumm :
      Summable (fun r : (H ∩ Iio t_next : Set ℝ) ↦
        α_h r * adaptiveImpulseResponse γ c (t_next - r))) :
    BetaFirstStep c ω_star γ β_star
      (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k)
      (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next) := by
  have hΔ_pos : 0 < t_next - t_k := hΔ ▸ div_pos Real.pi_pos hω
  have hlt : t_k < t_next := sub_pos.mp hΔ_pos
  have hτ_pos : 0 < t_next - τ := hτ ▸ div_pos Real.pi_pos (by linarith)
  have hτ_mem : τ ∈ H ∩ Ico t_k t_next := by
    rw [huniq]
    exact Set.mem_singleton τ
  have hmemD_all :
      ∀ r ∈ H, t_k ≤ r ∧ r < t_next →
        causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A r) ∈ D := by
    intro r hrH hrange
    have hr_eq : r = τ := by
      have : r ∈ H ∩ Ico t_k t_next := ⟨hrH, hrange.1, hrange.2⟩
      rw [huniq, Set.mem_singleton_iff] at this
      exact this
    rw [hr_eq, hρ]
    exact hmemD
  obtain ⟨s, hs, hrec⟩ :=
    beta_recursion_of_strictMonoOn A H y dy α_h A_hat hmono hβ_star hstar hγ c hlt hadapt hy
      hmemD_all hsumm
  rw [tsum_subtype_of_eq_singleton huniq (fun r ↦ s r * adaptiveImpulseResponse γ c (t_next - r)),
    adaptiveImpulseResponse_of_pos γ c hΔ_pos, adaptiveImpulseResponse_of_pos γ c hτ_pos,
    hΔ, hτ] at hrec
  have hsτ :
      s τ ∈ setSignum (β_star - causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k) := by
    have := hs τ hτ_mem.1 ⟨hτ_mem.2.1, hτ_mem.2.2⟩
    rwa [hρ] at this
  refine ⟨-s τ, ?_, ?_⟩
  · rw [← mem_setSignum_neg_iff]
    convert hsτ using 2
    ring
  · rw [hrec]
    field_simp [hγ]
    ring

/-! ### Resolvent of the maximally monotone signum operator and unique fixed point -/

/-- A point $x \in \mathbb{R}$ is a fixed point of the error difference inclusion if
$x \in -g_0 + g_1 x - g_2 \mathrm{Sgn}(x)$. -/
def IsErrorFixedPoint (g₀ g₁ g₂ x : ℝ) : Prop :=
  ErrorInclusionStep g₀ g₁ g₂ x x

@[simp]
lemma isErrorFixedPoint_iff_step (g₀ g₁ g₂ x : ℝ) :
    IsErrorFixedPoint g₀ g₁ g₂ x ↔ ErrorInclusionStep g₀ g₁ g₂ x x :=
  Iff.rfl

/-- The explicit fixed point $\tilde{\beta}_{\mathrm{fix}} = \min\{0, (g_2 - g_0)/(1 - g_1)\}$ of
the error difference inclusion. -/
noncomputable def errorFixedPoint (g₀ g₁ g₂ : ℝ) : ℝ :=
  min 0 ((g₂ - g₀) / (1 - g₁))

@[simp]
lemma errorFixedPoint_apply (g₀ g₁ g₂ : ℝ) :
    errorFixedPoint g₀ g₁ g₂ = min 0 ((g₂ - g₀) / (1 - g₁)) := by
  rfl

/-- The fixed point $\tilde{\beta}_{\mathrm{fix}}$ is always non-positive. -/
lemma errorFixedPoint_nonpos (g₀ g₁ g₂ : ℝ) : errorFixedPoint g₀ g₁ g₂ ≤ 0 :=
  min_le_left 0 _

/-- When $g_2 \le g_0$ and $g_1 < 1$, $\tilde{\beta}_{\mathrm{fix}} = -(g_0 - g_2)/(1 - g_1)$. -/
lemma errorFixedPoint_of_le {g₀ g₁ g₂ : ℝ} (h : g₂ ≤ g₀) (hg₁ : g₁ < 1) :
    errorFixedPoint g₀ g₁ g₂ = -(g₀ - g₂) / (1 - g₁) := by
  rw [errorFixedPoint_apply]
  have h1 : 0 < 1 - g₁ := sub_pos.mpr hg₁
  have h2 : (g₂ - g₀) / (1 - g₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1)
  rw [min_eq_right h2]
  ring

/-- When $g_0 \le g_2$ and $g_1 < 1$, $\tilde{\beta}_{\mathrm{fix}} = 0$. -/
lemma errorFixedPoint_of_ge {g₀ g₁ g₂ : ℝ} (h : g₀ ≤ g₂) (hg₁ : g₁ < 1) :
    errorFixedPoint g₀ g₁ g₂ = 0 := by
  rw [errorFixedPoint_apply]
  have h1 : 0 < 1 - g₁ := sub_pos.mpr hg₁
  have h2 : 0 ≤ (g₂ - g₀) / (1 - g₁) := div_nonneg (by linarith) (le_of_lt h1)
  exact min_eq_left h2

/-- The single-valued resolvent $(I + \varepsilon \mathrm{Sgn})^{-1}(x) =
x - \min\{|x|, \varepsilon\}\mathrm{sgn}(x)$ of the maximally monotone multivalued signum operator
for $\varepsilon > 0$. -/
noncomputable def signumResolvent (ε x : ℝ) : ℝ :=
  if 0 < x then x - min (|x|) ε else if x < 0 then x + min (|x|) ε else 0

lemma signumResolvent_def (ε x : ℝ) :
    signumResolvent ε x =
      if 0 < x then x - min (|x|) ε else if x < 0 then x + min (|x|) ε else 0 := by
  rfl

/-- Characterization of the resolvent $(I + \varepsilon \mathrm{Sgn})^{-1}$: for $\varepsilon > 0$,
$y \in x + \varepsilon \mathrm{Sgn}(x)$ if and only if
$x = \mathrm{signumResolvent}(\varepsilon, y)$. -/
theorem mem_id_add_smul_setSignum_iff {ε x y : ℝ} (hε : 0 < ε) :
    y ∈ ({x + ε * s | s ∈ setSignum x} : Set ℝ) ↔ x = signumResolvent ε y := by
  simp only [Set.mem_ofPred_eq, mem_setSignum_iff]
  constructor
  · rintro ⟨s, (⟨hx, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨hx, rfl⟩), rfl⟩
    · have hy : x + ε * (-1) < 0 := by linarith
      have habs : |x + ε * (-1)| = -(x + ε * (-1)) := abs_of_neg hy
      have hmin : min (|x + ε * (-1)|) ε = ε := by
        rw [habs]; exact min_eq_right (by linarith)
      rw [signumResolvent_def, hmin]
      split_ifs <;> linarith
    · simp only [zero_add]
      rw [signumResolvent_def]
      split_ifs with hgt hlt
      · have habs : |ε * s| = ε * s := abs_of_pos hgt
        have hmin : min (|ε * s|) ε = ε * s := by
          rw [habs]; exact min_eq_left (by nlinarith)
        rw [hmin]; ring
      · have habs : |ε * s| = -(ε * s) := abs_of_neg hlt
        have hmin : min (|ε * s|) ε = -(ε * s) := by
          rw [habs]; exact min_eq_left (by nlinarith)
        rw [hmin]; ring
      · rfl
    · have hy : 0 < x + ε * 1 := by linarith
      have habs : |x + ε * 1| = x + ε * 1 := abs_of_pos hy
      have hmin : min (|x + ε * 1|) ε = ε := by
        rw [habs]; exact min_eq_right (by linarith)
      rw [signumResolvent_def, hmin]
      split_ifs; linarith
  · intro hx
    rw [hx, signumResolvent_def]
    split_ifs with hypos hyneg
    · rw [abs_of_pos hypos]
      rcases le_or_gt y ε with hle | hgt
      · rw [min_eq_left hle, sub_self]
        refine ⟨y / ε, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_⟩
        · rw [le_div_iff₀ hε]; linarith
        · rw [div_le_iff₀ hε]; linarith
        · field_simp [ne_of_gt hε]; ring
      · rw [min_eq_right (le_of_lt hgt)]
        exact ⟨1, Or.inr (Or.inr ⟨by linarith, rfl⟩), by ring⟩
    · rw [abs_of_neg hyneg]
      rcases le_or_gt (-y) ε with hle | hgt
      · rw [min_eq_left hle, add_neg_cancel]
        refine ⟨y / ε, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_⟩
        · rw [le_div_iff₀ hε]; linarith
        · rw [div_le_iff₀ hε]; linarith
        · field_simp [ne_of_gt hε]; ring
      · rw [min_eq_right (le_of_lt hgt)]
        exact ⟨-1, Or.inl ⟨by linarith, rfl⟩, by ring⟩
    · have hy0 : y = 0 := by linarith
      subst hy0
      exact ⟨0, Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩), by ring⟩

/-- The multivalued signum operator $\mathrm{Sgn} : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is a
monotone set-valued operator on the Hilbert space $\mathbb{R}$. -/
theorem isSetMonotone_setSignum : MonotoneOperator.IsSetMonotone setSignum := by
  rw [MonotoneOperator.isSetMonotone_iff]
  intro x y u v hu hv
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mem_setSignum_iff] at hu hv
  rcases hu with ⟨hx, rfl⟩ | ⟨rfl, hu1, hu2⟩ | ⟨hx, rfl⟩ <;>
    rcases hv with ⟨hy, rfl⟩ | ⟨rfl, hv1, hv2⟩ | ⟨hy, rfl⟩ <;>
    nlinarith

/-- The multivalued signum operator $\mathrm{Sgn} : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is
maximally monotone on the Hilbert space $\mathbb{R}$. -/
theorem isMaximalMonotone_setSignum : MonotoneOperator.IsMaximalMonotone setSignum := by
  refine isSetMonotone_setSignum.isMaximalMonotone_of_surjective_id_add (fun y ↦ ?_)
  have hmem := (mem_id_add_smul_setSignum_iff (ε := 1) (x := signumResolvent 1 y) (y := y)
    one_pos).mpr rfl
  rcases hmem with ⟨s, hs, hEq⟩
  refine ⟨signumResolvent 1 y, ?_⟩
  have hsub : y - signumResolvent 1 y = s := by linarith
  rwa [hsub]

/-- For every $\varepsilon > 0$ and $x \in \mathbb{R}$, the canonical maximal-monotone resolvent
`MonotoneOperator.resolvent setSignum ε x` coincides with the closed-form soft-thresholding
formula `signumResolvent ε x`. -/
theorem resolvent_setSignum_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    MonotoneOperator.resolvent setSignum ε x = signumResolvent ε x := by
  symm
  rw [isMaximalMonotone_setSignum.eq_resolvent_iff hε]
  have hmem := (mem_id_add_smul_setSignum_iff (ε := ε) (x := signumResolvent ε x) (y := x)
    hε).mpr rfl
  rcases hmem with ⟨s, hs, hEq⟩
  exact ⟨s, hs, by simpa [smul_eq_mul] using hEq⟩

/-- For $g_0 > 0$, $g_1 < 1$, and $g_2 > 0$, a real number $x$ is a fixed point of the error
difference inclusion if and only if $x = \tilde{\beta}_{\mathrm{fix}} =
\min\{0, (g_2 - g_0)/(1 - g_1)\}$. -/
theorem isErrorFixedPoint_iff {g₀ g₁ g₂ : ℝ} (hg₀ : 0 < g₀) (hg₁ : g₁ < 1) (hg₂ : 0 < g₂)
    (x : ℝ) :
    IsErrorFixedPoint g₀ g₁ g₂ x ↔ x = errorFixedPoint g₀ g₁ g₂ := by
  have h1 : 0 < 1 - g₁ := sub_pos.mpr hg₁
  have h1_ne : 1 - g₁ ≠ 0 := ne_of_gt h1
  have hε : 0 < g₂ / (1 - g₁) := div_pos hg₂ h1
  have hstep :
      IsErrorFixedPoint g₀ g₁ g₂ x ↔
        -g₀ / (1 - g₁) ∈ ({x + (g₂ / (1 - g₁)) * s | s ∈ setSignum x} : Set ℝ) := by
    rw [isErrorFixedPoint_iff_step, errorInclusionStep_iff]
    simp only [Set.mem_ofPred_eq]
    refine exists_congr (fun s ↦ and_congr_right (fun _ ↦ ?_))
    have hmul_eq : x + g₂ / (1 - g₁) * s = (x * (1 - g₁) + g₂ * s) / (1 - g₁) := by
      field_simp [h1_ne]
    rw [hmul_eq, div_eq_div_iff h1_ne h1_ne]
    constructor <;> intro h <;> nlinarith
  rw [hstep, mem_id_add_smul_setSignum_iff hε]
  have hy_neg : -g₀ / (1 - g₁) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hg₀) h1
  have hy_not_pos : ¬(0 < -g₀ / (1 - g₁)) := not_lt.mpr (le_of_lt hy_neg)
  have habs : |-g₀ / (1 - g₁)| = g₀ / (1 - g₁) := by
    rw [abs_of_neg hy_neg]; ring
  have hres :
      signumResolvent (g₂ / (1 - g₁)) (-g₀ / (1 - g₁)) = errorFixedPoint g₀ g₁ g₂ := by
    rw [signumResolvent_def, errorFixedPoint_apply]
    simp only [hy_not_pos, hy_neg, ↓reduceIte, habs]
    rcases le_or_gt g₀ g₂ with hle | hgt
    · rw [min_eq_left (div_le_div_of_nonneg_right hle (le_of_lt h1)),
        min_eq_left (div_nonneg (by linarith) (le_of_lt h1))]
      ring
    · rw [min_eq_right (div_le_div_of_nonneg_right (le_of_lt hgt) (le_of_lt h1)),
        min_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1))]
      ring
  rw [hres]

/-- For $g_0 > 0$, $g_1 < 1$, and $g_2 > 0$, the error difference inclusion has a unique
fixed point, namely $\tilde{\beta}_{\mathrm{fix}} = \min\{0, (g_2 - g_0)/(1 - g_1)\} \le 0$. -/
theorem errorFixedPoint_unique {g₀ g₁ g₂ : ℝ} (hg₀ : 0 < g₀) (hg₁_lt : g₁ < 1)
    (hg₂ : 0 < g₂) :
    ∃! x : ℝ, IsErrorFixedPoint g₀ g₁ g₂ x := by
  refine ⟨errorFixedPoint g₀ g₁ g₂, (isErrorFixedPoint_iff hg₀ hg₁_lt hg₂ _).mpr rfl, ?_⟩
  intro x hx
  exact (isErrorFixedPoint_iff hg₀ hg₁_lt hg₂ x).mp hx

/-! ### Asymptotic stability for $g_0 > g_2 > 0$ and boundary behavior at $g_0 = g_2$ -/

/-- On the negative half-line $\mathbb{R}_- = (-\infty, 0)$, the error difference inclusion is
single-valued and given by
$\tilde{\beta}_{k+1} = g_1 (\tilde{\beta}_k - \tilde{\beta}_{\mathrm{fix}}) +
\tilde{\beta}_{\mathrm{fix}}$ with $\tilde{\beta}_{\mathrm{fix}} = -(g_0 - g_2)/(1 - g_1)$. -/
theorem errorInclusionStep_of_neg {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ} (hneg : β_tilde_k < 0)
    (hg₁ : g₁ ≠ 1) :
    ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next ↔
      β_tilde_next =
        g₁ * (β_tilde_k - (-(g₀ - g₂) / (1 - g₁))) + (-(g₀ - g₂) / (1 - g₁)) := by
  have h1 : 1 - g₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hg₁)
  rw [errorInclusionStep_iff, setSignum_of_lt_zero hneg]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor <;> (intro h; rw [h]; field_simp [h1]; ring)

/-- On $\mathbb{R}_- = (-\infty, 0)$, the Lyapunov function
$V(\tilde{\beta}) = |\tilde{\beta} - \tilde{\beta}_{\mathrm{fix}}|$ satisfies
$\Delta V_k = (g_1 - 1) |\tilde{\beta}_k - \tilde{\beta}_{\mathrm{fix}}|$ for $g_1 \in (0, 1)$. -/
theorem errorInclusionStep_lyapunov_diff_of_neg {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1) (hneg : β_tilde_k < 0)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    let β_fix := -(g₀ - g₂) / (1 - g₁)
    |β_tilde_next - β_fix| - |β_tilde_k - β_fix| = (g₁ - 1) * |β_tilde_k - β_fix| := by
  intro β_fix
  have hnext := (errorInclusionStep_of_neg hneg (ne_of_lt hg₁_lt)).mp hstep
  have hdiff : β_tilde_next - β_fix = g₁ * (β_tilde_k - β_fix) := by
    dsimp [β_fix]; linarith
  rw [hdiff, abs_mul, abs_of_pos hg₁_pos]
  ring

/-- Positive invariance of $\mathbb{R}_- = (-\infty, 0)$ under the error difference inclusion for
$g_0 \ge g_2$ and $g_1 > 0$. -/
theorem errorInclusionStep_neg_invariant {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg : g₂ ≤ g₀) (hg₁_pos : 0 < g₁) (hneg : β_tilde_k < 0)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    β_tilde_next < 0 := by
  rw [errorInclusionStep_iff] at hstep
  rcases hstep with ⟨s, hs, rfl⟩
  rw [setSignum_of_lt_zero hneg, Set.mem_singleton_iff] at hs
  subst hs
  nlinarith

/-- Positive invariance of $(-\infty, \tilde{\beta}_{\mathrm{fix}})$ under the error difference
inclusion for $g_0 \ge g_2$ and $g_1 \in (0, 1)$. -/
theorem errorInclusionStep_lt_fixedPoint_invariant {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg : g₂ ≤ g₀) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (hlt : β_tilde_k < -(g₀ - g₂) / (1 - g₁))
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    β_tilde_next < -(g₀ - g₂) / (1 - g₁) := by
  have h1 : 0 < 1 - g₁ := sub_pos.mpr hg₁_lt
  have hfix_nonpos : -(g₀ - g₂) / (1 - g₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1)
  have hneg : β_tilde_k < 0 := lt_of_lt_of_le hlt hfix_nonpos
  have hnext := (errorInclusionStep_of_neg hneg (ne_of_lt hg₁_lt)).mp hstep
  have hmul : g₁ * (β_tilde_k - -(g₀ - g₂) / (1 - g₁)) < 0 :=
    mul_neg_of_pos_of_neg hg₁_pos (sub_neg.mpr hlt)
  linarith

/-- Positive invariance of $(2\tilde{\beta}_{\mathrm{fix}}, 0)$ under the error difference inclusion
for $g_0 \ge g_2$ and $g_1 \in (0, 1)$. -/
theorem errorInclusionStep_Ioo_two_fixedPoint_zero_invariant
    {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg : g₂ ≤ g₀) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (hmem : β_tilde_k ∈ Ioo (2 * (-(g₀ - g₂) / (1 - g₁))) 0)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    β_tilde_next ∈ Ioo (2 * (-(g₀ - g₂) / (1 - g₁))) 0 := by
  refine ⟨?_, errorInclusionStep_neg_invariant hg hg₁_pos hmem.2 hstep⟩
  have hnext := (errorInclusionStep_of_neg hmem.2 (ne_of_lt hg₁_lt)).mp hstep
  let β_fix := -(g₀ - g₂) / (1 - g₁)
  have habs_k : |β_tilde_k - β_fix| < -β_fix :=
    abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have habs_next : |β_tilde_next - β_fix| < -β_fix := by
    have hdiff : β_tilde_next - β_fix = g₁ * (β_tilde_k - β_fix) := by
      dsimp [β_fix] at *; linarith
    rw [hdiff, abs_mul, abs_of_pos hg₁_pos]
    calc
      g₁ * |β_tilde_k - β_fix| ≤ 1 * |β_tilde_k - β_fix| :=
        mul_le_mul_of_nonneg_right (le_of_lt hg₁_lt) (abs_nonneg _)
      _ = |β_tilde_k - β_fix| := one_mul _
      _ < -β_fix := habs_k
  linarith [(abs_lt.mp habs_next).1]

/-- Closed-form geometric decay on $\mathbb{R}_-$: if a trajectory satisfies $\tilde{\beta}_N < 0$
for $g_0 \ge g_2$ and $g_1 \in (0, 1)$, then for all $m \in \mathbb{N}$ we have
$\tilde{\beta}_{N+m} < 0$ and
$\tilde{\beta}_{N+m} - \tilde{\beta}_{\mathrm{fix}} =
g_1^m (\tilde{\beta}_N - \tilde{\beta}_{\mathrm{fix}})$. -/
lemma isErrorTrajectory_add_of_neg {g₀ g₁ g₂ : ℝ} {β_tilde : ℕ → ℝ}
    (hg : g₂ ≤ g₀) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (htraj : IsErrorTrajectory g₀ g₁ g₂ β_tilde) {N : ℕ} (hN : β_tilde N < 0) (m : ℕ) :
    β_tilde (N + m) < 0 ∧
      β_tilde (N + m) - (-(g₀ - g₂) / (1 - g₁)) =
        g₁ ^ m * (β_tilde N - (-(g₀ - g₂) / (1 - g₁))) := by
  induction m with
  | zero => simp [hN]
  | succ m ih =>
    rcases ih with ⟨hneg_m, hform_m⟩
    have hstep := htraj (N + m)
    have hneg_next := errorInclusionStep_neg_invariant hg hg₁_pos hneg_m hstep
    have hnext := (errorInclusionStep_of_neg hneg_m (ne_of_lt hg₁_lt)).mp hstep
    refine ⟨hneg_next, ?_⟩
    calc
      β_tilde (N + m + 1) - -(g₀ - g₂) / (1 - g₁) =
          g₁ * (β_tilde (N + m) - -(g₀ - g₂) / (1 - g₁)) := by linarith
      _ = g₁ * (g₁ ^ m * (β_tilde N - -(g₀ - g₂) / (1 - g₁))) := by rw [hform_m]
      _ = g₁ ^ (m + 1) * (β_tilde N - -(g₀ - g₂) / (1 - g₁)) := by rw [pow_succ']; ring

/-- Any non-negative state $\tilde{\beta}_k \ge 0$ decreases by at least $g_0 - g_2$ in a single
step when $g_2 > 0$ and $g_1 \in (0, 1)$. -/
lemma errorInclusionStep_le_sub_of_nonneg {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg₁_lt : g₁ < 1) (hg₂ : 0 < g₂) (hnonneg : 0 ≤ β_tilde_k)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    β_tilde_next ≤ β_tilde_k - (g₀ - g₂) := by
  rw [errorInclusionStep_iff] at hstep
  rcases hstep with ⟨s, hs, rfl⟩
  have habs := abs_le.mp (abs_le_one_of_mem_setSignum hs)
  nlinarith

/-- Global asymptotic stability of the fixed point
$\tilde{\beta}_{\mathrm{fix}} = -(g_0 - g_2)/(1 - g_1) = \mathrm{errorFixedPoint}(g_0, g_1, g_2)$
for $g_0 > g_2 > 0$ and $g_1 \in (0, 1)$:
1. Every trajectory enters $\mathbb{R}_- = (-\infty, 0)$ in finite time $N$ and satisfies
   $\tilde{\beta}_k - \tilde{\beta}_{\mathrm{fix}} =
   g_1^{k - N} (\tilde{\beta}_N - \tilde{\beta}_{\mathrm{fix}})$ for all $k \ge N$.
2. Every trajectory converges to $\tilde{\beta}_{\mathrm{fix}}$ as $k \to \infty$.
3. The fixed point $\tilde{\beta}_{\mathrm{fix}}$ is Lyapunov stable. -/
theorem errorFixedPoint_globallyAsymptoticallyStable_of_lt {g₀ g₁ g₂ : ℝ}
    (hg : g₂ < g₀) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1) (hg₂ : 0 < g₂) :
    (∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
      ∃ N : ℕ, ∀ k ≥ N,
        β_tilde k < 0 ∧
          β_tilde k - errorFixedPoint g₀ g₁ g₂ =
            g₁ ^ (k - N) * (β_tilde N - errorFixedPoint g₀ g₁ g₂)) ∧
    (∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
      Tendsto β_tilde atTop (nhds (errorFixedPoint g₀ g₁ g₂))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
      |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| < δ →
        ∀ k : ℕ, |β_tilde k - errorFixedPoint g₀ g₁ g₂| < ε) := by
  have hfix_eq : errorFixedPoint g₀ g₁ g₂ = -(g₀ - g₂) / (1 - g₁) :=
    errorFixedPoint_of_le (le_of_lt hg) hg₁_lt
  have hentry :
      ∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
        ∃ N : ℕ, ∀ k ≥ N,
          β_tilde k < 0 ∧
            β_tilde k - errorFixedPoint g₀ g₁ g₂ =
              g₁ ^ (k - N) * (β_tilde N - errorFixedPoint g₀ g₁ g₂) := by
    intro β_tilde htraj
    have hex : ∃ N : ℕ, β_tilde N < 0 := by
      by_contra hnot
      push Not at hnot
      have hdecay : ∀ n : ℕ, β_tilde n ≤ β_tilde 0 - (n : ℝ) * (g₀ - g₂) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep := errorInclusionStep_le_sub_of_nonneg hg₁_lt hg₂ (hnot n) (htraj n)
          push_cast; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (β_tilde 0 / (g₀ - g₂))
      have hlt : β_tilde 0 < (N : ℝ) * (g₀ - g₂) := (div_lt_iff₀ (sub_pos.mpr hg)).mp hN
      linarith [hdecay N, hnot N]
    rcases hex with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, hfix_eq]
    exact isErrorTrajectory_add_of_neg (le_of_lt hg) hg₁_pos hg₁_lt htraj hN m
  refine ⟨hentry, ?_, ?_⟩
  · intro β_tilde htraj
    rcases hentry β_tilde htraj with ⟨N, hN⟩
    have hshift :
        Tendsto (fun m : ℕ ↦ β_tilde (m + N)) atTop (nhds (errorFixedPoint g₀ g₁ g₂)) := by
      have hfun :
          (fun m : ℕ ↦ β_tilde (m + N)) =
            fun m : ℕ ↦
              g₁ ^ m * (β_tilde N - errorFixedPoint g₀ g₁ g₂) + errorFixedPoint g₀ g₁ g₂ := by
        ext m
        rw [Nat.add_comm m N]
        have hm := (hN (N + m) (Nat.le_add_right N m)).2
        rw [Nat.add_sub_cancel_left] at hm
        linarith
      rw [hfun]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg₁_pos) hg₁_lt
      have hmul := hpow.mul_const (β_tilde N - errorFixedPoint g₀ g₁ g₂)
      rw [zero_mul] at hmul
      simpa using hmul.add_const (errorFixedPoint g₀ g₁ g₂)
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  · intro ε hε
    have hfix_neg : errorFixedPoint g₀ g₁ g₂ < 0 :=
      hfix_eq ▸ div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hg₁_lt)
    refine ⟨min ε (-errorFixedPoint g₀ g₁ g₂), lt_min hε (neg_pos.mpr hfix_neg), ?_⟩
    intro β_tilde htraj h0 k
    have h0_neg : β_tilde 0 < 0 := by
      have hlt : β_tilde 0 - errorFixedPoint g₀ g₁ g₂ < -errorFixedPoint g₀ g₁ g₂ :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le h0 (min_le_right _ _))
      linarith
    have hk := isErrorTrajectory_add_of_neg (le_of_lt hg) hg₁_pos hg₁_lt htraj h0_neg k
    rw [zero_add, ← hfix_eq] at hk
    rw [hk.2, abs_mul, abs_of_pos (pow_pos hg₁_pos k)]
    have hpow_le : g₁ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hg₁_pos) (le_of_lt hg₁_lt)
    calc
      g₁ ^ k * |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| ≤
          1 * |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| :=
        mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      _ = |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| := one_mul _
      _ < min ε (-errorFixedPoint g₀ g₁ g₂) := h0
      _ ≤ ε := min_le_left _ _

/-- Evaluation of `coeffG0`, `coeffG1`, `coeffG2` at the concrete physical parameters
$c = \ln 2 > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 2 > 0$, and $\gamma = \sqrt{2} > 0$,
yielding $g_0 = 1$, $g_1 = 1/2$, and $g_2 = 1$. -/
lemma coeffs_at_boundary_example :
    0 < Real.log 2 ∧ 0 < Real.pi ∧ 0 < (2 : ℝ) ∧ 0 < Real.sqrt 2 ∧
      coeffG0 (Real.log 2) Real.pi 2 = 1 ∧
      coeffG1 (Real.log 2) Real.pi = 1 / 2 ∧
      coeffG2 (Real.log 2) Real.pi (Real.sqrt 2) = 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hg1 : coeffG1 (Real.log 2) Real.pi = 1 / 2 := by
    rw [coeffG1_apply, div_self (ne_of_gt Real.pi_pos), mul_one, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hg0 : coeffG0 (Real.log 2) Real.pi 2 = 1 := by
    rw [coeffG0_apply]
    change (1 - coeffG1 (Real.log 2) Real.pi) * 2 = 1
    rw [hg1]; norm_num
  have hg2 : coeffG2 (Real.log 2) Real.pi (Real.sqrt 2) = 1 := by
    rw [coeffG2_apply]
    have hnonneg : 0 ≤ Real.sqrt 2 * Real.exp (-Real.log 2 * (Real.pi / (2 * Real.pi))) :=
      mul_nonneg (le_of_lt hsqrt) (le_of_lt (Real.exp_pos _))
    have hsq :
        (Real.sqrt 2 * Real.exp (-Real.log 2 * (Real.pi / (2 * Real.pi)))) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-Real.log 2 * (Real.pi / (2 * Real.pi))) = -Real.log 2 := by
        push_cast
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ hnonneg zero_le_one).mp hsq
  exact ⟨hlog, Real.pi_pos, by norm_num, hsqrt, hg0, hg1, hg2⟩

/-- Concrete physical non-vacuity witness for global asymptotic stability in the strict regime
$g_0 > g_2 > 0$: for $c = \ln 2 > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 2 > 0$, and
$\gamma = \sqrt{2}/2 > 0$, we obtain $g_0 = 1$, $g_1 = 1/2$, $g_2 = 1/2$, steady-state error
$\tilde{\beta}_{\mathrm{fix}} = -1$, strictly positive steady-state burst width
$\beta^\star + \tilde{\beta}_{\mathrm{fix}} = 1 > 0$, and global asymptotic stability of
$\tilde{\beta}_{\mathrm{fix}}$. -/
theorem errorFixedPoint_gas_physical_witness :
    let c := Real.log 2
    let ω_star := Real.pi
    let β_star := (2 : ℝ)
    let γ := Real.sqrt 2 / 2
    let g₀ := coeffG0 c ω_star β_star
    let g₁ := coeffG1 c ω_star
    let g₂ := coeffG2 c ω_star γ
    0 < c ∧ 0 < ω_star ∧ 0 < β_star ∧ 0 < γ ∧
      g₀ = 1 ∧ g₁ = 1 / 2 ∧ g₂ = 1 / 2 ∧
      0 < g₂ ∧ g₂ < g₀ ∧ 0 < g₁ ∧ g₁ < 1 ∧
      errorFixedPoint g₀ g₁ g₂ = -1 ∧
      0 < β_star + errorFixedPoint g₀ g₁ g₂ ∧
      (∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
        Tendsto β_tilde atTop (nhds (errorFixedPoint g₀ g₁ g₂))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
        |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| < δ →
          ∀ k : ℕ, |β_tilde k - errorFixedPoint g₀ g₁ g₂| < ε) := by
  dsimp only
  rcases coeffs_at_boundary_example with ⟨hc, hω, hβ, hsqrt, hg0, hg1, hg2_one⟩
  have hγ : 0 < Real.sqrt 2 / 2 := div_pos hsqrt (by norm_num)
  have hg2 : coeffG2 (Real.log 2) Real.pi (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [coeffG2_apply] at hg2_one ⊢
    linarith
  have hgas :=
    errorFixedPoint_globallyAsymptoticallyStable_of_lt
      (g₀ := coeffG0 (Real.log 2) Real.pi 2) (g₁ := coeffG1 (Real.log 2) Real.pi)
      (g₂ := coeffG2 (Real.log 2) Real.pi (Real.sqrt 2 / 2))
      (by rw [hg0, hg2]; norm_num) (by rw [hg1]; norm_num)
      (by rw [hg1]; norm_num) (by rw [hg2]; norm_num)
  have hfix :
      errorFixedPoint (coeffG0 (Real.log 2) Real.pi 2) (coeffG1 (Real.log 2) Real.pi)
        (coeffG2 (Real.log 2) Real.pi (Real.sqrt 2 / 2)) = -1 := by
    rw [hg0, hg1, hg2, errorFixedPoint_apply]
    norm_num
  refine ⟨hc, hω, hβ, hγ, hg0, hg1, hg2, by rw [hg2]; norm_num, by rw [hg0, hg2]; norm_num,
    by rw [hg1]; norm_num, by rw [hg1]; norm_num, hfix, by rw [hfix]; norm_num, hgas.2.1,
    hgas.2.2⟩

/-- At the boundary $g_0 = g_2 > 0$ with $g_1 \in (0, 1)$, any trajectory starting in
$\mathbb{R}_- = (-\infty, 0)$ satisfies $\tilde{\beta}_k = g_1^k \tilde{\beta}_0 < 0$ for all $k$
and converges to $\tilde{\beta}_{\mathrm{fix}} = 0$. -/
theorem isErrorTrajectory_tendsto_zero_of_eq_of_neg {g₀ g₁ : ℝ} {β_tilde : ℕ → ℝ}
    (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (htraj : IsErrorTrajectory g₀ g₁ g₀ β_tilde) (h0 : β_tilde 0 < 0) :
    (∀ k : ℕ, β_tilde k < 0 ∧ β_tilde k = g₁ ^ k * β_tilde 0) ∧
      Tendsto β_tilde atTop (nhds 0) := by
  have hall : ∀ k : ℕ, β_tilde k < 0 ∧ β_tilde k = g₁ ^ k * β_tilde 0 := fun k ↦ by
    simpa using isErrorTrajectory_add_of_neg (le_refl g₀) hg₁_pos hg₁_lt htraj h0 k
  refine ⟨hall, ?_⟩
  have hfun : β_tilde = fun k : ℕ ↦ g₁ ^ k * β_tilde 0 := funext (fun k ↦ (hall k).2)
  rw [hfun]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg₁_pos) hg₁_lt
  simpa using hpow.mul_const (β_tilde 0)

/-- Global attractivity of $\tilde{\beta}_{\mathrm{fix}} = 0$ at the bifurcation boundary
$g_0 = g_2 > 0$ with $g_1 \in (0, 1)$: every trajectory `IsErrorTrajectory g₀ g₁ g₀ β_tilde`,
regardless of its initial condition $\tilde{\beta}_0 \in \mathbb{R}$, converges to $0$ as
$k \to \infty$. -/
theorem isErrorTrajectory_tendsto_zero_of_eq {g₀ g₁ : ℝ} {β_tilde : ℕ → ℝ}
    (hg₀ : 0 < g₀) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (htraj : IsErrorTrajectory g₀ g₁ g₀ β_tilde) :
    Tendsto β_tilde atTop (nhds 0) := by
  by_cases hex : ∃ N : ℕ, β_tilde N < 0
  · rcases hex with ⟨N, hN⟩
    have hshift : Tendsto (fun m : ℕ ↦ β_tilde (m + N)) atTop (nhds 0) := by
      have hfun : (fun m : ℕ ↦ β_tilde (m + N)) = fun m : ℕ ↦ g₁ ^ m * β_tilde N := by
        ext m
        rw [Nat.add_comm m N]
        have hm := (isErrorTrajectory_add_of_neg (le_refl g₀) hg₁_pos hg₁_lt htraj hN m).2
        simpa using hm
      rw [hfun]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg₁_pos) hg₁_lt
      simpa using hpow.mul_const (β_tilde N)
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  · push Not at hex
    have hle : ∀ k : ℕ, β_tilde k ≤ g₁ ^ k * β_tilde 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := htraj k
        rw [errorInclusionStep_iff] at hstep
        rcases hstep with ⟨s, hs, hEq⟩
        have hs_ge : -1 ≤ s := (abs_le.mp (abs_le_one_of_mem_setSignum hs)).1
        have hmul : g₁ * β_tilde k ≤ g₁ * (g₁ ^ k * β_tilde 0) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt hg₁_pos)
        rw [hEq, pow_succ']
        nlinarith
    have hpow : Tendsto (fun k : ℕ ↦ g₁ ^ k * β_tilde 0) atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg₁_pos) hg₁_lt
      simpa using h0.mul_const (β_tilde 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hex hle

/-- Counterexample to Lyapunov stability at the bifurcation boundary $g_0 = g_2 > 0$,
$g_1 \in (0, 1)$ (instantiated by the physical parameters $c = \ln 2 > 0$, $\omega^\star = \pi > 0$,
$\beta^\star = 2 > 0$, $\gamma = \sqrt{2} > 0$, where $g_0 = g_2 = 1$, $g_1 = 1/2$, and
$\tilde{\beta}_{\mathrm{fix}} = 0$):
1. **Failure of Lyapunov stability at $\tilde{\beta}_{\mathrm{fix}} = 0$**: for
   $\varepsilon = 1 > 0$ and every $\delta > 0$, there exists a trajectory starting at
   $0 < \tilde{\beta}_0 < \delta$ with $|\tilde{\beta}_1 - \tilde{\beta}_{\mathrm{fix}}| \ge 1$.
2. **Failure of invariance of $\{\tilde{\beta}_{\mathrm{fix}}\} = \{0\}$**: there exists a valid
   trajectory starting at $\tilde{\beta}_0 = \tilde{\beta}_{\mathrm{fix}} = 0$ that jumps to
   $\tilde{\beta}_1 = -2$ at step $1$.

(By `isErrorTrajectory_tendsto_zero_of_eq`, global attractivity of $0$ still holds for every
trajectory at $g_0 = g_2 > 0$, so the obstruction to global asymptotic stability at the boundary
is specifically the loss of Lyapunov stability and forward invariance of $\{0\}$.) -/
theorem prop5_boundary_not_lyapunovStable :
    let c := Real.log 2
    let ω_star := Real.pi
    let β_star := (2 : ℝ)
    let γ := Real.sqrt 2
    let g₀ := coeffG0 c ω_star β_star
    let g₁ := coeffG1 c ω_star
    let g₂ := coeffG2 c ω_star γ
    0 < c ∧ 0 < ω_star ∧ 0 < β_star ∧ 0 < γ ∧
      g₀ = g₂ ∧ 0 < g₂ ∧ 0 < g₁ ∧ g₁ < 1 ∧
      errorFixedPoint g₀ g₁ g₂ = 0 ∧
      (∀ δ > 0, ∃ β_tilde : ℕ → ℝ,
        IsErrorTrajectory g₀ g₁ g₂ β_tilde ∧
          |β_tilde 0 - errorFixedPoint g₀ g₁ g₂| < δ ∧
          1 ≤ |β_tilde 1 - errorFixedPoint g₀ g₁ g₂|) ∧
      (∃ β_tilde : ℕ → ℝ,
        IsErrorTrajectory g₀ g₁ g₂ β_tilde ∧
          β_tilde 0 = errorFixedPoint g₀ g₁ g₂ ∧
          β_tilde 1 = -2) := by
  dsimp only
  rcases coeffs_at_boundary_example with ⟨hc, hω, hβ, hγ, hg0, hg1, hg2⟩
  rw [hg0, hg1, hg2]
  have hfix : errorFixedPoint 1 (1 / 2) 1 = 0 := by
    rw [errorFixedPoint_apply]; norm_num
  refine ⟨hc, hω, hβ, hγ, rfl, by norm_num, by norm_num, by norm_num, hfix, ?_, ?_⟩
  · intro δ hδ
    let x₀ := min (δ / 2) 1
    have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by norm_num)
    have hx₀_lt : x₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx₀_le : x₀ ≤ 1 := min_le_right _ _
    let β_tilde : ℕ → ℝ := fun k ↦
      match k with
      | 0 => x₀
      | k + 1 => (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * x₀ - 2)
    refine ⟨β_tilde, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        refine ⟨1, ?_, by dsimp [β_tilde]; ring⟩
        dsimp [β_tilde]; rw [setSignum_of_gt_zero hx₀_pos]; rfl
      | succ k =>
        have hneg : β_tilde (k + 1) < 0 := by
          dsimp [β_tilde]
          exact mul_neg_of_pos_of_neg (pow_pos (by norm_num) k) (by linarith)
        refine ⟨-1, ?_, by dsimp [β_tilde]; ring⟩
        rw [setSignum_of_lt_zero hneg]; rfl
    · rw [hfix]
      dsimp [β_tilde]
      rw [sub_zero, abs_of_pos hx₀_pos]
      exact hx₀_lt
    · rw [hfix]
      dsimp [β_tilde]
      rw [sub_zero, pow_zero, one_mul, abs_of_neg (by linarith)]
      linarith
  · let β_tilde : ℕ → ℝ := fun k ↦
      match k with
      | 0 => 0
      | k + 1 => (1 / 2 : ℝ) ^ k * (-2)
    refine ⟨β_tilde, ?_, hfix.symm, by dsimp [β_tilde]; ring⟩
    intro k
    cases k with
    | zero =>
      refine ⟨1, ?_, by dsimp [β_tilde]; ring⟩
      dsimp [β_tilde]; rw [setSignum_zero]; exact ⟨by norm_num, by norm_num⟩
    | succ k =>
      have hneg : β_tilde (k + 1) < 0 := by
        dsimp [β_tilde]
        have hpow : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
        linarith
      refine ⟨-1, ?_, by dsimp [β_tilde]; ring⟩
      rw [setSignum_of_lt_zero hneg]; rfl

/-! ### Ultimate bound for $g_2 > g_0 > 0$, periodic counterexample, sharpness, and bifurcation -/

/-- One-step Lyapunov decrease outside $[-(g_0+g_2)/(1+g_1), (g_0+g_2)/(1+g_1)]$: for
$g_2 > g_0 > 0$ and $g_1 \in (0, 1)$, whenever $|\tilde{\beta}_k| > (g_0 + g_2)/(1 + g_1)$ and
$(\tilde{\beta}_k, \tilde{\beta}_{k+1})$ satisfies `ErrorInclusionStep g₀ g₁ g₂`, we have
$|\tilde{\beta}_{k+1}| < |\tilde{\beta}_k|$. -/
theorem prop6_lyapunov_decrease {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg₀ : 0 < g₀) (hg : g₀ < g₂) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (hout : (g₀ + g₂) / (1 + g₁) < |β_tilde_k|)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    |β_tilde_next| < |β_tilde_k| := by
  have h1g1 : 0 < 1 + g₁ := by linarith
  rw [errorInclusionStep_iff] at hstep
  rcases lt_trichotomy β_tilde_k 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at hout ⊢
    have hmul : g₀ + g₂ < -β_tilde_k * (1 + g₁) := (div_lt_iff₀ h1g1).mp hout
    rcases hstep with ⟨s, hs, rfl⟩
    rw [setSignum_of_lt_zero hneg, Set.mem_singleton_iff] at hs; subst hs
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_zero] at hout
    linarith [div_pos (by linarith : 0 < g₀ + g₂) h1g1]
  · rw [abs_of_pos hpos] at hout ⊢
    have hmul : g₀ + g₂ < β_tilde_k * (1 + g₁) := (div_lt_iff₀ h1g1).mp hout
    rcases hstep with ⟨s, hs, rfl⟩
    rw [setSignum_of_gt_zero hpos, Set.mem_singleton_iff] at hs; subst hs
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Positive invariance of the asymmetric compact interval $[-(g_0 + g_2), g_2 - g_0]$ under
`ErrorInclusionStep g₀ g₁ g₂` for $g_2 > g_0 > 0$ and $g_1 \in (0, 1)$. -/
theorem errorInclusionStep_Icc_invariant {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg₀ : 0 < g₀) (hg : g₀ < g₂) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (hmem : β_tilde_k ∈ Icc (-(g₀ + g₂)) (g₂ - g₀))
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    β_tilde_next ∈ Icc (-(g₀ + g₂)) (g₂ - g₀) := by
  rcases hmem with ⟨hlo, hhi⟩
  rw [errorInclusionStep_iff] at hstep
  rcases hstep with ⟨s, hs, rfl⟩
  rcases lt_trichotomy β_tilde_k 0 with hneg | rfl | hpos
  · rw [setSignum_of_lt_zero hneg, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by nlinarith, by nlinarith⟩
  · have habs := abs_le.mp (abs_le_one_of_mem_setSignum hs)
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [setSignum_of_gt_zero hpos, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by nlinarith, by nlinarith⟩

/-- Universal one-step amplitude bound for $g_2 > g_0 > 0$ and $g_1 \in (0, 1)$: every step of
`ErrorInclusionStep g₀ g₁ g₂` satisfies
$|\tilde{\beta}_{k+1}| \le \max\{g_0 + g_2, g_1 |\tilde{\beta}_k|\}$. -/
lemma errorInclusionStep_abs_le_max {g₀ g₁ g₂ β_tilde_k β_tilde_next : ℝ}
    (hg₀ : 0 < g₀) (hg : g₀ < g₂) (hg₁_pos : 0 < g₁)
    (hstep : ErrorInclusionStep g₀ g₁ g₂ β_tilde_k β_tilde_next) :
    |β_tilde_next| ≤ max (g₀ + g₂) (g₁ * |β_tilde_k|) := by
  rw [errorInclusionStep_iff] at hstep
  rcases hstep with ⟨s, hs, rfl⟩
  rcases lt_trichotomy β_tilde_k 0 with hneg | rfl | hpos
  · rw [setSignum_of_lt_zero hneg, Set.mem_singleton_iff] at hs; subst hs
    rw [abs_of_neg hneg]
    have h1 := le_max_left (g₀ + g₂) (g₁ * -β_tilde_k)
    have h2 := le_max_right (g₀ + g₂) (g₁ * -β_tilde_k)
    have h3 : g₁ * β_tilde_k < 0 := mul_neg_of_pos_of_neg hg₁_pos hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have habs := abs_le.mp (abs_le_one_of_mem_setSignum hs)
    exact le_trans (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (le_max_left _ _)
  · rw [setSignum_of_gt_zero hpos, Set.mem_singleton_iff] at hs; subst hs
    rw [abs_of_pos hpos]
    have h1 := le_max_left (g₀ + g₂) (g₁ * β_tilde_k)
    have h2 := le_max_right (g₀ + g₂) (g₁ * β_tilde_k)
    have h3 : 0 < g₁ * β_tilde_k := mul_pos hg₁_pos hpos
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global trajectory bound for $g_2 > g_0 > 0$ and $g_1 \in (0, 1)$: every trajectory satisfies
$|\tilde{\beta}_k| \le \max\{g_0 + g_2, g_1^k |\tilde{\beta}_0|\}$ for all $k \in \mathbb{N}$. -/
lemma isErrorTrajectory_abs_le_max {g₀ g₁ g₂ : ℝ} {β_tilde : ℕ → ℝ}
    (hg₀ : 0 < g₀) (hg : g₀ < g₂) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1)
    (htraj : IsErrorTrajectory g₀ g₁ g₂ β_tilde) (k : ℕ) :
    |β_tilde k| ≤ max (g₀ + g₂) (g₁ ^ k * |β_tilde 0|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      |β_tilde (k + 1)| ≤ max (g₀ + g₂) (g₁ * |β_tilde k|) :=
        errorInclusionStep_abs_le_max hg₀ hg hg₁_pos (htraj k)
      _ ≤ max (g₀ + g₂) (g₁ * max (g₀ + g₂) (g₁ ^ k * |β_tilde 0|)) :=
        max_le_max_left _ (mul_le_mul_of_nonneg_left ih (le_of_lt hg₁_pos))
      _ = max (g₀ + g₂) (max (g₁ * (g₀ + g₂)) (g₁ ^ (k + 1) * |β_tilde 0|)) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hg₁_pos), pow_succ', mul_assoc]
      _ = max (max (g₀ + g₂) (g₁ * (g₀ + g₂))) (g₁ ^ (k + 1) * |β_tilde 0|) :=
        (max_assoc _ _ _).symm
      _ = max (g₀ + g₂) (g₁ ^ (k + 1) * |β_tilde 0|) := by
        have hle : g₁ * (g₀ + g₂) ≤ g₀ + g₂ := by nlinarith
        rw [max_eq_left hle]

/-- Repaired ultimate bound for $g_2 > g_0 > 0$ and $g_1 \in (0, 1)$:
1. The compact interval $[-(g_0 + g_2), g_2 - g_0] \subseteq [-(g_0 + g_2), g_0 + g_2]$ is
   positively invariant under `ErrorInclusionStep g₀ g₁ g₂`.
2. Every trajectory `IsErrorTrajectory g₀ g₁ g₂ β_tilde` enters $[-(g_0 + g_2), g_0 + g_2]$ in
   finite time ($\forall^\infty k, |\tilde{\beta}_k| \le g_0 + g_2$), satisfies
   $\forall \varepsilon > 0, \forall^\infty k, |\tilde{\beta}_k| \le g_0 + g_2 + \varepsilon$, and
   satisfies the sharp ultimate bound $\limsup_{k \to \infty} |\tilde{\beta}_k| \le g_0 + g_2$. -/
theorem prop6_ultimate_bound_repaired {g₀ g₁ g₂ : ℝ}
    (hg₀ : 0 < g₀) (hg : g₀ < g₂) (hg₁_pos : 0 < g₁) (hg₁_lt : g₁ < 1) :
    (∀ x y : ℝ, x ∈ Icc (-(g₀ + g₂)) (g₂ - g₀) → ErrorInclusionStep g₀ g₁ g₂ x y →
      y ∈ Icc (-(g₀ + g₂)) (g₂ - g₀)) ∧
    (∀ β_tilde : ℕ → ℝ, IsErrorTrajectory g₀ g₁ g₂ β_tilde →
      (∀ᶠ k in atTop, |β_tilde k| ≤ g₀ + g₂) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, |β_tilde k| ≤ g₀ + g₂ + ε) ∧
      limsup (fun k ↦ |β_tilde k|) atTop ≤ g₀ + g₂) := by
  refine ⟨fun x y hx hstep ↦ errorInclusionStep_Icc_invariant hg₀ hg hg₁_pos hg₁_lt hx hstep, ?_⟩
  intro β_tilde htraj
  have hpow : Tendsto (fun k : ℕ ↦ g₁ ^ k * |β_tilde 0|) atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg₁_pos) hg₁_lt
    simpa using h0.mul_const (|β_tilde 0|)
  have hev_lt : ∀ᶠ k : ℕ in atTop, g₁ ^ k * |β_tilde 0| < g₀ + g₂ :=
    hpow.eventually (gt_mem_nhds (by linarith))
  have hev_le : ∀ᶠ k : ℕ in atTop, |β_tilde k| ≤ g₀ + g₂ := by
    filter_upwards [hev_lt] with k hk
    exact le_trans (isErrorTrajectory_abs_le_max hg₀ hg hg₁_pos hg₁_lt htraj k)
      (max_le (le_refl _) (le_of_lt hk))
  refine ⟨hev_le, fun ε hε ↦ hev_le.mono (fun k hk ↦ by linarith), ?_⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro a ha
    rcases ha.exists with ⟨k, hk⟩
    exact le_trans (abs_nonneg _) hk
  · exact hev_le

/-- The 3-periodic sequence $(4/37, -108/37, -44/37, 4/37, -108/37, -44/37, \dots)$ serving as a
physical counterexample to the ultimate bound $(g_0 + g_2)/(1 + g_1)$ for $g_0 = 1, g_1 = 3/4,
g_2 = 2$ (with $\beta^\star = 4$, giving strictly positive physical burst widths
$\beta_k = \beta^\star + \tilde{\beta}_k \in \{152/37, 40/37, 104/37\}$). -/
noncomputable def periodicCounterexampleSeq (k : ℕ) : ℝ :=
  if k % 3 = 0 then 4 / 37 else if k % 3 = 1 then -108 / 37 else -44 / 37

lemma periodicCounterexampleSeq_def (k : ℕ) :
    periodicCounterexampleSeq k =
      if k % 3 = 0 then 4 / 37 else if k % 3 = 1 then -108 / 37 else -44 / 37 := by
  rfl

private lemma abs_periodicCounterexampleSeq_le (k : ℕ) :
    |periodicCounterexampleSeq k| ≤ 108 / 37 := by
  rw [periodicCounterexampleSeq_def]
  split_ifs <;> norm_num

private lemma abs_periodicCounterexampleSeq_three_mul_add_one (m : ℕ) :
    |periodicCounterexampleSeq (3 * m + 1)| = 108 / 37 := by
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  rw [periodicCounterexampleSeq_def, hmod]
  norm_num

/-- Counterexample to the bound $\limsup_{k\to\infty} |\tilde{\beta}_k| \le (g_0 + g_2)/(1 + g_1)$:
for the physical parameters $c = \ln(4/3) > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 4 > 0$,
and $\gamma = 4/\sqrt{3} > 0$ (which yield $g_0 = 1, g_1 = 3/4, g_2 = 2$, satisfying
$g_2 > g_0 > 0$ and $g_1 \in (0, 1)$, with $(g_0 + g_2)/(1 + g_1) = 12/7$), the 3-periodic sequence
`periodicCounterexampleSeq` is a valid trajectory of `ErrorInclusionStep g₀ g₁ g₂` and of the
original burst-width inclusion `BetaFirstStep c ω_star γ β_star` with strictly positive physical
burst widths $\beta^\star + \tilde{\beta}_k > 0$, nonzero error $\tilde{\beta}_k \ne 0$ at every
step, and limit superior
$\limsup_{k\to\infty} |\tilde{\beta}_k| = 108/37 > 12/7 = (g_0 + g_2)/(1 + g_1)$. -/
theorem prop6_periodic_orbit_counterexample :
    let c := Real.log (4 / 3)
    let ω_star := Real.pi
    let β_star := (4 : ℝ)
    let γ := 4 / Real.sqrt 3
    let g₀ := coeffG0 c ω_star β_star
    let g₁ := coeffG1 c ω_star
    let g₂ := coeffG2 c ω_star γ
    0 < c ∧ 0 < ω_star ∧ 0 < β_star ∧ 0 < γ ∧
      g₀ = 1 ∧ g₁ = 3 / 4 ∧ g₂ = 2 ∧
      0 < g₀ ∧ g₀ < g₂ ∧ 0 < g₁ ∧ g₁ < 1 ∧
      IsErrorTrajectory g₀ g₁ g₂ periodicCounterexampleSeq ∧
      (∀ k : ℕ, BetaFirstStep c ω_star γ β_star
        (β_star + periodicCounterexampleSeq k) (β_star + periodicCounterexampleSeq (k + 1))) ∧
      (∀ k : ℕ, 0 < β_star + periodicCounterexampleSeq k) ∧
      (∀ k : ℕ, periodicCounterexampleSeq k ≠ 0) ∧
      (g₀ + g₂) / (1 + g₁) = 12 / 7 ∧
      (∀ m : ℕ, |periodicCounterexampleSeq (3 * m + 1)| = 108 / 37) ∧
      limsup (fun k ↦ |periodicCounterexampleSeq k|) atTop = 108 / 37 ∧
      (g₀ + g₂) / (1 + g₁) < limsup (fun k ↦ |periodicCounterexampleSeq k|) atTop := by
  dsimp only
  have hc : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hω : 0 < Real.pi := Real.pi_pos
  have hβ : 0 < (4 : ℝ) := by norm_num
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hγ : 0 < 4 / Real.sqrt 3 := div_pos (by norm_num) hsqrt3
  have hg1 : coeffG1 (Real.log (4 / 3)) Real.pi = 3 / 4 := by
    rw [coeffG1_apply, div_self (ne_of_gt Real.pi_pos), mul_one, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hg0 : coeffG0 (Real.log (4 / 3)) Real.pi 4 = 1 := by
    rw [coeffG0_apply]
    change (1 - coeffG1 (Real.log (4 / 3)) Real.pi) * 4 = 1
    rw [hg1]; norm_num
  have hg2 : coeffG2 (Real.log (4 / 3)) Real.pi (4 / Real.sqrt 3) = 2 := by
    rw [coeffG2_apply]
    have hnonneg :
        0 ≤ (4 / Real.sqrt 3) * Real.exp (-Real.log (4 / 3) * (Real.pi / (2 * Real.pi))) :=
      mul_nonneg (le_of_lt hγ) (le_of_lt (Real.exp_pos _))
    have hsq :
        ((4 / Real.sqrt 3) * Real.exp (-Real.log (4 / 3) * (Real.pi / (2 * Real.pi)))) ^ 2 =
          2 ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-Real.log (4 / 3) * (Real.pi / (2 * Real.pi))) = -Real.log (4 / 3) :=
        by
          push_cast
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp [hpi]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ hnonneg (by norm_num)).mp hsq
  have htraj_num : IsErrorTrajectory 1 (3 / 4) 2 periodicCounterexampleSeq := by
    intro k
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hnext : (k + 1) % 3 = 1 := by omega
      have hcur : periodicCounterexampleSeq k = 4 / 37 := by
        rw [periodicCounterexampleSeq_def, h0]; norm_num
      have hsucc : periodicCounterexampleSeq (k + 1) = -108 / 37 := by
        rw [periodicCounterexampleSeq_def, hnext]; norm_num
      rw [hcur, hsucc]
      refine ⟨1, ?_, by norm_num⟩
      rw [setSignum_of_gt_zero (by norm_num)]; rfl
    · have hnext : (k + 1) % 3 = 2 := by omega
      have hcur : periodicCounterexampleSeq k = -108 / 37 := by
        rw [periodicCounterexampleSeq_def, h1]; norm_num
      have hsucc : periodicCounterexampleSeq (k + 1) = -44 / 37 := by
        rw [periodicCounterexampleSeq_def, hnext]; norm_num
      rw [hcur, hsucc]
      refine ⟨-1, ?_, by norm_num⟩
      rw [setSignum_of_lt_zero (by norm_num)]; rfl
    · have hnext : (k + 1) % 3 = 0 := by omega
      have hcur : periodicCounterexampleSeq k = -44 / 37 := by
        rw [periodicCounterexampleSeq_def, h2]; norm_num
      have hsucc : periodicCounterexampleSeq (k + 1) = 4 / 37 := by
        rw [periodicCounterexampleSeq_def, hnext]; norm_num
      rw [hcur, hsucc]
      refine ⟨-1, ?_, by norm_num⟩
      rw [setSignum_of_lt_zero (by norm_num)]; rfl
  have htraj :
      IsErrorTrajectory (coeffG0 (Real.log (4 / 3)) Real.pi 4)
        (coeffG1 (Real.log (4 / 3)) Real.pi)
        (coeffG2 (Real.log (4 / 3)) Real.pi (4 / Real.sqrt 3))
        periodicCounterexampleSeq := by
    rwa [hg0, hg1, hg2]
  have hbeta_step :
      ∀ k : ℕ, BetaFirstStep (Real.log (4 / 3)) Real.pi (4 / Real.sqrt 3) 4
        (4 + periodicCounterexampleSeq k) (4 + periodicCounterexampleSeq (k + 1)) := by
    intro k
    rw [betaFirstStep_iff_errorInclusionStep, add_sub_cancel_left, add_sub_cancel_left]
    exact htraj k
  have hbeta_pos : ∀ k : ℕ, 0 < 4 + periodicCounterexampleSeq k := by
    intro k
    rw [periodicCounterexampleSeq_def]
    split_ifs <;> norm_num
  have hne_zero : ∀ k : ℕ, periodicCounterexampleSeq k ≠ 0 := by
    intro k
    rw [periodicCounterexampleSeq_def]
    split_ifs <;> norm_num
  have hlimsup : limsup (fun k ↦ |periodicCounterexampleSeq k|) atTop = 108 / 37 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        intro a ha
        rcases ha.exists with ⟨k, hk⟩
        exact le_trans (abs_nonneg _) hk
      · exact Filter.Eventually.of_forall abs_periodicCounterexampleSeq_le
    · apply le_csInf
      · exact ⟨108 / 37, Filter.Eventually.of_forall abs_periodicCounterexampleSeq_le⟩
      · intro a ha
        rw [Set.mem_ofPred_eq, Filter.eventually_map, eventually_atTop] at ha
        rcases ha with ⟨N, hN⟩
        have h3N := hN (3 * N + 1) (by omega)
        rw [abs_periodicCounterexampleSeq_three_mul_add_one N] at h3N
        exact h3N
  refine ⟨hc, hω, hβ, hγ, hg0, hg1, hg2, by rw [hg0]; norm_num, by rw [hg0, hg2]; norm_num,
    by rw [hg1]; norm_num, by rw [hg1]; norm_num, htraj, hbeta_step, hbeta_pos, hne_zero,
    by rw [hg0, hg1, hg2]; norm_num, abs_periodicCounterexampleSeq_three_mul_add_one, hlimsup, ?_⟩
  rw [hg0, hg1, hg2, hlimsup]
  norm_num

/-- The 2-periodic sequence $(0, -4, 0, -4, \dots)$ attaining the repaired ultimate bound
$g_0 + g_2 = 4$ for $g_0 = 1, g_1 = 1/2, g_2 = 3$. -/
noncomputable def sharpTwoPeriodicSeq (k : ℕ) : ℝ :=
  if k % 2 = 0 then 0 else -4

lemma sharpTwoPeriodicSeq_def (k : ℕ) :
    sharpTwoPeriodicSeq k = if k % 2 = 0 then 0 else -4 := by
  rfl

private lemma abs_sharpTwoPeriodicSeq_le (k : ℕ) :
    |sharpTwoPeriodicSeq k| ≤ 4 := by
  rw [sharpTwoPeriodicSeq_def]
  split_ifs <;> norm_num

private lemma abs_sharpTwoPeriodicSeq_two_mul_add_one (m : ℕ) :
    |sharpTwoPeriodicSeq (2 * m + 1)| = 4 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  rw [sharpTwoPeriodicSeq_def, hmod]
  norm_num

/-- Sharpness of the repaired ultimate bound $\limsup_{k\to\infty} |\tilde{\beta}_k| \le g_0 + g_2$:
for the physical parameters $c = \ln 2 > 0$, $\omega^\star = \pi > 0$, $\beta^\star = 2 > 0$, and
$\gamma = 3\sqrt{2} > 0$ (which yield $g_0 = 1, g_1 = 1/2, g_2 = 3$, satisfying $g_2 > g_0 > 0$ and
$g_1 \in (0, 1)$), the 2-periodic orbit $(0, -4, 0, -4, \dots)$ is a valid trajectory of
`ErrorInclusionStep g₀ g₁ g₂` whose limit superior equals $g_0 + g_2 = 4$. -/
theorem prop6_ultimate_bound_sharp :
    let c := Real.log 2
    let ω_star := Real.pi
    let β_star := (2 : ℝ)
    let γ := 3 * Real.sqrt 2
    let g₀ := coeffG0 c ω_star β_star
    let g₁ := coeffG1 c ω_star
    let g₂ := coeffG2 c ω_star γ
    0 < c ∧ 0 < ω_star ∧ 0 < β_star ∧ 0 < γ ∧
      g₀ = 1 ∧ g₁ = 1 / 2 ∧ g₂ = 3 ∧
      0 < g₀ ∧ g₀ < g₂ ∧ 0 < g₁ ∧ g₁ < 1 ∧
      IsErrorTrajectory g₀ g₁ g₂ sharpTwoPeriodicSeq ∧
      limsup (fun k ↦ |sharpTwoPeriodicSeq k|) atTop = g₀ + g₂ := by
  dsimp only
  rcases coeffs_at_boundary_example with ⟨hc, hω, hβ, hsqrt, hg0, hg1, hg2_one⟩
  have hγ : 0 < 3 * Real.sqrt 2 := by linarith
  have hg2 : coeffG2 (Real.log 2) Real.pi (3 * Real.sqrt 2) = 3 := by
    rw [coeffG2_apply] at hg2_one ⊢
    linarith
  have htraj_num : IsErrorTrajectory 1 (1 / 2) 3 sharpTwoPeriodicSeq := by
    intro k
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · have hnext : (k + 1) % 2 = 1 := by omega
      have hcur : sharpTwoPeriodicSeq k = 0 := by
        rw [sharpTwoPeriodicSeq_def, h0]; norm_num
      have hsucc : sharpTwoPeriodicSeq (k + 1) = -4 := by
        rw [sharpTwoPeriodicSeq_def, hnext]; norm_num
      rw [hcur, hsucc]
      refine ⟨1, ?_, by norm_num⟩
      rw [setSignum_zero]
      exact ⟨by norm_num, by norm_num⟩
    · have hnext : (k + 1) % 2 = 0 := by omega
      have hcur : sharpTwoPeriodicSeq k = -4 := by
        rw [sharpTwoPeriodicSeq_def, h1]; norm_num
      have hsucc : sharpTwoPeriodicSeq (k + 1) = 0 := by
        rw [sharpTwoPeriodicSeq_def, hnext]; norm_num
      rw [hcur, hsucc]
      refine ⟨-1, ?_, by norm_num⟩
      rw [setSignum_of_lt_zero (by norm_num)]; rfl
  have htraj :
      IsErrorTrajectory (coeffG0 (Real.log 2) Real.pi 2) (coeffG1 (Real.log 2) Real.pi)
        (coeffG2 (Real.log 2) Real.pi (3 * Real.sqrt 2)) sharpTwoPeriodicSeq := by
    rwa [hg0, hg1, hg2]
  have hlimsup : limsup (fun k ↦ |sharpTwoPeriodicSeq k|) atTop = 4 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        intro a ha
        rcases ha.exists with ⟨k, hk⟩
        exact le_trans (abs_nonneg _) hk
      · exact Filter.Eventually.of_forall abs_sharpTwoPeriodicSeq_le
    · apply le_csInf
      · exact ⟨4, Filter.Eventually.of_forall abs_sharpTwoPeriodicSeq_le⟩
      · intro a ha
        rw [Set.mem_ofPred_eq, Filter.eventually_map, eventually_atTop] at ha
        rcases ha with ⟨N, hN⟩
        have h2N := hN (2 * N + 1) (by omega)
        rw [abs_sharpTwoPeriodicSeq_two_mul_add_one N] at h2N
        exact h2N
  refine ⟨hc, hω, hβ, hγ, hg0, hg1, hg2, by rw [hg0]; norm_num, by rw [hg0, hg2]; norm_num,
    by rw [hg1]; norm_num, by rw [hg1]; norm_num, htraj, ?_⟩
  rw [hg0, hg2, hlimsup]
  norm_num

/-- The bifurcation adaptation gain
$\gamma^\star = (e^{c\pi/(2\omega^\star)} - e^{-c\pi/(2\omega^\star)}) \beta^\star$ separating the
stable-equilibrium regime ($g_2 < g_0$) from the oscillatory regime ($g_2 > g_0$). -/
noncomputable def gammaBifurcation (c ω_star β_star : ℝ) : ℝ :=
  (Real.exp (c * (Real.pi / (2 * ω_star))) - Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star

@[simp]
lemma gammaBifurcation_apply (c ω_star β_star : ℝ) :
    gammaBifurcation c ω_star β_star =
      (Real.exp (c * (Real.pi / (2 * ω_star))) -
        Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star := by
  rfl

/-- The bifurcation condition $g_2 = g_0$ holds if and only if
$\gamma = \gamma^\star = \mathrm{gammaBifurcation}(c, \omega^\star, \beta^\star)$. -/
theorem coeffG2_eq_coeffG0_iff (c ω_star β_star γ : ℝ) :
    coeffG2 c ω_star γ = coeffG0 c ω_star β_star ↔
      γ = gammaBifurcation c ω_star β_star := by
  rw [coeffG2_apply, coeffG0_apply, gammaBifurcation_apply]
  have hx2 :
      -c * (Real.pi / ω_star) =
        -c * (Real.pi / (2 * ω_star)) + -c * (Real.pi / (2 * ω_star)) := by ring
  have hexp_ne : Real.exp (-c * (Real.pi / (2 * ω_star))) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have hprod1 :
      Real.exp (c * (Real.pi / (2 * ω_star))) * Real.exp (-c * (Real.pi / (2 * ω_star))) = 1 := by
    rw [← Real.exp_add]
    have : c * (Real.pi / (2 * ω_star)) + -c * (Real.pi / (2 * ω_star)) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [hx2, Real.exp_add]
  have hrhs :
      (1 - Real.exp (-c * (Real.pi / (2 * ω_star))) *
          Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star =
        ((Real.exp (c * (Real.pi / (2 * ω_star))) -
          Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star) *
          Real.exp (-c * (Real.pi / (2 * ω_star))) := by
    calc
      (1 - Real.exp (-c * (Real.pi / (2 * ω_star))) *
          Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star =
          (Real.exp (c * (Real.pi / (2 * ω_star))) *
            Real.exp (-c * (Real.pi / (2 * ω_star))) -
            Real.exp (-c * (Real.pi / (2 * ω_star))) *
            Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star := by rw [hprod1]
      _ = ((Real.exp (c * (Real.pi / (2 * ω_star))) -
            Real.exp (-c * (Real.pi / (2 * ω_star)))) * β_star) *
            Real.exp (-c * (Real.pi / (2 * ω_star))) := by ring
  rw [hrhs, mul_left_inj' hexp_ne]

end Papers.arxiv_2506_10203
