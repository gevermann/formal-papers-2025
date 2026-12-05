module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08924.PerronEigenmatrices

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Asymptotic Stationary Quantum States and Exponential Convergence

Constructs the stationary families of random full-rank states $\{Z_t\}_{t \in \mathbb{R}}$ and
$\{Z'_s\}_{s \in \mathbb{R}}$, establishes almost-sure backward and forward eigenmatrix convergence
$R_{s,t} \to Z_t$ as $s \to -\infty$ and $L_{s,t} \to Z'_s$ as $t \to \infty$ with shift
stationarity, proves the uniform exponential convergence of projective dynamics to $Z_t$ and $Z'_s$
with ergodic constant collapse of the decay rate $\mu$, derives almost-sure and expectation limits,
and proves the forward/adjoint cocycle invariance of $Z_t$ and $Z'_s$.

## Main declarations

* `Papers.«arxiv-2509.08924».DynamicalPropagator.limitStateZ`,
  `DynamicalPropagator.limitStateZDual`: stationary full-rank asymptotic states $Z_t(\omega)$ and
  $Z'_s(\omega)$ in $\mathbb{S}_D^\circ$, measurable for every $t, s \in \mathbb{R}$.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.ae_tendsto_rightEigenstate_limitStateZ`,
  `ae_tendsto_leftEigenstate_limitStateZDual`,
  `ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff`,
  `ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff`,
  `ae_limitStateZ_shift`, `ae_limitStateZDual_shift`: convergence of eigenmatrices, uniform
  contraction error bounds, and shift stationarity.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.asymptoticRateMu`: invariant random decay rate
  $\mu(\omega) \in (0, 1)$, collapsing to a deterministic constant when the environment is ergodic.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.ae_dist_projectiveAction_limitStateZ_le`,
  `existence_of_stationary_limit_states`, `ae_tendsto_projectiveAction_limitStateZ`:
  exponential projective convergence to stationary limit states in concrete and existential forms,
  and almost-sure state-independent limits.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.tendsto_lintegral_iSup_dist_limitStateZ_zero`,
  `tendsto_lintegral_iSup_dist_limitStateZDual_zero`,
  `tendsto_integral_iSup_dist_limitStateZ_zero`,
  `tendsto_integral_iSup_dist_limitStateZ_zero_r0`,
  `ae_projectiveAction_limitStateZ`: upper Lebesgue and Bochner expectation convergence and cocycle
  invariance of $\{Z_t\}$ and $\{Z'_s\}$.

## Source correspondence

Corresponds to `Sections/1_intro.tex` and
`Sections/3_basic_results.tex`, Subsection 3.3:
* `\label{lemma:z_0}` (`\label{limit:lim_l}`, `\label{limit:lim_r}`, `3_basic_results.tex`,
  lines 267–294): `limitStateZ`, `limitStateZDual`, `ae_tendsto_rightEigenstate_limitStateZ`,
  `ae_tendsto_leftEigenstate_limitStateZDual`, `ae_limitStateZ_shift`, `ae_limitStateZDual_shift`.
* `\label{thm:existence_of_z_0}` (`\label{eq:existence_of_z_0}`, `\label{eq:existence_of_z_0'}`,
  `1_intro.tex`, lines 230–261; `3_basic_results.tex`, lines 297–323):
  `asymptoticRateMu`, `ae_dist_projectiveAction_limitStateZ_le`,
  `existence_of_stationary_limit_states`.
* `1_intro.tex` lines 268–288 (`\label{eq:convinexp}`):
  `ae_tendsto_projectiveAction_limitStateZ`,
  `tendsto_lintegral_iSup_dist_limitStateZ_zero`,
  `tendsto_lintegral_iSup_dist_limitStateZDual_zero`,
  `tendsto_integral_iSup_dist_limitStateZ_zero`,
  `tendsto_integral_iSup_dist_limitStateZ_zero_r0`.
* `\label{cor:cocycles}` (`3_basic_results.tex`, lines 329–354):
  `ae_projectiveAction_limitStateZ`.

-/

public section

open Filter Function MeasureTheory Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

section AsymptoticStates

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

/-! ### 1. Construction, measurability, and interiority of $Z_t$ and $Z'_s$ -/

private noncomputable def rawLimitStateZ (prop : DynamicalPropagator env D) (t : ℝ) (ω : Ω) :
    DensityMatrix D :=
  limUnder atTop (fun k : ℕ ↦ prop.rightEigenstate (t - ((k + 1 : ℕ) : ℝ)) t ω)

private noncomputable def rawLimitStateZDual (prop : DynamicalPropagator env D) (s : ℝ) (ω : Ω) :
    DensityMatrix D :=
  limUnder atTop (fun k : ℕ ↦ prop.leftEigenstate s (s + ((k + 1 : ℕ) : ℝ)) ω)

/-- Asymptotic stationary right quantum state $Z_t(\omega) \in \mathbb{S}_D^\circ$, defined as
$\lim_{k \to \infty} R_{t - k - 1, t}(\omega)$ when that limit lies in $\mathbb{S}_D^\circ$ and
$\frac{1}{D}\mathbb{I}_D$ otherwise. -/
noncomputable def DynamicalPropagator.limitStateZ (prop : DynamicalPropagator env D)
    (t : ℝ) (ω : Ω) : DensityMatrix D := by
  classical
  exact if IsInteriorState (rawLimitStateZ prop t ω) then rawLimitStateZ prop t ω
    else maximallyMixedState D

/-- Asymptotic stationary left quantum state $Z'_s(\omega) \in \mathbb{S}_D^\circ$, defined as
$\lim_{k \to \infty} L_{s, s + k + 1}(\omega)$ when that limit lies in $\mathbb{S}_D^\circ$ and
$\frac{1}{D}\mathbb{I}_D$ otherwise. -/
noncomputable def DynamicalPropagator.limitStateZDual (prop : DynamicalPropagator env D)
    (s : ℝ) (ω : Ω) : DensityMatrix D := by
  classical
  exact if IsInteriorState (rawLimitStateZDual prop s ω) then rawLimitStateZDual prop s ω
    else maximallyMixedState D

/-- Every $Z_t(\omega)$ belongs to the full-rank interior $\mathbb{S}_D^\circ$. -/
lemma DynamicalPropagator.isInteriorState_limitStateZ (prop : DynamicalPropagator env D)
    (t : ℝ) (ω : Ω) :
    IsInteriorState (prop.limitStateZ t ω) := by
  classical
  dsimp [DynamicalPropagator.limitStateZ]
  split_ifs with h
  · exact h
  · exact isInteriorState_maximallyMixedState D

/-- Every $Z'_s(\omega)$ belongs to the full-rank interior $\mathbb{S}_D^\circ$. -/
lemma DynamicalPropagator.isInteriorState_limitStateZDual (prop : DynamicalPropagator env D)
    (s : ℝ) (ω : Ω) :
    IsInteriorState (prop.limitStateZDual s ω) := by
  classical
  dsimp [DynamicalPropagator.limitStateZDual]
  split_ifs with h
  · exact h
  · exact isInteriorState_maximallyMixedState D

private lemma measurable_rawLimitStateZ (prop : DynamicalPropagator env D) (t : ℝ) :
    Measurable (rawLimitStateZ prop t) := by
  have : SecondCountableTopology (DensityMatrix D) :=
    UniformSpace.secondCountable_of_separable (DensityMatrix D)
  have hsm : StronglyMeasurable (rawLimitStateZ prop t) :=
    MeasureTheory.StronglyMeasurable.limUnder fun k : ℕ ↦
      (prop.measurable_rightEigenstate
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
          t - ((k + 1 : ℕ) : ℝ) ≤ t)).stronglyMeasurable
  exact hsm.measurable

private lemma measurable_rawLimitStateZDual (prop : DynamicalPropagator env D) (s : ℝ) :
    Measurable (rawLimitStateZDual prop s) := by
  have : SecondCountableTopology (DensityMatrix D) :=
    UniformSpace.secondCountable_of_separable (DensityMatrix D)
  have hsm : StronglyMeasurable (rawLimitStateZDual prop s) :=
    MeasureTheory.StronglyMeasurable.limUnder fun k : ℕ ↦
      (prop.measurable_leftEigenstate
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
          s ≤ s + ((k + 1 : ℕ) : ℝ))).stronglyMeasurable
  exact hsm.measurable

/-- Borel measurability of $\omega \mapsto Z_t(\omega)$ for every $t \in \mathbb{R}$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_limitStateZ (prop : DynamicalPropagator env D) (t : ℝ) :
    Measurable (prop.limitStateZ t) := by
  classical
  have hset : MeasurableSet {ω : Ω | IsInteriorState (rawLimitStateZ prop t ω)} :=
    (isOpen_interiorStates D).measurableSet.preimage (measurable_rawLimitStateZ prop t)
  exact Measurable.ite hset (measurable_rawLimitStateZ prop t) measurable_const

/-- Borel measurability of $\omega \mapsto Z'_s(\omega)$ for every $s \in \mathbb{R}$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_limitStateZDual (prop : DynamicalPropagator env D) (s : ℝ) :
    Measurable (prop.limitStateZDual s) := by
  classical
  have hset : MeasurableSet {ω : Ω | IsInteriorState (rawLimitStateZDual prop s ω)} :=
    (isOpen_interiorStates D).measurableSet.preimage (measurable_rawLimitStateZDual prop s)
  exact Measurable.ite hset (measurable_rawLimitStateZDual prop s) measurable_const

/-! ### 2. Lemma 3.6: convergence of eigenmatrices, contraction bounds, and stationarity -/

omit [NeZero D] in
private lemma bothCone_left {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone φ := ((mem_bothPosFaithfulCone_iff φ).mp h).1

omit [NeZero D] in
private lemma bothCone_right {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone (superOpAdjoint φ) := ((mem_bothPosFaithfulCone_iff φ).mp h).2

omit [NeZero D] in
private lemma dist_projectiveAction_comp_le {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) (ρ σ : DensityMatrix D) :
    dist (projectiveAction (φ.comp ψ) ρ) (projectiveAction φ σ) ≤ 2 * contractionCoeff φ := by
  rw [hφ.projectiveAction_comp hψ ρ]
  exact (dist_le_two_mul_projectiveDist _ _).trans
    (mul_le_mul_of_nonneg_left (projectiveDist_projectiveAction_le_contractionCoeff φ _ _)
      zero_le_two)

private lemma exists_tendsto_rightEigenstate_and_bounds_of_good
    (prop : DynamicalPropagator env D) {ω : Ω}
    (hcoc : ∀ ⦃r s t : ℝ⦄, r ≤ s → s ≤ t → (prop.φ s t ω).comp (prop.φ r s ω) = prop.φ r t ω)
    (hcone : ∀ ⦃s t : ℝ⦄, s ≤ t → prop.φ s t ω ∈ BothPosFaithfulCone D)
    (hev : ∀ t : ℝ, ∀ᶠ s : ℝ in atBot, contractionCoeff (prop.φ s t ω) < 1)
    (hcc_zero : ∀ t : ℝ, Tendsto (fun s : ℝ ↦ contractionCoeff (prop.φ s t ω)) atBot (𝓝 0))
    (t : ℝ) :
    Tendsto (fun s : ℝ ↦ prop.rightEigenstate s t ω) atBot (𝓝 (prop.limitStateZ t ω)) ∧
      IsInteriorState (rawLimitStateZ prop t ω) ∧
      (∀ ⦃s : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
          2 * contractionCoeff (prop.φ s t ω)) := by
  have hS_bound : ∀ ⦃r s : ℝ⦄, r ≤ s → s ≤ t → contractionCoeff (prop.φ s t ω) < 1 →
      ∀ ρ : DensityMatrix D,
        dist (projectiveAction (prop.φ r t ω) ρ) (prop.rightEigenstate s t ω) ≤
          2 * contractionCoeff (prop.φ s t ω) := by
    intro r s hrs hst hcs ρ
    rw [← hcoc hrs hst]
    have hcomp := dist_projectiveAction_comp_le (bothCone_left (hcone hst))
      (bothCone_left (hcone hrs)) ρ (prop.rightEigenstate s t ω)
    rwa [prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hst) hcs] at hcomp
  have hcauchy : CauchySeq (fun k : ℕ ↦ prop.rightEigenstate (t - ((k + 1 : ℕ) : ℝ)) t ω) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨S₀, hS₀⟩ := eventually_atBot.mp
      ((hev t).and ((hcc_zero t).eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))))
    refine ⟨Nat.ceil (t - S₀), fun k hk m hm ↦ ?_⟩
    have hts : ∀ n : ℕ, Nat.ceil (t - S₀) ≤ n → t - ((n + 1 : ℕ) : ℝ) ≤ S₀ := fun n hn ↦ by
      have h1 : t - S₀ ≤ (n : ℝ) := (Nat.le_ceil (t - S₀)).trans (by exact_mod_cast hn)
      push_cast; linarith
    have hk_le : t - ((k + 1 : ℕ) : ℝ) ≤ S₀ := hts k hk
    have hm_le : t - ((m + 1 : ℕ) : ℝ) ≤ S₀ := hts m hm
    rcases le_total k m with hkm | hmk
    · have hrm : t - ((m + 1 : ℕ) : ℝ) ≤ t - ((k + 1 : ℕ) : ℝ) := by
        have hkm' : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ m + 1)
        linarith
      have hkt : t - ((k + 1 : ℕ) : ℝ) ≤ t := by
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hmt : t - ((m + 1 : ℕ) : ℝ) ≤ t := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      obtain ⟨hc_k, hcc_k⟩ := hS₀ _ hk_le
      obtain ⟨hc_m, _⟩ := hS₀ _ hm_le
      rw [← prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hmt) hc_m,
        dist_comm]
      exact (hS_bound hrm hkt hc_k _).trans_lt (by linarith)
    · have hrk : t - ((k + 1 : ℕ) : ℝ) ≤ t - ((m + 1 : ℕ) : ℝ) := by
        have hmk' : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ k + 1)
        linarith
      have hkt : t - ((k + 1 : ℕ) : ℝ) ≤ t := by
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hmt : t - ((m + 1 : ℕ) : ℝ) ≤ t := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      obtain ⟨hc_k, _⟩ := hS₀ _ hk_le
      obtain ⟨hc_m, hcc_m⟩ := hS₀ _ hm_le
      rw [← prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hkt) hc_k]
      exact (hS_bound hrk hmt hc_m _).trans_lt (by linarith)
  obtain ⟨Z₀, hZ₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hraw_eq : rawLimitStateZ prop t ω = Z₀ := hZ₀.limUnder_eq
  have hZ₀_int : IsInteriorState Z₀ := by
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.mp (hev t)
    let s₁ : ℝ := min s₀ t
    have hs₁_t : s₁ ≤ t := min_le_right _ _
    have hs₁_s₀ : s₁ ≤ s₀ := min_le_left _ _
    have hcs₁ : contractionCoeff (prop.φ s₁ t ω) < 1 := hs₀ s₁ hs₁_s₀
    have hcone_s₁ := hcone hs₁_t
    have hsp₁ : IsStrictlyPositiveSuperOp (prop.φ s₁ t ω) :=
      (contractionCoeff_lt_one_iff_isStrictlyPositiveSuperOp
        (bothCone_left hcone_s₁) (bothCone_right hcone_s₁)).mp hcs₁
    let K : Set (DensityMatrix D) := projectiveAction (prop.φ s₁ t ω) '' Set.univ
    have hK_compact : IsCompact K :=
      isCompact_univ.image (bothCone_left hcone_s₁).continuous_projectiveAction
    have h_ev_mem : ∀ᶠ k : ℕ in atTop,
        prop.rightEigenstate (t - ((k + 1 : ℕ) : ℝ)) t ω ∈ K := by
      refine eventually_atTop.mpr ⟨Nat.ceil (t - s₁), fun k hk ↦ ?_⟩
      have hks₁ : t - ((k + 1 : ℕ) : ℝ) ≤ s₁ := by
        have h1 : t - s₁ ≤ (k : ℝ) := (Nat.le_ceil (t - s₁)).trans (by exact_mod_cast hk)
        push_cast; linarith
      have hkt : t - ((k + 1 : ℕ) : ℝ) ≤ t := hks₁.trans hs₁_t
      have hc_k : contractionCoeff (prop.φ (t - ((k + 1 : ℕ) : ℝ)) t ω) < 1 :=
        hs₀ _ (hks₁.trans hs₁_s₀)
      let σ : DensityMatrix D := projectiveAction (prop.φ (t - ((k + 1 : ℕ) : ℝ)) s₁ ω)
        (prop.rightEigenstate (t - ((k + 1 : ℕ) : ℝ)) t ω)
      refine ⟨σ, Set.mem_univ σ, ?_⟩
      dsimp [σ]
      rw [← (bothCone_left hcone_s₁).projectiveAction_comp (bothCone_left (hcone hks₁)),
        hcoc hks₁ hs₁_t]
      exact prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hkt) hc_k
    obtain ⟨σ, _, hZ₀_eq⟩ := hK_compact.isClosed.mem_of_frequently_of_tendsto
      h_ev_mem.frequently hZ₀
    rw [← hZ₀_eq]
    exact hsp₁.isInteriorState_projectiveAction σ
  have hraw_int : IsInteriorState (rawLimitStateZ prop t ω) := hraw_eq ▸ hZ₀_int
  have hZ_eq : prop.limitStateZ t ω = Z₀ := by
    classical
    dsimp [DynamicalPropagator.limitStateZ]
    rw [ite_eq_left hraw_int, hraw_eq]
  have hlim_all : Tendsto (fun s : ℝ ↦ prop.rightEigenstate s t ω) atBot
      (𝓝 (prop.limitStateZ t ω)) := by
    rw [hZ_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := eventually_atBot.mp
      ((hev t).and ((hcc_zero t).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4))))
    have hZ_close : ∀ᶠ k : ℕ in atTop,
        dist (prop.rightEigenstate (t - ((k + 1 : ℕ) : ℝ)) t ω) Z₀ < ε / 2 :=
      hZ₀.eventually (Metric.ball_mem_nhds Z₀ (half_pos hε))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hZ_close
    let K : ℕ := max K₀ (Nat.ceil (t - S₀))
    have hK_le : t - ((K + 1 : ℕ) : ℝ) ≤ S₀ := by
      have h1 : t - S₀ ≤ (K : ℝ) := (Nat.le_ceil (t - S₀)).trans
        (by exact_mod_cast le_max_right K₀ (Nat.ceil (t - S₀)))
      push_cast; linarith
    have hKt : t - ((K + 1 : ℕ) : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
    have hdist_K := hK₀ K (le_max_left K₀ _)
    filter_upwards [eventually_le_atBot (min S₀ (t - ((K + 1 : ℕ) : ℝ)))] with s hs
    have hs_S₀ : s ≤ S₀ := hs.trans (min_le_left _ _)
    have hs_K : s ≤ t - ((K + 1 : ℕ) : ℝ) := hs.trans (min_le_right _ _)
    have hst : s ≤ t := hs_K.trans hKt
    obtain ⟨hc_s, _⟩ := hS₀ s hs_S₀
    obtain ⟨hc_K, hcc_K⟩ := hS₀ _ hK_le
    have h1 : dist (prop.rightEigenstate s t ω)
        (prop.rightEigenstate (t - ((K + 1 : ℕ) : ℝ)) t ω) < ε / 2 := by
      rw [← prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hst) hc_s]
      exact (hS_bound hs_K hKt hc_K _).trans_lt (by linarith)
    exact (dist_triangle (prop.rightEigenstate s t ω)
      (prop.rightEigenstate (t - ((K + 1 : ℕ) : ℝ)) t ω) Z₀).trans_lt
      ((add_lt_add h1 hdist_K).trans_eq (add_halves ε))
  refine ⟨hlim_all, hraw_int, fun s hst ρ ↦ ?_⟩
  have hlim_dist : Tendsto (fun r : ℝ ↦ dist (projectiveAction (prop.φ s t ω) ρ)
      (prop.rightEigenstate r t ω)) atBot (𝓝 (dist (projectiveAction (prop.φ s t ω) ρ)
        (prop.limitStateZ t ω))) :=
    tendsto_const_nhds.dist hlim_all
  refine le_of_tendsto hlim_dist ?_
  filter_upwards [eventually_le_atBot s, hev t] with r hrs hcr
  have hrt : r ≤ t := hrs.trans hst
  have heq_r : projectiveAction (prop.φ r t ω) (prop.rightEigenstate r t ω) =
      prop.rightEigenstate r t ω :=
    prop.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one (hcone hrt) hcr
  have hp2 : dist (projectiveAction (prop.φ s t ω) ρ)
      (projectiveAction (prop.φ r t ω) (prop.rightEigenstate r t ω)) ≤
      2 * contractionCoeff (prop.φ s t ω) := by
    rw [← hcoc hrs hst, dist_comm]
    exact dist_projectiveAction_comp_le (bothCone_left (hcone hst)) (bothCone_left (hcone hrs))
      (prop.rightEigenstate r t ω) ρ
  rwa [heq_r] at hp2

private lemma exists_tendsto_leftEigenstate_and_bounds_of_good
    (prop : DynamicalPropagator env D) {ω : Ω}
    (hcoc : ∀ ⦃r s t : ℝ⦄, r ≤ s → s ≤ t → (prop.φ s t ω).comp (prop.φ r s ω) = prop.φ r t ω)
    (hcone : ∀ ⦃s t : ℝ⦄, s ≤ t → prop.φ s t ω ∈ BothPosFaithfulCone D)
    (hev : ∀ s : ℝ, ∀ᶠ t : ℝ in atTop, contractionCoeff (prop.φ s t ω) < 1)
    (hcc_zero : ∀ s : ℝ, Tendsto (fun t : ℝ ↦ contractionCoeff (prop.φ s t ω)) atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun t : ℝ ↦ prop.leftEigenstate s t ω) atTop (𝓝 (prop.limitStateZDual s ω)) ∧
      IsInteriorState (rawLimitStateZDual prop s ω) ∧
      (∀ ⦃t : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
          2 * contractionCoeff (prop.φ s t ω)) := by
  have hadj_coc : ∀ ⦃u v w : ℝ⦄, u ≤ v → v ≤ w →
      (superOpAdjoint (prop.φ u v ω)).comp (superOpAdjoint (prop.φ v w ω)) =
        superOpAdjoint (prop.φ u w ω) := by
    intro u v w huv hvw
    rw [← superOpAdjoint_comp, hcoc huv hvw]
  have hS_bound : ∀ ⦃t u : ℝ⦄, s ≤ t → t ≤ u → contractionCoeff (prop.φ s t ω) < 1 →
      ∀ ρ : DensityMatrix D,
        dist (projectiveAction (superOpAdjoint (prop.φ s u ω)) ρ) (prop.leftEigenstate s t ω) ≤
          2 * contractionCoeff (prop.φ s t ω) := by
    intro t u hst htu hct ρ
    rw [← hadj_coc hst htu]
    have hcomp := dist_projectiveAction_comp_le (bothCone_right (hcone hst))
      (bothCone_right (hcone htu)) ρ (prop.leftEigenstate s t ω)
    rw [prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hst) hct,
      ← contractionCoeff_eq_adjoint (bothCone_left (hcone hst)) (bothCone_right (hcone hst))]
      at hcomp
    exact hcomp
  have hcauchy : CauchySeq (fun k : ℕ ↦ prop.leftEigenstate s (s + ((k + 1 : ℕ) : ℝ)) ω) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hev s).and ((hcc_zero s).eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))))
    refine ⟨Nat.ceil (T₀ - s), fun k hk m hm ↦ ?_⟩
    have hst_ge : ∀ n : ℕ, Nat.ceil (T₀ - s) ≤ n → T₀ ≤ s + ((n + 1 : ℕ) : ℝ) := fun n hn ↦ by
      have h1 : T₀ - s ≤ (n : ℝ) := (Nat.le_ceil (T₀ - s)).trans (by exact_mod_cast hn)
      push_cast; linarith
    have hk_ge : T₀ ≤ s + ((k + 1 : ℕ) : ℝ) := hst_ge k hk
    have hm_ge : T₀ ≤ s + ((m + 1 : ℕ) : ℝ) := hst_ge m hm
    rcases le_total k m with hkm | hmk
    · have hkm_le : s + ((k + 1 : ℕ) : ℝ) ≤ s + ((m + 1 : ℕ) : ℝ) := by
        have hkm' : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ m + 1)
        linarith
      have hsk : s ≤ s + ((k + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hsm : s ≤ s + ((m + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      obtain ⟨hc_k, hcc_k⟩ := hT₀ _ hk_ge
      obtain ⟨hc_m, _⟩ := hT₀ _ hm_ge
      rw [← prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hsm) hc_m,
        dist_comm]
      exact (hS_bound hsk hkm_le hc_k _).trans_lt (by linarith)
    · have hmk_le : s + ((m + 1 : ℕ) : ℝ) ≤ s + ((k + 1 : ℕ) : ℝ) := by
        have hmk' : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ k + 1)
        linarith
      have hsk : s ≤ s + ((k + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hsm : s ≤ s + ((m + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      obtain ⟨hc_k, _⟩ := hT₀ _ hk_ge
      obtain ⟨hc_m, hcc_m⟩ := hT₀ _ hm_ge
      rw [← prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hsk) hc_k]
      exact (hS_bound hsm hmk_le hc_m _).trans_lt (by linarith)
  obtain ⟨Z₀', hZ₀'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hraw_eq : rawLimitStateZDual prop s ω = Z₀' := hZ₀'.limUnder_eq
  have hZ₀'_int : IsInteriorState Z₀' := by
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hev s)
    let t₁ : ℝ := max s t₀
    have hst₁ : s ≤ t₁ := le_max_left _ _
    have ht₀t₁ : t₀ ≤ t₁ := le_max_right _ _
    have hct₁ : contractionCoeff (prop.φ s t₁ ω) < 1 := ht₀ t₁ ht₀t₁
    have hcone_t₁ := hcone hst₁
    have hsp₁ : IsStrictlyPositiveSuperOp (superOpAdjoint (prop.φ s t₁ ω)) :=
      (isStrictlyPositiveSuperOp_adjoint_iff (prop.φ s t₁ ω)).mpr
        ((contractionCoeff_lt_one_iff_isStrictlyPositiveSuperOp
          (bothCone_left hcone_t₁) (bothCone_right hcone_t₁)).mp hct₁)
    let K : Set (DensityMatrix D) :=
      projectiveAction (superOpAdjoint (prop.φ s t₁ ω)) '' Set.univ
    have hK_compact : IsCompact K :=
      isCompact_univ.image (bothCone_right hcone_t₁).continuous_projectiveAction
    have h_ev_mem : ∀ᶠ k : ℕ in atTop,
        prop.leftEigenstate s (s + ((k + 1 : ℕ) : ℝ)) ω ∈ K := by
      refine eventually_atTop.mpr ⟨Nat.ceil (t₁ - s), fun k hk ↦ ?_⟩
      have ht₁k : t₁ ≤ s + ((k + 1 : ℕ) : ℝ) := by
        have h1 : t₁ - s ≤ (k : ℝ) := (Nat.le_ceil (t₁ - s)).trans (by exact_mod_cast hk)
        push_cast; linarith
      have hsk : s ≤ s + ((k + 1 : ℕ) : ℝ) := hst₁.trans ht₁k
      have hc_k : contractionCoeff (prop.φ s (s + ((k + 1 : ℕ) : ℝ)) ω) < 1 :=
        ht₀ _ (ht₀t₁.trans ht₁k)
      let σ : DensityMatrix D :=
        projectiveAction (superOpAdjoint (prop.φ t₁ (s + ((k + 1 : ℕ) : ℝ)) ω))
          (prop.leftEigenstate s (s + ((k + 1 : ℕ) : ℝ)) ω)
      refine ⟨σ, Set.mem_univ σ, ?_⟩
      dsimp [σ]
      rw [← (bothCone_right hcone_t₁).projectiveAction_comp (bothCone_right (hcone ht₁k)),
        hadj_coc hst₁ ht₁k]
      exact prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hsk) hc_k
    obtain ⟨σ, _, hZ₀'_eq⟩ := hK_compact.isClosed.mem_of_frequently_of_tendsto
      h_ev_mem.frequently hZ₀'
    rw [← hZ₀'_eq]
    exact hsp₁.isInteriorState_projectiveAction σ
  have hraw_int : IsInteriorState (rawLimitStateZDual prop s ω) := hraw_eq ▸ hZ₀'_int
  have hZ'_eq : prop.limitStateZDual s ω = Z₀' := by
    classical
    dsimp [DynamicalPropagator.limitStateZDual]
    rw [ite_eq_left hraw_int, hraw_eq]
  have hlim_all : Tendsto (fun t : ℝ ↦ prop.leftEigenstate s t ω) atTop
      (𝓝 (prop.limitStateZDual s ω)) := by
    rw [hZ'_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hev s).and ((hcc_zero s).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4))))
    have hZ_close : ∀ᶠ k : ℕ in atTop,
        dist (prop.leftEigenstate s (s + ((k + 1 : ℕ) : ℝ)) ω) Z₀' < ε / 2 :=
      hZ₀'.eventually (Metric.ball_mem_nhds Z₀' (half_pos hε))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hZ_close
    let K : ℕ := max K₀ (Nat.ceil (T₀ - s))
    have hK_ge : T₀ ≤ s + ((K + 1 : ℕ) : ℝ) := by
      have h1 : T₀ - s ≤ (K : ℝ) := (Nat.le_ceil (T₀ - s)).trans
        (by exact_mod_cast le_max_right K₀ (Nat.ceil (T₀ - s)))
      push_cast; linarith
    have hsK : s ≤ s + ((K + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
    have hdist_K := hK₀ K (le_max_left K₀ _)
    filter_upwards [eventually_ge_atTop (max T₀ (s + ((K + 1 : ℕ) : ℝ)))] with t ht
    have ht_T₀ : T₀ ≤ t := (le_max_left _ _).trans ht
    have ht_K : s + ((K + 1 : ℕ) : ℝ) ≤ t := (le_max_right _ _).trans ht
    have hst : s ≤ t := hsK.trans ht_K
    obtain ⟨hc_t, _⟩ := hT₀ t ht_T₀
    obtain ⟨hc_K, hcc_K⟩ := hT₀ _ hK_ge
    have h1 : dist (prop.leftEigenstate s t ω)
        (prop.leftEigenstate s (s + ((K + 1 : ℕ) : ℝ)) ω) < ε / 2 := by
      rw [← prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hst) hc_t]
      exact (hS_bound hsK ht_K hc_K _).trans_lt (by linarith)
    exact (dist_triangle (prop.leftEigenstate s t ω)
      (prop.leftEigenstate s (s + ((K + 1 : ℕ) : ℝ)) ω) Z₀').trans_lt
      ((add_lt_add h1 hdist_K).trans_eq (add_halves ε))
  refine ⟨hlim_all, hraw_int, fun t hst ρ ↦ ?_⟩
  have hlim_dist : Tendsto (fun u : ℝ ↦ dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
      (prop.leftEigenstate s u ω)) atTop
        (𝓝 (dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
          (prop.limitStateZDual s ω))) :=
    tendsto_const_nhds.dist hlim_all
  refine le_of_tendsto hlim_dist ?_
  filter_upwards [eventually_ge_atTop t, hev s] with u htu hcu
  have hsu : s ≤ u := hst.trans htu
  have heq_u : projectiveAction (superOpAdjoint (prop.φ s u ω)) (prop.leftEigenstate s u ω) =
      prop.leftEigenstate s u ω :=
    prop.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one (hcone hsu) hcu
  have hp2 : dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
      (projectiveAction (superOpAdjoint (prop.φ s u ω)) (prop.leftEigenstate s u ω)) ≤
      2 * contractionCoeff (prop.φ s t ω) := by
    rw [← hadj_coc hst htu, dist_comm]
    have hp := dist_projectiveAction_comp_le (bothCone_right (hcone hst))
      (bothCone_right (hcone htu)) (prop.leftEigenstate s u ω) ρ
    rwa [← contractionCoeff_eq_adjoint (bothCone_left (hcone hst)) (bothCone_right (hcone hst))]
      at hp
  rwa [heq_u] at hp2

omit [NeZero D] in
private lemma ae_good_contraction_limit_event (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ t : ℝ, ∀ᶠ s : ℝ in atBot, contractionCoeff (prop.φ s t ω) < 1) ∧
      (∀ t : ℝ, Tendsto (fun s : ℝ ↦ contractionCoeff (prop.φ s t ω)) atBot (𝓝 0)) ∧
      (∀ s : ℝ, ∀ᶠ t : ℝ in atTop, contractionCoeff (prop.φ s t ω) < 1) ∧
      (∀ s : ℝ, Tendsto (fun t : ℝ ↦ contractionCoeff (prop.φ s t ω)) atTop (𝓝 0)) := by
  have hlam0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam1 : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [muRate_lt_one_ae prop h1 h2 hlam0,
    prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2 hlam0 hlam1] with ω hμ_lt hdecay
  have hμ_pos : 0 < muRate prop (1 / 2) ω := muRate_pos prop hlam0.le hlam1 ω
  have hbound : ∀ r : ℝ, 0 ≤ r → ∀ s : ℝ, |s| ≤ r → ∀ t : ℝ,
      (thresholdT prop (1 / 2) r ω : ℝ) ≤ t →
      max (contractionCoeff (prop.φ s (s + t) ω)) (contractionCoeff (prop.φ (s - t) s ω)) ≤
        (muRate prop (1 / 2) ω) ^ (t - 2) := fun r hr s hs t ht ↦ by
    have hs_mem : s ∈ Set.Icc (-r) r := abs_le.mp hs
    have hbdd : BddAbove (Set.range fun u : ℝ ↦ ⨆ (_ : u ∈ Set.Icc (-r) r),
        max (contractionCoeff (prop.φ u (u + t) ω)) (contractionCoeff (prop.φ (u - t) u ω))) :=
      ⟨1, by
        rintro _ ⟨u, rfl⟩; dsimp only
        by_cases hu : u ∈ Set.Icc (-r) r
        · simp only [hu, ciSup_pos]
          exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
        · have : IsEmpty (u ∈ Set.Icc (-r) r) := ⟨hu⟩
          rw [Real.iSup_of_isEmpty]; exact zero_le_one⟩
    refine (le_trans ?_ (le_ciSup hbdd s)).trans (hdecay r hr t ht)
    simp only [hs_mem, ciSup_pos, le_rfl]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · filter_upwards [eventually_le_atBot (t - ((thresholdT prop (1 / 2) |t| ω : ℝ) + 1))] with s hs
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) |t| ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) |t| ω
    have hle : contractionCoeff (prop.φ s t ω) ≤ (muRate prop (1 / 2) ω) ^ (t - s - 2) := by
      simpa only [sub_sub_cancel] using (le_max_right _ _).trans
        (hbound |t| (abs_nonneg t) t (le_rfl) (t - s) (by linarith))
    exact hle.trans_lt (Real.rpow_lt_one hμ_pos.le hμ_lt (by linarith))
  · have hexp_lim : Tendsto (fun s : ℝ ↦ t - s - 2) atBot atTop :=
      tendsto_atTop_add_const_right atBot (-2 : ℝ)
        (tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop)
    have hlim : Tendsto (fun s : ℝ ↦ (muRate prop (1 / 2) ω) ^ (t - s - 2)) atBot (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ_lt).comp hexp_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ contractionCoeff_nonneg _) ?_ hlim
    filter_upwards [eventually_le_atBot (t - (thresholdT prop (1 / 2) |t| ω : ℝ))] with s hs
    simpa only [sub_sub_cancel] using (le_max_right _ _).trans
      (hbound |t| (abs_nonneg t) t (le_rfl) (t - s) (by linarith))
  · filter_upwards [eventually_ge_atTop (s + ((thresholdT prop (1 / 2) |s| ω : ℝ) + 1))] with t ht
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) |s| ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) |s| ω
    have hle : contractionCoeff (prop.φ s t ω) ≤ (muRate prop (1 / 2) ω) ^ (t - s - 2) := by
      simpa only [add_sub_cancel] using (le_max_left _ _).trans
        (hbound |s| (abs_nonneg s) s (le_rfl) (t - s) (by linarith))
    exact hle.trans_lt (Real.rpow_lt_one hμ_pos.le hμ_lt (by linarith))
  · have hexp_lim : Tendsto (fun t : ℝ ↦ t - s - 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-2 : ℝ)
        (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    have hlim : Tendsto (fun t : ℝ ↦ (muRate prop (1 / 2) ω) ^ (t - s - 2)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ_lt).comp hexp_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ contractionCoeff_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (s + (thresholdT prop (1 / 2) |s| ω : ℝ))] with t ht
    simpa only [add_sub_cancel] using (le_max_left _ _).trans
      (hbound |s| (abs_nonneg s) s (le_rfl) (t - s) (by linarith))

private lemma ae_joint_limitStateZ_properties (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ t : ℝ, Tendsto (fun s : ℝ ↦ prop.rightEigenstate s t ω) atBot
        (𝓝 (prop.limitStateZ t ω))) ∧
      (∀ s : ℝ, Tendsto (fun t : ℝ ↦ prop.leftEigenstate s t ω) atTop
        (𝓝 (prop.limitStateZDual s ω))) ∧
      (∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
          2 * contractionCoeff (prop.φ s t ω)) ∧
      (∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
          2 * contractionCoeff (prop.φ s t ω)) := by
  filter_upwards [prop.ae_valid, h1, ae_good_contraction_limit_event prop h1 h2] with
    ω ⟨_, hcoc, _⟩ hcone ⟨hev_bot, hcc_bot, hev_top, hcc_top⟩
  refine ⟨fun t ↦ (exists_tendsto_rightEigenstate_and_bounds_of_good prop hcoc hcone hev_bot
      hcc_bot t).1,
    fun s ↦ (exists_tendsto_leftEigenstate_and_bounds_of_good prop hcoc hcone hev_top
      hcc_top s).1,
    fun s t hst ρ ↦ (exists_tendsto_rightEigenstate_and_bounds_of_good prop hcoc hcone hev_bot
      hcc_bot t).2.2 hst ρ,
    fun s t hst ρ ↦ (exists_tendsto_leftEigenstate_and_bounds_of_good prop hcoc hcone hev_top
      hcc_top s).2.2 hst ρ⟩

/-- Almost-sure convergence $\lim_{s \to -\infty} R_{s,t}(\omega) = Z_t(\omega)$ simultaneously for
all $t \in \mathbb{R}$. -/
theorem DynamicalPropagator.ae_tendsto_rightEigenstate_limitStateZ
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ t : ℝ,
      Tendsto (fun s : ℝ ↦ prop.rightEigenstate s t ω) atBot (𝓝 (prop.limitStateZ t ω)) :=
  (ae_joint_limitStateZ_properties prop h1 h2).mono fun _ hω ↦ hω.1

/-- Almost-sure convergence $\lim_{t \to \infty} L_{s,t}(\omega) = Z'_s(\omega)$ simultaneously for
all $s \in \mathbb{R}$. -/
theorem DynamicalPropagator.ae_tendsto_leftEigenstate_limitStateZDual
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ s : ℝ,
      Tendsto (fun t : ℝ ↦ prop.leftEigenstate s t ω) atTop (𝓝 (prop.limitStateZDual s ω)) :=
  (ae_joint_limitStateZ_properties prop h1 h2).mono fun _ hω ↦ hω.2.1

/-- Uniform contraction bound $\|\varphi_{s,t}^\omega \cdot \rho - Z_t(\omega)\|_1 \le 2 \,
c(\varphi_{s,t}^\omega)$ simultaneously for all $s \le t$ and $\rho \in \mathbb{S}_D$, almost
surely. -/
theorem DynamicalPropagator.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
      dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
        2 * contractionCoeff (prop.φ s t ω) :=
  (ae_joint_limitStateZ_properties prop h1 h2).mono fun _ hω ↦ hω.2.2.1

/-- Uniform adjoint contraction bound $\|(\varphi_{s,t}^\omega)^\dagger \cdot \rho -
Z'_s(\omega)\|_1 \le 2 \, c(\varphi_{s,t}^\omega)$ simultaneously for all $s \le t$ and
$\rho \in \mathbb{S}_D$, almost surely. -/
theorem
    DynamicalPropagator.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ρ : DensityMatrix D,
      dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
        2 * contractionCoeff (prop.φ s t ω) :=
  (ae_joint_limitStateZ_properties prop h1 h2).mono fun _ hω ↦ hω.2.2.2

/-- Almost-sure shift stationarity $Z_{t + h}(\omega) = Z_t(\theta_h \omega)$ simultaneously for all
$t, h \in \mathbb{R}$. -/
theorem DynamicalPropagator.ae_limitStateZ_shift (prop : DynamicalPropagator env D) :
    ∀ᵐ ω ∂env.ℙ, ∀ t h : ℝ, prop.limitStateZ (t + h) ω = prop.limitStateZ t (env.θ h ω) := by
  filter_upwards [prop.ae_valid] with ω ⟨_, _, hcov⟩ t h
  have hraw : rawLimitStateZ prop (t + h) ω = rawLimitStateZ prop t (env.θ h ω) := by
    dsimp [rawLimitStateZ]
    congr 1; funext k
    have hsh := hcov h (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
      t - ((k + 1 : ℕ) : ℝ) ≤ t)
    have heq : t + h - ((k + 1 : ℕ) : ℝ) = (t - ((k + 1 : ℕ) : ℝ)) + h := by ring
    rw [prop.rightEigenstate_def, prop.rightEigenstate_def, heq, hsh]
  dsimp [DynamicalPropagator.limitStateZ]
  rw [hraw]

/-- Almost-sure shift stationarity $Z'_{s + h}(\omega) = Z'_s(\theta_h \omega)$ simultaneously for
all $s, h \in \mathbb{R}$. -/
theorem DynamicalPropagator.ae_limitStateZDual_shift (prop : DynamicalPropagator env D) :
    ∀ᵐ ω ∂env.ℙ, ∀ s h : ℝ,
      prop.limitStateZDual (s + h) ω = prop.limitStateZDual s (env.θ h ω) := by
  filter_upwards [prop.ae_valid] with ω ⟨_, _, hcov⟩ s h
  have hraw : rawLimitStateZDual prop (s + h) ω = rawLimitStateZDual prop s (env.θ h ω) := by
    dsimp [rawLimitStateZDual]
    congr 1; funext k
    have hsh := hcov h (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
      s ≤ s + ((k + 1 : ℕ) : ℝ))
    have heq : s + h + ((k + 1 : ℕ) : ℝ) = (s + ((k + 1 : ℕ) : ℝ)) + h := by ring
    rw [prop.leftEigenstate_def, prop.leftEigenstate_def, heq, hsh]
  dsimp [DynamicalPropagator.limitStateZDual]
  rw [hraw]

/-! ### 3. Theorem 1 and Corollary 2: exponential projective convergence and ergodic collapse -/

/-- Stationary $(0, 1)$-valued exponential convergence rate $\mu(\omega) = \mu_{1/2}(\omega) =
\frac{1}{2}(1 + \kappa(\omega))$ when $\mu_{1/2}(\omega) < 1$ and $\frac{1}{2}$ otherwise, so
$0 < \mu(\omega) < 1$ everywhere on $\Omega$. -/
noncomputable def DynamicalPropagator.asymptoticRateMu (prop : DynamicalPropagator env D)
    (ω : Ω) : ℝ := by
  classical
  exact if muRate prop (1 / 2) ω < 1 then muRate prop (1 / 2) ω else 1 / 2

omit [NeZero D] in
lemma DynamicalPropagator.asymptoticRateMu_pos (prop : DynamicalPropagator env D) (ω : Ω) :
    0 < prop.asymptoticRateMu ω := by
  classical
  dsimp [DynamicalPropagator.asymptoticRateMu]
  split_ifs
  · exact muRate_pos prop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ω
  · norm_num

omit [NeZero D] in
lemma DynamicalPropagator.asymptoticRateMu_lt_one (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.asymptoticRateMu ω < 1 := by
  classical
  dsimp [DynamicalPropagator.asymptoticRateMu]
  split_ifs with h
  · exact h
  · norm_num

omit [NeZero D] in
@[fun_prop]
lemma DynamicalPropagator.measurable_asymptoticRateMu (prop : DynamicalPropagator env D) :
    Measurable prop.asymptoticRateMu := by
  classical
  exact Measurable.ite (measurableSet_lt (measurable_muRate prop (1 / 2)) measurable_const)
    (measurable_muRate prop (1 / 2)) measurable_const

omit [NeZero D] in
lemma DynamicalPropagator.asymptoticRateMu_ae_eq_muRate (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2) :
    prop.asymptoticRateMu =ᵐ[env.ℙ] muRate prop (1 / 2) := by
  filter_upwards [muRate_lt_one_ae prop h1 h2 (by norm_num : (0 : ℝ) < 1 / 2)] with ω hlt
  classical
  dsimp [DynamicalPropagator.asymptoticRateMu]
  exact ite_eq_left hlt

omit [NeZero D] in
/-- Essential shift invariance $\mu \circ \theta_h = \mu$ $\mathbb{P}$-almost surely for all
$h \in \mathbb{R}$. -/
theorem DynamicalPropagator.isEssentiallyInvariantFun_asymptoticRateMu
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    IsEssentiallyInvariantFun env prop.asymptoticRateMu := by
  intro h
  have hκ := prop.isEssentiallyInvariantFun_contractionRate h1 h
  have hμ_inv : (fun ω ↦ muRate prop (1 / 2) (env.θ h ω)) =ᵐ[env.ℙ] muRate prop (1 / 2) :=
    hκ.mono fun ω hω ↦ by simp only [muRate_def, hω]
  have hae := prop.asymptoticRateMu_ae_eq_muRate h1 h2
  have hae_sh := (env.measurePreserving h).quasiMeasurePreserving.ae hae
  filter_upwards [hae, hae_sh, hμ_inv] with ω h1w h2w h3w
  rw [h2w, h3w, h1w]

omit [NeZero D] in
/-- On an ergodic stationary environment, $\mu$ equals a deterministic constant $\mu_0 \in (0, 1)$
almost surely. -/
theorem DynamicalPropagator.exists_const_asymptoticRateMu_of_isErgodic
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) (herg : env.IsErgodic) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ prop.asymptoticRateMu =ᵐ[env.ℙ] Function.const Ω μ₀ := by
  obtain ⟨μ₀, hμ₀⟩ := env.exists_const_ae_eq_of_isErgodic herg prop.measurable_asymptoticRateMu
    (prop.isEssentiallyInvariantFun_asymptoticRateMu h1 h2)
  obtain ⟨ω₀, rfl⟩ := hμ₀.exists
  exact ⟨prop.asymptoticRateMu ω₀, prop.asymptoticRateMu_pos ω₀,
    prop.asymptoticRateMu_lt_one ω₀, hμ₀⟩

/-- Uniform exponential convergence of projective propagator actions and their adjoints to $Z_t$ and
$Z'_s$ in terms of `limitStateZ`, `limitStateZDual`, `asymptoticRateMu`, and `thresholdT`. -/
theorem DynamicalPropagator.ae_dist_projectiveAction_limitStateZ_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 ≤ r →
      (∀ s t : ℝ, |t| ≤ r → s < -((thresholdT prop (1 / 2) r ω : ℝ) + r) →
        ∀ ρ : DensityMatrix D,
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            2 * (prop.asymptoticRateMu ω) ^ (-r - s - 2)) ∧
      (∀ s t : ℝ, |s| ≤ r → (thresholdT prop (1 / 2) r ω : ℝ) + r < t →
        ∀ ρ : DensityMatrix D,
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
            2 * (prop.asymptoticRateMu ω) ^ (t - r - 2)) := by
  have hlam0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam1 : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2,
    prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff h1 h2,
    prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2 hlam0 hlam1,
    prop.asymptoticRateMu_ae_eq_muRate h1 h2] with ω hbd_Z hbd_Z' hdecay hμ_eq r hr
  have hμ0 : 0 < prop.asymptoticRateMu ω := prop.asymptoticRateMu_pos ω
  have hμ1 : prop.asymptoticRateMu ω < 1 := prop.asymptoticRateMu_lt_one ω
  have hbdd : ∀ (t : ℝ), BddAbove (Set.range fun u : ℝ ↦ ⨆ (_ : u ∈ Set.Icc (-r) r),
      max (contractionCoeff (prop.φ u (u + t) ω)) (contractionCoeff (prop.φ (u - t) u ω))) :=
    fun t ↦ ⟨1, by
      rintro _ ⟨u, rfl⟩; dsimp only
      by_cases hu : u ∈ Set.Icc (-r) r
      · simp only [hu, ciSup_pos]
        exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
      · have : IsEmpty (u ∈ Set.Icc (-r) r) := ⟨hu⟩
        rw [Real.iSup_of_isEmpty]; exact zero_le_one⟩
  refine ⟨fun s t ht hs ρ ↦ ?_, fun s t hs ht ρ ↦ ?_⟩
  · have ht_mem : t ∈ Set.Icc (-r) r := abs_le.mp ht
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hts_ge : (thresholdT prop (1 / 2) r ω : ℝ) ≤ t - s := by linarith [ht_mem.1]
    have hst : s ≤ t := by linarith
    have hc_le : contractionCoeff (prop.φ s t ω) ≤ (prop.asymptoticRateMu ω) ^ (t - s - 2) := by
      have hsup1 : max (contractionCoeff (prop.φ t (t + (t - s)) ω))
          (contractionCoeff (prop.φ (t - (t - s)) t ω)) ≤
          ⨆ (_ : t ∈ Set.Icc (-r) r),
            max (contractionCoeff (prop.φ t (t + (t - s)) ω))
              (contractionCoeff (prop.φ (t - (t - s)) t ω)) := by
        simp only [ht_mem, ciSup_pos, le_rfl]
      have hsup := (hsup1.trans (le_ciSup (hbdd (t - s)) t)).trans (hdecay r hr (t - s) hts_ge)
      have hle := (le_max_right _ _).trans hsup
      simp only [sub_sub_cancel] at hle
      rwa [show prop.asymptoticRateMu ω = muRate prop (1 / 2) ω from hμ_eq]
    have hexp_le : -r - s - 2 ≤ t - s - 2 := by linarith [ht_mem.1]
    have hrpow : (prop.asymptoticRateMu ω) ^ (t - s - 2) ≤
        (prop.asymptoticRateMu ω) ^ (-r - s - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hexp_le
    exact (hbd_Z hst ρ).trans (mul_le_mul_of_nonneg_left (hc_le.trans hrpow) zero_le_two)
  · have hs_mem : s ∈ Set.Icc (-r) r := abs_le.mp hs
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hts_ge : (thresholdT prop (1 / 2) r ω : ℝ) ≤ t - s := by linarith [hs_mem.2]
    have hst : s ≤ t := by linarith
    have hc_le : contractionCoeff (prop.φ s t ω) ≤ (prop.asymptoticRateMu ω) ^ (t - s - 2) := by
      have hsup1 : max (contractionCoeff (prop.φ s (s + (t - s)) ω))
          (contractionCoeff (prop.φ (s - (t - s)) s ω)) ≤
          ⨆ (_ : s ∈ Set.Icc (-r) r),
            max (contractionCoeff (prop.φ s (s + (t - s)) ω))
              (contractionCoeff (prop.φ (s - (t - s)) s ω)) := by
        simp only [hs_mem, ciSup_pos, le_rfl]
      have hsup := (hsup1.trans (le_ciSup (hbdd (t - s)) s)).trans (hdecay r hr (t - s) hts_ge)
      have hle := (le_max_left _ _).trans hsup
      simp only [add_sub_cancel] at hle
      rwa [show prop.asymptoticRateMu ω = muRate prop (1 / 2) ω from hμ_eq]
    have hexp_le : t - r - 2 ≤ t - s - 2 := by linarith [hs_mem.2]
    have hrpow : (prop.asymptoticRateMu ω) ^ (t - s - 2) ≤
        (prop.asymptoticRateMu ω) ^ (t - r - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hexp_le
    exact (hbd_Z' hst ρ).trans (mul_le_mul_of_nonneg_left (hc_le.trans hrpow) zero_le_two)

/-- Existential formulation of stationary asymptotic states: under Assumptions 1 and 2, there exist
stationary families of measurable full-rank states $\{Z_t\}_{t \in \mathbb{R}}$ and
$\{Z'_t\}_{t \in \mathbb{R}}$, an invariant random variable $\mu : \Omega \to (0, 1)$, and
a family of measurable thresholds $T_{\mu, r} : \Omega \to \mathbb{N}$ ($r \in \mathbb{R}$)
satisfying the simultaneous almost-sure exponential convergence bounds for all $r \ge 0$, with $\mu$
deterministic when `env.IsErgodic`. -/
theorem DynamicalPropagator.existence_of_stationary_limit_states
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∃ (Z Z' : ℝ → Ω → DensityMatrix D) (μ : Ω → ℝ) (T : ℝ → Ω → ℕ),
      (∀ t, Measurable (Z t)) ∧ (∀ t, Measurable (Z' t)) ∧
      (∀ t ω, IsInteriorState (Z t ω)) ∧ (∀ t ω, IsInteriorState (Z' t ω)) ∧
      (∀ᵐ ω ∂env.ℙ, ∀ t h : ℝ, Z (t + h) ω = Z t (env.θ h ω) ∧ Z' (t + h) ω = Z' t (env.θ h ω)) ∧
      Measurable μ ∧ (∀ ω, 0 < μ ω ∧ μ ω < 1) ∧ IsEssentiallyInvariantFun env μ ∧
      (∀ r : ℝ, Measurable (T r)) ∧
      (∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 ≤ r →
        (∀ s t : ℝ, |t| ≤ r → s < -((T r ω : ℝ) + r) → ∀ ρ : DensityMatrix D,
          dist (projectiveAction (prop.φ s t ω) ρ) (Z t ω) ≤ 2 * (μ ω) ^ (-r - s - 2)) ∧
        (∀ s t : ℝ, |s| ≤ r → (T r ω : ℝ) + r < t → ∀ ρ : DensityMatrix D,
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (Z' s ω) ≤
            2 * (μ ω) ^ (t - r - 2))) ∧
      (env.IsErgodic → ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ μ =ᵐ[env.ℙ] Function.const Ω μ₀) := by
  refine ⟨prop.limitStateZ, prop.limitStateZDual, prop.asymptoticRateMu, thresholdT prop (1 / 2),
    prop.measurable_limitStateZ, prop.measurable_limitStateZDual,
    prop.isInteriorState_limitStateZ, prop.isInteriorState_limitStateZDual, ?_,
    prop.measurable_asymptoticRateMu,
    fun ω ↦ ⟨prop.asymptoticRateMu_pos ω, prop.asymptoticRateMu_lt_one ω⟩,
    prop.isEssentiallyInvariantFun_asymptoticRateMu h1 h2,
    fun r ↦ measurable_thresholdT prop (1 / 2) r,
    prop.ae_dist_projectiveAction_limitStateZ_le h1 h2,
    prop.exists_const_asymptoticRateMu_of_isErgodic h1 h2⟩
  filter_upwards [prop.ae_limitStateZ_shift, prop.ae_limitStateZDual_shift] with ω hZ hZ' t h
  exact ⟨hZ t h, hZ' t h⟩

/-- Almost-sure state-independent projective limits $\lim_{s \to -\infty} \varphi_{s,t}^\omega \cdot
\rho = Z_t(\omega)$ and $\lim_{t \to \infty} (\varphi_{s,t}^\omega)^\dagger \cdot \rho =
Z'_s(\omega)$ simultaneously for all $\rho \in \mathbb{S}_D$ and all $t, s \in \mathbb{R}$. -/
theorem DynamicalPropagator.ae_tendsto_projectiveAction_limitStateZ
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ (ρ : DensityMatrix D) (t : ℝ),
        Tendsto (fun s : ℝ ↦ projectiveAction (prop.φ s t ω) ρ) atBot
          (𝓝 (prop.limitStateZ t ω))) ∧
      (∀ (ρ : DensityMatrix D) (s : ℝ),
        Tendsto (fun t : ℝ ↦ projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) atTop
          (𝓝 (prop.limitStateZDual s ω))) := by
  filter_upwards [prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2,
    prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff h1 h2,
    ae_good_contraction_limit_event prop h1 h2] with
    ω hbd_Z hbd_Z' ⟨_, hcc_bot, _, hcc_top⟩
  refine ⟨fun ρ t ↦ tendsto_iff_dist_tendsto_zero.mpr ?_,
    fun ρ s ↦ tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul (hcc_bot t))
    filter_upwards [eventually_le_atBot t] with s hs
    exact hbd_Z hs ρ
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul (hcc_top s))
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hbd_Z' ht ρ

/-! ### 4. Equation (1.12) expectation limits and Corollary 3.7 cocycle relations -/

private noncomputable def stateIntervalError (prop : DynamicalPropagator env D)
    (r s : ℝ) (ω : Ω) : ℝ :=
  ⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-r) r,
    dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)

private noncomputable def stateIntervalErrorDual (prop : DynamicalPropagator env D)
    (r t : ℝ) (ω : Ω) : ℝ :=
  ⨆ ρ : DensityMatrix D, ⨆ s ∈ Set.Icc (-r) r,
    dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω)

private lemma stateIntervalError_bounds (prop : DynamicalPropagator env D)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (ω : Ω) :
    0 ≤ stateIntervalError prop r s ω ∧ stateIntervalError prop r s ω ≤ 2 := by
  have hinner_bdd : ∀ ρ : DensityMatrix D,
      BddAbove (Set.range fun t : ℝ ↦ ⨆ (_ : t ∈ Set.Icc (-r) r),
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) := fun ρ ↦
    ⟨2, by
      rintro _ ⟨t, rfl⟩; dsimp only
      by_cases ht : t ∈ Set.Icc (-r) r
      · simp only [ht, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
      · have : IsEmpty (t ∈ Set.Icc (-r) r) := ⟨ht⟩
        rw [Real.iSup_of_isEmpty]; norm_num⟩
  have houter_bdd : BddAbove (Set.range fun ρ : DensityMatrix D ↦
      ⨆ t ∈ Set.Icc (-r) r, dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) :=
    ⟨2, by
      rintro _ ⟨ρ, rfl⟩; dsimp only
      refine ciSup_le fun t ↦ ?_
      by_cases ht : t ∈ Set.Icc (-r) r
      · simp only [ht, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
      · have : IsEmpty (t ∈ Set.Icc (-r) r) := ⟨ht⟩
        rw [Real.iSup_of_isEmpty]; norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  have h0_le : dist (projectiveAction (prop.φ s 0 ω) (maximallyMixedState D))
      (prop.limitStateZ 0 ω) ≤
      ⨆ t ∈ Set.Icc (-r) r,
        dist (projectiveAction (prop.φ s t ω) (maximallyMixedState D)) (prop.limitStateZ t ω) := by
    simpa only [h0, ciSup_pos] using le_ciSup (hinner_bdd (maximallyMixedState D)) 0
  have hlo : 0 ≤ stateIntervalError prop r s ω :=
    dist_nonneg.trans (h0_le.trans (le_ciSup houter_bdd (maximallyMixedState D)))
  refine ⟨hlo, ciSup_le fun ρ ↦ ciSup_le fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-r) r
  · simp only [ht, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
  · have : IsEmpty (t ∈ Set.Icc (-r) r) := ⟨ht⟩
    rw [Real.iSup_of_isEmpty]; norm_num

private lemma stateIntervalErrorDual_bounds (prop : DynamicalPropagator env D)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (ω : Ω) :
    0 ≤ stateIntervalErrorDual prop r t ω ∧ stateIntervalErrorDual prop r t ω ≤ 2 := by
  have hinner_bdd : ∀ ρ : DensityMatrix D,
      BddAbove (Set.range fun s : ℝ ↦ ⨆ (_ : s ∈ Set.Icc (-r) r),
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
          (prop.limitStateZDual s ω)) := fun ρ ↦
    ⟨2, by
      rintro _ ⟨s, rfl⟩; dsimp only
      by_cases hs : s ∈ Set.Icc (-r) r
      · simp only [hs, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
      · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩
        rw [Real.iSup_of_isEmpty]; norm_num⟩
  have houter_bdd : BddAbove (Set.range fun ρ : DensityMatrix D ↦
      ⨆ s ∈ Set.Icc (-r) r,
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω)) :=
    ⟨2, by
      rintro _ ⟨ρ, rfl⟩; dsimp only
      refine ciSup_le fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc (-r) r
      · simp only [hs, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
      · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩
        rw [Real.iSup_of_isEmpty]; norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  have h0_le : dist (projectiveAction (superOpAdjoint (prop.φ 0 t ω)) (maximallyMixedState D))
      (prop.limitStateZDual 0 ω) ≤
      ⨆ s ∈ Set.Icc (-r) r,
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) (maximallyMixedState D))
          (prop.limitStateZDual s ω) := by
    simpa only [h0, ciSup_pos] using le_ciSup (hinner_bdd (maximallyMixedState D)) 0
  have hlo : 0 ≤ stateIntervalErrorDual prop r t ω :=
    dist_nonneg.trans (h0_le.trans (le_ciSup houter_bdd (maximallyMixedState D)))
  refine ⟨hlo, ciSup_le fun ρ ↦ ciSup_le fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (-r) r
  · simp only [hs, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
  · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩
    rw [Real.iSup_of_isEmpty]; norm_num

private noncomputable def forwardErrorMajorant (prop : DynamicalPropagator env D)
    (r s : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if s < -((thresholdT prop (1 / 2) r ω : ℝ) + r) then
    2 * (prop.asymptoticRateMu ω) ^ (-r - s - 2)
  else 2

omit [NeZero D] in
private lemma forwardErrorMajorant_bounds (prop : DynamicalPropagator env D)
    (r s : ℝ) (ω : Ω) :
    0 ≤ forwardErrorMajorant prop r s ω ∧ forwardErrorMajorant prop r s ω ≤ 2 := by
  classical
  dsimp [forwardErrorMajorant]
  split_ifs with hs
  · have hμ0 := prop.asymptoticRateMu_pos ω
    have hμ1 := prop.asymptoticRateMu_lt_one ω
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hexp : 0 ≤ -r - s - 2 := by linarith
    refine ⟨mul_nonneg zero_le_two (Real.rpow_pos_of_pos hμ0 _).le, ?_⟩
    have h1 := Real.rpow_le_one hμ0.le hμ1.le hexp
    linarith
  · exact ⟨zero_le_two, le_rfl⟩

omit [NeZero D] in
private lemma integrable_forwardErrorMajorant (prop : DynamicalPropagator env D)
    (r s : ℝ) :
    Integrable (forwardErrorMajorant prop r s) env.ℙ := by
  classical
  have hm : Measurable (forwardErrorMajorant prop r s) :=
    Measurable.ite (measurableSet_lt measurable_const
      (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_thresholdT prop (1 / 2) r)).add measurable_const).neg)
      (measurable_const.mul (prop.measurable_asymptoticRateMu.pow_const (-r - s - 2)))
      measurable_const
  refine Integrable.mono' (integrable_const (2 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨h0, h2⟩ := forwardErrorMajorant_bounds prop r s ω
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h2

omit [NeZero D] in
private lemma tendsto_integral_forwardErrorMajorant_zero (prop : DynamicalPropagator env D)
    (r : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ ω, forwardErrorMajorant prop r s ω ∂env.ℙ) atBot (𝓝 0) := by
  have hmeas : ∀ᶠ s : ℝ in atBot, AEStronglyMeasurable (forwardErrorMajorant prop r s) env.ℙ :=
    Eventually.of_forall fun s ↦ (integrable_forwardErrorMajorant prop r s).aestronglyMeasurable
  have hdom : ∀ᶠ s : ℝ in atBot, ∀ᵐ ω ∂env.ℙ, ‖forwardErrorMajorant prop r s ω‖ ≤ 2 :=
    Eventually.of_forall fun s ↦ Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h2⟩ := forwardErrorMajorant_bounds prop r s ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h2
  have hpt : ∀ᵐ ω ∂env.ℙ, Tendsto (fun s : ℝ ↦ forwardErrorMajorant prop r s ω) atBot (𝓝 0) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hμ0 := prop.asymptoticRateMu_pos ω
    have hμ1 := prop.asymptoticRateMu_lt_one ω
    have hexp_lim : Tendsto (fun s : ℝ ↦ -r - s - 2) atBot atTop :=
      tendsto_atTop_add_const_right atBot (-2 : ℝ)
        (tendsto_atTop_add_const_left atBot (-r) tendsto_neg_atBot_atTop)
    have hpow : Tendsto (fun s : ℝ ↦ 2 * (prop.asymptoticRateMu ω) ^ (-r - s - 2)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ (prop.asymptoticRateMu ω) ^ (-r - s - 2)) atBot (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ1).comp hexp_lim
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    refine hpow.congr' ?_
    filter_upwards [eventually_lt_atBot (-((thresholdT prop (1 / 2) r ω : ℝ) + r))] with s hs
    classical
    dsimp only [forwardErrorMajorant]
    rw [ite_eq_left hs]
  simpa only [integral_zero] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hmeas hdom
      (integrable_const 2) hpt

private noncomputable def backwardErrorMajorant (prop : DynamicalPropagator env D)
    (r t : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if (thresholdT prop (1 / 2) r ω : ℝ) + r < t then
    2 * (prop.asymptoticRateMu ω) ^ (t - r - 2)
  else 2

omit [NeZero D] in
private lemma backwardErrorMajorant_bounds (prop : DynamicalPropagator env D)
    (r t : ℝ) (ω : Ω) :
    0 ≤ backwardErrorMajorant prop r t ω ∧ backwardErrorMajorant prop r t ω ≤ 2 := by
  classical
  dsimp [backwardErrorMajorant]
  split_ifs with ht
  · have hμ0 := prop.asymptoticRateMu_pos ω
    have hμ1 := prop.asymptoticRateMu_lt_one ω
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hexp : 0 ≤ t - r - 2 := by linarith
    refine ⟨mul_nonneg zero_le_two (Real.rpow_pos_of_pos hμ0 _).le, ?_⟩
    have h1 := Real.rpow_le_one hμ0.le hμ1.le hexp
    linarith
  · exact ⟨zero_le_two, le_rfl⟩

omit [NeZero D] in
private lemma integrable_backwardErrorMajorant (prop : DynamicalPropagator env D)
    (r t : ℝ) :
    Integrable (backwardErrorMajorant prop r t) env.ℙ := by
  classical
  have hm : Measurable (backwardErrorMajorant prop r t) :=
    Measurable.ite (measurableSet_lt
      (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_thresholdT prop (1 / 2) r)).add measurable_const) measurable_const)
      (measurable_const.mul (prop.measurable_asymptoticRateMu.pow_const (t - r - 2)))
      measurable_const
  refine Integrable.mono' (integrable_const (2 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨h0, h2⟩ := backwardErrorMajorant_bounds prop r t ω
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h2

omit [NeZero D] in
private lemma tendsto_integral_backwardErrorMajorant_zero (prop : DynamicalPropagator env D)
    (r : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ ω, backwardErrorMajorant prop r t ω ∂env.ℙ) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (backwardErrorMajorant prop r t) env.ℙ :=
    Eventually.of_forall fun t ↦ (integrable_backwardErrorMajorant prop r t).aestronglyMeasurable
  have hdom : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂env.ℙ, ‖backwardErrorMajorant prop r t ω‖ ≤ 2 :=
    Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h2⟩ := backwardErrorMajorant_bounds prop r t ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h2
  have hpt : ∀ᵐ ω ∂env.ℙ, Tendsto (fun t : ℝ ↦ backwardErrorMajorant prop r t ω) atTop (𝓝 0) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hμ0 := prop.asymptoticRateMu_pos ω
    have hμ1 := prop.asymptoticRateMu_lt_one ω
    have hexp_lim : Tendsto (fun t : ℝ ↦ t - r - 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-2 : ℝ)
        (tendsto_atTop_add_const_right atTop (-r) tendsto_id)
    have hpow : Tendsto (fun t : ℝ ↦ 2 * (prop.asymptoticRateMu ω) ^ (t - r - 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (prop.asymptoticRateMu ω) ^ (t - r - 2)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ1).comp hexp_lim
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop ((thresholdT prop (1 / 2) r ω : ℝ) + r)] with t ht
    classical
    dsimp only [backwardErrorMajorant]
    rw [ite_eq_left ht]
  simpa only [integral_zero] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hmeas hdom
      (integrable_const 2) hpt

/-- Outer Lebesgue expectation convergence for the forward projective dynamics on $|t| \le r$ as
$s \to -\infty$. -/
theorem DynamicalPropagator.tendsto_lintegral_iSup_dist_limitStateZ_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun s : ℝ ↦ ∫⁻ ω, ENNReal.ofReal
      (⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-r) r,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) ∂env.ℙ)
      atBot (𝓝 0) := by
  have hmaj_lim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (∫ ω, forwardErrorMajorant prop r s ω ∂env.ℙ))
      atBot (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_forwardErrorMajorant_zero prop r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun s ↦ ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_forwardErrorMajorant prop r s)
    (Eventually.of_forall fun ω ↦ (forwardErrorMajorant_bounds prop r s ω).1)]
  refine lintegral_mono_ae ((prop.ae_dist_projectiveAction_limitStateZ_le h1 h2).mono
    fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
  classical
  dsimp [forwardErrorMajorant]
  split_ifs with hs
  · refine ciSup_le fun ρ ↦ ciSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (-r) r
    · simp only [ht, ciSup_pos]
      exact (hω r hr).1 s t (abs_le.mpr ht) hs ρ
    · have : IsEmpty (t ∈ Set.Icc (-r) r) := ⟨ht⟩
      rw [Real.iSup_of_isEmpty]
      exact mul_nonneg zero_le_two (Real.rpow_pos_of_pos (prop.asymptoticRateMu_pos ω) _).le
  · exact (stateIntervalError_bounds prop hr s ω).2

/-- Outer Lebesgue expectation convergence for the adjoint projective dynamics on $|s| \le r$ as
$t \to \infty$. -/
theorem DynamicalPropagator.tendsto_lintegral_iSup_dist_limitStateZDual_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t : ℝ ↦ ∫⁻ ω, ENNReal.ofReal
      (⨆ ρ : DensityMatrix D, ⨆ s ∈ Set.Icc (-r) r,
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω))
          ∂env.ℙ)
      atTop (𝓝 0) := by
  have hmaj_lim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal
      (∫ ω, backwardErrorMajorant prop r t ω ∂env.ℙ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_backwardErrorMajorant_zero prop r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_backwardErrorMajorant prop r t)
    (Eventually.of_forall fun ω ↦ (backwardErrorMajorant_bounds prop r t ω).1)]
  refine lintegral_mono_ae ((prop.ae_dist_projectiveAction_limitStateZ_le h1 h2).mono
    fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
  classical
  dsimp [backwardErrorMajorant]
  split_ifs with ht
  · refine ciSup_le fun ρ ↦ ciSup_le fun s ↦ ?_
    by_cases hs : s ∈ Set.Icc (-r) r
    · simp only [hs, ciSup_pos]
      exact (hω r hr).2 s t (abs_le.mpr hs) ht ρ
    · have : IsEmpty (s ∈ Set.Icc (-r) r) := ⟨hs⟩
      rw [Real.iSup_of_isEmpty]
      exact mul_nonneg zero_le_two (Real.rpow_pos_of_pos (prop.asymptoticRateMu_pos ω) _).le
  · exact (stateIntervalErrorDual_bounds prop hr t ω).2

/-- Bochner expectation convergence of the uniform bounded-interval error when strongly measurable
eventually as $s \to -\infty$. -/
theorem DynamicalPropagator.tendsto_integral_iSup_dist_limitStateZ_zero
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {r : ℝ} (hr : 0 ≤ r)
    (hmeas : ∀ᶠ s : ℝ in atBot, AEStronglyMeasurable (fun ω ↦
      ⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-r) r,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) env.ℙ) :
    Tendsto (fun s : ℝ ↦ ∫ ω,
      (⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-r) r,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) ∂env.ℙ)
      atBot (𝓝 0) := by
  have hbnd := prop.ae_dist_projectiveAction_limitStateZ_le h1 h2
  refine squeeze_zero'
    (Eventually.of_forall fun s ↦ integral_nonneg fun ω ↦
      (stateIntervalError_bounds prop hr s ω).1)
    ?_ (tendsto_integral_forwardErrorMajorant_zero prop r)
  filter_upwards [hmeas] with s hs_meas
  have hf_int : Integrable (stateIntervalError prop r s) env.ℙ :=
    Integrable.mono' (integrable_const (2 : ℝ)) hs_meas (Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h2⟩ := stateIntervalError_bounds prop hr s ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h2)
  refine integral_mono_ae hf_int (integrable_forwardErrorMajorant prop r s)
    (hbnd.mono fun ω hω ↦ ?_)
  classical
  dsimp [forwardErrorMajorant]
  split_ifs with hs
  · refine ciSup_le fun ρ ↦ ciSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (-r) r
    · simp only [ht, ciSup_pos]
      exact (hω r hr).1 s t (abs_le.mpr ht) hs ρ
    · have : IsEmpty (t ∈ Set.Icc (-r) r) := ⟨ht⟩
      rw [Real.iSup_of_isEmpty]
      exact mul_nonneg zero_le_two (Real.rpow_pos_of_pos (prop.asymptoticRateMu_pos ω) _).le
  · exact (stateIntervalError_bounds prop hr s ω).2

/-- Unconditional Bochner expectation convergence at $r = 0$:
$\lim_{s \to -\infty} \mathbb{E}[\sup_{\rho \in \mathbb{S}_D} \|\varphi_{s,0}^\omega \cdot \rho -
Z_0(\omega)\|_1] = 0$. -/
theorem DynamicalPropagator.tendsto_integral_iSup_dist_limitStateZ_zero_r0
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    Tendsto (fun s : ℝ ↦ ∫ ω, (⨆ ρ : DensityMatrix D,
      dist (projectiveAction (prop.φ s 0 ω) ρ) (prop.limitStateZ 0 ω)) ∂env.ℙ)
      atBot (𝓝 0) := by
  have heq : ∀ s : ℝ, ∀ ω : Ω,
      (⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-(0 : ℝ)) 0,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) =
      ⨆ ρ : DensityMatrix D, dist (projectiveAction (prop.φ s 0 ω) ρ) (prop.limitStateZ 0 ω) := by
    intro s ω
    congr 1; funext ρ
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · by_cases ht : t ∈ Set.Icc (-(0 : ℝ)) 0
      · obtain rfl : t = 0 := le_antisymm ht.2 (by linarith [ht.1])
        simp
      · have : IsEmpty (t ∈ Set.Icc (-(0 : ℝ)) 0) := ⟨ht⟩
        rw [Real.iSup_of_isEmpty]; exact dist_nonneg
    · have hbdd : BddAbove (Set.range fun t : ℝ ↦ ⨆ (_ : t ∈ Set.Icc (-(0 : ℝ)) 0),
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) :=
        ⟨2, by
          rintro _ ⟨t, rfl⟩; dsimp only
          by_cases ht : t ∈ Set.Icc (-(0 : ℝ)) 0
          · simp only [ht, ciSup_pos]; exact DensityMatrix.dist_le_two _ _
          · have : IsEmpty (t ∈ Set.Icc (-(0 : ℝ)) 0) := ⟨ht⟩
            rw [Real.iSup_of_isEmpty]; norm_num⟩
      refine le_trans ?_ (le_ciSup hbdd (0 : ℝ)); simp
  have haes : ∀ᶠ s : ℝ in atBot, AEStronglyMeasurable (fun ω ↦
      ⨆ ρ : DensityMatrix D, ⨆ t ∈ Set.Icc (-(0 : ℝ)) 0,
        dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω)) env.ℙ := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    simp_rw [heq s]
    have : SecondCountableTopology (DensityMatrix D) :=
      UniformSpace.secondCountable_of_separable (DensityMatrix D)
    let u : ℕ → DensityMatrix D := TopologicalSpace.denseSeq (DensityMatrix D)
    have hdense : Dense (Set.range u) :=
      dense_iff_closure_eq.mpr
        (TopologicalSpace.denseRange_denseSeq (DensityMatrix D)).closure_range
    have heq_dense : ∀ ω : Ω, prop.φ s 0 ω ∈ BothPosFaithfulCone D →
        (⨆ ρ : DensityMatrix D, dist (projectiveAction (prop.φ s 0 ω) ρ) (prop.limitStateZ 0 ω)) =
        ⨆ n : ℕ, dist (projectiveAction (prop.φ s 0 ω) (u n)) (prop.limitStateZ 0 ω) := by
      intro ω hω
      have hcont : Continuous (fun ρ : DensityMatrix D ↦
          dist (projectiveAction (prop.φ s 0 ω) ρ) (prop.limitStateZ 0 ω)) :=
        (bothCone_left hω).continuous_projectiveAction.dist continuous_const
      have hbdd_rho : BddAbove (Set.range fun ρ : DensityMatrix D ↦
          dist (projectiveAction (prop.φ s 0 ω) ρ) (prop.limitStateZ 0 ω)) :=
        ⟨2, by rintro _ ⟨ρ, rfl⟩; exact DensityMatrix.dist_le_two _ _⟩
      have hbdd_n : BddAbove (Set.range fun n : ℕ ↦
          dist (projectiveAction (prop.φ s 0 ω) (u n)) (prop.limitStateZ 0 ω)) :=
        ⟨2, by rintro _ ⟨n, rfl⟩; exact DensityMatrix.dist_le_two _ _⟩
      have hsub := hdense.ciSup hcont hbdd_rho
      rw [← hsub]
      refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun n ↦ ?_)
      · rcases x with ⟨y, n, rfl⟩
        exact le_ciSup hbdd_n n
      · have hbdd_sub : BddAbove (Set.range fun x : Set.range u ↦
            dist (projectiveAction (prop.φ s 0 ω) (x : DensityMatrix D))
              (prop.limitStateZ 0 ω)) :=
          ⟨2, by rintro _ ⟨y, rfl⟩; exact DensityMatrix.dist_le_two _ _⟩
        exact le_ciSup hbdd_sub (⟨u n, ⟨n, rfl⟩⟩ : Set.range u)
    have hmeas_seq : Measurable (fun ω ↦
        ⨆ n : ℕ, dist (projectiveAction (prop.φ s 0 ω) (u n)) (prop.limitStateZ 0 ω)) := by
      refine Measurable.iSup fun n ↦ ?_
      exact continuous_dist.measurable.comp
        (((measurable_projectiveAction_left (u n)).comp (prop.measurable_φ hs)).prodMk
          (prop.measurable_limitStateZ 0))
    refine hmeas_seq.aestronglyMeasurable.congr ?_
    filter_upwards [h1] with ω hcone
    exact (heq_dense ω (hcone hs)).symm
  simpa only [heq] using prop.tendsto_integral_iSup_dist_limitStateZ_zero h1 h2 le_rfl haes

/-- Almost-sure forward and adjoint cocycle relations $\varphi_{s,t}^\omega \cdot Z_s(\omega) =
Z_t(\omega)$ and $(\varphi_{s,t}^\omega)^\dagger \cdot Z'_t(\omega) = Z'_s(\omega)$
simultaneously for all $s < t$. -/
theorem DynamicalPropagator.ae_projectiveAction_limitStateZ
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s < t →
      projectiveAction (prop.φ s t ω) (prop.limitStateZ s ω) = prop.limitStateZ t ω ∧
      projectiveAction (superOpAdjoint (prop.φ s t ω)) (prop.limitStateZDual t ω) =
        prop.limitStateZDual s ω := by
  filter_upwards [prop.ae_valid, h1, prop.ae_tendsto_projectiveAction_limitStateZ h1 h2] with
    ω ⟨_, hcoc, _⟩ hcone ⟨hlimZ, hlimZ'⟩ s t hst
  refine ⟨?_, ?_⟩
  · have h1_lim := hlimZ (maximallyMixedState D) t
    have h2_lim : Tendsto (fun r : ℝ ↦
        projectiveAction (prop.φ s t ω) (projectiveAction (prop.φ r s ω) (maximallyMixedState D)))
        atBot (𝓝 (projectiveAction (prop.φ s t ω) (prop.limitStateZ s ω))) :=
      ((bothCone_left (hcone hst.le)).continuous_projectiveAction.tendsto _).comp
        (hlimZ (maximallyMixedState D) s)
    have h2_eq : Tendsto (fun r : ℝ ↦ projectiveAction (prop.φ r t ω) (maximallyMixedState D))
        atBot (𝓝 (projectiveAction (prop.φ s t ω) (prop.limitStateZ s ω))) := by
      refine h2_lim.congr' ?_
      filter_upwards [eventually_le_atBot s] with r hrs
      rw [← hcoc hrs hst.le, (bothCone_left (hcone hst.le)).projectiveAction_comp
        (bothCone_left (hcone hrs))]
    exact tendsto_nhds_unique h2_eq h1_lim
  · have h1_lim := hlimZ' (maximallyMixedState D) s
    have h2_lim : Tendsto (fun u : ℝ ↦
        projectiveAction (superOpAdjoint (prop.φ s t ω))
          (projectiveAction (superOpAdjoint (prop.φ t u ω)) (maximallyMixedState D)))
        atTop (𝓝 (projectiveAction (superOpAdjoint (prop.φ s t ω))
          (prop.limitStateZDual t ω))) :=
      ((bothCone_right (hcone hst.le)).continuous_projectiveAction.tendsto _).comp
        (hlimZ' (maximallyMixedState D) t)
    have h2_eq : Tendsto (fun u : ℝ ↦
        projectiveAction (superOpAdjoint (prop.φ s u ω)) (maximallyMixedState D))
        atTop (𝓝 (projectiveAction (superOpAdjoint (prop.φ s t ω))
          (prop.limitStateZDual t ω))) := by
      refine h2_lim.congr' ?_
      filter_upwards [eventually_ge_atTop t] with u htu
      rw [← hcoc hst.le htu, superOpAdjoint_comp,
        (bothCone_right (hcone hst.le)).projectiveAction_comp (bothCone_right (hcone htu))]
    exact tendsto_nhds_unique h2_eq h1_lim

end AsymptoticStates

end Papers.arxiv_2509_08924
