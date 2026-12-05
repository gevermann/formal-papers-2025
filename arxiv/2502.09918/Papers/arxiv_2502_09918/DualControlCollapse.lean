module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2502_09918.BayesianFiltering

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Receding-Horizon Dual Control Collapse and Causality

This module formalizes the certainty-equivalence (`prob:ce`), stochastic (`prob:stoch`), and
dual-control (`prob:dual`) MPC problems, the collapse of `dualControlCost` to `stochasticMPCCost`
when predicted beliefs collapse to `b_t` (`eq:bayesian_approx`), and the causality theorem
(`main.tex:426-428`).

## Main declarations

* `Papers.«arxiv-2502.09918».extendTrajectory`: embedding finite horizon trajectories into
  `ℕ → X`.
* `Papers.«arxiv-2502.09918».certaintyEquivMPCCost`: certainty-equivalence MPC objective
  (`prob:ce`).
* `Papers.«arxiv-2502.09918».stochasticMPCCost`: stochastic MPC objective (`prob:stoch`).
* `Papers.«arxiv-2502.09918».stepMarginalCost`, `Papers.«arxiv-2502.09918».dualControlCost`:
  stage-wise dual control cost (`prob:dual`, `eq:score_cost`) with control-plan-dependent
  predicted beliefs `b_hat : (ℕ → U) → ℕ → Θ → ℝ`.
* `Papers.«arxiv-2502.09918».expectedBeliefPredictor`: canonical expected-posterior predictor
  constructed from `expectedFuturePosterior` (`eq:expected_belief`).
* `Papers.«arxiv-2502.09918».dualControl_collapses_to_stochasticMPC`,
  `Papers.«arxiv-2502.09918».dualControl_expectedBelief_collapses`,
  `Papers.«arxiv-2502.09918».nonvacuity_dualControlCollapse`: exact collapse of `dualControlCost`
  to `stochasticMPCCost` and joint non-vacuity on the linear-Gaussian model.
* `Papers.«arxiv-2502.09918».batchPosterior_eq_of_history_eq`,
  `Papers.«arxiv-2502.09918».dualControl_causal_policy`,
  `Papers.«arxiv-2502.09918».stochasticMPC_causal_policy`: causal policy theorems
  (`main.tex:426-428`).

## Source correspondence

* `main.tex:307-323` (`prob:ce`, `prob:stoch`): `certaintyEquivMPCCost`, `stochasticMPCCost`.
* `main.tex:416-428` (`prob:dual`, causality proposition): `dualControlCost`,
  `expectedBeliefPredictor`, `dualControl_collapses_to_stochasticMPC`,
  `dualControl_expectedBelief_collapses`, `batchPosterior_eq_of_history_eq`,
  `dualControl_causal_policy`, `stochasticMPC_causal_policy`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

section DualControlProblem

variable {Θ X U : Type*}

/-- Extension of a finite horizon state realization `y : Fin (n + 1) → X` starting from `x_init`
at time `t` to a trajectory `ℕ → X` (returning `x_init` for `k ≤ t` and `y (k - t - 1)` for
`t < k ≤ t + n + 1`). -/
def extendTrajectory {n : ℕ} (x_init : X) (t : ℕ) (y : Fin (n + 1) → X) (k : ℕ) : X :=
  if k ≤ t then x_init else if h : k - t - 1 < n + 1 then y ⟨k - t - 1, h⟩ else y (Fin.last n)

@[simp]
lemma extendTrajectory_le {n : ℕ} (x_init : X) (t : ℕ) (y : Fin (n + 1) → X) {k : ℕ}
    (hk : k ≤ t) :
    extendTrajectory x_init t y k = x_init := by
  simp [extendTrajectory, hk]

@[simp]
lemma extendTrajectory_add_succ {n : ℕ} (x_init : X) (t : ℕ) (y : Fin (n + 1) → X) {m : ℕ}
    (hm : m < n + 1) :
    extendTrajectory x_init t y (t + m + 1) = y ⟨m, hm⟩ := by
  have hnle : ¬ (t + m + 1 ≤ t) := by omega
  have hsub : t + m + 1 - t - 1 = m := by omega
  simp [extendTrajectory, hnle, hsub, hm]

/-- Certainty-equivalence MPC objective (`prob:ce`, `main.tex:307-314`), substituting the posterior
mean parameter `θ_bar` into the horizon path distribution. -/
noncomputable def certaintyEquivMPCCost [MeasurableSpace X] (ν : Measure X)
    (θ_bar : Θ) (f : X → U → Θ → X → ℝ) (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ)
    (x_init : X) (u_plan : ℕ → U) (t n : ℕ) : ℝ :=
  ∫ y : Fin (n + 1) → X,
    horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan *
      pathDensity f x_init u_plan t n θ_bar y
    ∂(Measure.pi fun _ : Fin (n + 1) => ν)

/-- Expected finite-horizon stochastic MPC cost (`prob:stoch`, `main.tex:316-323`) over horizon
`N = n + 1` under posterior parameter density `b_t`. -/
noncomputable def stochasticMPCCost [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (x_init : X) (u_plan : ℕ → U) (t n : ℕ) : ℝ :=
  ∫ θ, b_t θ *
    (∫ y : Fin (n + 1) → X,
      horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan *
        pathDensity f x_init u_plan t n θ y
      ∂(Measure.pi fun _ : Fin (n + 1) => ν)) ∂μ

/-- Marginal expectation of a state function `g : X → ℝ` at future step `t + m + 1` under belief
density `b` and forward transition density `f`. -/
noncomputable def stepMarginalCost [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (x_init : X) (u_plan : ℕ → U) (t m : ℕ) (g : X → ℝ) : ℝ :=
  ∫ θ, b θ *
    (∫ y : Fin (m + 1) → X,
      g (y (Fin.last m)) * pathDensity f x_init u_plan t m θ y
      ∂(Measure.pi fun _ : Fin (m + 1) => ν)) ∂μ

/-- Stage-wise dual control cost (`prob:dual`, `main.tex:416-424` and `eq:score_cost`,
`main.tex:443`) parametrized by planned-control-dependent predicted beliefs
`u_plan, k ↦ b_hat u_plan k`. -/
noncomputable def dualControlCost [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_hat : (ℕ → U) → ℕ → Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ)
    (x_init : X) (u_plan : ℕ → U) (t n : ℕ) : ℝ :=
  stepMarginalCost μ ν (b_hat u_plan (t + n + 1)) f x_init u_plan t n ϕ +
    ℓ t x_init (u_plan t) +
    ∑ m : Fin n,
      stepMarginalCost μ ν (b_hat u_plan (t + m.1 + 1)) f x_init u_plan t m.1
        (fun x => ℓ (t + m.1 + 1) x (u_plan (t + m.1 + 1)))

/-- Canonical predicted belief map (`eq:expected_belief`, `main.tex:390`) evaluated at planned
control sequence `u_plan`: equals `b_t` for `k ≤ t` and `expectedFuturePosterior` for `t < k`. -/
noncomputable def expectedBeliefPredictor [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (x_init : X) (t : ℕ) (u_plan : ℕ → U) (k : ℕ) (θ : Θ) : ℝ :=
  if t < k then expectedFuturePosterior μ ν b_t f x_init u_plan t (k - t - 1) θ
  else b_t θ

lemma expectedBeliefPredictor_eq_prior [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) [SigmaFinite ν]
    {b_t : Θ → ℝ} {f : X → U → Θ → X → ℝ}
    (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u_plan : ℕ → U) (t k : ℕ)
    (h_pos : ∀ n (y : Fin (n + 1) → X) θ,
      predictiveMarginal μ b_t f x_init u_plan t n y ≠ 0 ∨
        b_t θ * pathDensity f x_init u_plan t n θ y = 0) :
    expectedBeliefPredictor μ ν b_t f x_init t u_plan k = b_t := by
  ext θ
  by_cases htk : t < k
  · simp only [expectedBeliefPredictor, htk, ↓reduceIte]
    exact expectedFuturePosterior_eq_prior μ ν hf hf_meas x_init u_plan t (k - t - 1) θ
      fun y => h_pos (k - t - 1) y θ
  · simp [expectedBeliefPredictor, htk]

private lemma integral_pathDensity_succ_marginal [MeasurableSpace X] (ν : Measure X)
    [SigmaFinite ν] {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (x_init : X) (u_plan : ℕ → U) (t m : ℕ) (θ : Θ) (g : (Fin (m + 1) → X) → ℝ)
    (hg_succ : Integrable (fun y : Fin (m + 2) → X =>
      g (fun j => y j.castSucc) * pathDensity f x_init u_plan t (m + 1) θ y)
      (Measure.pi fun _ : Fin (m + 2) => ν)) :
    (∫ y : Fin (m + 2) → X,
      g (fun j => y j.castSucc) * pathDensity f x_init u_plan t (m + 1) θ y
      ∂(Measure.pi fun _ : Fin (m + 2) => ν)) =
    ∫ y : Fin (m + 1) → X, g y * pathDensity f x_init u_plan t m θ y
      ∂(Measure.pi fun _ : Fin (m + 1) => ν) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => ν) (Fin.last (m + 1))
  have hsymm := hmp.symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last (m + 1))).symm
  have hcomp := hsymm.integral_comp' (f := e)
    (fun y => g (fun j => y j.castSucc) * pathDensity f x_init u_plan t (m + 1) θ y)
  rw [← hcomp]
  have h_eq :
      (fun p : X × (Fin (m + 1) → X) =>
        g (fun j => (e p) j.castSucc) * pathDensity f x_init u_plan t (m + 1) θ (e p)) =
      fun p : X × (Fin (m + 1) → X) =>
        (g p.2 * pathDensity f x_init u_plan t m θ p.2) *
          f (p.2 (Fin.last m)) (u_plan (t + m + 1)) θ p.1 := by
    ext ⟨x_last, y_pref⟩
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      pathDensity_succ]
    have hsnoc := @Fin.insertNth_last' (m + 1) X x_last y_pref
    have hpref :
        (fun j : Fin (m + 1) =>
            @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref j.castSucc) =
          y_pref := by
      rw [hsnoc]
      ext j
      simp
    have hlast_prev :
        @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref
            (Fin.last m).castSucc = y_pref (Fin.last m) :=
      congrFun hpref (Fin.last m)
    have hlast :
        @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref
            (Fin.last (m + 1)) = x_last := by
      rw [hsnoc]
      simp
    rw [hpref, hlast_prev, hlast]
    ring
  have hint_prod :
      Integrable (fun p : X × (Fin (m + 1) → X) =>
        (g p.2 * pathDensity f x_init u_plan t m θ p.2) *
          f (p.2 (Fin.last m)) (u_plan (t + m + 1)) θ p.1)
        (ν.prod (Measure.pi fun _ : Fin (m + 1) => ν)) := by
    rw [← h_eq]
    exact (hsymm.integrable_comp_emb e.measurableEmbedding).mpr hg_succ
  rw [h_eq, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun y_pref => ?_)
  dsimp only
  have hnorm := (hf.isProbDensity (y_pref (Fin.last m)) (u_plan (t + m + 1)) θ).integral_eq_one
  rw [integral_const_mul, hnorm, mul_one]

private lemma integral_pathDensity_coord_marginal [MeasurableSpace X] (ν : Measure X)
    [SigmaFinite ν] {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (x_init : X) (u_plan : ℕ → U) (t : ℕ) (θ : Θ) (m : ℕ) (g : X → ℝ) :
    ∀ k : ℕ, (hmk : m ≤ k) →
      (∀ j, (hmj : m ≤ j) → j ≤ k →
        Integrable (fun y : Fin (j + 1) → X =>
          g (y ⟨m, Nat.lt_succ_of_le hmj⟩) * pathDensity f x_init u_plan t j θ y)
          (Measure.pi fun _ : Fin (j + 1) => ν)) →
      (∫ y : Fin (k + 1) → X,
        g (y ⟨m, Nat.lt_succ_of_le hmk⟩) * pathDensity f x_init u_plan t k θ y
        ∂(Measure.pi fun _ : Fin (k + 1) => ν)) =
      ∫ y : Fin (m + 1) → X, g (y (Fin.last m)) * pathDensity f x_init u_plan t m θ y
        ∂(Measure.pi fun _ : Fin (m + 1) => ν)
  | 0, hmk, _ => by
    have hm0 : m = 0 := Nat.le_zero.mp hmk
    subst hm0
    rfl
  | k + 1, hmk, hint => by
    by_cases h_eq : m = k + 1
    · subst h_eq
      rfl
    · have hmk' : m ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmk h_eq)
      let g_pref : (Fin (k + 1) → X) → ℝ := fun y => g (y ⟨m, Nat.lt_succ_of_le hmk'⟩)
      have hstep := integral_pathDensity_succ_marginal ν hf x_init u_plan t k θ g_pref
        (hint (k + 1) hmk le_rfl)
      have ih := integral_pathDensity_coord_marginal ν hf x_init u_plan t θ m g k hmk'
        fun j hmj hjk => hint j hmj (Nat.le_succ_of_le hjk)
      exact hstep.trans ih

/-- Collapse of `prob:dual` to `prob:stoch`: when the predicted beliefs equal the current belief
`b_hat u_plan k = b_t` (which holds identically under `eq:bayesian_approx`
`b(θ | ξ_{0:t}, u_{t+1:k}) = b_t(θ)`), the stage-wise dual control cost `dualControlCost` equals
`stochasticMPCCost`. -/
theorem dualControl_collapses_to_stochasticMPC [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) [SigmaFinite ν]
    {b_t : Θ → ℝ} {f : X → U → Θ → X → ℝ}
    (hb : ∫ θ, b_t θ ∂μ = 1)
    (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (x_init : X) (u_plan : ℕ → U) (t n : ℕ)
    (b_hat : (ℕ → U) → ℕ → Θ → ℝ) (h_collapse : ∀ k, b_hat u_plan k = b_t)
    (h_int_y_phi : ∀ θ, Integrable (fun y : Fin (n + 1) → X =>
      ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y)
      (Measure.pi fun _ : Fin (n + 1) => ν))
    (h_int_y_stage : ∀ θ (m : Fin n) (j : ℕ) (hmj : m.1 ≤ j), j ≤ n →
      Integrable (fun y : Fin (j + 1) → X =>
        ℓ (t + m.1 + 1) (y ⟨m.1, Nat.lt_succ_of_le hmj⟩) (u_plan (t + m.1 + 1)) *
          pathDensity f x_init u_plan t j θ y)
        (Measure.pi fun _ : Fin (j + 1) => ν))
    (h_int_θ_phi : Integrable (fun θ => b_t θ * ∫ y : Fin (n + 1) → X,
      ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
      ∂(Measure.pi fun _ : Fin (n + 1) => ν)) μ)
    (h_int_θ_init : Integrable b_t μ)
    (h_int_θ_stage : ∀ m : Fin n, Integrable (fun θ => b_t θ *
      ∫ y : Fin (m.1 + 1) → X,
        ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
          pathDensity f x_init u_plan t m.1 θ y
        ∂(Measure.pi fun _ : Fin (m.1 + 1) => ν)) μ) :
    dualControlCost μ ν b_hat f ϕ ℓ x_init u_plan t n =
      stochasticMPCCost μ ν b_t f ϕ ℓ x_init u_plan t n := by
  have hsum_cost :
      ∀ y : Fin (n + 1) → X,
        horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan =
          ϕ (y (Fin.last n)) + ℓ t x_init (u_plan t) +
            ∑ m : Fin n,
              ℓ (t + m.1 + 1) (y m.castSucc) (u_plan (t + m.1 + 1)) := by
    intro y
    rw [horizonCost_def, ← Nat.add_assoc t n 1,
      extendTrajectory_add_succ x_init t y (Nat.lt_succ_self n)]
    have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hfin]
    have hsplit : Finset.Ico t (t + n + 1) = insert t (Finset.Ico (t + 1) (t + n + 1)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), extendTrajectory_le x_init t y le_rfl]
    have hshift :
        ∑ k ∈ Finset.Ico (t + 1) (t + n + 1),
            ℓ k (extendTrajectory x_init t y k) (u_plan k) =
          ∑ m : Fin n, ℓ (t + m.1 + 1) (y m.castSucc) (u_plan (t + m.1 + 1)) := by
      refine Finset.sum_bij (fun k hk => ⟨k - (t + 1), by
          simp only [Finset.mem_Ico] at hk; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ico] at hk₁ hk₂
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      · intro m _
        refine ⟨t + m.1 + 1, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; omega
        · ext; dsimp; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hk' : k = t + (k - (t + 1)) + 1 := by omega
        have hm' : k - (t + 1) < n + 1 := by omega
        conv_lhs => rw [hk']
        rw [extendTrajectory_add_succ x_init t y hm']
        rfl
    rw [hshift]
    ring
  have h_inner :
      ∀ θ : Θ,
        (∫ y : Fin (n + 1) → X,
          horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan *
            pathDensity f x_init u_plan t n θ y
          ∂(Measure.pi fun _ : Fin (n + 1) => ν)) =
        (∫ y : Fin (n + 1) → X,
          ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
          ∂(Measure.pi fun _ : Fin (n + 1) => ν)) +
        ℓ t x_init (u_plan t) +
        ∑ m : Fin n,
          ∫ y : Fin (m.1 + 1) → X,
            ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
              pathDensity f x_init u_plan t m.1 θ y
            ∂(Measure.pi fun _ : Fin (m.1 + 1) => ν) := by
    intro θ
    have hfun :
        (fun y : Fin (n + 1) → X =>
          horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan *
            pathDensity f x_init u_plan t n θ y) =
        fun y =>
          (ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y +
            ℓ t x_init (u_plan t) * pathDensity f x_init u_plan t n θ y) +
            ∑ m : Fin n,
              ℓ (t + m.1 + 1) (y m.castSucc) (u_plan (t + m.1 + 1)) *
                pathDensity f x_init u_plan t n θ y := by
      ext y
      rw [hsum_cost y, add_mul, add_mul, Finset.sum_mul]
    have hint_pd := integrable_pathDensity ν hf hf_meas x_init u_plan t n θ
    have hint_const :
        Integrable (fun y : Fin (n + 1) → X =>
          ℓ t x_init (u_plan t) * pathDensity f x_init u_plan t n θ y)
          (Measure.pi fun _ : Fin (n + 1) => ν) :=
      hint_pd.const_mul _
    have hint_ab :
        Integrable (fun y : Fin (n + 1) → X =>
          ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y +
            ℓ t x_init (u_plan t) * pathDensity f x_init u_plan t n θ y)
          (Measure.pi fun _ : Fin (n + 1) => ν) :=
      (h_int_y_phi θ).add hint_const
    have hint_stage : ∀ m ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun y : Fin (n + 1) → X =>
          ℓ (t + m.1 + 1) (y m.castSucc) (u_plan (t + m.1 + 1)) *
            pathDensity f x_init u_plan t n θ y)
          (Measure.pi fun _ : Fin (n + 1) => ν) := by
      intro m _
      exact h_int_y_stage θ m n (Nat.le_of_lt m.isLt) le_rfl
    have hint_sum :
        Integrable (fun y : Fin (n + 1) → X =>
          ∑ m : Fin n,
            ℓ (t + m.1 + 1) (y m.castSucc) (u_plan (t + m.1 + 1)) *
              pathDensity f x_init u_plan t n θ y)
          (Measure.pi fun _ : Fin (n + 1) => ν) :=
      integrable_finsetSum _ hint_stage
    rw [hfun]
    rw [integral_add hint_ab hint_sum, integral_add (h_int_y_phi θ) hint_const,
      integral_const_mul,
      integral_pathDensity_eq_one ν hf hf_meas x_init u_plan t n θ, mul_one,
      integral_finsetSum _ hint_stage]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    exact integral_pathDensity_coord_marginal ν hf x_init u_plan t θ m.1
      (fun x => ℓ (t + m.1 + 1) x (u_plan (t + m.1 + 1))) n (Nat.le_of_lt m.isLt)
      fun j hmj hjn => h_int_y_stage θ m j hmj hjn
  rw [stochasticMPCCost]
  have houter :
      (fun θ : Θ => b_t θ *
        ∫ y : Fin (n + 1) → X,
          horizonCost ϕ ℓ t (n + 1) (extendTrajectory x_init t y) u_plan *
            pathDensity f x_init u_plan t n θ y
          ∂(Measure.pi fun _ : Fin (n + 1) => ν)) =
      fun θ =>
        (b_t θ * ∫ y : Fin (n + 1) → X,
            ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) +
          b_t θ * ℓ t x_init (u_plan t)) +
          ∑ m : Fin n, b_t θ *
            ∫ y : Fin (m.1 + 1) → X,
              ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
                pathDensity f x_init u_plan t m.1 θ y
              ∂(Measure.pi fun _ : Fin (m.1 + 1) => ν) := by
    ext θ
    rw [h_inner θ, mul_add, mul_add, Finset.mul_sum]
  have hθ_ab :
      Integrable (fun θ : Θ =>
        b_t θ * ∫ y : Fin (n + 1) → X,
            ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) +
          b_t θ * ℓ t x_init (u_plan t)) μ :=
    h_int_θ_phi.add (h_int_θ_init.mul_const _)
  have hθ_sum :
      Integrable (fun θ : Θ =>
        ∑ m : Fin n, b_t θ *
          ∫ y : Fin (m.1 + 1) → X,
            ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
              pathDensity f x_init u_plan t m.1 θ y
            ∂(Measure.pi fun _ : Fin (m.1 + 1) => ν)) μ :=
    integrable_finsetSum _ fun m _ => h_int_θ_stage m
  rw [houter, integral_add hθ_ab hθ_sum, integral_add h_int_θ_phi (h_int_θ_init.mul_const _),
    integral_mul_const, hb, one_mul, integral_finsetSum _ fun m _ => h_int_θ_stage m]
  rw [dualControlCost, h_collapse (t + n + 1)]
  simp_rw [h_collapse, stepMarginalCost]

/-- Collapse of `dualControlCost` equipped with the concrete `expectedBeliefPredictor`
(`eq:expected_belief`) to `stochasticMPCCost`. -/
theorem dualControl_expectedBelief_collapses [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) [SigmaFinite ν]
    {b_t : Θ → ℝ} {f : X → U → Θ → X → ℝ}
    (hb : ∫ θ, b_t θ ∂μ = 1)
    (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (x_init : X) (u_plan : ℕ → U) (t n : ℕ)
    (h_pos : ∀ m (y : Fin (m + 1) → X) θ,
      predictiveMarginal μ b_t f x_init u_plan t m y ≠ 0 ∨
        b_t θ * pathDensity f x_init u_plan t m θ y = 0)
    (h_int_y_phi : ∀ θ, Integrable (fun y : Fin (n + 1) → X =>
      ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y)
      (Measure.pi fun _ : Fin (n + 1) => ν))
    (h_int_y_stage : ∀ θ (m : Fin n) (j : ℕ) (hmj : m.1 ≤ j), j ≤ n →
      Integrable (fun y : Fin (j + 1) → X =>
        ℓ (t + m.1 + 1) (y ⟨m.1, Nat.lt_succ_of_le hmj⟩) (u_plan (t + m.1 + 1)) *
          pathDensity f x_init u_plan t j θ y)
        (Measure.pi fun _ : Fin (j + 1) => ν))
    (h_int_θ_phi : Integrable (fun θ => b_t θ * ∫ y : Fin (n + 1) → X,
      ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
      ∂(Measure.pi fun _ : Fin (n + 1) => ν)) μ)
    (h_int_θ_init : Integrable b_t μ)
    (h_int_θ_stage : ∀ m : Fin n, Integrable (fun θ => b_t θ *
      ∫ y : Fin (m.1 + 1) → X,
        ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
          pathDensity f x_init u_plan t m.1 θ y
        ∂(Measure.pi fun _ : Fin (m.1 + 1) => ν)) μ) :
    dualControlCost μ ν (expectedBeliefPredictor μ ν b_t f x_init t)
        f ϕ ℓ x_init u_plan t n =
      stochasticMPCCost μ ν b_t f ϕ ℓ x_init u_plan t n :=
  dualControl_collapses_to_stochasticMPC μ ν hb hf hf_meas ϕ ℓ x_init u_plan t n
    (expectedBeliefPredictor μ ν b_t f x_init t)
    (fun k => expectedBeliefPredictor_eq_prior μ ν hf hf_meas x_init u_plan t k h_pos)
    h_int_y_phi h_int_y_stage h_int_θ_phi h_int_θ_init h_int_θ_stage

/-- Non-vacuity witness for `dualControl_collapses_to_stochasticMPC`: on the 1D linear-Gaussian
prior `N(0, 1)` and transition `N(x + u + θ, 1)` with unit stage and terminal costs, every
integrability and normalization hypothesis holds jointly for all `x_init, u_plan, t, n`. -/
theorem nonvacuity_dualControlCollapse (x_init : ℝ) (u_plan : ℕ → ℝ) (t n : ℕ) :
    let b_t : ℝ → ℝ := gaussianPDFReal 0 1
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u θ x' => gaussianPDFReal (x + u + θ) 1 x'
    let ϕ : ℝ → ℝ := fun _ => 1
    let ℓ : ℕ → ℝ → ℝ → ℝ := fun _ _ _ => 1
    dualControlCost volume volume
        (expectedBeliefPredictor volume volume b_t f x_init t)
        f ϕ ℓ x_init u_plan t n =
      stochasticMPCCost volume volume b_t f ϕ ℓ x_init u_plan t n := by
  let b_t : ℝ → ℝ := gaussianPDFReal 0 1
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun x u θ x' => gaussianPDFReal (x + u + θ) 1 x'
  let ϕ : ℝ → ℝ := fun _ => 1
  let ℓ : ℕ → ℝ → ℝ → ℝ := fun _ _ _ => 1
  have hb : ∫ θ, b_t θ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hf : IsControlledMarkovDensity volume f :=
    (isControlledMarkovDensity_iff volume f).mpr
      ⟨fun x u θ =>
        (InformationTheory.isProbDensity_iff).mpr
          ⟨(measurable_gaussianPDFReal _ 1).aemeasurable, ae_of_all _ (gaussianPDFReal_nonneg _ 1),
            integrable_gaussianPDFReal _ 1, integral_gaussianPDFReal_eq_one _ one_ne_zero⟩,
        fun x u θ x' => gaussianPDFReal_nonneg _ 1 x'⟩
  have hf_meas : ∀ u θ, Measurable (fun p : ℝ × ℝ => f p.1 u θ p.2) := by
    intro u θ
    change Measurable fun p : ℝ × ℝ => gaussianPDFReal (p.1 + u + θ) 1 p.2
    unfold gaussianPDFReal
    fun_prop
  have hf_le : ∀ x u θ x', f x u θ x' ≤ (√(2 * π * (1 : ℝ≥0)))⁻¹ := by
    intro x u θ x'
    simp only [f, gaussianPDFReal_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity)))
  have hb_int : Integrable b_t := integrable_gaussianPDFReal 0 1
  have h_pos : ∀ m (y : Fin (m + 1) → ℝ) θ,
      predictiveMarginal volume b_t f x_init u_plan t m y ≠ 0 ∨
        b_t θ * pathDensity f x_init u_plan t m θ y = 0 := by
    intro m y _
    refine Or.inl ?_
    have hnn : ∀ ϑ, 0 < b_t ϑ * pathDensity f x_init u_plan t m ϑ y := by
      intro ϑ
      refine mul_pos (gaussianPDFReal_pos 0 1 ϑ one_ne_zero) ?_
      induction m with
      | zero =>
        rw [pathDensity_zero]
        exact gaussianPDFReal_pos _ 1 _ one_ne_zero
      | succ m ih =>
        rw [pathDensity_succ]
        exact mul_pos (ih _) (gaussianPDFReal_pos _ 1 _ one_ne_zero)
    have hmeas_ϑ : Measurable fun ϑ => b_t ϑ * pathDensity f x_init u_plan t m ϑ y := by
      refine (measurable_gaussianPDFReal 0 1).mul ?_
      clear hnn
      induction m with
      | zero =>
        simp_rw [pathDensity_zero]
        change Measurable fun ϑ => gaussianPDFReal (x_init + u_plan t + ϑ) 1 (y 0)
        unfold gaussianPDFReal; fun_prop
      | succ m ih =>
        simp_rw [pathDensity_succ]
        refine (ih _).mul ?_
        change Measurable fun ϑ =>
          gaussianPDFReal (y (Fin.last m).castSucc + u_plan (t + m + 1) + ϑ) 1
            (y (Fin.last (m + 1)))
        unfold gaussianPDFReal; fun_prop
    have hle_ϑ : ∀ ϑ, pathDensity f x_init u_plan t m ϑ y ≤
        (√(2 * π * (1 : ℝ≥0)))⁻¹ ^ (m + 1) := by
      intro ϑ
      clear hnn hmeas_ϑ
      induction m with
      | zero =>
        rw [pathDensity_zero, pow_one]
        exact hf_le _ _ _ _
      | succ m ih =>
        rw [pathDensity_succ, pow_succ]
        exact mul_le_mul (ih _) (hf_le _ _ _ _) (gaussianPDFReal_nonneg _ 1 _) (by positivity)
    have hint_ϑ : Integrable (fun ϑ => b_t ϑ * pathDensity f x_init u_plan t m ϑ y) := by
      let C : ℝ := (√(2 * π * (1 : ℝ≥0)))⁻¹ ^ (m + 1)
      refine (hb_int.const_mul C).mono' hmeas_ϑ.aestronglyMeasurable (ae_of_all _ fun ϑ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hnn ϑ), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hle_ϑ ϑ) (gaussianPDFReal_pos 0 1 ϑ one_ne_zero).le
    have hint_pos : 0 < ∫ ϑ, b_t ϑ * pathDensity f x_init u_plan t m ϑ y := by
      rw [integral_pos_iff_support_of_nonneg (fun ϑ => (hnn ϑ).le) hint_ϑ]
      have hsupp : Function.support (fun ϑ => b_t ϑ * pathDensity f x_init u_plan t m ϑ y) =
          Set.univ := Set.eq_univ_iff_forall.mpr fun ϑ => (hnn ϑ).ne'
      rw [hsupp]
      simp
    rw [predictiveMarginal_def]
    exact hint_pos.ne'
  refine dualControl_expectedBelief_collapses volume volume hb hf hf_meas ϕ ℓ x_init u_plan t n
    h_pos ?_ ?_ ?_ hb_int ?_
  · intro θ
    simpa [ϕ] using integrable_pathDensity volume hf hf_meas x_init u_plan t n θ
  · intro θ m j hmj _
    simpa [ℓ] using integrable_pathDensity volume hf hf_meas x_init u_plan t j θ
  · have h_one :
        (fun θ => b_t θ * ∫ y : Fin (n + 1) → ℝ,
          ϕ (y (Fin.last n)) * pathDensity f x_init u_plan t n θ y
          ∂(Measure.pi fun _ : Fin (n + 1) => volume)) = b_t := by
      ext θ
      simp [ϕ, integral_pathDensity_eq_one volume hf hf_meas x_init u_plan t n θ]
    rw [h_one]
    exact hb_int
  · intro m
    have h_one :
        (fun θ => b_t θ * ∫ y : Fin (m.1 + 1) → ℝ,
          ℓ (t + m.1 + 1) (y (Fin.last m.1)) (u_plan (t + m.1 + 1)) *
            pathDensity f x_init u_plan t m.1 θ y
          ∂(Measure.pi fun _ : Fin (m.1 + 1) => volume)) = b_t := by
      ext θ
      simp [ℓ, integral_pathDensity_eq_one volume hf hf_meas x_init u_plan t m.1 θ]
    rw [h_one]
    exact hb_int

/-- Causality of the Bayesian belief and optimal receding-horizon policy (`main.tex:426-428`,
Proposition): if two system executions `(x₁, u₁)` and `(x₂, u₂)` have identical observation history
up to time `t` (`x₁ s = x₂ s` for `s ≤ t` and `u₁ s = u₂ s` for `s < t`), then they induce the
exact same batch Bayesian posterior `b_t(θ)`. -/
theorem batchPosterior_eq_of_history_eq [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (t : ℕ) (x₁ x₂ : ℕ → X) (u₁ u₂ : ℕ → U)
    (hx : ∀ s ≤ t, x₁ s = x₂ s) (hu : ∀ s < t, u₁ s = u₂ s) :
    batchPosterior μ b₀ f t x₁ u₁ = batchPosterior μ b₀ f t x₂ u₂ := by
  have hunnorm :
      batchUnnormPosterior b₀ f t x₁ u₁ = batchUnnormPosterior b₀ f t x₂ u₂ := by
    ext θ
    cases t with
    | zero => rw [batchUnnormPosterior_zero, batchUnnormPosterior_zero]
    | succ t =>
      rw [batchUnnormPosterior_add_one, batchUnnormPosterior_add_one, historyLikelihood_def,
        historyLikelihood_def]
      congr 1
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [hx s (by omega), hu s hs, hx (s + 1) (by omega)]
  ext θ
  rw [batchPosterior_def, batchPosterior_def, hunnorm]

/-- Causality of the receding-horizon dual control problem (`main.tex:426-428`, Proposition) under
the canonical expected-posterior predictor `expectedBeliefPredictor` (`eq:expected_belief`):
any two trajectories with identical observation history up to `(x_t, u_{<t})` yield identical
`dualControlCost` across every candidate control plan `u_plan : ℕ → U`, so their minimizing
control plans coincide. -/
theorem dualControl_causal_policy [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (t n : ℕ)
    (x₁ x₂ : ℕ → X) (u₁ u₂ : ℕ → U)
    (hx : ∀ s ≤ t, x₁ s = x₂ s) (hu : ∀ s < t, u₁ s = u₂ s) :
    (∀ u_plan : ℕ → U,
      dualControlCost μ ν
        (expectedBeliefPredictor μ ν (batchPosterior μ b₀ f t x₁ u₁) f (x₁ t) t)
        f ϕ ℓ (x₁ t) u_plan t n =
      dualControlCost μ ν
        (expectedBeliefPredictor μ ν (batchPosterior μ b₀ f t x₂ u₂) f (x₂ t) t)
        f ϕ ℓ (x₂ t) u_plan t n) ∧
    (∀ u_opt : ℕ → U,
      IsMinOn (fun u_plan =>
        dualControlCost μ ν
          (expectedBeliefPredictor μ ν (batchPosterior μ b₀ f t x₁ u₁) f (x₁ t) t)
          f ϕ ℓ (x₁ t) u_plan t n) Set.univ u_opt ↔
      IsMinOn (fun u_plan =>
        dualControlCost μ ν
          (expectedBeliefPredictor μ ν (batchPosterior μ b₀ f t x₂ u₂) f (x₂ t) t)
          f ϕ ℓ (x₂ t) u_plan t n) Set.univ u_opt) := by
  have hb : batchPosterior μ b₀ f t x₁ u₁ = batchPosterior μ b₀ f t x₂ u₂ :=
    batchPosterior_eq_of_history_eq μ b₀ f t x₁ x₂ u₁ u₂ hx hu
  have hxt : x₁ t = x₂ t := hx t le_rfl
  refine ⟨fun u_plan => ?_, fun u_opt => ?_⟩
  · rw [hb, hxt]
  · rw [hb, hxt]

/-- Causality of the collapsed stochastic MPC objective (`prob:dual` = `prob:stoch` under
`dualControl_collapses_to_stochasticMPC`): any two trajectories with identical observation history
up to `(x_t, u_{<t})` induce identical `stochasticMPCCost` and identical `Set.univ` minimizers. -/
theorem stochasticMPC_causal_policy [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (t n : ℕ)
    (x₁ x₂ : ℕ → X) (u₁ u₂ : ℕ → U)
    (hx : ∀ s ≤ t, x₁ s = x₂ s) (hu : ∀ s < t, u₁ s = u₂ s) :
    (∀ u_plan : ℕ → U,
      stochasticMPCCost μ ν (batchPosterior μ b₀ f t x₁ u₁) f ϕ ℓ (x₁ t) u_plan t n =
      stochasticMPCCost μ ν (batchPosterior μ b₀ f t x₂ u₂) f ϕ ℓ (x₂ t) u_plan t n) ∧
    (∀ u_opt : ℕ → U,
      IsMinOn (fun u_plan =>
        stochasticMPCCost μ ν (batchPosterior μ b₀ f t x₁ u₁) f ϕ ℓ (x₁ t) u_plan t n)
        Set.univ u_opt ↔
      IsMinOn (fun u_plan =>
        stochasticMPCCost μ ν (batchPosterior μ b₀ f t x₂ u₂) f ϕ ℓ (x₂ t) u_plan t n)
        Set.univ u_opt) := by
  have hb : batchPosterior μ b₀ f t x₁ u₁ = batchPosterior μ b₀ f t x₂ u₂ :=
    batchPosterior_eq_of_history_eq μ b₀ f t x₁ x₂ u₁ u₂ hx hu
  have hxt : x₁ t = x₂ t := hx t le_rfl
  refine ⟨fun u_plan => ?_, fun u_opt => ?_⟩
  · rw [hb, hxt]
  · rw [hb, hxt]

end DualControlProblem

end Papers.arxiv_2502_09918
