module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2501_11077.ModelATrajectory
public import Papers.arxiv_2501_11077.Parameters

import Mathlib.Probability.Martingale.Convergence
import Papers.arxiv_2501_11077.GammaAsymptotics
import Papers.arxiv_2501_11077.MartingaleTool
import Papers.arxiv_2501_11077.StepRecursion
import Papers.arxiv_2501_11077.StepSecondMoment

/-!
# Extremal Parameter Regimes and Limiting Degree Distribution in Model A

Asymptotic behavior of Model A in the extremal parameter regimes where exact almost-sure or
in-probability limits hold (`arXiv:2501.11077v1`, under standard Lean axioms):

1. **Pathwise extremal regimes (`q = 0`, `p = 1` boundary, and Remark 3.3(3)–(4))**:
   pure-deletion (`q = 0`) linear isolated-vertex growth `m - m₀ ≤ N_{m,0}`, the sharp repaired
   almost-sure limit `N_{m,0} / m → 1` together with refutation of `N_{m,0} / m → 0`, the `p = 1`
   boundary limit `N_{m,0} / m → 1` when `q = 0 ∨ r = 0`, almost-sure vanishing `N_{m,0} / m → 0`
   at `q = r = 1`, and initial-graph sensitivity (`G₀ = ⊥` vs. `G₀ = ⊤`) at `p = 0, q = 1, r = 0`.
2. **Proposition 3.5 (`p = 0, q = 1`)**: martingale scaling limit of `m^{-(1 - 2r)} N_{m,0}`,
   uniform expectation bound `E[N_{m,0}] ≤ C m^{1 - 2r}`, bounded expectation for `1 / 2 ≤ r ≤ 1`,
   and convergence `N_{m,0} / m → 0` in probability for `0 < r ≤ 1`.
3. **Theorem 3.6 (`p = 1, q = 1`)**: almost-sure convergence `N_{m,k} / m → ddLimitingDist r k`
   simultaneously for all `k ≥ 0` when `0 ≤ r ≤ 1`, together with the geometric specialization
   `ddLimitingDist 1 k = 2^{-k}` (`k ≥ 1`) at `r = 1`.

## Main declarations

* Pure deletion (`q = 0`), `p = 1` boundary, and Remark 3.3(3)–(4):
  `Papers.«arxiv-2501.11077».ae_sub_le_modelADegreeCount_zero_of_q_eq_zero`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero`,
  `Papers.«arxiv-2501.11077».not_ae_tendsto_modelADegreeCount_zero_div_zero_of_q_eq_zero`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_zero_div_of_p_eq_one`,
  `Papers.«arxiv-2501.11077».ae_modelADegreeCount_zero_le_of_q_eq_one_r_eq_one`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_zero_div_of_q_eq_one_r_eq_one`,
  `Papers.«arxiv-2501.11077».ae_modelADegreeCount_bot_zero_of_zero_one_zero`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_bot_zero_div_of_zero_one_zero`,
  `Papers.«arxiv-2501.11077».ae_pred_le_vertexDegree_top_of_zero_one_zero`,
  `Papers.«arxiv-2501.11077».ae_modelADegreeCount_top_zero_of_zero_one_zero`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_top_zero_div_of_zero_one_zero`.
* Proposition 3.5 (`p = 0, q = 1`):
  `Papers.«arxiv-2501.11077».exists_ae_tendsto_rpow_mul_modelADegreeCount_zero`,
  `Papers.«arxiv-2501.11077».exists_integral_modelADegreeCount_zero_le_rpow_of_zero_one`,
  `Papers.«arxiv-2501.11077».exists_integral_modelADegreeCount_zero_le_of_half_le`,
  `Papers.«arxiv-2501.11077».tendstoInMeasure_modelADegreeCount_zero_div_of_zero_one`.
* Theorem 3.6 (`p = 1, q = 1`):
  `Papers.«arxiv-2501.11077».ddLimitingDist_one_left`,
  `Papers.«arxiv-2501.11077».ae_forall_tendsto_modelADegreeCount_div_ddLimitingDist`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelADegreeCount_div_ddLimitingDist`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 3 prose on `q = 0` (lines 257–258:
  `ae_sub_le_modelADegreeCount_zero_of_q_eq_zero`,
  `ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero`,
  `not_ae_tendsto_modelADegreeCount_zero_div_zero_of_q_eq_zero`), Remark 3.3(3)–(4)
  (lines 310–318: `ae_modelADegreeCount_zero_le_of_q_eq_one_r_eq_one`,
  `ae_tendsto_modelADegreeCount_zero_div_of_q_eq_one_r_eq_one`,
  `ae_modelADegreeCount_bot_zero_of_zero_one_zero`,
  `ae_tendsto_modelADegreeCount_bot_zero_div_of_zero_one_zero`,
  `ae_pred_le_vertexDegree_top_of_zero_one_zero`,
  `ae_modelADegreeCount_top_zero_of_zero_one_zero`,
  `ae_tendsto_modelADegreeCount_top_zero_div_of_zero_one_zero`), and the `p = 1` boundary
  discussion (line 344: `ae_tendsto_modelADegreeCount_zero_div_of_p_eq_one`).
* Proposition 3.5 (`\label{prop:modelB}`, lines 357–360, proof lines 816–844):
  `exists_ae_tendsto_rpow_mul_modelADegreeCount_zero`,
  `exists_integral_modelADegreeCount_zero_le_rpow_of_zero_one` (`\eqref{eq:MGmean}`, line 840),
  `exists_integral_modelADegreeCount_zero_le_of_half_le`, and
  `tendstoInMeasure_modelADegreeCount_zero_div_of_zero_one`.
* Theorem 3.6 (`\label{thm: pq1case}`, lines 367–380, proof lines 846–899):
  `ddLimitingDist_one_left` (line 379),
  `ae_forall_tendsto_modelADegreeCount_div_ddLimitingDist`, and
  `ae_tendsto_modelADegreeCount_div_ddLimitingDist`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Deterministic ratio-limit helpers and pathwise extremal regimes -/

private lemma ite_propDecidable_eq_zero {P : Prop} (hP : P) :
    @ite ℝ P (Classical.propDecidable P) 0 1 = 0 := by
  split_ifs; rfl

private lemma tendsto_div_one_of_sub_le {m₀ : ℕ} {a : ℕ → ℕ}
    (hlo : ∀ m ≥ m₀, m - m₀ ≤ a m) (hhi : ∀ m ≥ m₀, a m ≤ m) :
    Tendsto (fun m : ℕ ↦ (a m : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  have hlow_lim : Tendsto (fun m : ℕ ↦ 1 - (m₀ : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
    have hm₀ : m₀ ≤ m := (le_max_left m₀ 1).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right m₀ 1).trans hm)
    have hsub : (m : ℝ) - (m₀ : ℝ) ≤ (a m : ℝ) := by
      rw [← Nat.cast_sub hm₀]; exact_mod_cast hlo m hm₀
    calc 1 - (m₀ : ℝ) / (m : ℝ)
        = ((m : ℝ) - (m₀ : ℝ)) / (m : ℝ) := by rw [sub_div, div_self hm_pos.ne']
      _ ≤ (a m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hsub hm_pos.le
  · filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
    have hm₀ : m₀ ≤ m := (le_max_left m₀ 1).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right m₀ 1).trans hm)
    exact (div_le_one hm_pos).mpr (by exact_mod_cast hhi m hm₀)

private lemma tendsto_div_zero_of_le_const {m₀ B : ℕ} {a : ℕ → ℕ}
    (hle : ∀ m ≥ m₀, a m ≤ B) :
    Tendsto (fun m : ℕ ↦ (a m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hup_lim : Tendsto (fun m : ℕ ↦ (B : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
  have hm₀ : m₀ ≤ m := (le_max_left m₀ 1).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right m₀ 1).trans hm)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle m hm₀) hm_pos.le

private lemma ae_sub_le_modelADegreeCount_zero_of_step {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀))
    (hstep : ∀ n ≥ m₀, ∀ G : SimpleGraph (Fin n),
      modelAStepExpectation p q r G (fun H ↦
        @ite ℝ (degreeCount G 0 + 1 ≤ degreeCount H 0) (Classical.propDecidable _) 0 1) = 0) :
    ∀ᵐ ω ∂modelAMeasure m₀ p q r, ∀ m ≥ m₀, m - m₀ ≤ modelADegreeCount G₀ m 0 ω := by
  filter_upwards [ae_forall_modelAGraph_step hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (fun _ G H ↦ degreeCount G 0 + 1 ≤ degreeCount H 0) hstep] with ω hω m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have htr := hω (n + 1) (by omega)
    rw [degreeCount_castFinGraph, degreeCount_modelAGraph (by omega),
      degreeCount_modelAGraph (by omega)] at htr
    simp only [Nat.add_sub_cancel] at htr; omega

/-- In Model A with `q = 0`, `1 ≤ m₀`, `0 ≤ p ≤ 1`, and `0 ≤ r ≤ 1`, for every initial graph
`G₀` almost surely `m - m₀ ≤ modelADegreeCount G₀ m 0 ω` for all `m ≥ m₀`. -/
theorem ae_sub_le_modelADegreeCount_zero_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ p 0 r, ∀ m ≥ m₀, m - m₀ ≤ modelADegreeCount G₀ m 0 ω := by
  refine ae_sub_le_modelADegreeCount_zero_of_step hm₀ hp₀ hp₁ le_rfl zero_le_one hr₀ hr₁ G₀
    fun n _ G ↦ ?_
  rw [modelAStepExpectation_zero_q]
  simp_rw [fun v ↦ ite_propDecidable_eq_zero (add_one_le_degreeCount_delAddStepGraph_zero G v)]
  simp

/-- In Model A with `q = 0`, `1 ≤ m₀`, `0 ≤ p ≤ 1`, and `0 ≤ r ≤ 1`, for every initial graph
`G₀` the isolated-vertex proportion `(modelADegreeCount G₀ m 0 ω : ℝ) / m` converges almost
surely to `1` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ p 0 r,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  filter_upwards [ae_sub_le_modelADegreeCount_zero_of_q_eq_zero hm₀ hp₀ hp₁ hr₀ hr₁ G₀] with ω hω
  exact tendsto_div_one_of_sub_le hω fun m hm ↦ modelADegreeCount_le hm G₀ 0 ω

/-- In Model A with `q = 0`, `1 ≤ m₀`, `0 ≤ p ≤ 1`, and `0 ≤ r ≤ 1`, for every initial graph
`G₀` the isolated-vertex proportion `(modelADegreeCount G₀ m 0 ω : ℝ) / m` does not converge
almost surely to `0` as `m → ∞`. -/
theorem not_ae_tendsto_modelADegreeCount_zero_div_zero_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    ¬ (∀ᵐ ω ∂modelAMeasure m₀ p 0 r,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (𝓝 0)) := by
  intro h0
  have h1 := ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero hm₀ hp₀ hp₁ hr₀ hr₁ G₀
  have _ : NeBot (ae (modelAMeasure m₀ p 0 r)) :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω, hω1, hω0⟩ := (h1.and h0).exists
  exact one_ne_zero (tendsto_nhds_unique hω1 hω0)

private lemma ae_sub_le_modelADegreeCount_zero_of_p_eq_one_r_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ 1 q 0, ∀ m ≥ m₀, m - m₀ ≤ modelADegreeCount G₀ m 0 ω := by
  refine ae_sub_le_modelADegreeCount_zero_of_step hm₀ zero_le_one le_rfl hq₀ hq₁ le_rfl
    zero_le_one G₀ fun n _ G ↦ ?_
  let f : SimpleGraph (Fin (n + 1)) → ℝ := fun H ↦
    @ite ℝ (degreeCount G 0 + 1 ≤ degreeCount H 0) (Classical.propDecidable _) 0 1
  have hdel : ∀ v : Fin n, f (delAddStepGraph G v) = 0 :=
    fun v ↦ ite_propDecidable_eq_zero (add_one_le_degreeCount_delAddStepGraph_zero G v)
  have hdup0 : ∀ v : Fin n, f (dupDivStepGraph G v false (fun _ ↦ false)) = 0 :=
    fun v ↦ ite_propDecidable_eq_zero (degreeCount_dupDivStepGraph_false_false_zero G v).symm.le
  have hdup : dupDivExpectation 1 0 G f = 0 := by
    rw [dupDivExpectation_def]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_mul, sub_zero, one_mul,
      zero_add, dupDivNbrWeight_one, ite_mul]
    simp [Finset.sum_ite_eq', hdup0]
  change modelAStepExpectation 1 q 0 G f = 0
  rw [modelAStepExpectation_def, hdup]; simp [hdel]

/-- In Model A with `p = 1`, `1 ≤ m₀`, `0 ≤ q ≤ 1`, `0 ≤ r ≤ 1`, and `q = 0 ∨ r = 0`, for
every initial graph `G₀` the isolated-vertex proportion `(modelADegreeCount G₀ m 0 ω : ℝ) / m`
converges almost surely to `1` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_zero_div_of_p_eq_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {q r : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hqr : q = 0 ∨ r = 0) (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ 1 q r,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  rcases hqr with rfl | rfl
  · exact ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero hm₀ zero_le_one le_rfl hr₀ hr₁ G₀
  · filter_upwards [ae_sub_le_modelADegreeCount_zero_of_p_eq_one_r_eq_zero hm₀ hq₀ hq₁ G₀]
      with ω hω
    exact tendsto_div_one_of_sub_le hω fun m hm ↦ modelADegreeCount_le hm G₀ 0 ω

/-- In Model A with `q = 1`, `r = 1`, `1 ≤ m₀`, and `0 ≤ p ≤ 1`, for every initial graph `G₀`
almost surely `modelADegreeCount G₀ m 0 ω ≤ degreeCount G₀ 0` for all `m ≥ m₀`. -/
theorem ae_modelADegreeCount_zero_le_of_q_eq_one_r_eq_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ p 1 1, ∀ m ≥ m₀,
      modelADegreeCount G₀ m 0 ω ≤ degreeCount G₀ 0 := by
  have hstep : ∀ n ≥ m₀, ∀ G : SimpleGraph (Fin n),
      modelAStepExpectation p 1 1 G (fun H ↦
        @ite ℝ (degreeCount H 0 ≤ degreeCount G 0) (Classical.propDecidable _) 0 1) = 0 := by
    intro n _ G
    rw [modelAStepExpectation_one_one]
    simp_rw [fun v keepNbr ↦
      ite_propDecidable_eq_zero (degreeCount_dupDivStepGraph_true_zero_le G v keepNbr)]
    simp
  filter_upwards [ae_forall_modelAGraph_step hm₀ hp₀ hp₁ zero_le_one le_rfl zero_le_one le_rfl G₀
    (fun _ G H ↦ degreeCount H 0 ≤ degreeCount G 0) hstep] with ω hω m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have htr := hω (n + 1) (by omega)
    rw [degreeCount_castFinGraph, degreeCount_modelAGraph (by omega),
      degreeCount_modelAGraph (by omega)] at htr
    simp only [Nat.add_sub_cancel] at htr; exact htr.trans ih

/-- In Model A with `q = 1`, `r = 1`, `1 ≤ m₀`, and `0 ≤ p ≤ 1`, for every initial graph `G₀`
the isolated-vertex proportion `(modelADegreeCount G₀ m 0 ω : ℝ) / m` converges almost surely
to `0` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_zero_div_of_q_eq_one_r_eq_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ p 1 1,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  filter_upwards [ae_modelADegreeCount_zero_le_of_q_eq_one_r_eq_one hm₀ hp₀ hp₁ G₀] with ω hω
  exact tendsto_div_zero_of_le_const hω

private lemma ae_forall_step_zero_one_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0, ∀ (m : ℕ) (hm : m₀ + 1 ≤ m),
      ∃ v : Fin (m - 1),
        castFinGraph (by omega : m = m - 1 + 1) (modelAGraph G₀ m (by omega) ω) =
          dupDivStepGraph (modelAGraph G₀ (m - 1) (by omega) ω) v false (fun _ ↦ true) := by
  refine ae_forall_modelAGraph_step hm₀ le_rfl zero_le_one zero_le_one le_rfl le_rfl
    zero_le_one G₀ (fun n G H ↦ ∃ v : Fin n, H = dupDivStepGraph G v false (fun _ ↦ true)) ?_
  intro n _ G
  rw [modelAStepExpectation_one_zero]
  simp only [dupDivNbrWeight_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp_rw [fun v : Fin n ↦ ite_propDecidable_eq_zero
    (P := ∃ u : Fin n, dupDivStepGraph G v false (fun _ ↦ true) =
      dupDivStepGraph G u false (fun _ ↦ true)) ⟨v, rfl⟩]
  simp

private lemma vertexDegree_dupDivStepGraph_false_true_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ u : Fin n, vertexDegree G u = 0) (v : Fin n) (w : Fin (n + 1)) :
    vertexDegree (dupDivStepGraph G v false (fun _ ↦ true)) w = 0 := by
  refine Fin.lastCases ?_ (fun u ↦ ?_) w
  · simp only [vertexDegree_dupDivStepGraph_last, Bool.false_eq_true, ↓reduceIte, zero_add,
      and_true]
    rw [show {u : Fin n | G.Adj v u} = G.neighborSet v from rfl, ← vertexDegree_def, hG v]
  · by_cases huv : u = v
    · subst huv; simp [hG u]
    · have hnot : ¬ G.Adj v u := (vertexDegree_eq_zero_iff G v).mp (hG v) u
      rw [vertexDegree_dupDivStepGraph_castSucc_of_not_adj G false _ huv hnot, hG u]

private lemma le_vertexDegree_dupDivStepGraph_false_true {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ u : Fin n, d ≤ vertexDegree G u) (v : Fin n) (w : Fin (n + 1)) :
    d ≤ vertexDegree (dupDivStepGraph G v false (fun _ ↦ true)) w := by
  refine Fin.lastCases ?_ (fun u ↦ ?_) w
  · rw [vertexDegree_dupDivStepGraph_last]
    have hset : {u : Fin n | G.Adj v u ∧ true = true} = G.neighborSet v := by ext u; simp
    rw [hset, ← vertexDegree_def]; exact le_trans (hG v) (by omega)
  · by_cases huv : u = v
    · subst huv; simp [hG u]
    · by_cases hvu : G.Adj v u
      · rw [vertexDegree_dupDivStepGraph_castSucc_of_adj G false _ hvu]
        exact le_trans (hG u) (by omega)
      · rw [vertexDegree_dupDivStepGraph_castSucc_of_not_adj G false _ huv hvu]; exact hG u

/-- In Model A with `p = 0`, `q = 1`, and `r = 0` starting from the empty graph `⊥` on `Fin m₀`
(`1 ≤ m₀`), almost surely `modelADegreeCount ⊥ m 0 ω = m` for all `m ≥ m₀`. -/
theorem ae_modelADegreeCount_bot_zero_of_zero_one_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0, ∀ m ≥ m₀,
      modelADegreeCount (⊥ : SimpleGraph (Fin m₀)) m 0 ω = m := by
  filter_upwards [ae_forall_step_zero_one_zero hm₀ ⊥] with ω hω
  have hdeg : ∀ (m : ℕ) (hm : m₀ ≤ m) (w : Fin m),
      vertexDegree (modelAGraph (⊥ : SimpleGraph (Fin m₀)) m hm ω) w = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro w; simp
    | succ n _ ih =>
      intro w
      obtain ⟨v, hv⟩ := hω (n + 1) (by omega)
      have hcast := congrArg (fun H ↦ vertexDegree H w) hv
      simp only [vertexDegree_castFinGraph, Fin.cast_refl, id_eq] at hcast
      rw [hcast]; exact vertexDegree_dupDivStepGraph_false_true_eq_zero ih v w
  intro m hm
  rw [← degreeCount_modelAGraph hm, degreeCount_eq_sum_ite]; simp [hdeg m hm]

/-- In Model A with `p = 0`, `q = 1`, and `r = 0` starting from the empty graph `⊥` on `Fin m₀`
(`1 ≤ m₀`), the isolated-vertex proportion `(modelADegreeCount ⊥ m 0 ω : ℝ) / m` converges
almost surely to `1` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_bot_zero_div_of_zero_one_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount (⊥ : SimpleGraph (Fin m₀)) m 0 ω : ℝ) / (m : ℝ))
        atTop (𝓝 1) := by
  filter_upwards [ae_modelADegreeCount_bot_zero_of_zero_one_zero hm₀] with ω hω
  exact tendsto_div_one_of_sub_le (fun m hm ↦ by rw [hω m hm]; omega) (fun m hm ↦ by rw [hω m hm])

/-- In Model A with `p = 0`, `q = 1`, and `r = 0` starting from the complete graph `⊤` on
`Fin m₀` (`1 ≤ m₀`), almost surely every vertex `w : Fin m` of `modelAGraph ⊤ m hm ω` (`m ≥ m₀`)
has degree at least `m₀ - 1`. -/
theorem ae_pred_le_vertexDegree_top_of_zero_one_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0, ∀ (m : ℕ) (hm : m₀ ≤ m) (w : Fin m),
      m₀ - 1 ≤ vertexDegree (modelAGraph (⊤ : SimpleGraph (Fin m₀)) m hm ω) w := by
  filter_upwards [ae_forall_step_zero_one_zero hm₀ ⊤] with ω hω m hm
  induction m, hm using Nat.le_induction with
  | base => intro w; simp
  | succ n _ ih =>
    intro w
    obtain ⟨v, hv⟩ := hω (n + 1) (by omega)
    have hcast := congrArg (fun H ↦ vertexDegree H w) hv
    simp only [vertexDegree_castFinGraph, Fin.cast_refl, id_eq] at hcast
    rw [hcast]; exact le_vertexDegree_dupDivStepGraph_false_true ih v w

/-- In Model A with `p = 0`, `q = 1`, and `r = 0` starting from the complete graph `⊤` on
`Fin m₀` with `2 ≤ m₀`, almost surely `modelADegreeCount ⊤ m 0 ω = 0` for all `m ≥ m₀`. -/
theorem ae_modelADegreeCount_top_zero_of_zero_one_zero {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0, ∀ m ≥ m₀,
      modelADegreeCount (⊤ : SimpleGraph (Fin m₀)) m 0 ω = 0 := by
  filter_upwards [ae_pred_le_vertexDegree_top_of_zero_one_zero (by omega : 1 ≤ m₀)] with ω hω m hm
  rw [← degreeCount_modelAGraph hm, degreeCount_eq_sum_ite]
  refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun hdeg ↦ ?_
  have hge := hω m hm w; omega

/-- In Model A with `p = 0`, `q = 1`, and `r = 0` starting from the complete graph `⊤` on
`Fin m₀` with `2 ≤ m₀`, the isolated-vertex proportion `(modelADegreeCount ⊤ m 0 ω : ℝ) / m`
converges almost surely to `0` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_top_zero_div_of_zero_one_zero {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    ∀ᵐ ω ∂modelAMeasure m₀ 0 1 0,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount (⊤ : SimpleGraph (Fin m₀)) m 0 ω : ℝ) / (m : ℝ))
        atTop (𝓝 0) := by
  filter_upwards [ae_modelADegreeCount_top_zero_of_zero_one_zero hm₀] with ω hω
  exact tendsto_div_zero_of_le_const (B := 0) fun m hm ↦ (hω m hm).le

/-! ### 2. Martingale scaling regime at `p = 0, q = 1` -/

private def zeroOneWeight (m₁ : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico m₁ (m₁ + n), (1 + (1 - 2 * r) / (k : ℝ))⁻¹

private lemma zeroOneFactor_pos {m₁ k : ℕ} {r : ℝ} (hm₁ : 2 ≤ m₁) (hk : m₁ ≤ k) (hr₁ : r ≤ 1) :
    0 < 1 + (1 - 2 * r) / (k : ℝ) := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm₁.trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have heq : 1 + (1 - 2 * r) / (k : ℝ) = ((k : ℝ) + (1 - 2 * r)) / (k : ℝ) := by
    field_simp [hk_pos.ne']
  rw [heq]; exact div_pos (by linarith) hk_pos

private lemma zeroOneWeight_pos {m₁ : ℕ} {r : ℝ} (hm₁ : 2 ≤ m₁) (hr₁ : r ≤ 1) (n : ℕ) :
    0 < zeroOneWeight m₁ r n :=
  Finset.prod_pos fun _ hk ↦ inv_pos.mpr (zeroOneFactor_pos hm₁ (Finset.mem_Ico.mp hk).1 hr₁)

private lemma zeroOneWeight_zero (m₁ : ℕ) (r : ℝ) : zeroOneWeight m₁ r 0 = 1 := by
  simp [zeroOneWeight]

private lemma zeroOneWeight_succ_mul {m₁ : ℕ} {r : ℝ} (hm₁ : 2 ≤ m₁) (hr₁ : r ≤ 1) (n : ℕ) :
    zeroOneWeight m₁ r (n + 1) * (1 + (1 - 2 * r) / ((m₁ + n : ℕ) : ℝ)) =
      zeroOneWeight m₁ r n := by
  have hfac_ne : 1 + (1 - 2 * r) / ((m₁ + n : ℕ) : ℝ) ≠ 0 :=
    (zeroOneFactor_pos hm₁ (Nat.le_add_right m₁ n) hr₁).ne'
  dsimp [zeroOneWeight]
  rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right m₁ n),
    inv_mul_cancel_right₀ hfac_ne]

private lemma zeroOneWeight_eq_gamma {m₁ m : ℕ} {r : ℝ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m)
    (hr₁ : r ≤ 1) :
    zeroOneWeight m₁ r (m - m₁) =
      (Real.Gamma ((m₁ : ℝ) + (1 - 2 * r)) / Real.Gamma m₁) *
        (Real.Gamma ((m : ℝ) + (1 - 2 * r)) / Real.Gamma m)⁻¹ := by
  have ha : 0 < (m₁ : ℝ) + (1 - 2 * r) := by
    have : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
    linarith
  dsimp [zeroOneWeight]
  rw [Nat.add_sub_of_le hm, Finset.prod_inv_distrib,
    prod_one_add_div_eq_gamma (by omega : 1 ≤ m₁) hm ha, inv_div, inv_div]
  ring

private def shiftedFiltration (m₀ m₁ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ddTrajSpace m₀)) where
  seq n := ddFiltration m₀ (m₁ + n)
  mono' _ _ h := (ddFiltration m₀).mono (Nat.add_le_add_left h m₁)
  le' n := (ddFiltration m₀).le (m₁ + n)

private def zeroOneMartingale {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (r : ℝ) (n : ℕ)
    (ω : ddTrajSpace m₀) : ℝ :=
  zeroOneWeight (max m₀ 2) r n * (modelADegreeCount G₀ (max m₀ 2 + n) 0 ω : ℝ)

private lemma martingale_zeroOneMartingale {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    Martingale (zeroOneMartingale G₀ r) (shiftedFiltration m₀ (max m₀ 2))
      (modelAMeasure m₀ 0 1 r) := by
  let m₁ := max m₀ 2
  let μ := modelAMeasure m₀ 0 1 r
  have hm₁_ge2 : 2 ≤ m₁ := le_max_right m₀ 2
  have hadp : StronglyAdapted (shiftedFiltration m₀ m₁) (zeroOneMartingale G₀ r) :=
    fun n ↦ stronglyMeasurable_const.mul (stronglyAdapted_modelADegreeCount G₀ 0 (m₁ + n))
  have hint : ∀ n, Integrable (zeroOneMartingale G₀ r n) μ :=
    fun n ↦ (integrable_modelADegreeCount G₀ (m₁ + n) 0 μ).const_mul _
  refine martingale_nat hadp hint fun n ↦ ?_
  have hsmul : zeroOneMartingale G₀ r (n + 1) = zeroOneWeight m₁ r (n + 1) •
      (fun ω ↦ (modelADegreeCount G₀ (m₁ + (n + 1)) 0 ω : ℝ)) := rfl
  change zeroOneMartingale G₀ r n =ᵐ[μ]
    μ[zeroOneMartingale G₀ r (n + 1) | ddFiltration m₀ (m₁ + n)]
  have hsub : m₁ + (n + 1) - 1 = m₁ + n := by omega
  rw [hsmul, ← hsub]
  refine ((condExp_smul (zeroOneWeight m₁ r (n + 1)) _ _).trans ?_).symm
  filter_upwards [condExp_modelADegreeCount_succ hm₀ (by omega : m₀ + 1 ≤ m₁ + (n + 1))
    le_rfl zero_le_one zero_le_one le_rfl hr₀ hr₁ G₀ 0] with ω hω
  simp only [μ, Pi.smul_apply, smul_eq_mul]
  rw [hω, modelAStepExpectation_zero_one_degreeCount_zero (by omega : 1 ≤ m₁ + (n + 1) - 1) r,
    degreeCount_modelAGraph (by omega : m₀ ≤ m₁ + (n + 1) - 1), hsub, ← mul_assoc,
    zeroOneWeight_succ_mul hm₁_ge2 hr₁ n]
  rfl

private lemma integral_zeroOneMartingale_le {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (n : ℕ) :
    ∫ ω, zeroOneMartingale G₀ r n ω ∂modelAMeasure m₀ 0 1 r ≤ ((max m₀ 2 : ℕ) : ℝ) := by
  let m₁ := max m₀ 2
  let μ := modelAMeasure m₀ 0 1 r
  have hM := martingale_zeroOneMartingale hm₀ hr₀ hr₁ G₀
  have heq (k : ℕ) : ∫ ω, zeroOneMartingale G₀ r k ω ∂μ = ∫ ω, zeroOneMartingale G₀ r 0 ω ∂μ := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [← integral_condExp ((shiftedFiltration m₀ m₁).le j),
        integral_congr_ae (hM.condExp_ae_eq (Nat.le_succ j)), ih]
  rw [heq n]
  have hle : ∀ ω, zeroOneMartingale G₀ r 0 ω ≤ (m₁ : ℝ) := fun ω ↦ by
    dsimp [zeroOneMartingale]; rw [zeroOneWeight_zero, one_mul]
    exact_mod_cast modelADegreeCount_le (le_max_left m₀ 2) G₀ 0 ω
  calc ∫ ω, zeroOneMartingale G₀ r 0 ω ∂μ
      ≤ ∫ _, (m₁ : ℝ) ∂μ := integral_mono (hM.integrable 0) (integrable_const _) hle
    _ = (m₁ : ℝ) := by simp [measureReal_def]

/-- In Model A with `p = 0`, `q = 1`, `1 ≤ m₀`, and `0 ≤ r ≤ 1`, for every initial graph `G₀`
there exists a finite-valued random variable `L` such that
`(m : ℝ) ^ (-(1 - 2 * r)) * modelADegreeCount G₀ m 0 ω` converges almost surely to `L ω` as
`m → ∞`. -/
theorem exists_ae_tendsto_rpow_mul_modelADegreeCount_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ L : ddTrajSpace m₀ → ℝ, ∀ᵐ ω ∂modelAMeasure m₀ 0 1 r,
      Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 - 2 * r)) * (modelADegreeCount G₀ m 0 ω : ℝ))
        atTop (𝓝 (L ω)) := by
  let m₁ := max m₀ 2
  let μ := modelAMeasure m₀ 0 1 r
  let a := 1 - 2 * r
  let ℱ' := shiftedFiltration m₀ m₁
  have hm₁_ge2 : 2 ≤ m₁ := le_max_right m₀ 2
  have ha : 0 < (m₁ : ℝ) + a := by linarith [show (2 : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast hm₁_ge2]
  have hM := martingale_zeroOneMartingale hm₀ hr₀ hr₁ G₀
  let R : ℝ≥0 := (ENNReal.ofReal (m₁ : ℝ)).toNNReal
  have hbdd : ∀ n, eLpNorm (zeroOneMartingale G₀ r n) 1 μ ≤ (R : ℝ≥0∞) := fun n ↦ by
    have hint := hM.integrable n
    have hnorm : ∫ ω, ‖zeroOneMartingale G₀ r n ω‖ ∂μ ≤ (m₁ : ℝ) := by
      have heq : (fun ω ↦ ‖zeroOneMartingale G₀ r n ω‖) = zeroOneMartingale G₀ r n :=
        funext fun ω ↦ Real.norm_of_nonneg
          (mul_nonneg (zeroOneWeight_pos hm₁_ge2 hr₁ n).le (Nat.cast_nonneg _))
      rw [heq]; exact integral_zeroOneMartingale_le hm₀ hr₀ hr₁ G₀ n
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      show (R : ℝ≥0∞) = ENNReal.ofReal (m₁ : ℝ) from ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_le_ofReal hnorm
  let κ := Real.Gamma ((m₁ : ℝ) + a) / Real.Gamma m₁
  have hκ_ne : κ ≠ 0 :=
    (div_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos (by positivity))).ne'
  refine ⟨fun ω ↦ κ⁻¹ * ℱ'.limitProcess (zeroOneMartingale G₀ r) μ ω, ?_⟩
  have hgam : Tendsto
      (fun m : ℕ ↦ κ⁻¹ * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m * (m : ℝ) ^ (-a)))
      atTop (𝓝 κ⁻¹) := by
    simpa using (tendsto_gamma_add_div_gamma_mul_rpow a).const_mul κ⁻¹
  filter_upwards [hM.submartingale.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le hbdd) ENNReal.coe_lt_top)] with ω hω
  have hshift : Tendsto (fun m : ℕ ↦ zeroOneMartingale G₀ r (m - m₁) ω)
      atTop (𝓝 (ℱ'.limitProcess (zeroOneMartingale G₀ r) μ ω)) :=
    (tendsto_add_atTop_iff_nat m₁).mp (by simpa only [Nat.add_sub_cancel] using hω)
  refine (hgam.mul hshift).congr' ?_
  filter_upwards [eventually_ge_atTop m₁] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hm)
  have hma_pos : 0 < (m : ℝ) + a := by linarith [show (m₁ : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hm]
  have hGm_ne : Real.Gamma ((m : ℝ) + a) / Real.Gamma m ≠ 0 :=
    (div_pos (Real.Gamma_pos_of_pos hma_pos) (Real.Gamma_pos_of_pos hm_pos)).ne'
  dsimp [zeroOneMartingale]
  rw [zeroOneWeight_eq_gamma hm₁_ge2 hm hr₁, Nat.add_sub_of_le hm]
  change κ⁻¹ * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m * (m : ℝ) ^ (-a)) *
      (κ * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m)⁻¹ * (modelADegreeCount G₀ m 0 ω : ℝ)) =
    (m : ℝ) ^ (-a) * (modelADegreeCount G₀ m 0 ω : ℝ)
  field_simp [hκ_ne, hGm_ne]

/-- In Model A with `p = 0`, `q = 1`, `1 ≤ m₀`, and `0 ≤ r ≤ 1`, for every initial graph `G₀`
there exists `C > 0` such that the expected isolated-vertex count satisfies
`∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ 0 1 r ≤ C * (m : ℝ) ^ (1 - 2 * r)` for
all `m ≥ m₀`. -/
theorem exists_integral_modelADegreeCount_zero_le_rpow_of_zero_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ 0 1 r ≤
        C * (m : ℝ) ^ (1 - 2 * r) := by
  let m₁ := max m₀ 2
  let μ := modelAMeasure m₀ 0 1 r
  let a := 1 - 2 * r
  have hm₁_ge2 : 2 ≤ m₁ := le_max_right m₀ 2
  have ha : 0 < (m₁ : ℝ) + a := by linarith [show (2 : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast hm₁_ge2]
  obtain ⟨_, _, c₂, hc₂, hbounds⟩ :=
    exists_pos_bounds_gamma_add_div_gamma (by omega : 1 ≤ m₁) ha
  let κ := Real.Gamma ((m₁ : ℝ) + a) / Real.Gamma m₁
  have hκ_pos : 0 < κ :=
    div_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos (by positivity))
  let C : ℝ := max ((m₁ : ℝ) * c₂ / κ) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m hm ↦ ?_⟩
  rcases lt_or_ge m m₁ with hlt | hge
  · obtain rfl : m = 1 := by omega
    have hle1 : ∫ ω, (modelADegreeCount G₀ 1 0 ω : ℝ) ∂μ ≤ 1 :=
      (integral_mono (integrable_modelADegreeCount G₀ 1 0 μ) (integrable_const 1) fun ω ↦ by
        exact_mod_cast modelADegreeCount_le hm G₀ 0 ω).trans_eq (by simp [measureReal_def])
    rw [Nat.cast_one, Real.one_rpow, mul_one]; exact hle1.trans (le_max_right _ _)
  · have hM_int := integral_zeroOneMartingale_le hm₀ hr₀ hr₁ G₀ (m - m₁)
    dsimp [zeroOneMartingale] at hM_int
    rw [Nat.add_sub_of_le hge, integral_const_mul] at hM_int
    have hdiv : ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ ≤
        (m₁ : ℝ) / zeroOneWeight m₁ r (m - m₁) :=
      (le_div_iff₀' (zeroOneWeight_pos hm₁_ge2 hr₁ (m - m₁))).mpr hM_int
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hge)
    have hma_pos : 0 < (m : ℝ) + a := by
      linarith [show (m₁ : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hge]
    have hGm_ne : Real.Gamma ((m : ℝ) + a) / Real.Gamma m ≠ 0 :=
      (div_pos (Real.Gamma_pos_of_pos hma_pos) (Real.Gamma_pos_of_pos hm_pos)).ne'
    have hquot : (m₁ : ℝ) / zeroOneWeight m₁ r (m - m₁) =
        ((m₁ : ℝ) / κ) * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m) := by
      rw [zeroOneWeight_eq_gamma hm₁_ge2 hge hr₁]
      change (m₁ : ℝ) / (κ * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m)⁻¹) = _
      have hκ_ne : κ ≠ 0 := hκ_pos.ne'
      field_simp [hκ_ne, hGm_ne]
    calc ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ
        ≤ ((m₁ : ℝ) / κ) * (Real.Gamma ((m : ℝ) + a) / Real.Gamma m) := hquot ▸ hdiv
      _ ≤ ((m₁ : ℝ) / κ) * (c₂ * (m : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left (hbounds m hge).2 (by positivity)
      _ = ((m₁ : ℝ) * c₂ / κ) * (m : ℝ) ^ a := by ring
      _ ≤ C * (m : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le a)

/-- In Model A with `p = 0`, `q = 1`, `1 ≤ m₀`, and `1 / 2 ≤ r ≤ 1`, for every initial graph `G₀`
there exists `C > 0` uniformly bounding the expected isolated-vertex count
`∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ 0 1 r ≤ C` for all `m ≥ m₀`. -/
theorem exists_integral_modelADegreeCount_zero_le_of_half_le {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {r : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∃ C > 0, ∀ m ≥ m₀,
      ∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂modelAMeasure m₀ 0 1 r ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_integral_modelADegreeCount_zero_le_rpow_of_zero_one hm₀ (by linarith : 0 ≤ r) hr₁ G₀
  refine ⟨C, hC, fun m hm ↦ (hbound m hm).trans ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hm₀.trans hm)
  nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith : 1 - 2 * r ≤ 0)]

/-- In Model A with `p = 0`, `q = 1`, `1 ≤ m₀`, and `0 < r ≤ 1`, for every initial graph `G₀`
the isolated-vertex proportion `(modelADegreeCount G₀ m 0 ω : ℝ) / m` converges in measure to `0`
as `m → ∞`. -/
theorem tendstoInMeasure_modelADegreeCount_zero_div_of_zero_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    TendstoInMeasure (modelAMeasure m₀ 0 1 r)
      (fun (m : ℕ) ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let μ := modelAMeasure m₀ 0 1 r
  obtain ⟨C, _, hbound⟩ :=
    exists_integral_modelADegreeCount_zero_le_rpow_of_zero_one hm₀ hr₀.le hr₁ G₀
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hlim : Tendsto (fun m : ℕ ↦ (C / ε) * (m : ℝ) ^ (-2 * r)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * r)).comp
      tendsto_natCast_atTop_atTop |>.const_mul (C / ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hm₀.trans hm)
  have hset : {ω | ε ≤ ‖(modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) - 0‖} =
      {ω | ε ≤ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, sub_zero,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)]
  rw [hset]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) / (m : ℝ))
    (Eventually.of_forall fun _ ↦ by positivity)
    ((integrable_modelADegreeCount G₀ m 0 μ).div_const (m : ℝ)) ε
  rw [integral_div] at hmarkov
  have hint_div : (∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ) / (m : ℝ) ≤
      C * (m : ℝ) ^ (-2 * r) := by
    calc (∫ ω, (modelADegreeCount G₀ m 0 ω : ℝ) ∂μ) / (m : ℝ)
        ≤ C * (m : ℝ) ^ (1 - 2 * r) / (m : ℝ) :=
          div_le_div_of_nonneg_right (hbound m hm) hm_pos.le
      _ = C * ((m : ℝ) ^ (1 - 2 * r) * (m : ℝ) ^ (-1 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one]
      _ = C * (m : ℝ) ^ (-2 * r) := by rw [← Real.rpow_add hm_pos]; congr 2; ring
  exact (le_div_iff₀' hε).mpr (hmarkov.trans hint_div) |>.trans_eq (by ring)

/-! ### 3. Almost-sure limiting degree distribution at `p = 1, q = 1` -/

/-- At `r = 1`, the limiting degree weight `ddLimitingDist 1 k` equals `(2 : ℝ)⁻¹ ^ k` for every
`k ≥ 1`. -/
theorem ddLimitingDist_one_left {k : ℕ} (hk : 1 ≤ k) :
    ddLimitingDist 1 k = (2 : ℝ)⁻¹ ^ k := by
  rw [ddLimitingDist_of_pos hk, ddLimitingDist_zero]; norm_num

private lemma integral_sq_sub_modelADegreeCount_one_one_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀)
    (hm : m₀ + 1 ≤ m) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    ∫ ω, ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ 1 1 r ≤
      4 * (m : ℝ) ^ (1 - (1 : ℝ)) := by
  let μ := modelAMeasure m₀ 1 1 r
  rw [sub_self, Real.rpow_zero, mul_one, ← integral_condExp ((ddFiltration m₀).le (m - 1))]
  have hle_ae : μ[fun ω ↦
      ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2 |
        ddFiltration m₀ (m - 1)] ≤ᵐ[μ] fun _ ↦ (4 : ℝ) := by
    filter_upwards [condExp_sq_sub_modelADegreeCount_succ hm₀ hm zero_le_one le_rfl
      zero_le_one le_rfl hr₀ hr₁ G₀ k] with ω hω
    rw [hω, ← degreeCount_modelAGraph (by omega : m₀ ≤ m - 1)]
    refine (modelAStepExpectation_one_one_sq_sub_degreeCount_le (by omega : 1 ≤ m - 1)
      hr₀ hr₁ (modelAGraph G₀ (m - 1) (by omega) ω) k).trans ?_
    split_ifs <;> norm_num
  exact (integral_mono_ae integrable_condExp (integrable_const 4) hle_ae).trans_eq
    (by simp [measureReal_def])

private lemma ae_eventually_gt_modelADegreeCount_div_one_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ}
    (hr_pos : 0 < r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    ∀ᵐ ω ∂modelAMeasure m₀ 1 1 r, ∀ ε > 0, ∀ᶠ m in atTop,
      ddLimitingDist r k - ε < (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ) := by
  let μ := modelAMeasure m₀ 1 1 r
  let ξ (j : ℕ) : ℕ → ddTrajSpace m₀ → ℝ := fun m ω ↦ (modelADegreeCount G₀ m j ω : ℝ)
  have hr₀ : 0 ≤ r := hr_pos.le
  induction k with
  | zero =>
    have hcond : ∀ m ≥ m₀ + 1,
        (fun ω ↦ (1 - r / ((m : ℝ) - 1)) * ξ 0 (m - 1) ω + (1 - r)) ≤ᵐ[μ]
          μ[ξ 0 m | ddFiltration m₀ (m - 1)] := fun m hm ↦ by
      filter_upwards [condExp_modelADegreeCount_succ hm₀ hm zero_le_one le_rfl
        zero_le_one le_rfl hr₀ hr₁ G₀ 0] with ω hω
      rw [hω, modelAStepExpectation_one_one_degreeCount_zero (by omega : 1 ≤ m - 1) r,
        degreeCount_modelAGraph (by omega : m₀ ≤ m - 1),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hlb := ae_eventually_gt_div_of_condExp_ge (m₀ := m₀) (u := r) (v₀ := 1 - r)
      (v_proc := fun _ _ ↦ 1 - r) (C_tilde := 4) (δ := 1)
      (stronglyAdapted_modelADegreeCount G₀ 0)
      (fun m _ ↦ integrable_modelADegreeCount G₀ m 0 μ)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hr₀
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by change (0 : ℝ) ≤ 1 - r; linarith)
      (fun _ hε ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by linarith)
      hcond (by positivity) zero_lt_one
      (fun m _ ↦ integrable_sq_sub_modelADegreeCount G₀ m 0 μ)
      (fun m hm ↦ integral_sq_sub_modelADegreeCount_one_one_le hm₀ hm hr₀ hr₁ G₀ 0)
    simpa only [ddLimitingDist_zero, add_comm r 1] using hlb
  | succ k ih =>
    let ind : ℝ := if k = 0 then 1 else 0
    let v_proc (m : ℕ) (ω : ddTrajSpace m₀) : ℝ :=
      r * (ind + ξ k (m - 1) ω / ((m - 1 : ℕ) : ℝ))
    let v₀ : ℝ := r * (ind + ddLimitingDist r k)
    have hind_nn : 0 ≤ ind := by dsimp [ind]; split_ifs <;> norm_num
    have hcond : ∀ m ≥ m₀ + 1,
        (fun ω ↦ (1 - r / ((m : ℝ) - 1)) * ξ (k + 1) (m - 1) ω + v_proc m ω) ≤ᵐ[μ]
          μ[ξ (k + 1) m | ddFiltration m₀ (m - 1)] := fun m hm ↦ by
      filter_upwards [condExp_modelADegreeCount_succ hm₀ hm zero_le_one le_rfl
        zero_le_one le_rfl hr₀ hr₁ G₀ (k + 1)] with ω hω
      have hm_cast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hω, hm_cast]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [modelAStepExpectation_one_one_degreeCount_one (by omega : 1 ≤ m - 1) r]
        simp [v_proc, ind, ξ, degreeCount_modelAGraph (by omega : m₀ ≤ m - 1)]
      · rw [modelAStepExpectation_one_one_degreeCount_of_two_le (by omega : 1 ≤ m - 1)
          (by omega : 2 ≤ k + 1) r]
        simp [v_proc, ind, hk0, ξ, degreeCount_modelAGraph (by omega : m₀ ≤ m - 1)]
    have hv_lim : ∀ ε > 0, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, v₀ - ε < v_proc m ω := fun ε hε ↦ by
      filter_upwards [ih] with ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hω (ε / r) (div_pos hε hr_pos))
      filter_upwards [eventually_ge_atTop (N + 1)] with m hm
      have hmul := mul_lt_mul_of_pos_left (hN (m - 1) (by omega)) hr_pos
      have hr_cancel : r * (ddLimitingDist r k - ε / r) = r * ddLimitingDist r k - ε := by
        rw [mul_sub, mul_div_cancel₀ _ hr_pos.ne']
      dsimp [v₀, v_proc]; linarith
    have hlb := ae_eventually_gt_div_of_condExp_ge (m₀ := m₀) (u := r) (v₀ := v₀)
      (v_proc := v_proc) (C_tilde := 4) (δ := 1)
      (stronglyAdapted_modelADegreeCount G₀ (k + 1))
      (fun m _ ↦ integrable_modelADegreeCount G₀ m (k + 1) μ)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hr₀
      (fun m _ ↦ Eventually.of_forall fun ω ↦ by
        change (0 : ℝ) ≤ v_proc m ω; dsimp [v_proc, ξ]; positivity)
      hv_lim hcond (by positivity) zero_lt_one
      (fun m _ ↦ integrable_sq_sub_modelADegreeCount G₀ m (k + 1) μ)
      (fun m hm ↦ integral_sq_sub_modelADegreeCount_one_one_le hm₀ hm hr₀ hr₁ G₀ (k + 1))
    have hv_eq : v₀ / (r + 1) = ddLimitingDist r (k + 1) := by
      rw [ddLimitingDist_succ_eq]; dsimp [v₀, ind]; ring
    simpa only [hv_eq] using hlb

/-- In Model A with `p = 1`, `q = 1`, `1 ≤ m₀`, and `0 ≤ r ≤ 1`, for every initial graph `G₀`
almost surely `(modelADegreeCount G₀ m k ω : ℝ) / m` converges to `ddLimitingDist r k` as `m → ∞`
simultaneously for all degrees `k : ℕ`. -/
theorem ae_forall_tendsto_modelADegreeCount_div_ddLimitingDist {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∀ᵐ ω ∂modelAMeasure m₀ 1 1 r, ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ))
        atTop (𝓝 (ddLimitingDist r k)) := by
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · filter_upwards [ae_sub_le_modelADegreeCount_zero_of_p_eq_one_r_eq_zero hm₀
      zero_le_one le_rfl G₀] with ω hω k
    cases k with
    | zero =>
      rw [ddLimitingDist_zero]; norm_num
      exact tendsto_div_one_of_sub_le hω fun m hm ↦ modelADegreeCount_le hm G₀ 0 ω
    | succ n =>
      rw [ddLimitingDist_succ]; norm_num
      refine tendsto_div_zero_of_le_const (m₀ := m₀) (B := m₀) fun m hm ↦ ?_
      rcases le_or_gt m (n + 1) with hle | hgt
      · simp [modelADegreeCount_eq_zero_of_ge hm hle]
      · have hsum := sum_modelADegreeCount_range hm G₀ ω
        have hpair : modelADegreeCount G₀ m 0 ω + modelADegreeCount G₀ m (n + 1) ω ≤
            ∑ j ∈ Finset.range m, modelADegreeCount G₀ m j ω :=
          Finset.add_le_sum (f := fun j ↦ modelADegreeCount G₀ m j ω) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.zero_lt_of_lt hgt))
            (Finset.mem_range.mpr hgt) (Nat.zero_ne_add_one n)
        have h0 := hω m hm; omega
  · have hall : ∀ᵐ ω ∂modelAMeasure m₀ 1 1 r, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
        ddLimitingDist r k - ε < (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ) :=
      ae_all_iff.mpr (ae_eventually_gt_modelADegreeCount_div_one_one hm₀ hr_pos hr₁ G₀)
    filter_upwards [hall] with ω hlb
    refine tendsto_of_forall_eventually_gt_of_tsum_eq_one
      (X := fun m k ↦ (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ))
      ?_ (summable_ddLimitingDist hr₀) (tsum_ddLimitingDist hr₀) hlb
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hm₀.trans hm)
    have hhas : HasSum (fun k ↦ (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ)) 1 := by
      have hfin : HasSum (fun k ↦ (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ))
          (∑ k ∈ Finset.range m, (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ)) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk; simp [modelADegreeCount_eq_zero_of_ge hm hk]
      have hsum1 : ∑ k ∈ Finset.range m, (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ) = 1 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_modelADegreeCount_range hm G₀ ω,
          div_self hm_pos.ne']
      rwa [hsum1] at hfin
    exact ⟨fun _ ↦ by positivity, hhas.summable, hhas.tsum_eq⟩

/-- In Model A with `p = 1`, `q = 1`, `1 ≤ m₀`, and `0 ≤ r ≤ 1`, for every initial graph `G₀`
and degree `k : ℕ`, `(modelADegreeCount G₀ m k ω : ℝ) / m` converges almost surely to
`ddLimitingDist r k` as `m → ∞`. -/
theorem ae_tendsto_modelADegreeCount_div_ddLimitingDist {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    ∀ᵐ ω ∂modelAMeasure m₀ 1 1 r,
      Tendsto (fun m : ℕ ↦ (modelADegreeCount G₀ m k ω : ℝ) / (m : ℝ))
        atTop (𝓝 (ddLimitingDist r k)) := by
  filter_upwards [ae_forall_tendsto_modelADegreeCount_div_ddLimitingDist hm₀ hr₀ hr₁ G₀]
    with ω hω using hω k

end Papers.arxiv_2501_11077

end
