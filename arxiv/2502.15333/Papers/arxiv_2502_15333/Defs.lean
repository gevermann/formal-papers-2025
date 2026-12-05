module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Bhattacharya, Pinki Pradhan, "Improved
   Sublinear-time Moment Estimation using Weighted Sampling", arXiv:2502.15333,
   https://arxiv.org/abs/2502.15333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Oracle Models for Sublinear-Time Moment Estimation

Core definitions for `arXiv:2502.15333` (*Improved Sublinear-time Moment Estimation using
Weighted Sampling* by Anup Bhattacharya and Pinki Pradhan).

## Main definitions

* `Papers.arxiv_2502_15333.totalWeight`: total weight `W = ∑ a, w a` of a weighted set.
* `Papers.arxiv_2502_15333.moment`: `t`-th moment `S_t = ∑ a, (w a) ^ t` (`main.tex:120`).
* `Papers.arxiv_2502_15333.momentDensity`: moment-density parameter `ρ` (`main.tex:181, 354`).
* `Papers.arxiv_2502_15333.PropSampleSpec`, `propSamplePMF`, `propSampleOracle`, `evalProp`:
  proportional sampling oracle model returning `(a, w a)` with probability `w a / W`, built on
  `Cslib.ProbOracleComp` and `Cslib.ProbOracleComp.IsQueryBounded`.
* `Papers.arxiv_2502_15333.HybridQuery`, `HybridSampleSpec`, `hybridSampleOracle`, `evalHybrid`,
  `liftPropToHybrid`: hybrid sampling oracle model supporting both proportional and uniform queries.
* `Papers.arxiv_2502_15333.IsMomentEstimator`, `IsMomentEstimatorOn`, `IsHybridMomentEstimator`:
  `(ε, δ)`-moment estimation criteria (`Definition 1.1`, `main.tex:129`).

## Main results

* `Papers.arxiv_2502_15333.momentDensity_eq_max_mul`: characterization of `ρ` for `t > 1`.
* `Papers.arxiv_2502_15333.one_le_momentDensity`: lower bound `1 ≤ ρ`.
* `Papers.arxiv_2502_15333.weighted_two_t_sub_one_div_sq_le_momentDensity`: Section 6 inequality.
* `Papers.arxiv_2502_15333.isQueryBounded_replicateFin`, `evalProp_replicateFin`: query-count and
  i.i.d. distribution laws for repeated sub-procedures.
* `Papers.arxiv_2502_15333.evalHybrid_liftPropToHybrid`: any proportional-sampling algorithm
  embeds into the hybrid model with identical output law and query budget.
* `Papers.arxiv_2502_15333.toOuterMeasure_map_toReal`,
  `Papers.arxiv_2502_15333.toOuterMeasure_toReal_mono`,
  `Papers.arxiv_2502_15333.toOuterMeasure_bind_fail_le`: real-valued `PMF` event pushforward,
  monotonicity, and monadic bind union bounds used throughout the package.
-/

public section

namespace Papers.arxiv_2502_15333

open Cslib Finset
open scoped ENNReal

/-- Total weight `W = ∑ a, w a` of a finite weighted set `w : Fin n → ℝ`. -/
def totalWeight {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, w a

/-- The `t`-th moment `S_t = ∑ a, (w a) ^ t` of a finite weighted set (`main.tex:120`). -/
noncomputable def moment {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a : Fin n, (w a) ^ t

/-- Explicit sum formula for `totalWeight`. -/
theorem totalWeight_eq_sum {n : ℕ} (w : Fin n → ℝ) :
    totalWeight w = ∑ a : Fin n, w a := by rfl

/-- Explicit sum formula for `moment`. -/
theorem moment_eq_sum {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    moment w t = ∑ a : Fin n, (w a) ^ t := by rfl

/-- Total weight is nonnegative when every element weight is nonnegative. -/
theorem totalWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ totalWeight w :=
  Finset.sum_nonneg fun a _ => hw a

/-- Every real-exponent moment is nonnegative when weights are nonnegative. -/
theorem moment_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ a, 0 ≤ w a) (t : ℝ) :
    0 ≤ moment w t :=
  Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hw a) t

/-- Positive total weight implies the index set is nonempty (`0 < n`). -/
theorem card_pos_of_totalWeight_pos {n : ℕ} {w : Fin n → ℝ} (hW : 0 < totalWeight w) :
    0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  simp [totalWeight] at hW

/-- Positive total weight implies some element has strictly positive weight. -/
theorem exists_weight_pos_of_totalWeight_pos {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    ∃ a : Fin n, 0 < w a := by
  by_contra hall
  push Not at hall
  have hzero : totalWeight w = 0 := by
    refine Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hw a)
  linarith

/-- Positive total weight implies strictly positive `t`-th moment for every `t > 0`. -/
theorem moment_pos {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (_ht : 0 < t) :
    0 < moment w t := by
  obtain ⟨a₀, ha₀⟩ := exists_weight_pos_of_totalWeight_pos hw hW
  have hterm : 0 < (w a₀) ^ t := Real.rpow_pos_of_pos ha₀ t
  have hle : (w a₀) ^ t ≤ moment w t :=
    Finset.single_le_sum (f := fun a => (w a) ^ t) (fun a _ => Real.rpow_nonneg (hw a) t)
      (Finset.mem_univ a₀)
  linarith

/-- The first moment equals the total weight. -/
theorem moment_one {n : ℕ} {w : Fin n → ℝ} :
    moment w 1 = totalWeight w := by
  simp [moment, totalWeight]

/-- Subset ratio `((∑ a ∈ L, w a ^ t) / (∑ a ∈ L, w a)) * (W / S_t)` defining the
moment-density parameter (`main.tex:181, 354`). -/
noncomputable def subsetMomentDensity {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (L : Finset (Fin n)) : ℝ :=
  ((∑ a ∈ L, (w a) ^ t) / (∑ a ∈ L, w a)) * (totalWeight w / moment w t)

/-- Formula for `subsetMomentDensity`. -/
theorem subsetMomentDensity_eq {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (L : Finset (Fin n)) :
    subsetMomentDensity w t L =
      ((∑ a ∈ L, (w a) ^ t) / (∑ a ∈ L, w a)) * (totalWeight w / moment w t) := by rfl

/-- The moment-density parameter `ρ = max_{L ⊆ A, ∑_{a ∈ L} w(a) > 0} ρ_L`
(`main.tex:181, 354`), returning `0` when no positive-weight subset exists. -/
noncomputable def momentDensity {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  let valid : Finset (Finset (Fin n)) :=
    @Finset.filter _ (fun L => 0 < ∑ a ∈ L, w a) (Classical.decPred _) Finset.univ
  if h : valid.Nonempty then
    valid.sup' h (subsetMomentDensity w t)
  else 0

/-- Every positive-weight subset has density ratio bounded above by `momentDensity`. -/
theorem subsetMomentDensity_le_momentDensity {n : ℕ} (w : Fin n → ℝ) (t : ℝ)
    {L : Finset (Fin n)} (hL : 0 < ∑ a ∈ L, w a) :
    subsetMomentDensity w t L ≤ momentDensity w t := by
  classical
  have hmem : L ∈ Finset.univ.filter (fun S : Finset (Fin n) => 0 < ∑ a ∈ S, w a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL⟩
  have hne : (Finset.univ.filter (fun S : Finset (Fin n) => 0 < ∑ a ∈ S, w a)).Nonempty :=
    ⟨L, hmem⟩
  rw [momentDensity]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := subsetMomentDensity w t) hmem

/-- For any valid weighted set and `t > 0`, the moment-density parameter satisfies `1 ≤ ρ`. -/
theorem one_le_momentDensity {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 0 < t) :
    1 ≤ momentDensity w t := by
  have hS : 0 < moment w t := moment_pos hw hW ht
  have hL : 0 < ∑ a ∈ (Finset.univ : Finset (Fin n)), w a := hW
  have hsub := subsetMomentDensity_le_momentDensity w t hL
  have h1 : subsetMomentDensity w t Finset.univ = 1 := by
    rw [subsetMomentDensity, ← moment_eq_sum, ← totalWeight_eq_sum]
    field_simp [hW.ne', hS.ne']
  linarith

/-- For `t > 1`, `momentDensity w t` is achieved on a singleton of maximum weight and equals
`(W / S_t) * max_{a} w(a)^(t - 1)`. -/
theorem momentDensity_eq_max_mul {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t) :
    ∃ a₀ : Fin n, 0 < w a₀ ∧ (∀ a : Fin n, w a ≤ w a₀) ∧
      momentDensity w t = (w a₀) ^ (t - 1) * (totalWeight w / moment w t) := by
  classical
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hn : 0 < n := card_pos_of_totalWeight_pos hW
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a₀, -, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨a₁, ha₁⟩ := exists_weight_pos_of_totalWeight_pos hw hW
  have ha₀ : 0 < w a₀ := lt_of_lt_of_le ha₁ (hmax a₁ (Finset.mem_univ _))
  refine ⟨a₀, ha₀, fun a => hmax a (Finset.mem_univ _), ?_⟩
  have hge : (w a₀) ^ (t - 1) * (totalWeight w / moment w t) ≤ momentDensity w t := by
    have hL : 0 < ∑ a ∈ ({a₀} : Finset (Fin n)), w a := by simpa using ha₀
    have hle := subsetMomentDensity_le_momentDensity w t hL
    have hsing : subsetMomentDensity w t {a₀} =
        (w a₀) ^ (t - 1) * (totalWeight w / moment w t) := by
      rw [subsetMomentDensity, Finset.sum_singleton, Finset.sum_singleton]
      have hpow : (w a₀) ^ t / w a₀ = (w a₀) ^ (t - 1) := by
        rw [Real.rpow_sub ha₀, Real.rpow_one]
      rw [hpow]
    linarith
  have hle : momentDensity w t ≤ (w a₀) ^ (t - 1) * (totalWeight w / moment w t) := by
    have hmemU : (Finset.univ : Finset (Fin n)) ∈
        Finset.univ.filter (fun S : Finset (Fin n) => 0 < ∑ a ∈ S, w a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩
    have hne : (Finset.univ.filter (fun S : Finset (Fin n) => 0 < ∑ a ∈ S, w a)).Nonempty :=
      ⟨Finset.univ, hmemU⟩
    rw [momentDensity]
    simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun L hL => ?_
    have hLpos : 0 < ∑ a ∈ L, w a := (Finset.mem_filter.mp hL).2
    rw [subsetMomentDensity]
    have hWS : 0 ≤ totalWeight w / moment w t := div_nonneg hW.le hS.le
    refine mul_le_mul_of_nonneg_right ?_ hWS
    rw [div_le_iff₀ hLpos, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (hw a).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow ht0.ne', mul_zero]
    · have hr : (w a) ^ (t - 1) ≤ (w a₀) ^ (t - 1) :=
        Real.rpow_le_rpow (hw a) (hmax a (Finset.mem_univ _)) (by linarith)
      calc (w a) ^ t = (w a) ^ (t - 1) * w a := by
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        _ ≤ (w a₀) ^ (t - 1) * w a := mul_le_mul_of_nonneg_right hr (hw a)
  exact le_antisymm hle hge

/-- Key inequality used in Section 6 (`main.tex:361-368`): for `t > 1`,
`W * (∑ a, w a ^ (2*t - 1)) / S_t^2 ≤ ρ`. -/
theorem weighted_two_t_sub_one_div_sq_le_momentDensity {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t) :
    totalWeight w * (∑ a : Fin n, (w a) ^ (2 * t - 1)) / (moment w t) ^ 2 ≤
      momentDensity w t := by
  obtain ⟨a₀, ha₀, hmax, hρ⟩ := momentDensity_eq_max_mul hw hW ht
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hsum : ∑ a : Fin n, (w a) ^ (2 * t - 1) ≤ (w a₀) ^ (t - 1) * moment w t := by
    rw [moment, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (hw a).eq_or_lt with h0 | hpos
    · have h2t : (2 * t - 1 : ℝ) ≠ 0 := by linarith
      rw [← h0, Real.zero_rpow h2t, Real.zero_rpow ht0.ne', mul_zero]
    · have hr : (w a) ^ (t - 1) ≤ (w a₀) ^ (t - 1) :=
        Real.rpow_le_rpow (hw a) (hmax a) (by linarith)
      have hpow : (w a) ^ (2 * t - 1) = (w a) ^ (t - 1) * (w a) ^ t := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (hw a) t)
  rw [hρ]
  have h1 : totalWeight w * (∑ a : Fin n, (w a) ^ (2 * t - 1)) ≤
      totalWeight w * ((w a₀) ^ (t - 1) * moment w t) :=
    mul_le_mul_of_nonneg_left hsum hW.le
  calc totalWeight w * (∑ a : Fin n, (w a) ^ (2 * t - 1)) / (moment w t) ^ 2
      ≤ totalWeight w * ((w a₀) ^ (t - 1) * moment w t) / (moment w t) ^ 2 :=
        div_le_div_of_nonneg_right h1 (sq_nonneg _)
    _ = (w a₀) ^ (t - 1) * (totalWeight w / moment w t) := by
        field_simp [hS.ne']

/-- The proportional sampling probability mass function on `Fin n`, assigning probability
`w a / W` to each `a : Fin n` (`main.tex:127`). -/
noncomputable def propSamplePMF {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) : PMF (Fin n) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a / totalWeight w)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (hw a) hW.le)]
    rw [← Finset.sum_div, ← totalWeight_eq_sum, div_self hW.ne', ENNReal.ofReal_one]

/-- Pointwise mass of `propSamplePMF`. -/
theorem propSamplePMF_apply {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (a : Fin n) :
    propSamplePMF w hw hW a = ENNReal.ofReal (w a / totalWeight w) := by
  rw [propSamplePMF, PMF.ofFintype_apply]

/-- Real-valued pointwise mass of `propSamplePMF`. -/
theorem propSamplePMF_apply_toReal {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (a : Fin n) :
    (propSamplePMF w hw hW a).toReal = w a / totalWeight w := by
  rw [propSamplePMF_apply, ENNReal.toReal_ofReal (div_nonneg (hw a) hW.le)]

/-- Support characterization of `propSamplePMF`: an element has positive sampling probability
iff its weight is strictly positive. -/
theorem mem_support_propSamplePMF_iff {n : ℕ} {w : Fin n → ℝ}
    {hw : ∀ a, 0 ≤ w a} {hW : 0 < totalWeight w} {a : Fin n} :
    a ∈ (propSamplePMF w hw hW).support ↔ 0 < w a := by
  rw [PMF.mem_support_iff, propSamplePMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos_iff_of_pos_right hW

/-- Oracle interface for proportional sampling on a set of size `n`: each query `()` returns
an element `a : Fin n` paired with its weight `w a : ℝ` (`main.tex:127, 229`). -/
abbrev PropSampleSpec (n : ℕ) : OracleSpec Unit :=
  fun _ => Fin n × ℝ

/-- Memoryless proportional sampling oracle answering each query `()` with `(a, w a)` where
`a ~ propSamplePMF w`. -/
noncomputable def propSampleOracle {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    Unit → PMF (Fin n × ℝ) :=
  fun _ => (propSamplePMF w hw hW).map fun a => (a, w a)

/-- Characterization of `propSampleOracle`. -/
theorem propSampleOracle_eq {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (u : Unit) :
    propSampleOracle w hw hW u = (propSamplePMF w hw hW).map fun a => (a, w a) := by rfl

/-- Output distribution of a randomized proportional-sampling algorithm `alg` on weighted set
`w : Fin n → ℝ`. -/
noncomputable def evalProp {n : ℕ} {α : Type}
    (alg : ProbOracleComp (PropSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (propSampleOracle w hw hW)) alg

/-- Characterization of `evalProp` in terms of `OracleComp.evalWith`. -/
theorem evalProp_eq_evalWith {n : ℕ} {α : Type}
    (alg : ProbOracleComp (PropSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp alg w hw hW =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (propSampleOracle w hw hW)) alg := by rfl

/-- Evaluation of `pure` under `evalProp`. -/
@[simp] theorem evalProp_pure {n : ℕ} {α : Type} (a : α) (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp (pure a) w hw hW = PMF.pure a := by rfl

/-- Evaluation of monadic bind under `evalProp`. -/
@[simp] theorem evalProp_bind {n : ℕ} {α β : Type}
    (p : ProbOracleComp (PropSampleSpec n) α)
    (q : α → ProbOracleComp (PropSampleSpec n) β)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp (p >>= q) w hw hW =
      (evalProp p w hw hW).bind fun a => evalProp (q a) w hw hW :=
  OracleComp.evalWith_bind _ p q

/-- Evaluation of monadic map under `evalProp`. -/
@[simp] theorem evalProp_map {n : ℕ} {α β : Type}
    (f : α → β) (p : ProbOracleComp (PropSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp (f <$> p) w hw hW = (evalProp p w hw hW).map f :=
  OracleComp.evalWith_map _ f p

/-- Evaluation of a single proportional sample query. -/
@[simp] theorem evalProp_query {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp (ProbOracleComp.query (spec := PropSampleSpec n) ()) w hw hW =
      (propSamplePMF w hw hW).map fun a => (a, w a) := by
  simp [evalProp, ProbOracleComp.query, OracleComp.sumHandler, propSampleOracle]

/-- Evaluation of `OracleComp.replicateFin` under `evalProp` yields the i.i.d. product
distribution `Cslib.Probability.PMF.iid`. -/
theorem evalProp_replicateFin {n : ℕ} {α : Type}
    (m : ℕ) (p : ProbOracleComp (PropSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalProp (OracleComp.replicateFin m p) w hw hW =
      Probability.PMF.iid (evalProp p w hw hW) m := by
  induction m with
  | zero =>
    rw [OracleComp.replicateFin_zero, evalProp_pure]
    rfl
  | succ m ih =>
    rw [OracleComp.replicateFin_succ, evalProp_bind]
    simp only [evalProp_map, ih]
    rfl

/-- Query-budget bound for `OracleComp.replicateFin` on any `ProbOracleComp`. -/
theorem isQueryBounded_replicateFin {Query : Type} {spec : Query → Type} {α : Type}
    {p : ProbOracleComp spec α} {q : ℕ} (hp : ProbOracleComp.IsQueryBounded p q) (m : ℕ) :
    ProbOracleComp.IsQueryBounded (OracleComp.replicateFin m p) (m * q) := by
  induction m with
  | zero =>
    rw [OracleComp.replicateFin_zero, zero_mul]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ m ih =>
    rw [OracleComp.replicateFin_succ]
    refine (OracleComp.IsCostBounded.bind hp fun first =>
      (OracleComp.isCostBounded_map_iff (Fin.cons (α := fun _ => α) first)
        (OracleComp.replicateFin m p) (m * q)).mpr ih).mono ?_
    rw [Nat.succ_mul, Nat.add_comm]

/-- Query types available to a hybrid-sampling algorithm (`main.tex:196, 345`): either a
proportional sample or a uniform sample. -/
inductive HybridQuery
  | proportional
  | uniform
  deriving DecidableEq

/-- Oracle interface for hybrid sampling on a set of size `n`: both proportional and uniform
queries return an element `a : Fin n` paired with its weight `w a : ℝ`. -/
abbrev HybridSampleSpec (n : ℕ) : OracleSpec HybridQuery :=
  fun _ => Fin n × ℝ

/-- Memoryless hybrid sampling oracle answering `.proportional` with `propSamplePMF w` and
`.uniform` with `PMF.uniformOfFintype (Fin n)` (each paired with `w a`). -/
noncomputable def hybridSampleOracle {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    HybridQuery → PMF (Fin n × ℝ)
  | .proportional => (propSamplePMF w hw hW).map fun a => (a, w a)
  | .uniform =>
      (@Probability.PMF.uniformOfFintype (Fin n) _ ⟨⟨0, card_pos_of_totalWeight_pos hW⟩⟩).map
        fun a => (a, w a)

/-- Output distribution of a randomized hybrid-sampling algorithm on weighted set `w`. -/
noncomputable def evalHybrid {n : ℕ} {α : Type}
    (alg : ProbOracleComp (HybridSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) : PMF α :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (hybridSampleOracle w hw hW)) alg

/-- Lift any proportional-sampling algorithm into the hybrid-sampling model by issuing only
`.proportional` queries. -/
def liftPropToHybrid {n : ℕ} {α : Type}
    (alg : ProbOracleComp (PropSampleSpec n) α) :
    ProbOracleComp (HybridSampleSpec n) α :=
  OracleComp.interpret
    (fun q => match q with
      | Sum.inl m => OracleComp.query (spec := probOracleSpec (HybridSampleSpec n)) (Sum.inl m)
      | Sum.inr () => ProbOracleComp.query (spec := HybridSampleSpec n) HybridQuery.proportional)
    alg

/-- Lifting a proportional-sampling algorithm to the hybrid model preserves its output
distribution identically. -/
theorem evalHybrid_liftPropToHybrid {n : ℕ} {α : Type}
    (alg : ProbOracleComp (PropSampleSpec n) α)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    evalHybrid (liftPropToHybrid alg) w hw hW = evalProp alg w hw hW := by
  rw [evalHybrid, liftPropToHybrid, OracleComp.evalWith_interpret]
  congr 1
  funext q
  cases q with
  | inl m =>
    simp [OracleComp.evalWith_query, OracleComp.sumHandler]
  | inr u =>
    cases u
    simp [ProbOracleComp.query, OracleComp.evalWith_query, OracleComp.sumHandler,
      hybridSampleOracle, propSampleOracle]

/-- Lifting a proportional-sampling algorithm to the hybrid model preserves its query budget. -/
theorem isQueryBounded_liftPropToHybrid {n : ℕ} {α : Type}
    {alg : ProbOracleComp (PropSampleSpec n) α} {q : ℕ} (h : alg.IsQueryBounded q) :
    (liftPropToHybrid alg).IsQueryBounded q := by
  refine OracleComp.IsCostBounded.interpret ?_ h
  intro x
  cases x with
  | inl m =>
    exact OracleComp.IsCostBounded.query (Sum.inl m)
  | inr u =>
    cases u
    exact ProbOracleComp.IsQueryBounded.query HybridQuery.proportional

/-- The good approximation interval `[(1 - ε) * S, (1 + ε) * S]` for a target quantity `S`. -/
def approxEvent (S ε : ℝ) : Set ℝ :=
  {y : ℝ | (1 - ε) * S ≤ y ∧ y ≤ (1 + ε) * S}

/-- Membership characterization of `approxEvent`. -/
theorem mem_approxEvent_iff {S ε y : ℝ} :
    y ∈ approxEvent S ε ↔ (1 - ε) * S ≤ y ∧ y ≤ (1 + ε) * S := by rfl

/-- Equivalence between `approxEvent` and an absolute-deviation bound. -/
theorem mem_approxEvent_iff_abs_sub_le {S ε y : ℝ} :
    y ∈ approxEvent S ε ↔ |y - S| ≤ ε * S := by
  simp only [approxEvent, Set.mem_ofPred_eq, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `(ε, δ)`-moment estimation on a restricted class `P` of weighted sets of size `n`
(`Definition 1.1`, `main.tex:129`). -/
def IsMomentEstimatorOn (n : ℕ) (P : (Fin n → ℝ) → Prop) (t ε δ : ℝ)
    (alg : ProbOracleComp (PropSampleSpec n) ℝ) : Prop :=
  ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
    P w →
      1 - δ ≤ ((evalProp alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)).toReal

/-- Characterization of `IsMomentEstimatorOn`. -/
theorem isMomentEstimatorOn_iff {n : ℕ} {P : (Fin n → ℝ) → Prop} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ} :
    IsMomentEstimatorOn n P t ε δ alg ↔
      ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
        P w →
          1 - δ ≤ ((evalProp alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)).toReal := by
  rfl

/-- Antitonicity of `IsMomentEstimatorOn` in the instance predicate `P`. -/
theorem IsMomentEstimatorOn.mono {n : ℕ} {P P' : (Fin n → ℝ) → Prop} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ}
    (h : IsMomentEstimatorOn n P t ε δ alg) (hsub : ∀ w, P' w → P w) :
    IsMomentEstimatorOn n P' t ε δ alg :=
  fun w hw hW hP' => h w hw hW (hsub w hP')

/-- `(ε, δ)`-moment estimation on all positive-total-weight sets of size `n`
(`Definition 1.1`, `main.tex:129`). -/
def IsMomentEstimator (n : ℕ) (t ε δ : ℝ)
    (alg : ProbOracleComp (PropSampleSpec n) ℝ) : Prop :=
  IsMomentEstimatorOn n (fun _ => True) t ε δ alg

/-- Characterization of `IsMomentEstimator`. -/
theorem isMomentEstimator_iff {n : ℕ} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ} :
    IsMomentEstimator n t ε δ alg ↔
      ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
        1 - δ ≤ ((evalProp alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)).toReal := by
  constructor
  · intro h w hw hW; exact h w hw hW trivial
  · intro h w hw hW _; exact h w hw hW

/-- `(ε, δ)`-moment estimation in the hybrid sampling model (`main.tex:196, 347`). -/
def IsHybridMomentEstimator (n : ℕ) (t ε δ : ℝ)
    (alg : ProbOracleComp (HybridSampleSpec n) ℝ) : Prop :=
  ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
    1 - δ ≤ ((evalHybrid alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)).toReal

/-- Characterization of `IsHybridMomentEstimator`. -/
theorem isHybridMomentEstimator_iff {n : ℕ} {t ε δ : ℝ}
    {alg : ProbOracleComp (HybridSampleSpec n) ℝ} :
    IsHybridMomentEstimator n t ε δ alg ↔
      ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
        1 - δ ≤ ((evalHybrid alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)).toReal := by
  rfl

/-- Equivalent failure-probability characterization of `IsMomentEstimatorOn`. -/
theorem isMomentEstimatorOn_iff_fail_le {n : ℕ} {P : (Fin n → ℝ) → Prop} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ} :
    IsMomentEstimatorOn n P t ε δ alg ↔
      ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
        P w →
          ((evalProp alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)ᶜ).toReal ≤ δ := by
  constructor <;> intro h w hw hW hP
  · have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl (evalProp alg w hw hW)
      (approxEvent (moment w t) ε)
    linarith [h w hw hW hP]
  · have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl (evalProp alg w hw hW)
      (approxEvent (moment w t) ε)
    linarith [h w hw hW hP]

/-- Equivalent failure-probability characterization of `IsMomentEstimator`. -/
theorem isMomentEstimator_iff_fail_le {n : ℕ} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ} :
    IsMomentEstimator n t ε δ alg ↔
      ∀ (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w),
        ((evalProp alg w hw hW).toOuterMeasure (approxEvent (moment w t) ε)ᶜ).toReal ≤ δ := by
  simp [IsMomentEstimator, isMomentEstimatorOn_iff_fail_le]

/-- Lifting an `(ε, δ)`-moment estimator from proportional to hybrid sampling preserves
correctness. -/
theorem IsMomentEstimator.toHybrid {n : ℕ} {t ε δ : ℝ}
    {alg : ProbOracleComp (PropSampleSpec n) ℝ} (h : IsMomentEstimator n t ε δ alg) :
    IsHybridMomentEstimator n t ε δ (liftPropToHybrid alg) := by
  intro w hw hW
  rw [evalHybrid_liftPropToHybrid]
  exact h w hw hW trivial

/-- `toOuterMeasure` of a mapped `PMF` pulls the event back by `f⁻¹'`. -/
theorem toOuterMeasure_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, Probability.PMF.tsum_map_mul]
  rfl

/-- Real-valued `toOuterMeasure` of a mapped `PMF`. -/
theorem toOuterMeasure_map_toReal {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    ((p.map f).toOuterMeasure s).toReal = (p.toOuterMeasure (f ⁻¹' s)).toReal := by
  rw [toOuterMeasure_map]

/-- Monotonicity of real-valued `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_toReal_mono {α : Type*} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top p t) (p.toOuterMeasure.mono h)

/-- Union bound across a monadic `PMF.bind`: if `p` fails an intermediate property `G` with
probability at most `δ₁`, and for every `a ∈ G` the continuation `k a` fails `E` with probability
at most `δ₂` (`0 ≤ δ₂`), then `p.bind k` fails `E` with probability at most `δ₁ + δ₂`. -/
theorem toOuterMeasure_bind_fail_le {α β : Type*} (p : PMF α) (k : α → PMF β)
    (G : Set α) (E : Set β) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (h1 : (p.toOuterMeasure Gᶜ).toReal ≤ δ₁)
    (h2 : ∀ a ∈ G, ((k a).toOuterMeasure E).toReal ≤ δ₂) :
    ((p.bind k).toOuterMeasure E).toReal ≤ δ₁ + δ₂ := by
  have hbound : (p.bind k).toOuterMeasure E ≤
      p.toOuterMeasure Gᶜ + ENNReal.ofReal δ₂ := by
    rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Probability.PMF.tsum_bind_mul]
    have hterm : ∀ a, p a * ∑' b, k a b * E.indicator 1 b ≤
        p a * (Gᶜ.indicator 1 a + ENNReal.ofReal δ₂) := by
      intro a
      rw [← Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      by_cases ha : a ∈ G
      · have hle : (k a).toOuterMeasure E ≤ ENNReal.ofReal δ₂ := by
          rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top (k a) E)]
          exact ENNReal.ofReal_le_ofReal (h2 a ha)
        have hnot : a ∉ Gᶜ := fun h => h ha
        simp only [Set.indicator_of_notMem hnot, zero_add]
        exact mul_le_mul_right hle (p a)
      · have hmem : a ∈ Gᶜ := ha
        simp only [Set.indicator_of_mem hmem, Pi.one_apply]
        have hle1 : (k a).toOuterMeasure E ≤ 1 := Probability.PMF.toOuterMeasure_le_one (k a) E
        exact mul_le_mul_right (hle1.trans le_self_add) (p a)
    calc ∑' a, p a * ∑' b, k a b * E.indicator 1 b
        ≤ ∑' a, p a * (Gᶜ.indicator 1 a + ENNReal.ofReal δ₂) :=
          tsum_le_tsum hterm
      _ = ∑' a, (p a * Gᶜ.indicator 1 a + p a * ENNReal.ofReal δ₂) := by
          congr 1; funext a; rw [mul_add]
      _ = (∑' a, p a * Gᶜ.indicator 1 a) + ∑' a, p a * ENNReal.ofReal δ₂ :=
          tsum_add
      _ = p.toOuterMeasure Gᶜ + ENNReal.ofReal δ₂ := by
          rw [← Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ENNReal.tsum_mul_right,
            p.tsum_coe, one_mul]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top p Gᶜ, ENNReal.ofReal_ne_top⟩)
    hbound
  rw [ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top p Gᶜ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ₂] at hreal
  linarith

end Papers.arxiv_2502_15333
