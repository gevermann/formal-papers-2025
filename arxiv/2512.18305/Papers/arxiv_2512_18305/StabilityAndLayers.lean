module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remo Marini, Riccardo Arpe, "Cyber Risk
   Scoring with QUBO: A Quantum and Hybrid Benchmark Study", arXiv:2512.18305,
   https://arxiv.org/abs/2512.18305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2512_18305.Defs
public import Papers.arxiv_2512_18305.HamiltonianAnalysis
public import Papers.arxiv_2512_18305.QuboIsing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-Risk Drift Laws, Recursive Stability, and Layered Architecture Containment

This module formalizes the systemic dynamics, recursive minimization stability regimes, and
layered security-barrier infrastructure properties of `arXiv:2512.18305`
(`main.tex`):

- **Uniform-shift energy identity & weighted mean-risk drift laws** (`main.tex:256, 266, 377`):
  exact uniform-shift difference formula `totalHamiltonian_shift_sub`, continuous optimality
  balance law `weighted_mean_risk_drift_continuous` (showing `∑ IS_i FS*_i ≥ ∑ IS_i^2` under
  nonnegative weights and scores), and discrete upward-drift bound
  `weighted_mean_risk_drift_discrete`.
- **Recursive QUBO minimization stability & saturation** (`main.tex:78, 316-329`):
  existence of discrete global minimizers (`exists_isMinOn_discrete`), absorbing maximum-risk
  saturation at `FS ≡ 10` (`maxRisk_strict_isMinOn_riskBox`,
  `maxScoreProfile_isRecursiveFixedPoint`), existence of resilient non-maximal stable fixed
  points under dominant `λ₁` (`uniform_strict_recursiveFixedPoint_of_dominant_lam1`), and
  destabilization under large `λ₂` (`not_isRecursiveFixedPoint_uniform_of_large_lam2`).
- **7-layer security-barrier infrastructure architecture** (`main.tex:108-131, 260, 338`):
  general layered-graph vertex-cut theorem (`walk_visits_intermediate_layer`), hop-distance lower
  bound (`layer_diff_le_walk_length`), and the 255-node 7-layer architecture
  (`realisticNode_card`, `realistic_workstation_to_database_containment`).
- **Unconditional non-degenerate intended-domain joint non-vacuity witnesses** verifying that all
  hypotheses of the main theorems are jointly satisfiable on concrete multi-node infrastructures.
-/

public section

namespace Papers.arxiv_2512_18305

open Matrix

/-! ### Uniform-Shift Energy Formula and Weighted Mean-Risk Drift Laws (`main.tex:256, 266, 377`) -/

/-- Exact energy difference under a uniform score shift `FS ↦ FS + t·1` on any graph without
isolated vertices (exploiting exact shift invariance of `H₃`). -/
theorem totalHamiltonian_shift_sub {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (fs : V → ℝ) (t : ℝ) :
    totalHamiltonian w infra (fun i ↦ fs i + t) - totalHamiltonian w infra fs =
      (w.lam1 * (∑ i : V, infra.initScore i) -
          w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) * t ^ 2 +
        (2 * w.lam1 * (∑ i : V, infra.initScore i * (fs i - infra.initScore i)) -
          w.lam2 * (∑ i : V, ∑ j : V,
            if i < j then infra.connStrength i j * (fs i + fs j) else 0) -
          2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) -
          w.lam5 * (criticalNodeCount infra : ℝ)) * t := by
  rw [totalHamiltonian_eq, totalHamiltonian_eq, hamiltonianH3_shift_invariant hdeg]
  have dh1 :
      hamiltonianH1 infra (fun i ↦ fs i + t) - hamiltonianH1 infra fs =
        (∑ i : V, infra.initScore i) * t ^ 2 +
          2 * (∑ i : V, infra.initScore i * (fs i - infra.initScore i)) * t := by
    rw [hamiltonianH1_eq, hamiltonianH1_eq, ← Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have dh2 :
      hamiltonianH2 infra (fun i ↦ fs i + t) - hamiltonianH2 infra fs =
        -(∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) * t ^ 2 -
          (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * (fs i + fs j) else 0) * t := by
    rw [hamiltonianH2_eq, hamiltonianH2_eq]
    have hsum :
        (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * (fs i + t) * (fs j + t) else 0) -
          (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * fs i * fs j else 0) =
        (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) * t ^ 2 +
          (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * (fs i + fs j) else 0) * t := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    linarith
  have dh4 :
      hamiltonianH4 infra (fun i ↦ fs i + t) - hamiltonianH4 infra fs =
        -(2 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra)) * t := by
    rw [hamiltonianH4_eq_linear, hamiltonianH4_eq_linear]
    have hlin :
        (∑ i : V,
            (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) *
              (fs i + t)) -
          (∑ i : V,
            (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * fs i) =
        2 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) * t := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : V,
          (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * (fs i + t) -
            (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * fs i =
          (((Fintype.card V : ℝ) - 2) * flagWeight infra i + totalFlagWeight infra) * t :=
        fun i ↦ by ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalFlagWeight_eq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  have dh5 :
      hamiltonianH5 infra (fun i ↦ fs i + t) - hamiltonianH5 infra fs =
        -(criticalNodeCount infra : ℝ) * t := by
    classical
    rw [hamiltonianH5_eq_neg_sum_filter, hamiltonianH5_eq_neg_sum_filter,
      criticalNodeCount_eq_card_filter]
    have hlin :
        (∑ i ∈ Finset.univ.filter (fun i : V ↦ (7 : ℝ) ≤ infra.initScore i), (fs i + t)) -
          (∑ i ∈ Finset.univ.filter (fun i : V ↦ (7 : ℝ) ≤ infra.initScore i), fs i) =
        ((Finset.univ.filter (fun i : V ↦ (7 : ℝ) ≤ infra.initScore i)).card : ℝ) * t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  calc
    w.lam1 * hamiltonianH1 infra (fun i ↦ fs i + t) +
        w.lam2 * hamiltonianH2 infra (fun i ↦ fs i + t) +
        w.lam3 * hamiltonianH3 infra fs +
        w.lam4 * hamiltonianH4 infra (fun i ↦ fs i + t) +
        w.lam5 * hamiltonianH5 infra (fun i ↦ fs i + t) -
      (w.lam1 * hamiltonianH1 infra fs + w.lam2 * hamiltonianH2 infra fs +
        w.lam3 * hamiltonianH3 infra fs + w.lam4 * hamiltonianH4 infra fs +
        w.lam5 * hamiltonianH5 infra fs)
        = w.lam1 * (hamiltonianH1 infra (fun i ↦ fs i + t) - hamiltonianH1 infra fs) +
            w.lam2 * (hamiltonianH2 infra (fun i ↦ fs i + t) - hamiltonianH2 infra fs) +
            w.lam4 * (hamiltonianH4 infra (fun i ↦ fs i + t) - hamiltonianH4 infra fs) +
            w.lam5 * (hamiltonianH5 infra (fun i ↦ fs i + t) - hamiltonianH5 infra fs) := by ring
    _ = _ := by rw [dh1, dh2, dh4, dh5]; ring

/-- Elementary algebraic lemma: if `a * t^2 + b * t ≥ 0` for all `t : ℝ`, then `b = 0`. -/
private theorem linear_coeff_eq_zero_of_quad_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t) : b = 0 := by
  by_contra hb
  let t : ℝ := -b / (|a| + 1)
  have hdenom : 0 < |a| + 1 := by positivity
  have h1 : 0 ≤ a * t ^ 2 + b * t := h t
  have ha_le : a ≤ |a| := le_abs_self a
  have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have h2 : a * t ^ 2 ≤ |a| * t ^ 2 := mul_le_mul_of_nonneg_right ha_le ht2_nonneg
  have heval : |a| * t ^ 2 + b * t = -(b ^ 2 / (|a| + 1) ^ 2) := by
    dsimp only [t]
    have hne : |a| + 1 ≠ 0 := ne_of_gt hdenom
    field_simp
    ring
  have hneg : -(b ^ 2 / (|a| + 1) ^ 2) < 0 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hd2 : 0 < (|a| + 1) ^ 2 := sq_pos_of_pos hdenom
    have hdiv : 0 < b ^ 2 / (|a| + 1) ^ 2 := div_pos hb2 hd2
    linarith
  linarith

/-- Continuous Optimality Conservation / Upward-Drift Law (`main.tex:256, 266, 377`): at every
unconstrained global minimizer `fsStar : V → ℝ` of `totalHamiltonian w infra` (with no isolated
nodes), the `IS`-weighted risk drift equals the combined connectivity, flag, and critical-node
forcing terms:
`2 λ₁ ∑ IS_i (FS*_i - IS_i) = λ₂ ∑_{i<j} S_{ij}(FS*_i + FS*_j) + 2(n - 1) λ₄ W + λ₅ |C_7|`. -/
theorem weighted_mean_risk_drift_continuous {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) {fsStar : V → ℝ}
    (hmin : IsMinOn (totalHamiltonian w infra) Set.univ fsStar) :
    2 * w.lam1 * (∑ i : V, infra.initScore i * (fsStar i - infra.initScore i)) =
      w.lam2 * (∑ i : V, ∑ j : V,
          if i < j then infra.connStrength i j * (fsStar i + fsStar j) else 0) +
        2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) +
        w.lam5 * (criticalNodeCount infra : ℝ) := by
  have hnonneg : ∀ t : ℝ,
      0 ≤ (w.lam1 * (∑ i : V, infra.initScore i) -
            w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) * t ^ 2 +
          (2 * w.lam1 * (∑ i : V, infra.initScore i * (fsStar i - infra.initScore i)) -
            w.lam2 * (∑ i : V, ∑ j : V,
              if i < j then infra.connStrength i j * (fsStar i + fsStar j) else 0) -
            2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) -
            w.lam5 * (criticalNodeCount infra : ℝ)) * t := by
    intro t
    rw [← totalHamiltonian_shift_sub w hdeg fsStar t]
    exact sub_nonneg.mpr (isMinOn_univ_iff.mp hmin (fun i ↦ fsStar i + t))
  have hzero := linear_coeff_eq_zero_of_quad_nonneg hnonneg
  linarith

/-- Nonnegative weighted mean-risk drift corollary: under nonnegative weights (`0 < λ₁`,
`0 ≤ λ₂, λ₄, λ₅`), nonnegative edge strengths, `1 ≤ |V|`, and nonnegative minimizer `0 ≤ FS*`,
the `IS`-weighted risk sum never decreases: `∑ IS_i^2 ≤ ∑ IS_i FS*_i`. -/
theorem weighted_mean_risk_nondecrease_continuous {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (hcard : 1 ≤ Fintype.card V)
    (hlam1 : 0 < w.lam1) (hlam2 : 0 ≤ w.lam2) (hlam4 : 0 ≤ w.lam4) (hlam5 : 0 ≤ w.lam5)
    (hS : ∀ i j, 0 ≤ infra.connStrength i j) {fsStar : V → ℝ}
    (hfs : ∀ i, 0 ≤ fsStar i)
    (hmin : IsMinOn (totalHamiltonian w infra) Set.univ fsStar) :
    ∑ i : V, infra.initScore i ^ 2 ≤ ∑ i : V, infra.initScore i * fsStar i := by
  have hbal := weighted_mean_risk_drift_continuous w hdeg hmin
  have hterm2 : 0 ≤ w.lam2 * (∑ i : V, ∑ j : V,
      if i < j then infra.connStrength i j * (fsStar i + fsStar j) else 0) := by
    refine mul_nonneg hlam2 (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (hS i j) (add_nonneg (hfs i) (hfs j))
    · exact le_rfl
  have hterm4 : 0 ≤ 2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) := by
    have hcardR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (totalFlagWeight_nonneg infra))
  have hterm5 : 0 ≤ w.lam5 * (criticalNodeCount infra : ℝ) :=
    mul_nonneg hlam5 (Nat.cast_nonneg _)
  have hdiff_nonneg : 0 ≤ ∑ i : V, infra.initScore i * (fsStar i - infra.initScore i) := by
    nlinarith
  have hrewrite :
      (∑ i : V, infra.initScore i * (fsStar i - infra.initScore i)) =
        (∑ i : V, infra.initScore i * fsStar i) - ∑ i : V, infra.initScore i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Discrete Upward-Drift Lower Bound (`main.tex:256, 322`): for any unsaturated discrete global
minimizer `rStar : V → Fin 10` (`∀ i, (rStar i).val < 9`, so `rStar + 1` stays in `{1, …, 10}`),
evaluating `H(FS* + 1) ≥ H(FS*)` yields the explicit discrete risk-drift inequality. -/
theorem weighted_mean_risk_drift_discrete {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) {rStar : V → Fin 10}
    (hunsat : ∀ i : V, (rStar i).val < 9)
    (hmin : IsMinOn (fun r : V → Fin 10 ↦ totalHamiltonian w infra (scoreProfile r))
      Set.univ rStar) :
    w.lam2 * (∑ i : V, ∑ j : V,
        if i < j then infra.connStrength i j *
          (scoreProfile rStar i + scoreProfile rStar j + 1) else 0) +
      2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infra) +
      w.lam5 * (criticalNodeCount infra : ℝ) ≤
    w.lam1 * (∑ i : V, infra.initScore i *
        (2 * (scoreProfile rStar i - infra.initScore i) + 1)) := by
  let rShift : V → Fin 10 := fun i ↦ ⟨(rStar i).val + 1, by have := hunsat i; omega⟩
  have hshift_eq : scoreProfile rShift = fun i ↦ scoreProfile rStar i + 1 := by
    ext i
    rw [scoreProfile_apply, scoreProfile_apply, scoreVal_eq, scoreVal_eq]
    dsimp only [rShift]
    push_cast
    ring
  have hge : 0 ≤ totalHamiltonian w infra (fun i ↦ scoreProfile rStar i + 1) -
      totalHamiltonian w infra (scoreProfile rStar) := by
    rw [← hshift_eq]
    exact sub_nonneg.mpr (isMinOn_univ_iff.mp hmin rShift)
  rw [totalHamiltonian_shift_sub w hdeg (scoreProfile rStar) 1] at hge
  have h1_comb :
      w.lam1 * (∑ i : V, infra.initScore i) * 1 ^ 2 +
          2 * w.lam1 * (∑ i : V, infra.initScore i * (scoreProfile rStar i - infra.initScore i)) =
        w.lam1 * (∑ i : V, infra.initScore i *
          (2 * (scoreProfile rStar i - infra.initScore i) + 1)) := by
    have hs :
        (∑ i : V, infra.initScore i) +
            2 * (∑ i : V, infra.initScore i * (scoreProfile rStar i - infra.initScore i)) =
          ∑ i : V, infra.initScore i * (2 * (scoreProfile rStar i - infra.initScore i) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hs]
    ring
  have h2_comb :
      w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) +
          w.lam2 * (∑ i : V, ∑ j : V,
            if i < j then infra.connStrength i j *
              (scoreProfile rStar i + scoreProfile rStar j) else 0) =
        w.lam2 * (∑ i : V, ∑ j : V,
          if i < j then infra.connStrength i j *
            (scoreProfile rStar i + scoreProfile rStar j + 1) else 0) := by
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

/-! ### Discrete Existence & Recursive QUBO Minimization Stability (`main.tex:78, 316-329`) -/

/-- Existence of a global minimizer of `totalHamiltonian w infra` over the discrete risk-score
domain `{1, …, 10}^V` (`main.tex:91, 207`). -/
theorem exists_isMinOn_discrete {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) (infra : Infrastructure V) [DecidableRel infra.graph.Adj] :
    ∃ rStar : V → Fin 10,
      IsMinOn (fun r : V → Fin 10 ↦ totalHamiltonian w infra (scoreProfile r)) Set.univ rStar := by
  have hne : (Finset.univ : Finset (V → Fin 10)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by decide⟩, Finset.mem_univ _⟩
  obtain ⟨rStar, _, hrStar⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (V → Fin 10))
      (fun r ↦ totalHamiltonian w infra (scoreProfile r)) hne
  exact ⟨rStar, isMinOn_univ_iff.mpr fun r ↦ hrStar r (Finset.mem_univ r)⟩

/-- Fixed point of recursive QUBO minimization (`main.tex:318-322`): setting initial scores to
`scoreProfile r`, `r` itself is a global minimizer on `{1, …, 10}^V`, so repeated minimization
produces no further change. -/
def IsRecursiveFixedPoint {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) (infra : Infrastructure V) [DecidableRel infra.graph.Adj]
    (r : V → Fin 10) : Prop :=
  IsMinOn (fun s : V → Fin 10 ↦
    totalHamiltonian w (infra.withInitScore (scoreProfile r)) (scoreProfile s)) Set.univ r

/-- Characterization of `IsRecursiveFixedPoint`. -/
theorem isRecursiveFixedPoint_iff {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) (infra : Infrastructure V) [DecidableRel infra.graph.Adj]
    (r : V → Fin 10) :
    IsRecursiveFixedPoint w infra r ↔
      ∀ s : V → Fin 10,
        totalHamiltonian w (infra.withInitScore (scoreProfile r)) (scoreProfile r) ≤
          totalHamiltonian w (infra.withInitScore (scoreProfile r)) (scoreProfile s) := by
  unfold IsRecursiveFixedPoint
  exact isMinOn_univ_iff

/-- All-maximum risk profile `FS ≡ 10` (`main.tex:322`). -/
def maxScoreProfile (V : Type*) : V → Fin 10 :=
  fun _ ↦ ⟨9, by decide⟩

/-- `scoreProfile (maxScoreProfile V)` equals the constant profile `fun _ ↦ 10`. -/
theorem scoreProfile_maxScoreProfile (V : Type*) :
    scoreProfile (maxScoreProfile V) = fun _ ↦ (10 : ℝ) := by
  ext i
  unfold maxScoreProfile
  rw [scoreProfile_apply, scoreVal_mk]
  norm_num

/-- Maximum-Risk Absorbing Saturation Theorem on `riskBox V` (`main.tex:322`): when initial scores
are saturated at `10`, `0 < λ₁`, `0 ≤ λ₂, λ₃, λ₄, λ₅`, `0 ≤ S_{ij}`, and no vertex is isolated,
the all-maximum configuration `FS ≡ 10` strictly minimizes `totalHamiltonian` over `[1, 10]^V`. -/
theorem maxRisk_strict_isMinOn_riskBox {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i)
    (hlam1 : 0 < w.lam1) (hlam2 : 0 ≤ w.lam2) (hlam3 : 0 ≤ w.lam3)
    (hlam4 : 0 ≤ w.lam4) (hlam5 : 0 ≤ w.lam5)
    (hS : ∀ i j, 0 ≤ infra.connStrength i j)
    {fs : V → ℝ} (hfs : fs ∈ riskBox V) (hne : fs ≠ fun _ ↦ (10 : ℝ)) :
    totalHamiltonian w (infra.withInitScore (fun _ ↦ 10)) (fun _ ↦ 10) <
      totalHamiltonian w (infra.withInitScore (fun _ ↦ 10)) fs := by
  set infra10 := infra.withInitScore (fun _ ↦ (10 : ℝ))
  rw [mem_riskBox_iff] at hfs
  have h1_zero : hamiltonianH1 infra10 (fun _ ↦ 10) = 0 := hamiltonianH1_self infra10
  have h1_pos : 0 < hamiltonianH1 infra10 fs := by
    have hnonneg : 0 ≤ hamiltonianH1 infra10 fs :=
      hamiltonianH1_nonneg (fun _ ↦ by simp [infra10]) fs
    have hne0 : hamiltonianH1 infra10 fs ≠ 0 := by
      intro h0
      exact hne ((hamiltonianH1_eq_zero_iff (fun _ ↦ by simp [infra10]) fs).mp h0)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
  have h2_le : hamiltonianH2 infra10 (fun _ ↦ 10) ≤ hamiltonianH2 infra10 fs :=
    hamiltonianH2_antitone_on_nonneg (infra := infra10) hS
      (fun i ↦ le_trans zero_le_one (hfs i).1) (fun i ↦ (hfs i).2)
  have h3_zero : hamiltonianH3 infra10 (fun _ ↦ 10) = 0 :=
    hamiltonianH3_const (infra := infra10) hdeg 10
  have h3_nonneg : 0 ≤ hamiltonianH3 infra10 fs := hamiltonianH3_nonneg infra10 fs
  have h4_le : hamiltonianH4 infra10 (fun _ ↦ 10) ≤ hamiltonianH4 infra10 fs :=
    hamiltonianH4_antitone_scores infra10 (fun i ↦ (hfs i).2)
  have h5_le : hamiltonianH5 infra10 (fun _ ↦ 10) ≤ hamiltonianH5 infra10 fs :=
    hamiltonianH5_antitone infra10 (fun i ↦ (hfs i).2)
  rw [totalHamiltonian_eq, totalHamiltonian_eq, h1_zero, h3_zero]
  have m1 : 0 < w.lam1 * hamiltonianH1 infra10 fs := mul_pos hlam1 h1_pos
  have m2 : w.lam2 * hamiltonianH2 infra10 (fun _ ↦ 10) ≤ w.lam2 * hamiltonianH2 infra10 fs :=
    mul_le_mul_of_nonneg_left h2_le hlam2
  have m3 : 0 ≤ w.lam3 * hamiltonianH3 infra10 fs := mul_nonneg hlam3 h3_nonneg
  have m4 : w.lam4 * hamiltonianH4 infra10 (fun _ ↦ 10) ≤ w.lam4 * hamiltonianH4 infra10 fs :=
    mul_le_mul_of_nonneg_left h4_le hlam4
  have m5 : w.lam5 * hamiltonianH5 infra10 (fun _ ↦ 10) ≤ w.lam5 * hamiltonianH5 infra10 fs :=
    mul_le_mul_of_nonneg_left h5_le hlam5
  linarith

/-- Absorbing Fixed-Point Theorem (`main.tex:322`): under nonnegative weights (`0 < λ₁`,
`0 ≤ λ₂, λ₃, λ₄, λ₅`), nonnegative edge strengths, and no isolated nodes, the all-maximum risk
profile `FS ≡ 10` is a strict absorbing fixed point of recursive QUBO minimization. -/
theorem maxScoreProfile_isRecursiveFixedPoint {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i)
    (hlam1 : 0 < w.lam1) (hlam2 : 0 ≤ w.lam2) (hlam3 : 0 ≤ w.lam3)
    (hlam4 : 0 ≤ w.lam4) (hlam5 : 0 ≤ w.lam5)
    (hS : ∀ i j, 0 ≤ infra.connStrength i j) :
    IsRecursiveFixedPoint w infra (maxScoreProfile V) ∧
      ∀ s : V → Fin 10,
        IsMinOn (fun t : V → Fin 10 ↦
          totalHamiltonian w (infra.withInitScore (scoreProfile (maxScoreProfile V)))
            (scoreProfile t)) Set.univ s →
        s = maxScoreProfile V := by
  have hstrict : ∀ s : V → Fin 10, s ≠ maxScoreProfile V →
      totalHamiltonian w (infra.withInitScore (scoreProfile (maxScoreProfile V)))
          (scoreProfile (maxScoreProfile V)) <
        totalHamiltonian w (infra.withInitScore (scoreProfile (maxScoreProfile V)))
          (scoreProfile s) := by
    intro s hne
    rw [scoreProfile_maxScoreProfile]
    refine maxRisk_strict_isMinOn_riskBox hdeg hlam1 hlam2 hlam3 hlam4 hlam5 hS
      (scoreProfile_mem_riskBox s) ?_
    intro hprof
    apply hne
    apply scoreProfile_injective
    rw [scoreProfile_maxScoreProfile]
    exact hprof
  refine ⟨(isRecursiveFixedPoint_iff w infra (maxScoreProfile V)).mpr fun s ↦ ?_, ?_⟩
  · by_cases hs : s = maxScoreProfile V
    · subst hs; exact le_rfl
    · exact le_of_lt (hstrict s hs)
  · intro s hsmin
    by_contra hne
    have hlt := hstrict s hne
    have hle := isMinOn_univ_iff.mp hsmin (maxScoreProfile V)
    linarith

/-- Resilient Non-Maximal Stable Basin Theorem (`main.tex:322`): for any uniform sub-critical
profile `c < 7` (`c.val < 6`) with zero exposure/update flags, symmetric zero-diagonal
nonnegative `S`, `0 ≤ λ₂, λ₃`, no isolated nodes, and retention-dominant weight
`λ₂ * (scoreVal c + 1/2) * (∑ j, S_{ij}) < λ₁ * scoreVal c`, the uniform profile `fun _ ↦ c`
is a **strict** discrete global minimizer and hence a stable non-maximal fixed point of recursive
QUBO minimization. -/
theorem uniform_strict_recursiveFixedPoint_of_dominant_lam1 {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hsymm : infra.connStrength.IsSymm) (hdiag : ∀ i, infra.connStrength i i = 0)
    (hS : ∀ i j, 0 ≤ infra.connStrength i j)
    (hdeg : ∀ i, 0 < infra.graph.degree i)
    (hno : ∀ i, infra.noUpdate i = false) (hint : ∀ i, infra.internetExposed i = false)
    (hlam2 : 0 ≤ w.lam2) (hlam3 : 0 ≤ w.lam3)
    {c : Fin 10} (hc : c.val < 6)
    (hdom : ∀ i : V,
      w.lam2 * (scoreVal c + 1 / 2) * (∑ j : V, infra.connStrength i j) < w.lam1 * scoreVal c) :
    IsRecursiveFixedPoint w infra (fun _ ↦ c) ∧
      ∀ s : V → Fin 10, s ≠ (fun _ ↦ c) →
        totalHamiltonian w (infra.withInitScore (scoreProfile fun _ ↦ c))
            (scoreProfile fun _ ↦ c) <
          totalHamiltonian w (infra.withInitScore (scoreProfile fun _ ↦ c)) (scoreProfile s) := by
  set infraC := infra.withInitScore (scoreProfile fun _ : V ↦ c)
  have hlt7 : ∀ i : V, infraC.initScore i < 7 := by
    intro i
    simp only [infraC, Infrastructure.withInitScore_initScore, scoreProfile_apply]
    rw [scoreVal_eq]
    have : c.val + 1 < 7 := by omega
    exact_mod_cast this
  have hstrict : ∀ s : V → Fin 10, s ≠ (fun _ ↦ c) →
      totalHamiltonian w infraC (scoreProfile fun _ ↦ c) <
        totalHamiltonian w infraC (scoreProfile s) := by
    intro s hne
    let Δ : V → ℝ := fun i ↦ scoreProfile s i - scoreVal c
    have hΔ_int : ∀ i : V, |Δ i| ≤ Δ i ^ 2 := by
      intro i
      dsimp only [Δ]
      rw [scoreProfile_apply, scoreVal_eq, scoreVal_eq]
      set d : ℤ := ((s i).val : ℤ) - (c.val : ℤ)
      have hd_eq : (((s i).val + 1 : ℕ) : ℝ) - ((c.val + 1 : ℕ) : ℝ) = (d : ℝ) := by
        dsimp only [d]; push_cast; ring
      rw [hd_eq]
      by_cases hd0 : d = 0
      · simp [hd0]
      · have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
        have h1R : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h1
        have hsq : |(d : ℝ)| ^ 2 = (d : ℝ) ^ 2 := sq_abs _
        nlinarith
    have h1_diff :
        hamiltonianH1 infraC (scoreProfile s) - hamiltonianH1 infraC (scoreProfile fun _ ↦ c) =
          ∑ i : V, scoreVal c * Δ i ^ 2 := by
      have h1_self : hamiltonianH1 infraC (scoreProfile fun _ ↦ c) = 0 :=
        hamiltonianH1_self infraC
      rw [h1_self, sub_zero, hamiltonianH1_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [infraC, Infrastructure.withInitScore_initScore, scoreProfile_apply, Δ]
      ring
    have h2_diff :
        -(hamiltonianH2 infraC (scoreProfile s) - hamiltonianH2 infraC (scoreProfile fun _ ↦ c)) ≤
          (scoreVal c + 1 / 2) * ∑ i : V, (∑ j : V, infra.connStrength i j) * Δ i ^ 2 := by
      rw [hamiltonianH2_eq, hamiltonianH2_eq]
      simp only [infraC, Infrastructure.withInitScore_connStrength]
      have hneg_sub : ∀ a b : ℝ, -(-a - -b) = a - b := fun a b ↦ by ring
      rw [hneg_sub]
      have hsub :
          (∑ i : V, ∑ j : V,
              if i < j then infra.connStrength i j * scoreProfile s i * scoreProfile s j else 0) -
            (∑ i : V, ∑ j : V,
              if i < j then infra.connStrength i j * scoreProfile (fun _ ↦ c) i *
                scoreProfile (fun _ ↦ c) j else 0) =
            ∑ i : V, ∑ j : V,
              if i < j then infra.connStrength i j *
                (scoreVal c * (Δ i + Δ j) + Δ i * Δ j) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp only [scoreProfile_apply, Δ]; ring
        · ring
      rw [hsub]
      have hterm_le : ∀ i j : V,
          (if i < j then infra.connStrength i j * (scoreVal c * (Δ i + Δ j) + Δ i * Δ j) else 0) ≤
            if i < j then
              infra.connStrength i j * ((scoreVal c + 1 / 2) * (Δ i ^ 2 + Δ j ^ 2))
            else 0 := by
        intro i j
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (hS i j)
          have hi : Δ i ≤ Δ i ^ 2 := le_trans (le_abs_self _) (hΔ_int i)
          have hj : Δ j ≤ Δ j ^ 2 := le_trans (le_abs_self _) (hΔ_int j)
          have hcross : Δ i * Δ j ≤ (Δ i ^ 2 + Δ j ^ 2) / 2 := by nlinarith [sq_nonneg (Δ i - Δ j)]
          have hc_pos : 0 < scoreVal c := scoreVal_pos c
          nlinarith
        · exact le_rfl
      refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j) ?_
      let f : V → V → ℝ := fun i j ↦ infra.connStrength i j * (Δ i ^ 2 + Δ j ^ 2)
      have hf_symm : ∀ i j, f i j = f j i := by
        intro i j
        have hs : infra.connStrength i j = infra.connStrength j i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
        dsimp only [f]
        rw [hs]
        ring
      have hf_diag : ∀ i, f i i = 0 := fun i ↦ by simp [f, hdiag]
      have hfactor :
          (∑ i : V, ∑ j : V,
              if i < j then infra.connStrength i j * ((scoreVal c + 1 / 2) * (Δ i ^ 2 + Δ j ^ 2))
              else 0) =
            (scoreVal c + 1 / 2) * ∑ i : V, ∑ j : V, if i < j then f i j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · dsimp only [f]; ring
        · ring
      have hdouble :
          (∑ i : V, ∑ j : V, f i j) =
            2 * ∑ i : V, (∑ j : V, infra.connStrength i j) * Δ i ^ 2 := by
        have hsplit : ∀ i j : V,
            f i j = infra.connStrength i j * Δ i ^ 2 + infra.connStrength i j * Δ j ^ 2 :=
          fun i j ↦ by dsimp only [f]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap :
            (∑ i : V, ∑ j : V, infra.connStrength i j * Δ j ^ 2) =
              ∑ i : V, ∑ j : V, infra.connStrength i j * Δ i ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            have hs : infra.connStrength j i = infra.connStrength i j := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
            rw [hs]
        rw [hswap, ← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      have htwo := two_mul_sum_lt_eq_sum_sum f hf_symm hf_diag
      rw [hfactor]
      have hsum_eq :
          (∑ i : V, ∑ j : V, if i < j then f i j else 0) =
            ∑ i : V, (∑ j : V, infra.connStrength i j) * Δ i ^ 2 := by linarith
      rw [hsum_eq]
    have hprofC : (scoreProfile fun _ : V ↦ c) = fun _ ↦ scoreVal c := by
      ext i
      exact scoreProfile_apply (fun _ ↦ c) i
    have h3_c : hamiltonianH3 infraC (scoreProfile fun _ ↦ c) = 0 := by
      rw [hprofC]
      exact hamiltonianH3_const (infra := infraC) hdeg (scoreVal c)
    have h3_s : 0 ≤ hamiltonianH3 infraC (scoreProfile s) := hamiltonianH3_nonneg infraC _
    have h4_c : hamiltonianH4 infraC (scoreProfile fun _ ↦ c) = 0 :=
      hamiltonianH4_eq_zero_of_no_flags (infra := infraC) hno hint _
    have h4_s : hamiltonianH4 infraC (scoreProfile s) = 0 :=
      hamiltonianH4_eq_zero_of_no_flags (infra := infraC) hno hint _
    have h5_c : hamiltonianH5 infraC (scoreProfile fun _ ↦ c) = 0 :=
      hamiltonianH5_eq_zero_of_lt_seven hlt7 _
    have h5_s : hamiltonianH5 infraC (scoreProfile s) = 0 :=
      hamiltonianH5_eq_zero_of_lt_seven hlt7 _
    have hex_ne : ∃ i : V, Δ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      have hi : scoreProfile s i - scoreVal c = 0 := hall i
      rw [scoreProfile_apply] at hi
      have h0 : scoreVal (s i) = scoreVal c := sub_eq_zero.mp hi
      exact congrArg Fin.val (scoreVal_injective h0)
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hmargin :
        0 < ∑ i : V,
          (w.lam1 * scoreVal c - w.lam2 * (scoreVal c + 1 / 2) * ∑ j : V, infra.connStrength i j) *
            Δ i ^ 2 := by
      refine Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt (hdom i))) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)⟩
    have hmargin_split :
        w.lam1 * (∑ i : V, scoreVal c * Δ i ^ 2) -
            w.lam2 *
              ((scoreVal c + 1 / 2) * ∑ i : V, (∑ j : V, infra.connStrength i j) * Δ i ^ 2) =
          ∑ i : V,
            (w.lam1 * scoreVal c -
                w.lam2 * (scoreVal c + 1 / 2) * ∑ j : V, infra.connStrength i j) *
              Δ i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [totalHamiltonian_eq, totalHamiltonian_eq, h3_c, h4_c, h4_s, h5_c, h5_s]
    have h2_scaled := mul_le_mul_of_nonneg_left h2_diff hlam2
    have h3_scaled : 0 ≤ w.lam3 * hamiltonianH3 infraC (scoreProfile s) :=
      mul_nonneg hlam3 h3_s
    have h1_scaled :
        w.lam1 * hamiltonianH1 infraC (scoreProfile s) -
            w.lam1 * hamiltonianH1 infraC (scoreProfile fun _ ↦ c) =
          w.lam1 * ∑ i : V, scoreVal c * Δ i ^ 2 := by
      rw [← mul_sub, h1_diff]
    linarith
  refine ⟨(isRecursiveFixedPoint_iff w infra (fun _ ↦ c)).mpr fun s ↦ ?_, hstrict⟩
  by_cases hs : s = (fun _ ↦ c)
  · subst hs; exact le_rfl
  · exact le_of_lt (hstrict s hs)

/-- Destabilization / Escalation Theorem (`main.tex:322`): for any uniform non-maximal profile
`c < 10` (`c.val < 9`), whenever `λ₂` exceeds the threshold
`λ₁ * |V| * scoreVal c * (10 - scoreVal c) < λ₂ * (10 + scoreVal c) * ∑_{i < j} S_{ij}`
(with `0 ≤ λ₄, λ₅`, `1 ≤ |V|`, and no isolated nodes), jumping to `maxScoreProfile` strictly
lowers the energy, so `fun _ ↦ c` is NOT a fixed point of recursive QUBO minimization. -/
theorem not_isRecursiveFixedPoint_uniform_of_large_lam2 {V : Type*} [Fintype V] [LinearOrder V]
    {w : HamiltonianWeights} {infra : Infrastructure V} [DecidableRel infra.graph.Adj]
    (hdeg : ∀ i, 0 < infra.graph.degree i) (hcard : 1 ≤ Fintype.card V)
    (hlam4 : 0 ≤ w.lam4) (hlam5 : 0 ≤ w.lam5)
    {c : Fin 10} (hc : c.val < 9)
    (hdom : w.lam1 * (Fintype.card V : ℝ) * scoreVal c * (10 - scoreVal c) <
      w.lam2 * (10 + scoreVal c) *
        (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) :
    ¬ IsRecursiveFixedPoint w infra (fun _ ↦ c) := by
  intro hfp
  set infraC := infra.withInitScore (scoreProfile fun _ : V ↦ c)
  have hle : totalHamiltonian w infraC (scoreProfile fun _ ↦ c) ≤
      totalHamiltonian w infraC (scoreProfile (maxScoreProfile V)) :=
    (isRecursiveFixedPoint_iff w infra (fun _ ↦ c)).mp hfp (maxScoreProfile V)
  have hshift :
      scoreProfile (maxScoreProfile V) =
        fun i ↦ scoreProfile (fun _ : V ↦ c) i + (10 - scoreVal c) := by
    ext i
    rw [scoreProfile_maxScoreProfile, scoreProfile_apply]
    ring
  have h1_sum : (∑ i : V, infraC.initScore i) = (Fintype.card V : ℝ) * scoreVal c := by
    simp only [infraC, Infrastructure.withInitScore_initScore, scoreProfile_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1_lin :
      (∑ i : V, infraC.initScore i * (scoreProfile (fun _ ↦ c) i - infraC.initScore i)) = 0 := by
    simp [infraC]
  have h2_lin :
      (∑ i : V, ∑ j : V,
          if i < j then infraC.connStrength i j *
            (scoreProfile (fun _ ↦ c) i + scoreProfile (fun _ ↦ c) j) else 0) =
        2 * scoreVal c * ∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [infraC, Infrastructure.withInitScore_connStrength, scoreProfile_apply]
      ring
    · ring
  have hpos_gap : 0 < 10 - scoreVal c := by
    rw [scoreVal_eq]
    have : c.val + 1 < 10 := by omega
    have hlt : ((c.val + 1 : ℕ) : ℝ) < 10 := by exact_mod_cast this
    linarith
  have hterm4 : 0 ≤ 2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infraC) := by
    have hcardR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (totalFlagWeight_nonneg infraC))
  have hterm5 : 0 ≤ w.lam5 * (criticalNodeCount infraC : ℝ) :=
    mul_nonneg hlam5 (Nat.cast_nonneg _)
  have hquad_neg :
      (w.lam1 * ((Fintype.card V : ℝ) * scoreVal c) -
          w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) *
        (10 - scoreVal c) ^ 2 +
      (2 * w.lam1 * 0 - w.lam2 * (2 * scoreVal c *
          ∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) -
        2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infraC) -
        w.lam5 * (criticalNodeCount infraC : ℝ)) * (10 - scoreVal c) < 0 := by
    have hfac :
        (w.lam1 * ((Fintype.card V : ℝ) * scoreVal c) -
            w.lam2 * (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0)) *
          (10 - scoreVal c) ^ 2 +
        (2 * w.lam1 * 0 - w.lam2 * (2 * scoreVal c *
            ∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) -
          2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infraC) -
          w.lam5 * (criticalNodeCount infraC : ℝ)) * (10 - scoreVal c) =
        (10 - scoreVal c) *
          (w.lam1 * (Fintype.card V : ℝ) * scoreVal c * (10 - scoreVal c) -
            w.lam2 * (10 + scoreVal c) *
              (∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0) -
            2 * w.lam4 * (((Fintype.card V : ℝ) - 1) * totalFlagWeight infraC) -
            w.lam5 * (criticalNodeCount infraC : ℝ)) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hpos_gap (by linarith)
  have hdiff' := totalHamiltonian_shift_sub w (infra := infraC) hdeg
    (scoreProfile fun _ ↦ c) (10 - scoreVal c)
  rw [← hshift, h1_sum, h1_lin, h2_lin] at hdiff'
  have hS_eq :
      (∑ i : V, ∑ j : V, if i < j then infraC.connStrength i j else 0) =
        ∑ i : V, ∑ j : V, if i < j then infra.connStrength i j else 0 := rfl
  rw [hS_eq] at hdiff'
  linarith

/-! ### Layered Security-Barrier Architecture & 255-Node Infrastructure (`main.tex:108-131, 260`) -/

/-- Adjacent-layer connectivity invariant (`main.tex:119`): every edge connects nodes in the same
layer or in immediately adjacent layers (`|layer u - layer v| ≤ 1`), forbidding cross-layer
shortcut edges. -/
def IsLayeredGraph {V : Type*} (G : SimpleGraph V) (L : ℕ) (layer : V → Fin L) : Prop :=
  ∀ u v : V, G.Adj u v → Int.natAbs ((layer u : ℤ) - (layer v : ℤ)) ≤ 1

/-- Intermediate-Layer Containment (Security-Cut) Theorem (`main.tex:117-120, 260, 338`): in any
layered graph without shortcut edges, every walk from `u` to `v` must visit at least one vertex in
every intermediate layer `k` lying between `layer u` and `layer v`. -/
theorem walk_visits_intermediate_layer {V : Type*} {G : SimpleGraph V} {L : ℕ}
    {layer : V → Fin L} (hL : IsLayeredGraph G L layer) {u v : V} (p : G.Walk u v)
    (k : Fin L) (hk : (layer u ≤ k ∧ k ≤ layer v) ∨ (layer v ≤ k ∧ k ≤ layer u)) :
    ∃ w ∈ p.support, layer w = k := by
  induction p with
  | nil =>
    refine ⟨_, SimpleGraph.Walk.start_mem_support _, ?_⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_antisymm h1 h2
    · exact le_antisymm h1 h2
  | @cons a b c hab q ih =>
    by_cases hak : layer a = k
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hak⟩
    · have hstep : Int.natAbs ((layer a : ℤ) - (layer b : ℤ)) ≤ 1 := hL a b hab
      have hhk : (layer b ≤ k ∧ k ≤ layer c) ∨ (layer c ≤ k ∧ k ≤ layer b) := by
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨?_, h2⟩
          have hlt : (layer a : ℕ) < (k : ℕ) :=
            lt_of_le_of_ne h1 (fun heq ↦ hak (Fin.ext heq))
          have habZ : (layer b : ℤ) ≤ (layer a : ℤ) + 1 := by omega
          exact Fin.le_def.mpr (by omega)
        · right
          refine ⟨h1, ?_⟩
          have hgt : (k : ℕ) < (layer a : ℕ) :=
            lt_of_le_of_ne h2 (fun heq ↦ hak (Fin.ext heq.symm))
          have habZ : (layer a : ℤ) ≤ (layer b : ℤ) + 1 := by omega
          exact Fin.le_def.mpr (by omega)
      obtain ⟨w, hw, hwk⟩ := ih hhk
      exact ⟨w, List.mem_cons_of_mem a hw, hwk⟩

/-- Hop-Distance Lower Bound in a Layered Architecture: every walk from `u` to `v` has length at
least `|layer u - layer v|`. -/
theorem layer_diff_le_walk_length {V : Type*} {G : SimpleGraph V} {L : ℕ}
    {layer : V → Fin L} (hL : IsLayeredGraph G L layer) {u v : V} (p : G.Walk u v) :
    Int.natAbs ((layer u : ℤ) - (layer v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : Int.natAbs ((layer a : ℤ) - (layer b : ℤ)) ≤ 1 := hL a b hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Vertex set of the 255-node 7-layer realistic IT infrastructure (`main.tex:108-131`):
100 workstations (layer 0), 30 security-layer-1 nodes (layer 1), 30 network nodes (layer 2),
30 security-layer-2 nodes (layer 3), 20 servers (layer 4), 30 security-layer-3 nodes (layer 5),
and 15 databases (layer 6). -/
abbrev RealisticNode : Type :=
  Fin 100 ⊕ Fin 30 ⊕ Fin 30 ⊕ Fin 30 ⊕ Fin 20 ⊕ Fin 30 ⊕ Fin 15

/-- Layer index `0, …, 6` of each node in the 255-node 7-layer infrastructure (`main.tex:110-119`):
functional layers are even (`0`: workstations, `2`: network, `4`: servers, `6`: databases) and
intermediary security barriers are odd (`1`, `3`, `5`). -/
def realisticLayer : RealisticNode → Fin 7
  | Sum.inl _ => ⟨0, by decide⟩
  | Sum.inr (Sum.inl _) => ⟨1, by decide⟩
  | Sum.inr (Sum.inr (Sum.inl _)) => ⟨2, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => ⟨3, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => ⟨4, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => ⟨5, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => ⟨6, by decide⟩

/-- The realistic 7-layer IT infrastructure has exactly `255` nodes (`main.tex:108-117`). -/
theorem realisticNode_card : Fintype.card RealisticNode = 255 := by
  simp [RealisticNode]

/-- Workstation-to-database containment in the 255-node 7-layer architecture (`main.tex:117-120,
260`): every walk from a workstation (layer 0) to a database (layer 6) has length at least `6`
and must pass through all three intermediary security layers (`1`, `3`, `5`). -/
theorem realistic_workstation_to_database_containment
    {G : SimpleGraph RealisticNode} (hL : IsLayeredGraph G 7 realisticLayer)
    (ws : Fin 100) (db : Fin 15)
    (p : G.Walk (Sum.inl ws) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr db))))))) :
    6 ≤ p.length ∧
      (∃ s₁ ∈ p.support, realisticLayer s₁ = ⟨1, by decide⟩) ∧
      (∃ s₂ ∈ p.support, realisticLayer s₂ = ⟨3, by decide⟩) ∧
      (∃ s₃ ∈ p.support, realisticLayer s₃ = ⟨5, by decide⟩) := by
  have hlen := layer_diff_le_walk_length hL p
  have hws : realisticLayer (Sum.inl ws) = ⟨0, by decide⟩ := rfl
  have hdb : realisticLayer
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr db)))))) = ⟨6, by decide⟩ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hws, hdb] at hlen
    simpa using hlen
  · exact walk_visits_intermediate_layer hL p ⟨1, by decide⟩
      (Or.inl ⟨by simp [hws], by simp [hdb]⟩)
  · exact walk_visits_intermediate_layer hL p ⟨3, by decide⟩
      (Or.inl ⟨by simp [hws], by simp [hdb]⟩)
  · exact walk_visits_intermediate_layer hL p ⟨5, by decide⟩
      (Or.inl ⟨by simp [hws], by simp [hdb]⟩)

/-! ### Unconditional Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Concrete 4-layer path graph `0 — 1 — 2 — 3` representing a minimal 4-tier benchmark network
(workstation 0, network 1, server 2, database 3; `main.tex:89`). -/
@[expose]
def benchmarkGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Computable decidability of adjacency on `benchmarkGraph`. -/
instance instDecidableBenchmarkGraphAdj : DecidableRel benchmarkGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

/-- Concrete 4-node cyber infrastructure with a critical server node (`IS_2 = 8`), low-risk
neighbors (`IS = 2, 3, 2`), symmetric positive link strengths on adjacent layers, and an exposed
unpatched critical node. -/
@[expose]
def benchmarkInfra : Infrastructure (Fin 4) where
  graph := benchmarkGraph
  initScore := ![2, 3, 8, 2]
  connStrength := Matrix.of fun i j ↦ if benchmarkGraph.Adj i j then (1 : ℝ) else 0
  noUpdate := ![false, false, true, false]
  internetExposed := ![false, false, true, false]

/-- Computable decidability of adjacency on `benchmarkInfra.graph`. -/
instance instDecidableBenchmarkInfraAdj : DecidableRel benchmarkInfra.graph.Adj :=
  instDecidableBenchmarkGraphAdj

/-- Concrete flag-free uniform 4-node infrastructure (`IS ≡ 3`) for testing recursive-minimization
stability regimes. -/
@[expose]
def benchmarkCleanInfra : Infrastructure (Fin 4) where
  graph := benchmarkGraph
  initScore := fun _ ↦ 3
  connStrength := benchmarkInfra.connStrength
  noUpdate := fun _ ↦ false
  internetExposed := fun _ ↦ false

/-- Computable decidability of adjacency on `benchmarkCleanInfra.graph`. -/
instance instDecidableBenchmarkCleanInfraAdj : DecidableRel benchmarkCleanInfra.graph.Adj :=
  instDecidableBenchmarkGraphAdj

/-- Concrete retention-dominant Hamiltonian weights `(λ₁, λ₂, λ₃, λ₄, λ₅) = (4, 1, 1, 1, 1)`. -/
def benchmarkStableWeights : HamiltonianWeights where
  lam1 := 4
  lam2 := 1
  lam3 := 1
  lam4 := 1
  lam5 := 1

/-- Concrete connectivity-dominant Hamiltonian weights `(λ₁, λ₂, λ₃, λ₄, λ₅) = (1, 10, 1, 1, 1)`. -/
def benchmarkUnstableWeights : HamiltonianWeights where
  lam1 := 1
  lam2 := 10
  lam3 := 1
  lam4 := 1
  lam5 := 1

/-- Joint non-vacuity witness for the main analytical, QUBO, 2-hop coupling, positive-definiteness,
and layered-containment theorems on the concrete 4-node 4-tier infrastructure `benchmarkInfra`:
all hypotheses hold simultaneously on a non-degenerate intended-domain network. -/
theorem benchmarkInfra_joint_nonvacuity [DecidableRel benchmarkInfra.graph.Adj] :
    benchmarkInfra.connStrength.IsSymm ∧
      (∀ i : Fin 4, benchmarkInfra.connStrength i i = 0) ∧
      (∀ i : Fin 4, 0 < benchmarkInfra.graph.degree i) ∧
      (benchmarkInfra.initScore 2 = 8 ∧ 7 ≤ benchmarkInfra.initScore 2) ∧
      IsLayeredGraph benchmarkInfra.graph 4 id ∧
      0 < ((rwLaplacian benchmarkInfra.graph)ᵀ * rwLaplacian benchmarkInfra.graph) 0 2 ∧
      (totalQuadMatrix benchmarkStableWeights benchmarkInfra).PosDef ∧
      (∃! fsStar : Fin 4 → ℝ,
        IsMinOn (totalHamiltonian benchmarkStableWeights benchmarkInfra) Set.univ fsStar ∧
          2 • (totalQuadMatrix benchmarkStableWeights benchmarkInfra *ᵥ fsStar) +
            totalLinearVec benchmarkStableWeights benchmarkInfra = 0) := by
  have hsymm : benchmarkInfra.connStrength.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, benchmarkInfra, Matrix.of_apply]
    by_cases h : benchmarkGraph.Adj j i
    · simp [h, h.symm]
    · have h' : ¬ benchmarkGraph.Adj i j := fun hij ↦ h hij.symm
      simp [h, h']
  have hdiag : ∀ i : Fin 4, benchmarkInfra.connStrength i i = 0 := by
    intro i
    simp [benchmarkInfra]
  have hdeg : ∀ i : Fin 4, 0 < benchmarkInfra.graph.degree i := by
    intro i
    rw [← benchmarkInfra.graph.card_neighborFinset_eq_degree (v := i)]
    fin_cases i
    · exact Finset.card_pos.mpr ⟨1, (benchmarkInfra.graph.mem_neighborFinset 0 1).mpr (Or.inl rfl)⟩
    · exact Finset.card_pos.mpr ⟨0, (benchmarkInfra.graph.mem_neighborFinset 1 0).mpr (Or.inr rfl)⟩
    · exact Finset.card_pos.mpr ⟨1, (benchmarkInfra.graph.mem_neighborFinset 2 1).mpr (Or.inr rfl)⟩
    · exact Finset.card_pos.mpr ⟨2, (benchmarkInfra.graph.mem_neighborFinset 3 2).mpr (Or.inr rfl)⟩
  have hlay : IsLayeredGraph benchmarkInfra.graph 4 id := by
    intro u v huv
    rcases huv with h | h <;> simp [id] <;> omega
  have h2hop :
      0 < ((rwLaplacian benchmarkInfra.graph)ᵀ * rwLaplacian benchmarkInfra.graph) 0 2 := by
    refine rwLaplacian_gram_pos_of_common_neighbor benchmarkInfra.graph hdeg (i := 1)
      (by decide) ?_ ?_ ?_
    · change ¬ ((0 : ℕ) + 1 = 2 ∨ 2 + 1 = 0); omega
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hdom : ∀ i : Fin 4,
      (|benchmarkStableWeights.lam2| / 2) * (∑ j : Fin 4, |benchmarkInfra.connStrength i j|) <
        benchmarkStableWeights.lam1 * benchmarkInfra.initScore i := by
    intro i
    fin_cases i <;>
      simp [benchmarkStableWeights, benchmarkInfra, Fin.sum_univ_four, benchmarkGraph] <;> norm_num
  have hpd : (totalQuadMatrix benchmarkStableWeights benchmarkInfra).PosDef :=
    totalQuadMatrix_posDef_of_diagDom hsymm (by norm_num [benchmarkStableWeights]) hdom
  exact ⟨hsymm, hdiag, hdeg, ⟨by simp [benchmarkInfra], by simp [benchmarkInfra]; norm_num⟩,
    hlay, h2hop, hpd,
    existsUnique_isMinOn_totalHamiltonian_of_posDef benchmarkStableWeights hsymm hdiag hdeg hpd⟩

/-- Joint non-vacuity witness for the three recursive-minimization stability regimes (absorbing
saturation at `10`, resilient non-maximal stable basin at `c = 3`, and destabilization under large
`λ₂`) on the concrete flag-free 4-node infrastructure `benchmarkCleanInfra`. -/
theorem stability_regimes_joint_nonvacuity [DecidableRel benchmarkCleanInfra.graph.Adj] :
    IsRecursiveFixedPoint benchmarkStableWeights benchmarkCleanInfra (maxScoreProfile (Fin 4)) ∧
      IsRecursiveFixedPoint benchmarkStableWeights benchmarkCleanInfra (fun _ ↦ ⟨2, by decide⟩) ∧
      ¬ IsRecursiveFixedPoint benchmarkUnstableWeights benchmarkCleanInfra
        (fun _ ↦ ⟨2, by decide⟩) := by
  have hsymm : benchmarkCleanInfra.connStrength.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, benchmarkCleanInfra, benchmarkInfra, Matrix.of_apply]
    by_cases h : benchmarkGraph.Adj j i
    · simp [h, h.symm]
    · have h' : ¬ benchmarkGraph.Adj i j := fun hij ↦ h hij.symm
      simp [h, h']
  have hdiag : ∀ i : Fin 4, benchmarkCleanInfra.connStrength i i = 0 := by
    intro i; simp [benchmarkCleanInfra, benchmarkInfra]
  have hS : ∀ i j : Fin 4, 0 ≤ benchmarkCleanInfra.connStrength i j := by
    intro i j
    dsimp only [benchmarkCleanInfra, benchmarkInfra, Matrix.of_apply]
    split_ifs <;> norm_num
  have hdeg : ∀ i : Fin 4, 0 < benchmarkCleanInfra.graph.degree i := by
    intro i
    rw [← benchmarkCleanInfra.graph.card_neighborFinset_eq_degree (v := i)]
    fin_cases i
    · exact Finset.card_pos.mpr
        ⟨1, (benchmarkCleanInfra.graph.mem_neighborFinset 0 1).mpr (Or.inl rfl)⟩
    · exact Finset.card_pos.mpr
        ⟨0, (benchmarkCleanInfra.graph.mem_neighborFinset 1 0).mpr (Or.inr rfl)⟩
    · exact Finset.card_pos.mpr
        ⟨1, (benchmarkCleanInfra.graph.mem_neighborFinset 2 1).mpr (Or.inr rfl)⟩
    · exact Finset.card_pos.mpr
        ⟨2, (benchmarkCleanInfra.graph.mem_neighborFinset 3 2).mpr (Or.inr rfl)⟩
  have hc3 : scoreVal ⟨2, by decide⟩ = 3 := by rw [scoreVal_mk]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact (maxScoreProfile_isRecursiveFixedPoint hdeg
      (by norm_num [benchmarkStableWeights]) (by norm_num [benchmarkStableWeights])
      (by norm_num [benchmarkStableWeights]) (by norm_num [benchmarkStableWeights])
      (by norm_num [benchmarkStableWeights]) hS).1
  · refine (uniform_strict_recursiveFixedPoint_of_dominant_lam1 hsymm hdiag hS hdeg
      (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num [benchmarkStableWeights])
      (by norm_num [benchmarkStableWeights]) (c := ⟨2, by decide⟩) (by decide) ?_).1
    intro i
    rw [hc3, Fin.sum_univ_four]
    fin_cases i <;>
      simp [benchmarkStableWeights, benchmarkCleanInfra, benchmarkInfra, benchmarkGraph] <;>
      norm_num
  · refine not_isRecursiveFixedPoint_uniform_of_large_lam2 hdeg (by simp)
      (by norm_num [benchmarkUnstableWeights]) (by norm_num [benchmarkUnstableWeights])
      (c := ⟨2, by decide⟩) (by decide) ?_
    rw [hc3]
    simp [benchmarkUnstableWeights, benchmarkCleanInfra, benchmarkInfra, Fin.sum_univ_four,
      benchmarkGraph]
    norm_num

end Papers.arxiv_2512_18305

end
