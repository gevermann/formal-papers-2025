module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.Combinatorics
public import Papers.arxiv_2504_06999.ProbabilityTools

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variance, Concentration, and L² Convergence for Length-Constrained Planar Matchings

This module proves the Section 2 probabilistic results for the maximum size `U_n(L)` of an
`L`-constrained planar matching in an inhomogeneous random bipartite subgraph of `K_{n,n}` with
independent Bernoulli edge states: the Efron–Stein variance bound, the high-probability two-sided
concentration bound via Chernoff and Turán's independent-set estimate on the intersection graph,
the unconditional pigeonhole lower expectation bound, and `L²` convergence to the mean.

## Main declarations

* `Papers.arxiv_2504_06999.variance_maxConstrainedPlanarMatchingSize_le`: Efron–Stein variance
  bound `Var[U_n(L)] ≤ 2 * E[U_n(L)]`.
* `Papers.arxiv_2504_06999.measureReal_maxConstrainedPlanarMatchingSize_between`: concentration of
  `U_n(L)` in `[n * p_av / (28 * L), 9 * n * p_av * L / 2]` with probability at least
  `1 - 2 * exp (-n * p_av * L / 16)` when `1 ≤ L ≤ n`.
* `Papers.arxiv_2504_06999.integral_maxConstrainedPlanarMatchingSize_ge_div_three`: lower bound
  `n * p_av / 3 ≤ E[U_n(L)]` via diagonal-shift pigeonhole extraction.
* `Papers.arxiv_2504_06999.integral_maxConstrainedPlanarMatchingSize_ge`: lower expectation bound
  `((n * p_av) / (28 * L)) * (1 - exp (-(3 * n * p_av * L / 32))) ≤ E[U_n(L)]`.
* `Papers.arxiv_2504_06999.integral_div_expectation_sub_one_sq_le`: normalized `L²` bound
  `E[(U_n(L) / E[U_n(L)] - 1)^2] ≤ 2 / E[U_n(L)]` whenever `0 < E[U_n(L)]`.
* `Papers.arxiv_2504_06999.tendsto_l2_maxConstrainedPlanarMatchingSize`: `E[U_n(L_n)] → ∞` and
  `E[(U_n(L_n) / E[U_n(L_n)] - 1)^2] → 0` when `1 ≤ L_n ≤ n` eventually and `n * p_av / L_n → ∞`.

## Source correspondence

* Section 2, Theorem 1, Eqs. (2.3), (2.4), (2.10), (2.12), and (2.13), and the post-Theorem 1
  expectation and `L²`-convergence estimates in `arXiv:2504.06999v1`.
-/

public section

namespace Papers.arxiv_2504_06999

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private lemma maxConstrainedPlanarMatchingSize_le_nat (n : ℕ) (L : ℝ)
    (y : Fin n × Fin n → Bool) :
    maxConstrainedPlanarMatchingSize n L y ≤ n := by
  rw [maxConstrainedPlanarMatchingSize_def]
  exact (maxPlanarMatchingSize_le _).2

private lemma measurable_maxConstrainedPlanarMatchingSize_eval {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) :
    Measurable (fun ω ↦ (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ)) :=
  (measurable_maxConstrainedPlanarMatchingSize n L).comp (Measurable.of_eval hY_meas)

private lemma memLp_two_maxConstrainedPlanarMatchingSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) :
    MemLp (fun ω ↦ (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ)) 2 P := by
  refine (memLp_const (n : ℝ)).mono'
    (measurable_maxConstrainedPlanarMatchingSize_eval L hY_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast maxConstrainedPlanarMatchingSize_le_nat n L (fun e ↦ Y e ω)

private lemma integrable_maxConstrainedPlanarMatchingSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) :
    Integrable (fun ω ↦ (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ)) P :=
  (memLp_two_maxConstrainedPlanarMatchingSize L hY_meas).integrable one_le_two

private lemma measurable_optConstrained_indicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e))
    (e : Fin n × Fin n) :
    Measurable
      (fun ω ↦ if e ∈ optConstrainedPlanarMatching n L (fun f ↦ Y f ω) then (1 : ℝ) else 0) :=
  (Measurable.of_discrete (f := fun y : Fin n × Fin n → Bool ↦
    if e ∈ optConstrainedPlanarMatching n L y then (1 : ℝ) else 0)).comp
    (Measurable.of_eval hY_meas)

private lemma integrable_optConstrained_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) (e : Fin n × Fin n) :
    Integrable
      (fun ω ↦ if e ∈ optConstrainedPlanarMatching n L (fun f ↦ Y f ω) then (1 : ℝ) else 0) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_optConstrained_indicator L hY_meas e).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma integral_sum_optConstrained_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) :
    ∑ e : Fin n × Fin n,
      ∫ ω, (if e ∈ optConstrainedPlanarMatching n L (fun f ↦ Y f ω) then (1 : ℝ) else 0) ∂P =
      ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
  rw [← integral_finsetSum Finset.univ fun e _ ↦ integrable_optConstrained_indicator L hY_meas e]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hcard :
      ∑ e : Fin n × Fin n,
          (if e ∈ optConstrainedPlanarMatching n L (fun f ↦ Y f ω) then (1 : ℝ) else 0) =
        ((optConstrainedPlanarMatching n L (fun f ↦ Y f ω)).card : ℝ) := by
    simp
  dsimp only
  rw [hcard, (optConstrainedPlanarMatching_spec n L (fun f ↦ Y f ω)).2.2]

/-- Efron–Stein variance bound for the maximum size `U_n(L)` of an `L`-constrained planar matching
under mutually independent Bernoulli edge states `Y`: `Var[U_n(L); P] ≤ 2 * E[U_n(L)]`. -/
theorem variance_maxConstrainedPlanarMatchingSize_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (L : ℝ)
    {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e))
    (hY_indep : iIndepFun Y P) :
    Var[fun ω ↦ (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ); P] ≤
      2 * ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
  let f : (Fin n × Fin n → Bool) → ℝ := fun y ↦ (maxConstrainedPlanarMatchingSize n L y : ℝ)
  let h : (Fin n × Fin n) → Bool → ℝ := fun _ _ ↦ 1
  let g : (Fin n × Fin n) → (Fin n × Fin n → Bool) → ℝ :=
    fun e y ↦ if e ∈ optConstrainedPlanarMatching n L y then 1 else 0
  have hf : Measurable f := measurable_maxConstrainedPlanarMatchingSize n L
  have hL2 : MemLp (fun ω ↦ f (fun e ↦ Y e ω)) 2 P :=
    memLp_two_maxConstrainedPlanarMatchingSize L hY_meas
  have hgm : ∀ e, Measurable (g e) := fun _ ↦ Measurable.of_discrete
  have hg01 : ∀ e y, 0 ≤ g e y ∧ g e y ≤ 1 := fun e y ↦ by
    dsimp only [g]
    split_ifs <;> norm_num
  have hdiff : ∀ e y b, |f y - f (Function.update y e b)| ≤
      h e (y e) * g e (Function.update y e b) + h e b * g e y := fun e y b ↦ by
    dsimp only [f, h, g]
    rw [one_mul, one_mul, add_comm]
    exact abs_maxConstrainedPlanarMatchingSize_update_sub_le L y e b
  have hbd := iIndepFun_variance_le_two_sum_efronStein_bound
    (fun e ↦ (hY_meas e).aemeasurable) hY_indep hf hL2
    (fun _ ↦ measurable_const) (fun _ ↦ memLp_const 1) hgm hg01 hdiff
  have hsum_eq :
      ∑ e : Fin n × Fin n,
        (∫ _ω, (1 : ℝ) ^ 2 ∂P) * ∫ ω, g e (fun f' ↦ Y f' ω) ∂P =
        ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
    simp_rw [one_pow, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one, one_mul]
    exact integral_sum_optConstrained_indicator L hY_meas
  simpa only [f, h, hsum_eq] using hbd

private noncomputable def constrainedActiveEdges {n : ℕ} (L : ℝ) (y : Fin n × Fin n → Bool) :
    Finset (Fin n × Fin n) :=
  (constrainedEdges n L).filter (fun e ↦ y e = true)

private lemma constrainedActiveEdges_card_eq_sum {n : ℕ} (L : ℝ) (y : Fin n × Fin n → Bool) :
    ((constrainedActiveEdges L y).card : ℝ) =
      ∑ e ∈ constrainedEdges n L, if y e = true then (1 : ℝ) else 0 := by
  simp [constrainedActiveEdges]

private lemma measurable_edgeIndicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) (e : Fin n × Fin n) :
    Measurable (fun ω ↦ if Y e ω = true then (1 : ℝ) else 0) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
    (hY_meas e)

private lemma integrable_edgeIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) (e : Fin n × Fin n) :
    Integrable (fun ω ↦ if Y e ω = true then (1 : ℝ) else 0) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_edgeIndicator hY_meas e).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma integral_edgeIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) (e : Fin n × Fin n) :
    ∫ ω, (if Y e ω = true then (1 : ℝ) else 0) ∂P = P.real {ω | Y e ω = true} := by
  have hs : MeasurableSet {ω | Y e ω = true} :=
    (hY_meas e) (MeasurableSet.singleton true)
  have hind : (fun ω ↦ if Y e ω = true then (1 : ℝ) else 0) =
      Set.indicator {ω | Y e ω = true} 1 := by
    ext ω
    simp [Set.indicator]
  rw [hind, integral_indicator_one hs]

private lemma measurable_constrainedActiveCard {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) :
    Measurable (fun ω ↦ ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ)) := by
  simp_rw [constrainedActiveEdges_card_eq_sum]
  exact Finset.measurable_sum _ fun e _ ↦ measurable_edgeIndicator hY_meas e

private lemma integrable_constrainedActiveCard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (L : ℝ) {Y : (Fin n × Fin n) → Ω → Bool}
    (hY_meas : ∀ e, Measurable (Y e)) :
    Integrable (fun ω ↦ ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ)) P := by
  simp_rw [constrainedActiveEdges_card_eq_sum]
  exact integrable_finsetSum _ fun e _ ↦ integrable_edgeIndicator hY_meas e

private lemma sum_edgeProb_eq_avg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L) (Y : (Fin n × Fin n) → Ω → Bool) :
    ∑ e ∈ constrainedEdges n L, P.real {ω | Y e ω = true} =
      avgEdgeProb n L (fun e ↦ P.real {ω | Y e ω = true}) * (constrainedEdgeCount n L : ℝ) := by
  rw [avgEdgeProb_def, div_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr (constrainedEdgeCount_pos hn (zero_le_one.trans hL1)).ne'

private lemma integral_constrainedActiveCard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) :
    ∫ ω, ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) ∂P =
      avgEdgeProb n L (fun e ↦ P.real {ω | Y e ω = true}) * (constrainedEdgeCount n L : ℝ) := by
  simp_rw [constrainedActiveEdges_card_eq_sum]
  rw [integral_finsetSum _ fun e _ ↦ integrable_edgeIndicator hY_meas e]
  simp_rw [integral_edgeIndicator hY_meas]
  exact sum_edgeProb_eq_avg_mul hn hL1 Y

private lemma measureReal_constrainedActiveCard_between {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hLn : L ≤ (n : ℝ)) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e))
    (hY_indep : iIndepFun Y P) :
    let p : Fin n × Fin n → ℝ := fun e ↦ P.real {ω | Y e ω = true}
    let p_av : ℝ := avgEdgeProb n L p
    1 - 2 * Real.exp (-((n : ℝ) * p_av * L / 16)) ≤
      P.real {ω | (n : ℝ) * p_av * L / 2 ≤
          ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) ∧
        ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) ≤
          9 * (n : ℝ) * p_av * L / 2} := by
  intro p p_av
  let X : (Fin n × Fin n) → Ω → ℝ := fun e ω ↦ if Y e ω = true then 1 else 0
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦ measurable_edgeIndicator hY_meas e
  have hX01 : ∀ e ∈ constrainedEdges n L, ∀ᵐ ω ∂P, X e ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro e _
    refine .of_forall fun ω ↦ ?_
    dsimp only [X]
    split_ifs <;> constructor <;> norm_num
  have hX_indep : iIndepFun X P :=
    hY_indep.comp (fun _ b ↦ if b = true then (1 : ℝ) else 0) fun _ ↦ Measurable.of_discrete
  have hch := iIndepFun_bernoulli_chernoff_twoSided
    (s := constrainedEdges n L) (fun e _ ↦ (hX_meas e).aemeasurable) hX01 hX_indep
    (γ := 1 / 2) (by norm_num) (le_refl _)
  let θ : ℝ := ∑ e ∈ constrainedEdges n L, ∫ ω, X e ω ∂P
  have hθ_eq : θ = p_av * (constrainedEdgeCount n L : ℝ) := by
    dsimp only [θ, X, p_av, p]
    simp_rw [integral_edgeIndicator hY_meas]
    exact sum_edgeProb_eq_avg_mul hn hL1 Y
  have hp_av_nn : 0 ≤ p_av :=
    (avgEdgeProb_nonneg_le_one hn (zero_le_one.trans hL1)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)).1
  obtain ⟨hzeta_lo, hzeta_hi⟩ := constrainedEdgeCount_bounds hL1 hLn
  have hθ_lo : (n : ℝ) * p_av * L ≤ θ := by
    rw [hθ_eq]
    calc (n : ℝ) * p_av * L = p_av * ((n : ℝ) * L) := by ring
      _ ≤ p_av * (constrainedEdgeCount n L : ℝ) := mul_le_mul_of_nonneg_left hzeta_lo hp_av_nn
  have hθ_hi : θ ≤ 3 * (n : ℝ) * p_av * L := by
    rw [hθ_eq]
    calc p_av * (constrainedEdgeCount n L : ℝ)
        ≤ p_av * (3 * (n : ℝ) * L) := mul_le_mul_of_nonneg_left hzeta_hi hp_av_nn
      _ = 3 * (n : ℝ) * p_av * L := by ring
  let Q : Ω → ℝ := fun ω ↦ ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ)
  have hQ_eq : ∀ ω, Q ω = ∑ e ∈ constrainedEdges n L, X e ω := fun ω ↦
    constrainedActiveEdges_card_eq_sum L (fun e ↦ Y e ω)
  let A : Set Ω := {ω | (n : ℝ) * p_av * L / 2 ≤ Q ω ∧ Q ω ≤ 9 * (n : ℝ) * p_av * L / 2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (measurable_constrainedActiveCard L hY_meas)).inter
      (measurableSet_le (measurable_constrainedActiveCard L hY_meas) measurable_const)
  have hAc_sub : Aᶜ ⊆ {ω | θ * (1 / 2) ≤ |(∑ e ∈ constrainedEdges n L, X e ω) - θ|} := by
    intro ω hω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, ← hQ_eq] at hω ⊢
    rcases lt_or_ge (Q ω) ((n : ℝ) * p_av * L / 2) with hlt | hge
    · have h1 : Q ω - θ ≤ -(θ / 2) := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hgt : 9 * (n : ℝ) * p_av * L / 2 < Q ω := hω hge
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hAc_le : P.real Aᶜ ≤ 2 * Real.exp (-((n : ℝ) * p_av * L / 16)) := by
    calc P.real Aᶜ
        ≤ P.real {ω | θ * (1 / 2) ≤ |(∑ e ∈ constrainedEdges n L, X e ω) - θ|} :=
          measureReal_mono hAc_sub
      _ ≤ 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * θ) := hch
      _ ≤ 2 * Real.exp (-((n : ℝ) * p_av * L / 16)) := by
          have hexp : -((1 / 2 : ℝ) ^ 2 / 4) * θ ≤ -((n : ℝ) * p_av * L / 16) := by linarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
  have hA_compl : P.real Aᶜ = 1 - P.real A := by
    rw [measureReal_compl hA_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

private lemma maxConstrainedPlanarMatchingSize_between_of_activeCard_between {n : ℕ} {L : ℝ}
    (hn : 1 ≤ n) (hL1 : 1 ≤ L) {p_av : ℝ} (hp_av : 0 < p_av) (y : Fin n × Fin n → Bool)
    (hQ_lo : (n : ℝ) * p_av * L / 2 ≤ ((constrainedActiveEdges L y).card : ℝ))
    (hQ_hi : ((constrainedActiveEdges L y).card : ℝ) ≤ 9 * (n : ℝ) * p_av * L / 2) :
    (n : ℝ) * p_av / (28 * L) ≤ (maxConstrainedPlanarMatchingSize n L y : ℝ) ∧
      (maxConstrainedPlanarMatchingSize n L y : ℝ) ≤ 9 * (n : ℝ) * p_av * L / 2 := by
  let S := constrainedActiveEdges L y
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hQ_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hpos_lo : (0 : ℝ) < (n : ℝ) * p_av * L / 2 := by positivity
    exact lt_of_lt_of_le hpos_lo hQ_lo
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hQ_pos)
  constructor
  · have hturan := turan_maxPlanarMatchingSize_ge hS_ne
    have h2m : 2 * ((intersectGraph S).edgeFinset.card : ℝ) ≤ (S.card : ℝ) * (6 * L ^ 2) :=
      twice_card_edges_intersectGraph_le hL0
        (Finset.filter_subset (fun e ↦ y e = true) (constrainedEdges n L))
    have hden_pos : 0 < 2 * (2 * ((intersectGraph S).edgeFinset.card : ℝ) + (S.card : ℝ)) := by
      positivity
    have hL_sq : 1 ≤ L ^ 2 := by nlinarith
    have hden_le : 2 * (2 * ((intersectGraph S).edgeFinset.card : ℝ) + (S.card : ℝ)) ≤
        14 * (S.card : ℝ) * L ^ 2 := by
      have hS_le : (S.card : ℝ) ≤ (S.card : ℝ) * L ^ 2 := by
        calc (S.card : ℝ) = (S.card : ℝ) * 1 := (mul_one _).symm
          _ ≤ (S.card : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq hQ_pos.le
      linarith
    have hlow1 : (S.card : ℝ) ^ 2 / (14 * (S.card : ℝ) * L ^ 2) ≤
        (S.card : ℝ) ^ 2 /
          (2 * (2 * ((intersectGraph S).edgeFinset.card : ℝ) + (S.card : ℝ))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have hlow2 : (S.card : ℝ) / (14 * L ^ 2) =
        (S.card : ℝ) ^ 2 / (14 * (S.card : ℝ) * L ^ 2) := by
      field_simp [hQ_pos.ne', (zero_lt_one.trans_le hL1).ne']
    have hlow3 : (n : ℝ) * p_av / (28 * L) ≤ (S.card : ℝ) / (14 * L ^ 2) := by
      have hdiv : ((n : ℝ) * p_av * L / 2) / (14 * L ^ 2) ≤ (S.card : ℝ) / (14 * L ^ 2) :=
        div_le_div_of_nonneg_right hQ_lo (by positivity)
      have heq : ((n : ℝ) * p_av * L / 2) / (14 * L ^ 2) = (n : ℝ) * p_av / (28 * L) := by
        field_simp [(zero_lt_one.trans_le hL1).ne']
        norm_num
      rwa [heq] at hdiv
    rw [maxConstrainedPlanarMatchingSize_def]
    change _ ≤ (maxPlanarMatchingSize S : ℝ)
    exact hlow3.trans ((hlow2 ▸ hlow1).trans hturan)
  · have hup : (maxPlanarMatchingSize S : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (maxPlanarMatchingSize_le S).1
    rw [maxConstrainedPlanarMatchingSize_def]
    exact hup.trans hQ_hi

/-- High-probability two-sided concentration bound for `U_n(L)` when `1 ≤ n` and `1 ≤ L ≤ n`:
`P(n * p_av / (28 * L) ≤ U_n(L) ≤ 9 * n * p_av * L / 2) ≥ 1 - 2 * exp (-n * p_av * L / 16)`. -/
theorem measureReal_maxConstrainedPlanarMatchingSize_between {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hLn : L ≤ (n : ℝ)) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e))
    (hY_indep : iIndepFun Y P) :
    let p : Fin n × Fin n → ℝ := fun e ↦ P.real {ω | Y e ω = true}
    let p_av : ℝ := avgEdgeProb n L p
    1 - 2 * Real.exp (-((n : ℝ) * p_av * L / 16)) ≤
      P.real {ω | (n : ℝ) * p_av / (28 * L) ≤
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
        (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
          9 * (n : ℝ) * p_av * L / 2} := by
  intro p p_av
  have hp_av_nn : 0 ≤ p_av :=
    (avgEdgeProb_nonneg_le_one hn (zero_le_one.trans hL1)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)).1
  rcases eq_or_lt_of_le hp_av_nn with hp0 | hp_pos
  · have hneg : 1 - 2 * Real.exp (-((n : ℝ) * p_av * L / 16)) ≤ 0 := by
      rw [← hp0]
      norm_num
    exact hneg.trans measureReal_nonneg
  · have hQ := measureReal_constrainedActiveCard_between hn hL1 hLn hY_meas hY_indep
    have hsub :
        {ω | (n : ℝ) * p_av * L / 2 ≤ ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) ∧
          ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) ≤ 9 * (n : ℝ) * p_av * L / 2} ⊆
        {ω | (n : ℝ) * p_av / (28 * L) ≤
            (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
            9 * (n : ℝ) * p_av * L / 2} := fun ω ⟨h1, h2⟩ ↦
      maxConstrainedPlanarMatchingSize_between_of_activeCard_between hn hL1 hp_pos _ h1 h2
    exact hQ.trans (measureReal_mono hsub)

private lemma constrainedActiveCard_div_le_maxConstrainedPlanarMatchingSize {n : ℕ} {L : ℝ}
    (hL1 : 1 ≤ L) (y : Fin n × Fin n → Bool) :
    ((constrainedActiveEdges L y).card : ℝ) / (3 * L) ≤
      (maxConstrainedPlanarMatchingSize n L y : ℝ) := by
  obtain ⟨M, hMS, hM, hcard⟩ := exists_constrainedPlanarMatching_card_ge hL1
    (Finset.filter_subset (fun e ↦ y e = true) (constrainedEdges n L))
  have hle : M.card ≤ maxConstrainedPlanarMatchingSize n L y := by
    rw [maxConstrainedPlanarMatchingSize_def]
    exact card_le_maxPlanarMatchingSize hMS ((isLengthConstrainedPlanarMatching_iff L M).mp hM).1
  exact hcard.trans (Nat.cast_le.mpr hle)

/-- Pigeonhole expectation lower bound: for `1 ≤ n` and `1 ≤ L ≤ n`,
`n * p_av / 3 ≤ E[U_n(L)]`. -/
theorem integral_maxConstrainedPlanarMatchingSize_ge_div_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hLn : L ≤ (n : ℝ)) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) :
    let p : Fin n × Fin n → ℝ := fun e ↦ P.real {ω | Y e ω = true}
    let p_av : ℝ := avgEdgeProb n L p
    (n : ℝ) * p_av / 3 ≤
      ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
  intro p p_av
  have hp_av_nn : 0 ≤ p_av :=
    (avgEdgeProb_nonneg_le_one hn (zero_le_one.trans hL1)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)).1
  have hint_Q : Integrable
      (fun ω ↦ ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) / (3 * L)) P :=
    (integrable_constrainedActiveCard L hY_meas).div_const (3 * L)
  have hint_U := integrable_maxConstrainedPlanarMatchingSize (P := P) L hY_meas
  have hmono :
      ∫ ω, ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) / (3 * L) ∂P ≤
        ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P :=
    integral_mono hint_Q hint_U fun ω ↦
      constrainedActiveCard_div_le_maxConstrainedPlanarMatchingSize hL1 (fun e ↦ Y e ω)
  have hEQ : ∫ ω, ((constrainedActiveEdges L (fun e ↦ Y e ω)).card : ℝ) / (3 * L) ∂P =
      p_av * (constrainedEdgeCount n L : ℝ) / (3 * L) := by
    rw [integral_div, integral_constrainedActiveCard hn hL1 hY_meas]
  have hzeta_lo : (n : ℝ) * L ≤ (constrainedEdgeCount n L : ℝ) :=
    (constrainedEdgeCount_bounds hL1 hLn).1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hlow : (n : ℝ) * p_av / 3 ≤ p_av * (constrainedEdgeCount n L : ℝ) / (3 * L) := by
    have heq : (n : ℝ) * p_av / 3 = (p_av * ((n : ℝ) * L)) / (3 * L) := by
      field_simp [hL_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzeta_lo hp_av_nn) (by positivity)
  exact hlow.trans (hEQ ▸ hmono)

/-- Lower expectation bound for `U_n(L)` when `1 ≤ n` and `1 ≤ L ≤ n`:
`(n * p_av / (28 * L)) * (1 - exp (-(3 * n * p_av * L / 32))) ≤ E[U_n(L)]`. -/
theorem integral_maxConstrainedPlanarMatchingSize_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hLn : L ≤ (n : ℝ)) {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e)) :
    let p : Fin n × Fin n → ℝ := fun e ↦ P.real {ω | Y e ω = true}
    let p_av : ℝ := avgEdgeProb n L p
    ((n : ℝ) * p_av / (28 * L)) * (1 - Real.exp (-(3 * (n : ℝ) * p_av * L / 32))) ≤
      ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
  intro p p_av
  have hp_av_nn : 0 ≤ p_av :=
    (avgEdgeProb_nonneg_le_one hn (zero_le_one.trans hL1)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)).1
  have hcoeff_nn : 0 ≤ (n : ℝ) * p_av / (28 * L) := by positivity
  have hexp_le : 1 - Real.exp (-(3 * (n : ℝ) * p_av * L / 32)) ≤ 1 := by
    linarith [Real.exp_pos (-(3 * (n : ℝ) * p_av * L / 32))]
  have h1 : ((n : ℝ) * p_av / (28 * L)) * (1 - Real.exp (-(3 * (n : ℝ) * p_av * L / 32))) ≤
      (n : ℝ) * p_av / (28 * L) :=
    (mul_le_mul_of_nonneg_left hexp_le hcoeff_nn).trans_eq (mul_one _)
  have h2 : (n : ℝ) * p_av / (28 * L) ≤ (n : ℝ) * p_av / 3 :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hp_av_nn) (by norm_num) (by linarith)
  exact (h1.trans h2).trans
    (integral_maxConstrainedPlanarMatchingSize_ge_div_three hn hL1 hLn hY_meas)

/-- Normalized second-moment deviation bound: whenever `0 < E[U_n(L)]`,
`E[(U_n(L) / E[U_n(L)] - 1)^2] ≤ 2 / E[U_n(L)]`. -/
theorem integral_div_expectation_sub_one_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L : ℝ}
    {Y : (Fin n × Fin n) → Ω → Bool} (hY_meas : ∀ e, Measurable (Y e))
    (hY_indep : iIndepFun Y P)
    (hE_pos : 0 < ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P) :
    ∫ ω, ((maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) /
        (∫ ω', (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω') : ℝ) ∂P) - 1) ^ 2 ∂P ≤
      2 / ∫ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∂P := by
  let U : Ω → ℝ := fun ω ↦ (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ)
  let μ : ℝ := ∫ ω, U ω ∂P
  have hμ_ne : μ ≠ 0 := hE_pos.ne'
  have hU_meas : Measurable U := measurable_maxConstrainedPlanarMatchingSize_eval L hY_meas
  have hrew : ∀ ω, (U ω / μ - 1) ^ 2 = (U ω - μ) ^ 2 / μ ^ 2 := fun ω ↦ by
    field_simp [hμ_ne]
  have heq : ∫ ω, (U ω / μ - 1) ^ 2 ∂P = Var[U; P] / μ ^ 2 := by
    simp_rw [hrew, integral_div, ProbabilityTheory.variance_eq_integral hU_meas.aemeasurable]
    rfl
  have hvar := variance_maxConstrainedPlanarMatchingSize_le L hY_meas hY_indep
  calc ∫ ω, (U ω / μ - 1) ^ 2 ∂P
      = Var[U; P] / μ ^ 2 := heq
    _ ≤ (2 * μ) / μ ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg μ)
    _ = 2 / μ := by field_simp [hμ_ne]

/-- `L²` convergence of `U_n(L_n)`: if `1 ≤ L_n ≤ n` eventually and `n * p_av(L_n) / L_n → ∞`,
then `E[U_n(L_n)] → ∞` and `E[(U_n(L_n) / E[U_n(L_n)] - 1)^2] → 0`. -/
theorem tendsto_l2_maxConstrainedPlanarMatchingSize {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {L : ℕ → ℝ}
    {Y : ∀ n, (Fin n × Fin n) → Ω n → Bool}
    (hL : ∀ᶠ n in atTop, 1 ≤ L n ∧ L n ≤ (n : ℝ))
    (hY_meas : ∀ n e, Measurable (Y n e))
    (hY_indep : ∀ n, iIndepFun (Y n) (P n))
    (h_tendsto : Tendsto
      (fun (n : ℕ) ↦
        (n : ℝ) * avgEdgeProb n (L n) (fun e ↦ (P n).real {ω | Y n e ω = true}) / L n)
      atTop atTop) :
    Tendsto
      (fun n ↦ ∫ ω, (maxConstrainedPlanarMatchingSize n (L n) (fun e ↦ Y n e ω) : ℝ) ∂(P n))
      atTop atTop ∧
    Tendsto
      (fun n ↦ ∫ ω, ((maxConstrainedPlanarMatchingSize n (L n) (fun e ↦ Y n e ω) : ℝ) /
        (∫ ω', (maxConstrainedPlanarMatchingSize n (L n) (fun e ↦ Y n e ω') : ℝ) ∂(P n)) -
          1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  let E : ℕ → ℝ :=
    fun n ↦ ∫ ω, (maxConstrainedPlanarMatchingSize n (L n) (fun e ↦ Y n e ω) : ℝ) ∂(P n)
  let R : ℕ → ℝ := fun (n : ℕ) ↦
    (n : ℝ) * avgEdgeProb n (L n) (fun e ↦ (P n).real {ω | Y n e ω = true}) / L n
  have hE_ge : ∀ᶠ n in atTop, R n / 3 ≤ E n := by
    filter_upwards [hL, eventually_ge_atTop (1 : ℕ)] with n ⟨hL1, hLn⟩ hn1
    let p_av : ℝ := avgEdgeProb n (L n) (fun e ↦ (P n).real {ω | Y n e ω = true})
    have hp_av_nn : 0 ≤ p_av :=
      (avgEdgeProb_nonneg_le_one hn1 (zero_le_one.trans hL1)
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)).1
    have hR_le : R n / 3 ≤ (n : ℝ) * p_av / 3 := by
      have hdivL : (n : ℝ) * p_av / L n ≤ (n : ℝ) * p_av :=
        div_le_self (mul_nonneg (Nat.cast_nonneg n) hp_av_nn) hL1
      exact div_le_div_of_nonneg_right hdivL (by norm_num)
    exact hR_le.trans
      (integral_maxConstrainedPlanarMatchingSize_ge_div_three hn1 hL1 hLn (hY_meas n))
  have hR_div : Tendsto (fun n ↦ R n / 3) atTop atTop :=
    h_tendsto.atTop_div_const (by norm_num)
  have hE_top : Tendsto E atTop atTop := tendsto_atTop_mono' atTop hE_ge hR_div
  refine ⟨hE_top, ?_⟩
  have hE_pos : ∀ᶠ n in atTop, 0 < E n := hE_top.eventually (eventually_gt_atTop 0)
  have hupper : ∀ᶠ n in atTop,
      ∫ ω, ((maxConstrainedPlanarMatchingSize n (L n) (fun e ↦ Y n e ω) : ℝ) / E n - 1) ^ 2
          ∂(P n) ≤ 2 / E n := by
    filter_upwards [hE_pos] with n hn_pos
    exact integral_div_expectation_sub_one_sq_le (hY_meas n) (hY_indep n) hn_pos
  have hzero : Tendsto (fun n ↦ 2 / E n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hE_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) hupper

end Papers.arxiv_2504_06999
