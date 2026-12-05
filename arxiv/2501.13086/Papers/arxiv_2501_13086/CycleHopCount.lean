module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh Srivastava,
   and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2501_13086.DijkstraCoupling
public import Papers.arxiv_2501_13086.PercolationEquivalence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cycle Network Hopcount, Competing-Exponential Correction, and Dijkstra Peeling Coupling

Formalizes Lemma 1 (`\label{lem:cycle}`, eqs. (11)--(23)) of `arXiv:2501.13086v1` on
`SimpleGraph.cycleGraph n` under standard Lean axioms with zero `sorry`s.
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-! ### 1. Canonical `SimpleGraph.cycleGraph n` Helpers and Boundary Cut Exponentials -/

section CycleGraphHelpers

theorem degree_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) : (cycleGraph n).degree u = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact SimpleGraph.cycleGraph_degree_three_le

theorem isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := degree_cycleGraph hn

theorem connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact SimpleGraph.connected_cycleGraph_add_one

theorem auxEdgeRate_cycleGraph {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (h : (cycleGraph n).Adj u v) :
    auxEdgeRate (cycleGraph n) 1 (AuxEdge.internal h) = 1 / 2 ∧
      auxEdgeRate (cycleGraph n) 1 (AuxEdge.toSource (cycleGraph n) u) = 1 / (n : ℝ) := by
  simp [auxEdgeRate_internal, auxEdgeRate_toSource, degree_cycleGraph hn]

private lemma toSource_inj (n : ℕ) : Function.Injective (AuxEdge.toSource (cycleGraph n)) :=
  fun _ _ h ↦ Option.some.inj (by simpa using congrArg (fun e ↦ e.val.1) h)

/-- Source cut edges `{(u, none) | u ∈ B}` in `AuxEdge (cycleGraph n)`. -/
def cycleSourceCutEdges (n : ℕ) (B : Finset (Fin n)) : Finset (AuxEdge (cycleGraph n)) :=
  B.map ⟨AuxEdge.toSource (cycleGraph n), toSource_inj n⟩

@[simp] lemma card_cycleSourceCutEdges (n : ℕ) (B : Finset (Fin n)) :
    (cycleSourceCutEdges n B).card = B.card := Finset.card_map _

lemma cycleSourceCutEdges_nonempty (n : ℕ) {B : Finset (Fin n)} (hB : B.Nonempty) :
    (cycleSourceCutEdges n B).Nonempty := hB.map

private lemma internal_notMem_cycleSourceCutEdges (n : ℕ) (B : Finset (Fin n)) {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : AuxEdge.internal h ∉ cycleSourceCutEdges n B := by
  simp only [cycleSourceCutEdges, Finset.mem_map, not_exists, not_and]
  exact fun _ _ ↦ (AuxEdge.internal_ne_toSource h).symm

theorem sum_cycleSourceCutEdges_auxEdgeRate (n : ℕ) (B : Finset (Fin n)) :
    ∑ e ∈ cycleSourceCutEdges n B, auxEdgeRate (cycleGraph n) 1 e = (B.card : ℝ) / (n : ℝ) := by
  rw [cycleSourceCutEdges, Finset.sum_map]; simp [auxEdgeRate_toSource, div_eq_mul_inv]

theorem hasLaw_cycleInternalPairMin {n : ℕ} (hn : 3 ≤ n) {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : (cycleGraph n).Adj u₁ v₁) (h₂ : (cycleGraph n).Adj u₂ v₂)
    (hne : AuxEdge.internal h₁ ≠ AuxEdge.internal h₂) :
    HasLaw (fun ω : AuxEdge (cycleGraph n) → ℝ ↦
        ({AuxEdge.internal h₁, AuxEdge.internal h₂} : Finset (AuxEdge (cycleGraph n))).inf'
          (Finset.insert_nonempty _ _) fun e ↦ ω e)
      (expMeasure 1) (auxWeightMeasure (cycleGraph n) 1) := by
  have h := hasLaw_cutInf_auxEdgeWeight (cycleGraph n) zero_lt_one
    (S := {AuxEdge.internal h₁, AuxEdge.internal h₂}) (Finset.insert_nonempty _ _)
  have hsum : ∑ e ∈ ({AuxEdge.internal h₁, AuxEdge.internal h₂} :
      Finset (AuxEdge (cycleGraph n))), auxEdgeRate (cycleGraph n) 1 e = 1 := by
    rw [Finset.sum_pair hne, (auxEdgeRate_cycleGraph hn h₁).1, (auxEdgeRate_cycleGraph hn h₂).1]
    ring
  rwa [hsum] at h

theorem hasLaw_cycleSourceCutMin (n : ℕ) {B : Finset (Fin n)} (hB : B.Nonempty) :
    HasLaw (fun ω : AuxEdge (cycleGraph n) → ℝ ↦
        (cycleSourceCutEdges n B).inf' (cycleSourceCutEdges_nonempty n hB) fun e ↦ ω e)
      (expMeasure ((B.card : ℝ) / (n : ℝ))) (auxWeightMeasure (cycleGraph n) 1) := by
  have h := hasLaw_cutInf_auxEdgeWeight (cycleGraph n) zero_lt_one
    (S := cycleSourceCutEdges n B) (cycleSourceCutEdges_nonempty n hB)
  rwa [sum_cycleSourceCutEdges_auxEdgeRate n B] at h

private lemma indepFun_cutInf_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {rate : ℝ} (hrate : 0 < rate) {S T : Finset (AuxEdge G)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) :
    IndepFun (fun ω : AuxEdge G → ℝ ↦ S.inf' hS fun e ↦ ω e)
      (fun ω : AuxEdge G → ℝ ↦ T.inf' hT fun e ↦ ω e) (auxWeightMeasure G rate) := by
  have : Nonempty S := hS.to_subtype; have : Nonempty T := hT.to_subtype
  have hinf : ∀ (U : Finset (AuxEdge G)) (hU : U.Nonempty) [Nonempty U],
      (fun ω : AuxEdge G → ℝ ↦ U.inf' hU fun e ↦ ω e) =
        (fun f : U → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty f) ∘ fun ω e ↦ ω e.1 :=
    fun U hU _ ↦ funext fun ω ↦ by
      dsimp only [Function.comp_apply]; refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]; exact fun e _ ↦ Finset.inf'_le (fun e' ↦ ω e') e.2
      · rw [Finset.le_inf'_iff]
        exact fun e he ↦ Finset.inf'_le (fun e' : U ↦ ω e'.1) (Finset.mem_univ ⟨e, he⟩)
  rw [hinf S hS, hinf T hT]
  refine ((iIndepFun_auxEdgeWeight G hrate).indepFun_finset S T hST
    (fun _ ↦ measurable_pi_apply _)).comp ?_ ?_ <;>
    · simp_rw [Finset.inf'_univ_eq_ciInf]; exact Measurable.iInf fun e ↦ measurable_pi_apply e

private lemma measureReal_lt_indep_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hindep : IndepFun X Y P)
    (hX : HasLaw X (expMeasure a) P) (hY : HasLaw Y (expMeasure b) P) :
    P.real {ω | X ω < Y ω} = a / (a + b) := by
  have := isProbabilityMeasure_expMeasure ha; have := isProbabilityMeasure_expMeasure hb
  have := hX.isFiniteMeasure
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [(hindep.hasLaw_prod hX hY).measureReal_eq hmeas, ← integral_indicator_one hmeas,
    integral_prod (Set.indicator {z : ℝ × ℝ | z.1 < z.2} (1 : ℝ × ℝ → ℝ))
      ((integrable_const (1 : ℝ)).indicator hmeas)]
  have hae : (fun x : ℝ ↦ ∫ y : ℝ, Set.indicator {z : ℝ × ℝ | z.1 < z.2} (1 : ℝ × ℝ → ℝ) (x, y)
      ∂(expMeasure b)) =ᵐ[expMeasure a] fun x : ℝ ↦ Real.exp ((-b) * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure a] with x hx
    rw [show (fun y ↦ Set.indicator {z : ℝ × ℝ | z.1 < z.2} (1 : ℝ × ℝ → ℝ) (x, y)) =
        Set.indicator (Ioi x) (1 : ℝ → ℝ) from by ext y; simp [Set.indicator_apply],
      integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure hb x, ite_eq_left hx.le, neg_mul]
  rw [integral_congr_ae hae]
  simpa [mgf, sub_neg_eq_add] using TauCeti.Probability.mgf_id_expMeasure ha (by linarith : -b < a)

theorem measureReal_cycleInternalPairMin_lt_sourceCutMin {n : ℕ} (hn : 3 ≤ n)
    {u₁ v₁ u₂ v₂ : Fin n} (h₁ : (cycleGraph n).Adj u₁ v₁)
    (h₂ : (cycleGraph n).Adj u₂ v₂) (hne : AuxEdge.internal h₁ ≠ AuxEdge.internal h₂)
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    (auxWeightMeasure (cycleGraph n) 1).real
      {ω | ({AuxEdge.internal h₁, AuxEdge.internal h₂} : Finset (AuxEdge (cycleGraph n))).inf'
          (Finset.insert_nonempty _ _) (fun e ↦ ω e) <
          (cycleSourceCutEdges n B).inf' (cycleSourceCutEdges_nonempty n hB) (fun e ↦ ω e)} =
      (n : ℝ) / ((n : ℝ) + (B.card : ℝ)) := by
  have hdisj : Disjoint ({AuxEdge.internal h₁, AuxEdge.internal h₂} :
      Finset (AuxEdge (cycleGraph n))) (cycleSourceCutEdges n B) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨internal_notMem_cycleSourceCutEdges n B h₁, internal_notMem_cycleSourceCutEdges n B h₂⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcomp := measureReal_lt_indep_exp zero_lt_one
    (div_pos (Nat.cast_pos.mpr hB.card_pos) hn_pos)
    (indepFun_cutInf_aux (cycleGraph n) zero_lt_one (Finset.insert_nonempty _ _)
      (cycleSourceCutEdges_nonempty n hB) hdisj)
    (hasLaw_cycleInternalPairMin hn h₁ h₂ hne) (hasLaw_cycleSourceCutMin n hB)
  rw [hcomp]; have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp

end CycleGraphHelpers

/-! ### 2. Case-1 Correction of Eqs. (12)--(15) and Gaussian Moment -/

section RefutationAndGaussianMoment

theorem cycleCompetingExp_ne_paperTransitionProb {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) :
    1 / (1 + (i : ℝ) / (n : ℝ)) = (n : ℝ) / ((n : ℝ) + (i : ℝ)) ∧
      (n : ℝ) / ((n : ℝ) + (i : ℝ)) - ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1) =
        ((n : ℝ) + (i : ℝ) ^ 2) / (((n : ℝ) + (i : ℝ)) * ((n : ℝ) + 1)) ∧
      ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1) < (n : ℝ) / ((n : ℝ) + (i : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : 1 / (1 + (i : ℝ) / (n : ℝ)) = (n : ℝ) / ((n : ℝ) + (i : ℝ)) := by field_simp
  have hdiff : (n : ℝ) / ((n : ℝ) + (i : ℝ)) - ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1) =
      ((n : ℝ) + (i : ℝ) ^ 2) / (((n : ℝ) + (i : ℝ)) * ((n : ℝ) + 1)) := by
    have : (n : ℝ) + (i : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hpos : 0 < ((n : ℝ) + (i : ℝ) ^ 2) / (((n : ℝ) + (i : ℝ)) * ((n : ℝ) + 1)) := by positivity
  exact ⟨h1, hdiff, by linarith⟩

/-- Paper's continuation probability `(n - i) / (n + 1)` from the uncoupled cycle chain. -/
noncomputable def paperCycleContinueProb (n i : ℕ) : ℝ := ((n - i : ℕ) : ℝ) / ((n : ℝ) + 1)

/-- Paper's absorption probability term at step `j`. -/
noncomputable def paperCycleAbsorbTerm (n j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 / ((n : ℝ) + 1)) * ∏ i ∈ Finset.range (j - 1), paperCycleContinueProb n i

theorem prod_one_sub_div_le_exp_neg_sum {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n + 1) :
    (∏ i ∈ Finset.range (j - 1), (1 - (i : ℝ) / (n : ℝ))) ≤
      Real.exp (-∑ i ∈ Finset.range (j - 1), (i : ℝ) / (n : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
  · have hi_lt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hi_lt.le
  · linarith [Real.add_one_le_exp (-((i : ℝ) / (n : ℝ)))]

theorem sum_range_div_eq (n m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ) / (n : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) := by
  rw [← Finset.sum_div]; have h : (∑ i ∈ Finset.range m, (i : ℝ)) =
      (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h, div_div]

theorem integral_Ioi_sq_mul_exp_neg_sq :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2))) = Real.sqrt Real.pi / 4 := by
  have hgamma : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hint := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two] at hint
  have hcongr : (∫ x in Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) •
      (Real.exp (-(x ^ (2 : ℝ))) * (x ^ (2 : ℝ)) ^ ((3 / 2 : ℝ) - 1))) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hr1 : x ^ ((2 : ℝ) - 1) = x := by norm_num [Real.rpow_one]
    have hr2 : (x ^ (2 : ℝ)) ^ ((3 / 2 : ℝ) - 1) = x := by
      rw [← Real.rpow_mul hx.le]; norm_num [Real.rpow_one]
    rw [smul_eq_mul, hr1, hr2, Real.rpow_two]; ring
  linarith

end RefutationAndGaussianMoment

/-! ### 3. Corrected Cycle Peeling Chain and $\Theta(\sqrt{n})$ Bounds -/

section CyclePeelingChain

/-- Absorption probability of the corrected cycle peeling chain at stage `k`. -/
noncomputable def cycleStageAbsorbProb (n k : ℕ) : ℝ :=
  if k < n then (k : ℝ) / ((n : ℝ) + (k : ℝ)) else 1

/-- Survival probability of the corrected cycle peeling chain after `m` stages. -/
noncomputable def cycleStageSurvProb (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 (m + 1), (1 - cycleStageAbsorbProb n j)

/-- Stopping probability of the corrected cycle peeling chain at stage `k`. -/
noncomputable def cycleStageStopProb (n k : ℕ) : ℝ :=
  (∏ j ∈ Finset.Ico 1 k, (1 - cycleStageAbsorbProb n j)) * cycleStageAbsorbProb n k

/-- Expected hopcount of the corrected cycle peeling chain on `n` nodes. -/
noncomputable def cycleExpectedHopCount (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k * (k : ℝ)

@[simp] lemma cycleStageSurvProb_zero (n : ℕ) : cycleStageSurvProb n 0 = 1 := by
  simp [cycleStageSurvProb]

lemma cycleStageSurvProb_succ (n m : ℕ) :
    cycleStageSurvProb n (m + 1) =
      cycleStageSurvProb n m * (1 - cycleStageAbsorbProb n (m + 1)) := by
  rw [cycleStageSurvProb, cycleStageSurvProb, Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_pos m),
    Finset.prod_insert Finset.right_notMem_Ico, mul_comm]

lemma cycleStageSurvProb_eq_zero_of_le {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    cycleStageSurvProb n m = 0 :=
  Finset.prod_eq_zero (i := n) (Finset.mem_Ico.mpr ⟨hn, by omega⟩) (by simp [cycleStageAbsorbProb])

theorem cycleStageAbsorbProb_mem_Icc {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 ≤ cycleStageAbsorbProb n k ∧ cycleStageAbsorbProb n k ≤ 1 := by
  rw [cycleStageAbsorbProb]; split_ifs
  · have hden : 0 < (n : ℝ) + (k : ℝ) := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem one_sub_cycleStageAbsorbProb_of_lt {n k : ℕ} (hk : k < n) :
    1 - cycleStageAbsorbProb n k = (n : ℝ) / ((n : ℝ) + (k : ℝ)) := by
  rw [cycleStageAbsorbProb, ite_eq_left hk]
  have hden : (n : ℝ) + (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  field_simp; ring

theorem cycleStageSurvProb_mem_Icc {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ cycleStageSurvProb n m ∧ cycleStageSurvProb n m ≤ 1 := by
  induction m with | zero => simp | succ m ih =>
    rw [cycleStageSurvProb_succ]; have := cycleStageAbsorbProb_mem_Icc hn (m + 1)
    exact ⟨mul_nonneg ih.1 (by linarith),
      (mul_le_mul ih.2 (by linarith) (by linarith) zero_le_one).trans_eq (mul_one 1)⟩

theorem cycleStageSurvProb_anti {n : ℕ} (hn : 1 ≤ n) : Antitone (cycleStageSurvProb n) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [cycleStageSurvProb_succ]; exact mul_le_of_le_one_right
      (cycleStageSurvProb_mem_Icc hn m).1 (by linarith [(cycleStageAbsorbProb_mem_Icc hn (m +
        1)).1])

theorem cycleStageStopProb_nonneg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ cycleStageStopProb n k :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ by linarith [(cycleStageAbsorbProb_mem_Icc hn j).2])
    (cycleStageAbsorbProb_mem_Icc hn k).1

theorem cycleStageStopProb_eq_sub {n k : ℕ} (hk : 1 ≤ k) :
    cycleStageStopProb n k = cycleStageSurvProb n (k - 1) - cycleStageSurvProb n k := by
  cases k with | zero => omega | succ m =>
    rw [Nat.add_sub_cancel, cycleStageSurvProb_succ, cycleStageStopProb, cycleStageSurvProb]; ring

theorem sum_cycleStageStopProb_eq_one_sub {n : ℕ} (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k = 1 - cycleStageSurvProb n m := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, cycleStageStopProb_eq_sub (Nat.succ_pos m)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

theorem sum_cycleStageStopProb_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k = 1 := by
  rw [sum_cycleStageStopProb_eq_one_sub, cycleStageSurvProb_eq_zero_of_le hn le_rfl, sub_zero]

theorem mul_cycleStageSurvProb_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (m : ℝ) * cycleStageSurvProb n m =
      (n : ℝ) * (cycleStageSurvProb n (m - 1) - cycleStageSurvProb n m) := by
  cases m with | zero => omega | succ k =>
    simp only [Nat.add_sub_cancel, cycleStageSurvProb_succ, one_sub_cycleStageAbsorbProb_of_lt hmn]
    have hden : (n : ℝ) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
    field_simp; ring

theorem cycleStageStopProb_le_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cycleStageStopProb n k ≤ (k : ℝ) / (n : ℝ) := by
  have hprod : ∏ j ∈ Finset.Ico 1 k, (1 - cycleStageAbsorbProb n j) ≤ 1 := Finset.prod_le_one₀
    (fun j _ ↦ by linarith [(cycleStageAbsorbProb_mem_Icc hn j).2])
    (fun j _ ↦ by linarith [(cycleStageAbsorbProb_mem_Icc hn j).1])
  have habs : cycleStageAbsorbProb n k ≤ (k : ℝ) / (n : ℝ) := by
    rw [cycleStageAbsorbProb]; split_ifs with hlt
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Nat.cast_pos.mpr hn)
        (le_add_of_nonneg_right (Nat.cast_nonneg k))
    · have hle : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hlt
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  exact (mul_le_of_le_one_left (cycleStageAbsorbProb_mem_Icc hn k).1 hprod).trans habs

theorem sum_cycleStageStopProb_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k ≤ (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    calc (∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k) + cycleStageStopProb n (m + 1)
        ≤ (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) + ((m + 1 : ℕ) : ℝ) / (n : ℝ) :=
          add_le_add ih (cycleStageStopProb_le_div hn (m + 1))
      _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) := by
        push_cast; field_simp; ring

theorem one_sub_le_cycleStageSurvProb {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    1 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) ≤ cycleStageSurvProb n m := by
  linarith [sum_cycleStageStopProb_eq_one_sub (n := n) m, sum_cycleStageStopProb_le hn m]

theorem cycleExpectedHopCount_eq_sum_survProb {n : ℕ} (hn : 1 ≤ n) :
    cycleExpectedHopCount n = ∑ m ∈ Finset.range n, cycleStageSurvProb n m := by
  have h : ∀ m, (∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k * (k : ℝ)) +
      (m : ℝ) * cycleStageSurvProb n m = ∑ j ∈ Finset.range m, cycleStageSurvProb n j := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ,
        cycleStageStopProb_eq_sub (Nat.succ_pos m)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; push_cast; linarith
  have hn0 := h n; rwa [cycleStageSurvProb_eq_zero_of_le hn le_rfl, mul_zero, add_zero] at hn0

theorem sum_mul_cycleStageSurvProb_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, (m : ℝ) * cycleStageSurvProb n m) ≤ (n : ℝ) := by
  have htele : ∀ k < n, (∑ m ∈ Finset.Icc 1 k, (m : ℝ) * cycleStageSurvProb n m) =
      (n : ℝ) * (1 - cycleStageSurvProb n k) := fun k hk ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih (Nat.lt_of_succ_lt hk),
        mul_cycleStageSurvProb_eq (Nat.succ_pos k) hk]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  rw [show Finset.Ico 1 n = Finset.Icc 1 (n - 1) from by ext m; simp; omega,
    htele (n - 1) (by omega)]
  have := (cycleStageSurvProb_mem_Icc hn (n - 1)).1; nlinarith

theorem cycleExpectedHopCount_bounds {n : ℕ} (hn : 3 ≤ n) :
    (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ cycleExpectedHopCount n ∧
      cycleExpectedHopCount n ≤ 3 * Real.sqrt (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  rw [cycleExpectedHopCount_eq_sum_survProb hn1]; refine ⟨?_, ?_⟩
  · by_cases hn16 : n < 16
    · have hge1 : (1 : ℝ) ≤ ∑ m ∈ Finset.range n, cycleStageSurvProb n m :=
        (cycleStageSurvProb_zero n).symm.trans_le (Finset.single_le_sum
          (fun m _ ↦ (cycleStageSurvProb_mem_Icc hn1 m).1) (Finset.mem_range.mpr (by omega)))
      have hsqrt4 : Real.sqrt (n : ℝ) ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; exact_mod_cast (by omega : n ≤ 16)
      linarith
    · push Not at hn16; let r := Nat.sqrt n / 2
      have hsq_ge : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have hr_ge : 2 ≤ r := by omega
      have hr_lt : r + 1 ≤ n := by have := Nat.sqrt_le_self n; omega
      have hterm : ∀ m ∈ Finset.range (r + 1), (1 / 2 : ℝ) ≤ cycleStageSurvProb n m := fun m hm ↦ by
        have hm_le : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h2r : 2 * r ≤ Nat.sqrt n := Nat.mul_div_le (Nat.sqrt n) 2
        have hsq : (2 * r) * (2 * r) ≤ n := (Nat.mul_le_mul h2r h2r).trans (Nat.sqrt_le n)
        have hm_prod : (m : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) := by
          exact_mod_cast (show m * (m + 1) ≤ (2 * r) * (2 * r) by nlinarith).trans hsq
        have hhalf : (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) ≤ 1 / 2 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith [one_sub_le_cycleStageSurvProb hn1 m]
      have hr_sqrt : Real.sqrt (n : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Nat.lt_succ_sqrt n; have : Nat.sqrt n + 1 ≤ 2 * (r + 1) := by omega
        exact_mod_cast (by nlinarith : n ≤ (2 * (r + 1)) ^ 2)
      have hsub : ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range n, cycleStageSurvProb n m :=
        calc ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = ∑ _m ∈ Finset.range (r + 1), (1 / 2 : ℝ) := by simp
          _ ≤ ∑ m ∈ Finset.range (r + 1), cycleStageSurvProb n m := Finset.sum_le_sum hterm
          _ ≤ ∑ m ∈ Finset.range n, cycleStageSurvProb n m := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono hr_lt) (fun m _ _ ↦ (cycleStageSurvProb_mem_Icc hn1 m).1)
      linarith
  · let r := Nat.sqrt n
    have hr_le : (r : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg n), sq]; exact_mod_cast Nat.sqrt_le n
    have hr_lt_n : r + 1 ≤ n := by
      have := Nat.sqrt_le n; have := Nat.sqrt_pos.mpr (by omega : 0 < n)
      by_cases 2 ≤ r <;> [nlinarith; omega]
    have hsplit : Finset.range n = Finset.range (r + 1) ∪ Finset.Ico (r + 1) n := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) n) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ m ∈ Finset.range (r + 1), cycleStageSurvProb n m ≤ (r : ℝ) + 1 :=
      (Finset.sum_le_sum fun m _ ↦ (cycleStageSurvProb_mem_Icc hn1 m).2).trans (by simp)
    have htail : ∑ m ∈ Finset.Ico (r + 1) n, cycleStageSurvProb n m ≤
        (n : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity), Finset.sum_mul]
      calc ∑ m ∈ Finset.Ico (r + 1) n, cycleStageSurvProb n m * ((r + 1 : ℕ) : ℝ)
          ≤ ∑ m ∈ Finset.Ico (r + 1) n, (m : ℝ) * cycleStageSurvProb n m :=
            Finset.sum_le_sum fun m hm ↦ by
              have hle_m : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hle_m (cycleStageSurvProb_mem_Icc hn1 m).1
        _ ≤ ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * cycleStageSurvProb n m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
              fun m _ _ ↦ mul_nonneg (Nat.cast_nonneg m) (cycleStageSurvProb_mem_Icc hn1 m).1
        _ ≤ (n : ℝ) := sum_mul_cycleStageSurvProb_le hn1
    have hdiv : (n : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hsq_lt : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (r + 1) ^ 2)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq_lt.le⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    linarith

end CyclePeelingChain

/-! ### 4. Genuine Dijkstra Cyclic-Arc Peeling Coupling on `SimpleGraph.cycleGraph n` -/

section DijkstraCyclicArcCoupling

open Fin.NatCast

/-- Cyclic arc `{i - a, ..., i + b}` of length `a + b + 1` in `Fin n`. -/
def cyclicArc (n : ℕ) (i : Fin n) (a b : ℕ) : Finset (Fin n) :=
  have := i.neZero
  (Finset.range (a + b + 1)).image fun t : ℕ ↦ i - (a : Fin n) + (t : Fin n)

/-- Remaining expected hopcount of the cycle peeling chain starting from stage `k`. -/
noncomputable def remCycleHop (n k : ℕ) : ℝ :=
  if k < n then cycleStageAbsorbProb n k * (k : ℝ) +
    (1 - cycleStageAbsorbProb n k) * remCycleHop n (k + 1)
  else (n : ℝ)
termination_by n - k

lemma remCycleHop_of_le {n k : ℕ} (h : n ≤ k) : remCycleHop n k = (n : ℝ) := by
  rw [remCycleHop, ite_eq_right (not_lt.mpr h)]

lemma remCycleHop_of_lt {n k : ℕ} (h : k < n) :
    remCycleHop n k = cycleStageAbsorbProb n k * (k : ℝ) +
      (1 - cycleStageAbsorbProb n k) * remCycleHop n (k + 1) := by
  rw [remCycleHop, ite_eq_left h]

theorem remCycleHop_one {n : ℕ} (hn : 1 ≤ n) : remCycleHop n 1 = cycleExpectedHopCount n := by
  have hgen : ∀ d k : ℕ, 1 ≤ k → k ≤ n → n - k = d →
      (∏ j ∈ Finset.Ico 1 k, (1 - cycleStageAbsorbProb n j)) * remCycleHop n k =
        ∑ m ∈ Finset.Icc k n, cycleStageStopProb n m * (m : ℝ) := fun d ↦ by
    induction d with
    | zero =>
      intro k hk hkn hd; obtain rfl : k = n := by omega
      rw [remCycleHop_of_le le_rfl, Finset.Icc_self, Finset.sum_singleton, cycleStageStopProb,
        cycleStageAbsorbProb, ite_eq_right (lt_irrefl _), mul_one]
    | succ d ih =>
      intro k hk hkn hd; have hklt : k < n := by omega
      have ih1 := ih (k + 1) (by omega) hklt (by omega)
      rw [Nat.Ico_succ_right_eq_insert_Ico hk, Finset.prod_insert Finset.right_notMem_Ico,
        mul_comm (1 - cycleStageAbsorbProb n k)] at ih1
      rw [remCycleHop_of_lt hklt, mul_add, ← mul_assoc, ← mul_assoc,
        mul_assoc _ _ (remCycleHop n _), ← mul_assoc (∏ j ∈ Finset.Ico 1 k, _), ih1]
      have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), cycleStageStopProb]
  simpa [cycleExpectedHopCount] using hgen (n - 1) 1 le_rfl hn rfl

private lemma fin_natCast_injOn {n m : ℕ} [NeZero n] (hm : m ≤ n) :
    Set.InjOn (fun t : ℕ ↦ (t : Fin n)) (Finset.range m) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
  have h1 := Fin.val_cast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ht₁) hm)
  have h2 := Fin.val_cast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ht₂) hm)
  exact h1 ▸ h2 ▸ congrArg Fin.val heq

private lemma card_cyclicArc {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ) (hle : a + b + 1 ≤ n) :
    (cyclicArc n i a b).card = a + b + 1 := by
  rw [cyclicArc, Finset.card_image_of_injOn
    (fun t₁ ht₁ t₂ ht₂ heq ↦ fin_natCast_injOn hle ht₁ ht₂ (add_left_cancel heq)),
    Finset.card_range]

private lemma mem_cyclicArc_iff {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ) (x : Fin n) :
    x ∈ cyclicArc n i a b ↔ ∃ t < a + b + 1, x = i - (a : Fin n) + (t : Fin n) := by
  simp [cyclicArc, eq_comm]

private lemma notMem_cyclicArc_bounds {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ}
    (hlt : a + b + 1 < n) :
    i - (a : Fin n) - 1 ∉ cyclicArc n i a b ∧ i + (b : Fin n) + 1 ∉ cyclicArc n i a b := by
  refine ⟨?_, ?_⟩
  · rw [mem_cyclicArc_iff]; rintro ⟨t, ht, heq⟩
    have h0 : ((t + 1 : ℕ) : Fin n) = 0 := by
      have h' := congrArg (fun z : Fin n ↦ z - (i - (a : Fin n)) + 1) heq
      simp only [Nat.cast_add, Nat.cast_one]
      have h1 : i - (a : Fin n) + (t : Fin n) - (i - (a : Fin n)) + 1 = (t : Fin n) + 1 := by abel
      rw [← h1, ← h']; abel
    rw [Fin.natCast_eq_zero] at h0; exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  · rw [mem_cyclicArc_iff]; rintro ⟨t, ht, heq⟩
    have h' : ((a + b + 1 : ℕ) : Fin n) = (t : Fin n) := add_left_cancel (a := i - (a : Fin n))
      (by simp only [Nat.cast_add, Nat.cast_one]; calc
        i - (a : Fin n) + ((a : Fin n) + (b : Fin n) + 1) = i + (b : Fin n) + 1 := by abel
        _ = i - (a : Fin n) + (t : Fin n) := heq)
    have h_eq := fin_natCast_injOn le_rfl (Finset.mem_range.mpr hlt)
      (Finset.mem_range.mpr (by omega : t < n)) h'
    omega

private lemma insert_cyclicArc {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ) :
    insert (i - (a : Fin n) - 1) (cyclicArc n i a b) = cyclicArc n i (a + 1) b ∧
      insert (i + (b : Fin n) + 1) (cyclicArc n i a b) = cyclicArc n i a (b + 1) := by
  refine ⟨?_, ?_⟩ <;> ext x <;> simp only [Finset.mem_insert, mem_cyclicArc_iff] <;> constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, Nat.succ_pos _, by simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; abel⟩
    · exact ⟨t + 1, by omega, by simp only [Nat.cast_add, Nat.cast_one]; abel⟩
  · rintro ⟨t, ht, rfl⟩; cases t with
    | zero => left; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; abel
    | succ t => right; exact ⟨t, by omega, by simp only [Nat.cast_add, Nat.cast_one]; abel⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨a + b + 1, by omega, by simp only [Nat.cast_add, Nat.cast_one]; abel⟩
    · exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
    · exact Or.inr ⟨t, hlt, rfl⟩
    · exact Or.inl (by simp only [Nat.cast_add, Nat.cast_one]; abel)

private lemma cycleGraph_adj_iff_sub_or_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : ∀ x : Fin n, x.val = 1 ↔ x = 1 := fun x ↦ by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [h1, h1, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]

private lemma cutOutIntEdges_cyclicArc {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) {a b : ℕ}
    (hlt : a + b + 1 < n) :
    let L : Fin n := i - (a : Fin n); let R : Fin n := i + (b : Fin n)
    have hL : (cycleGraph n).Adj L (L - 1) :=
      (cycleGraph_adj_iff_sub_or_add hn L _).mpr (Or.inl rfl)
    have hR : (cycleGraph n).Adj R (R + 1) :=
      (cycleGraph_adj_iff_sub_or_add hn R _).mpr (Or.inr rfl)
    AuxEdge.internal hL ≠ AuxEdge.internal hR ∧
      cutOutIntEdges (cycleGraph n) (cyclicArc n i a b) =
        {AuxEdge.internal hL, AuxEdge.internal hR} := by
  intro L R hL hR; refine ⟨fun heq ↦ ?_, ?_⟩
  · have h1 : L = R := Option.some.inj (by simpa using congrArg (fun e ↦ e.val.1) heq)
    have h2 : L - 1 = R + 1 := Option.some.inj (by simpa using congrArg (fun e ↦ e.val.2) heq)
    have h20 : ((2 : ℕ) : Fin n) = 0 := by
      rw [← h1] at h2; have h' := congrArg (fun z : Fin n ↦ z - L + 1) h2
      have hsub : L - 1 - L + 1 = 0 := by abel
      have hadd : L + 1 - L + 1 = ((2 : ℕ) : Fin n) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]; abel
      rw [← hadd, ← h', hsub]
    rw [Fin.natCast_eq_zero] at h20; exact absurd (Nat.le_of_dvd (by omega) h20) (by omega)
  · ext e; rw [mem_cutOutIntEdges_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨u, huS, hu_eq⟩, ⟨v, hvS, hv_eq⟩⟩
      have hadj : (cycleGraph n).Adj u v := by
        rcases e with ⟨⟨x, y⟩, hxy⟩; dsimp only at hu_eq hv_eq; subst hu_eq; subst hv_eq
        exact hxy.symm
      rcases (mem_cyclicArc_iff i a b u).mp huS with ⟨t, ht, rfl⟩
      rcases (cycleGraph_adj_iff_sub_or_add hn _ v).mp hadj with rfl | rfl
      · have ht0 : t = 0 := by
          by_contra htpos; obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos
          apply hvS; refine (mem_cyclicArc_iff i a b _).mpr ⟨t', by omega, ?_⟩
          push_cast; abel
        subst ht0; left
        have hL0 : i - (a : Fin n) + ((0 : ℕ) : Fin n) = L := by simp [L]
        exact Subtype.ext (Prod.ext (hu_eq.trans (congrArg some hL0))
          (hv_eq.trans (congrArg (fun z ↦ some (z - 1)) hL0)))
      · have htab : t = a + b := by
          by_contra hne; apply hvS; refine (mem_cyclicArc_iff i a b _).mpr ⟨t + 1, by omega, ?_⟩
          simp only [Nat.cast_add, Nat.cast_one]; abel
        subst htab; right
        have hR' : i - (a : Fin n) + ((a + b : ℕ) : Fin n) = R := by
          simp only [R, Nat.cast_add]; abel
        exact Subtype.ext (Prod.ext (hu_eq.trans (congrArg some hR'))
          (hv_eq.trans (congrArg (fun z ↦ some (z + 1)) hR')))
    · rintro (rfl | rfl)
      · exact ⟨⟨L, (mem_cyclicArc_iff i a b _).mpr ⟨0, Nat.succ_pos _, by simp [L]⟩, rfl⟩,
          ⟨L - 1, (notMem_cyclicArc_bounds i hlt).1, rfl⟩⟩
      · exact ⟨⟨R, (mem_cyclicArc_iff i a b _).mpr
          ⟨a + b, Nat.lt_succ_self _, by simp only [R, Nat.cast_add]; abel⟩, rfl⟩,
          ⟨R + 1, (notMem_cyclicArc_bounds i hlt).2, rfl⟩⟩

private lemma sdiff_cutOutIntEdges_eq_source (n : ℕ) (S : Finset (Fin n)) :
    cutOutEdges (cycleGraph n) S \ cutOutIntEdges (cycleGraph n) S = cycleSourceCutEdges n S := by
  ext e; simp only [Finset.mem_sdiff, mem_cutOutIntEdges_iff_mem_cutOutEdges_snd, not_and, not_not,
    cycleSourceCutEdges, Finset.mem_map]
  constructor
  · rintro ⟨he, hnone⟩
    rcases (mem_cutOutEdges_iff ..).mp he with ⟨⟨u, hu, hu_eq⟩, _⟩
    exact ⟨u, hu, Subtype.ext (Prod.ext hu_eq.symm (hnone he).symm)⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨toSource_mem_cutOutEdges _ hu, fun _ ↦ rfl⟩

private lemma peeling_cyclicArc_full {n : ℕ} (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hcard : S.card = n) (h0 : Fin n → ℕ) :
    ∫ ω, (cutMinHopCount (cycleGraph n) S hS h0 ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) =
      (n : ℝ)⁻¹ * ∑ u ∈ S, ((h0 u : ℝ) + 1) := by
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hcard)
  have hInt_empty : cutOutIntEdges (cycleGraph n) S = ∅ := by
    rw [hS_univ]; ext e; simp [mem_cutOutIntEdges_iff]
  have htot : cutTotalRate (cycleGraph n) rate S = rate := by
    rw [cutTotalRate_def, ← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges (cycleGraph n) S),
      sdiff_cutOutIntEdges_eq_source, hInt_empty, Finset.sum_empty, add_zero,
      cycleSourceCutEdges, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, auxEdgeRate_toSource, Fintype.card_fin,
      Finset.sum_const, hcard, nsmul_eq_mul]
    exact mul_div_cancel₀ rate (Nat.cast_ne_zero.mpr (by omega))
  have hpeel := integral_comp_cutMinHopCount_peeling (cycleGraph n) hrate S hS h0 (fun m ↦ (m : ℝ))
  rw [← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges (cycleGraph n) S),
    sdiff_cutOutIntEdges_eq_source, hInt_empty, Finset.sum_empty, add_zero,
    cycleSourceCutEdges, Finset.sum_map] at hpeel
  rw [hpeel, htot, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, auxEdgeRate_toSource, Fintype.card_fin,
    AuxEdge.toSource_val, auxEdgeSrcVertex_toSource, Nat.cast_add, Nat.cast_one]
  rw [div_div_cancel_left₀ hrate.ne', mul_comm ((n : ℝ)⁻¹)]

private lemma peeling_cyclicArc_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) {a b : ℕ} (hlt : a + b + 1 < n) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hS_eq : S = cyclicArc n i a b) (h0 : Fin n → ℕ) :
    let L : Fin n := i - (a : Fin n); let R : Fin n := i + (b : Fin n); let k : ℕ := a + b + 1
    ∫ ω, (cutMinHopCount (cycleGraph n) S hS h0 ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) =
      (1 / ((n : ℝ) + (k : ℝ))) * ∑ u ∈ S, ((h0 u : ℝ) + 1) +
        (1 / 2 : ℝ) * (1 - cycleStageAbsorbProb n k) *
          (∫ ω, (cutMinHopCount (cycleGraph n) (cyclicArc n i (a + 1) b)
              ((insert_cyclicArc i a b).1 ▸ Finset.insert_nonempty (L - 1) (cyclicArc n i a b))
              (Function.update h0 (L - 1) (h0 L + 1)) ω : ℝ)
              ∂(auxWeightMeasure (cycleGraph n) rate) +
           ∫ ω, (cutMinHopCount (cycleGraph n) (cyclicArc n i a (b + 1))
              ((insert_cyclicArc i a b).2 ▸ Finset.insert_nonempty (R + 1) (cyclicArc n i a b))
              (Function.update h0 (R + 1) (h0 R + 1)) ω : ℝ)
              ∂(auxWeightMeasure (cycleGraph n) rate)) := by
  intro L R k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS_card : S.card = k := hS_eq ▸ card_cyclicArc i a b hlt.le
  obtain ⟨hne, hint_eq⟩ := cutOutIntEdges_cyclicArc hn i hlt
  have hL : (cycleGraph n).Adj L (L - 1) := (cycleGraph_adj_iff_sub_or_add hn L _).mpr (Or.inl rfl)
  have hR : (cycleGraph n).Adj R (R + 1) := (cycleGraph_adj_iff_sub_or_add hn R _).mpr (Or.inr rfl)
  have htot : cutTotalRate (cycleGraph n) rate S = rate * (((n : ℝ) + (k : ℝ)) / (n : ℝ)) := by
    rw [cutTotalRate_def, ← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges (cycleGraph n) S),
      sdiff_cutOutIntEdges_eq_source, hS_eq, hint_eq, Finset.sum_pair hne,
      auxEdgeRate_internal _ rate hL, auxEdgeRate_internal _ rate hR, degree_cycleGraph hn,
      degree_cycleGraph hn, cycleSourceCutEdges, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, auxEdgeRate_toSource, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul, ← hS_eq, hS_card]
    have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
  have hcoeff : ∀ e₀ : AuxEdge (cycleGraph n),
      e₀ = AuxEdge.internal hL ∨ e₀ = AuxEdge.internal hR →
      auxEdgeRate (cycleGraph n) rate e₀ / cutTotalRate (cycleGraph n) rate S =
        (1 / 2 : ℝ) * (1 - cycleStageAbsorbProb n k) := fun e₀ he₀ ↦ by
    have hr_e : auxEdgeRate (cycleGraph n) rate e₀ = rate / 2 := by
      rcases he₀ with rfl | rfl <;> simp [auxEdgeRate_internal, degree_cycleGraph hn]
    rw [hr_e, htot, one_sub_cycleStageAbsorbProb_of_lt hlt]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    dsimp only [k] at hnk_ne ⊢; field_simp
  have hcongr : ∀ {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
      (g : Fin n → ℕ),
      ∫ ω, (cutMinHopCount (cycleGraph n) S₁ h₁ g ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) =
        ∫ ω, (cutMinHopCount (cycleGraph n) S₂ h₂ g ω : ℝ)
          ∂(auxWeightMeasure (cycleGraph n) rate) := by
    rintro _ _ rfl _ _ _; rfl
  have hpeel := integral_comp_cutMinHopCount_peeling (cycleGraph n) hrate S hS h0 (fun m ↦ (m : ℝ))
  rw [← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges (cycleGraph n) S),
    sdiff_cutOutIntEdges_eq_source, cycleSourceCutEdges, Finset.sum_map] at hpeel
  rw [hpeel]; refine congr_arg₂ (· + ·) ?_ ?_
  · rw [htot, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, auxEdgeRate_toSource, Fintype.card_fin,
      AuxEdge.toSource_val, auxEdgeSrcVertex_toSource, Nat.cast_add, Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [hS_eq] at hcoeff
    rw [hS_eq, hint_eq, Finset.sum_pair hne]
    dsimp only [AuxEdge.internal_val, auxEdgeSrcVertex_internal]
    rw [hcoeff _ (Or.inl rfl), hcoeff _ (Or.inr rfl), ← mul_add]
    refine congr_arg _ (congr_arg₂ (· + ·)
      (hcongr (insert_cyclicArc i a b).1 _ _ _)
      (hcongr (insert_cyclicArc i a b).2 _ _ _))

private lemma sum_cyclicArc_dist_eq (a b : ℕ) :
    (∑ t ∈ Finset.range (a + b + 1), (((if t ≤ a then a - t else t - a : ℕ) : ℝ) + 1)) =
      ((a : ℝ) * ((a : ℝ) + 1) + (b : ℝ) * ((b : ℝ) + 1)) / 2 + ((a + b + 1 : ℕ) : ℝ) := by
  induction b with
  | zero =>
    have h0 : ∀ m : ℕ, (∑ t ∈ Finset.range (m + 1), (((m - t : ℕ) : ℝ) + 1)) =
        (m : ℝ) * ((m : ℝ) + 1) / 2 + ((m + 1 : ℕ) : ℝ) := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at ih ⊢
        rw [ih]; push_cast; ring
    have hcongr : (∑ t ∈ Finset.range (a + 0 + 1),
        (((if t ≤ a then a - t else t - a : ℕ) : ℝ) + 1)) =
        ∑ t ∈ Finset.range (a + 1), (((a - t : ℕ) : ℝ) + 1) :=
      Finset.sum_congr (by simp) fun t ht ↦ by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
    rw [hcongr, h0 a]; simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ,
      ite_eq_right (by omega), show a + b + 1 - a = b + 1 by omega, ih]; push_cast; ring

private lemma cyclicArc_lower_sum {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ}
    (hle : a + b + 1 ≤ n) {h0 : Fin n → ℕ}
    (hh0 : ∀ t ≤ a + b, (if t ≤ a then a - t else t - a) ≤ h0 (i - (a : Fin n) + (t : Fin n))) :
    ((a + b + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ ∑ u ∈ cyclicArc n i a b, ((h0 u : ℝ) + 1) := by
  rw [cyclicArc, Finset.sum_image (fun t₁ ht₁ t₂ ht₂ heq ↦
    fin_natCast_injOn hle ht₁ ht₂ (add_left_cancel heq))]
  have hterm : ∑ t ∈ Finset.range (a + b + 1), (((if t ≤ a then a - t else t - a : ℕ) : ℝ) + 1) ≤
      ∑ t ∈ Finset.range (a + b + 1), ((h0 (i - (a : Fin n) + (t : Fin n)) : ℝ) + 1) :=
    Finset.sum_le_sum fun t ht ↦ by
      exact_mod_cast Nat.add_le_add_right (hh0 t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) 1
  rw [sum_cyclicArc_dist_eq] at hterm
  have hquad : ((a + b + 1 : ℕ) : ℝ) ^ 2 / 4 ≤
      ((a : ℝ) * ((a : ℝ) + 1) + (b : ℝ) * ((b : ℝ) + 1)) / 2 + ((a + b + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)), (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  exact hquad.trans hterm

private lemma cyclicArc_peeling_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) {rate : ℝ}
    (hrate : 0 < rate) (i : Fin n) :
    ∀ (d a b : ℕ), a + b + 1 ≤ n → n - (a + b + 1) = d →
      ∀ (S : Finset (Fin n)) (hS : S.Nonempty), S = cyclicArc n i a b →
      ∀ h0 : Fin n → ℕ, (∀ u ∈ S, h0 u ≤ a + b) →
      (∀ t ≤ a + b, (if t ≤ a then a - t else t - a) ≤ h0 (i - (a : Fin n) + (t : Fin n))) →
        (1 / 4 : ℝ) * remCycleHop n (a + b + 1) ≤
            ∫ ω, (cutMinHopCount (cycleGraph n) S hS h0 ω : ℝ)
              ∂(auxWeightMeasure (cycleGraph n) rate) ∧
          ∫ ω, (cutMinHopCount (cycleGraph n) S hS h0 ω : ℝ)
              ∂(auxWeightMeasure (cycleGraph n) rate) ≤
            remCycleHop n (a + b + 1) := fun d ↦ by
  induction d with
  | zero =>
    intro a b hle hd S hS hS_eq h0 hh0_up hh0_lo; have hkn : a + b + 1 = n := by omega
    rw [peeling_cyclicArc_full hn hrate S hS (hS_eq ▸ (card_cyclicArc i a b hle).trans hkn),
      hkn, remCycleHop_of_le le_rfl]
    have hlow := hS_eq ▸ cyclicArc_lower_sum i hle hh0_lo; rw [hkn] at hlow
    have hupp : ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤ (n : ℝ) * (n : ℝ) := by
      have h1 : ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤ ∑ _u ∈ S, (n : ℝ) := Finset.sum_le_sum fun u hu ↦ by
        have hle1 : ((h0 u + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by have := hh0_up u hu; omega : h0 u + 1 ≤ n)
        simpa only [Nat.cast_add, Nat.cast_one] using hle1
      exact h1.trans (by simp [hS_eq ▸ (card_cyclicArc i a b hle).trans hkn])
    have hne_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, ?_⟩
    · calc (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 / 4) := by field_simp
        _ ≤ (n : ℝ)⁻¹ * ∑ u ∈ S, ((h0 u : ℝ) + 1) := mul_le_mul_of_nonneg_left hlow (by positivity)
    · calc (n : ℝ)⁻¹ * ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hupp (by positivity)
        _ = (n : ℝ) := by field_simp
  | succ d ih =>
    intro a b hle hd S hS hS_eq h0 hh0_up hh0_lo; have hlt : a + b + 1 < n := by omega
    let L : Fin n := i - (a : Fin n); let R : Fin n := i + (b : Fin n)
    have hL_notS : L - 1 ∉ S := hS_eq ▸ (notMem_cyclicArc_bounds i hlt).1
    have hR_notS : R + 1 ∉ S := hS_eq ▸ (notMem_cyclicArc_bounds i hlt).2
    have h1 := ih (a + 1) b (by omega) (by omega) (cyclicArc n i (a + 1) b)
      ((insert_cyclicArc i a b).1 ▸ Finset.insert_nonempty (L - 1) (cyclicArc n i a b)) rfl
      (Function.update h0 (L - 1) (h0 L + 1))
      (fun u hu ↦ by
        rw [← (insert_cyclicArc i a b).1, Finset.mem_insert] at hu; rcases hu with rfl | huS
        · rw [Function.update_self]
          exact (Nat.add_le_add_right (hh0_up L (hS_eq ▸ (mem_cyclicArc_iff i a b _).mpr
            ⟨0, Nat.succ_pos _, by simp [L]⟩)) 1).trans (by omega)
        · rw [Function.update_of_ne (fun h ↦ hL_notS (by rw [← h]; exact hS_eq ▸ huS))]
          exact (hh0_up u (hS_eq ▸ huS)).trans (by omega))
      (fun t ht ↦ by
        cases t with
        | zero =>
          have h0_eq : i - ((a + 1 : ℕ) : Fin n) + ((0 : ℕ) : Fin n) = L - 1 := by
            simp only [L, Nat.cast_add, Nat.cast_one, Nat.cast_zero]; abel
          have hL0 : i - (a : Fin n) + ((0 : ℕ) : Fin n) = L := by simp [L]
          rw [h0_eq, Function.update_self, ite_eq_left (Nat.zero_le _)]
          have ht0 := hh0_lo 0 (Nat.zero_le _); rw [hL0, ite_eq_left (Nat.zero_le _)] at ht0; omega
        | succ t =>
          have h_eq : i - ((a + 1 : ℕ) : Fin n) + ((t + 1 : ℕ) : Fin n) =
              i - (a : Fin n) + (t : Fin n) := by simp only [Nat.cast_add, Nat.cast_one]; abel
          have hmem : i - (a : Fin n) + (t : Fin n) ∈ S :=
            hS_eq ▸ (mem_cyclicArc_iff i a b _).mpr ⟨t, by omega, rfl⟩
          rw [h_eq, Function.update_of_ne (fun h ↦ hL_notS (by rw [← h]; exact hmem))]
          have ht' := hh0_lo t (by omega); split_ifs at ht' ⊢ <;> omega)
    have h2 := ih a (b + 1) (by omega) (by omega) (cyclicArc n i a (b + 1))
      ((insert_cyclicArc i a b).2 ▸ Finset.insert_nonempty (R + 1) (cyclicArc n i a b)) rfl
      (Function.update h0 (R + 1) (h0 R + 1))
      (fun u hu ↦ by
        rw [← (insert_cyclicArc i a b).2, Finset.mem_insert] at hu; rcases hu with rfl | huS
        · rw [Function.update_self]
          exact (Nat.add_le_add_right (hh0_up R (hS_eq ▸ (mem_cyclicArc_iff i a b _).mpr
            ⟨a + b, Nat.lt_succ_self _, by simp only [R, Nat.cast_add]; abel⟩)) 1).trans (by omega)
        · rw [Function.update_of_ne (fun h ↦ hR_notS (by rw [← h]; exact hS_eq ▸ huS))]
          exact (hh0_up u (hS_eq ▸ huS)).trans (by omega))
      (fun t ht ↦ by
        rcases lt_or_eq_of_le ht with hlt_t | rfl
        · have hmem : i - (a : Fin n) + (t : Fin n) ∈ S :=
            hS_eq ▸ (mem_cyclicArc_iff i a b _).mpr ⟨t, by omega, rfl⟩
          rw [Function.update_of_ne (fun h ↦ hR_notS (by rw [← h]; exact hmem))]
          exact hh0_lo t (by omega)
        · have h_eq : i - (a : Fin n) + ((a + (b + 1) : ℕ) : Fin n) = R + 1 := by
            simp only [R, Nat.cast_add, Nat.cast_one]; abel
          rw [h_eq, Function.update_self, ite_eq_right (by omega : ¬ a + (b + 1) ≤ a)]
          have hR_eq : i - (a : Fin n) + ((a + b : ℕ) : Fin n) = R := by
            simp only [R, Nat.cast_add]; abel
          have hR_le := hh0_lo (a + b) le_rfl; rw [hR_eq] at hR_le
          split_ifs at hR_le <;> omega)
    have hlow : (1 / 4 : ℝ) * (cycleStageAbsorbProb n (a + b + 1) * ((a + b + 1 : ℕ) : ℝ)) ≤
        (1 / ((n : ℝ) + ((a + b + 1 : ℕ) : ℝ))) * ∑ u ∈ S, ((h0 u : ℝ) + 1) := by
      have hs := hS_eq ▸ cyclicArc_lower_sum i hle hh0_lo; rw [cycleStageAbsorbProb,
        ite_eq_left hlt]
      calc (1 / 4 : ℝ) * (((a + b + 1 : ℕ) : ℝ) / ((n : ℝ) + ((a + b + 1 : ℕ) : ℝ)) *
              ((a + b + 1 : ℕ) : ℝ))
          = (1 / ((n : ℝ) + ((a + b + 1 : ℕ) : ℝ))) * (((a + b + 1 : ℕ) : ℝ) ^ 2 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    have hupp : (1 / ((n : ℝ) + ((a + b + 1 : ℕ) : ℝ))) * ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤
        cycleStageAbsorbProb n (a + b + 1) * ((a + b + 1 : ℕ) : ℝ) := by
      have hsum : ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤ ((a + b + 1 : ℕ) : ℝ) * ((a + b + 1 : ℕ) : ℝ) := by
        have hsum1 : ∑ u ∈ S, ((h0 u : ℝ) + 1) ≤ ∑ _u ∈ S, ((a + b + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun u hu ↦ by
            have hle1 : ((h0 u + 1 : ℕ) : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by have := hh0_up u hu; omega : h0 u + 1 ≤ a + b + 1)
            simpa only [Nat.cast_add, Nat.cast_one] using hle1
        have hScard : S.card = a + b + 1 := hS_eq ▸ card_cyclicArc i a b hle
        exact hsum1.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hScard])
      rw [cycleStageAbsorbProb, ite_eq_left hlt]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    have hsurv_nn : 0 ≤ (1 / 2 : ℝ) * (1 - cycleStageAbsorbProb n (a + b + 1)) := by
      linarith [(cycleStageAbsorbProb_mem_Icc (by omega : 1 ≤ n) (a + b + 1)).2]
    rw [peeling_cyclicArc_step hn hrate i hlt S hS hS_eq h0, remCycleHop_of_lt hlt]
    rw [show a + 1 + b + 1 = a + b + 1 + 1 by omega] at h1
    rw [show a + (b + 1) + 1 = a + b + 1 + 1 by omega] at h2
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (add_le_add h1.1 h2.1) hsurv_nn],
      by linarith [mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) hsurv_nn]⟩

/-- Coupling bounds relating expected `auxHopCount` on `cycleGraph n` to
`cycleExpectedHopCount n`. -/
theorem cycleExpectedHopCount_coupling_bounds {n : ℕ} (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) :
    (1 / 4 : ℝ) * cycleExpectedHopCount n ≤
        ∫ ω, (auxHopCount (cycleGraph n) i ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) ∧
      ∫ ω, (auxHopCount (cycleGraph n) i ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) ≤
        cycleExpectedHopCount n := by
  have : NeZero n := ⟨by omega⟩
  have hcongr : (∫ ω, (auxHopCount (cycleGraph n) i ω : ℝ)
        ∂(auxWeightMeasure (cycleGraph n) rate)) =
      ∫ ω, (cutMinHopCount (cycleGraph n) {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) ω : ℝ)
        ∂(auxWeightMeasure (cycleGraph n) rate) :=
    integral_congr_ae ((ae_cutMinHopCount_singleton_eq_auxHopCount (cycleGraph n) hrate i).mono
      fun _ h ↦ by simp [h])
  have harc0 : ({i} : Finset (Fin n)) = cyclicArc n i 0 0 := by
    ext x; simp [cyclicArc, Finset.range_one]
  have hb := cyclicArc_peeling_bounds hn hrate i (n - 1) 0 0 (by omega) (by omega)
    {i} (Finset.singleton_nonempty i) harc0 (fun _ ↦ 0) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by simp [Nat.le_zero.mp ht])
  rw [remCycleHop_one (by omega : 1 ≤ n)] at hb; rwa [hcongr]

/-- Asymptotic `Θ(√n)` expected hopcount bounds for `auxHopCount` on `SimpleGraph.cycleGraph n`. -/
theorem auxHopCount_cycleGraph_bounds {n : ℕ} (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) :
    (1 / 16 : ℝ) * Real.sqrt (n : ℝ) ≤
        ∫ ω, (auxHopCount (cycleGraph n) i ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) ∧
      ∫ ω, (auxHopCount (cycleGraph n) i ω : ℝ) ∂(auxWeightMeasure (cycleGraph n) rate) ≤
        3 * Real.sqrt (n : ℝ) := by
  have hc := cycleExpectedHopCount_coupling_bounds hn hrate i
  have hb := cycleExpectedHopCount_bounds hn
  exact ⟨by linarith, hc.2.trans hb.2⟩

end DijkstraCyclicArcCoupling

end Papers.arxiv_2501_13086
