module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2501_13086.Footnote1Coupling
public import Papers.arxiv_2501_13086.PercolationEquivalence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Standing Non-Vacuity Witnesses and Finite-$\lambda_e$ $K_2$ Refutation of Theorem 1

Establishes standing-hypothesis non-vacuity witnesses (`triLeafGraph`, $K_2$, $C_5$), the exact
closed form of `gossipQualityProb` on $K_2$ at $\lambda = 1$, and the $O(t^4)$ finite-$\lambda_e$
discrepancy refuting Theorem 1 of `arXiv:2501.13086v1` in both 1-step and
0-step conventions.
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 1. Standing-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The 4-vertex connected non-regular graph consisting of triangle `0-1-2` and leaf `0-3`. -/
def triLeafGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
lemma triLeafGraph_adj (u v : Fin 4) :
    triLeafGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) := Iff.rfl

instance instDecidableRelTriLeafGraphAdj : DecidableRel triLeafGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))
    (triLeafGraph_adj u v).symm

/-- `triLeafGraph` is connected because vertex `0` is adjacent to every other vertex. -/
theorem connected_triLeafGraph : triLeafGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 4, triLeafGraph.Reachable 0 w := fun w ↦ by
    fin_cases w <;> [exact Reachable.refl 0; exact Adj.reachable (by decide);
      exact Adj.reachable (by decide); exact Adj.reachable (by decide)]
  exact (h0 u).symm.trans (h0 v)

theorem triLeafGraph_degree_zero : triLeafGraph.degree 0 = 3 := by decide
theorem triLeafGraph_degree_three : triLeafGraph.degree 3 = 1 := by decide

/-- On `triLeafGraph`, edge `0-3` exhibits asymmetric directed gossip rates (§II-A). -/
theorem gossipEdgeRate_triLeafGraph_ne_symm {rate : ℝ} (hrate : rate ≠ 0) :
    gossipEdgeRate triLeafGraph rate 0 3 ≠ gossipEdgeRate triLeafGraph rate 3 0 :=
  gossipEdgeRate_ne_symm_of_degree_ne hrate (by decide) (by decide)

private lemma misinfoChain_half_diff :
    let M := misinfoChain (1 / 2) (by norm_num) (by norm_num)
    M.qualityDist 0 1 0 ≠ M.qualityDist 0 2 0 ∧ M.qualityDist 0 0 0 ≠ M.qualityDist 0 1 0 := by
  simp only [misinfoChain_qualityDist_true, QualityChain.qualityDist_zero, ↓reduceIte]
  norm_num

/-- Non-vacuity witness on $K_2$ (`completeGraph (Fin 2)`) for §II-A/B standing hypotheses. -/
theorem standingHypotheses_nonvacuous_K2 :
    let M := misinfoChain (1 / 2) (by norm_num) (by norm_num)
    Nontrivial (Fin 2) ∧ (completeGraph (Fin 2)).Connected ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      NeZero 2 ∧ (0 : ℝ≥0) < 1 ∧
      M.qualityDist 0 1 0 ≠ M.qualityDist 0 2 0 ∧ M.qualityDist 0 0 0 ≠ M.qualityDist 0 1 0 :=
  ⟨inferInstance, SimpleGraph.connected_top, one_pos, one_pos, inferInstance, one_pos,
    misinfoChain_half_diff⟩

/-- Non-vacuity witness on $C_5$ (`cycleGraph 5`) for §II-A/B standing hypotheses. -/
theorem standingHypotheses_nonvacuous_C5 :
    let M := misinfoChain (1 / 2) (by norm_num) (by norm_num)
    Nontrivial (Fin 5) ∧ (cycleGraph 5).Connected ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      NeZero 2 ∧ (0 : ℝ≥0) < 1 ∧
      M.qualityDist 0 1 0 ≠ M.qualityDist 0 2 0 ∧ M.qualityDist 0 0 0 ≠ M.qualityDist 0 1 0 :=
  ⟨inferInstance, SimpleGraph.connected_cycleGraph_add_one, one_pos, one_pos, inferInstance,
    one_pos, misinfoChain_half_diff⟩

/-- Non-vacuity witness on `triLeafGraph` for §II-A/B hypotheses with unequal degrees. -/
theorem standingHypotheses_nonvacuous_triLeaf :
    let M := misinfoChain (1 / 2) (by norm_num) (by norm_num)
    Nontrivial (Fin 4) ∧ triLeafGraph.Connected ∧ triLeafGraph.degree 0 ≠ triLeafGraph.degree 3 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ NeZero 2 ∧ (0 : ℝ≥0) < 1 ∧
      M.qualityDist 0 1 0 ≠ M.qualityDist 0 2 0 ∧ M.qualityDist 0 0 0 ≠ M.qualityDist 0 1 0 :=
  ⟨inferInstance, connected_triLeafGraph, by decide, one_pos, one_pos, inferInstance, one_pos,
    misinfoChain_half_diff⟩

/-- Joint existential witness showing all §II-A/B standing hypotheses are jointly satisfiable. -/
theorem standingHypotheses_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : Nontrivial V) (k : ℕ) (_ : NeZero k)
      (M : QualityChain k) (rate rateE : ℝ) (t : ℝ≥0) (s : Fin k),
      G.Connected ∧ 0 < rate ∧ 0 < rateE ∧ 0 < t ∧
        M.qualityDist 0 1 s ≠ M.qualityDist 0 2 s ∧ M.qualityDist 0 0 s ≠ M.qualityDist 0 1 s :=
  ⟨Fin 4, inferInstance, inferInstance, triLeafGraph, inferInstance, inferInstance, 2,
    inferInstance, misinfoChain (1 / 2) (by norm_num) (by norm_num), 1, 1, 1, 0,
    connected_triLeafGraph, one_pos, one_pos, one_pos, misinfoChain_half_diff⟩

end NonVacuityWitnesses

/-! ### 2. Exact Closed Form of `gossipQualityProb` on $K_2$ -/

section K2ClosedForm

private abbrev K2G : SimpleGraph (Fin 2) := completeGraph (Fin 2)
private lemma k2Adj01 : K2G.Adj 0 1 := by decide
private lemma k2Adj10 : K2G.Adj 1 0 := by decide

private def k2Path0 : AuxSourcePath K2G 0 := AuxSourcePath.direct K2G 0
private def k2Path1 : AuxSourcePath K2G 0 :=
  ⟨1, ⟨.cons k2Adj01 .nil, by simp [SimpleGraph.Walk.isPath_def]⟩⟩

private lemma walk_fin2_self_eq_nil {u : Fin 2} (p : K2G.Walk u u) (hp : p.IsPath) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ q =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact False.elim (hnd.1 q.end_mem_support)

private lemma auxSourcePath_K2_zero_eq (γ : AuxSourcePath K2G 0) : γ = k2Path0 ∨ γ = k2Path1 := by
  rcases γ with ⟨w, ⟨p, hp⟩⟩
  fin_cases w
  · obtain rfl := walk_fin2_self_eq_nil p hp; exact Or.inl rfl
  · match p with
    | .cons (v := v) h q =>
      fin_cases v
      · exact False.elim (h.ne rfl)
      · obtain rfl := walk_fin2_self_eq_nil q hp.of_cons; exact Or.inr rfl

private lemma auxPassageTime_K2_zero (ω : AuxEdge K2G → ℝ) :
    auxPassageTime K2G 0 ω = min (ω (AuxEdge.toSource K2G 0))
      (ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)) := by
  have ht0 : auxSourcePathTime ω k2Path0 = ω (AuxEdge.toSource K2G 0) :=
    auxSourcePathTime_direct ω 0
  have ht1 : auxSourcePathTime ω k2Path1 =
      ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1) := by
    simp [auxSourcePathTime_eq_darts_sum, k2Path1]
  refine le_antisymm (le_min (ht0 ▸ auxPassageTime_le K2G 0 ω k2Path0)
      (ht1 ▸ auxPassageTime_le K2G 0 ω k2Path1)) ?_
  obtain ⟨γ, hγ⟩ := exists_auxSourcePathTime_eq_auxPassageTime K2G 0 ω
  rw [← hγ]
  rcases auxSourcePath_K2_zero_eq γ with rfl | rfl
  · rw [ht0]; exact min_le_left _ _
  · rw [ht1]; exact min_le_right _ _

private lemma auxHopCount_K2_zero_mem (ω : AuxEdge K2G → ℝ) :
    auxHopCount K2G 0 ω = 1 ∨ auxHopCount K2G 0 ω = 2 := by
  rw [auxHopCount_def]
  rcases auxSourcePath_K2_zero_eq (auxMinimizingPath K2G 0 ω) with h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma auxHopCount_K2_zero_eq_one_of_lt {ω : AuxEdge K2G → ℝ}
    (hlt : ω (AuxEdge.toSource K2G 0) <
      ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)) :
    auxHopCount K2G 0 ω = 1 := by
  rw [auxHopCount_def, auxMinimizingPath_eq_of_unique K2G 0 ω k2Path0]
  · rfl
  · intro γ hγ; rcases auxSourcePath_K2_zero_eq γ with rfl | rfl
    · rfl
    · have ht1 : auxSourcePathTime ω k2Path1 =
          ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1) := by
        simp [auxSourcePathTime_eq_darts_sum, k2Path1]
      rw [ht1, auxPassageTime_K2_zero, min_eq_left hlt.le] at hγ; linarith

private lemma auxHopCount_K2_zero_eq_two_of_lt {ω : AuxEdge K2G → ℝ}
    (hlt : ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1) <
      ω (AuxEdge.toSource K2G 0)) :
    auxHopCount K2G 0 ω = 2 := by
  rw [auxHopCount_def, auxMinimizingPath_eq_of_unique K2G 0 ω k2Path1]
  · rfl
  · intro γ hγ; rcases auxSourcePath_K2_zero_eq γ with rfl | rfl
    · dsimp only [k2Path0] at hγ
      rw [auxSourcePathTime_direct, auxPassageTime_K2_zero, min_eq_right hlt.le] at hγ; linarith
    · rfl

private noncomputable def k2SumLaw : Measure ℝ :=
  ((expMeasure (1 : ℝ)).prod (expMeasure (1 / 2 : ℝ))).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

private lemma isProbabilityMeasure_k2SumLaw : IsProbabilityMeasure k2SumLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  rw [k2SumLaw]; infer_instance

private lemma k2_edge_laws :
    let P := auxWeightMeasure K2G 1
    let X : (AuxEdge K2G → ℝ) → ℝ := fun ω ↦ ω (AuxEdge.toSource K2G 0)
    let YZ : (AuxEdge K2G → ℝ) → ℝ :=
      fun ω ↦ ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)
    HasLaw X (expMeasure (1 / 2 : ℝ)) P ∧ HasLaw YZ k2SumLaw P ∧ IndepFun X YZ P := by
  have hdeg : K2G.degree 1 = 1 := by decide
  have hr : auxEdgeRate K2G 1 (AuxEdge.toSource K2G 0) = 1 / 2 ∧
      auxEdgeRate K2G 1 (AuxEdge.internal k2Adj01) = 1 ∧
      auxEdgeRate K2G 1 (AuxEdge.toSource K2G 1) = 1 / 2 := by
    simp [auxEdgeRate_toSource, auxEdgeRate_internal, hdeg, Fintype.card_fin]
  have hX : HasLaw (fun ω : AuxEdge K2G → ℝ ↦ ω (AuxEdge.toSource K2G 0))
      (expMeasure (1 / 2 : ℝ)) (auxWeightMeasure K2G 1) := by
    simpa [hr.1] using hasLaw_auxEdgeWeight K2G one_pos (AuxEdge.toSource K2G 0)
  have hY : HasLaw (fun ω : AuxEdge K2G → ℝ ↦ ω (AuxEdge.internal k2Adj01))
      (expMeasure (1 : ℝ)) (auxWeightMeasure K2G 1) := by
    simpa [hr.2.1] using hasLaw_auxEdgeWeight K2G one_pos (AuxEdge.internal k2Adj01)
  have hZ : HasLaw (fun ω : AuxEdge K2G → ℝ ↦ ω (AuxEdge.toSource K2G 1))
      (expMeasure (1 / 2 : ℝ)) (auxWeightMeasure K2G 1) := by
    simpa [hr.2.2] using hasLaw_auxEdgeWeight K2G one_pos (AuxEdge.toSource K2G 1)
  have hYZ_ind : IndepFun (fun ω : AuxEdge K2G → ℝ ↦ ω (AuxEdge.internal k2Adj01))
      (fun ω : AuxEdge K2G → ℝ ↦ ω (AuxEdge.toSource K2G 1)) (auxWeightMeasure K2G 1) :=
    (iIndepFun_auxEdgeWeight K2G one_pos).indepFun (AuxEdge.internal_ne_toSource _)
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_auxWeightMeasure K2G one_pos
  have hYZ : HasLaw (fun ω : AuxEdge K2G → ℝ ↦
      ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1))
      k2SumLaw (auxWeightMeasure K2G 1) :=
    (hasLaw_map (measurable_fst.add measurable_snd).aemeasurable).comp (hYZ_ind.hasLaw_prod hY hZ)
  let S : Finset (AuxEdge K2G) := {AuxEdge.toSource K2G 0}
  let T : Finset (AuxEdge K2G) := {AuxEdge.internal k2Adj01, AuxEdge.toSource K2G 1}
  have hind := (iIndepFun_auxEdgeWeight K2G one_pos).indepFun_finset S T (by decide)
    (fun e ↦ measurable_pi_apply e)
  have hmS : Measurable (fun f : S → ℝ ↦ f ⟨AuxEdge.toSource K2G 0, by simp [S]⟩) :=
    measurable_pi_apply _
  have hmT : Measurable (fun g : T → ℝ ↦
      g ⟨AuxEdge.internal k2Adj01, by simp [T]⟩ + g ⟨AuxEdge.toSource K2G 1, by simp [T]⟩) :=
    (measurable_pi_apply _).add (measurable_pi_apply _)
  exact ⟨hX, hYZ, hind.comp hmS hmT⟩

private lemma ae_k2_pathTimes_ne :
    ∀ᵐ ω ∂(auxWeightMeasure K2G 1),
      ω (AuxEdge.toSource K2G 0) ≠
        ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1) := by
  obtain ⟨hX, hYZ, hind⟩ := k2_edge_laws
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  have := isProbabilityMeasure_k2SumLaw
  have := isProbabilityMeasure_auxWeightMeasure K2G one_pos
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hprod0 : ((expMeasure (1 / 2 : ℝ)).prod k2SumLaw) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply_symm hdiag]
    have hsec : ∀ y : ℝ, (expMeasure (1 / 2 : ℝ))
        ((fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun y ↦ by
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} from by ext x; simp,
        measure_singleton]
    simp_rw [hsec, lintegral_const, zero_mul]
  have hnull : (auxWeightMeasure K2G 1)
      {ω | ω (AuxEdge.toSource K2G 0) =
        ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)} = 0 := by
    have hpre : (fun ω : AuxEdge K2G → ℝ ↦ (ω (AuxEdge.toSource K2G 0),
        ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1))) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
        {ω | ω (AuxEdge.toSource K2G 0) =
          ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)} := rfl
    rw [← hpre, ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hYZ.aemeasurable)
      hdiag, (hind.hasLaw_prod hX hYZ).map_eq, hprod0]
  exact ae_iff.mpr (by simpa using hnull)

private lemma integral_Ioi_split_zero {t : ℝ} (ht : 0 ≤ t) {f g₁ g₂ : ℝ → ℝ}
    (h1 : Set.EqOn f g₁ (Set.Ioc 0 t)) (h2 : Set.EqOn f g₂ (Set.Ioi t))
    (hc₁ : Continuous g₁) (hi₂ : IntegrableOn g₂ (Set.Ioi t)) :
    (∫ x in Set.Ioi 0, f x) = (∫ x in 0..t, g₁ x) + ∫ x in Set.Ioi t, g₂ x := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hc₁.integrableOn_Ioc.congr_fun (fun x hx ↦ (h1 hx).symm) measurableSet_Ioc)
      (hi₂.congr_fun (fun x hx ↦ (h2 hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioi h2,
    intervalIntegral.integral_of_le ht]

private lemma k2SumLaw_real_Ioi {x : ℝ} (hx : 0 ≤ x) :
    k2SumLaw.real (Set.Ioi x) = 2 * Real.exp (-(1 / 2 : ℝ) * x) - Real.exp (-x) := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | x < p.1 + p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hmap : k2SumLaw.real (Set.Ioi x) =
      ((expMeasure (1 : ℝ)).prod (expMeasure (1 / 2 : ℝ))).real A := by
    rw [Measure.real_def, k2SumLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi]; rfl
  rw [hmap, ← integral_indicator_one hA]
  change (∫ p : ℝ × ℝ, A.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((expMeasure (1 : ℝ)).prod (expMeasure (1 / 2 : ℝ)))) = _
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hA)]
  have hinner : ∀ y : ℝ,
      (∫ z : ℝ, A.indicator (fun _ ↦ (1 : ℝ)) (y, z) ∂(expMeasure (1 / 2 : ℝ))) =
        if y ≤ x then Real.exp (-((1 / 2 : ℝ) * (x - y))) else 1 := fun y ↦ by
    have hpre : (fun z : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (y, z)) =
        (Set.Ioi (x - y)).indicator (1 : ℝ → ℝ) := by
      ext z; simp [A, Set.indicator_apply, sub_lt_iff_lt_add']
    rw [hpre, integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) (x - y)]
    simp [sub_nonneg]
  simp_rw [hinner, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos, smul_eq_mul,
    one_mul]
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y) * if y ≤ x then Real.exp (-(1 / 2 * (x - y))) else 1
  change (∫ y in Set.Ioi 0, g y) = _
  rw [integral_Ioi_split_zero hx
      (g₁ := fun y ↦ Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * y))
      (g₂ := fun y ↦ Real.exp ((-1 : ℝ) * y))
      (fun y hy ↦ by simp only [g, hy.2, ↓reduceIte, ← Real.exp_add]; congr 1; ring)
      (fun y hy ↦ by simp [g, not_le.mpr hy]) (by fun_prop)
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x),
    intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (by norm_num : -(1 / 2 : ℝ) ≠ 0),
    integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x]
  simp only [mul_zero, Real.exp_zero, neg_mul, one_mul]
  have hsq : Real.exp (-(1 / 2 * x)) * Real.exp (-(1 / 2 * x)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ = 2 * Real.exp (-(1 / 2 * x)) -
          2 * (Real.exp (-(1 / 2 * x)) * Real.exp (-(1 / 2 * x))) + Real.exp (-x) := by ring
    _ = 2 * Real.exp (-(1 / 2 * x)) - Real.exp (-x) := by rw [hsq]; ring

/-- Exact closed form for $\mathbb{P}(T(0, n_0) \le t \wedge H(0, n_0) = 1)$ on $K_2$ at
$\lambda = 1$ for $t \ge 0$. -/
theorem measureReal_K2_passageTime_le_hopCount_one {t : ℝ} (ht : 0 ≤ t) :
    (auxWeightMeasure (completeGraph (Fin 2)) 1).real
        {ω | auxPassageTime (completeGraph (Fin 2)) 0 ω ≤ t ∧
          auxHopCount (completeGraph (Fin 2)) 0 ω = 1} =
      2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t) := by
  obtain ⟨hX, hYZ, hind⟩ := k2_edge_laws
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  have := isProbabilityMeasure_k2SumLaw
  have := isProbabilityMeasure_auxWeightMeasure K2G one_pos
  have hae_set :
      {ω : AuxEdge K2G → ℝ | auxPassageTime K2G 0 ω ≤ t ∧ auxHopCount K2G 0 ω = 1} =ᵐ[
        auxWeightMeasure K2G 1]
      {ω : AuxEdge K2G → ℝ | ω (AuxEdge.toSource K2G 0) ≤ t ∧
        ω (AuxEdge.toSource K2G 0) <
          ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)} := by
    filter_upwards [ae_k2_pathTimes_ne] with ω hne
    constructor
    · rintro ⟨hle, hhop⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [auxPassageTime_K2_zero, min_eq_left hlt.le] at hle; exact ⟨hle, hlt⟩
      · have := auxHopCount_K2_zero_eq_two_of_lt hlt; omega
    · rintro ⟨hle, hlt⟩
      rw [auxPassageTime_K2_zero, min_eq_left hlt.le, auxHopCount_K2_zero_eq_one_of_lt hlt]
      exact ⟨hle, rfl⟩
  rw [show auxWeightMeasure (completeGraph (Fin 2)) 1 = auxWeightMeasure K2G 1 from rfl,
    measureReal_congr hae_set]
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ p.1 < p.2}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [(hind.hasLaw_prod hX hYZ).measureReal_eq (p := fun p : ℝ × ℝ ↦ p.1 ≤ t ∧ p.1 < p.2) hB,
    ← integral_indicator_one hB]
  change (∫ p : ℝ × ℝ, B.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((expMeasure (1 / 2 : ℝ)).prod k2SumLaw)) = _
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hB)]
  have hinner : ∀ x : ℝ, (∫ s : ℝ, B.indicator (fun _ ↦ (1 : ℝ)) (x, s) ∂k2SumLaw) =
      if x ≤ t then k2SumLaw.real (Set.Ioi x) else 0 := fun x ↦ by
    by_cases hx : x ≤ t
    · have hpre : (fun s : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x, s)) =
          (Set.Ioi x).indicator (1 : ℝ → ℝ) := by ext s; simp [B, Set.indicator_apply, hx]
      rw [hpre, integral_indicator_one measurableSet_Ioi]; simp [hx]
    · have h0 : ∀ s : ℝ, B.indicator (fun _ ↦ (1 : ℝ)) (x, s) = 0 := fun s ↦ by simp [B, hx]
      simp [h0, hx]
  simp_rw [hinner, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi
    (by norm_num : (0 : ℝ) < 1 / 2), smul_eq_mul]
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * Real.exp (-(1 / 2 * x)) * if x ≤ t then k2SumLaw.real (Set.Ioi x) else 0
  have h_ioc : Set.EqOn g
      (fun x ↦ Real.exp ((-1 : ℝ) * x) - (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * x))
      (Set.Ioc 0 t) := fun x hx ↦ by
    simp only [g, hx.2, ↓reduceIte, k2SumLaw_real_Ioi hx.1.le]
    have ha : Real.exp (-(1 / 2 * x)) * Real.exp (-(1 / 2 : ℝ) * x) = Real.exp ((-1 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(1 / 2 * x)) * Real.exp (-x) = Real.exp (-(3 / 2 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = Real.exp (-(1 / 2 * x)) * Real.exp (-(1 / 2 : ℝ) * x) -
            (1 / 2 : ℝ) * (Real.exp (-(1 / 2 * x)) * Real.exp (-x)) := by ring
      _ = _ := by rw [ha, hb]
  rw [integral_Ioi_split_zero ht h_ioc (fun x hx ↦ by simp [g, not_le.mpr hx]) (by fun_prop)
      (integrableOn_zero (μ := volume) (s := Set.Ioi t)),
    integral_zero, add_zero,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul,
    TauCeti.integral_exp_mul (by norm_num : (-1 : ℝ) ≠ 0),
    TauCeti.integral_exp_mul (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
  simp only [mul_zero, Real.exp_zero, neg_mul]; ring

/-- Exact closed form for $\mathbb{P}(T(0, n_0) \le t \wedge H(0, n_0) = 2)$ on $K_2$ at
$\lambda = 1$ for $t \ge 0$. -/
theorem measureReal_K2_passageTime_le_hopCount_two {t : ℝ} (ht : 0 ≤ t) :
    (auxWeightMeasure (completeGraph (Fin 2)) 1).real
        {ω | auxPassageTime (completeGraph (Fin 2)) 0 ω ≤ t ∧
          auxHopCount (completeGraph (Fin 2)) 0 ω = 2} =
      1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t) := by
  obtain ⟨hX, hYZ, hind⟩ := k2_edge_laws
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  have := isProbabilityMeasure_k2SumLaw
  have := isProbabilityMeasure_auxWeightMeasure K2G one_pos
  have hsurv : (auxWeightMeasure K2G 1).real {ω | t < auxPassageTime K2G 0 ω} =
      2 * Real.exp (-t) - Real.exp (-(3 / 2 : ℝ) * t) := by
    have hset : {ω : AuxEdge K2G → ℝ | t < auxPassageTime K2G 0 ω} =
        ((fun ω ↦ ω (AuxEdge.toSource K2G 0)) ⁻¹' Set.Ioi t) ∩
          ((fun ω ↦ ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)) ⁻¹' Set.Ioi t) := by
      ext ω; simp [auxPassageTime_K2_zero]
    have hm1 : (auxWeightMeasure K2G 1).real
        ((fun ω ↦ ω (AuxEdge.toSource K2G 0)) ⁻¹' Set.Ioi t) =
        (expMeasure (1 / 2 : ℝ)).real (Set.Ioi t) :=
      hX.measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi
    have hm2 : (auxWeightMeasure K2G 1).real
        ((fun ω ↦ ω (AuxEdge.internal k2Adj01) + ω (AuxEdge.toSource K2G 1)) ⁻¹' Set.Ioi t) =
        k2SumLaw.real (Set.Ioi t) :=
      hYZ.measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi
    rw [Measure.real_def, hset,
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, hm1, hm2,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) t, k2SumLaw_real_Ioi ht]
    simp only [ht, ↓reduceIte]
    have ha : Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 2 : ℝ) * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-t) = Real.exp (-(3 / 2 : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = 2 * (Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 2 : ℝ) * t)) -
            Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-t) := by ring
      _ = _ := by rw [ha, hb]
  have hle_prob : (auxWeightMeasure K2G 1).real {ω | auxPassageTime K2G 0 ω ≤ t} =
      1 - 2 * Real.exp (-t) + Real.exp (-(3 / 2 : ℝ) * t) := by
    have hcompl : {ω : AuxEdge K2G → ℝ | auxPassageTime K2G 0 ω ≤ t} =
        ({ω : AuxEdge K2G → ℝ | t < auxPassageTime K2G 0 ω})ᶜ := by ext ω; simp
    rw [hcompl, measureReal_compl (measurableSet_lt measurable_const
      (measurable_auxPassageTime K2G 0)), probReal_univ, hsurv]; ring
  let E1 : Set (AuxEdge K2G → ℝ) := {ω | auxPassageTime K2G 0 ω ≤ t ∧ auxHopCount K2G 0 ω = 1}
  let E2 : Set (AuxEdge K2G → ℝ) := {ω | auxPassageTime K2G 0 ω ≤ t ∧ auxHopCount K2G 0 ω = 2}
  have hE2 : MeasurableSet E2 :=
    (measurableSet_le (measurable_auxPassageTime K2G 0) measurable_const).inter
      ((measurable_auxHopCount K2G 0) (measurableSet_singleton 2))
  have hdisj : Disjoint E1 E2 := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    have : (1 : ℕ) = 2 := h1.2.symm.trans h2.2; omega
  have hunion : E1 ∪ E2 = {ω | auxPassageTime K2G 0 ω ≤ t} := by
    ext ω; simp only [E1, E2, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases auxHopCount_K2_zero_mem ω with h1 | h2 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩]
  have hsum : (auxWeightMeasure K2G 1).real (E1 ∪ E2) =
      (auxWeightMeasure K2G 1).real E1 + (auxWeightMeasure K2G 1).real E2 :=
    measureReal_union hdisj hE2
  rw [hunion, hle_prob, measureReal_K2_passageTime_le_hopCount_one ht] at hsum
  linarith

private lemma integral_K2_hopWeight (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (if auxPassageTime K2G 0 ω ≤ t then f (auxHopCount K2G 0 ω) else 0)
        ∂(auxWeightMeasure K2G 1)) =
      (2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * f 1 +
        (1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * f 2 := by
  have := isProbabilityMeasure_auxWeightMeasure K2G one_pos
  let E1 : Set (AuxEdge K2G → ℝ) := {ω | auxPassageTime K2G 0 ω ≤ t ∧ auxHopCount K2G 0 ω = 1}
  let E2 : Set (AuxEdge K2G → ℝ) := {ω | auxPassageTime K2G 0 ω ≤ t ∧ auxHopCount K2G 0 ω = 2}
  have hE1 : MeasurableSet E1 :=
    (measurableSet_le (measurable_auxPassageTime K2G 0) measurable_const).inter
      ((measurable_auxHopCount K2G 0) (measurableSet_singleton 1))
  have hE2 : MeasurableSet E2 :=
    (measurableSet_le (measurable_auxPassageTime K2G 0) measurable_const).inter
      ((measurable_auxHopCount K2G 0) (measurableSet_singleton 2))
  have hcongr :
      (fun ω : AuxEdge K2G → ℝ ↦
        if auxPassageTime K2G 0 ω ≤ t then f (auxHopCount K2G 0 ω) else 0) =
      fun ω ↦ E1.indicator (fun _ ↦ f 1) ω + E2.indicator (fun _ ↦ f 2) ω := by
    funext ω; by_cases hle : auxPassageTime K2G 0 ω ≤ t
    · rcases auxHopCount_K2_zero_mem ω with h | h <;> simp [E1, E2, hle, h]
    · simp [E1, E2, hle]
  rw [hcongr, integral_add ((integrable_const _).indicator hE1)
      ((integrable_const _).indicator hE2),
    integral_indicator hE1, integral_indicator hE2, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, measureReal_K2_passageTime_le_hopCount_one ht,
    measureReal_K2_passageTime_le_hopCount_two ht]

/-- Exact closed form of `gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s)` for
every $t \ge 0$ (`\label{thm:general}`, eq. (3)). -/
theorem gossipQualityProb_K2_one_zero_some {k : ℕ} [NeZero k] (M : QualityChain k)
    {t : ℝ} (ht : 0 ≤ t) (s : Fin k) :
    gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s) =
      (2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * M.qualityDist 0 1 s +
        (1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * M.qualityDist 0 2 s := by
  rw [gossipQualityProb_some]; exact integral_K2_hopWeight (fun h ↦ M.qualityDist 0 h s) ht

/-- 0-step direct source mutation variant of `gossipQualityProb`, evaluating $M_0(H(i, n_0) - 1)$
when $T(i, n_0) \le t$. -/
noncomputable def gossipQualityProbZeroStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k] (rate : ℝ) (M : QualityChain k)
    (i : V) (t : ℝ) : Option (Fin k) → ℝ
  | none => gossipQualityProb G rate M i t none
  | some s =>
      ∫ ω, (if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω - 1) s else 0)
        ∂(auxWeightMeasure G rate)

lemma gossipQualityProbZeroStep_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k] (rate : ℝ) (M : QualityChain k)
    (i : V) (t : ℝ) (q : Option (Fin k)) :
    gossipQualityProbZeroStep G rate M i t q =
      match q with
      | none => gossipQualityProb G rate M i t none
      | some s =>
          ∫ ω, (if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω - 1) s else 0)
            ∂(auxWeightMeasure G rate) := by
  cases q <;> rfl

@[simp, grind =]
lemma gossipQualityProbZeroStep_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k] (rate : ℝ) (M : QualityChain k)
    (i : V) (t : ℝ) (s : Fin k) :
    gossipQualityProbZeroStep G rate M i t (some s) =
      ∫ ω, (if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω - 1) s else 0)
        ∂(auxWeightMeasure G rate) := by
  rw [gossipQualityProbZeroStep_def]

/-- Exact closed form of `gossipQualityProbZeroStep (completeGraph (Fin 2)) 1 M 0 t (some s)`. -/
theorem gossipQualityProbZeroStep_K2_one_zero_some {k : ℕ} [NeZero k] (M : QualityChain k)
    {t : ℝ} (ht : 0 ≤ t) (s : Fin k) :
    gossipQualityProbZeroStep (completeGraph (Fin 2)) 1 M 0 t (some s) =
      (2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * M.qualityDist 0 0 s +
        (1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * M.qualityDist 0 1 s := by
  rw [gossipQualityProbZeroStep_some]
  simpa using integral_K2_hopWeight (fun h ↦ M.qualityDist 0 (h - 1) s) ht

end K2ClosedForm

/-! ### 3. Exact $m = 0..4$ Taylor Asymptotic and Case-2 Refutations on $K_2$ -/

section K2TaylorAndRefutations

private noncomputable def evalFiniteRecK2 (g : FiniteState (Fin 2) → ℝ) :
    ℕ → FiniteState (Fin 2) → ℝ
  | 0, st => g st
  | m + 1, st =>
      ∑ c : FiniteFwdChannel K2G,
        (finiteFwdRate K2G 1 1 c / finiteFwdTotalRate K2G 1 1) *
          evalFiniteRecK2 g m (finiteStep K2G st c)

private lemma discreteJumpCoeff_finiteRun_eq_evalFiniteRecK2 (g : FiniteState (Fin 2) → ℝ) :
    ∀ (m : ℕ) (st : FiniteState (Fin 2)),
      discreteJumpCoeff (finiteFwdRate K2G 1 1)
        (fun l ↦ g (finiteRun K2G (l.map Prod.snd) st)) m = evalFiniteRecK2 g m st
  | 0, st => by rw [discreteJumpCoeff_zero, List.map_nil, finiteRun_nil]; rfl
  | m + 1, st => by
    rw [discreteJumpCoeff_def]
    simp only [List.map_ofFn, Function.comp_def, ← finiteFwdTotalRate_def]
    let e : (Fin (m + 1) → FiniteFwdChannel K2G) ≃
        FiniteFwdChannel K2G × (Fin m → FiniteFwdChannel K2G) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail, right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p ↦
        (finiteFwdRate K2G 1 1 p.1 / finiteFwdTotalRate K2G 1 1 *
          ∏ j : Fin m, finiteFwdRate K2G 1 1 (p.2 j) / finiteFwdTotalRate K2G 1 1) *
          g (finiteRun K2G (p.1 :: (List.ofFn p.2)) st)) (fun f ↦ by
        simp only [e, Fin.prod_univ_succ, List.ofFn_succ]; rfl),
      Fintype.sum_prod_type]
    simp only [evalFiniteRecK2, finiteRun_cons]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsub := discreteJumpCoeff_finiteRun_eq_evalFiniteRecK2 g m (finiteStep K2G st c)
    rw [discreteJumpCoeff_def] at hsub; simp only [List.map_ofFn, Function.comp_def] at hsub
    rw [← hsub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← finiteFwdTotalRate_def]; ring

private def addWeightedK2 {α : Type*} [DecidableEq α] (a : α) (w : ℕ) :
    List (α × ℕ) → List (α × ℕ)
  | [] => [(a, w)]
  | (b, wb) :: rest =>
      if a = b then (b, wb + w) :: rest else (b, wb) :: addWeightedK2 a w rest

private lemma sum_addWeightedK2 {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) (w : ℕ) :
    ∀ l : List (α × ℕ),
      ((addWeightedK2 a w l).map fun p ↦ (p.2 : ℝ) * f p.1).sum =
        (w : ℝ) * f a + (l.map fun p ↦ (p.2 : ℝ) * f p.1).sum
  | [] => by simp [addWeightedK2]
  | (b, wb) :: rest => by
    dsimp only [addWeightedK2]
    split_ifs with hab
    · subst hab; simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring
    · simp only [List.map_cons, List.sum_cons, sum_addWeightedK2 f a w rest]; ring

private def k2ChannelsList : List (FiniteFwdChannel K2G × ℕ) :=
  [ (.sourceUpdate, 2), (.edge (FwdEdge.fromSource K2G 0), 1),
    (.edge (FwdEdge.fromSource K2G 1), 1), (.edge (FwdEdge.internal k2Adj01), 2),
    (.edge (FwdEdge.internal k2Adj10), 2) ]

private abbrev K2Compact := ℕ × Option (ℕ × ℕ) × Option (ℕ × ℕ)

private def toK2Compact (st : FiniteState (Fin 2)) : K2Compact := (st.1, st.2 0, st.2 1)
private def ofK2Compact (c : K2Compact) : FiniteState (Fin 2) :=
  (c.1, fun i ↦ if i = 0 then c.2.1 else c.2.2)

private lemma ofK2Compact_toK2Compact (st : FiniteState (Fin 2)) :
    ofK2Compact (toK2Compact st) = st := by
  ext1 <;> [rfl; (funext i; fin_cases i <;> simp [toK2Compact, ofK2Compact])]

private def k2StepCompact' (st : K2Compact) (c : FiniteFwdChannel K2G) : K2Compact :=
  toK2Compact (finiteStep K2G (ofK2Compact st) c)

private def k2StepDP' (dist : List (K2Compact × ℕ)) : List (K2Compact × ℕ) :=
  dist.foldl (fun acc ⟨st, w⟩ ↦ k2ChannelsList.foldl
    (fun acc2 ⟨c, wc⟩ ↦ addWeightedK2 (k2StepCompact' st c) (w * wc) acc2) acc) []

private lemma k2TotalRate_eq_four : finiteFwdTotalRate K2G 1 1 = 4 := by
  rw [finiteFwdTotalRate_eq, fwdTotalRate_eq_of_connected K2G SimpleGraph.connected_top]
  norm_num [Fintype.card_fin]

private lemma k2ChannelsList_eval_sum (g : FiniteState (Fin 2) → ℝ) (st : K2Compact) :
    ((k2ChannelsList.map fun cw ↦ (cw.2 : ℝ) * g (ofK2Compact (k2StepCompact' st cw.1))).sum) / 8 =
      ∑ c : FiniteFwdChannel K2G,
        (finiteFwdRate K2G 1 1 c / finiteFwdTotalRate K2G 1 1) *
          g (finiteStep K2G (ofK2Compact st) c) := by
  have huniv : (Finset.univ : Finset (FiniteFwdChannel K2G)) =
      {.sourceUpdate, .edge (FwdEdge.fromSource K2G 0), .edge (FwdEdge.fromSource K2G 1),
        .edge (FwdEdge.internal k2Adj01), .edge (FwdEdge.internal k2Adj10)} := by
    ext c; rcases c with _ | ⟨⟨x, y⟩, hxy⟩
    · simp
    · simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        FiniteFwdChannel.edge.injEq, FwdEdge.ext_iff]
      rcases x with _ | u <;> rcases y with _ | v
      · exact False.elim hxy
      · fin_cases v <;> simp
      · exact False.elim hxy
      · fin_cases u <;> fin_cases v
        · exact False.elim (hxy rfl)
        · simp
        · simp
        · exact False.elim (hxy rfl)
  have hdeg0 : K2G.degree 0 = 1 := by decide
  have hdeg1 : K2G.degree 1 = 1 := by decide
  rw [k2TotalRate_eq_four, huniv, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [FwdEdge.ext_iff]), Finset.sum_insert (by simp [FwdEdge.ext_iff]),
    Finset.sum_insert (by simp [FwdEdge.ext_iff]), Finset.sum_singleton]
  simp only [finiteFwdRate_sourceUpdate, finiteFwdRate_edge, fwdEdgeRate_fromSource,
    fwdEdgeRate_internal, hdeg0, hdeg1, Fintype.card_fin, k2ChannelsList, k2StepCompact',
    ofK2Compact_toK2Compact, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num; ring

private lemma k2StepDP'_inner_eq (h : K2Compact → ℝ) (st : K2Compact) (w : ℕ)
    (acc : List (K2Compact × ℕ)) :
    ((k2ChannelsList.foldl (fun acc2 ⟨c, wc⟩ ↦
        addWeightedK2 (k2StepCompact' st c) (w * wc) acc2) acc).map
        fun p ↦ (p.2 : ℝ) * h p.1).sum =
      (acc.map fun p ↦ (p.2 : ℝ) * h p.1).sum +
        (w : ℝ) * (k2ChannelsList.map fun cw ↦ (cw.2 : ℝ) * h (k2StepCompact' st cw.1)).sum := by
  simp only [k2ChannelsList, List.foldl_cons, List.foldl_nil, sum_addWeightedK2, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil, add_zero, Nat.cast_mul]
  ring

private lemma k2StepDP'_eval (g : FiniteState (Fin 2) → ℝ) (m : ℕ) (dist : List (K2Compact × ℕ)) :
    ((k2StepDP' dist).map fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g m (ofK2Compact p.1)).sum / 8 =
      (dist.map fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g (m + 1) (ofK2Compact p.1)).sum := by
  have hfold : ∀ (l acc : List (K2Compact × ℕ)),
      ((l.foldl (fun a ⟨st, w⟩ ↦ k2ChannelsList.foldl
        (fun a2 ⟨c, wc⟩ ↦ addWeightedK2 (k2StepCompact' st c) (w * wc) a2) a) acc).map
          fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g m (ofK2Compact p.1)).sum / 8 =
        (acc.map fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g m (ofK2Compact p.1)).sum / 8 +
          (l.map fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g (m + 1) (ofK2Compact p.1)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc; simp only [List.foldl_cons]
      rw [ih, k2StepDP'_inner_eq (fun c ↦ evalFiniteRecK2 g m (ofK2Compact c)), add_div,
        mul_div_assoc, k2ChannelsList_eval_sum]
      simp only [evalFiniteRecK2, List.map_cons, List.sum_cons]; ring
  simpa [k2StepDP'] using hfold dist []

private def k2DP' (m : ℕ) : List (K2Compact × ℕ) :=
  Nat.iterate k2StepDP' m [(toK2Compact (finiteInit (Fin 2)), 1)]

private lemma evalFiniteRecK2_eq_k2DP' (g : FiniteState (Fin 2) → ℝ) (m : ℕ) :
    evalFiniteRecK2 g m (finiteInit (Fin 2)) =
      ((k2DP' m).map fun p ↦ (p.2 : ℝ) * g (ofK2Compact p.1)).sum / (8 : ℝ) ^ m := by
  have hiter : ∀ k r : ℕ, ∀ dist : List (K2Compact × ℕ),
      (dist.map fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g (k + r) (ofK2Compact p.1)).sum =
        ((Nat.iterate k2StepDP' k dist).map
          fun p ↦ (p.2 : ℝ) * evalFiniteRecK2 g r (ofK2Compact p.1)).sum / (8 : ℝ) ^ k := by
    intro k; induction k with
    | zero => intro r dist; simp
    | succ k ih =>
      intro r dist
      rw [show k + 1 + r = k + (r + 1) by omega, ih (r + 1) dist,
        ← k2StepDP'_eval g r (Nat.iterate k2StepDP' k dist),
        ← Function.iterate_succ_apply' k2StepDP' k dist, div_div, ← pow_succ']
  simpa [k2DP', ofK2Compact_toK2Compact, evalFiniteRecK2] using
    hiter m 0 [(toK2Compact (finiteInit (Fin 2)), 1)]

private def k2Node0Sum (hopVal : ℕ) (dist : List (K2Compact × ℕ)) : ℕ :=
  (dist.map fun p ↦
    match p.1.2.1 with | some (_, h) => if h = hopVal then p.2 else 0 | _ => 0).sum

private def okHop12 (o : Option (ℕ × ℕ)) : Bool :=
  match o with | none => true | some (_, h) => h == 1 || h == 2

private lemma sum_k2DP'_eval (a b : ℝ) (f : Option (ℕ × ℕ) → ℝ) (hf0 : f none = 0)
    (hf1 : ∀ v, f (some (v, 1)) = a) (hf2 : ∀ v, f (some (v, 2)) = b) :
    ∀ l : List (K2Compact × ℕ), l.all (fun p ↦ okHop12 p.1.2.1) = true →
      (l.map fun p ↦ (p.2 : ℝ) * f p.1.2.1).sum =
        (k2Node0Sum 1 l : ℝ) * a + (k2Node0Sum 2 l : ℝ) * b
  | [], _ => by simp [k2Node0Sum]
  | p :: rest, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.map_cons, List.sum_cons, sum_k2DP'_eval a b f hf0 hf1 hf2 rest hl.2]
    cases hst : p.1.2.1 with
    | none => simp [k2Node0Sum, hst, hf0]
    | some vh =>
      rcases vh with ⟨v, h⟩; have hok := hl.1; rw [hst, okHop12] at hok
      simp only [Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | rfl <;>
        [simp [k2Node0Sum, hst, hf1]; simp [k2Node0Sum, hst, hf2]] <;> ring

private lemma finiteDiscreteQualityCoeff_K2_of_dp {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) (m c₁ c₂ : ℕ)
    (h1 : k2Node0Sum 1 (k2DP' m) = c₁) (h2 : k2Node0Sum 2 (k2DP' m) = c₂)
    (hall : (k2DP' m).all (fun p ↦ okHop12 p.1.2.1) = true) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) m =
      (c₁ : ℝ) / (8 : ℝ) ^ m *
        (if hopOffset = 0 then M.qualityDist 0 0 s else M.qualityDist 0 1 s) +
      (c₂ : ℝ) / (8 : ℝ) ^ m *
        (if hopOffset = 0 then M.qualityDist 0 1 s else M.qualityDist 0 2 s) := by
  let g : FiniteState (Fin 2) → ℝ := fun st ↦ finiteQualityEval M hopOffset (st.2 0) (some s)
  rw [finiteDiscreteQualityCoeff_def]
  have hrun : (fun l : List (ℝ≥0 × FiniteFwdChannel K2G) ↦
      finiteQualityEval M hopOffset ((finiteRun K2G (l.map Prod.snd) (finiteInit (Fin 2))).2 0)
        (some s)) = fun l ↦ g (finiteRun K2G (l.map Prod.snd) (finiteInit (Fin 2))) := rfl
  rw [hrun, discreteJumpCoeff_finiteRun_eq_evalFiniteRecK2 g m (finiteInit (Fin 2)),
    evalFiniteRecK2_eq_k2DP']
  have hterm : ((k2DP' m).map fun p ↦ (p.2 : ℝ) * g (ofK2Compact p.1)).sum =
      (k2Node0Sum 1 (k2DP' m) : ℝ) *
        (if hopOffset = 0 then M.qualityDist 0 0 s else M.qualityDist 0 1 s) +
      (k2Node0Sum 2 (k2DP' m) : ℝ) *
        (if hopOffset = 0 then M.qualityDist 0 1 s else M.qualityDist 0 2 s) := by
    have hfun : (fun p : K2Compact × ℕ ↦ (p.2 : ℝ) * g (ofK2Compact p.1)) =
        fun p ↦ (p.2 : ℝ) * finiteQualityEval M hopOffset p.1.2.1 (some s) := rfl
    rw [hfun]
    exact sum_k2DP'_eval _ _ (fun o ↦ finiteQualityEval M hopOffset o (some s))
      (by simp [finiteQualityEval_def]) (fun _ ↦ by simp [finiteQualityEval_def])
      (fun _ ↦ by simp [finiteQualityEval_def]) (k2DP' m) hall
  rw [hterm, h1, h2]; ring

/-- Exact $m = 0$ uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$. -/
theorem finiteDiscreteQualityCoeff_K2_zero {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) 0 = 0 := by
  rw [finiteDiscreteQualityCoeff_K2_of_dp M hopOffset s 0 0 0 (by decide) (by decide) (by decide)]
  norm_num

/-- Exact $m = 1$ uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$. -/
theorem finiteDiscreteQualityCoeff_K2_one {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) 1 =
      (1 : ℝ) / 8 * (if hopOffset = 0 then M.qualityDist 0 0 s else M.qualityDist 0 1 s) := by
  rw [finiteDiscreteQualityCoeff_K2_of_dp M hopOffset s 1 1 0 (by decide) (by decide) (by decide)]
  norm_num

/-- Exact $m = 2$ uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$. -/
theorem finiteDiscreteQualityCoeff_K2_two {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) 2 =
      (15 : ℝ) / 64 * (if hopOffset = 0 then M.qualityDist 0 0 s else M.qualityDist 0 1 s) +
        (1 : ℝ) / 32 * (if hopOffset = 0 then M.qualityDist 0 1 s else M.qualityDist 0 2 s) := by
  rw [finiteDiscreteQualityCoeff_K2_of_dp M hopOffset s 2 15 2 (by decide) (by decide) (by decide)]
  norm_num

/-- Exact $m = 3$ uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$. -/
theorem finiteDiscreteQualityCoeff_K2_three {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) 3 =
      (167 : ℝ) / 512 * (if hopOffset = 0 then M.qualityDist 0 0 s else M.qualityDist 0 1 s) +
        (19 : ℝ) / 256 * (if hopOffset = 0 then M.qualityDist 0 1 s else M.qualityDist 0 2 s) := by
  rw [finiteDiscreteQualityCoeff_K2_of_dp M hopOffset s 3 167 38
    (by decide) (by decide) (by decide)]
  norm_num

private lemma finiteDiscreteQualityCoeff_abs_le_one {k : ℕ} [NeZero k] (M : QualityChain k)
    (hopOffset : ℕ) (s : Fin k) (m : ℕ) :
    |finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M hopOffset 0 (some s) m| ≤ 1 := by
  rw [finiteDiscreteQualityCoeff_def]
  exact discreteJumpCoeff_abs_le _ (finiteFwdRate_pos K2G one_pos one_pos) _ 1
    (fun _ ↦ finiteQualityEval_abs_le_one _ _ _ _) m

private lemma exp_taylor5_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have h := Real.exp_bound hx (by norm_num : 0 < 5)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m ! : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    norm_num
  rw [hsum] at h; exact h.trans_eq (by norm_num [Nat.factorial]; ring)

private lemma abs_poissonSeries_sub_k2Gossip_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {c : ℕ → ℝ} (hc_bound : ∀ m, |c m| ≤ 1)
    (hc0 : c 0 = 0) (hc1 : c 1 = 1 / 8 * a) (hc2 : c 2 = 15 / 64 * a + 1 / 32 * b)
    (hc3 : c 3 = 167 / 512 * a + 19 / 256 * b) (hc4 : c 4 = 1647 / 4096 * a + 241 / 2048 * b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    |(∑' m : ℕ, Real.exp (-(4 * t)) * ((4 * t) ^ m / (m ! : ℝ)) * c m) -
        ((2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * a +
          (1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * b) -
        ((a - b) / 96) * t ^ 4| ≤ 32 * t ^ 5 := by
  have h4t : |4 * t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h3t : |3 * t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h5t : |(5 / 2 : ℝ) * t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hsum_c : Summable fun m : ℕ ↦ ((4 * t) ^ m / (m ! : ℝ)) * c m := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (4 * t) ^ m / (m ! : ℝ))
      (Real.summable_pow_div_factorial (4 * t)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) m)
      (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (by linarith) m) (Nat.cast_nonneg _))
      (hc_bound m)
  have hexp_mul_sub :
      Real.exp (4 * t) * (∑' m : ℕ, Real.exp (-(4 * t)) * ((4 * t) ^ m / (m ! : ℝ)) * c m) =
        ∑' m : ℕ, ((4 * t) ^ m / (m ! : ℝ)) * c m := by
    have hmul : ∀ m : ℕ, Real.exp (-(4 * t)) * ((4 * t) ^ m / (m ! : ℝ)) * c m =
        Real.exp (-(4 * t)) * (((4 * t) ^ m / (m ! : ℝ)) * c m) := fun m ↦ by ring
    simp_rw [hmul, tsum_mul_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hsplit := (hsum_c.sum_add_tsum_nat_add 5).symm
  have hsplit_exp := (Real.summable_pow_div_factorial (4 * t)).sum_add_tsum_nat_add 5
  have hexp_tsum : (∑' m : ℕ, (4 * t) ^ m / (m ! : ℝ)) = Real.exp (4 * t) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (4 * t)).tsum_eq
  have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
  have htail_bound : |∑' j : ℕ, ((4 * t) ^ (j + 5) / ((j + 5) ! : ℝ)) * c (j + 5)| ≤
      11 * t ^ 5 := by
    have hts := (hsum_c.comp_injective (add_left_injective 5)).norm
    calc _ ≤ ∑' j : ℕ, |((4 * t) ^ (j + 5) / ((j + 5) ! : ℝ)) * c (j + 5)| :=
          norm_tsum_le_tsum_norm hts
      _ ≤ ∑' j : ℕ, (4 * t) ^ (j + 5) / ((j + 5) ! : ℝ) := by
          refine hts.tsum_le_tsum (fun j ↦ ?_)
            ((Real.summable_pow_div_factorial (4 * t)).comp_injective (add_left_injective 5))
          rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))]
          exact mul_le_of_le_one_right
            (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (hc_bound _)
      _ = Real.exp (4 * t) - ∑ m ∈ Finset.range 5, (4 * t) ^ m / (m ! : ℝ) := by
          rw [eq_sub_iff_add_eq', hsplit_exp, hexp_tsum]
      _ ≤ |4 * t| ^ 5 * (6 / (120 * 5)) :=
          (le_abs_self _).trans ((Real.exp_bound h4t (by norm_num : 0 < 5)).trans_eq (by
            norm_num [Nat.factorial]))
      _ ≤ 11 * t ^ 5 := by rw [abs_of_nonneg (by linarith)]; linarith
  let P4 : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
  have e43 : Real.exp (4 * t) * Real.exp (-t) = Real.exp (3 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e45 : Real.exp (4 * t) * Real.exp (-(3 / 2 : ℝ) * t) = Real.exp ((5 / 2 : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha_mul : Real.exp (4 * t) *
      ((2 / 3 - Real.exp (-t) + 1 / 3 * Real.exp (-(3 / 2 : ℝ) * t)) * a) =
      (2 / 3 * Real.exp (4 * t) - Real.exp (3 * t) + 1 / 3 * Real.exp ((5 / 2 : ℝ) * t)) * a := by
    rw [← mul_assoc]; congr 1; linear_combination -e43 + (1 / 3) * e45
  have hb_mul : Real.exp (4 * t) *
      ((1 / 3 - Real.exp (-t) + 2 / 3 * Real.exp (-(3 / 2 : ℝ) * t)) * b) =
      (1 / 3 * Real.exp (4 * t) - Real.exp (3 * t) + 2 / 3 * Real.exp ((5 / 2 : ℝ) * t)) * b := by
    rw [← mul_assoc]; congr 1; linear_combination -e43 + (2 / 3) * e45
  have hpoly :
      (∑ m ∈ Finset.range 5, ((4 * t) ^ m / (m ! : ℝ)) * c m) -
        ((2 / 3 * P4 (4 * t) - P4 (3 * t) + 1 / 3 * P4 ((5 / 2 : ℝ) * t)) * a +
          (1 / 3 * P4 (4 * t) - P4 (3 * t) + 2 / 3 * P4 ((5 / 2 : ℝ) * t)) * b) =
        ((a - b) / 96) * t ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      hc0, hc1, hc2, hc3, hc4, P4]
    norm_num; ring
  let D : ℝ := (∑' m : ℕ, Real.exp (-(4 * t)) * ((4 * t) ^ m / (m ! : ℝ)) * c m) -
    ((2 / 3 - Real.exp (-t) + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * a +
      (1 / 3 - Real.exp (-t) + (2 / 3) * Real.exp (-(3 / 2 : ℝ) * t)) * b)
  let r4 := Real.exp (4 * t) - P4 (4 * t)
  let r3 := Real.exp (3 * t) - P4 (3 * t)
  let r5 := Real.exp ((5 / 2 : ℝ) * t) - P4 ((5 / 2 : ℝ) * t)
  have hE_eq : Real.exp (4 * t) * D - ((a - b) / 96) * t ^ 4 =
      (∑' j : ℕ, ((4 * t) ^ (j + 5) / ((j + 5) ! : ℝ)) * c (j + 5)) -
        ((2 / 3 * r4 - r3 + 1 / 3 * r5) * a + (1 / 3 * r4 - r3 + 2 / 3 * r5) * b) := by
    dsimp only [D, r4, r3, r5]
    rw [mul_sub, hexp_mul_sub, mul_add, ha_mul, hb_mul, hsplit, ← hpoly]; ring
  have hr4 : |r4| ≤ 1024 / 100 * t ^ 5 :=
    (exp_taylor5_bound h4t).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have hr3 : |r3| ≤ 243 / 100 * t ^ 5 :=
    (exp_taylor5_bound h3t).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have hr5 : |r5| ≤ 3125 / 3200 * t ^ 5 :=
    (exp_taylor5_bound h5t).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have h10 : |2 / 3 * r4 - r3 + 1 / 3 * r5| ≤ 10 * t ^ 5 := by
    have htri : |2 / 3 * r4 - r3 + 1 / 3 * r5| ≤ 2 / 3 * |r4| + |r3| + 1 / 3 * |r5| := by
      calc _ ≤ |2 / 3 * r4 - r3| + |1 / 3 * r5| := abs_add_le _ _
        _ ≤ (|2 / 3 * r4| + |r3|) + |1 / 3 * r5| := add_le_add (abs_sub _ _) le_rfl
        _ = _ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith
  have h7 : |1 / 3 * r4 - r3 + 2 / 3 * r5| ≤ 7 * t ^ 5 := by
    have htri : |1 / 3 * r4 - r3 + 2 / 3 * r5| ≤ 1 / 3 * |r4| + |r3| + 2 / 3 * |r5| := by
      calc _ ≤ |1 / 3 * r4 - r3| + |2 / 3 * r5| := abs_add_le _ _
        _ ≤ (|1 / 3 * r4| + |r3|) + |2 / 3 * r5| := add_le_add (abs_sub _ _) le_rfl
        _ = _ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have hbig : |Real.exp (4 * t) * D - ((a - b) / 96) * t ^ 4| ≤ 28 * t ^ 5 := by
    rw [hE_eq]
    have hsum_ab : |(2 / 3 * r4 - r3 + 1 / 3 * r5) * a + (1 / 3 * r4 - r3 + 2 / 3 * r5) * b| ≤
        |2 / 3 * r4 - r3 + 1 / 3 * r5| * a + |1 / 3 * r4 - r3 + 2 / 3 * r5| * b :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg ha0])
        (by rw [abs_mul, abs_of_nonneg hb0]))
    have h1a : |2 / 3 * r4 - r3 + 1 / 3 * r5| * a ≤ 10 * t ^ 5 :=
      (mul_le_of_le_one_right (abs_nonneg _) ha1).trans h10
    have h2b : |1 / 3 * r4 - r3 + 2 / 3 * r5| * b ≤ 7 * t ^ 5 :=
      (mul_le_of_le_one_right (abs_nonneg _) hb1).trans h7
    linarith [abs_sub (∑' j : ℕ, ((4 * t) ^ (j + 5) / ((j + 5) ! : ℝ)) * c (j + 5))
      ((2 / 3 * r4 - r3 + 1 / 3 * r5) * a + (1 / 3 * r4 - r3 + 2 / 3 * r5) * b)]
  have hexp_neg_sub : |Real.exp (-(4 * t)) - 1| ≤ 4 * t := by
    have h1 := Real.add_one_le_exp (-(4 * t))
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]; linarith
  have hab1 : |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hab96 : |(a - b) / 96| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)]; linarith
  have hD_decomp : D - ((a - b) / 96) * t ^ 4 =
      Real.exp (-(4 * t)) * (Real.exp (4 * t) * D - ((a - b) / 96) * t ^ 4) +
        (Real.exp (-(4 * t)) - 1) * (((a - b) / 96) * t ^ 4) := by
    have he1 : Real.exp (-(4 * t)) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = (Real.exp (-(4 * t)) * Real.exp (4 * t)) * D - ((a - b) / 96) * t ^ 4 := by
            rw [he1, one_mul]
      _ = _ := by ring
  change |D - ((a - b) / 96) * t ^ 4| ≤ 32 * t ^ 5
  rw [hD_decomp]
  have hp1 : |Real.exp (-(4 * t)) * (Real.exp (4 * t) * D - ((a - b) / 96) * t ^ 4)| ≤
      28 * t ^ 5 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hbig (abs_nonneg _)
      zero_le_one).trans (by linarith)
  have hp2 : |(Real.exp (-(4 * t)) - 1) * (((a - b) / 96) * t ^ 4)| ≤ 4 * t ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 4)]
    exact (mul_le_mul hexp_neg_sub (mul_le_mul_of_nonneg_right hab96 (pow_nonneg ht0 4))
      (by positivity) (by linarith)).trans_eq (by ring)
  linarith [abs_add_le (Real.exp (-(4 * t)) * (Real.exp (4 * t) * D - ((a - b) / 96) * t ^ 4))
    ((Real.exp (-(4 * t)) - 1) * (((a - b) / 96) * t ^ 4))]

/-- Explicit $O(t^5)$ bound on `finiteQualityProb - gossipQualityProb` on $K_2$ at
$\lambda = \lambda_e = 1$ (1-step convention). -/
theorem abs_finiteQualityProb_sub_gossipQualityProb_K2_le {k : ℕ} [NeZero k] (M : QualityChain k)
    (s : Fin k) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 4) :
    |finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 t (some s) -
        gossipQualityProb (completeGraph (Fin 2)) 1 M 0 (t : ℝ) (some s) -
        ((M.qualityDist 0 1 s - M.qualityDist 0 2 s) / 96) * (t : ℝ) ^ 4| ≤
      32 * (t : ℝ) ^ 5 := by
  rw [finiteQualityProb_eq_tsum_poisson _ one_pos one_pos M 0 t (some s),
    gossipQualityProb_K2_one_zero_some M t.coe_nonneg s]
  simp only [show finiteFwdTotalRate (completeGraph (Fin 2)) 1 1 = 4 from k2TotalRate_eq_four]
  refine abs_poissonSeries_sub_k2Gossip_le (M.qualityDist_nonneg 0 1 s)
    (M.qualityDist_le_one 0 1 s) (M.qualityDist_nonneg 0 2 s) (M.qualityDist_le_one 0 2 s)
    (finiteDiscreteQualityCoeff_abs_le_one M 1 s)
    (finiteDiscreteQualityCoeff_K2_zero M 1 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_one M 1 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_two M 1 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_three M 1 s)
    (finiteDiscreteQualityCoeff_K2_four M s) t.coe_nonneg ht

/-- Explicit $O(t^5)$ bound on `finiteQualityProbZeroStep - gossipQualityProbZeroStep` on $K_2$
at $\lambda = \lambda_e = 1$ (0-step convention). -/
theorem abs_finiteQualityProbZeroStep_sub_gossipQualityProbZeroStep_K2_le {k : ℕ} [NeZero k]
    (M : QualityChain k) (s : Fin k) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 4) :
    |finiteQualityProbZeroStep (completeGraph (Fin 2)) 1 1 M 0 t (some s) -
        gossipQualityProbZeroStep (completeGraph (Fin 2)) 1 M 0 (t : ℝ) (some s) -
        ((M.qualityDist 0 0 s - M.qualityDist 0 1 s) / 96) * (t : ℝ) ^ 4| ≤
      32 * (t : ℝ) ^ 5 := by
  rw [finiteQualityProbZeroStep_eq_tsum_poisson _ one_pos one_pos M 0 t (some s),
    gossipQualityProbZeroStep_K2_one_zero_some M t.coe_nonneg s]
  simp only [show finiteFwdTotalRate (completeGraph (Fin 2)) 1 1 = 4 from k2TotalRate_eq_four]
  refine abs_poissonSeries_sub_k2Gossip_le (M.qualityDist_nonneg 0 0 s)
    (M.qualityDist_le_one 0 0 s) (M.qualityDist_nonneg 0 1 s) (M.qualityDist_le_one 0 1 s)
    (finiteDiscreteQualityCoeff_abs_le_one M 0 s)
    (finiteDiscreteQualityCoeff_K2_zero M 0 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_one M 0 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_two M 0 s)
    (by simpa using finiteDiscreteQualityCoeff_K2_three M 0 s)
    (finiteDiscreteQualityCoeff_K2_four_zeroStep M s) t.coe_nonneg ht

/-- Exact $t \to 0^+$ $t^4 / 96$ asymptotic discrepancy on $K_2$ at $\lambda = \lambda_e = 1$. -/
theorem tendsto_finiteQualityProb_sub_gossipQualityProb_K2 {k : ℕ} [NeZero k]
    (M : QualityChain k) (s : Fin k) :
    Tendsto (fun t : ℝ ↦
        (finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 t.toNNReal (some s) -
          gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s)) / t ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 ((M.qualityDist 0 1 s - M.qualityDist 0 2 s) / 96)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlin : Tendsto (fun t : ℝ ↦ 32 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_id.const_mul (32 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlin
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ⟨ht0, ht4⟩
  have ht4_pos : 0 < t ^ 4 := pow_pos ht0 4
  let tnn : ℝ≥0 := t.toNNReal
  have htnn : (tnn : ℝ) = t := Real.coe_toNNReal t ht0.le
  have hbd := abs_finiteQualityProb_sub_gossipQualityProb_K2_le M s (t := tnn) (htnn.symm ▸ ht4)
  rw [htnn] at hbd
  rw [Real.norm_eq_abs]
  have hrew :
      (finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 tnn (some s) -
        gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s)) / t ^ 4 -
      (M.qualityDist 0 1 s - M.qualityDist 0 2 s) / 96 =
      (finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 tnn (some s) -
        gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s) -
        ((M.qualityDist 0 1 s - M.qualityDist 0 2 s) / 96) * t ^ 4) / t ^ 4 := by
    field_simp [ht4_pos.ne']
  change |(finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 tnn (some s) -
      gossipQualityProb (completeGraph (Fin 2)) 1 M 0 t (some s)) / t ^ 4 -
    (M.qualityDist 0 1 s - M.qualityDist 0 2 s) / 96| ≤ 32 * t
  rw [hrew, abs_div, abs_of_pos ht4_pos, div_le_iff₀ ht4_pos]
  exact hbd.trans_eq (by ring)

private lemma ne_at_small_time {f g : ℝ≥0 → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hbd : ∀ {t : ℝ≥0}, (t : ℝ) ≤ 1 / 4 → |f t - g t - L * (t : ℝ) ^ 4| ≤ 32 * (t : ℝ) ^ 5) :
    ∃ t : ℝ≥0, 0 < t ∧ f t ≠ g t := by
  have hLa : 0 < |L| := abs_pos.mpr hL
  let tr : ℝ := min (1 / 4) (|L| / 64)
  have htr_pos : 0 < tr := lt_min (by norm_num) (by positivity)
  let t : ℝ≥0 := ⟨tr, htr_pos.le⟩
  refine ⟨t, htr_pos, fun heq ↦ ?_⟩
  have h := hbd (t := t) (min_le_left _ _ : tr ≤ 1 / 4)
  rw [heq, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg t.coe_nonneg 4)] at h
  have hcontr : |L| ≤ 32 * tr := by
    rw [← mul_le_mul_iff_left₀ (pow_pos htr_pos 4)]
    exact h.trans_eq (by change 32 * tr ^ 5 = (32 * tr) * tr ^ 4; ring)
  have : tr ≤ |L| / 64 := min_le_right _ _
  linarith

/-- **Case-2 refutation of `\label{thm:general}` for finite $\lambda_e$ on $K_2$ (1-step)**. -/
theorem thm_general_false_finiteRate_oneStep {k : ℕ} [NeZero k] (M : QualityChain k) (s : Fin k)
    (hne : M.qualityDist 0 1 s ≠ M.qualityDist 0 2 s) :
    ∃ t : ℝ≥0, 0 < t ∧
      finiteQualityProb (completeGraph (Fin 2)) 1 1 M 0 t (some s) ≠
        gossipQualityProb (completeGraph (Fin 2)) 1 M 0 (t : ℝ) (some s) :=
  ne_at_small_time (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num))
    (fun ht ↦ abs_finiteQualityProb_sub_gossipQualityProb_K2_le M s ht)

/-- **Case-2 refutation of `\label{thm:general}` for finite $\lambda_e$ on $K_2$ (0-step)**. -/
theorem thm_general_false_finiteRate_zeroStep {k : ℕ} [NeZero k] (M : QualityChain k) (s : Fin k)
    (hne : M.qualityDist 0 0 s ≠ M.qualityDist 0 1 s) :
    ∃ t : ℝ≥0, 0 < t ∧
      finiteQualityProbZeroStep (completeGraph (Fin 2)) 1 1 M 0 t (some s) ≠
        gossipQualityProbZeroStep (completeGraph (Fin 2)) 1 M 0 (t : ℝ) (some s) :=
  ne_at_small_time (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num))
    (fun ht ↦ abs_finiteQualityProbZeroStep_sub_gossipQualityProbZeroStep_K2_le M s ht)

/-- Specialization of `thm_general_false_finiteRate_oneStep` to `misinfoChain p`. -/
theorem thm_general_false_finiteRate_misinfoChain_oneStep {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t : ℝ≥0, 0 < t ∧
      finiteQualityProb (completeGraph (Fin 2)) 1 1
          (misinfoChain p hp.1.le hp.2.le) 0 t (some 0) ≠
        gossipQualityProb (completeGraph (Fin 2)) 1
          (misinfoChain p hp.1.le hp.2.le) 0 (t : ℝ) (some 0) := by
  refine thm_general_false_finiteRate_oneStep _ 0 ?_
  simp only [misinfoChain_qualityDist_true]; nlinarith [hp.1, hp.2]

/-- Specialization of `thm_general_false_finiteRate_zeroStep` to `misinfoChain p`. -/
theorem thm_general_false_finiteRate_misinfoChain_zeroStep {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t : ℝ≥0, 0 < t ∧
      finiteQualityProbZeroStep (completeGraph (Fin 2)) 1 1
          (misinfoChain p hp.1.le hp.2.le) 0 t (some 0) ≠
        gossipQualityProbZeroStep (completeGraph (Fin 2)) 1
          (misinfoChain p hp.1.le hp.2.le) 0 (t : ℝ) (some 0) := by
  refine thm_general_false_finiteRate_zeroStep _ 0 ?_
  simp only [misinfoChain_qualityDist_true, pow_zero, pow_one]
  exact (ne_of_lt hp.2).symm

/-- Universally quantified Case-2 refutation of `\label{thm:general}` for finite $\lambda_e = 1$
on $K_2$ (1-step convention). -/
theorem not_thm_general_finiteRate :
    ¬ (∀ (M : QualityChain 2) (i : Fin 2) (t : ℝ≥0) (s : Fin 2),
      finiteQualityProb (completeGraph (Fin 2)) 1 1 M i t (some s) =
        gossipQualityProb (completeGraph (Fin 2)) 1 M i (t : ℝ) (some s)) := by
  intro hall
  obtain ⟨t, _, hne⟩ := thm_general_false_finiteRate_misinfoChain_oneStep
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  exact hne (hall _ 0 t 0)

/-- Universally quantified Case-2 refutation of `\label{thm:general}` for finite $\lambda_e = 1$
on $K_2$ (0-step convention). -/
theorem not_thm_general_finiteRate_zeroStep :
    ¬ (∀ (M : QualityChain 2) (i : Fin 2) (t : ℝ≥0) (s : Fin 2),
      finiteQualityProbZeroStep (completeGraph (Fin 2)) 1 1 M i t (some s) =
        gossipQualityProbZeroStep (completeGraph (Fin 2)) 1 M i (t : ℝ) (some s)) := by
  intro hall
  obtain ⟨t, _, hne⟩ := thm_general_false_finiteRate_misinfoChain_zeroStep
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  exact hne (hall _ 0 t 0)

end K2TaylorAndRefutations

end Papers.arxiv_2501_13086
