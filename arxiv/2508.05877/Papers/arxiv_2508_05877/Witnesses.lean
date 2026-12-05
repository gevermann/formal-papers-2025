module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_05877.DLShaped
public import Papers.arxiv_2508_05877.Examples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Joint Intended-Domain Non-Vacuity Witnesses for DL-Shaped Optimality and DTD Superadditivity

Concrete intended-domain witness theorems verifying joint satisfiability of the hypotheses of the
DL-shaped master reformulation, E-cuts, active edge-set selection, callback vehicle bound, and
Poisson DTD superadditivity on non-degenerate VRPSD instances:
- `Papers.arxiv_2508_05877.lbWitness_dlMaster_valid_and_optimal`
- `Papers.arxiv_2508_05877.dtdPoissonWitness_superadditive`

## Source correspondence

- `main_v2.tex` (Sections 2.5.2, 3.2, 4.1, 4.2, 5.1, 5.4, and 6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma witness_integrable_natCast_poisson (r : ℝ≥0) :
    Integrable (fun s : ℕ ↦ (s : ℝ)) (poissonMeasure r) := by
  simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)

private lemma lbWitness_isPathPartition :
    IsPathPartition (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) Finset.univ 2 {[0, 2], [1]} := by
  have hp02 : IsFeasiblePath (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) [0, 2] := by
    refine ⟨by simp, by decide, ?_⟩
    have hnodes : pathNodes ([0, 2] : List (Fin 3)) = {0, 2} := by
      classical ext x; fin_cases x <;> simp
    rw [hnodes, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [lbWitnessMuNat]
  have hp1 : IsFeasiblePath (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) [1] :=
    ⟨by simp, by decide, by rw [pathNodes_singleton,
      Finset.sum_singleton]; norm_num [lbWitnessMuNat]⟩
  refine ⟨by simp, fun q hq ↦ by rcases Finset.mem_insert.mp hq with rfl | hq1 <;>
    [exact hp02; exact (Finset.mem_singleton.mp hq1) ▸ hp1], fun p₁ hp₁ p₂ hp₂ hne ↦ ?_,
    fun i ↦ by fin_cases i <;> simp⟩
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
    first | exact absurd rfl hne | (classical simp [pathNodes_cons])

private lemma lbWitness_firstStageCost_pos :
    0 < firstStageCost lbWitnessCost (partitionEdgeFlow {[0, 2], [1]}) := by
  rw [firstStageCost_def]
  have hterm : 0 < lbWitnessCost.cost s(none, some (1 : Fin 3)) *
      partitionEdgeFlow {[0, 2], [1]} s(none, some (1 : Fin 3)) := by
    have hc : lbWitnessCost.cost s(none, some (1 : Fin 3)) = 5 := by
      change |lbWitnessPos none - lbWitnessPos (some 1)| = 5
      rw [lbWitnessPos_none, lbWitnessPos_some_one]; norm_num
    have hnot : s(none, some (1 : Fin 3)) ∉ pathEdges ([0, 2] : List (Fin 3)) := by
      rw [pathEdges_cons_cons, pathEdges_singleton]; simp
    have hf : partitionEdgeFlow {[0, 2], [1]} s(none, some (1 : Fin 3)) = 2 := by
      rw [partitionEdgeFlow_def, Finset.sum_pair (by decide), routeEdgeFlow_singleton]
      simp [routeEdgeFlow_def, hnot]
    rw [hc, hf]; norm_num
  refine lt_of_lt_of_le hterm ?_
  convert Finset.single_le_sum (fun e _ ↦ mul_nonneg (lbWitnessCost.nonneg e) ?_)
    (Finset.mem_union_left _ (mem_depotIncidentEdges_iff.mpr ⟨1, rfl⟩))
  rw [partitionEdgeFlow_def]
  exact Finset.sum_nonneg fun p _ ↦ by
    rw [routeEdgeFlow_def]; cases p with | nil => exact le_rfl | cons _ _ => positivity

/-- Joint intended-domain non-vacuity witness on the 3-customer heterogeneous Poisson OR VRPSD
instance (`Q = 3`, `f = 2`, `bF = 1`, `bP = 1 / 2`, unlimited fleet `M = Finset.Icc 2 3`)
simultaneously instantiating `orRecourse_isSuperadditive`, `dlMaster_valid_of_isSuperadditive`,
`firstStageFeasible_dlMaster_optimal`, `isSuperadditive_of_dlMaster_valid_unlimitedFleet`,
`incrementalTheta_satisfiesECut`, `selectedEdgeSet_cut_active`, and
`callbackVehicleBound_le_minVehicles` with positive first-stage travel cost. -/
theorem lbWitness_dlMaster_valid_and_optimal :
    let μ : Fin 3 → ℝ := fun i ↦ (lbWitnessMuNat i : ℝ)
    let Qfn : List (Fin 3) → ℝ := orRecourse lbWitnessCost 1 (1 / 2) 3 lbWitnessLaw
    let M : Finset ℕ := Finset.Icc 2 3
    let π₀ : Finset (List (Fin 3)) := {[0, 2], [1]}
    let x₀ : Sym2 (Option (Fin 3)) → ℝ := partitionEdgeFlow π₀
    let z₀ : ℕ → ℝ := partitionFleetIndicator 2
    IsSuperadditive μ 2 (3 : ℝ) Qfn ∧
      IsValidDLReformulation μ 2 (3 : ℝ) M Qfn ∅ (fun _ ↦ 1) (fun _ ↦ 0) ∧
      (∃ m ∈ M, ∃ π : Finset (List (Fin 3)),
        z₀ m = 1 ∧ IsPathPartition μ 2 (3 : ℝ) Finset.univ m π ∧
        (∀ e, x₀ e = partitionEdgeFlow π e) ∧
        (∀ θ : Fin 3 → ℝ, DLMasterFeasible μ 2 (3 : ℝ) M Qfn ∅ (fun _ ↦ 1) (fun _ ↦ 0) x₀ z₀ θ →
          ∑ p ∈ π, Qfn p ≤ ∑ i, θ i) ∧
        (∃ θ : Fin 3 → ℝ, DLMasterFeasible μ 2 (3 : ℝ) M Qfn ∅ (fun _ ↦ 1) (fun _ ↦ 0) x₀ z₀ θ ∧
          ∑ i, θ i = ∑ p ∈ π, Qfn p)) ∧
      SatisfiesECut (pathEdges ([0, 2] : List (Fin 3))) (pathNodes ([0, 2] : List (Fin 3)))
        1 (Qfn [0, 2]) x₀ (incrementalTheta π₀ Qfn) ∧
      Qfn [0, 2] * ((∑ e ∈ selectedEdgeSet lbWitnessCost (1 / 2) Finset.univ x₀, x₀ e) -
          ((Finset.univ : Finset (Fin 3)).card : ℝ) + (2 : ℕ) + 1) =
        Qfn [0, 2] * ((∑ e ∈ edgeSetOf (Finset.univ : Finset (Fin 3)), x₀ e) -
          ((Finset.univ : Finset (Fin 3)).card : ℝ) + (2 : ℕ) + 1) ∧
      Nat.ceil ((∑ i ∈ (Finset.univ : Finset (Fin 3)), (lbWitnessMuNat i : ℝ)) /
          ((Nat.floor ((2 : ℝ) * (3 : ℝ) /
            (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)) *
            (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)) ≤
        minVehicles μ 2 (3 : ℝ) Finset.univ ∧
      0 < firstStageCost lbWitnessCost x₀ := by
  intro μ Qfn M π₀ x₀ z₀
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (lbWitnessLaw i) := fun i ↦ by
    rw [lbWitnessLaw_def]; infer_instance
  have hμ_pos : ∀ i : Fin 3, 0 < μ i := fun i ↦ by
    fin_cases i <;> norm_num [μ, lbWitnessMuNat_def]
  have hμ_nn : ∀ i : Fin 3, 0 ≤ μ i := fun i ↦ (hμ_pos i).le
  have hQ_nn : ∀ p, IsFeasiblePath μ 2 (3 : ℝ) p → 0 ≤ Qfn p := fun p _ ↦
    orRecourse_nonneg lbWitnessCost (by norm_num) (by norm_num) 3 lbWitnessLaw p
  have hrev : ∀ p, Qfn p.reverse = Qfn p := fun p ↦
    orRecourse_reverse lbWitnessCost 1 (1 / 2) 3 lbWitnessLaw p
  have hsup : IsSuperadditive μ 2 (3 : ℝ) Qfn :=
    orRecourse_isSuperadditive lbWitnessCost (by norm_num) (by norm_num) (by norm_num : 0 < 3)
      (fun i ↦ by rw [lbWitnessLaw_def]; exact witness_integrable_natCast_poisson _) μ 2
  have hvalid : IsValidDLReformulation μ 2 (3 : ℝ) M Qfn ∅ (fun _ ↦ 1) (fun _ ↦ 0) :=
    dlMaster_valid_of_isSuperadditive hμ_nn M hQ_nn hrev hsup ∅ _ _ (by simp)
  have hM_eq : M = Finset.Icc (Nat.ceil ((∑ i : Fin 3, μ i) / (2 * (3 : ℝ))))
      (Fintype.card (Fin 3)) := by
    have hsum : ∑ i : Fin 3, μ i = 8 := by
      rw [Fin.sum_univ_three]; norm_num [μ, lbWitnessMuNat_def]
    have hceil : Nat.ceil ((8 : ℝ) / (2 * (3 : ℝ))) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hsum, hceil, Fintype.card_fin]
  have hsup_conv : IsSuperadditive μ 2 (3 : ℝ) Qfn :=
    isSuperadditive_of_dlMaster_valid_unlimitedFleet hμ_nn (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [μ, lbWitnessMuNat_def]) (hM_eq ▸ hvalid)
  have hπ₀ : IsPathPartition μ 2 (3 : ℝ) Finset.univ 2 π₀ := lbWitness_isPathPartition
  have hx₀ : IsFirstStageFeasible μ 2 (3 : ℝ) M x₀ z₀ :=
    isFirstStageFeasible_partitionEdgeFlow hμ_nn (by norm_num) (by decide : 2 ∈ M) hπ₀
  have hopt := firstStageFeasible_dlMaster_optimal hμ_pos (by norm_num) hQ_nn hrev hsup
    (by simp : ∀ S ∈ (∅ : Finset (Finset (Fin 3))), IsValidSCutSpec Qfn μ 2 (3 : ℝ) S 1 0) hx₀
  have hp02 : IsFeasiblePath μ 2 (3 : ℝ) [0, 2] := hπ₀.2.1 [0, 2] (by simp [π₀])
  have hspec02 : IsValidECutSpec Qfn μ 2 (3 : ℝ) (pathNodes ([0, 2] : List (Fin 3)))
      (pathEdges ([0, 2] : List (Fin 3))) 1 (Qfn [0, 2]) :=
    (eCut_eq_pCut_of_pathEdges Qfn μ 2 (3 : ℝ) hp02 (hrev [0, 2]).symm (hQ_nn [0, 2] hp02)
      x₀ (incrementalTheta π₀ Qfn)).2.2.1
  have hx₀_nn : ∀ e ∈ edgeSetOf (Finset.univ : Finset (Fin 3)), 0 ≤ x₀ e := fun e _ ↦ by
    dsimp only [x₀]; rw [partitionEdgeFlow_def]
    exact Finset.sum_nonneg fun p _ ↦ by
      rw [routeEdgeFlow_def]; cases p with | nil => exact le_rfl | cons _ _ => positivity
  have hgcd : 0 < (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat := by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by
      ext x; fin_cases x <;> simp
    rw [huniv, Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton]
    simp only [lbWitnessMuNat_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    decide
  exact ⟨hsup, hvalid, hopt, incrementalTheta_satisfiesECut hμ_nn hQ_nn hsup_conv hπ₀ hspec02,
    selectedEdgeSet_cut_active lbWitnessCost (1 / 2) hx₀_nn 2 _,
    callbackVehicleBound_le_minVehicles_nat hgcd
      (fun i _ ↦ by fin_cases i <;> norm_num [lbWitnessMuNat_def]),
    lbWitness_firstStageCost_pos⟩

/-- Joint intended-domain non-vacuity witness on the 3-customer Poisson DTD VRPSD instance
(`orNonMonoCost`, `orNonMonoRate`, `orNonMonoLaw`, `Q = 20`, `f = 1`, `bF = 0`) simultaneously
instantiating `isParadaMonotone_of_poisson_nat`, `dtdRecourse_isSuperadditive`,
`dtdRecourse_le_of_sublist`, and `dtdNoPreventiveBellman_eq_dtdOrientedRecourse`. -/
theorem dtdPoissonWitness_superadditive :
    let μ : Fin 3 → ℝ := fun i ↦ (orNonMonoRate i : ℝ)
    let P : Measure (Fin 3 → ℕ) := Measure.pi orNonMonoLaw
    let ξ : Fin 3 → (Fin 3 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    let Qfn : List (Fin 3) → ℝ := dtdRecourse orNonMonoCost 0 (20 : ℝ) P ξ
    IsParadaMonotone μ 1 (20 : ℝ) P ξ ∧
      IsSuperadditive μ 1 (20 : ℝ) Qfn ∧
      Qfn [0, 1] + Qfn [2] ≤ Qfn ([0, 1] ++ [2]) ∧
      Qfn [0, 2] ≤ Qfn [0, 1, 2] ∧
      dtdNoPreventiveBellman orNonMonoCost 0 20 orNonMonoLaw [0, 1, 2] 20 =
        dtdOrientedRecourse orNonMonoCost 0 (20 : ℝ) P ξ [0, 1, 2] := by
  intro μ P ξ Qfn
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (orNonMonoLaw i) := fun i ↦ by
    rw [orNonMonoLaw_def]; infer_instance
  have hindep : iIndepFun (fun i (ω : Fin 3 → ℕ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℕ ↦ ω i) (orNonMonoLaw i) P :=
    fun i ↦ (measurePreserving_eval orNonMonoLaw i).hasLaw
  have hInt : ∀ i : Fin 3, Integrable (fun ω : Fin 3 → ℕ ↦ (ω i : ℝ)) P := fun i ↦
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (hlaw i).aemeasurable).mp (by
      rw [(hlaw i).map_eq, orNonMonoLaw_def]; exact witness_integrable_natCast_poisson _)
  have hmono : IsParadaMonotone μ 1 (20 : ℝ) P ξ :=
    isParadaMonotone_of_poisson_nat hindep hlaw (by norm_num : 0 < 20) le_rfl
  have hsup : IsSuperadditive μ 1 (20 : ℝ) Qfn :=
    dtdRecourse_isSuperadditive (c := orNonMonoCost) le_rfl (by norm_num)
      (fun _ _ ↦ Nat.cast_nonneg _) (fun i ↦ Measurable.of_discrete.comp_aemeasurable
        (hlaw i).aemeasurable) hInt hmono
  have hp01 : IsFeasiblePath μ 1 (20 : ℝ) [0, 1] := by
    refine ⟨by simp, by decide, ?_⟩
    have hnodes : pathNodes ([0, 1] : List (Fin 3)) = {0, 1} := by
      classical ext x; fin_cases x <;> simp
    rw [hnodes, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [μ, orNonMonoRate_def]
  have hp2 : IsFeasiblePath μ 1 (20 : ℝ) [2] :=
    ⟨by simp, by decide, by rw [pathNodes_singleton, Finset.sum_singleton]; norm_num [μ,
      orNonMonoRate_def]⟩
  have hsub : Qfn [0, 2] ≤ Qfn [0, 1, 2] :=
    dtdRecourse_le_of_sublist (c := orNonMonoCost) le_rfl (by norm_num)
      (fun _ _ ↦ Nat.cast_nonneg _) (fun i ↦ Measurable.of_discrete.comp_aemeasurable
        (hlaw i).aemeasurable) hInt hmono (by decide) orNonMono_isFeasiblePath.2.2 (by decide)
  exact ⟨hmono, hsup, hsup [0, 1] [2] hp01 hp2 orNonMono_isFeasiblePath, hsub,
    dtdNoPreventiveBellman_eq_dtdOrientedRecourse (by norm_num) hindep hlaw hInt (by decide)⟩

end Papers.arxiv_2508_05877
