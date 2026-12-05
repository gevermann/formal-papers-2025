module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_04546.Game
public import Papers.arxiv_2505_04546.PathLaw

/-!
# Markov Shift Laws and Risk-Sensitive Average Criterion

This module re-exports `Game` and `PathLaw`, proves the Markov one-step shift identities and
stationary transition matrix power formula under `pathLaw`, and defines the risk-sensitive average
cost criterion, upper/lower values, game value, approximate saddle points, and the zero-span
constant-cost saddle theorem.

## Main declarations

* `Papers.arxiv_2505_04546.pathLaw_inter_shiftTrajectory_preimage_eq`,
  `Papers.arxiv_2505_04546.pathLaw_real_inter_shiftTrajectory_preimage_eq`,
  `Papers.arxiv_2505_04546.pathLaw_real_shiftTrajectory_preimage_eq`,
  `Papers.arxiv_2505_04546.map_shiftTrajectory_pathLaw_markov`,
  `Papers.arxiv_2505_04546.stateAt_prob_eq_stationaryTransMatrix_pow`: Markov one-step shift
  laws and stationary $n$-step transition probability formula.
* `Papers.arxiv_2505_04546.expCumCostExpectation`,
  `Papers.arxiv_2505_04546.riskSensitiveStageRatio`,
  `Papers.arxiv_2505_04546.riskSensitiveAvgCost`, `Papers.arxiv_2505_04546.upperValue`,
  `Papers.arxiv_2505_04546.lowerValue`, `Papers.arxiv_2505_04546.HasGameValue`,
  `Papers.arxiv_2505_04546.gameValue`, `Papers.arxiv_2505_04546.IsEpsOptimal1`,
  `Papers.arxiv_2505_04546.IsEpsOptimal2`, `Papers.arxiv_2505_04546.IsEpsSaddlePoint`,
  `Papers.arxiv_2505_04546.IsSaddlePoint`, `Papers.arxiv_2505_04546.IsEpsValueApprox`:
  risk-sensitive average cost criterion, value functions, $\varepsilon$-saddle points, and
  $\varepsilon$-approximations of the value.
* `Papers.arxiv_2505_04546.hasGameValue_and_isSaddlePoint_of_saddleBounds`,
  `Papers.arxiv_2505_04546.hasGameValue_of_costSpan_eq_zero`,
  `Papers.arxiv_2505_04546.isSaddlePoint_of_costSpan_eq_zero`: saddle verification and the
  constant-cost saddle point theorem.

## Source correspondence

* Equation `\label{d-rs}` and value functions (Section 2): `expCumCostExpectation`,
  `riskSensitiveStageRatio`, `riskSensitiveAvgCost`, `upperValue`, `lowerValue`, `HasGameValue`,
  `gameValue`.
* Definition `\label{defn-saddle}` (Section 2): `IsEpsOptimal1`, `IsEpsOptimal2`,
  `IsEpsSaddlePoint`, `IsSaddlePoint`, `IsEpsValueApprox`.
* Constant-cost saddle property (Section 4): `hasGameValue_of_costSpan_eq_zero`,
  `isSaddlePoint_of_costSpan_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Markov one-step shift law and stationary transition matrix powers -/

section MarkovShift

variable {E A B : Type*} [Fintype E] [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

lemma stateAt_one_prob_markov (G : RiskSensitiveGame E A B) (i i₁ : E)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) :
    (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real {ω | stateAt 1 ω = i₁} =
      markovStepZeroProb G φ ψ i i₁ := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  have h1 :
      ∫ ω, (if stateAt 1 ω = i₁ then (1 : ℝ) else 0) ∂(pathLaw G i φ.toPolicy1 ψ.toPolicy2) =
        (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real {ω | stateAt 1 ω = i₁} := by
    have h_ind : (fun ω : Trajectory E A B ↦ if stateAt 1 ω = i₁ then (1 : ℝ) else 0) =
        (stateAt 1 ⁻¹' {i₁}).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [h_ind, integral_indicator_const _ (measurable_stateAt 1 (measurableSet_singleton i₁)),
      smul_eq_mul, mul_one]
    rfl
  rw [← h1]
  have hlhs :=
    integral_historyAt_mul_step_eq G i φ.toPolicy1 ψ.toPolicy2 0 (fun _ ↦ (1 : ℝ))
      (fun _ _ _ j ↦ if j = i₁ then (1 : ℝ) else 0)
  simp only [one_mul] at hlhs
  let F₀ : History E A B 0 → ℝ := fun h ↦
    ∑ a ∈ G.admA h.2, ∑ b ∈ G.admB h.2, ∑ j : E,
      (if j = i₁ then (1 : ℝ) else 0) * G.transProb h.2 a b j *
        φ.toPolicy1.kernel 0 h a * ψ.toPolicy2.kernel 0 h b
  have hrhs_eq :
      ∫ ω, (if stateAt 1 ω = i₁ then (1 : ℝ) else 0) ∂(pathLaw G i φ.toPolicy1 ψ.toPolicy2) =
        ∫ ω, F₀ (historyAt 0 ω) ∂(pathLaw G i φ.toPolicy1 ψ.toPolicy2) := hlhs
  rw [hrhs_eq, integral_historyAt_eq_sum]
  rw [Finset.sum_eq_single (historyZeroEquiv.symm i)]
  · rw [historyProb_zero]
    simp only [F₀, historyZeroEquiv_symm_snd, ↓reduceIte, one_mul, MarkovPolicy1.toPolicy1_kernel,
      MarkovPolicy2.toPolicy2_kernel, markovStepZeroProb_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, one_mul]; ring
    · intro j _ hj; simp [hj]
    · intro hi₁; exact (hi₁ (Finset.mem_univ i₁)).elim
  · intro h₀ _ hh₀
    rw [historyProb_zero]
    have hne : h₀.2 ≠ i := fun heq ↦
      hh₀ ((historyZeroEquiv_symm_snd_eq h₀).symm.trans (by rw [heq]))
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Markov one-step joint shift identity** at the measure level: pushing `(stateAt 1,
shiftTrajectory)` forward under `pathLaw G i φ.toPolicy1 ψ.toPolicy2` equals the weighted sum over
stage-`1` states `i₁` of `markovStepZeroProb G φ ψ i i₁` times the shifted trajectory law from `i₁`
under `(φ.tail, ψ.tail)`. -/
theorem pathLaw_inter_shiftTrajectory_preimage_eq (G : RiskSensitiveGame E A B) (i i₁ : E)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) {S : Set (Trajectory E A B)}
    (hS : MeasurableSet S) :
    pathLaw G i φ.toPolicy1 ψ.toPolicy2 ({ω | stateAt 1 ω = i₁} ∩ shiftTrajectory ⁻¹' S) =
      ENNReal.ofReal (markovStepZeroProb G φ ψ i i₁) *
        pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 S := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let μ₁ : Measure (Trajectory E A B) :=
    ((pathLaw G i φ.toPolicy1 ψ.toPolicy2).restrict {ω | stateAt 1 ω = i₁}).map shiftTrajectory
  let μ₂ : Measure (Trajectory E A B) :=
    ENNReal.ofReal (markovStepZeroProb G φ ψ i i₁) •
      pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2
  have h1 : pathLaw G i φ.toPolicy1 ψ.toPolicy2 ({ω | stateAt 1 ω = i₁} ∩ shiftTrajectory ⁻¹' S) =
      μ₁ S := by
    rw [Measure.map_apply measurable_shiftTrajectory hS,
      Measure.restrict_apply (measurable_shiftTrajectory hS), Set.inter_comm]
  rw [h1]
  suffices h_eq : μ₁ = μ₂ by rw [h_eq, smul_apply, smul_eq_mul]
  have h_univ : μ₁ Set.univ = μ₂ Set.univ := by
    rw [Measure.map_apply measurable_shiftTrajectory MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hm := stateAt_one_prob_markov G i i₁ φ ψ
    rw [measureReal_def] at hm
    rw [← hm, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ E × A × B)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) h_univ
  rw [measurableCylinders_nat] at hC
  simp only [Set.mem_iUnion, exists_prop, Set.mem_singleton_iff] at hC
  rcases hC with ⟨n, T, hT, rfl⟩
  have hcyl : cylinder (Iic n) T =
      frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ⁻¹' T := rfl
  rw [hcyl, ← Measure.map_apply (measurable_frestrictLe n) hT,
    ← Measure.map_apply (measurable_frestrictLe n) hT,
    measure_set_eq_sum_singletons, measure_set_eq_sum_singletons]
  have hsmul_map :
      μ₂.map (frestrictLe n) =
        ENNReal.ofReal (markovStepZeroProb G φ ψ i i₁) •
          (pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2).map (frestrictLe n) := by
    ext U hU
    rw [Measure.map_apply (measurable_frestrictLe n) hU, smul_apply, smul_apply,
      Measure.map_apply (measurable_frestrictLe n) hU]
  rw [hsmul_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ T
  · simp only [Set.indicator_of_mem hx, smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton x),
      Measure.map_apply measurable_shiftTrajectory
        (measurable_frestrictLe n (measurableSet_singleton x)),
      Measure.restrict_apply (measurable_shiftTrajectory
        (measurable_frestrictLe n (measurableSet_singleton x))),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton x)]
    let h_x : History E A B n :=
      (fun k : Fin n ↦ x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩,
        (x ⟨n, mem_Iic.mpr le_rfl⟩).1)
    let a_x : A := (x ⟨n, mem_Iic.mpr le_rfl⟩).2.1
    let b_x : B := (x ⟨n, mem_Iic.mpr le_rfl⟩).2.2
    have hx_eq : x = historyActionToPrefix h_x a_x b_x := prefix_eta x
    have hpre_rhs :
        frestrictLe (π := fun _ : ℕ ↦ E × A × B) n ⁻¹' {x} =
          {ω | historyAt n ω = h_x ∧ action1At n ω = a_x ∧ action2At n ω = b_x} := by
      rw [hx_eq]; ext ω; exact historyAt_and_actions_iff_frestrictLe.symm
    rw [hpre_rhs, pathLaw_history_action_eq_ofReal]
    classical
    have hpre_lhs :
        (shiftTrajectory ⁻¹'
            {ω | historyAt n ω = h_x ∧ action1At n ω = a_x ∧ action2At n ω = b_x}) ∩
          {ω | stateAt 1 ω = i₁} =
        ⋃ p : E × A × B,
          {ω | historyAt (n + 1) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
            action1At (n + 1) ω = a_x ∧ action2At (n + 1) ω = b_x ∧
            stateAt 1 ω = i₁} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        action1At_shiftTrajectory, action2At_shiftTrajectory, historyAt_shiftTrajectory]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hh, ha, hb⟩, hs1⟩
        exact ⟨(stateAt 0 ω, action1At 0 ω, action2At 0 ω), by rw [hh], ha, hb, hs1⟩
      · rintro ⟨⟨i₀, a₀, b₀⟩, hh, ha, hb, hs1⟩
        refine ⟨⟨Prod.ext (funext fun k ↦ ?_) ?_, ha, hb⟩, hs1⟩
        · simpa using congrFun (congrArg Prod.fst hh) k.succ
        · simpa using congrArg Prod.snd hh
    rw [hpre_lhs, measure_iUnion]
    · rw [tsum_fintype]
      have hterm : ∀ p : E × A × B,
          pathLaw G i φ.toPolicy1 ψ.toPolicy2
            {ω | historyAt (n + 1) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
              action1At (n + 1) ω = a_x ∧ action2At (n + 1) ω = b_x ∧
              stateAt 1 ω = i₁} =
          ENNReal.ofReal
            ((if p.1 = i then 1 else 0) * φ.kernel 0 p.1 p.2.1 * ψ.kernel 0 p.1 p.2.2 *
              extTransProb G p.1 p.2.1 p.2.2 i₁ *
              (historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_x *
                φ.tail.kernel n h_x.2 a_x * ψ.tail.kernel n h_x.2 b_x)) := fun p ↦ by
        rcases n with _ | m
        · have hs_iff : ∀ ω : Trajectory E A B,
              (historyAt 1 ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At 1 ω = a_x ∧ action2At 1 ω = b_x ∧ stateAt 1 ω = i₁) ↔
              (h_x.2 = i₁ ∧ historyAt 1 ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At 1 ω = a_x ∧ action2At 1 ω = b_x) := fun ω ↦
            ⟨fun ⟨hh, ha, hb, hs1⟩ ↦
              ⟨(by simpa using congrArg Prod.snd hh : stateAt 1 ω = h_x.2).symm.trans hs1,
                hh, ha, hb⟩,
             fun ⟨h2, hh, ha, hb⟩ ↦
              ⟨hh, ha, hb, (by simpa using congrArg Prod.snd hh : stateAt 1 ω = h_x.2).trans h2⟩⟩
          simp_rw [hs_iff]
          by_cases hh2 : h_x.2 = i₁
          · simp only [hh2, true_and]
            rw [pathLaw_history_action_eq_ofReal, historyRealWeight_prependHistory_markov]
            rw [Finset.sum_eq_single i₁
              (fun j _ hj ↦ by
                have hwt : historyRealWeight G j φ.tail.toPolicy1 ψ.tail.toPolicy2 0 h_x = 0 := by
                  simp [historyRealWeight_zero, hh2, hj.symm]
                rw [hwt, mul_zero])
              (fun hm ↦ (hm (Finset.mem_univ i₁)).elim)]
            simp only [historyRealWeight_zero, hh2, ↓reduceIte, MarkovPolicy1.toPolicy1_kernel,
              MarkovPolicy2.toPolicy2_kernel, prependHistory_snd, MarkovPolicy1.tail_kernel,
              MarkovPolicy2.tail_kernel]
            ring_nf
          · simp [hh2, historyRealWeight_zero]
        · have hs_iff : ∀ ω : Trajectory E A B,
              (historyAt (m + 2) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At (m + 2) ω = a_x ∧ action2At (m + 2) ω = b_x ∧ stateAt 1 ω = i₁) ↔
              ((h_x.1 0).1 = i₁ ∧ historyAt (m + 2) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At (m + 2) ω = a_x ∧ action2At (m + 2) ω = b_x) := fun ω ↦ by
            refine ⟨fun ⟨hh, ha, hb, hs1⟩ ↦ ?_, fun ⟨h1_eq, hh, ha, hb⟩ ↦ ?_⟩
            · have h1_eq := congrFun (congrArg Prod.fst hh) (0 : Fin (m + 1)).succ
              simp only [historyAt_fst_apply, Fin.val_succ, prependHistory_fst_succ] at h1_eq
              exact ⟨(congrArg Prod.fst h1_eq).symm.trans hs1, hh, ha, hb⟩
            · have hs1 := congrFun (congrArg Prod.fst hh) (0 : Fin (m + 1)).succ
              simp only [historyAt_fst_apply, Fin.val_succ, prependHistory_fst_succ] at hs1
              exact ⟨hh, ha, hb, (congrArg Prod.fst hs1).trans h1_eq⟩
          simp_rw [hs_iff]
          by_cases hh1 : (h_x.1 0).1 = i₁
          · simp only [hh1, true_and]
            rw [pathLaw_history_action_eq_ofReal, historyRealWeight_prependHistory_markov]
            have hsum_eq :
                ∑ j : E, extTransProb G p.1 p.2.1 p.2.2 j *
                    historyRealWeight G j φ.tail.toPolicy1 ψ.tail.toPolicy2 (m + 1) h_x =
                  extTransProb G p.1 p.2.1 p.2.2 i₁ *
                    historyRealWeight G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 (m + 1) h_x :=
              Finset.sum_eq_single i₁ (fun j _ hj ↦ by
                rw [historyRealWeight_succ_eq_zero_of_first_ne G j _ _ m h_x
                  (by rw [hh1]; exact hj.symm), mul_zero])
                (fun hm ↦ (hm (Finset.mem_univ i₁)).elim)
            rw [hsum_eq]
            simp only [MarkovPolicy1.toPolicy1_kernel, MarkovPolicy2.toPolicy2_kernel,
              prependHistory_snd, MarkovPolicy1.tail_kernel, MarkovPolicy2.tail_kernel]
            ring_nf
          · simp only [hh1, false_and, Set.ofPred_false, measure_empty]
            rw [historyRealWeight_succ_eq_zero_of_first_ne G i₁ _ _ m h_x hh1]
            simp
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [← ENNReal.ofReal_mul (markovStepZeroProb_nonneg G φ ψ i i₁)]
        congr 1
        simp_rw [← Finset.sum_mul]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
          rw [Fintype.sum_prod_type, markovStepZeroProb_apply]
          rw [← Finset.sum_subset (Finset.subset_univ (G.admA i))]
          · refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [← Finset.sum_subset (Finset.subset_univ (G.admB i))]
            · exact Finset.sum_congr rfl fun b hb ↦ by rw [extTransProb_eq_of_mem G ha hb]
            · intro b _ hb; simp [(ψ.isProbDistOn 0 i).eq_zero_of_notMem hb]
          · intro a _ ha; simp [(φ.isProbDistOn 0 i).eq_zero_of_notMem ha]
        · intro i₀ _ hi₀; simp [hi₀]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      · intro p _
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_
          ((φ.isProbDistOn 0 p.1).nonneg p.2.1)) ((ψ.isProbDistOn 0 p.1).nonneg p.2.2))
          (extTransProb_nonneg G _ _ _ _)) (mul_nonneg (mul_nonneg
          (historyRealWeight_nonneg G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 n h_x)
          ((φ.tail.isProbDistOn n h_x.2).nonneg a_x))
          ((ψ.tail.isProbDistOn n h_x.2).nonneg b_x))
        split_ifs <;> norm_num
    · intro p q hpq
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨hhp, _, _, _⟩ ⟨hhq, _, _, _⟩
      exact hpq (by simpa using congrFun (congrArg Prod.fst (hhp.symm.trans hhq)) 0)
    · intro p
      have hset :
          {ω : Trajectory E A B |
              historyAt (n + 1) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At (n + 1) ω = a_x ∧ action2At (n + 1) ω = b_x ∧
                stateAt 1 ω = i₁} =
            {ω | historyAt (n + 1) ω = prependHistory p.1 p.2.1 p.2.2 h_x ∧
                action1At (n + 1) ω = a_x ∧ action2At (n + 1) ω = b_x} ∩
              {ω | stateAt 1 ω = i₁} := by
        ext ω; simp [and_assoc]
      rw [hset]
      exact (measurableSet_historyAt_actions_eq (n + 1) _ a_x b_x).inter
        (measurableSet_stateAt_eq 1 i₁)
  · simp [hx]

/-- **Markov one-step conditional shift law** for real probabilities on `{stateAt 1 = i₁} ∩
shiftTrajectory ⁻¹' S`. -/
theorem pathLaw_real_inter_shiftTrajectory_preimage_eq (G : RiskSensitiveGame E A B) (i i₁ : E)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) {S : Set (Trajectory E A B)}
    (hS : MeasurableSet S) :
    (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real ({ω | stateAt 1 ω = i₁} ∩ shiftTrajectory ⁻¹' S) =
      (∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁) *
        (pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2).real S := by
  rw [measureReal_def, pathLaw_inter_shiftTrajectory_preimage_eq G i i₁ φ ψ hS,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (markovStepZeroProb_nonneg G φ ψ i i₁)]
  rfl

/-- **Markov one-step shift law** summed over all stage-`1` states `i₁ : E`. -/
theorem pathLaw_real_shiftTrajectory_preimage_eq (G : RiskSensitiveGame E A B) (i : E)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) {S : Set (Trajectory E A B)}
    (hS : MeasurableSet S) :
    (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real (shiftTrajectory ⁻¹' S) =
      ∑ i₁ : E,
        (∑ a ∈ G.admA i, ∑ b ∈ G.admB i, φ.kernel 0 i a * ψ.kernel 0 i b * G.transProb i a b i₁) *
          (pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2).real S := by
  have hpart : shiftTrajectory ⁻¹' S =
      ⋃ i₁ : E, ({ω | stateAt 1 ω = i₁} ∩ shiftTrajectory ⁻¹' S) := by ext ω; simp
  rw [hpart, measureReal_iUnion_fintype]
  · exact Finset.sum_congr rfl fun i₁ _ ↦
      pathLaw_real_inter_shiftTrajectory_preimage_eq G i i₁ φ ψ hS
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  · exact fun i₁ ↦ (measurableSet_stateAt_eq 1 i₁).inter (measurable_shiftTrajectory hS)

/-- Pushforward of `pathLaw` along `shiftTrajectory` under Markov policies `(φ, ψ)` as a finite
measure combination of shifted `pathLaw` measures. -/
theorem map_shiftTrajectory_pathLaw_markov (G : RiskSensitiveGame E A B) (i : E)
    (φ : MarkovPolicy1 G) (ψ : MarkovPolicy2 G) :
    (pathLaw G i φ.toPolicy1 ψ.toPolicy2).map shiftTrajectory =
      ∑ i₁ : E, ENNReal.ofReal (markovStepZeroProb G φ ψ i i₁) •
        pathLaw G i₁ φ.tail.toPolicy1 ψ.tail.toPolicy2 := by
  ext S hS
  rw [Measure.map_apply measurable_shiftTrajectory hS, sum_apply]
  have hpart : shiftTrajectory ⁻¹' S =
      ⋃ i₁ : E, ({ω | stateAt 1 ω = i₁} ∩ shiftTrajectory ⁻¹' S) := by ext ω; simp
  rw [hpart, measure_iUnion]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact pathLaw_inter_shiftTrajectory_preimage_eq G i i₁ φ ψ hS
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  · exact fun i₁ ↦ (measurableSet_stateAt_eq 1 i₁).inter (measurable_shiftTrajectory hS)

/-- Under stationary policies $(\varphi, \psi)$, the $n$-step state transition probability
$\mathbb{P}_i^{\varphi,\psi}(X_n = j)$ equals the $(i, j)$ entry of the $n$-th matrix power
`(stationaryTransMatrix G φ ψ) ^ n`. -/
theorem stateAt_prob_eq_stationaryTransMatrix_pow [DecidableEq E] (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (n : ℕ) (i j : E) :
    (pathLaw G i φ.toPolicy1 ψ.toPolicy2).real {ω | stateAt n ω = j} =
      ((stationaryTransMatrix G φ ψ) ^ n) i j := by
  induction n generalizing i with
  | zero =>
    rw [stateAt_zero_prob, pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  | succ n ih =>
    have hpre : {ω : Trajectory E A B | stateAt (n + 1) ω = j} =
        shiftTrajectory ⁻¹' {ω | stateAt n ω = j} := rfl
    rw [hpre, StationaryPolicy1.toPolicy1_def, StationaryPolicy2.toPolicy2_def,
      pathLaw_real_shiftTrajectory_preimage_eq G i φ.toMarkovPolicy1 ψ.toMarkovPolicy2
        (measurableSet_stateAt_eq n j),
      pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp only [StationaryPolicy1.tail_toMarkovPolicy1, StationaryPolicy2.tail_toMarkovPolicy2]
    exact congrArg _ (ih i₁)

end MarkovShift

/-! ### Risk-sensitive average cost, game value, and approximate saddle points -/

section RiskSensitiveCriterion

variable {E A B : Type*} [Fintype E] [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

lemma integrable_exp_theta_mul_cumCost {μ : Measure (Trajectory E A B)}
    [IsFiniteMeasure μ] (G : RiskSensitiveGame E A B) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (G.theta * cumCost G n ω)) μ := by
  let F : (Π _k : Iic n, E × A × B) → ℝ := fun x ↦
    Real.exp (G.theta * ∑ k : Fin n,
      G.cost (x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩).1
        (x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩).2.1
        (x ⟨k.1, mem_Iic.mpr (Nat.le_of_lt k.2)⟩).2.2)
  have hEq : (fun ω : Trajectory E A B ↦ Real.exp (G.theta * cumCost G n ω)) =
      fun ω ↦ F (frestrictLe n ω) := by
    funext ω; simp only [F, cumCost_def, ← Fin.sum_univ_eq_sum_range]; rfl
  rw [hEq]
  exact integrable_comp_frestrictLe n F

/-- Expected exponential cumulative $n$-stage cost
$\mathbb{E}_i^{\pi,\sigma}[\exp(\theta \sum_{k=0}^{n-1} c(X_k, A_k, B_k))]$. -/
noncomputable def expCumCostExpectation (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) : ℝ :=
  ∫ ω, Real.exp (G.theta * cumCost G n ω) ∂(pathLaw G i π σ)

lemma expCumCostExpectation_def (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    expCumCostExpectation G i π σ n =
      ∫ ω, Real.exp (G.theta * cumCost G n ω) ∂(pathLaw G i π σ) := rfl

@[simp]
lemma expCumCostExpectation_zero (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : expCumCostExpectation G i π σ 0 = 1 := by
  simp [expCumCostExpectation]

lemma ae_cumCost_bounds [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    ∀ᵐ ω ∂(pathLaw G i π σ),
      (n : ℝ) * minCost G ≤ cumCost G n ω ∧ cumCost G n ω ≤ (n : ℝ) * maxCost G := by
  filter_upwards [ae_admissible_pathLaw G i π σ] with ω hω
  refine ⟨?_, ?_⟩
  · calc
      (n : ℝ) * minCost G = ∑ _k ∈ Finset.range n, minCost G := by simp
      _ ≤ ∑ k ∈ Finset.range n, G.cost (stateAt k ω) (action1At k ω) (action2At k ω) :=
        Finset.sum_le_sum fun k _ ↦ minCost_le_cost G (hω.2 k).1 (hω.2 k).2.1
  · calc
      cumCost G n ω
        = ∑ k ∈ Finset.range n, G.cost (stateAt k ω) (action1At k ω) (action2At k ω) := rfl
      _ ≤ ∑ _k ∈ Finset.range n, maxCost G :=
        Finset.sum_le_sum fun k _ ↦ cost_le_maxCost G (hω.2 k).1 (hω.2 k).2.1
      _ = (n : ℝ) * maxCost G := by simp

lemma exp_minCost_le_expCumCostExpectation [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    Real.exp (G.theta * (n : ℝ) * minCost G) ≤ expCumCostExpectation G i π σ n := by
  have hconst : Real.exp (G.theta * (n : ℝ) * minCost G) =
      ∫ _ω, Real.exp (G.theta * (n : ℝ) * minCost G) ∂(pathLaw G i π σ) := by simp
  rw [hconst, expCumCostExpectation]
  refine integral_mono_ae (integrable_const _) (integrable_exp_theta_mul_cumCost G n) ?_
  filter_upwards [ae_cumCost_bounds G i π σ n] with ω hω
  exact Real.exp_le_exp.mpr (by nlinarith [G.theta_pos, hω.1])

lemma expCumCostExpectation_le_exp_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    expCumCostExpectation G i π σ n ≤ Real.exp (G.theta * (n : ℝ) * maxCost G) := by
  have hconst : Real.exp (G.theta * (n : ℝ) * maxCost G) =
      ∫ _ω, Real.exp (G.theta * (n : ℝ) * maxCost G) ∂(pathLaw G i π σ) := by simp
  rw [hconst, expCumCostExpectation]
  refine integral_mono_ae (integrable_exp_theta_mul_cumCost G n) (integrable_const _) ?_
  filter_upwards [ae_cumCost_bounds G i π σ n] with ω hω
  exact Real.exp_le_exp.mpr (by nlinarith [G.theta_pos, hω.2])

lemma expCumCostExpectation_pos (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    0 < expCumCostExpectation G i π σ n := by
  have : Nonempty E := ⟨i⟩
  exact (Real.exp_pos _).trans_le (exp_minCost_le_expCumCostExpectation G i π σ n)

/-- Stage-$n$ normalized logarithmic expectation
$\frac{1}{\theta n} \ln \mathbb{E}_i^{\pi,\sigma}[e^{\theta \sum_{k=0}^{n-1} c(X_k, A_k, B_k)}]$. -/
noncomputable def riskSensitiveStageRatio (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) : ℝ :=
  (1 / (G.theta * (n : ℝ))) * Real.log (expCumCostExpectation G i π σ n)

lemma riskSensitiveStageRatio_def (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    riskSensitiveStageRatio G i π σ n =
      (1 / (G.theta * (n : ℝ))) * Real.log (expCumCostExpectation G i π σ n) := rfl

/-- Risk-sensitive average cost $J(i, \pi, \sigma)$ for Player 1 starting from state $i$ under
policies $(\pi, \sigma)$. -/
noncomputable def riskSensitiveAvgCost (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) : ℝ :=
  Filter.limsup (riskSensitiveStageRatio G i π σ) Filter.atTop

lemma riskSensitiveAvgCost_def (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    riskSensitiveAvgCost G i π σ =
      Filter.limsup (riskSensitiveStageRatio G i π σ) Filter.atTop := rfl

lemma minCost_le_riskSensitiveStageRatio [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {n : ℕ} (hn : 1 ≤ n) :
    minCost G ≤ riskSensitiveStageRatio G i π σ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htn_pos : 0 < G.theta * (n : ℝ) := mul_pos G.theta_pos hn_pos
  have hlog : G.theta * (n : ℝ) * minCost G ≤ Real.log (expCumCostExpectation G i π σ n) := by
    rw [← Real.log_exp (G.theta * (n : ℝ) * minCost G)]
    exact Real.log_le_log (Real.exp_pos _) (exp_minCost_le_expCumCostExpectation G i π σ n)
  rw [riskSensitiveStageRatio, one_div]
  calc
    minCost G = (G.theta * (n : ℝ))⁻¹ * (G.theta * (n : ℝ) * minCost G) := by
      rw [inv_mul_cancel_left₀ htn_pos.ne']
    _ ≤ (G.theta * (n : ℝ))⁻¹ * Real.log (expCumCostExpectation G i π σ n) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr htn_pos.le)

lemma riskSensitiveStageRatio_le_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {n : ℕ} (hn : 1 ≤ n) :
    riskSensitiveStageRatio G i π σ n ≤ maxCost G := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htn_pos : 0 < G.theta * (n : ℝ) := mul_pos G.theta_pos hn_pos
  have hlog : Real.log (expCumCostExpectation G i π σ n) ≤ G.theta * (n : ℝ) * maxCost G := by
    rw [← Real.log_exp (G.theta * (n : ℝ) * maxCost G)]
    exact Real.log_le_log (expCumCostExpectation_pos G i π σ n)
      (expCumCostExpectation_le_exp_maxCost G i π σ n)
  rw [riskSensitiveStageRatio, one_div]
  calc
    (G.theta * (n : ℝ))⁻¹ * Real.log (expCumCostExpectation G i π σ n)
      ≤ (G.theta * (n : ℝ))⁻¹ * (G.theta * (n : ℝ) * maxCost G) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr htn_pos.le)
    _ = maxCost G := inv_mul_cancel_left₀ htn_pos.ne' _

lemma isBoundedUnder_le_riskSensitiveStageRatio (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (riskSensitiveStageRatio G i π σ) := by
  have : Nonempty E := ⟨i⟩
  exact ⟨maxCost G, eventually_atTop.mpr ⟨1, fun _ hn ↦
    riskSensitiveStageRatio_le_maxCost G i π σ hn⟩⟩

lemma isBoundedUnder_ge_riskSensitiveStageRatio (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsBoundedUnder (· ≥ ·) Filter.atTop (riskSensitiveStageRatio G i π σ) := by
  have : Nonempty E := ⟨i⟩
  exact ⟨minCost G, eventually_atTop.mpr ⟨1, fun _ hn ↦
    minCost_le_riskSensitiveStageRatio G i π σ hn⟩⟩

lemma isCoboundedUnder_le_riskSensitiveStageRatio (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (riskSensitiveStageRatio G i π σ) :=
  (isBoundedUnder_ge_riskSensitiveStageRatio G i π σ).isCobounded_flip

/-- Every risk-sensitive average cost lies above `minCost G`. -/
theorem minCost_le_riskSensitiveAvgCost [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    minCost G ≤ riskSensitiveAvgCost G i π σ := by
  refine le_limsup_of_frequently_le ?_ (isBoundedUnder_le_riskSensitiveStageRatio G i π σ)
  exact (eventually_atTop.mpr
    ⟨1, fun _ hn ↦ minCost_le_riskSensitiveStageRatio G i π σ hn⟩).frequently

/-- Every risk-sensitive average cost lies below `maxCost G`. -/
theorem riskSensitiveAvgCost_le_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    riskSensitiveAvgCost G i π σ ≤ maxCost G :=
  limsup_le_of_le (isCoboundedUnder_le_riskSensitiveStageRatio G i π σ)
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ riskSensitiveStageRatio_le_maxCost G i π σ hn⟩)

/-- Exponential upper bound transfer: if `expCumCostExpectation G i π σ n ≤ C * exp(n * θ * β)`
eventually for some `C > 0`, then `riskSensitiveAvgCost G i π σ ≤ β`. -/
theorem riskSensitiveAvgCost_le_of_eventually_le (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {β C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop,
      expCumCostExpectation G i π σ n ≤ C * Real.exp ((n : ℝ) * G.theta * β)) :
    riskSensitiveAvgCost G i π σ ≤ β := by
  let u : ℕ → ℝ := fun n ↦ (1 / (G.theta * (n : ℝ))) * Real.log C + β
  have htend : Tendsto u Filter.atTop (𝓝 β) := by
    have hinv : Tendsto (fun n : ℕ ↦ (G.theta * (n : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
      simp_rw [mul_inv_rev]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const G.theta⁻¹
    simpa [u, one_div] using (hinv.mul_const (Real.log C)).add_const β
  have hev : ∀ᶠ n : ℕ in Filter.atTop, riskSensitiveStageRatio G i π σ n ≤ u n := by
    filter_upwards [eventually_ge_atTop 1, hbound] with n hn hb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htn_pos : 0 < G.theta * (n : ℝ) := mul_pos G.theta_pos hn_pos
    have hlog : Real.log (expCumCostExpectation G i π σ n) ≤
        Real.log C + (n : ℝ) * G.theta * β := by
      calc
        Real.log (expCumCostExpectation G i π σ n)
          ≤ Real.log (C * Real.exp ((n : ℝ) * G.theta * β)) :=
            Real.log_le_log (expCumCostExpectation_pos G i π σ n) hb
        _ = Real.log C + (n : ℝ) * G.theta * β := by
            rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    calc
      riskSensitiveStageRatio G i π σ n
        ≤ (1 / (G.theta * (n : ℝ))) * (Real.log C + (n : ℝ) * G.theta * β) :=
          mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr htn_pos.le)
      _ = u n := by
          simp only [u, mul_add]
          congr 1
          have hne1 : G.theta ≠ 0 := G.theta_pos.ne'
          have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hne1, hne2]
  exact (limsup_le_limsup hev (isCoboundedUnder_le_riskSensitiveStageRatio G i π σ)
    htend.isBoundedUnder_le).trans_eq htend.limsup_eq

/-- Exponential lower bound transfer: if `c * exp(n * θ * α) ≤ expCumCostExpectation G i π σ n`
eventually for some `c > 0`, then `α ≤ riskSensitiveAvgCost G i π σ`. -/
theorem le_riskSensitiveAvgCost_of_eventually_ge (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {α c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop,
      c * Real.exp ((n : ℝ) * G.theta * α) ≤ expCumCostExpectation G i π σ n) :
    α ≤ riskSensitiveAvgCost G i π σ := by
  let l : ℕ → ℝ := fun n ↦ (1 / (G.theta * (n : ℝ))) * Real.log c + α
  have htend : Tendsto l Filter.atTop (𝓝 α) := by
    have hinv : Tendsto (fun n : ℕ ↦ (G.theta * (n : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
      simp_rw [mul_inv_rev]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const G.theta⁻¹
    simpa [l, one_div] using (hinv.mul_const (Real.log c)).add_const α
  have hev : ∀ᶠ n : ℕ in Filter.atTop, l n ≤ riskSensitiveStageRatio G i π σ n := by
    filter_upwards [eventually_ge_atTop 1, hbound] with n hn hb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htn_pos : 0 < G.theta * (n : ℝ) := mul_pos G.theta_pos hn_pos
    have hlog : Real.log c + (n : ℝ) * G.theta * α ≤
        Real.log (expCumCostExpectation G i π σ n) := by
      calc
        Real.log c + (n : ℝ) * G.theta * α
          = Real.log (c * Real.exp ((n : ℝ) * G.theta * α)) := by
              rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Real.log (expCumCostExpectation G i π σ n) :=
            Real.log_le_log (mul_pos hc (Real.exp_pos _)) hb
    calc
      l n = (1 / (G.theta * (n : ℝ))) * (Real.log c + (n : ℝ) * G.theta * α) := by
        simp only [l, mul_add]
        congr 1
        have hne1 : G.theta ≠ 0 := G.theta_pos.ne'
        have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hne1, hne2]
      _ ≤ riskSensitiveStageRatio G i π σ n :=
        mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr htn_pos.le)
  exact htend.limsup_eq.symm.trans_le
    (limsup_le_limsup hev htend.isCoboundedUnder_le
      (isBoundedUnder_le_riskSensitiveStageRatio G i π σ))

/-! #### Upper value, lower value, game value, and saddle points -/

/-- Upper value function $\overline{J}(i) = \inf_{\pi \in \Pi_1} \sup_{\sigma \in \Pi_2}
J(i, \pi, \sigma)$. -/
noncomputable def upperValue (G : RiskSensitiveGame E A B) (i : E) : ℝ :=
  ⨅ π : Policy1 G, ⨆ σ : Policy2 G, riskSensitiveAvgCost G i π σ

/-- Lower value function $\underline{J}(i) = \sup_{\sigma \in \Pi_2} \inf_{\pi \in \Pi_1}
J(i, \pi, \sigma)$. -/
noncomputable def lowerValue (G : RiskSensitiveGame E A B) (i : E) : ℝ :=
  ⨆ σ : Policy2 G, ⨅ π : Policy1 G, riskSensitiveAvgCost G i π σ

lemma upperValue_def (G : RiskSensitiveGame E A B) (i : E) :
    upperValue G i = ⨅ π : Policy1 G, ⨆ σ : Policy2 G, riskSensitiveAvgCost G i π σ := rfl

lemma lowerValue_def (G : RiskSensitiveGame E A B) (i : E) :
    lowerValue G i = ⨆ σ : Policy2 G, ⨅ π : Policy1 G, riskSensitiveAvgCost G i π σ := rfl

lemma bddAbove_range_riskSensitiveAvgCost_right (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) :
    BddAbove (Set.range fun σ : Policy2 G ↦ riskSensitiveAvgCost G i π σ) := by
  have : Nonempty E := ⟨i⟩
  exact ⟨maxCost G, by rintro _ ⟨σ, rfl⟩; exact riskSensitiveAvgCost_le_maxCost G i π σ⟩

lemma bddBelow_range_riskSensitiveAvgCost_left (G : RiskSensitiveGame E A B) (i : E)
    (σ : Policy2 G) :
    BddBelow (Set.range fun π : Policy1 G ↦ riskSensitiveAvgCost G i π σ) := by
  have : Nonempty E := ⟨i⟩
  exact ⟨minCost G, by rintro _ ⟨π, rfl⟩; exact minCost_le_riskSensitiveAvgCost G i π σ⟩

lemma bddBelow_range_iSup_riskSensitiveAvgCost (G : RiskSensitiveGame E A B) (i : E) :
    BddBelow (Set.range fun π : Policy1 G ↦ ⨆ σ : Policy2 G, riskSensitiveAvgCost G i π σ) := by
  have : Nonempty E := ⟨i⟩
  refine ⟨minCost G, ?_⟩
  rintro _ ⟨π, rfl⟩
  let σ₀ : Policy2 G := Classical.arbitrary (Policy2 G)
  exact (minCost_le_riskSensitiveAvgCost G i π σ₀).trans
    (le_ciSup (bddAbove_range_riskSensitiveAvgCost_right G i π) σ₀)

lemma bddAbove_range_iInf_riskSensitiveAvgCost (G : RiskSensitiveGame E A B) (i : E) :
    BddAbove (Set.range fun σ : Policy2 G ↦ ⨅ π : Policy1 G, riskSensitiveAvgCost G i π σ) := by
  have : Nonempty E := ⟨i⟩
  refine ⟨maxCost G, ?_⟩
  rintro _ ⟨σ, rfl⟩
  let π₀ : Policy1 G := Classical.arbitrary (Policy1 G)
  exact (ciInf_le (bddBelow_range_riskSensitiveAvgCost_left G i σ) π₀).trans
    (riskSensitiveAvgCost_le_maxCost G i π₀ σ)

/-- Weak minimax inequality $\underline{J}(i) \le \overline{J}(i)$ for every state $i$. -/
theorem lowerValue_le_upperValue (G : RiskSensitiveGame E A B) (i : E) :
    lowerValue G i ≤ upperValue G i :=
  ciSup_le fun σ ↦ le_ciInf fun π ↦
    (ciInf_le (bddBelow_range_riskSensitiveAvgCost_left G i σ) π).trans
      (le_ciSup (bddAbove_range_riskSensitiveAvgCost_right G i π) σ)

theorem minCost_le_lowerValue [Nonempty E] (G : RiskSensitiveGame E A B) (i : E) :
    minCost G ≤ lowerValue G i := by
  let σ₀ : Policy2 G := Classical.arbitrary (Policy2 G)
  exact (le_ciInf fun π ↦ minCost_le_riskSensitiveAvgCost G i π σ₀).trans
    (le_ciSup (bddAbove_range_iInf_riskSensitiveAvgCost G i) σ₀)

theorem upperValue_le_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) (i : E) :
    upperValue G i ≤ maxCost G := by
  let π₀ : Policy1 G := Classical.arbitrary (Policy1 G)
  exact (ciInf_le (bddBelow_range_iSup_riskSensitiveAvgCost G i) π₀).trans
    (ciSup_le fun σ ↦ riskSensitiveAvgCost_le_maxCost G i π₀ σ)

/-- Existence of the game value: lower and upper values agree at every state $i \in E$. -/
def HasGameValue (G : RiskSensitiveGame E A B) : Prop :=
  ∀ i : E, lowerValue G i = upperValue G i

lemma hasGameValue_def (G : RiskSensitiveGame E A B) :
    HasGameValue G = ∀ i : E, lowerValue G i = upperValue G i := rfl

/-- Game value function $J^*(i)$, coinciding with both $\overline{J}(i)$ and $\underline{J}(i)$
whenever `HasGameValue G` holds. -/
noncomputable def gameValue (G : RiskSensitiveGame E A B) (i : E) : ℝ := upperValue G i

lemma gameValue_eq_upperValue (G : RiskSensitiveGame E A B) (i : E) :
    gameValue G i = upperValue G i := rfl

lemma gameValue_eq_lowerValue_of_hasGameValue {G : RiskSensitiveGame E A B}
    (hval : HasGameValue G) (i : E) : gameValue G i = lowerValue G i := (hval i).symm

/-- A policy $\pi \in \Pi_1$ for Player 1 is $\varepsilon$-optimal if
$J(i, \pi, \sigma) \le J^*(i) + \varepsilon$ for all $i \in E$ and $\sigma \in \Pi_2$. -/
def IsEpsOptimal1 (G : RiskSensitiveGame E A B) (ε : ℝ) (π : Policy1 G) : Prop :=
  ∀ i : E, ∀ σ : Policy2 G, riskSensitiveAvgCost G i π σ ≤ gameValue G i + ε

/-- A policy $\sigma \in \Pi_2$ for Player 2 is $\varepsilon$-optimal if
$J^*(i) - \varepsilon \le J(i, \pi, \sigma)$ for all $i \in E$ and $\pi \in \Pi_1$. -/
def IsEpsOptimal2 (G : RiskSensitiveGame E A B) (ε : ℝ) (σ : Policy2 G) : Prop :=
  ∀ i : E, ∀ π : Policy1 G, gameValue G i - ε ≤ riskSensitiveAvgCost G i π σ

/-- A policy pair $(\pi, \sigma) \in \Pi_1 \times \Pi_2$ is an $\varepsilon$-saddle point if
$\pi$ is $\varepsilon$-optimal for Player 1 and $\sigma$ is $\varepsilon$-optimal for Player 2. -/
def IsEpsSaddlePoint (G : RiskSensitiveGame E A B) (ε : ℝ) (π : Policy1 G) (σ : Policy2 G) :
    Prop := IsEpsOptimal1 G ε π ∧ IsEpsOptimal2 G ε σ

/-- A saddle point is a $0$-saddle point. -/
def IsSaddlePoint (G : RiskSensitiveGame E A B) (π : Policy1 G) (σ : Policy2 G) : Prop :=
  IsEpsSaddlePoint G 0 π σ

/-- A real number $r \in \mathbb{R}$ is an $\varepsilon$-approximation of the game value on a
nonempty state space $E$ if $\max_{i \in E} |J^*(i) - r| \le \varepsilon$. -/
def IsEpsValueApprox [Nonempty E] (G : RiskSensitiveGame E A B) (ε r : ℝ) : Prop :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : E ↦ |gameValue G i - r|) ≤ ε

@[simp, grind =]
lemma isEpsOptimal1_iff {G : RiskSensitiveGame E A B} {ε : ℝ} {π : Policy1 G} :
    IsEpsOptimal1 G ε π ↔
      ∀ i : E, ∀ σ : Policy2 G, riskSensitiveAvgCost G i π σ ≤ gameValue G i + ε := Iff.rfl

@[simp, grind =]
lemma isEpsOptimal2_iff {G : RiskSensitiveGame E A B} {ε : ℝ} {σ : Policy2 G} :
    IsEpsOptimal2 G ε σ ↔
      ∀ i : E, ∀ π : Policy1 G, gameValue G i - ε ≤ riskSensitiveAvgCost G i π σ := Iff.rfl

@[simp, grind =]
lemma isEpsSaddlePoint_iff {G : RiskSensitiveGame E A B} {ε : ℝ} {π : Policy1 G} {σ : Policy2 G} :
    IsEpsSaddlePoint G ε π σ ↔ IsEpsOptimal1 G ε π ∧ IsEpsOptimal2 G ε σ := Iff.rfl

@[simp, grind =]
lemma isSaddlePoint_iff {G : RiskSensitiveGame E A B} {π : Policy1 G} {σ : Policy2 G} :
    IsSaddlePoint G π σ ↔
      (∀ i : E, ∀ σ' : Policy2 G, riskSensitiveAvgCost G i π σ' ≤ gameValue G i) ∧
        (∀ i : E, ∀ π' : Policy1 G, gameValue G i ≤ riskSensitiveAvgCost G i π' σ) := by
  simp [IsSaddlePoint]

@[simp, grind =]
lemma isEpsValueApprox_iff_forall [Nonempty E] {G : RiskSensitiveGame E A B} {ε r : ℝ} :
    IsEpsValueApprox G ε r ↔ ∀ i : E, |gameValue G i - r| ≤ ε := by
  simp [IsEpsValueApprox]

/-- Saddle-bound verification principle: if `π*` guarantees at most `v i` against all `σ` and `σ*`
guarantees at least `v i` against all `π`, then the game value exists, equals `v`, and `(π*, σ*)`
is a saddle point. -/
theorem hasGameValue_and_isSaddlePoint_of_saddleBounds {G : RiskSensitiveGame E A B}
    {v : E → ℝ} {π_star : Policy1 G} {σ_star : Policy2 G}
    (hupper : ∀ i : E, ∀ σ : Policy2 G, riskSensitiveAvgCost G i π_star σ ≤ v i)
    (hlower : ∀ i : E, ∀ π : Policy1 G, v i ≤ riskSensitiveAvgCost G i π σ_star) :
    HasGameValue G ∧ gameValue G = v ∧ IsSaddlePoint G π_star σ_star := by
  have hup_le : ∀ i : E, upperValue G i ≤ v i := fun i ↦
    (ciInf_le (bddBelow_range_iSup_riskSensitiveAvgCost G i) π_star).trans
      (ciSup_le fun σ ↦ hupper i σ)
  have hle_low : ∀ i : E, v i ≤ lowerValue G i := fun i ↦
    (le_ciInf fun π ↦ hlower i π).trans
      (le_ciSup (bddAbove_range_iInf_riskSensitiveAvgCost G i) σ_star)
  have hval : HasGameValue G := fun i ↦
    le_antisymm (lowerValue_le_upperValue G i) ((hup_le i).trans (hle_low i))
  have hv : gameValue G = v := funext fun i ↦
    le_antisymm (hup_le i) ((hle_low i).trans_eq (hval i))
  refine ⟨hval, hv, ?_⟩
  rw [isSaddlePoint_iff, hv]
  exact ⟨hupper, hlower⟩

/-- When `costSpan G = 0`, every policy pair `(π, σ)` yields constant risk-sensitive average cost
equal to `minCost G`. -/
theorem riskSensitiveAvgCost_eq_minCost_of_costSpan_eq_zero [Nonempty E]
    {G : RiskSensitiveGame E A B} (hspan : costSpan G = 0) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    riskSensitiveAvgCost G i π σ = minCost G :=
  le_antisymm
    ((riskSensitiveAvgCost_le_maxCost G i π σ).trans_eq (sub_eq_zero.mp hspan))
    (minCost_le_riskSensitiveAvgCost G i π σ)

/-- When `costSpan G = 0`, the game value exists and equals `minCost G` at every state. -/
theorem hasGameValue_of_costSpan_eq_zero [Nonempty E] {G : RiskSensitiveGame E A B}
    (hspan : costSpan G = 0) :
    HasGameValue G ∧ ∀ i : E, gameValue G i = minCost G := by
  let π₀ : Policy1 G := Classical.arbitrary (Policy1 G)
  let σ₀ : Policy2 G := Classical.arbitrary (Policy2 G)
  obtain ⟨hval, hv, _⟩ :=
    hasGameValue_and_isSaddlePoint_of_saddleBounds (G := G) (v := fun _ ↦ minCost G)
      (π_star := π₀) (σ_star := σ₀)
      (fun i σ ↦ (riskSensitiveAvgCost_eq_minCost_of_costSpan_eq_zero hspan i π₀ σ).le)
      (fun i π ↦ (riskSensitiveAvgCost_eq_minCost_of_costSpan_eq_zero hspan i π σ₀).ge)
  exact ⟨hval, fun i ↦ congrFun hv i⟩

/-- When `costSpan G = 0`, every policy pair `(π, σ)` is a saddle point of the game. -/
theorem isSaddlePoint_of_costSpan_eq_zero [Nonempty E] {G : RiskSensitiveGame E A B}
    (hspan : costSpan G = 0) (π : Policy1 G) (σ : Policy2 G) :
    IsSaddlePoint G π σ :=
  (hasGameValue_and_isSaddlePoint_of_saddleBounds (G := G) (v := fun _ ↦ minCost G)
    (π_star := π) (σ_star := σ)
    (fun i σ' ↦ (riskSensitiveAvgCost_eq_minCost_of_costSpan_eq_zero hspan i π σ').le)
    (fun i π' ↦ (riskSensitiveAvgCost_eq_minCost_of_costSpan_eq_zero hspan i π' σ).ge)).2.2

end RiskSensitiveCriterion

end Papers.arxiv_2505_04546
