module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05469.EmpiricalType
public import Papers.arxiv_2508_05469.TvdAndChannels
public import Papers.arxiv_2508_05469.TypeBasedTests

import Mathlib.Data.Finset.Powerset

/-!
# Multi-Sample Counterexample and Refutation of Eqs. (3)–(4) for `N ≥ 2`

This module formalizes an explicit multi-sample counterexample (`N = 12`) and universal refutation
for the unscaled empirical-type variational TVD-MI bound (`Eqs. (3)–(4)` in `Lets_Measure.tex`),
showing that for `N ≥ 2` i.i.d. draws from `balancedSymmChannel`, a type-based test
`typeTestYoudenJ P 12 r` can strictly exceed both `I_TVD(P)` and `2 * I_TVD(P)`.

## Main declarations

* `erratum_typeTestYoudenJ_eq3_counterexample`: explicit `N = 12` counterexample on
  `balancedSymmChannel` (`3 / 8` diagonal, `1 / 8` off-diagonal).
* `typeTestYoudenJ_eq3_refuted`: universal refutation of the multi-sample empirical-type
  variational bound under both normalized `tvdMutualInfo` and unnormalized
  `fMutualInfo (fun t : ℝ ↦ |t - 1|)`.

## Source correspondence

Formalizes the counterexample and universal refutation for
`Lets_Measure.tex`
(`arXiv:2508.05469v4`, Section 3.4 `\label{sec:certification}`, Eqs. `(3)`–`(4)`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Multi-sample counterexample to Eq. (3) for `N ≥ 2` -/

section MultiSampleCounterexample

private lemma measureReal_pi_bool_count_eq_sum_choose (N : ℕ) (ν : Measure Bool)
    [IsProbabilityMeasure ν] (cond : ℕ → Prop) [DecidablePred cond] :
    (Measure.pi fun _ : Fin N ↦ ν).real
        {b : Fin N → Bool | cond (Finset.univ.filter fun k : Fin N ↦ b k = true).card} =
      ∑ j ∈ Finset.range (N + 1),
        if cond j then (Nat.choose N j : ℝ) * (ν.real {true}) ^ j * (ν.real {false}) ^ (N - j)
        else 0 := by
  classical
  have := @measurableSingletonClass_pi_fin Bool N _ inferInstance
  let K : (Fin N → Bool) → ℕ := fun b ↦ (Finset.univ.filter fun k : Fin N ↦ b k = true).card
  let μpi : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ ν
  have hset : {b : Fin N → Bool | cond (K b)} =
      ⋃ b ∈ Finset.univ.filter (fun b : Fin N → Bool ↦ cond (K b)),
        ({b} : Set (Fin N → Bool)) := by
    ext b; simp
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter (fun b : Fin N → Bool ↦ cond (K b))) : Set (Fin N → Bool))
      (fun b ↦ ({b} : Set (Fin N → Bool))) :=
    fun a _ b _ hab ↦ by simp [hab]
  rw [show {b : Fin N → Bool | cond (Finset.univ.filter fun k : Fin N ↦ b k = true).card} =
      {b : Fin N → Bool | cond (K b)} from rfl,
    hset, measureReal_biUnion_finset hdisj (fun b _ ↦ measurableSet_singleton b),
    Finset.sum_filter]
  have hsing (b : Fin N → Bool) :
      μpi.real {b} = (ν.real {true}) ^ (K b) * (ν.real {false}) ^ (N - K b) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    let T : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ b k = true
    change ∏ k : Fin N, ν.real {b k} = _
    rw [← Finset.prod_mul_prod_compl T]
    have hT : ∏ k ∈ T, ν.real {b k} = (ν.real {true}) ^ T.card := by
      calc
        ∏ k ∈ T, ν.real {b k} = ∏ _k ∈ T, ν.real {true} := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [(Finset.mem_filter.mp hk).2]
        _ = (ν.real {true}) ^ T.card := Finset.prod_const _
    have hTc : ∏ k ∈ Tᶜ, ν.real {b k} = (ν.real {false}) ^ (N - T.card) := by
      calc
        ∏ k ∈ Tᶜ, ν.real {b k} = ∏ _k ∈ Tᶜ, ν.real {false} := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hnt : b k ≠ true := by
            intro ht
            exact Finset.mem_compl.mp hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ht⟩)
          rw [Bool.eq_false_iff.mpr hnt]
        _ = (ν.real {false}) ^ Tᶜ.card := Finset.prod_const _
        _ = (ν.real {false}) ^ (N - T.card) := by
          rw [Finset.card_compl, Fintype.card_fin]
    rw [hT, hTc]
  dsimp only [μpi] at hsing
  simp_rw [hsing]
  let e : (Fin N → Bool) ≃ Finset (Fin N) :=
    { toFun := fun b ↦ Finset.univ.filter fun k : Fin N ↦ b k = true
      invFun := fun T k ↦ decide (k ∈ T)
      left_inv := fun b ↦ by ext k; simp
      right_inv := fun T ↦ by ext k; simp }
  have heK (T : Finset (Fin N)) : K (e.symm T) = T.card := by
    dsimp only [K, e]; congr 1; ext k; simp
  rw [← Equiv.sum_comp e.symm]
  simp_rw [heK]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq
      (Fintype.card_fin N))))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin N)) := by ext T; simp
  rw [hfilt]
  calc
    ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin N)),
        (if cond T.card then (ν.real {true}) ^ T.card * (ν.real {false}) ^ (N - T.card) else 0)
        = ∑ _T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin N)),
            if cond j then (ν.real {true}) ^ j * (ν.real {false}) ^ (N - j) else 0 :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
    _ = (Finset.powersetCard j (Finset.univ : Finset (Fin N))).card •
          (if cond j then (ν.real {true}) ^ j * (ν.real {false}) ^ (N - j) else 0) :=
        Finset.sum_const _
    _ = if cond j then (Nat.choose N j : ℝ) * (ν.real {true}) ^ j * (ν.real {false}) ^ (N - j)
        else 0 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        split_ifs <;> ring

/-- **Multi-sample counterexample to the unscaled type-test TVD-MI bound**: on
`P := balancedSymmChannel` (`3 / 8` diagonal, `1 / 8` off-diagonal) with `N = 12` i.i.d. samples
and test `r T := decide (9 ≤ empiricalBoolDiagAntidiagMax T)`, one has `probTvDist P (P₁ ⊗ P₂) =
1 / 4`, `typeTestTpr P 12 r = 5445635 / 8388608`, `typeTestTnr P 12 r = 1749 / 2048`, and
`typeTestYoudenJ P 12 r = 4220931 / 8388608`, strictly exceeding both `probTvDist` (`1 / 4`) and
`2 * probTvDist` (`1 / 2`). -/
theorem erratum_typeTestYoudenJ_eq3_counterexample :
    let P : Measure (Bool × Bool) := balancedSymmChannel
    let r : EmpiricalJointType Bool Bool → Bool :=
      fun T ↦ decide (9 ≤ empiricalBoolDiagAntidiagMax T)
    IsProbabilityMeasure P ∧
      probTvDist P (P.fst.prod P.snd) = 1 / 4 ∧
      (tvdMutualInfo P).toReal = 1 / 4 ∧
      fMutualInfo (fun t : ℝ ↦ |t - 1|) P = ENNReal.ofReal (1 / 2) ∧
      typeTestTpr P 12 r = 5445635 / 8388608 ∧
      typeTestTnr P 12 r = 1749 / 2048 ∧
      typeTestYoudenJ P 12 r = 4220931 / 8388608 ∧
      probTvDist P (P.fst.prod P.snd) < typeTestYoudenJ P 12 r ∧
      2 * probTvDist P (P.fst.prod P.snd) < typeTestYoudenJ P 12 r := by
  let P : Measure (Bool × Bool) := balancedSymmChannel
  let r : EmpiricalJointType Bool Bool → Bool :=
    fun T ↦ decide (9 ≤ empiricalBoolDiagAntidiagMax T)
  have hP : IsProbabilityMeasure P := inferInstance
  have htv : probTvDist P (P.fst.prod P.snd) = 1 / 4 := balancedSymmChannel_probTvDist
  have hmi_real : (tvdMutualInfo P).toReal = 1 / 4 := by
    rw [tvdMutualInfo_toReal_eq_probTvDist, htv]
  have hunnorm : fMutualInfo (fun t : ℝ ↦ |t - 1|) P = ENNReal.ofReal (1 / 2) := by
    rw [fMutualInfo_abs_sub_one_eq_ofReal_two_mul_probTvDist, htv]
    norm_num
  let isDiag : Bool × Bool → Bool := fun p ↦ decide (p.1 = p.2)
  have hisDiag : Measurable isDiag := fun _ _ ↦ (Set.to_countable _).measurableSet
  let mapDiag : (Fin 12 → Bool × Bool) → (Fin 12 → Bool) := fun S k ↦ isDiag (S k)
  have hmapDiag : Measurable mapDiag :=
    Measurable.of_eval fun k ↦ hisDiag.comp (measurable_pi_apply k)
  have hcard_split (S : Fin 12 → Bool × Bool) :
      (Finset.univ.filter fun k : Fin 12 ↦ (S k).1 ≠ (S k).2).card =
        12 - (Finset.univ.filter fun k : Fin 12 ↦ isDiag (S k) = true).card := by
    have hdiag_eq :
        (Finset.univ.filter fun k : Fin 12 ↦ isDiag (S k) = true) =
          Finset.univ.filter fun k : Fin 12 ↦ (S k).1 = (S k).2 := by
      ext k; simp [isDiag]
    have hne_eq :
        (Finset.univ.filter fun k : Fin 12 ↦ (S k).1 ≠ (S k).2) =
          Finset.univ.filter fun k : Fin 12 ↦ ¬ (S k).1 = (S k).2 := by
      ext k; simp [ne_eq]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 12)))
      (p := fun k : Fin 12 ↦ (S k).1 = (S k).2)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    rw [hdiag_eq, hne_eq]
    omega
  let K : (Fin 12 → Bool) → ℕ := fun b ↦ (Finset.univ.filter fun k : Fin 12 ↦ b k = true).card
  have hmax_eq (S : Fin 12 → Bool × Bool) :
      empiricalBoolDiagAntidiagMax (empiricalJointType S) =
        max (K (mapDiag S)) (12 - K (mapDiag S)) := by
    rw [empiricalBoolDiagAntidiagMax_empiricalJointType, hcard_split]
    rfl
  have htrue_pre :
      {S : Fin 12 → Bool × Bool | r (empiricalJointType S) = true} =
        mapDiag ⁻¹' {b : Fin 12 → Bool | 9 ≤ max (K b) (12 - K b)} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_preimage, r, decide_eq_true_eq, hmax_eq]
  have hfalse_pre :
      {S : Fin 12 → Bool × Bool | r (empiricalJointType S) = false} =
        mapDiag ⁻¹' {b : Fin 12 → Bool | ¬ 9 ≤ max (K b) (12 - K b)} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_preimage, r, decide_eq_false_iff_not, hmax_eq]
  have hpush (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
      (cond : ℕ → Prop) [DecidablePred cond] :
      (Measure.pi fun _ : Fin 12 ↦ μ).real
          (mapDiag ⁻¹' {b : Fin 12 → Bool | cond (max (K b) (12 - K b))}) =
        ∑ j ∈ Finset.range 13,
          if cond (max j (12 - j)) then
            (Nat.choose 12 j : ℝ) * ((μ.map isDiag).real {true}) ^ j *
              ((μ.map isDiag).real {false}) ^ (12 - j)
          else 0 := by
    have := @measurableSingletonClass_pi_fin Bool 12 _ inferInstance
    have hpi : (Measure.pi fun _ : Fin 12 ↦ μ).map mapDiag =
        Measure.pi fun _ : Fin 12 ↦ μ.map isDiag :=
      Measure.pi_map_pi fun _ ↦ hisDiag.aemeasurable
    have hs_meas : MeasurableSet {b : Fin 12 → Bool | cond (max (K b) (12 - K b))} :=
      (Set.to_countable _).measurableSet
    rw [measureReal_def, ← Measure.map_apply hmapDiag hs_meas, hpi, ← measureReal_def]
    exact measureReal_pi_bool_count_eq_sum_choose 12 (μ.map isDiag)
      (fun j ↦ cond (max j (12 - j)))
  have hP_diag (b : Bool) :
      (P.map isDiag).real {b} = if b then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
    have hw_nonneg :
        ∀ p : Bool × Bool, 0 ≤ (if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)) := by
      intro p; split_ifs <;> norm_num
    have hw_sum :
        ∑ p : Bool × Bool, (if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)) = 1 := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; norm_num
    dsimp only [P]
    rw [balancedSymmChannel_def, ← finWeightMeasure_def,
      finWeightMeasure_map_real_singleton hw_nonneg hw_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, isDiag]
    cases b <;> norm_num
  have hsum_q : ∑ _p : Bool × Bool, (1 / 4 : ℝ) = 1 := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; norm_num
  have hQ_eq : P.fst.prod P.snd =
      finWeightMeasure (fun _ : Bool × Bool ↦ (1 / 4 : ℝ)) := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    have hprob_q := isProbabilityMeasure_finWeightMeasure (γ := Bool × Bool)
      (fun _ ↦ by norm_num) hsum_q
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      finWeightMeasure_real_singleton (fun _ ↦ by norm_num)]
    rcases p with ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod,
      balancedSymmChannel_fst_real, balancedSymmChannel_snd_real]
    norm_num
  have hQ_diag (b : Bool) : ((P.fst.prod P.snd).map isDiag).real {b} = 1 / 2 := by
    rw [hQ_eq, finWeightMeasure_map_real_singleton (fun _ ↦ by norm_num) hsum_q,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, isDiag]
    cases b <;> norm_num
  have htpr : typeTestTpr P 12 r = 5445635 / 8388608 := by
    rw [typeTestTpr_def]
    change (Measure.pi fun _ : Fin 12 ↦ P).real
      {S : Fin 12 → Bool × Bool | r (empiricalJointType S) = true} = _
    rw [htrue_pre, hpush P (fun m ↦ 9 ≤ m), hP_diag true, hP_diag false]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Bool.false_eq_true, ite_true, ite_false]
    norm_num [Nat.choose]
  have htnr : typeTestTnr P 12 r = 1749 / 2048 := by
    rw [typeTestTnr_def]
    change (Measure.pi fun _ : Fin 12 ↦ P.fst.prod P.snd).real
      {S : Fin 12 → Bool × Bool | r (empiricalJointType S) = false} = _
    rw [hfalse_pre, hpush (P.fst.prod P.snd) (fun m ↦ ¬ 9 ≤ m), hQ_diag true, hQ_diag false]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]
  have hyouden : typeTestYoudenJ P 12 r = 4220931 / 8388608 := by
    rw [typeTestYoudenJ_def, htpr, htnr]
    norm_num
  refine ⟨hP, htv, hmi_real, hunnorm, htpr, htnr, hyouden, ?_, ?_⟩
  · rw [htv, hyouden]; norm_num
  · rw [htv, hyouden]; norm_num

/-- Universal refutation of the multi-sample empirical-type variational TVD-MI upper bound under
both normalized (`tvdMutualInfo`) and unnormalized (`fMutualInfo (fun t : ℝ ↦ |t - 1|)`) total
variation mutual information, even when restricted to full-support joint distributions on
`Bool × Bool`. -/
theorem typeTestYoudenJ_eq3_refuted :
    (¬ ∀ (N : ℕ) (_hN : 1 ≤ N) (P : Measure (Bool × Bool)) [IsProbabilityMeasure P],
        (∀ a b : Bool, 0 < P.real {(a, b)}) →
        ∀ (r : EmpiricalJointType Bool Bool → Bool),
          typeTestYoudenJ P N r ≤ (tvdMutualInfo P).toReal) ∧
    (¬ ∀ (N : ℕ) (_hN : 1 ≤ N) (P : Measure (Bool × Bool)) [IsProbabilityMeasure P],
        (∀ a b : Bool, 0 < P.real {(a, b)}) →
        ∀ (r : EmpiricalJointType Bool Bool → Bool),
          typeTestYoudenJ P N r ≤ (fMutualInfo (fun t : ℝ ↦ |t - 1|) P).toReal) := by
  obtain ⟨_, _, hmi_real, hunnorm, _, _, hyouden, _, _⟩ :=
    erratum_typeTestYoudenJ_eq3_counterexample
  have hpos : ∀ a b : Bool, 0 < balancedSymmChannel.real {(a, b)} := by
    intro a b
    rw [balancedSymmChannel_real_singleton]
    split_ifs <;> norm_num
  let r : EmpiricalJointType Bool Bool → Bool :=
    fun T ↦ decide (9 ≤ empiricalBoolDiagAntidiagMax T)
  constructor
  · intro h
    have hle := h 12 (by norm_num) balancedSymmChannel hpos r
    rw [hyouden, hmi_real] at hle
    norm_num at hle
  · intro h
    have hle := h 12 (by norm_num) balancedSymmChannel hpos r
    rw [hyouden, hunnorm, ENNReal.toReal_ofReal (by norm_num)] at hle
    norm_num at hle

end MultiSampleCounterexample

end Papers.arxiv_2508_05469
