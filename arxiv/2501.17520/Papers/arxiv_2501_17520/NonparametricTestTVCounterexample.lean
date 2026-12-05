module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520 (v5), https://arxiv.org/abs/2501.17520v5. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.NonparametricTestTV
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional

/-!
# Single-Observation TV Counterexample for Theorem 5.1 (`arXiv:2501.17520v5`)

Non-degenerate single-observation total-variation counterexample to the Section 5 line 654
statement of Theorem 5.1 from Reyero-Lobo, Neuvial, and Thirion
(`arXiv:2501.17520v5`). See `Papers/arxiv_2501_17520/README.md` (`## Formalization Notes`).

## Main declarations

- `th_wcx_TV_single_observation_counterexample`
-/

public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Counterexample

private lemma map_prod_pi_eq_pi_prod (nTest : ℕ) (P Q : Fin nTest → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ((Measure.pi P).prod (Measure.pi Q)).map
      (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (P i).prod (Q i) := by
  classical
  symm
  refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun _ ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, rfl⟩,
      fun _ ↦ measure_lt_top _ _, (Set.iUnion_const _).trans Set.univ_prod_univ⟩) fun s hs ↦ ?_
  choose a ha b hb hab using fun i ↦ hs i
  have hpre : (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹'
      Set.univ.pi s = Set.univ.pi a ×ˢ Set.univ.pi b := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun i ↦ (hab i ▸ h i).1, fun i ↦ (hab i ▸ h i).2⟩,
      fun ⟨h1, h2⟩ i ↦ hab i ▸ ⟨h1 i, h2 i⟩⟩
  have hmeas : Measurable (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun i ↦ hab i ▸ (ha i).prod (hb i)),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hab i, Measure.prod_prod]

private noncomputable def twoPoint (a b : ℝ≥0) : Measure ℝ :=
  (a : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (b : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProb_twoPoint {a b : ℝ≥0} (hab : a + b = 1) : IsProbabilityMeasure (twoPoint a b) :=
  ⟨by simp [twoPoint, ← ENNReal.coe_add, hab]⟩

private lemma twoPoint_real {a b : ℝ≥0} (B : Set ℝ) :
    (twoPoint a b).real B = (a : ℝ) * B.indicator 1 (-1) + (b : ℝ) * B.indicator 1 1 := by
  classical
  rw [measureReal_def, twoPoint, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]
  by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases hp1 : (1 : ℝ) ∈ B <;> simp [hm1, hp1, ENNReal.toReal_add]

private lemma ae_twoPoint (a b : ℝ≥0) : ∀ᵐ s ∂twoPoint a b, s = -1 ∨ s = 1 := by
  rw [ae_iff, show {s : ℝ | ¬ (s = -1 ∨ s = 1)} = ({-1, 1} : Set ℝ)ᶜ from by ext s; simp,
    twoPoint, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply, Measure.dirac_apply]
  simp

private lemma integral_twoPoint (a b : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f s ∂twoPoint a b = (a : ℝ) * f (-1) + (b : ℝ) * f 1 := by
  rw [twoPoint, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]

private noncomputable def ceRad : Measure ℝ := twoPoint (1 / 2) (1 / 2)
private noncomputable def cePrime : Measure ℝ := twoPoint (3 / 8) (5 / 8)
private lemma isProb_ceRad : IsProbabilityMeasure ceRad := isProb_twoPoint (by norm_num)
private lemma isProb_cePrime : IsProbabilityMeasure cePrime := isProb_twoPoint (by norm_num)

private lemma probTvDist_cePrime_ceRad : probTvDist cePrime ceRad = 1 / 8 := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  have _ : IsProbabilityMeasure cePrime := isProb_cePrime
  refine le_antisymm ?_ ?_
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB, cePrime, ceRad, twoPoint_real, twoPoint_real]
      by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases hp1 : (1 : ℝ) ∈ B <;> simp [hm1, hp1] <;> norm_num
    · simp [hB]
  · have h := abs_measureReal_sub_le_probTvDist cePrime ceRad (measurableSet_singleton 1)
    rw [cePrime, ceRad, twoPoint_real, twoPoint_real] at h
    simp only [Set.indicator_singleton, Pi.one_apply] at h; norm_num at h; exact h

private lemma condIndepFun_of_indepFun_fst_snd_ce {ι : Type*}
    [StandardBorelSpace (EuclideanSpace ℝ ι)] (j : ι)
    (P₀ : Measure (EuclideanSpace ℝ ι × ℝ)) [IsProbabilityMeasure P₀]
    (hInd : IndepFun (Prod.fst : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
      (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ) P₀) :
    (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) ⟂ᵢ[fun z : EuclideanSpace ℝ ι × ℝ ↦
      dropCoord j z.1,
      (measurable_dropCoord j).comp (measurable_fst (α := EuclideanSpace ℝ ι) (β := ℝ)); P₀]
      (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ) := by
  have hX0 : Measurable fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j :=
    (measurable_eval_euclideanSpace j).comp measurable_fst
  have hZ : Measurable fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1 :=
    (measurable_dropCoord j).comp measurable_fst
  have hmXZ : MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) inferInstance ⊔
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ ι × ℝ → _) inferInstance := by
    refine sup_le ?_ ?_
    · rw [show MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) Real.measurableSpace =
        (MeasurableSpace.comap (fun x : EuclideanSpace ℝ ι ↦ x j) inferInstance).comap Prod.fst
        from by rw [MeasurableSpace.comap_comp]; rfl]
      exact MeasurableSpace.comap_mono (measurable_eval_euclideanSpace j).comap_le
    · rw [show MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1)
        inferInstance = (MeasurableSpace.comap (dropCoord j) inferInstance).comap Prod.fst
        from by rw [MeasurableSpace.comap_comp]; rfl]
      exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
  rw [condIndepFun_iff_condIndep]
  exact TauCeti.Probability.condIndep_of_indicator_condExp_eq hX0.comap_le hZ.comap_le
    measurable_snd.comap_le fun H hH ↦
      (indep_of_indep_of_le_left hInd hmXZ).condExp_eq_of_le_of_stronglyMeasurable_sup
        le_sup_right (sup_le hX0.comap_le hZ.comap_le) measurable_snd.comap_le
        ((stronglyMeasurable_const.indicator hH).mono le_sup_right)
        ((integrable_const 1).indicator (measurable_snd.comap_le H hH))

private def toEucl2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

private lemma measurable_toEucl2 : Measurable toEucl2 := by
  rw [show toEucl2 = fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then p.1 else p.2 from by
    ext p i; fin_cases i <;> rfl]
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> [simpa using measurable_fst; simpa using measurable_snd]

private noncomputable def ceBase : Measure ((ℝ × ℝ) × ℝ) :=
  (ceRad.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)
private def ceMap (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ := (toEucl2 q.1, q.2)
private noncomputable def ceJoint : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := ceBase.map ceMap

private local instance instIsProbCeBase : IsProbabilityMeasure ceBase := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  dsimp [ceBase]; infer_instance

private local instance instIsProbCeJoint : IsProbabilityMeasure ceJoint := by
  have hceMap : Measurable ceMap := (measurable_toEucl2.comp measurable_fst).prodMk measurable_snd
  exact ⟨by rw [ceJoint, Measure.map_apply hceMap .univ]; exact measure_univ⟩

private lemma ceJoint_props : IsProbabilityMeasure ceJoint ∧
    ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) ⟂ᵢ[fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      dropCoord 0 z.1,
      (measurable_dropCoord 0).comp (measurable_fst (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ));
      ceJoint] (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)) ∧
    HasLaw (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) ceRad ceJoint ∧
    HasLaw (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) (gaussianReal 0 1) ceJoint ∧
    HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (gaussianReal 0 1) ceJoint := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  have hceMap : Measurable ceMap := (measurable_toEucl2.comp measurable_fst).prodMk measurable_snd
  have hIndXY : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      Prod.snd ceJoint := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable,
      ceJoint, Measure.map_map (measurable_fst.prodMk measurable_snd) hceMap,
      Measure.map_map measurable_fst hceMap, Measure.map_map measurable_snd hceMap]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_toEucl2.comp measurable_fst).aemeasurable measurable_snd.aemeasurable).mp
      (indepFun_prod measurable_toEucl2 measurable_id)
  have hf0 : Measurable fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0 :=
    (measurable_eval_euclideanSpace 0).comp measurable_fst
  have hf1 : Measurable fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1 :=
    (measurable_eval_euclideanSpace 1).comp measurable_fst
  refine ⟨⟨by rw [ceJoint, Measure.map_apply hceMap .univ]; exact measure_univ⟩,
    condIndepFun_of_indepFun_fst_snd_ce 0 ceJoint hIndXY,
    ⟨hf0.aemeasurable, ?_⟩, ⟨hf1.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩⟩
  · rw [ceJoint, Measure.map_map hf0 hceMap,
      show ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) ∘ ceMap) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, ceBase, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [ceJoint, Measure.map_map hf1 hceMap,
      show ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) ∘ ceMap) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, ceBase, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  · rw [ceJoint, Measure.map_map measurable_snd hceMap,
      show (Prod.snd ∘ ceMap) = Prod.snd from rfl, ceBase, Measure.map_snd_prod, measure_univ,
      one_smul]

private lemma binomialHalfTail_le_half_of_two_mul_gt {m p : ℕ} (hp : m < 2 * p) :
    binomialHalfTail m p ≤ 1 / 2 := by
  rcases le_or_gt p m with hpm | hlt
  · have hdisj : Disjoint (Finset.Icc 0 (m - p)) (Finset.Icc p m) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; omega
    have hsym : (∑ k ∈ Finset.Icc 0 (m - p), (Nat.choose m k : ℝ)) =
        ∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ) :=
      Finset.sum_bij (fun k _ ↦ m - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hk; omega, Nat.sub_le m k⟩)
        (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
          rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
        fun k hk ↦ congrArg Nat.cast
          ((Nat.choose_symm (by rw [Finset.mem_Icc] at hk; omega : k ≤ m)).symm)
    have h2sum : 2 * (∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ)) ≤ (2 : ℝ) ^ m := by
      calc 2 * (∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ))
          = (∑ k ∈ Finset.Icc 0 (m - p), (Nat.choose m k : ℝ)) +
              ∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ) := by rw [hsym, two_mul]
        _ ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
            rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hk
            rw [Finset.mem_range]; omega) fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (2 : ℝ) ^ m := by exact_mod_cast Nat.sum_range_choose m
    rw [binomialHalfTail_def]
    calc (2 : ℝ)⁻¹ ^ m * ∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ)
        = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (2 * ∑ k ∈ Finset.Icc p m, (Nat.choose m k : ℝ))) := by
          ring
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2sum (by positivity)) (by norm_num)
      _ = 1 / 2 := by rw [← mul_pow]; norm_num
  · rw [binomialHalfTail_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]; norm_num

private lemma pairedWilcoxonOneSidedPValue_eq_pairedSignOneSidedPValue_of_abs_eq
    {nTest : ℕ} {d : Fin nTest → ℝ} {c : ℝ} (hd : ∀ i, d i = 0 ∨ |d i| = c) :
    pairedWilcoxonOneSidedPValue d = pairedSignOneSidedPValue d := by
  let r : ℝ := ((pairedNonzeroCount d : ℝ) + 1) / 2
  have hr : 0 < r := by positivity
  have hstat : ∀ u : Fin nTest → ℤˣ,
      pairedWilcoxonStat (u • d) = r * (signTestPlus (u • d) : ℝ) := fun u ↦ by
    have hzero : ∀ j, (u • d) j = 0 ↔ d j = 0 := fun j ↦ by
      rcases Int.isUnit_eq_one_or (u j).isUnit with h | h <;>
        [have hj : u j = 1 := Units.ext h; have hj : u j = -1 := Units.ext h] <;> simp [hj]
    have habs_u : ∀ j, |(u • d) j| = |d j| := fun j ↦ by
      rcases Int.isUnit_eq_one_or (u j).isUnit with h | h <;>
        [have hj : u j = 1 := Units.ext h; have hj : u j = -1 := Units.ext h] <;> simp [hj]
    rw [pairedWilcoxonStat_def, signTestPlus_def, Finset.card_filter]; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpos : 0 < (u • d) i
    · have hne : d i ≠ 0 := (hzero i).not.mp (ne_of_gt hpos)
      have habs : |d i| = c := (hd i).resolve_left hne
      have hlt : (Finset.univ.filter fun j : Fin nTest ↦ d j ≠ 0 ∧ |d j| < |d i|).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨hj, hlt⟩; rw [(hd j).resolve_left hj, habs] at hlt; exact lt_irrefl c hlt
      have hle : (Finset.univ.filter fun j : Fin nTest ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card =
          pairedNonzeroCount d := by
        rw [pairedNonzeroCount_def]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hj; rw [(hd j).resolve_left hj, habs]
      rw [show absMidRank (u • d) i = absMidRank d i from by
            simp only [absMidRank_def, hzero, ne_eq, habs_u],
        absMidRank_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hlt, hle]
      simp [r]
    · have hpos' : ¬0 < u i • d i := hpos
      simp [hpos']
  rw [pairedWilcoxonOneSidedPValue_eq_groupRandomizationPValue,
    pairedSignOneSidedPValue_eq_groupRandomizationPValue, groupRandomizationPValue_def,
    groupRandomizationPValue_def]
  congr 3; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    show pairedWilcoxonStat d = r * (signTestPlus d : ℝ) from by simpa using hstat 1, hstat u]
  exact ⟨fun h ↦ by exact_mod_cast le_of_mul_le_mul_left h hr,
    fun h ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast h) hr.le⟩

private lemma ce_sum_gt_zero_prob {nTest : ℕ} (hnTest : 1000 ≤ nTest) :
    ((Measure.pi fun _ : Fin nTest ↦ ceRad).prod (Measure.pi fun _ ↦ cePrime)).real
      {p | 0 < ∑ i : Fin nTest, ((p.2 i + 2) ^ 2 - (p.1 i + 2) ^ 2)} > 3 / 4 := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  have _ : IsProbabilityMeasure cePrime := isProb_cePrime
  let P : Measure ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
    (Measure.pi fun _ ↦ ceRad).prod (Measure.pi fun _ ↦ cePrime)
  let g : ℝ × ℝ → ℝ := fun q ↦ (q.2 + 2) ^ 2 - (q.1 + 2) ^ 2
  have hg : Measurable g := by fun_prop
  let μ₀ : Measure (ℝ × ℝ) := ceRad.prod cePrime
  let S : (Fin nTest → ℝ) × (Fin nTest → ℝ) → ℝ := fun p ↦ ∑ i : Fin nTest, g (p.1 i, p.2 i)
  let Pπ : Measure (Fin nTest → ℝ × ℝ) := Measure.pi fun _ ↦ μ₀
  let zip : (Fin nTest → ℝ) × (Fin nTest → ℝ) → Fin nTest → ℝ × ℝ := fun p i ↦ (p.1 i, p.2 i)
  have hzip_meas : Measurable zip := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hLawZip : HasLaw zip Pπ P := ⟨hzip_meas.aemeasurable, map_prod_pi_eq_pi_prod nTest _ _⟩
  let Sπ : (Fin nTest → ℝ × ℝ) → ℝ := fun q ↦ ∑ i : Fin nTest, g (q i)
  have hS_eq : ∀ p, S p = Sπ (zip p) := fun p ↦ rfl
  have hμ₀_mem2 : MemLp g 2 μ₀ := MemLp.of_bound hg.aestronglyMeasurable 8 <| by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_twoPoint _ _)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_twoPoint _ _))] with q ⟨hq1, hq2⟩
    rw [Real.norm_eq_abs]; rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;>
      norm_num [g, h1, h2]
  have hμ₀_int : ∫ q : ℝ × ℝ, g q ∂μ₀ = 1 := by
    rw [show μ₀ = ceRad.prod cePrime from rfl, integral_prod _ (hμ₀_mem2.integrable one_le_two)]
    simp_rw [cePrime, integral_twoPoint]; rw [ceRad, integral_twoPoint]; norm_num [g]
  have hμ₀_var : Var[g; μ₀] = 31 := by
    rw [variance_eq_sub hμ₀_mem2]; change (∫ q, g q ^ 2 ∂μ₀) - (∫ q, g q ∂μ₀) ^ 2 = 31
    rw [hμ₀_int, show μ₀ = ceRad.prod cePrime from rfl, integral_prod _ hμ₀_mem2.integrable_sq]
    simp_rw [cePrime, integral_twoPoint]; rw [ceRad, integral_twoPoint]; norm_num [g]
  have hSπ_mem2 : MemLp Sπ 2 Pπ := memLp_finsetSum Finset.univ fun i _ ↦
    hμ₀_mem2.comp_measurePreserving (measurePreserving_eval _ i)
  have hSπ_mean : ∫ q, Sπ q ∂Pπ = nTest := by
    have hmean_i : ∀ i : Fin nTest, ∫ q, g (q i) ∂Pπ = 1 := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin nTest ↦ μ₀) i).map_eq
      rw [← hμ₀_int, ← hmp, integral_map (measurable_pi_apply i).aemeasurable
        (hmp.symm ▸ hg.aestronglyMeasurable)]
    have hint_i : ∀ i : Fin nTest, Integrable (fun q : Fin nTest → ℝ × ℝ ↦ g (q i)) Pπ :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin nTest ↦ μ₀) i).integrable_comp_of_integrable
        (hμ₀_mem2.integrable one_le_two)
    calc ∫ q, Sπ q ∂Pπ = ∫ q, ∑ i : Fin nTest, g (q i) ∂Pπ := rfl
      _ = ∑ i : Fin nTest, ∫ q, g (q i) ∂Pπ :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_i i
      _ = nTest := by simp [hmean_i]
  have hSπ_var : Var[Sπ; Pπ] = 31 * (nTest : ℝ) := by
    have hvs := variance_sum_pi (μ := fun _ : Fin nTest ↦ μ₀) (X := fun _ ↦ g) fun _ ↦ hμ₀_mem2
    rw [show (∑ i : Fin nTest, fun q : Fin nTest → ℝ × ℝ ↦ g (q i)) = Sπ from by ext q; simp [Sπ],
      hμ₀_var] at hvs
    simpa [mul_comm] using hvs
  have hSπ_meas : Measurable Sπ := Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)
  have hcheb : Pπ.real {q | (nTest : ℝ) ≤ |Sπ q - ∫ q', Sπ q' ∂Pπ|} ≤
      Var[Sπ; Pπ] / (nTest : ℝ) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hSπ_mem2 (by exact_mod_cast (by omega : 0 < nTest)))
  have hsub : {p | S p ≤ 0} ⊆ zip ⁻¹' {q | (nTest : ℝ) ≤ |Sπ q - ∫ q', Sπ q' ∂Pπ|} :=
    fun p hp ↦ by
      change S p ≤ 0 at hp; change (nTest : ℝ) ≤ |Sπ (zip p) - ∫ q', Sπ q' ∂Pπ|
      rw [hSπ_mean, ← hS_eq p]; exact le_trans (by linarith) (neg_le_abs _)
  have hS_eq_Pπ : P.real (zip ⁻¹' {q | (nTest : ℝ) ≤ |Sπ q - ∫ q', Sπ q' ∂Pπ|}) =
      Pπ.real {q | (nTest : ℝ) ≤ |Sπ q - ∫ q', Sπ q' ∂Pπ|} :=
    hLawZip.measureReal_eq (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hSπ_meas.sub measurable_const)))
  have hlt_q : Var[Sπ; Pπ] / (nTest : ℝ) ^ 2 < 1 / 4 := by
    rw [hSπ_var, div_lt_iff₀ (by positivity)]
    have hn1000 : (1000 : ℝ) ≤ (nTest : ℝ) := by exact_mod_cast hnTest
    nlinarith
  have hS_le : P.real {p | S p ≤ 0} < 1 / 4 :=
    ((measureReal_mono hsub).trans_eq hS_eq_Pπ).trans_lt (hcheb.trans_lt hlt_q)
  have hS_meas : Measurable S := hSπ_meas.comp hzip_meas
  change 3 / 4 < P.real {p | 0 < S p}
  rw [show {p | 0 < S p} = ({p | S p ≤ 0})ᶜ from by ext p; simp [not_le],
    probReal_compl_eq_one_sub (measurableSet_le hS_meas measurable_const)]
  linarith

private lemma ce_sign_ae_of_sum_pos {nTest : ℕ}
    (xMinus : Fin nTest → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}) :
    let P : Measure ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
      (Measure.pi fun _ ↦ ceRad).prod (Measure.pi fun _ ↦ cePrime)
    let ℓ : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
    let mHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let y : Fin nTest → ℝ := fun _ ↦ -2
    ∀ᵐ p ∂P, 0 < (∑ i : Fin nTest, ((p.2 i + 2) ^ 2 - (p.1 i + 2) ^ 2)) →
      scpiSignOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
        (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y ≤ (1 / 2 : ℝ) := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  have _ : IsProbabilityMeasure cePrime := isProb_cePrime
  let P : Measure ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
    (Measure.pi fun _ ↦ ceRad).prod (Measure.pi fun _ ↦ cePrime)
  let ℓ : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
  let mHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let y : Fin nTest → ℝ := fun _ ↦ -2
  let D : (Fin nTest → ℝ) × (Fin nTest → ℝ) → Fin nTest → ℝ := fun p ↦
    pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y
  have hD_simp : ∀ p i, D p i = (p.2 i + 2) ^ 2 - (p.1 i + 2) ^ 2 := fun p i ↦ by
    simp [D, pairedLossDiff_apply, ℓ, mHat, y, reassembleCoord_self]
  have hsupp :
      ∀ᵐ p ∂P, ∀ i : Fin nTest, (p.1 i = -1 ∨ p.1 i = 1) ∧ (p.2 i = -1 ∨ p.2 i = 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin nTest ↦ ceRad) i).quasiMeasurePreserving.ae
          (ae_twoPoint _ _)),
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin nTest ↦ cePrime) i).quasiMeasurePreserving.ae
          (ae_twoPoint _ _))] with p hp1 hp2 i using ⟨hp1 i, hp2 i⟩
  filter_upwards [hsupp] with p hp hSpos
  have hval : ∀ i, D p i = -8 ∨ D p i = 0 ∨ D p i = 8 := fun i ↦ by
    rw [hD_simp]; rcases (hp i).1 with h1 | h1 <;> rcases (hp i).2 with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  let posSet := Finset.univ.filter fun i : Fin nTest ↦ 0 < D p i
  let negSet := Finset.univ.filter fun i : Fin nTest ↦ D p i < 0
  have hdisj : Disjoint posSet negSet :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : posSet ∪ negSet = Finset.univ.filter fun i : Fin nTest ↦ D p i ≠ 0 := by
    ext i; simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  have hsum_eq : (∑ i : Fin nTest, D p i) = 8 * ((posSet.card : ℝ) - (negSet.card : ℝ)) := by
    have hterm : ∀ i : Fin nTest, D p i =
        (if 0 < D p i then (8 : ℝ) else 0) + (if D p i < 0 then (-8 : ℝ) else 0) := fun i ↦ by
      rcases hval i with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
    simp [posSet, negSet, Finset.sum_ite, Finset.sum_const]; ring
  have hSumPos : 0 < ∑ i : Fin nTest, D p i := by simpa only [hD_simp] using hSpos
  have hpos_gt : negSet.card < posSet.card := by
    exact_mod_cast sub_pos.mp (by linarith : (0 : ℝ) < (posSet.card : ℝ) - (negSet.card : ℝ))
  have h2gt : pairedNonzeroCount (D p) < 2 * signTestPlus (D p) := by
    rw [pairedNonzeroCount_def, ← hunion, Finset.card_union_of_disjoint hdisj, signTestPlus_def]
    change posSet.card + negSet.card < 2 * posSet.card; omega
  rw [scpiSignOneSidedPValue_def, pairedSignOneSidedPValue_def]
  exact binomialHalfTail_le_half_of_two_mul_gt h2gt

/-- Non-degenerate counterexample to the single-observation RHS in `\label{th:wcx_TV}`
(Section 5 line 654): for `nTest ≥ 1000` and `α = 1/2`, both `scpiSignOneSidedPValue` and
`scpiWilcoxonOneSidedPValue` exceed `3/4 = α + tvDist P'_0 P*_0 > 5/8 =
α + probTvDist P'_0 P*_0`. -/
theorem th_wcx_TV_single_observation_counterexample :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (_ : IsProbabilityMeasure P₀)
      (Pstar₀ Pprime₀ : Measure ℝ) (_ : IsProbabilityMeasure Pstar₀)
      (_ : IsProbabilityMeasure Pprime₀),
      ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) ⟂ᵢ[fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        dropCoord 0 z.1,
        (measurable_dropCoord 0).comp (measurable_fst (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ));
        P₀] (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)) ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) Pstar₀ P₀ ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) (gaussianReal 0 1) P₀ ∧
      HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (gaussianReal 0 1) P₀ ∧
      probTvDist Pprime₀ Pstar₀ = 1 / 8 ∧ MeasureTheory.tvDist Pprime₀ Pstar₀ = 1 / 4 ∧
      ∀ {nTest : ℕ}, 1000 ≤ nTest →
        ∀ (xMinus : Fin nTest → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}),
        let P : Measure ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
          (Measure.pi fun _ ↦ Pstar₀).prod (Measure.pi fun _ ↦ Pprime₀)
        let ℓ : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
        let mHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
        let y : Fin nTest → ℝ := fun _ ↦ -2
        let α : ℝ := 1 / 2
        IsProbabilityMeasure P ∧
        α + probTvDist Pprime₀ Pstar₀ = 5 / 8 ∧ α + MeasureTheory.tvDist Pprime₀ Pstar₀ = 3 / 4 ∧
        (3 / 4 : ℝ) < P.real {p | scpiSignOneSidedPValue ℓ mHat
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y ≤ α} ∧
        (3 / 4 : ℝ) < P.real {p | scpiWilcoxonOneSidedPValue ℓ mHat
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y ≤ α} := by
  have _ : IsProbabilityMeasure ceRad := isProb_ceRad
  have _ : IsProbabilityMeasure cePrime := isProb_cePrime
  obtain ⟨hProbJ, hCI, hLaw0, hLaw1, hLawY⟩ := ceJoint_props
  have htv : MeasureTheory.tvDist cePrime ceRad = 1 / 4 := by
    have h := probTvDist_cePrime_ceRad; rw [probTvDist_def] at h; linarith
  refine ⟨ceJoint, hProbJ, ceRad, cePrime, isProb_ceRad, isProb_cePrime,
    hCI, hLaw0, hLaw1, hLawY, probTvDist_cePrime_ceRad, htv, ?_⟩
  intro nTest hnTest xMinus
  let P : Measure ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
    (Measure.pi fun _ ↦ ceRad).prod (Measure.pi fun _ ↦ cePrime)
  let ℓ : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
  let mHat : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let y : Fin nTest → ℝ := fun _ ↦ -2
  let α : ℝ := 1 / 2
  have hS_gt := ce_sum_gt_zero_prob hnTest
  have hSign_ae := ce_sign_ae_of_sum_pos xMinus
  have hsupp :
      ∀ᵐ p ∂P, ∀ i : Fin nTest, (p.1 i = -1 ∨ p.1 i = 1) ∧ (p.2 i = -1 ∨ p.2 i = 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin nTest ↦ ceRad) i).quasiMeasurePreserving.ae
          (ae_twoPoint _ _)),
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin nTest ↦ cePrime) i).quasiMeasurePreserving.ae
          (ae_twoPoint _ _))] with p hp1 hp2 i using ⟨hp1 i, hp2 i⟩
  have hWil_ae : ∀ᵐ p ∂P, 0 < (∑ i : Fin nTest, ((p.2 i + 2) ^ 2 - (p.1 i + 2) ^ 2)) →
      scpiWilcoxonOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
        (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y ≤ α := by
    filter_upwards [hsupp, hSign_ae] with p hp hS hSpos
    have hval : ∀ i,
        pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y i = 0 ∨
        |pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord 0 (xMinus i) (p.1 i))
          (fun i ↦ reassembleCoord 0 (xMinus i) (p.2 i)) y i| = 8 := fun i ↦ by
      simp only [pairedLossDiff_apply, ℓ, mHat, y, reassembleCoord_self]
      rcases (hp i).1 with h1 | h1 <;> rcases (hp i).2 with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    rw [scpiWilcoxonOneSidedPValue_def,
      pairedWilcoxonOneSidedPValue_eq_pairedSignOneSidedPValue_of_abs_eq hval]
    have hS' := hS hSpos
    rwa [scpiSignOneSidedPValue_def] at hS'
  exact ⟨inferInstance, by rw [probTvDist_cePrime_ceRad]; norm_num [α], by rw [htv]; norm_num [α],
    hS_gt.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSign_ae)),
    hS_gt.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hWil_ae))⟩

end Counterexample

end Papers.arxiv_2501_17520

end
