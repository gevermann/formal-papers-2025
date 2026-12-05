module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import Papers.arxiv_2511_14812.CombinedRateAndBenchmarks
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Geometric
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Heavy-Tailed `p = 1` Counterexample Without Finite Second Moments

This module formalizes under standard Lean axioms a standing-assumption counterexample for
Section 3.2 (`prop:cn_speed`) of Charles D. Coleman, *The Asymptotic Equivalence of Level-Based and
Share-Based Loss Functions* (`arXiv:2511.14812v1`), showing that `(A1)`–`(A4)` with $p = 1$,
$w \equiv 1$, exchangeability (even i.i.d.), and $X_i, Y_i \ge 1$ do not imply finite second
moments, stochastic boundedness of $\sqrt{n}(c_n - 1)$, or $c_n - 1 = O_p(n^{-1/2})$.

## Main declarations

* `exists_exchangeable_cesaro_p_one_not_sqrt_tight`: explicit i.i.d. geometric-power process
  $X_i = 3^{A_i}$, $Y_i = 3^{B_i}$ with $A_i, B_i \sim \mathrm{Geom}(3/4)$ satisfying
  $X_i, Y_i \ge 1$, `MemLp (X i) 1 μ`, `MemLp (Y i) 1 μ`, uniform `(A2)` Cesàro boundedness for
  $w \equiv 1$ and $p = 1$, and almost sure convergence $S_{xn}/n \to 3$, $S_{yn}/n \to 3$, and
  $c_n \to 1$, yet `¬ MemLp (X 0) 2 μ ∧ ¬ MemLp (Y 0) 2 μ`,
  `¬ IsTightFamily μ atTop (fun n ω ↦ √n * (c_n - 1))`, and
  `¬ IsBigOInProb μ (fun n ω ↦ c_n - 1) (fun n _ ↦ n ^ (-1/2))`.

## Source correspondence

* Section `wedlf`, Subsection 3.2 (`prop:cn_speed`, `arXiv:2511.14812v1`, lines 435–468):
  `exists_exchangeable_cesaro_p_one_not_sqrt_tight`.

## Formalization Notes

In Section 3.2 (`Asymptotic_Equivalence.tex:464–471`, `arXiv:2511.14812v1`, Proposition 1
`prop:cn_speed`), the proof invokes `(A1)` ($\mathbb{E}|X_i|^p < \infty$, $\mathbb{E}|Y_i|^p <
\infty$ for $p > 0$) to apply a conditional central limit theorem and deduce
$c_n - \mu_x / \mu_y = O_p(n^{-1/2})$. For $0 < p < 2$ (here $p = 1$),
`exists_exchangeable_cesaro_p_one_not_sqrt_tight` verifies that `(A1)`–`(A4)` with $w \equiv 1$
and i.i.d. coordinates $\ge 1$ do not imply finite second moments or $c_n - 1 = O_p(n^{-1/2})$.
See `Papers/arxiv_2511_14812/ConvergenceRate.lean` for the repaired finite-second-moment theorem
(`isBigOInProb_sumRatio_sub_of_exchangeable`) and `Papers/arxiv_2511_14812/README.md`
(`## Formalization Notes`, Item 4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Heavy-Tailed `p = 1` Counterexample Without Finite Second Moments (`prop:cn_speed`) -/

section HeavyTailedCounterexample

private def geomThreeFourthsParam : unitInterval :=
  ⟨3 / 4, by norm_num, by norm_num⟩

private lemma geomThreeFourthsParam_ne_zero : geomThreeFourthsParam ≠ 0 := by
  intro h
  have : ((3 / 4 : ℝ)) = 0 := congrArg Subtype.val h
  norm_num at this

private def heavyTailCoordMeasure : Measure (ℕ × ℕ) :=
  (ProbabilityTheory.geometricMeasure geomThreeFourthsParam).prod
    (ProbabilityTheory.geometricMeasure geomThreeFourthsParam)

private instance : IsProbabilityMeasure heavyTailCoordMeasure :=
  inferInstanceAs (IsProbabilityMeasure
    ((ProbabilityTheory.geometricMeasure geomThreeFourthsParam).prod
      (ProbabilityTheory.geometricMeasure geomThreeFourthsParam)))

private def heavyTailMeasure : Measure (ℕ → ℕ × ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ heavyTailCoordMeasure)

private instance : IsProbabilityMeasure heavyTailMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ heavyTailCoordMeasure)))

private def heavyTailX (i : ℕ) (ω : ℕ → ℕ × ℕ) : ℝ := (3 : ℝ) ^ (ω i).1

private def heavyTailY (i : ℕ) (ω : ℕ → ℕ × ℕ) : ℝ := (3 : ℝ) ^ (ω i).2

private lemma measurable_heavyTailX (i : ℕ) : Measurable (heavyTailX i) :=
  Measurable.of_discrete.comp (measurable_fst.comp (measurable_pi_apply i))

private lemma measurable_heavyTailY (i : ℕ) : Measurable (heavyTailY i) :=
  Measurable.of_discrete.comp (measurable_snd.comp (measurable_pi_apply i))

private lemma aemeasurable_finset_sum_ht {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [aemeasurable_const]
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma heavyTail_geom_one_summable :
    Summable (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * (3 : ℝ) ^ k) := by
  have heq : (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * (3 : ℝ) ^ k) =
      fun k : ℕ ↦ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := by
    ext k; simp only [geomThreeFourthsParam]
    rw [mul_comm ((1 - (3 / 4 : ℝ)) ^ k) (3 / 4 : ℝ), mul_assoc, ← mul_pow]; norm_num
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4 : ℝ)

private lemma heavyTail_geom_one_hasSum :
    HasSum (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * (3 : ℝ) ^ k) 3 := by
  have heq : (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * (3 : ℝ) ^ k) =
      fun k : ℕ ↦ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := by
    ext k; simp only [geomThreeFourthsParam]
    rw [mul_comm ((1 - (3 / 4 : ℝ)) ^ k) (3 / 4 : ℝ), mul_assoc, ← mul_pow]; norm_num
  rw [heq]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (3 / 4 : ℝ)
  simpa [show (3 / 4 : ℝ) * (1 - 3 / 4)⁻¹ = 3 by norm_num] using hs

private lemma heavyTail_geom_sq_not_summable :
    ¬ Summable (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2) := by
  intro hsum
  have h0 : Tendsto (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hge : ∀ k : ℕ, (3 / 4 : ℝ) ≤ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
      (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2 := fun k ↦ by
    have heq : (1 - (geomThreeFourthsParam : ℝ)) ^ k * (geomThreeFourthsParam : ℝ) *
        ((3 : ℝ) ^ k) ^ 2 = (3 / 4 : ℝ) * (9 / 4 : ℝ) ^ k := by
      simp only [geomThreeFourthsParam]
      have h9 : ((3 : ℝ) ^ k) ^ 2 = (9 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h9, mul_comm ((1 - (3 / 4 : ℝ)) ^ k) (3 / 4 : ℝ), mul_assoc, ← mul_pow]
      ring
    rw [heq]
    have hpow : (1 : ℝ) ≤ (9 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hlim_ge : (3 / 4 : ℝ) ≤ 0 := by
    have hneg : Tendsto (fun k : ℕ ↦ -((1 - (geomThreeFourthsParam : ℝ)) ^ k *
        (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2)) atTop (𝓝 0) := by
      simpa using h0.neg
    have hle : ∀ k : ℕ, -((1 - (geomThreeFourthsParam : ℝ)) ^ k *
        (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2) ≤ -(3 / 4 : ℝ) := fun k ↦ by
      linarith [hge k]
    linarith [le_of_tendsto hneg (Eventually.of_forall hle)]
  norm_num at hlim_ge

private lemma heavyTail_geom_integral_eq_three :
    ∫ k : ℕ, (3 : ℝ) ^ k ∂ProbabilityTheory.geometricMeasure geomThreeFourthsParam = 3 := by
  have hint : Integrable (fun k : ℕ ↦ (3 : ℝ) ^ k)
      (ProbabilityTheory.geometricMeasure geomThreeFourthsParam) := by
    rw [ProbabilityTheory.integrable_geometricMeasure_iff geomThreeFourthsParam_ne_zero]
    exact heavyTail_geom_one_summable.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
  have hs := ProbabilityTheory.hasSum_integral_geometricMeasure
    geomThreeFourthsParam_ne_zero hint
  exact hs.unique (by simpa [smul_eq_mul] using heavyTail_geom_one_hasSum)

private lemma heavyTail_one_coord_integrable :
    Integrable (fun p : ℕ × ℕ ↦ (3 : ℝ) ^ p.1) heavyTailCoordMeasure ∧
      Integrable (fun p : ℕ × ℕ ↦ (3 : ℝ) ^ p.2) heavyTailCoordMeasure := by
  have h1 : Integrable (fun k : ℕ ↦ (3 : ℝ) ^ k)
      (ProbabilityTheory.geometricMeasure geomThreeFourthsParam) := by
    rw [ProbabilityTheory.integrable_geometricMeasure_iff geomThreeFourthsParam_ne_zero]
    exact heavyTail_geom_one_summable.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
  have hfst : Measure.map Prod.fst heavyTailCoordMeasure =
      ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
    dsimp [heavyTailCoordMeasure]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : Measure.map Prod.snd heavyTailCoordMeasure =
      ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
    dsimp [heavyTailCoordMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact ⟨(integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hfst ▸ h1),
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (hsnd ▸ h1)⟩

private lemma heavyTail_coord_integrals :
    (∫ p : ℕ × ℕ, (3 : ℝ) ^ p.1 ∂heavyTailCoordMeasure = 3) ∧
      (∫ p : ℕ × ℕ, (3 : ℝ) ^ p.2 ∂heavyTailCoordMeasure = 3) := by
  have hfst : Measure.map Prod.fst heavyTailCoordMeasure =
      ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
    dsimp [heavyTailCoordMeasure]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : Measure.map Prod.snd heavyTailCoordMeasure =
      ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
    dsimp [heavyTailCoordMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hf := integral_map measurable_fst.aemeasurable
    (Measurable.of_discrete (f := fun k : ℕ ↦ (3 : ℝ) ^ k)).aestronglyMeasurable
    (μ := heavyTailCoordMeasure)
  have hs := integral_map measurable_snd.aemeasurable
    (Measurable.of_discrete (f := fun k : ℕ ↦ (3 : ℝ) ^ k)).aestronglyMeasurable
    (μ := heavyTailCoordMeasure)
  rw [hfst, heavyTail_geom_integral_eq_three] at hf
  rw [hsnd, heavyTail_geom_integral_eq_three] at hs
  exact ⟨hf.symm, hs.symm⟩

private lemma geomThreeFourths_tail_prob (m : ℕ) :
    (ProbabilityTheory.geometricMeasure geomThreeFourthsParam {k : ℕ | m ≤ k}).toReal =
      (1 / 4 : ℝ) ^ m := by
  have hcomp : ({k : ℕ | k < m} : Set ℕ) = ({k : ℕ | m ≤ k} : Set ℕ)ᶜ := by
    ext k; simp [not_le]
  have hsum := measure_add_measure_compl
    (s := ({k : ℕ | m ≤ k} : Set ℕ)) MeasurableSet.of_discrete
    (μ := ProbabilityTheory.geometricMeasure geomThreeFourthsParam)
  rw [measure_univ, ← hcomp] at hsum
  have hadd_real :
      (ProbabilityTheory.geometricMeasure geomThreeFourthsParam {k : ℕ | m ≤ k}).toReal +
      (ProbabilityTheory.geometricMeasure geomThreeFourthsParam {k : ℕ | k < m}).toReal = 1 := by
    have h := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  have h2 : (ProbabilityTheory.geometricMeasure geomThreeFourthsParam {k : ℕ | k < m}).toReal =
      1 - (1 / 4 : ℝ) ^ m := by
    have hset : ({k : ℕ | k < m} : Set ℕ) = ⋃ k ∈ Finset.range m, ({k} : Set ℕ) := by
      ext k; simp
    rw [hset, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    have hterm : ∀ k : ℕ,
        (ProbabilityTheory.geometricMeasure geomThreeFourthsParam {k}).toReal =
          (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      rw [← measureReal_def,
        ProbabilityTheory.geometricMeasure_real_singleton geomThreeFourthsParam_ne_zero k]
      simp only [geomThreeFourthsParam]
      ring
    simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    ring
  linarith

private lemma heavyTail_tail_prob (m : ℕ) :
    (heavyTailMeasure {ω | (3 : ℝ) ^ m ≤ heavyTailX 0 ω}).toReal = (1 / 4 : ℝ) ^ m := by
  have h1 : {ω : ℕ → ℕ × ℕ | (3 : ℝ) ^ m ≤ heavyTailX 0 ω} =
      (fun ω : ℕ → ℕ × ℕ ↦ ω 0) ⁻¹' (Prod.fst ⁻¹' {k : ℕ | m ≤ k}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, heavyTailX]
    exact ⟨fun h ↦ by
      by_contra hlt; push Not at hlt
      have hpow : (3 : ℝ) ^ (ω 0).1 < (3 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) hlt
      linarith, fun h ↦ pow_le_pow_right₀ (by norm_num) h⟩
  rw [h1, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]
  have hid : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω 0) heavyTailMeasure = heavyTailCoordMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ heavyTailCoordMeasure) 0
  rw [hid]
  dsimp only [heavyTailCoordMeasure]
  rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete,
    Measure.map_fst_prod, measure_univ, one_smul]
  exact geomThreeFourths_tail_prob m

private lemma heavyTail_le_threshold_prob (n : ℕ) (M : ℝ) :
    (heavyTailMeasure {ω | ∀ j ∈ Finset.range n, M ≤ heavyTailX j ω → False}).toReal =
      (1 - (heavyTailMeasure {ω | M ≤ heavyTailX 0 ω}).toReal) ^ n := by
  have hind : iIndepFun (fun i (ω : ℕ → ℕ × ℕ) ↦ heavyTailX i ω) heavyTailMeasure :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ heavyTailCoordMeasure)).comp
      (fun _ (p : ℕ × ℕ) ↦ (3 : ℝ) ^ p.1) fun _ ↦ Measurable.of_discrete.comp measurable_fst
  have hset : {ω : ℕ → ℕ × ℕ | ∀ j ∈ Finset.range n, M ≤ heavyTailX j ω → False} =
      ⋂ j ∈ Finset.range n, (heavyTailX j) ⁻¹' (Set.Ici M)ᶜ := by
    ext ω; simp
  rw [hset]
  have hind_sets :
      heavyTailMeasure (⋂ j ∈ Finset.range n, (heavyTailX j) ⁻¹' (Set.Ici M)ᶜ) =
        ∏ j ∈ Finset.range n, heavyTailMeasure ((heavyTailX j) ⁻¹' (Set.Ici M)ᶜ) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range n)
      (sets := fun _ ↦ (Set.Ici M)ᶜ) (fun _ _ ↦ measurableSet_Ici.compl)
  rw [hind_sets, ENNReal.toReal_prod]
  have hid : ∀ j ∈ Finset.range n,
      (heavyTailMeasure ((heavyTailX j) ⁻¹' (Set.Ici M)ᶜ)).toReal =
        1 - (heavyTailMeasure {ω | M ≤ heavyTailX 0 ω}).toReal := fun j _ ↦ by
    have heq_j : (heavyTailX j) ⁻¹' (Set.Ici M)ᶜ = ({ω | M ≤ heavyTailX j ω} : Set _)ᶜ := rfl
    have hid_j : IdentDistrib (heavyTailX j) (heavyTailX 0) heavyTailMeasure heavyTailMeasure :=
      (Measure.identDistrib_eval_infinitePi heavyTailCoordMeasure j 0).comp
        (Measurable.of_discrete.comp measurable_fst)
    have hm_eq : heavyTailMeasure {ω | M ≤ heavyTailX j ω} =
        heavyTailMeasure {ω | M ≤ heavyTailX 0 ω} :=
      hid_j.measure_mem_eq measurableSet_Ici
    have hle1 : heavyTailMeasure {ω | M ≤ heavyTailX 0 ω} ≤ 1 := by
      calc heavyTailMeasure {ω | M ≤ heavyTailX 0 ω}
          ≤ heavyTailMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hcompl : heavyTailMeasure (heavyTailX j ⁻¹' (Set.Ici M)ᶜ) =
        1 - heavyTailMeasure {ω | M ≤ heavyTailX 0 ω} := by
      have hm_meas : MeasurableSet {ω : ℕ → ℕ × ℕ | M ≤ heavyTailX j ω} :=
        (measurable_heavyTailX j) measurableSet_Ici
      calc heavyTailMeasure (heavyTailX j ⁻¹' (Set.Ici M)ᶜ)
          = heavyTailMeasure ({ω : ℕ → ℕ × ℕ | M ≤ heavyTailX j ω}ᶜ) := by rw [heq_j]
        _ = heavyTailMeasure Set.univ - heavyTailMeasure {ω | M ≤ heavyTailX j ω} :=
            measure_compl hm_meas (measure_ne_top _ _)
        _ = 1 - heavyTailMeasure {ω | M ≤ heavyTailX 0 ω} := by rw [measure_univ, hm_eq]
    have htoReal : (heavyTailMeasure (heavyTailX j ⁻¹' (Set.Ici M)ᶜ)).toReal =
        (1 - heavyTailMeasure {ω | M ≤ heavyTailX 0 ω}).toReal :=
      congrArg ENNReal.toReal hcompl
    rw [htoReal, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [Finset.prod_congr rfl hid, Finset.prod_const, Finset.card_range]

private lemma heavyTail_not_memLp_two :
    ¬ MemLp (heavyTailX 0) 2 heavyTailMeasure ∧ ¬ MemLp (heavyTailY 0) 2 heavyTailMeasure := by
  have hnotX : ¬ MemLp (heavyTailX 0) 2 heavyTailMeasure := by
    intro hmem
    have hsq : Integrable (fun ω ↦ (heavyTailX 0 ω) ^ 2) heavyTailMeasure :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hcoord : Integrable (fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.1) ^ 2) heavyTailCoordMeasure := by
      have hid : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω 0) heavyTailMeasure =
          heavyTailCoordMeasure := Measure.infinitePi_map_eval _ 0
      have hsq' : Integrable ((fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.1) ^ 2) ∘
          (fun ω : ℕ → ℕ × ℕ ↦ ω 0)) heavyTailMeasure := by
        simpa [Function.comp_def, heavyTailX] using hsq
      have hm_p : Measurable (fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.1) ^ 2) := Measurable.of_discrete
      rw [← hid]
      exact (integrable_map_measure hm_p.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr hsq'
    have hfst : Integrable (fun k : ℕ ↦ ((3 : ℝ) ^ k) ^ 2)
        (ProbabilityTheory.geometricMeasure geomThreeFourthsParam) := by
      have hmap : Measure.map Prod.fst heavyTailCoordMeasure =
          ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
        dsimp [heavyTailCoordMeasure]
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← hmap, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        measurable_fst.aemeasurable]
      exact hcoord
    rw [ProbabilityTheory.integrable_geometricMeasure_iff geomThreeFourthsParam_ne_zero] at hfst
    have hsum : Summable (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
        (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2) := by
      refine hfst.congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact heavyTail_geom_sq_not_summable hsum
  have hnotY : ¬ MemLp (heavyTailY 0) 2 heavyTailMeasure := by
    intro hmem
    have hsq : Integrable (fun ω ↦ (heavyTailY 0 ω) ^ 2) heavyTailMeasure :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hcoord : Integrable (fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.2) ^ 2) heavyTailCoordMeasure := by
      have hid : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω 0) heavyTailMeasure =
          heavyTailCoordMeasure := Measure.infinitePi_map_eval _ 0
      have hsq' : Integrable ((fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.2) ^ 2) ∘
          (fun ω : ℕ → ℕ × ℕ ↦ ω 0)) heavyTailMeasure := by
        simpa [Function.comp_def, heavyTailY] using hsq
      have hm_p : Measurable (fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.2) ^ 2) := Measurable.of_discrete
      rw [← hid]
      exact (integrable_map_measure hm_p.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr hsq'
    have hsnd : Integrable (fun k : ℕ ↦ ((3 : ℝ) ^ k) ^ 2)
        (ProbabilityTheory.geometricMeasure geomThreeFourthsParam) := by
      have hmap : Measure.map Prod.snd heavyTailCoordMeasure =
          ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
        dsimp [heavyTailCoordMeasure]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [← hmap, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        measurable_snd.aemeasurable]
      exact hcoord
    rw [ProbabilityTheory.integrable_geometricMeasure_iff geomThreeFourthsParam_ne_zero] at hsnd
    have hsum : Summable (fun k : ℕ ↦ (1 - (geomThreeFourthsParam : ℝ)) ^ k *
        (geomThreeFourthsParam : ℝ) * ((3 : ℝ) ^ k) ^ 2) := by
      refine hsnd.congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact heavyTail_geom_sq_not_summable hsum
  exact ⟨hnotX, hnotY⟩

private lemma heavyTail_cesaro_bdd_p_one :
    ∃ M > (0 : ℝ), ∀ᵐ ω ∂heavyTailMeasure,
      (∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) ≤ M) ∧
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|heavyTailX i ω| + |heavyTailY i ω|) ≤ M) ∧
      (∀ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∀ A ⊆ Finset.range n, δ * (n : ℝ) ≤ (A.card : ℝ) →
          (A.card : ℝ)⁻¹ * ∑ i ∈ A, (|heavyTailX i ω| + |heavyTailY i ω|) ≤ C) := by
  have hsllnX := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
    heavyTail_one_coord_integrable.1
  have hsllnY := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
    heavyTail_one_coord_integrable.2
  rw [heavyTail_coord_integrals.1] at hsllnX
  rw [heavyTail_coord_integrals.2] at hsllnY
  refine ⟨7, by norm_num, ?_⟩
  filter_upwards [hsllnX, hsllnY] with ω hX hY
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|heavyTailX i ω| + |heavyTailY i ω|))
      atTop (𝓝 6) := by
    have h6 : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, heavyTailX i ω +
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, heavyTailY i ω) atTop (𝓝 6) := by
      have hX' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, heavyTailX i ω)
          atTop (𝓝 3) := hX.congr fun n ↦ by simp [heavyTailX, smul_eq_mul]
      have hY' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, heavyTailY i ω)
          atTop (𝓝 3) := hY.congr fun n ↦ by simp [heavyTailY, smul_eq_mul]
      simpa [show (3 : ℝ) + 3 = 6 by norm_num] using hX'.add hY'
    refine h6.congr fun n ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXi : (0 : ℝ) ≤ heavyTailX i ω := pow_nonneg (by norm_num) _
    have hYi : (0 : ℝ) ≤ heavyTailY i ω := pow_nonneg (by norm_num) _
    rw [abs_of_nonneg hXi, abs_of_nonneg hYi]
  have h_ev7 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|heavyTailX i ω| + |heavyTailY i ω|) ≤ 7 :=
    ((tendsto_order.mp hsum_lim).2 7 (by norm_num)).mono fun _ h ↦ h.le
  refine ⟨?_, h_ev7, fun δ hδ ↦ ⟨7 / δ, div_pos (by norm_num) hδ, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [hn0]
  · filter_upwards [eventually_gt_atTop 0, h_ev7] with n hn h7 A hA_sub hA_card
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hδn_pos : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
    have hsum_range :
        ∑ i ∈ Finset.range n, (|heavyTailX i ω| + |heavyTailY i ω|) ≤ 7 * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h7 hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at hmul
    have hsum_A : ∑ i ∈ A, (|heavyTailX i ω| + |heavyTailY i ω|) ≤ 7 * (n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦
        add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hsum_range
    calc (A.card : ℝ)⁻¹ * ∑ i ∈ A, (|heavyTailX i ω| + |heavyTailY i ω|)
        ≤ (δ * (n : ℝ))⁻¹ * (7 * (n : ℝ)) :=
          mul_le_mul (inv_anti₀ hδn_pos hA_card) hsum_A
            (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
            (inv_nonneg.mpr hδn_pos.le)
      _ = 7 / δ := by field_simp [hδ.ne', hn_pos.ne']

private lemma and_not_isBigOInProb_of_not_isTightFamily {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ}
    (h : ¬ ProbabilityTheory.IsTightFamily μ atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * Z n ω)) :
    ¬ ProbabilityTheory.IsTightFamily μ atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * Z n ω) ∧
    ¬ IsBigOInProb μ Z (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨h, fun hbigO ↦ h ?_⟩
  have htight := (isBigOInProb_const_iff_isTightFamily
    ((eventually_gt_atTop 0).mono fun n hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp hbigO
  refine htight.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, inv_inv, ← Real.sqrt_eq_rpow]

/-- **Heavy-Tailed Standing-Assumption Counterexample (`p = 1`)**:
there exist a probability space `(Ω, μ)` and a bivariate exchangeable (in fact i.i.d.) process
`(X, Y)` with strictly positive coordinates $X_i(\omega), Y_i(\omega) \ge 1$ for all `i, ω`,
satisfying all of `(A1)`–`(A4)` (`MemLp (X i) 1 μ`, `MemLp (Y i) 1 μ`, uniform Cesàro boundedness
with $w \equiv 1$ and $p = 1$, and almost sure sample-mean convergence
$S_{xn}/n \to 3, S_{yn}/n \to 3$), such that:
1. $X_0$ and $Y_0$ fail to have finite second moments (`¬ MemLp (X 0) 2 μ ∧ ¬ MemLp (Y 0) 2 μ`),
2. $c_n - 1 \to 0$ almost surely, yet
3. $\sqrt{n}(c_n - 1)$ is **not** stochastically bounded (`¬ IsTightFamily`) and
   $c_n - 1$ is **not** $O_p(n^{-1/2})$ (`¬ IsBigOInProb`). -/
theorem exists_exchangeable_cesaro_p_one_not_sqrt_tight :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ),
      TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)) ∧
      (∀ i : ℕ, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i ω, 1 ≤ X i ω ∧ 1 ≤ Y i ω) ∧
      (∀ i : ℕ, MemLp (X i) 1 μ ∧ MemLp (Y i) 1 μ) ∧
      (∃ M > (0 : ℝ), ∀ᵐ ω ∂μ,
        (∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) ≤ M) ∧
        (∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|X i ω| + |Y i ω|) ≤ M) ∧
        (∀ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
          ∀ A ⊆ Finset.range n, δ * (n : ℝ) ≤ (A.card : ℝ) →
            (A.card : ℝ)⁻¹ * ∑ i ∈ A, (|X i ω| + |Y i ω|) ≤ C)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 3) ∧
        Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 3)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sumRatio X Y n ω) atTop (𝓝 1)) ∧
      (¬ MemLp (X 0) 2 μ ∧ ¬ MemLp (Y 0) 2 μ) ∧
      ¬ ProbabilityTheory.IsTightFamily μ atTop
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (sumRatio X Y n ω - 1)) ∧
      ¬ IsBigOInProb μ (fun n ω ↦ sumRatio X Y n ω - 1)
        (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨ℕ → ℕ × ℕ, inferInstance, heavyTailMeasure, inferInstance, heavyTailX, heavyTailY,
    ?_, fun i ↦ ⟨measurable_heavyTailX i, measurable_heavyTailY i⟩, ?_, ?_,
    heavyTail_cesaro_bdd_p_one, ?_, ?_, heavyTail_not_memLp_two,
    and_not_isBigOInProb_of_not_isTightFamily ?_⟩
  · have hiid := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ heavyTailCoordMeasure)
    have hmap : Measurable (fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.1, (3 : ℝ) ^ p.2)) :=
      Measurable.of_discrete
    have hiid' := hiid.comp (fun _ ↦ fun p : ℕ × ℕ ↦ ((3 : ℝ) ^ p.1, (3 : ℝ) ^ p.2)) fun _ ↦ hmap
    have hid' : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → ℕ × ℕ ↦ (heavyTailX i ω, heavyTailY i ω))
        (fun ω ↦ (heavyTailX 0 ω, heavyTailY 0 ω)) heavyTailMeasure heavyTailMeasure := fun i ↦
      (Measure.identDistrib_eval_infinitePi heavyTailCoordMeasure i 0).comp hmap
    exact TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib hiid' hid'
  · intro i ω
    exact ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  · intro i
    have hX : Integrable (heavyTailX i) heavyTailMeasure := by
      have hid : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω i) heavyTailMeasure =
          heavyTailCoordMeasure := Measure.infinitePi_map_eval _ i
      have h1 := heavyTail_one_coord_integrable.1
      rw [← hid] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp h1
    have hY : Integrable (heavyTailY i) heavyTailMeasure := by
      have hid : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω i) heavyTailMeasure =
          heavyTailCoordMeasure := Measure.infinitePi_map_eval _ i
      have h2 := heavyTail_one_coord_integrable.2
      rw [← hid] at h2
      exact (integrable_map_measure h2.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp h2
    exact ⟨memLp_one_iff_integrable.mpr hX, memLp_one_iff_integrable.mpr hY⟩
  · have hsllnX := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
      heavyTail_one_coord_integrable.1
    have hsllnY := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
      heavyTail_one_coord_integrable.2
    rw [heavyTail_coord_integrals.1] at hsllnX
    rw [heavyTail_coord_integrals.2] at hsllnY
    filter_upwards [hsllnX, hsllnY] with ω hX hY
    exact ⟨hX.congr fun n ↦ by simp [partialSum_def, heavyTailX, smul_eq_mul, div_eq_inv_mul],
      hY.congr fun n ↦ by simp [partialSum_def, heavyTailY, smul_eq_mul, div_eq_inv_mul]⟩
  · have hsllnX := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
      heavyTail_one_coord_integrable.1
    have hsllnY := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
      heavyTail_one_coord_integrable.2
    rw [heavyTail_coord_integrals.1] at hsllnX
    rw [heavyTail_coord_integrals.2] at hsllnY
    filter_upwards [hsllnX, hsllnY] with ω hX hY
    have hX' : Tendsto (fun n : ℕ ↦ partialSum heavyTailX n ω / (n : ℝ)) atTop (𝓝 3) :=
      hX.congr fun n ↦ by simp [partialSum_def, heavyTailX, smul_eq_mul, div_eq_inv_mul]
    have hY' : Tendsto (fun n : ℕ ↦ partialSum heavyTailY n ω / (n : ℝ)) atTop (𝓝 3) :=
      hY.congr fun n ↦ by simp [partialSum_def, heavyTailY, smul_eq_mul, div_eq_inv_mul]
    simpa [div_self (by norm_num : (3 : ℝ) ≠ 0)] using
      tendsto_sumRatio_of_tendsto_means hX' hY' (by norm_num)
  · intro htight
    obtain ⟨M, hM_nn, hEv⟩ :=
      (ProbabilityTheory.isTightFamily_def heavyTailMeasure atTop
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (sumRatio heavyTailX heavyTailY n ω - 1)) ▸
        htight) (1 / 32 : ℝ) (by norm_num)
    rw [eventually_atTop] at hEv
    obtain ⟨N₀, hN₀⟩ := hEv
    have hSn_prob : ∀ᶠ m : ℕ in atTop,
        (heavyTailMeasure {ω | partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ) ≤ 4}).toReal ≥
          (31 / 32 : ℝ) := by
      have hconv : TendstoInMeasure heavyTailMeasure
          (fun m : ℕ ↦ fun ω ↦ partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ))
          atTop (fun _ ↦ (3 : ℝ)) := by
        have hY_meas : ∀ n, AEStronglyMeasurable
            (fun ω ↦ partialSum heavyTailY n ω / (n : ℝ)) heavyTailMeasure := fun n ↦
          ((aemeasurable_finset_sum_ht (Finset.range n) (fun j ω ↦ heavyTailY j ω)
            fun j _ ↦ (measurable_heavyTailY j).aemeasurable).div_const _).aestronglyMeasurable
        have hsllnY := TauCeti.Probability.strong_law_ae_infinitePi heavyTailCoordMeasure
          heavyTail_one_coord_integrable.2
        rw [heavyTail_coord_integrals.2] at hsllnY
        have htm : TendstoInMeasure heavyTailMeasure
            (fun n : ℕ ↦ fun ω ↦ partialSum heavyTailY n ω / (n : ℝ)) atTop (fun _ ↦ (3 : ℝ)) :=
          tendstoInMeasure_of_tendsto_ae hY_meas (hsllnY.mono fun ω hω ↦
            hω.congr fun n ↦ by simp [partialSum_def, heavyTailY, smul_eq_mul, div_eq_inv_mul])
        exact htm.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦
          le_trans ha (le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4)))⟩)
      have hlt :=
        (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hconv) 1 zero_lt_one))
          (ENNReal.ofReal (1 / 32 : ℝ)) (by simp)
      refine hlt.mono fun m hm ↦ ?_
      have hsub : {ω | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)} ⊆
          {ω | (1 : ℝ) ≤ ‖partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ) - 3‖} :=
        fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
          rw [abs_of_pos (by linarith)]
          linarith
      have hcompl :
          heavyTailMeasure {ω | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)} ≤
            ENNReal.ofReal (1 / 32 : ℝ) :=
        (measure_mono hsub).trans hm
      have hmeas_set : MeasurableSet
          {ω : ℕ → ℕ × ℕ | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)} := by
        have hm_fn : Measurable (fun ω ↦ partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)) :=
          (Finset.measurable_sum _ fun j _ ↦ measurable_heavyTailY j).div_const _
        exact hm_fn measurableSet_Ioi
      have heq_c : {ω : ℕ → ℕ × ℕ | partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ) ≤ 4} =
          ({ω : ℕ → ℕ × ℕ | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)})ᶜ := by
        ext ω; simp [not_lt]
      have hle1 :
          heavyTailMeasure {ω | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)} ≤
            1 := by
        calc heavyTailMeasure {ω | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)}
            ≤ heavyTailMeasure Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      rw [heq_c, measure_compl hmeas_set (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
      have hle_toReal :
          (heavyTailMeasure
            {ω | 4 < partialSum heavyTailY (4 ^ m) ω / ((4 ^ m : ℕ) : ℝ)}).toReal ≤ 1 / 32 :=
        ENNReal.toReal_le_of_le_ofReal (by norm_num) hcompl
      linarith
    have hpow_lim : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
      ((hSn_prob.and (eventually_ge_atTop (max 1 N₀))).and
        (tendsto_atTop.mp hpow_lim (8 * M + 4)))
    have hm_ge1 : 1 ≤ m₀ := le_trans (le_max_left 1 N₀) (hm₀ m₀ le_rfl).1.2
    have hm_geN₀ : N₀ ≤ m₀ := le_trans (le_max_right 1 N₀) (hm₀ m₀ le_rfl).1.2
    have h4m_geN₀ : N₀ ≤ 4 ^ m₀ :=
      le_trans hm_geN₀ (le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4)))
    have hSY_prob := (hm₀ m₀ le_rfl).1.1
    have hratio_gt := (hm₀ m₀ le_rfl).2
    set n : ℕ := 4 ^ m₀
    have hn_ge4 : 4 ≤ n := by
      have : 4 ^ 1 ≤ 4 ^ m₀ := Nat.pow_le_pow_right (by norm_num) hm_ge1
      simpa [n] using this
    have hn_pos : 0 < n := by positivity
    set K : ℝ := 4 * M * (2 : ℝ) ^ m₀
    have hK_nn : 0 ≤ K := by positivity
    have h3m_gt : (3 : ℝ) ^ m₀ > 2 * K + 3 := by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
      have h32 : (8 * M + 4) * (2 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ m₀ := by
        have hmul := mul_le_mul_of_nonneg_right hratio_gt h2m_pos.le
        rwa [div_pow, div_mul_cancel₀ _ h2m_pos.ne'] at hmul
      have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m₀ := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_ge1
      dsimp only [K]; nlinarith
    have htight_n : (heavyTailMeasure
        {ω | M < ‖Real.sqrt (n : ℝ) * (sumRatio heavyTailX heavyTailY n ω - 1)‖}).toReal ≤
        1 / 32 := by
      have h1 := hN₀ n h4m_geN₀
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h1
    let G : Set (ℕ → ℕ × ℕ) :=
      {ω | |partialSum heavyTailX n ω - partialSum heavyTailY n ω| ≤ K}
    have hG_compl_le : (heavyTailMeasure Gᶜ).toReal ≤ 1 / 16 := by
      have hsub : Gᶜ ⊆
          {ω | M < ‖Real.sqrt (n : ℝ) * (sumRatio heavyTailX heavyTailY n ω - 1)‖} ∪
          {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, Real.norm_eq_abs] at hnot
        have hle_M := hnot.1
        have hle_4 := hnot.2
        have hSY_pos : 0 < partialSum heavyTailY n ω :=
          partialSum_pos_of_pos hn_pos fun j _ ↦ by
            have : (1 : ℝ) ≤ heavyTailY j ω := one_le_pow₀ (by norm_num)
            linarith
        have hsqrt_n : Real.sqrt (n : ℝ) = (2 : ℝ) ^ m₀ := by
          have h4n : (n : ℝ) = ((2 : ℝ) ^ m₀) ^ 2 := by
            dsimp only [n]; push_cast
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4n, Real.sqrt_sq (by positivity)]
        have hSY_le : partialSum heavyTailY n ω ≤ 4 * ((2 : ℝ) ^ m₀) ^ 2 := by
          have h1 : partialSum heavyTailY n ω ≤ 4 * (n : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hle_4
          have h4n : (n : ℝ) = ((2 : ℝ) ^ m₀) ^ 2 := by
            dsimp only [n]; push_cast
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          linarith
        have hratio_eq : sumRatio heavyTailX heavyTailY n ω - 1 =
            (partialSum heavyTailX n ω - partialSum heavyTailY n ω) /
              partialSum heavyTailY n ω := by
          simp only [sumRatio_def]; field_simp [hSY_pos.ne']
        have hdiff_le : |partialSum heavyTailX n ω - partialSum heavyTailY n ω| ≤ K := by
          have h1 : (2 : ℝ) ^ m₀ *
              (|partialSum heavyTailX n ω - partialSum heavyTailY n ω| /
                partialSum heavyTailY n ω) ≤ M := by
            simpa only [hsqrt_n, hratio_eq, abs_mul, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₀),
              abs_of_pos hSY_pos] using hle_M
          have h2 : |partialSum heavyTailX n ω - partialSum heavyTailY n ω| ≤
              M * (partialSum heavyTailY n ω / (2 : ℝ) ^ m₀) := by
            rw [← mul_div_assoc, div_le_iff₀ hSY_pos] at h1
            have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
            rw [mul_div_assoc', le_div_iff₀ h2m_pos]
            linarith
          have h3 : partialSum heavyTailY n ω / (2 : ℝ) ^ m₀ ≤ 4 * (2 : ℝ) ^ m₀ := by
            rw [div_le_iff₀ (by positivity)]
            linarith [sq ((2 : ℝ) ^ m₀)]
          exact h2.trans (by
            calc M * (partialSum heavyTailY n ω / (2 : ℝ) ^ m₀)
                ≤ M * (4 * (2 : ℝ) ^ m₀) := mul_le_mul_of_nonneg_left h3 hM_nn
              _ = K := by dsimp only [K]; ring)
        exact hω hdiff_le
      have hY_gt4 : (heavyTailMeasure {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)}).toReal ≤
          1 / 32 := by
        have hmeas_set : MeasurableSet
            {ω : ℕ → ℕ × ℕ | 4 < partialSum heavyTailY n ω / (n : ℝ)} :=
          ((Finset.measurable_sum _ fun j _ ↦ measurable_heavyTailY j).div_const _)
            measurableSet_Ioi
        have heq_c : {ω : ℕ → ℕ × ℕ | partialSum heavyTailY n ω / (n : ℝ) ≤ 4} =
            ({ω : ℕ → ℕ × ℕ | 4 < partialSum heavyTailY n ω / (n : ℝ)})ᶜ := by
          ext ω; simp [not_lt]
        have hle1 : heavyTailMeasure {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)} ≤ 1 := by
          calc heavyTailMeasure {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)}
              ≤ heavyTailMeasure Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        rw [heq_c, measure_compl hmeas_set (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one] at hSY_prob
        linarith
      have hmu_le : heavyTailMeasure Gᶜ ≤
          heavyTailMeasure
            {ω | M < ‖Real.sqrt (n : ℝ) * (sumRatio heavyTailX heavyTailY n ω - 1)‖} +
          heavyTailMeasure {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have htoReal_le : (heavyTailMeasure Gᶜ).toReal ≤
          (heavyTailMeasure
            {ω | M < ‖Real.sqrt (n : ℝ) * (sumRatio heavyTailX heavyTailY n ω - 1)‖}).toReal +
          (heavyTailMeasure {ω | 4 < partialSum heavyTailY n ω / (n : ℝ)}).toReal := by
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          measure_ne_top _ _⟩) hmu_le
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      linarith
    have hHn_ge : (1 / 4 : ℝ) ≤
        (heavyTailMeasure
          {ω | ∀ j ∈ Finset.range n, (3 : ℝ) ^ m₀ ≤ heavyTailX j ω → False}).toReal := by
      rw [heavyTail_le_threshold_prob, heavyTail_tail_prob]
      have hinv : (1 - (1 / 4 : ℝ) ^ m₀) ^ n = ((1 + 1 / ((n : ℝ) - 1)) ^ n)⁻¹ := by
        have h4n : (1 / 4 : ℝ) ^ m₀ = 1 / (n : ℝ) := by
          dsimp only [n]; rw [one_div, inv_pow, one_div]; push_cast; rfl
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
          linarith
        rw [h4n, ← inv_pow]
        congr 1
        have hn1_sub : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn1_sub, hn_ne]
        ring
      have hpow_le : (1 + 1 / ((n : ℝ) - 1)) ^ n ≤ 4 := by
        have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have h1 : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
          have hexp : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
            simpa [add_comm] using Real.add_one_le_exp (1 / ((n : ℝ) - 1))
          calc (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1)
              ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 1) :=
                pow_le_pow_left₀ (by positivity) hexp _
            _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                field_simp [hn1_pos.ne']
        have h2 : 1 + 1 / ((n : ℝ) - 1) ≤ (4 / 3 : ℝ) := by
          have : 1 / ((n : ℝ) - 1) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h3 : (1 + 1 / ((n : ℝ) - 1)) ^ n =
            (1 + 1 / ((n : ℝ) - 1)) * (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) := by
          have hn_eq : n = (n - 1) + 1 := by omega
          calc (1 + 1 / ((n : ℝ) - 1)) ^ n
              = (1 + 1 / ((n : ℝ) - 1)) ^ ((n - 1) + 1) := by rw [← hn_eq]
            _ = (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) * (1 + 1 / ((n : ℝ) - 1)) := pow_succ _ _
            _ = (1 + 1 / ((n : ℝ) - 1)) * (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) := mul_comm _ _
        rw [h3]
        calc (1 + 1 / ((n : ℝ) - 1)) * (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1)
            ≤ (4 / 3 : ℝ) * Real.exp 1 :=
              mul_le_mul h2 h1 (by positivity) (by norm_num)
          _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
      rw [hinv, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      have hbase_pos : 0 < 1 + 1 / ((n : ℝ) - 1) := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        positivity
      exact (inv_le_inv₀ (by positivity) (pow_pos hbase_pos n)).mpr hpow_le
    let H : ℕ → Set (ℕ → ℕ × ℕ) := fun k ↦
      {ω | ∀ j ∈ Finset.range k, (3 : ℝ) ^ m₀ ≤ heavyTailX j ω → False}
    let S_minus : ℕ → (ℕ → ℕ × ℕ) → ℝ := fun k ω ↦
      ∑ j ∈ (Finset.range n).erase k, heavyTailX j ω - partialSum heavyTailY n ω
    let D : ℕ → Set (ℕ → ℕ × ℕ) := fun k ↦
      H k ∩ {ω | -K - 3 ≤ S_minus k ω ∧ S_minus k ω ≤ K - 1}
    let E : ℕ → Set (ℕ → ℕ × ℕ) := fun k ↦
      D k ∩ {ω | (3 : ℝ) ^ m₀ ≤ heavyTailX k ω}
    have hD_meas : ∀ k : ℕ, MeasurableSet (D k) := fun k ↦ by
      have hH : MeasurableSet (H k) := by
        rw [show H k = ⋂ j ∈ Finset.range k, {ω | ¬ (3 : ℝ) ^ m₀ ≤ heavyTailX j ω} by
          ext ω; simp [H]]
        exact MeasurableSet.biInter (Finset.range k).countable_toSet fun j _ ↦
          ((measurable_heavyTailX j) measurableSet_Ici).compl
      have hSm : Measurable (S_minus k) :=
        (Finset.measurable_sum _ fun j _ ↦ measurable_heavyTailX j).sub
          (Finset.measurable_sum _ fun j _ ↦ measurable_heavyTailY j)
      exact hH.inter ((hSm measurableSet_Ici).inter (hSm measurableSet_Iic))
    have hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂) := by
      have haux : ∀ k₁ k₂ : ℕ, k₁ < k₂ → Disjoint (E k₁) (E k₂) := fun k₁ k₂ hlt ↦ by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact h2.1.1 k₁ (Finset.mem_range.mpr hlt) h1.2
      intro k₁ k₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux k₁ k₂ hlt
      · exact (haux k₂ k₁ hgt).symm
    have hE_disj_G : ∀ k ∈ Finset.range n, Disjoint (E k) G := fun k hk ↦ by
      rw [Set.disjoint_left]
      intro ω hE hG
      have hsum_eq : partialSum heavyTailX n ω - partialSum heavyTailY n ω =
          heavyTailX k ω + S_minus k ω := by
        dsimp only [S_minus]
        rw [partialSum_def, ← Finset.add_sum_erase _ _ hk]
        ring
      have hle_K : |heavyTailX k ω + S_minus k ω| ≤ K := by rwa [← hsum_eq]
      have hXk : (3 : ℝ) ^ m₀ ≤ heavyTailX k ω := hE.2
      have hSm : -K - 3 ≤ S_minus k ω := hE.1.2.1
      have hle_right : heavyTailX k ω + S_minus k ω ≤ K := (abs_le.mp hle_K).2
      linarith
    have hE_prob : ∀ k ∈ Finset.range n,
        (heavyTailMeasure (E k)).toReal ≥ (1 / 4 : ℝ) ^ m₀ * (1 / 8 : ℝ) := fun k hk ↦ by
      let f₁ : (ℕ → ℕ × ℕ) → ℕ := fun ω ↦ (ω k).1
      let f₂ : (ℕ → ℕ × ℕ) → ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) :=
        fun ω ↦ ((ω k).2, ({k}ᶜ : Set ℕ).domRestrict ω)
      have hf₁_meas : Measurable f₁ := measurable_fst.comp (measurable_pi_apply k)
      have hf₂_meas : Measurable f₂ :=
        (measurable_snd.comp (measurable_pi_apply k)).prodMk (Set.measurable_restrict _)
      have hcoord_prod : heavyTailMeasure.map (fun ω ↦ (f₁ ω, f₂ ω)) =
          (ProbabilityTheory.geometricMeasure geomThreeFourthsParam).prod
            ((ProbabilityTheory.geometricMeasure geomThreeFourthsParam).prod
              (Measure.infinitePi fun _ : ↥({k}ᶜ : Set ℕ) ↦ heavyTailCoordMeasure)) := by
        have hdom : heavyTailMeasure.map (fun ω : ℕ → ℕ × ℕ ↦
            (({k} : Set ℕ).domRestrict ω, ({k}ᶜ : Set ℕ).domRestrict ω)) =
            (Measure.infinitePi fun _ : ↥({k} : Set ℕ) ↦ heavyTailCoordMeasure).prod
              (Measure.infinitePi fun _ : ↥({k}ᶜ : Set ℕ) ↦ heavyTailCoordMeasure) :=
          TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ ↦ heavyTailCoordMeasure)
            (Set.disjoint_singleton_left.mpr fun h ↦ h rfl)
        let eval_k : (↥({k} : Set ℕ) → ℕ × ℕ) → ℕ × ℕ :=
          fun y ↦ y ⟨k, Set.mem_singleton k⟩
        have hsing : (Measure.infinitePi fun _ : ↥({k} : Set ℕ) ↦ heavyTailCoordMeasure).map
            eval_k = heavyTailCoordMeasure :=
          Measure.infinitePi_map_eval _ (⟨k, Set.mem_singleton k⟩ : ↥({k} : Set ℕ))
        have hfac : (fun ω ↦ (f₁ ω, f₂ ω)) =
            (MeasurableEquiv.prodAssoc :
              (ℕ × ℕ) × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) ≃ᵐ
              ℕ × (ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ))) ∘
            (Prod.map eval_k id) ∘
            (fun ω : ℕ → ℕ × ℕ ↦ (({k} : Set ℕ).domRestrict ω, ({k}ᶜ : Set ℕ).domRestrict ω)) :=
          rfl
        have h1 : Measurable (Prod.map eval_k
            (id : (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) → ↥({k}ᶜ : Set ℕ) → ℕ × ℕ)) :=
          (measurable_pi_apply _).prodMap measurable_id
        rw [hfac, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
          (h1.comp ((Set.measurable_restrict _).prodMk (Set.measurable_restrict _))),
          ← Measure.map_map h1 ((Set.measurable_restrict _).prodMk (Set.measurable_restrict _)),
          hdom, ← Measure.map_prod_map _ _ (measurable_pi_apply _) measurable_id,
          hsing, Measure.map_id]
        exact Measure.prodAssoc_prod
      have hind_f : IndepFun f₁ f₂ heavyTailMeasure := by
        rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf₁_meas.aemeasurable
          hf₂_meas.aemeasurable]
        have hm1 : heavyTailMeasure.map f₁ =
            ProbabilityTheory.geometricMeasure geomThreeFourthsParam := by
          have h1 : f₁ = Prod.fst ∘ (fun ω : ℕ → ℕ × ℕ ↦ ω k) := rfl
          have hpi : Measure.map (fun ω : ℕ → ℕ × ℕ ↦ ω k) heavyTailMeasure =
              heavyTailCoordMeasure := Measure.infinitePi_map_eval _ k
          rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply k), hpi]
          dsimp only [heavyTailCoordMeasure]
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        have hm2 : heavyTailMeasure.map f₂ =
            (ProbabilityTheory.geometricMeasure geomThreeFourthsParam).prod
              (Measure.infinitePi fun _ : ↥({k}ᶜ : Set ℕ) ↦ heavyTailCoordMeasure) := by
          have h2 : f₂ = Prod.snd ∘ (fun ω ↦ (f₁ ω, f₂ ω)) := rfl
          rw [h2, ← Measure.map_map measurable_snd (hf₁_meas.prodMk hf₂_meas), hcoord_prod,
            Measure.map_snd_prod, measure_univ, one_smul]
        rw [hm1, hm2]
        exact hcoord_prod
      let A_set : Set ℕ := {a | m₀ ≤ a}
      let D_sub : Set (ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ)) :=
        {q | (∀ j ∈ Finset.range k, ∀ hj : j ∈ ({k}ᶜ : Set ℕ),
              (3 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1 → False) ∧
            let sm : ℝ := ∑ j ∈ (Finset.range n).erase k,
              (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1 else 0) -
              (∑ j ∈ (Finset.range n).erase k,
                (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (q.2 ⟨j, hj⟩).2 else 0) +
                (3 : ℝ) ^ q.1);
            -K - 3 ≤ sm ∧ sm ≤ K - 1}
      have hD_sub_meas : MeasurableSet D_sub := by
        have hH_sub : MeasurableSet {q : ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) |
            ∀ j ∈ Finset.range k, ∀ hj : j ∈ ({k}ᶜ : Set ℕ),
              (3 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1 → False} := by
          have heq : {q : ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) |
              ∀ j ∈ Finset.range k, ∀ hj : j ∈ ({k}ᶜ : Set ℕ),
                (3 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1 → False} =
              ⋂ j ∈ Finset.range k, ⋂ hj : j ∈ ({k}ᶜ : Set ℕ),
                {q | ¬ (3 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1} := by
            ext q; simp
          rw [heq]
          refine MeasurableSet.biInter (Finset.range k).countable_toSet fun j _ ↦
            MeasurableSet.iInter fun hj ↦ ?_
          have hm : Measurable (fun q : ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) ↦
              (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1) :=
            Measurable.of_discrete.comp
              (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd))
          exact (hm measurableSet_Ici).compl
        have hsm_meas : Measurable (fun q : ℕ × (↥({k}ᶜ : Set ℕ) → ℕ × ℕ) ↦
            ∑ j ∈ (Finset.range n).erase k,
              (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (q.2 ⟨j, hj⟩).1 else 0) -
              (∑ j ∈ (Finset.range n).erase k,
                (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (q.2 ⟨j, hj⟩).2 else 0) +
                (3 : ℝ) ^ q.1)) := by
          refine Measurable.sub ?_ ?_
          · refine Finset.measurable_sum _ fun j _ ↦ ?_
            by_cases hj : j ∈ ({k}ᶜ : Set ℕ)
            · simp only [hj, ↓reduceDIte]
              exact Measurable.of_discrete.comp
                (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd))
            · simp only [hj, ↓reduceDIte]; exact measurable_const
          · refine Measurable.add ?_ ?_
            · refine Finset.measurable_sum _ fun j _ ↦ ?_
              by_cases hj : j ∈ ({k}ᶜ : Set ℕ)
              · simp only [hj, ↓reduceDIte]
                exact Measurable.of_discrete.comp
                  (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
              · simp only [hj, ↓reduceDIte]; exact measurable_const
            · exact Measurable.of_discrete.comp measurable_fst
        exact hH_sub.inter ((hsm_meas measurableSet_Ici).inter (hsm_meas measurableSet_Iic))
      have hD_pre : D k = f₂ ⁻¹' D_sub := by
        ext ω
        have hS_minus_eq : S_minus k ω =
            ∑ j ∈ (Finset.range n).erase k,
              (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ ((f₂ ω).2 ⟨j, hj⟩).1 else 0) -
            (∑ j ∈ (Finset.range n).erase k,
              (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ ((f₂ ω).2 ⟨j, hj⟩).2 else 0) +
              (3 : ℝ) ^ (f₂ ω).1) := by
          dsimp only [S_minus, f₂]
          have h1 : ∑ j ∈ (Finset.range n).erase k, heavyTailX j ω =
              ∑ j ∈ (Finset.range n).erase k,
                (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (ω j).1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hj' : j ∈ ({k}ᶜ : Set ℕ) := (Finset.mem_erase.mp hj).1
              simp [hj', heavyTailX]
          have h2 : partialSum heavyTailY n ω =
              ∑ j ∈ (Finset.range n).erase k,
                (if hj : j ∈ ({k}ᶜ : Set ℕ) then (3 : ℝ) ^ (ω j).2 else 0) +
                (3 : ℝ) ^ (ω k).2 := by
            rw [partialSum_def, ← Finset.add_sum_erase _ _ hk, add_comm]
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by
              have hj' : j ∈ ({k}ᶜ : Set ℕ) := (Finset.mem_erase.mp hj).1
              simp [hj', heavyTailY]
          rw [h1, h2]
          simp [Set.domRestrict_apply]
        have hH_eq : (∀ j ∈ Finset.range k, (3 : ℝ) ^ m₀ ≤ heavyTailX j ω → False) ↔
            (∀ j ∈ Finset.range k, ∀ hj : j ∈ ({k}ᶜ : Set ℕ),
              (3 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ ((f₂ ω).2 ⟨j, hj⟩).1 → False) := by
          refine ⟨fun h j hj _ ↦ h j hj, fun h j hj ↦ ?_⟩
          have hjc : j ∈ ({k}ᶜ : Set ℕ) := (Finset.mem_range.mp hj).ne
          exact h j hj hjc
        simp only [D, H, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, D_sub,
          hS_minus_eq, hH_eq]
      have hX_pre : {ω : ℕ → ℕ × ℕ | (3 : ℝ) ^ m₀ ≤ heavyTailX k ω} = f₁ ⁻¹' A_set := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_set, f₁, heavyTailX]
        exact ⟨fun h ↦ by
          by_contra hlt; push Not at hlt
          linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hlt],
          fun h ↦ pow_le_pow_right₀ (by norm_num) h⟩
      have hE_eq : E k = f₂ ⁻¹' D_sub ∩ f₁ ⁻¹' A_set := by
        dsimp only [E]; rw [hD_pre, hX_pre]
      have hmul_prob : heavyTailMeasure (E k) =
          heavyTailMeasure (D k) * heavyTailMeasure {ω | (3 : ℝ) ^ m₀ ≤ heavyTailX k ω} := by
        rw [hE_eq, hD_pre, hX_pre, Set.inter_comm, mul_comm]
        exact (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind_f)
          A_set D_sub MeasurableSet.of_discrete hD_sub_meas
      have hXk_prob : (heavyTailMeasure {ω | (3 : ℝ) ^ m₀ ≤ heavyTailX k ω}).toReal =
          (1 / 4 : ℝ) ^ m₀ := by
        have hid_k : IdentDistrib (heavyTailX k) (heavyTailX 0) heavyTailMeasure heavyTailMeasure :=
          (Measure.identDistrib_eval_infinitePi heavyTailCoordMeasure k 0).comp
            (Measurable.of_discrete.comp measurable_fst)
        have hset_eq : heavyTailMeasure {ω | (3 : ℝ) ^ m₀ ≤ heavyTailX k ω} =
            heavyTailMeasure {ω | (3 : ℝ) ^ m₀ ≤ heavyTailX 0 ω} :=
          hid_k.measure_mem_eq measurableSet_Ici
        rw [hset_eq]
        exact heavyTail_tail_prob m₀
      have hDk_ge : (1 / 8 : ℝ) ≤ (heavyTailMeasure (D k)).toReal := by
        let H_n : Set (ℕ → ℕ × ℕ) :=
          {ω | ∀ j ∈ Finset.range n, (3 : ℝ) ^ m₀ ≤ heavyTailX j ω → False}
        let C_k : Set (ℕ → ℕ × ℕ) := {ω | heavyTailX k ω ≤ 3}
        have hsub_D : H_n ∩ C_k ∩ G ⊆ D k := by
          intro ω ⟨⟨hHn, hCk⟩, hG⟩
          refine ⟨fun j hj ↦ hHn j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans
            (Finset.mem_range.mp hk))), ?_⟩
          have hX_ge1 : (1 : ℝ) ≤ heavyTailX k ω := one_le_pow₀ (by norm_num)
          have hX_le3 : heavyTailX k ω ≤ 3 := hCk
          have hsum_eq : partialSum heavyTailX n ω - partialSum heavyTailY n ω =
              heavyTailX k ω + S_minus k ω := by
            dsimp only [S_minus]
            rw [partialSum_def, ← Finset.add_sum_erase _ _ hk]; ring
          have hK_bnd : -K ≤ heavyTailX k ω + S_minus k ω ∧ heavyTailX k ω + S_minus k ω ≤ K :=
            abs_le.mp (hsum_eq ▸ hG)
          exact ⟨by linarith, by linarith⟩
        have hCk_gt3 : (heavyTailMeasure C_kᶜ).toReal = 1 / 16 := by
          have heq_c : C_kᶜ = {ω | (3 : ℝ) ^ 2 ≤ heavyTailX k ω} := by
            ext ω
            simp only [C_k, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, heavyTailX]
            constructor
            · intro h
              have hk2 : 2 ≤ (ω k).1 := by
                by_contra hlt; push Not at hlt
                have : (3 : ℝ) ^ (ω k).1 ≤ (3 : ℝ) ^ 1 :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk2
            · intro h
              have : (3 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
              linarith
          have hid_k : IdentDistrib (heavyTailX k) (heavyTailX 0)
              heavyTailMeasure heavyTailMeasure :=
            (Measure.identDistrib_eval_infinitePi heavyTailCoordMeasure k 0).comp
              (Measurable.of_discrete.comp measurable_fst)
          have hset_eq : heavyTailMeasure {ω | (3 : ℝ) ^ 2 ≤ heavyTailX k ω} =
              heavyTailMeasure {ω | (3 : ℝ) ^ 2 ≤ heavyTailX 0 ω} :=
            hid_k.measure_mem_eq measurableSet_Ici
          rw [heq_c, hset_eq, heavyTail_tail_prob 2]
          norm_num
        have h_compl_union : H_n \ D k ⊆ C_kᶜ ∪ Gᶜ := by
          intro ω ⟨hHn, hnD⟩
          by_contra hnot
          simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
          exact hnD (hsub_D ⟨⟨hHn, hnot.1⟩, hnot.2⟩)
        have hHn_sub : H_n ⊆ D k ∪ (C_kᶜ ∪ Gᶜ) := fun ω hHn ↦ by
          by_cases hD : ω ∈ D k
          · exact Or.inl hD
          · exact Or.inr (h_compl_union ⟨hHn, hD⟩)
        have hHn_meas_le : (heavyTailMeasure H_n).toReal ≤
            (heavyTailMeasure (D k)).toReal + (heavyTailMeasure C_kᶜ).toReal +
            (heavyTailMeasure Gᶜ).toReal := by
          have hm1 : heavyTailMeasure H_n ≤
              heavyTailMeasure (D k) + (heavyTailMeasure C_kᶜ + heavyTailMeasure Gᶜ) :=
            (measure_mono hHn_sub).trans
              ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
          have hm2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
            ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩) hm1
          rw [ENNReal.toReal_add (measure_ne_top _ _)
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm2
          linarith
        linarith
      rw [hmul_prob, ENNReal.toReal_mul, hXk_prob, mul_comm (heavyTailMeasure (D k)).toReal _]
      exact mul_le_mul_of_nonneg_left hDk_ge (by positivity)
    have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
      (hD_meas k).inter ((measurable_heavyTailX k) measurableSet_Ici)
    have hUnion_sub : (⋃ k ∈ Finset.range n, E k) ⊆ Gᶜ :=
      Set.iUnion₂_subset fun k hk ↦ Set.subset_compl_iff_disjoint_right.mpr (hE_disj_G k hk)
    have hsum_eq : heavyTailMeasure (⋃ k ∈ Finset.range n, E k) =
        ∑ k ∈ Finset.range n, heavyTailMeasure (E k) :=
      measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hE_disj hne) (fun k _ ↦ hE_meas k)
    have hsum_toReal : (heavyTailMeasure (⋃ k ∈ Finset.range n, E k)).toReal =
        ∑ k ∈ Finset.range n, (heavyTailMeasure (E k)).toReal := by
      rw [hsum_eq, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    have hsum_ge : (1 / 8 : ℝ) ≤ (heavyTailMeasure Gᶜ).toReal := by
      have hle_Gc : (heavyTailMeasure (⋃ k ∈ Finset.range n, E k)).toReal ≤
          (heavyTailMeasure Gᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hUnion_sub)
      have hsum_low : (n : ℝ) * ((1 / 4 : ℝ) ^ m₀ * (1 / 8 : ℝ)) ≤
          ∑ k ∈ Finset.range n, (heavyTailMeasure (E k)).toReal := by
        calc (n : ℝ) * ((1 / 4 : ℝ) ^ m₀ * (1 / 8 : ℝ))
            = ∑ _ ∈ Finset.range n, (1 / 4 : ℝ) ^ m₀ * (1 / 8 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range n, (heavyTailMeasure (E k)).toReal :=
              Finset.sum_le_sum hE_prob
      have hn4m : (n : ℝ) * (1 / 4 : ℝ) ^ m₀ = 1 := by
        dsimp only [n]; push_cast
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      calc (1 / 8 : ℝ) = ((n : ℝ) * (1 / 4 : ℝ) ^ m₀) * (1 / 8 : ℝ) := by rw [hn4m, one_mul]
        _ = (n : ℝ) * ((1 / 4 : ℝ) ^ m₀ * (1 / 8 : ℝ)) := by ring
        _ ≤ ∑ k ∈ Finset.range n, (heavyTailMeasure (E k)).toReal := hsum_low
        _ = (heavyTailMeasure (⋃ k ∈ Finset.range n, E k)).toReal := hsum_toReal.symm
        _ ≤ (heavyTailMeasure Gᶜ).toReal := hle_Gc
    linarith

end HeavyTailedCounterexample

end Papers.arxiv_2511_14812
